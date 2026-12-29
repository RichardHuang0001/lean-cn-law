"""R20 search extracted from lean-cn-law scripts/search_boundaries.py.
Modified to compare generated certificates to the standalone Lean file."""
from pathlib import Path

import z3


def solve(query):
    """Return a model or exhaustion. Never interpret an inconclusive run as exhaustion."""
    status = query.check()
    if status == z3.sat:
        return query.model()
    if status == z3.unsat:
        return None
    raise RuntimeError(f"Z3 could not finish the query: {query.reason_unknown()}")


def lean_bools(variables, conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    model = solve(solver)
    if model is None:
        raise ValueError("Expected a rule-pair witness")
    return tuple(str(z3.is_true(model.eval(v))).lower() for v in variables)


def review_extreme(variable, *conditions, largest=False):
    """One bounded objective per query. Do not accept a non-optimal model."""
    query = z3.Optimize()
    query.add(variable >= 0, *conditions)
    objective = query.maximize(variable) if largest else query.minimize(variable)
    model = solve(query)
    if model is None:
        raise ValueError("Missing traffic review witness")
    value = model.eval(variable).as_long()
    if not z3.is_true(z3.simplify(objective.value() == value)):
        raise ValueError("Traffic review optimum is not attained")
    return value


def review_exclude(name, *conditions):
    query = z3.Solver()
    query.add(*conditions)
    model = solve(query)
    if model is not None:
        raise ValueError(f"{name}: unexpected traffic counterexample {model}")


def review_facts(variables, *conditions):
    return tuple(".yes" if b == "true" else ".no" for b in lean_bools(variables, conditions))


def r20_certificates():
    """Single merge, L=0, R=1. Search traces, not assignments of liability."""
    def trace(tag, length):
        xs = [z3.Int(f"{tag}_{i}") for i in range(length)]
        legal = z3.And(*[z3.Or(x == 0, x == 1) for x in xs],
                       *[x != y for x, y in zip(xs, xs[1:])])
        return xs, legal

    def lanes(xs, *constraints):
        solver = z3.Solver()
        solver.add(*constraints)
        model = solve(solver)
        if model is None:
            raise ValueError("Missing zipper witness")
        return "[" + ", ".join((".left", ".right")[model.eval(x).as_long()] for x in xs) + "]"

    # Positive equally long histories. Equal FIFO counts and opposite next lanes.
    # Minimise by trying each length in order, keeping two future releases.
    for n in range(1, 5):
        u, a = trace("u", n + 2)
        v, b = trace("v", n + 2)
        pair = z3.And(a, b, u[0] == 0, z3.Sum(u[:n]) == z3.Sum(v[:n]), u[n] != v[n])
        solver = z3.Solver()
        solver.add(pair)
        if solve(solver) is not None:
            break
    else:
        raise ValueError("No indistinguishable histories")
    review_exclude("different successors after the same last lane", pair, u[n-1] == v[n-1])
    review_exclude("opposite successors at unequal counts", a, b,
                   z3.Sum(u[:n+1]) == z3.Sum(v[:n+1]),
                   2*z3.Sum(u[:n+1]) != n+1, u[n+1] != v[n+1])
    # A weak block rule allows a duplicate across the boundary.
    x, strict = trace("blocks", 4)
    blocks = z3.And(x[0] == 0, x[1] == 1, x[2] + x[3] == 1,
                    x[2] >= 0, x[3] >= 0, z3.Not(strict))
    review_exclude("same lane twice while alternating", strict, x[1] == x[2])

    # B1 joined the left lane 30 m upstream. A2 and B2 stay left and right.
    # Use two reference sections strictly on either side, no equality needed.
    d = 30
    w = z3.Int("reference_metres")
    label = z3.If(d < w, 1, 0)
    near = review_extreme(w, w < d, label == 0, largest=True)
    far = review_extreme(w, w > d, label == 1)
    prev, next_lane = z3.Ints("previous successor")
    compatible = z3.And(z3.Or(prev == 0, prev == 1), prev != label,
                        z3.Or(next_lane == 0, next_lane == 1), next_lane != label)
    review_exclude("flip despite same immediately preceding A1", compatible, prev == 0,
                   next_lane == 1)
    review_exclude("reject the original right label at upstream section",
                   w == far, label != 1)
    # With positive integer metres to go, minimise lead while alternation forbids a repeat.
    lead = z3.Int("lead_metres")
    gap = review_extreme(lead, lead > 0, u[0] == 0, a, u[1] == 1, 5 < 5+lead)
    review_exclude("left leader repeated", a, u[0] == 0, u[1] == 0)
    # Sensitivity only: distance to line at 2 m/s with an illustrative 3 s horizon.
    distance = z3.Int("distance_to_line")
    limit = review_extreme(distance, distance <= 2*3, distance+1 > 2*3)
    review_exclude("arrival flips in reverse", distance > 2*3, distance+1 <= 2*3)
    # Warning alone versus independent order, with no queue/slowdown.
    q, s, order = z3.Bools("queued slow explicit_order")
    normal = z3.Or(q, s)
    values = " ".join(review_facts((q, s, order), z3.Not(normal), z3.Or(normal, order)))
    review_exclude("queue or slowdown lost when adding an order", normal,
                   z3.Not(z3.Or(normal, order)))
    return f"""open CnLaw.Semantics.RoadTrafficZipper

theorem r20_histories :
    candidate .yes .yes .no none {lanes(u, pair)} = true ∧
    candidate .yes .yes .no none {lanes(v, pair)} = true ∧
    allowed (some .right) .left = true ∧ allowed (some .left) .left = false := by decide

theorem r20_blocks :
    validRun none {lanes(x, blocks)} = false ∧
    validRun none [.left, .right] = true ∧ validRun none [.right, .left] = true := by decide

theorem r20_reference :
    viaA {d} {far} = true ∧ viaB {d} {far} = false ∧
    viaA {d} {near} = false ∧ viaB {d} {near} = true ∧
    afterB (some .left) {d} {near} = none ∧
    afterB (some .left) {d} {far} = some .left ∧
    afterB none {d} {d} = some .right := by decide

theorem r20_lead :
    nearer 5 {5+gap} = some .left ∧ validRun none {lanes(u[:2], a, u[0] == 0)} = true ∧
    validRun none [.left, .left] = false ∧
    firstAt 3 3 .left = .left ∧ firstAt 3 3 .right = .right := by decide

theorem r20_window :
    inWindow {limit} 2 3 = true ∧ inWindow {limit+1} 2 3 = false ∧
    inWindow {limit+1} 2 4 = true := by decide

theorem r20_activation :
    active {values} = .yes ∧ active .no .no .no = .no ∧
    active .no .unknown .no = .unknown ∧ active .no .yes .no = .yes := by decide
"""


if __name__ == "__main__":
    generated = r20_certificates()
    actual = Path(__file__).with_name("Zipper.lean").read_text(encoding="utf-8")
    if generated.strip() != actual.split("namespace CnLaw.Search\n")[1].split("end CnLaw.Search")[0].strip():
        raise SystemExit("Witnesses differ")
    print("All six Lean witness groups reproduced by Z3.")
