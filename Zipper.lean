import Std
/- Standalone R20, adapted from lean-cn-law under Apache-2.0.
Only the necessary definitions are included from the three supporting modules.
The zipper module, witnesses and audit entries are collected in this file. -/
namespace CnLaw.Semantics.RoadTrafficBorrowing
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def Fact.both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def Fact.negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def Fact.either (a b : Fact) : Fact :=
  (a.negate.both b.negate).negate

end CnLaw.Semantics.RoadTrafficBorrowing

namespace CnLaw.Semantics.RoadTrafficPassing
open RoadTrafficBorrowing (Fact)
/-- A queued or slow vehicle ahead may itself be non-motorised.
Uncontrolled means no lights, signs, markings or police direction. -/
structure Queue where
  stoppedInQueue : Fact
  slow : Fact
  aheadIsMotor : Fact
  lanesDecrease : Fact
  uncontrolledJunction : Fact
  junctionBlockedAhead : Fact

inductive QueueDuty where
  | noBorrowToOvertake | noOppositeLane | noWeavingThroughWaiting | alternate
  | waitInOrderOutside | noEntry
  | queueInOrder | noWeavingOrPassingEitherSide | noWaitingOnCrosswalk | noWaitingOnGrid
  | oneFromEachLane

def queueDuty (q : Queue) (d : QueueDuty) : Fact :=
  let congested := q.stoppedInQueue.either q.slow
  let motor := congested.both q.aheadIsMotor
  match d with
  | .noBorrowToOvertake | .noOppositeLane | .noWeavingThroughWaiting => congested
  | .alternate => congested.both (q.lanesDecrease.either q.uncontrolledJunction)
  | .waitInOrderOutside | .noEntry => q.junctionBlockedAhead
  | .queueInOrder | .noWeavingOrPassingEitherSide | .noWaitingOnCrosswalk | .noWaitingOnGrid =>
      motor
  | .oneFromEachLane => motor.both q.lanesDecrease

end CnLaw.Semantics.RoadTrafficPassing

namespace CnLaw.Semantics.RoadTrafficLanes
open RoadTrafficBorrowing (Fact)
/-- Marked motor lanes in the same direction only. -/
def multipleLanes : Option Nat → Fact
  | none => .unknown
  | some count => if 2 ≤ count then .yes else .no

inductive LaneRule where
  | fastOnLeft | slowOnRight | followFastSpeed | useSlowLane | motorcycleRightmost
  | followPostedSpeed | mayBorrowFast | mustNotDisrupt
  deriving DecidableEq, Repr

structure Driving where
  sameDirectionMotorLanes : Option Nat
  inFast : Fact
  belowRequiredFastSpeed : Fact
  motorcycle : Fact
  postedSpeed : Fact
  inSlow : Fact
  overtakingPreceding : Fact
  changingLane : Fact

/-- Art. 44(1) taken in its multi-lane context. Signed speed and the fast-lane
requirement are separately assessed. No speed number is supplied by this article. -/
def applies (f : Driving) (rule : LaneRule) : Fact :=
  (multipleLanes f.sameDirectionMotorLanes).both <|
    match rule with
    | .fastOnLeft | .slowOnRight => .yes
    | .followFastSpeed => f.inFast
    | .useSlowLane => f.belowRequiredFastSpeed
    | .motorcycleRightmost => f.motorcycle
    | .followPostedSpeed => f.postedSpeed
    | .mayBorrowFast => f.inSlow.both f.overtakingPreceding
    | .mustNotDisrupt => f.changingLane

def disruptsInViolation (f : Driving) (disruptsNormalMotorTravelInAffectedLanes : Fact) : Fact :=
  (applies f .mustNotDisrupt).both disruptsNormalMotorTravelInAffectedLanes

end CnLaw.Semantics.RoadTrafficLanes


/-! Law 45(2), Regulations 53(3). Conditional scheduling experiment.
One shared counting line, fixed lane labels and FIFO within each queue.
Each step is one completed passage while both queues remain ready.
No sign, direction, safety override or tie-break is inferred from geometry. -/
namespace CnLaw.Semantics.RoadTrafficZipper
open RoadTrafficBorrowing (Fact)
open RoadTrafficPassing (queueDuty)

def trigger (queued slow : Fact) : Fact :=
  queueDuty ⟨queued, slow, .yes, .yes, .no, .no⟩ .oneFromEachLane

theorem trigger_iff (q s : Fact) :
    (trigger q s = .yes ↔ q = .yes ∨ s = .yes) ∧
    (trigger q s = .no ↔ q = .no ∧ s = .no) := by
  cases q <;> cases s <;> decide

inductive Lane where
  | left | right
  deriving DecidableEq, Repr

def flipLane : Lane → Lane
  | .left => .right
  | .right => .left

/-- None denotes a genuine start, never a lost observation. -/
def allowed (last : Option Lane) (next : Lane) : Bool := last != some next

def validRun : Option Lane → List Lane → Bool
  | _, [] => true
  | last, x :: xs => allowed last x && validRun (some x) xs

theorem both_starts (x : Lane) :
    validRun none [x, flipLane x] = true ∧ x ≠ flipLane x := by
  cases x <;> decide

theorem unique_turn (x y : Lane) :
    allowed (some x) y = true ↔ y = flipLane x := by
  cases x <;> cases y <;> decide

/-- Bounded waiting in completed steps only. No assumption of clock progress. -/
theorem two_steps (last : Option Lane) (x y waiting : Lane) (tail : List Lane)
    (h : validRun last (x :: y :: tail) = true) :
    waiting = x ∨ waiting = y := by
  have a : allowed (some x) y = true := by
    simp only [validRun, Bool.and_eq_true] at h
    exact h.2.1
  rw [(unique_turn x y).mp a]
  cases x <;> cases waiting <;> decide

/-- Counts of completed vehicles, and actual last lane. Incrementing a count
serves exactly the next ordinal of that lane. -/
inductive Reach : Nat → Nat → Option Lane → Prop where
  | start : Reach 0 0 none
  | left {a b p} : Reach a b p → allowed p .left = true → Reach (a+1) b (some .left)
  | right {a b p} : Reach a b p → allowed p .right = true → Reach a (b+1) (some .right)

theorem balance {a b : Nat} {p : Option Lane} (h : Reach a b p) :
    match p with
    | none => a = 0 ∧ b = 0
    | some .left => a = b ∨ a = b+1
    | some .right => b = a ∨ b = a+1 := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | @left a b p _ ok ih | @right a b p _ ok ih =>
    cases p with
    | none => simp at ih ⊢ <;> omega
    | some l => cases l <;> simp [allowed] at ok ih ⊢ <;> omega

theorem equal_histories (n : Nat) :
    Reach (n+1) (n+1) (some .left) ∧ Reach (n+1) (n+1) (some .right) := by
  induction n with
  | zero => exact ⟨.left (.right .start rfl) rfl, .right (.left .start rfl) rfl⟩
  | succ n ih => exact ⟨.left (.right ih.1 rfl) rfl, .right (.left ih.2 rfl) rfl⟩

theorem unequal_next {a b : Nat} {p : Option Lane} (h : Reach a b p)
    (ne : a ≠ b) (x : Lane) :
    allowed p x = true ↔ (a > b ∧ x = .right) ∨ (b > a ∧ x = .left) := by
  have t := balance h
  cases p with
  | none => simp at t; omega
  | some l => cases l <;> cases x <;> simp [allowed] at t ⊢ <;> omega

/-- Even exact FIFO head indices cannot always replace missing order. -/
theorem no_count_selector (pick : Nat → Nat → Lane) (n : Nat) :
    ∃ p, Reach (n+1) (n+1) p ∧ allowed p (pick (n+2) (n+2)) = false := by
  cases e : pick (n+2) (n+2) with
  | left => exact ⟨_, (equal_histories n).1, rfl⟩
  | right => exact ⟨_, (equal_histories n).2, rfl⟩

/-- A hypothetical local policy. Arrival tie-breaks apply only at start. -/
def firstAt (l r : Nat) (tie : Lane) : Lane :=
  if l < r then .left else if r < l then .right else tie

theorem tie_sensitive (l r : Nat) :
    firstAt l r .left ≠ firstAt l r .right ↔ l = r := by
  unfold firstAt
  split <;> try split
  all_goals simp_all <;> omega

/-- A same-side leader cannot take a second consecutive turn merely by
being ahead. Distances are to the line, not inter-vehicle headway. -/
def nearer (l r : Nat) : Option Lane :=
  if l < r then some .left else if r < l then some .right else none

theorem lead_conflict (l r : Nat) (h : l < r) :
    nearer l r = some .left ∧ allowed (some .left) .left = false ∧
    allowed (some .left) .right = true := by
  simp [nearer, h, allowed]

/-- The same B1 enters the left lane d metres upstream, then crosses the
line before A2 and B2. Label B1 by lane at a reference section w metres
upstream. At equality use the post-change label by convention. -/
def bLabel (d w : Nat) : Lane := if d < w then .right else .left

/-- Previous passage before B1 is either known or outside a new episode.
Reject a duplicate rather than treating inconsistent evidence as permission. -/
def afterB (prior : Option Lane) (d w : Nat) : Option Lane :=
  let lane := bLabel d w
  if allowed prior lane then some (flipLane lane) else none

theorem early_boundary (d w : Nat) :
    (afterB none d w = some .left ↔ d < w) ∧
    (afterB none d w = some .right ↔ w ≤ d) ∧
    (afterB (some .left) d w = none ↔ w ≤ d) ∧
    afterB (some .left) d w ≠ some .right := by
  by_cases h : d < w <;> simp [afterB, bLabel, h, allowed, flipLane] <;> omega

/-- With a fixed known predecessor, relabeling the next passage cannot
produce two different valid successors. -/
theorem fixed_predecessor (p x y : Lane)
    (a : allowed (some p) x = true) (b : allowed (some p) y = true) :
    flipLane x = flipLane y := by
  rw [(unique_turn p x).mp a, (unique_turn p y).mp b]

/-- Each independent two-car block can alternate even when the joined
history does not. -/
theorem reset_breaks (x : Lane) :
    validRun none [x, flipLane x] = true ∧ validRun none [flipLane x, x] = true ∧
    validRun none [x, flipLane x, flipLane x, x] = false := by
  cases x <;> decide

/-- Ill-designed restart at every passage, with ties always favouring
the same side. A stress test, not a rule attributed to any locality. -/
def restartEach : List Lane → Bool
  | [] => true
  | x :: xs => allowed none x && restartEach xs

theorem unbounded_restart (n : Nat) :
    restartEach (List.replicate (n+2) .right) = true ∧
    validRun none (List.replicate (n+2) .right) = false := by
  have aux (k : Nat) : restartEach (List.replicate k .right) = true := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, restartEach, allowed, ih]
  exact ⟨aux _, by simp [List.replicate_succ, validRun, allowed]⟩

/-- Independent, applicable instructions requiring alternation must be
established separately. A warning alone is not encoded as an order. -/
def active (queued slow order : Fact) := (trigger queued slow).either order

theorem active_iff (q s o : Fact) :
    (active q s o = .yes ↔ q = .yes ∨ s = .yes ∨ o = .yes) ∧
    (active q s o = .no ↔ q = .no ∧ s = .no ∧ o = .no) := by
  cases q <;> cases s <;> cases o <;> decide

/-- Schedules tested only when both lanes are ready and safe for sequential
release. Unknown applicability is not an unconstrained right to drive. -/
def candidate (q s o : Fact) (last : Option Lane) (xs : List Lane) : Bool :=
  active q s o == .yes && validRun last xs

theorem active_nonunique (q s o : Fact) (onDuty : active q s o = .yes) :
    candidate q s o none [.left, .right] = true ∧
    candidate q s o none [.right, .left] = true := by
  simp [candidate, onDuty, validRun, allowed]

/-- Cross-check the count representation against chronological lists. -/
def scan (p : Option Lane) : List Lane → Option Lane
  | [] => p
  | x :: xs => scan (some x) xs

theorem trace_reachable {a b : Nat} {p : Option Lane} (initial : Reach a b p)
    (xs : List Lane) (ok : validRun p xs = true) :
    Reach (a + xs.count .left) (b + xs.count .right) (scan p xs) := by
  induction xs generalizing a b p with
  | nil => simpa [scan] using initial
  | cons x xs ih =>
    simp only [validRun, Bool.and_eq_true] at ok
    cases x with
    | left =>
      simpa [scan, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih (Reach.left initial ok.1) ok.2
    | right =>
      simpa [scan, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih (Reach.right initial ok.1) ok.2

/-- B1 is ahead of both candidates at the observation line. The two
continuations preserve A2's and B2's respective FIFO order behind B1.
Each argument is a lane at the reference section, not a collision point. -/
def viaA (d w : Nat) := validRun none [bLabel d w, .left, .right]
def viaB (d w : Nat) := validRun none [bLabel d w, .right, .left]

theorem projection_flip (d w : Nat) :
    (viaA d w = true ↔ d < w) ∧ (viaB d w = true ↔ w ≤ d) := by
  by_cases h : d < w <;> simp [viaA, viaB, validRun, bLabel, h, allowed] <;> omega

/-- Readiness threshold used only to test sensitivity, in seconds. -/
def inWindow (distance speed window : Nat) : Bool :=
  decide (distance ≤ speed * window)

theorem readiness_boundary (d v t : Nat) :
    (inWindow d v t = true ∧ inWindow (d+1) v t = false) ↔ d = v*t := by
  simp only [inWindow, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

inductive Car where
  | b1 | a2 | b2
  deriving DecidableEq

def originAt (d w : Nat) : Car → Lane
  | .b1 => bLabel d w
  | .a2 => .left
  | .b2 => .right

/-- For either side, compare the subsequence before and after scheduling.
At the section B1 precedes its follower, A2 and B2 occupy distinct lanes. -/
def preserves (d w : Nat) (xs : List Car) (side : Lane) : Bool :=
  let fromSide := fun car => originAt d w car == side
  xs.filter fromSide == [Car.b1, .a2, .b2].filter fromSide

theorem same_lane_fifo (d w : Nat) (side : Lane) :
    preserves d w [.b1, .a2, .b2] side = true ∧
    preserves d w [.b1, .b2, .a2] side = true ∧
    validRun none ([Car.b1, .a2, .b2].map (originAt d w)) = viaA d w ∧
    validRun none ([Car.b1, .b2, .a2].map (originAt d w)) = viaB d w := by
  by_cases h : d < w <;> cases side <;>
    simp [preserves, originAt, bLabel, viaA, viaB, h]

/-- Fixed two marked lanes, changing vehicle. Normal-traffic disruption
is a separate factual/legal input even when the zipper order is correct. -/
def interference (impact : Fact) :=
  RoadTrafficLanes.disruptsInViolation
    ⟨some 2, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .yes⟩ impact

theorem turn_not_clearance (impact : Fact) :
    candidate .yes .no .no (some .left) [.right] = true ∧
    interference impact = impact := by
  cases impact <;> decide

end CnLaw.Semantics.RoadTrafficZipper

namespace CnLaw.Search
open CnLaw.Semantics.RoadTrafficZipper

theorem r20_histories :
    candidate .yes .yes .no none [.left, .right, .left, .right] = true ∧
    candidate .yes .yes .no none [.right, .left, .right, .left] = true ∧
    allowed (some .right) .left = true ∧ allowed (some .left) .left = false := by decide

theorem r20_blocks :
    validRun none [.left, .right, .right, .left] = false ∧
    validRun none [.left, .right] = true ∧ validRun none [.right, .left] = true := by decide

theorem r20_reference :
    viaA 30 31 = true ∧ viaB 30 31 = false ∧
    viaA 30 29 = false ∧ viaB 30 29 = true ∧
    afterB (some .left) 30 29 = none ∧
    afterB (some .left) 30 31 = some .left ∧
    afterB none 30 30 = some .right := by decide

theorem r20_lead :
    nearer 5 6 = some .left ∧ validRun none [.left, .right] = true ∧
    validRun none [.left, .left] = false ∧
    firstAt 3 3 .left = .left ∧ firstAt 3 3 .right = .right := by decide

theorem r20_window :
    inWindow 6 2 3 = true ∧ inWindow 7 2 3 = false ∧
    inWindow 7 2 4 = true := by decide

theorem r20_activation :
    active .no .no .yes = .yes ∧ active .no .no .no = .no ∧
    active .no .unknown .no = .unknown ∧ active .no .yes .no = .yes := by decide

end CnLaw.Search

#print axioms CnLaw.Semantics.RoadTrafficZipper.trigger_iff
#print axioms CnLaw.Semantics.RoadTrafficZipper.both_starts
#print axioms CnLaw.Semantics.RoadTrafficZipper.unique_turn
#print axioms CnLaw.Semantics.RoadTrafficZipper.two_steps
#print axioms CnLaw.Semantics.RoadTrafficZipper.balance
#print axioms CnLaw.Semantics.RoadTrafficZipper.equal_histories
#print axioms CnLaw.Semantics.RoadTrafficZipper.unequal_next
#print axioms CnLaw.Semantics.RoadTrafficZipper.no_count_selector
#print axioms CnLaw.Semantics.RoadTrafficZipper.tie_sensitive
#print axioms CnLaw.Semantics.RoadTrafficZipper.lead_conflict
#print axioms CnLaw.Semantics.RoadTrafficZipper.early_boundary
#print axioms CnLaw.Semantics.RoadTrafficZipper.fixed_predecessor
#print axioms CnLaw.Semantics.RoadTrafficZipper.reset_breaks
#print axioms CnLaw.Semantics.RoadTrafficZipper.unbounded_restart
#print axioms CnLaw.Semantics.RoadTrafficZipper.active_iff
#print axioms CnLaw.Semantics.RoadTrafficZipper.active_nonunique
#print axioms CnLaw.Semantics.RoadTrafficZipper.trace_reachable
#print axioms CnLaw.Semantics.RoadTrafficZipper.projection_flip
#print axioms CnLaw.Semantics.RoadTrafficZipper.readiness_boundary
#print axioms CnLaw.Semantics.RoadTrafficZipper.same_lane_fifo
#print axioms CnLaw.Semantics.RoadTrafficZipper.turn_not_clearance
#print axioms CnLaw.Search.r20_histories
#print axioms CnLaw.Search.r20_blocks
#print axioms CnLaw.Search.r20_reference
#print axioms CnLaw.Search.r20_lead
#print axioms CnLaw.Search.r20_window
#print axioms CnLaw.Search.r20_activation
