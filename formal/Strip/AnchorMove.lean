import Strip.AnchorCheck
import Strip.Turn

/-!
# What remains after the geometric part of the anchor reduction

The two rows of an edit need to preserve a genuine minimal obstruction.
The hypotheses below never ask for a counting lemma, corner classification,
or existence of a clean coloured band. A Boolean formulation is also given
for the finite, still unevaluated, remainder of the proof.
-/
namespace Strip.AnchorMove
open Grid Concrete Widths Upper AnchorCheck CornerGrid ColourRun CleanBand
set_option maxHeartbeats 2400000

/-- The upper edge of the interval is a test, so it needs no edit. -/
def next (m : Nat) := if m < 127 then m+2 else m-2

def Ready (w : Board) (n : Nat) : Prop :=
  ∃ (T P F : Sites) (y : Nat) (C : Colours w T), Incidence.Layout w T P F ∧
    0 < y ∧ y+n < w.length ∧ Band w T y n ∧ Word (k := 6) C y n ∧
    ∃ t, y < t ∧ t+1 < y+n ∧ Turn.CanSwap C t

theorem ready {w : Board} {n : Nat} (h : Found w n) (long : 8 ≤ n) :
    Ready w n := by
  obtain ⟨T,P,F,y,C,L,lo,hi,B,W⟩ := h
  obtain ⟨t,a,b,u⟩ := Turn.position W (b := y+1) (by omega) (by omega)
  exact ⟨T,P,F,y,C,L,lo,hi,B,W,t,by omega,by omega,u⟩

def span (m : Nat) := if m < 127 then 8 else 17

theorem available {w : Board} (h : (rect 18 3).minimal w)
    (over : 12*w.length < countWord w+10) (large : 75 < w.length) (away : w.length ≠ 127) :
    Ready w (span w.length) := by
  unfold span
  split
  · exact ready (eight h over large) (by decide)
  · exact ready (seventeen h over (by omega)) (by decide)

/-- Only the construction of the edited board remains here. This
definition does not assert that an edit has been verified. -/
def Surgery (r : Nat) : Prop :=
  ∀ w : Board, (rect 18 3).minimal w → 23+2*r ≤ w.length →
    w.length < Peak.limit 3 → w.length%2 = 1 → w.length ≠ 127 →
    12*w.length < countWord w+10 → Ready w (span w.length) →
    ∃ p, attained 18 3 (next w.length) p ∧
      countWord w + 12*(next w.length) ≤ p + 12*w.length

/-- For a verification without constructing the splice, the exact
remaining test at m compares two successive Boolean results. -/
def links (r : Nat) : Prop :=
  ∀ m, 23+2*r ≤ m → m < Peak.limit 3 → m%2=1 → m ≠ 127 →
    check (next m) = true → check m = true

theorem transport (r : Nat) (enough : 27 ≤ r) (edit : Surgery r) : links r := by
  intro m large small odd away cap
  have lo : 23 ≤ next m := by unfold next; split <;> omega
  rw [check_iff _ lo] at cap
  rw [check_iff _ (by omega)]
  apply Nat.le_of_not_gt
  intro above
  obtain ⟨w,len,h,val⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  have bad : 12*w.length < countWord w+10 := by omega
  have inside := available h bad (by omega) (by omega)
  obtain ⟨p,hit,weight⟩ := edit w h (by omega) (by omega) (by omega) (by omega) bad inside
  rw [len] at hit weight
  have bound := (optimum_spec 18 3 (next m) (by decide) (by decide) (by omega)).2 _ hit
  omega

private theorem anchorSmall : 127 < Peak.limit 3 := by
  unfold Peak.limit Peak.limitAt
  rw [if_neg (by decide)]
  omega

theorem propagate (r : Nat) (reach : 23+2*r ≤ 127) (step : links r) (base : tests r = true)
    (m : Nat) (ge : 23 ≤ m) (small : m < Peak.limit 3) (odd : m%2=1) :
    check m = true := by
  have known := List.all_eq_true.mp base
  suffices aux : ∀ d m, (m-127)+(127-m)=d → 23 ≤ m → m < Peak.limit 3 →
      m%2=1 → check m = true by
    exact aux _ m rfl ge small odd
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t dist low high parity
    by_cases seen : t ∈ heights r
    · exact known t seen
    rw [height] at seen
    have last := anchorSmall
    apply step t (by omega) high parity (by omega)
    unfold next
    split <;> exact ih (d-2) (by omega) _ (by omega) (by omega) (by omega) (by omega)

/-- Only two residue classes for the two-colour upper bound are left.
The upper end of this check uses the unconditional two-colour ceiling. -/
def two (m : Nat) :=
  BoardCheck.empty 18 2 m (34*(m/3)+3+(if m%3=2 then 2 else 0)) ((34*m+6)/3)

theorem two_iff (m : Nat) (ge : 25 ≤ m) (odd : m%2=1) :
    two m = true ↔ score 34 3 m (optimum 18 2 m) ≤ Bridge.bound18 m := by
  rw [two,BoardCheck.empty_iff]
  have hi := Eighteen.ceiling m (by omega) odd
  obtain ⟨hit,best⟩ := optimum_spec 18 2 m (by decide) (by decide) (by omega)
  unfold score Bridge.bound18
  constructor
  · intro h
    have a : ¬ (34*(m/3)+3+(if m%3=2 then 2 else 0) ≤ optimum 18 2 m) :=
      fun e => h _ e (by omega) hit
    repeat' first | omega | split at *
  · intro bound p low _ real
    have le := best p real
    repeat' first | omega | split at *

def Second : Prop :=
  ∀ m, 25 ≤ m → m < Peak.limit 2 → m%2=1 → m%3 ≠ 0 → two m = true

def Remaining (r : Nat) := Second ∧ tests r = true ∧ links r

/-- A finite iff with no geometric or external solver hypothesis.
It characterizes the two exact maxima, a sufficient route to the gap. -/
theorem finite (r : Nat) (reach : 23+2*r ≤ 127) :
    Remaining r ↔ FiniteTail.Formulas := by
  constructor
  · rintro ⟨low,base,step⟩
    apply FiniteTail.finite_iff.mp
    constructor
    · intro m ge small odd sub
      exact (two_iff m ge odd).mp (low _ ge small odd sub)
    · intro m ge small odd
      have h := (check_iff m ge).mp (propagate r reach step base m ge small odd)
      unfold score
      omega
  · intro h
    have cap := FiniteTail.finite_iff.mpr h
    refine ⟨?_,(tests_iff r).mpr ?_,?_⟩
    · intro m ge small odd sub
      exact (two_iff m ge odd).mpr (cap.1 m ge small odd sub)
    · intro m hm
      have a := (height r m).mp hm
      exact h.2 _ (by omega) (by omega)
    · intro m ge _ odd _ _
      exact (exact_iff m (by omega) odd).mpr (h.2 _ (by omega) odd)

theorem route38 : Remaining 37 ↔ FiniteTail.Formulas := finite 37 (by decide)
theorem route28 : Remaining 27 ↔ FiniteTail.Formulas := finite 27 (by decide)

/-- Each application still requires an actual positive check result. -/
theorem periods (r : Nat) (count : r = 27 ∨ r = 37) (edit : Surgery r)
    (early : tests r = true) (other : Second) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2=1) (pos : 0 < t) (even : t%2=0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t := by
  have all := (finite r (by omega)).mp ⟨other,early,transport r (by omega) edit⟩
  exact FiniteTail.periods (FiniteTail.finite_iff.mpr all) B t lo odd pos even

end Strip.AnchorMove
