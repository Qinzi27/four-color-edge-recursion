import Strip.Endpoint
import Strip.Bridge

/-!
# A certificate for the exact odd-height tail at width eighteen

The two-colour obligations are local inequalities on 34 layers.
A single envelope contains the exact prefix and six recurrent layers.
No terminal bound is needed below 25, or on multiples of three.
For each three-colour palette only a two-step return and one rejected
terminal test are needed. The external obligations are explicit below.
The maps, local inequalities and their coverage by the two concrete
programs are not supplied by Lean.
-/
namespace Strip.TailCut

set_option maxHeartbeats 2000000

open Grid Upper Widths Concrete

/-- h is the number of ordinary rows already read. Row h+1 may close. -/
def phase (h : Nat) : Nat := if h < 28 then h else 28 + (h-28)%6

def after (i : Nat) : Nat := if i = 33 then 28 else i+1

theorem layers (h : Nat) :
    phase h < 34 ∧ phase h % 6 = h % 6 ∧ (24 ≤ phase h ↔ 24 ≤ h) ∧
      phase (h+1) = after (phase h) := by
  unfold phase after
  repeat' first | omega | split

/-- A missing entry denotes an unreachable state. Only finite entries
are tested, and every allowed successor must have a finite entry.
The first 28 layers, including the empty prefix, need no periodicity. -/
structure Envelope (N : Nat) where
  start : Fin N
  edge : Nat → Fin N → Fin N → Nat → Prop
  last : Fin N → Nat → Prop
  value : Nat → Fin N → Option Int
  initial : value 0 start = some 0
  step : ∀ i x y c v, i < 34 → value i x = some v → edge i x y c →
    ∃ u, value (after i) y = some u ∧ v + score 34 3 1 c ≤ u
  close : ∀ i x c v, 24 ≤ i → i < 34 → (i%6 = 0 ∨ i%6 = 4) →
    value i x = some v → last x c →
      v + score 34 3 1 c ≤ if i%6 = 0 then -28 else -56

variable {N : Nat}

def machine (E : Envelope N) : Scan (Fin N) where
  seed h x p := h = 0 ∧ x = E.start ∧ p = 0
  edge h := E.edge (phase h)
  last _ := E.last

theorem prefixBound (E : Envelope N) {h p : Nat} {x : Fin N}
    (path : Prefix (machine E) h x p) :
    ∃ v, E.value (phase h) x = some v ∧ score 34 3 h p ≤ v := by
  induction path with
  | start s =>
    obtain ⟨rfl,rfl,rfl⟩ := s
    exact ⟨0,E.initial,by decide⟩
  | @step h x y p c _ edge ih =>
    obtain ⟨v,hit,bd⟩ := ih
    obtain ⟨u,res,step⟩ := E.step _ x y c v (layers h).1 hit edge
    rw [(layers h).2.2.2,score_step]
    exact ⟨u,res,by omega⟩

theorem finishBound (E : Envelope N) {m p : Nat} (late : 25 ≤ m)
    (odd : m%2 = 1) (other : m%3 ≠ 0) (path : Terminal (machine E) m p) :
    score 34 3 m p ≤ Bridge.bound18 m := by
  obtain ⟨h,x,q,c,walk,last,rfl,rfl⟩ := path
  obtain ⟨v,hit,bd⟩ := prefixBound E walk
  obtain ⟨lt,rem,le,_⟩ := layers h
  have endBd := E.close (phase h) x c v (by omega) lt (by omega) hit last
  rw [score_step]
  unfold Bridge.bound18
  repeat' first | omega | split at *

/-- On these two residue classes only, any board beating the target
must have a representation at least as heavy in the relaxed scan. -/
def CoversTwo (E : Envelope N) : Prop :=
  ∀ m, 25 ≤ m → m%2 = 1 → m%3 ≠ 0 →
    Represents (machine E) 18 2 m 34 3 (Bridge.bound18 m)

theorem two (E : Envelope N) (cover : CoversTwo E)
    (m : Nat) (late : 25 ≤ m) (odd : m%2 = 1) :
    optimum 18 2 m = 34*(m/3)+2+(if m%3 = 2 then 2 else 0) := by
  by_cases div : m%3 = 0
  · rw [if_neg (by omega), Nat.add_zero]
    exact Eighteen.exactMultiples m (by omega) odd div
  have low := (Lower.all18 m (by omega) odd).1
  rw [two18,if_neg (by omega),if_neg (by omega),extra18,if_neg (show m ≠ 11 by omega),
    if_neg (show m ≠ 17 by omega),if_neg (show m ≠ 23 by omega), Nat.add_zero] at low
  have upper : score 34 3 m (optimum 18 2 m) ≤ Bridge.bound18 m := by
    obtain ⟨w,len,real,count⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    rw [← count]
    apply Int.le_of_not_gt
    intro too
    obtain ⟨p,path,le⟩ := cover m late odd div w len real too
    have out := finishBound E late odd div path
    omega
  unfold score Bridge.bound18 at upper
  repeat' first | omega | split at *

/-- After h ordinary rows the map includes the phase of the next test.
The return is at h=21 for the palette without the frame colour and
h=20 for the palette containing it. Both compare complete maps. -/
def base (k : Bool) : Nat := if k then 20 else 21

structure Repetition (State : Type) where
  maps : Bool → Nat → State
  next : Bool → State → State
  hit : Bool → State → Prop
  advance : ∀ k h, base k ≤ h → maps k (h+1) = next k (maps k h)
  equal : ∀ k, maps k (base k + 2) = maps k (base k)
  reject : ∀ k, ¬ hit k (maps k (if k then 20 else 22))

variable {State : Type}

theorem repeatMap (R : Repetition State) (k : Bool) (h : Nat) (le : base k ≤ h) :
    R.maps k (h+2) = R.maps k h := by
  have all (i : Nat) : R.maps k (base k+i+2) = R.maps k (base k+i) := by
    induction i with
    | zero => exact R.equal k
    | succ i ih =>
      rw [show base k + i.succ + 2 = base k+i+2+1 by omega,
        R.advance k (base k+i+2) (by omega), ih,
        ← Nat.add_assoc, R.advance k (base k+i) (by omega)]
  have inst := all (h-base k)
  rw [show base k + (h-base k) = h by omega] at inst
  exact inst

theorem noHit (R : Repetition State) (k : Bool) (h : Nat) (late : 22 ≤ h) (even : h%2 = 0) :
    ¬ R.hit k (R.maps k h) := by
  let start := if k then 20 else 22
  have order : base k ≤ start := by cases k <;> decide
  have all (i : Nat) : R.maps k (start+2*i) = R.maps k start := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, repeatMap R k _ (by omega),ih]
  have eq : start+2*((h-start)/2) = h := by unfold start; split <;> omega
  have same := all ((h-start)/2)
  rw [eq] at same
  rw [same]
  exact R.reject k

def CoversThree (R : Repetition State) : Prop :=
  ∀ m, 23 ≤ m → m%2 = 1 → ∀ w : List (Pins 18), w.length = m → (rect 18 3).minimal w →
    cost 18 m (countWord w) ≤ 29 → ∃ k, R.hit k (R.maps k (m-1))

theorem three (R : Repetition State) (cover : CoversThree R)
    (m : Nat) (late : 23 ≤ m) (odd : m%2 = 1) :
    optimum 18 3 m = 12*m-10 := by
  have low := (Lower.all18 m (by omega) odd).2
  rw [three18,if_neg (by omega),if_neg (by omega),bonus18,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),Nat.add_zero] at low
  obtain ⟨w,len,real,count⟩ := (optimum_spec 18 3 m (by decide) (by decide) (by omega)).1
  by_cases high : 12*m-10 < countWord w
  · obtain ⟨k,pass⟩ := cover m late odd w len real (by unfold cost; omega)
    exact False.elim (noHit R k (m-1) (by omega) (by omega) pass)
  · omega

/-- All remaining external obligations. No short board optima or
values of the gap are supplied. -/
structure Checks (N : Nat) (State : Type) where
  E : Envelope N
  R : Repetition State
  twoCovered : CoversTwo E
  threeCovered : CoversThree R

def target (m : Nat) : Int :=
  if m%6 = 1 then -2 else if m%6 = 3 then -36 else 26

theorem exact (C : Checks N State) (m : Nat) (late : 25 ≤ m) (odd : m%2 = 1) :
    errorNum (gap 18) 2 3 m = target m := by
  have a := two C.E C.twoCovered m late odd
  have b := three C.R C.threeCovered m (by omega) odd
  unfold errorNum gap heightMax target
  repeat' first | omega | split at *

theorem exceptional (C : Checks N State) :
    errorNum (gap 18) 2 3 23 ≤ 20 := by
  have a := (Lower.all18 23 (by decide) (by decide)).1
  change 244 ≤ optimum 18 2 23 at a
  have b := three C.R C.threeCovered 23 (by decide) (by decide)
  unfold errorNum gap heightMax
  omega

theorem profile (C : Checks N State) : Profile (gap 18) 2 3 25 6 4 := by
  apply Endpoint.criterion.mpr
  constructor
  · intro m ge odd
    have a := exact C m ge odd
    have b := exact C (m+6) (by omega) (by omega)
    have same : target (m+6) = target m := by unfold target; simp
    rw [same] at b
    unfold errorNum at a b
    omega
  · have a := exceptional C
    have b := exact C 29 (by decide) (by decide)
    rw [show target 29 = 26 by decide] at b
    unfold errorNum at a b
    unfold Endpoint.Last
    omega

theorem periods (C : Checks N State) (B t : Nat)
    (lo : 3 ≤ B) (odd : B%2 = 1) (pos : 0 < t) (even : t%2 = 0) :
    PeriodFrom (gap 18) 2 3 B t ↔ 25 ≤ B ∧ 6 ∣ t :=
  (profile C).periods B t lo odd pos even

end Strip.TailCut
