import Strip.HeightRamp

/-!
# Replacing a whole alternating integer band

The horizontal rule is the lifted six-cycle rule. Each column has its
own active phase. An edit keeps the outer columns, the first and last
q steps, and every column in which the old path changed. It works at
every new length at least 8q of the original parity.

The statement concerns integer paths. Recovering a path from a framed
grid and transferring released-pin fillings are separate obligations.
-/

namespace RampPath

open HeightRamp

set_option maxHeartbeats 2000000

abbrev Panel := Nat → Nat → Int
abbrev Phase := Nat → Bool

def active (p : Bool) (t : Nat) : Bool :=
  if t % 2 = 0 then p else !p

/-- All times are absolute. The final row belongs to the interval. -/
structure Legal (p : Phase) (q l r : Nat) (X : Panel) : Prop where
  hor : ∀ t i, l ≤ t → t ≤ r → i < q → H t (X t i) (X t (i+1))
  ver : ∀ t i, l ≤ t → t < r → i ≤ q → V (active (p i) t) (X t i) (X (t+1) i)

structure Band (p : Phase) (q : Nat) (A B : Int) (l r : Nat) (X : Panel) : Prop
    extends Legal p q l r X where
  left : ∀ t, l ≤ t → t ≤ r → X t 0 = A
  right : ∀ t, l ≤ t → t ≤ r → X t q = B

variable {p : Phase} {q l m r T U : Nat} {A B : Int} {X Y : Panel}

theorem Legal.restrict (h : Legal p q l r X) (lo : l ≤ m) (hi : T ≤ r) :
    Legal p q m T X where
  hor t i a b c := h.hor t i (by omega) (by omega) c
  ver t i a b c := h.ver t i (by omega) (by omega) c

theorem Legal.meet (x : Legal p q l r X) (y : Legal p q l r Y) :
    Legal p q l r (fun t i => min (X t i) (Y t i)) where
  hor t i a b c := (lattice _ _ _ _ _ (x.hor t i a b c) (y.hor t i a b c)).1
  ver t i a b c := (temporal _ _ _ _ _ (x.ver t i a b c) (y.ver t i a b c)).1

theorem Legal.join (x : Legal p q l r X) (y : Legal p q l r Y) :
    Legal p q l r (fun t i => max (X t i) (Y t i)) where
  hor t i a b c := (lattice _ _ _ _ _ (x.hor t i a b c) (y.hor t i a b c)).2
  ver t i a b c := (temporal _ _ _ _ _ (x.ver t i a b c) (y.ver t i a b c)).2

def stitch (k : Nat) (X Y : Panel) : Panel :=
  fun t i => if t ≤ k then X t i else Y t i

theorem Band.paste (a : Band p q A B l m X) (b : Band p q A B m r Y)
    (eq : ∀ i, i ≤ q → X m i = Y m i) :
    Band p q A B l r (stitch m X Y) := by
  have before (t i : Nat) (le : t ≤ m) : stitch m X Y t i = X t i := if_pos le
  have after (t i : Nat) (ge : m ≤ t) (ix : i ≤ q) : stitch m X Y t i = Y t i := by
    rcases Nat.eq_or_lt_of_le ge with h | h
    · subst t; exact (before _ _ (Nat.le_refl _)).trans (eq i ix)
    · exact if_neg (by omega)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t i w v ix
    by_cases le : t ≤ m
    · rw [before _ _ le, before _ _ le]; exact a.hor _ _ w le ix
    · rw [after _ _ (by omega) (by omega), after _ _ (by omega) (by omega)]
      exact b.hor _ _ (by omega) v ix
  · intro t i w v ix
    by_cases lt : t < m
    · rw [before _ _ (by omega), before _ _ (by omega)]; exact a.ver _ _ w lt ix
    · rw [after _ _ (by omega) ix, after _ _ (by omega) ix]
      exact b.ver _ _ (by omega) v ix
  · intro t w v
    unfold stitch
    split
    · exact a.left _ w (by omega)
    · exact b.left _ (by omega) v
  · intro t w v
    unfold stitch
    split
    · exact a.right _ w (by omega)
    · exact b.right _ (by omega) v

/-- Count active steps since the start of this particular ramp. -/
def elapsed (p : Bool) (l t : Nat) : Int := ticks p t - ticks p l

theorem elapsed_bounds (p : Bool) (lo : l ≤ T) (hi : T ≤ l+2*q) :
    0 ≤ elapsed p l T ∧ elapsed p l T ≤ q := by
  cases p <;> simp [elapsed,ticks] <;> omega

theorem elapsed_end (p : Bool) (e : T = l+2*q) : elapsed p l T = q := by
  cases p <;> simp [elapsed,ticks] <;> omega

theorem elapsed_near (a b : Bool) (l t : Nat) :
    elapsed a l t - 1 ≤ elapsed b l t ∧ elapsed b l t ≤ elapsed a l t + 1 := by
  cases a <;> cases b <;> simp [elapsed,ticks] <;> omega

theorem elapsed_step (p : Bool) (l t : Nat) :
    elapsed p l (t+1) = elapsed p l t + (if active p t then 1 else 0) := by
  cases p <;> simp [elapsed,ticks,active] <;> split <;> omega

/-- The common lower level may be chosen without taking a finite minimum.
Adding q to it gives a simultaneous upper level. -/
def base (A B : Int) (q : Nat) : Int := (A+B-q)/2

def fall (A B : Int) (p : Phase) (q l : Nat) : Panel :=
  fun t i => base A B q + q - elapsed (p i) l t

def rise (A B : Int) (p : Phase) (q l : Nat) : Panel :=
  fun t i => base A B q + elapsed (p i) l t

theorem ramps (A B : Int) (p : Phase) (q l r : Nat) :
    Legal p q l r (fall A B p q l) ∧ Legal p q l r (rise A B p q l) := by
  constructor
  · constructor
    · intro t i _ _ _
      have h := elapsed_near (p i) (p (i+1)) l t
      apply short
      unfold fall
      omega
    · intro t i _ _ _
      unfold V fall
      rw [elapsed_step]
      cases active (p i) t <;> simp <;> omega
  · constructor
    · intro t i _ _ _
      have h := elapsed_near (p i) (p (i+1)) l t
      apply short
      unfold rise
      omega
    · intro t i _ _ _
      unfold V rise
      rw [elapsed_step]
      cases active (p i) t <;> simp <;> omega


def floorRow (A B : Int) (q : Nat) : Panel := fun _ i => low A B q i
def ceilRow (A B : Int) (q : Nat) : Panel := fun _ i => high A B q i

def clip (A B : Int) (q : Nat) (X : Panel) : Panel :=
  fun t i => max (low A B q i) (min (high A B q i) (X t i))

def Compatible (A B : Int) (q : Nat) := A-q ≤ B ∧ B ≤ A+q

theorem wallBand (p : Phase) (l r : Nat) (co : Compatible A B q) :
    Band p q A B l r (floorRow A B q) ∧ Band p q A B l r (ceilRow A B q) := by
  unfold Compatible at co
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro t i _ _ ix
      have h := walls A B q i (by omega) (by omega) co
      apply short; unfold floorRow
      rw [show ((i+1:Nat):Int)=(i:Int)+1 by omega]; omega
    · intro t i _ _ _
      unfold V floorRow
      omega
    · intro t _ _
      unfold floorRow low; omega
    · intro t _ _
      unfold floorRow low; omega
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro t i _ _ ix
      have h := walls A B q i (by omega) (by omega) co
      apply short; unfold ceilRow
      rw [show ((i+1:Nat):Int)=(i:Int)+1 by omega]; omega
    · intro t i _ _ _
      unfold V ceilRow
      omega
    · intro t _ _
      unfold ceilRow high; omega
    · intro t _ _
      unfold ceilRow high; omega

theorem Legal.clip (h : Legal p q l r X) (co : Compatible A B q) :
    Band p q A B l r (clip A B q X) := by
  obtain ⟨lo, hi⟩ := wallBand p l r co
  refine ⟨lo.toLegal.join (hi.toLegal.meet h), ?_, ?_⟩
  · intro t _ _
    unfold Compatible at co
    unfold RampPath.clip low high
    omega
  · intro t _ _
    unfold Compatible at co
    unfold RampPath.clip low high
    omega

theorem Band.rest (h : Band p q A B 0 T X) : Rest X T q := by
  intro t i gt lt ix
  have a := (h.ver (t-1) i (by omega) (by omega) ix).2.2
  have b := (h.ver t i (by omega) lt ix).2.2
  rw [show t-1+1=t by omega] at a
  by_cases f : active (p i) t = false
  · exact .inr (b f)
  · left
    symm
    apply a
    by_cases even : t%2 = 0
    · have prev : (t-1)%2 ≠ 0 := by omega
      cases e : p i <;> simp [active,even,prev,e] at *
    · have prev : (t-1)%2 = 0 := by omega
      cases e : p i <;> simp [active,even,prev,e] at *

theorem Band.inside (h : Band p q A B 0 T X) (t i : Nat)
    (ix : i ≤ q) (lo : q ≤ t) (hi : t+q ≤ T) :
    low A B q i ≤ X t i ∧ X t i ≤ high A B q i :=
  corridor X T q A B (fun t i => h.hor t i (by omega)) h.rest
    (fun t => h.left t (by omega)) (fun t => h.right t (by omega)) i t ix lo hi

theorem Band.compatible (h : Band p q A B 0 T X) (len : 2*q ≤ T) : Compatible A B q := by
  have e := h.inside q 0 (by omega) (by omega) (by omega)
  unfold Compatible
  unfold low high at e
  omega

/-- Transfer the suffix without a negative time index. -/
def shift (T U : Nat) (X : Panel) : Panel := fun t i => X (t+T-U) i

theorem Band.suffix (h : Band p q A B 0 T X)
    (par : U%2 = T%2) (le : U ≤ l+T) :
    Band p q A B l U (shift T U X) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t i lo hi ix
    have step := h.hor (t+T-U) i (by omega) (by omega) ix
    unfold shift H
    unfold H at step
    omega
  · intro t i lo hi ix
    have step := h.ver (t+T-U) i (by omega) (by omega) ix
    have same : active (p i) (t+T-U) = active (p i) t := by
      unfold active
      rw [show (t+T-U)%2=t%2 by omega]
    rw [same, show t+T-U+1=t+1+T-U by omega] at step
    exact step
  · intro t _ hi
    exact h.left _ (by omega) (by omega)
  · intro t _ hi
    exact h.right _ (by omega) (by omega)

def headRamp (A B : Int) (p : Phase) (q : Nat) (X : Panel) : Panel :=
  clip A B q (fun t i => min (X t i) (fall A B p q q t i))

def midRamp (A B : Int) (p : Phase) (q U : Nat) : Panel :=
  clip A B q (rise A B p q (U-5*q))

def tailRamp (A B : Int) (p : Phase) (q T U : Nat) (X : Panel) : Panel :=
  clip A B q (fun t i => max (shift T U X t i) (fall A B p q (U-3*q) t i))

/-- In order, retain q steps, descend for 2q, wait, ascend for 2q,
descend for 2q while clipping the old suffix, and retain q steps. -/
def edit (A B : Int) (p : Phase) (q T U : Nat) (X : Panel) : Panel :=
  stitch q X (stitch (3*q) (headRamp A B p q X)
    (stitch (U-5*q) (floorRow A B q)
      (stitch (U-3*q) (midRamp A B p q U)
        (stitch (U-q) (tailRamp A B p q T U X) (shift T U X)))))

theorem base_limits (A B : Int) (q i : Nat) :
    base A B q ≤ low A B q i ∧ high A B q i ≤ base A B q + q := by
  unfold base low high
  omega


/-- The seam equalities include both endpoints of the waiting interval,
which may coincide when the new length is exactly 8q. -/
theorem seams (h : Band p q A B 0 T X) (source : 3*q ≤ T) (target : 8*q ≤ U)
    (i : Nat) (ix : i ≤ q) :
    X q i = headRamp A B p q X q i ∧
    headRamp A B p q X (3*q) i = low A B q i ∧
    midRamp A B p q U (U-5*q) i = low A B q i ∧
    midRamp A B p q U (U-3*q) i = high A B q i ∧
    tailRamp A B p q T U X (U-3*q) i = high A B q i ∧
    tailRamp A B p q T U X (U-q) i = shift T U X (U-q) i := by
  have limits := base_limits A B q i
  have first := h.inside q i ix (by omega) (by omega)
  have last := h.inside (T-q) i ix (by omega) (by omega)
  have same (s : Nat) : elapsed (p i) s s = 0 := by unfold elapsed; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [headRamp, clip, fall]
    rw [same]; omega
  · simp only [headRamp, clip, fall]
    rw [elapsed_end (p i) (q:=q) (by omega)]; omega
  · simp only [midRamp, clip, rise]
    rw [same]; omega
  · simp only [midRamp, clip, rise]
    rw [elapsed_end (p i) (q:=q) (by omega)]; omega
  · simp only [tailRamp, clip, fall]
    rw [same]; omega
  · simp only [tailRamp, clip, fall, shift]
    rw [elapsed_end (p i) (q:=q) (by omega),show U-q+T-U=T-q by omega]; omega

theorem Band.edit_ok (h : Band p q A B 0 T X) (source : 3*q ≤ T) (target : 8*q ≤ U)
    (par : U%2 = T%2) : Band p q A B 0 U (edit A B p q T U X) := by
  have co := h.compatible (by omega)
  have a : Band p q A B 0 q X :=
    ⟨h.toLegal.restrict (by omega) (by omega), fun t x y => h.left t x (by omega),
      fun t x y => h.right t x (by omega)⟩
  have b : Band p q A B q (3*q) (headRamp A B p q X) :=
    ((h.toLegal.restrict (by omega) (by omega)).meet (ramps A B p q q (3*q)).1).clip co
  have c := (wallBand p (3*q) (U-5*q) co).1
  have d : Band p q A B (U-5*q) (U-3*q) (midRamp A B p q U) :=
    (ramps A B p q (U-5*q) (U-3*q)).2.clip co
  have suffixFull := h.suffix (l:=U-3*q) par (by omega)
  have e : Band p q A B (U-3*q) (U-q) (tailRamp A B p q T U X) :=
    ((suffixFull.toLegal.restrict (by omega) (by omega)).join
      (ramps A B p q (U-3*q) (U-q)).1).clip co
  have f := h.suffix (l:=U-q) par (by omega)
  have joints := seams h source target
  have ef := e.paste f (fun i ix => (joints i ix).2.2.2.2.2)
  have def' := d.paste ef (by
    intro i ix
    unfold stitch
    rw [if_pos (show U-3*q ≤ U-q by omega)]
    exact (joints i ix).2.2.2.1.trans (joints i ix).2.2.2.2.1.symm)
  have cdef := c.paste def' (by
    intro i ix
    unfold stitch
    rw [if_pos (show U-5*q ≤ U-3*q by omega)]
    exact (joints i ix).2.2.1.symm)
  have bcdef := b.paste cdef (by
    intro i ix
    unfold stitch
    rw [if_pos (show 3*q ≤ U-5*q by omega)]
    exact (joints i ix).2.1)
  exact a.paste bcdef (by
    intro i ix
    unfold stitch
    rw [if_pos (show q ≤ 3*q by omega)]
    exact (joints i ix).1)

def Changes (X : Panel) (T i : Nat) : Prop :=
  ∃ t, t < T ∧ X t i ≠ X (t+1) i

theorem constant_of_no_change (same : ¬ Changes X T q) (t : Nat) (le : t ≤ T) :
    X t q = X 0 q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : X t q = X (t+1) q := by
      apply Classical.byContradiction
      intro neq
      exact same ⟨t,le,neq⟩
    exact e.symm.trans (ih (by omega))


theorem edit_front (A B : Int) (p : Phase) (q T U : Nat) (X : Panel)
    (t i : Nat) (a : t ≤ q) : edit A B p q T U X t i = X t i :=
  if_pos a

theorem edit_back (h : Band p q A B 0 T X) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (pos : 0 < q)
    (t i : Nat) (a : U-q ≤ t) (ix : i ≤ q) :
    edit A B p q T U X t i = X (t+T-U) i := by
  unfold edit stitch
  rw [if_neg (show ¬ t ≤ q by omega), if_neg (show ¬ t ≤ 3*q by omega),
      if_neg (show ¬ t ≤ U-5*q by omega), if_neg (show ¬ t ≤ U-3*q by omega)]
  by_cases e : t ≤ U-q
  · rw [if_pos e, show t = U-q by omega]
    exact (seams h source target i ix).2.2.2.2.2
  · rw [if_neg e]
    rfl

theorem edit_low (h : Band p q A B 0 T X) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (pos : 0 < q) (i : Nat) (ix : i ≤ q) :
    edit A B p q T U X (3*q) i = low A B q i := by
  unfold edit stitch
  rw [if_neg (show ¬ 3*q ≤ q by omega), if_pos (Nat.le_refl (3*q))]
  exact (seams h source target i ix).2.1

theorem edit_high (h : Band p q A B 0 T X) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (pos : 0 < q) (i : Nat) (ix : i ≤ q) :
    edit A B p q T U X (U-3*q) i = high A B q i := by
  unfold edit stitch
  rw [if_neg (show ¬ U-3*q ≤ q by omega), if_neg (show ¬ U-3*q ≤ 3*q by omega),
      if_neg (show ¬ U-3*q ≤ U-5*q by omega), if_pos (Nat.le_refl (U-3*q))]
  exact (seams h source target i ix).2.2.2.1

/-- A column constant in the edited path must have been constant throughout
the original path. The new path visits both walls in this column. -/
theorem edit_support (h : Band p q A B 0 T X) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (pos : 0 < q) (i : Nat) (ix : i ≤ q) :
    Changes X T i → Changes (edit A B p q T U X) U i := by
  intro changed
  apply Classical.byContradiction
  intro unchanged
  have same := constant_of_no_change unchanged
  have first := same (3*q) (by omega)
  have last := same (U-3*q) (by omega)
  rw [edit_low h source target pos i ix] at first
  rw [edit_high h source target pos i ix] at last
  have constant (t : Nat) (ht : t ≤ T) : X t i = edit A B p q T U X 0 i := by
    by_cases a : t ≤ q
    · exact (edit_front A B p q T U X t i a).symm.trans (same t (by omega))
    by_cases b : T-q ≤ t
    · have back := same (t+U-T) (by omega)
      rw [edit_back h source target pos _ _ (by omega) ix,
          show t+U-T+T-U=t by omega] at back
      exact back
    have bounds := h.inside t i ix (by omega) (by omega)
    omega
  obtain ⟨t,ht,ne⟩ := changed
  exact ne ((constant t (by omega)).trans (constant (t+1) ht).symm)

/-- Every edited path has the same first and last q transitions and all
the changes required by the old path, including changes inside the cut. -/
theorem reroute (h : Band p q A B 0 T X) (pos : 0 < q) (source : 3*q ≤ T)
    (target : 8*q ≤ U) (par : U%2 = T%2) :
    ∃ Y, Band p q A B 0 U Y ∧
      (∀ t i, t ≤ q → i ≤ q → Y t i = X t i ∧ Y (U-t) i = X (T-t) i) ∧
      (∀ i, i ≤ q → Changes X T i → Changes Y U i) := by
  refine ⟨edit A B p q T U X,h.edit_ok source target par,?_,
    edit_support h source target pos⟩
  intro t i le ix
  refine ⟨edit_front A B p q T U X t i le,?_⟩
  rw [edit_back h source target pos _ _ (by omega) ix,
    show U-t+T-U=T-t by omega]

/-- In particular, at the clean-band length one can insert or delete
two transitions. The two endpoints and all nonconstant columns survive. -/
theorem plus_minus (h : Band p q A B 0 T X) (pos : 0 < q) (long : 8*q+2 ≤ T)
    (len : U = T+2 ∨ U = T-2) :
    ∃ Y, Band p q A B 0 U Y ∧
      (∀ i, i ≤ q → Y 0 i = X 0 i ∧ Y U i = X T i) ∧
      (∀ i, i ≤ q → Changes X T i → Changes Y U i) := by
  obtain ⟨Y,ok,ends,keep⟩ := reroute h pos (by omega)
    (U:=U) (by omega) (by omega)
  exact ⟨Y,ok,fun i ix => ends 0 i (by omega) ix,keep⟩

end RampPath
