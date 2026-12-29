import Strip.Neutral
import Strip.Endpoint

/-!
# Exact finite description of the two optima and their difference

The normalised values on the tail are maxima of congruence classes.
Their witnesses have lengths below a quadratic bound in the tag count.
The much larger common period is only used in integer arithmetic.
-/
namespace Strip.Residues
open Grid Anchors ShortReturn Neutral Concrete

variable {j m n p : Nat} {v : Int}

theorem early : 25 ≤ span := by unfold span; omega

theorem large : span ≤ start := by unfold start bound; omega

theorem monotone {d : Nat} (h : d ≤ span) : bound d ≤ start := by
  have le := Nat.mul_le_mul_right size h
  unfold start bound
  omega

/-- The only unbounded input m appears to the right of a remainder test.
The score v is stored with the same additive shift 56 as in Peak. -/
def Entry (j m : Nat) (v : Int) : Prop :=
  ∃ d, 0 < d ∧ d ≤ span ∧ ∃ w : Board, w.length < bound d ∧ Loop j w d ∧
    w.length%d = m%d ∧ mass j w + 56 = v

theorem realise (pal : j=2 ∨ j=3) (lo : start ≤ m) (h : Entry j m v) :
    v ≤ Peak.value j m := by
  obtain ⟨d,_,le,w,_,a,eq,rfl⟩ := h
  obtain ⟨u,b,len,same⟩ := reach pal a (Nat.le_trans (monotone le) lo) eq
  have size := Nat.le_trans early (Nat.le_trans large lo)
  have bestU := best pal b.good.1 (by omega)
  rw [len,same] at bestU
  exact bestU

theorem attain (pal : j=2 ∨ j=3) (lo : start ≤ m) (odd : m%2=1) :
    Entry j m (Peak.value j m) := by
  have big := Nat.le_trans large lo
  obtain ⟨w,h,len,e⟩ := Anchors.choose pal (Nat.le_trans early big) odd
  obtain ⟨d,a⟩ := Neutral.first pal h (by omega)
  obtain ⟨u,b,lt,same,cost⟩ := seed pal a
  exact ⟨d,a.pos,a.small,u,lt,b,by rw [same,len],by rw [cost,e]⟩

/-- At small heights consult the true optimum directly. For all larger
heights use only short representatives and take a maximum. -/
def Sample (j m : Nat) (v : Int) : Prop :=
  if m < start then v = Peak.value j m else
    Entry j m v ∧ ∀ z : Int, Entry j m z → z ≤ v

theorem sample (pal : j=2 ∨ j=3) (odd : m%2=1) :
    Sample j m v ↔ v = Peak.value j m := by
  unfold Sample
  split
  · exact Iff.rfl
  next late =>
    have hi := attain pal (by omega : start ≤ m) odd
    constructor
    · rintro ⟨h,top⟩
      exact Int.le_antisymm (realise pal (by omega) h) (top _ hi)
    · rintro rfl
      exact ⟨hi,fun _ h => realise pal (by omega) h⟩

/-- The common multiple is a convenience. No board of this height
needs to be built. -/
def clock : Nat → Nat
  | 0 => 1
  | k+1 => Nat.lcm (clock k) (k+1)

theorem clock_pos (k : Nat) : 0 < clock k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos k)

theorem divides (k d : Nat) (pos : 0 < d) (le : d ≤ k) : d ∣ clock k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clock]
    by_cases eq : d = k+1
    · rw [eq]; exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

def period := clock span

theorem period_pos : 0 < period := clock_pos span

theorem period_six : 6 ∣ period :=
  divides span 6 (by decide) (Nat.le_trans (by decide) early)

theorem period_even : period%2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 6) period_six)

theorem move (h : Entry j m v) (eq : m%period = n%period) : Entry j n v := by
  obtain ⟨d,pos,le,w,lt,a,rem,e⟩ := h
  have dvd : d ∣ period := divides span d pos le
  refine ⟨d,pos,le,w,lt,a,?_,e⟩
  rw [rem,← Nat.mod_mod_of_dvd m dvd,eq,Nat.mod_mod_of_dvd n dvd]

theorem same (pal : j=2 ∨ j=3) (lo : start ≤ m) (hi : start ≤ n)
    (om : m%2=1) (on' : n%2=1) (eq : m%period = n%period) :
    Peak.value j m = Peak.value j n :=
  Int.le_antisymm (realise pal hi (move (attain pal lo om) eq))
    (realise pal lo (move (attain pal hi on') eq.symm))

def Result (m : Nat) (r : Int) : Prop :=
  ∃ a b, Sample 2 m a ∧ Sample 3 m b ∧ r = 3*b - a - 112

theorem arithmetic (m : Nat) :
    errorNum (gap 18) 2 3 m = 3*Peak.value 3 m - Peak.value 2 m - 112 := by
  unfold errorNum gap heightMax Peak.value Upper.score
  rw [if_pos rfl,if_neg (by decide : ¬ (3 : Nat) = 2)]
  omega

theorem result (odd : m%2=1) : Result m v ↔ v = errorNum (gap 18) 2 3 m := by
  unfold Result
  simp only [sample (j := 2) (.inl rfl) odd,sample (j := 3) (.inr rfl) odd,arithmetic]
  simp

theorem error_same (lo : start ≤ m) (hi : start ≤ n) (om : m%2=1) (on' : n%2=1)
    (eq : m%period = n%period) :
    errorNum (gap 18) 2 3 m = errorNum (gap 18) 2 3 n := by
  rw [arithmetic,arithmetic,same (.inr rfl) lo hi om on' eq,same (.inl rfl) lo hi om on' eq]

/-- Unconditional period with an explicit transient bound. -/
theorem periodic : PeriodFrom (gap 18) 2 3 start period := by
  intro m lo odd
  have even := period_even
  exact error_same (by omega) lo (by omega) odd (Nat.add_mod_right _ _)

end Strip.Residues
