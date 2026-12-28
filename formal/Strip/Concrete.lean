import Std

/-!
# Exact arithmetic of framed-strip gaps on odd heights

The functions below are the closed formulas in docs/EXACT_PERIODS-2026-12-28.md
and the linked width-specific notes. Each argument is the number of rows.
All arithmetic is in the integers, with Euclidean division for the floors.
Only odd inputs at least 3 have a combinatorial interpretation.

The theorems are about *all* odd heights, including all possible alternate
periods and starts. Each combination of width and budget that uses a search
to establish a formula still needs that separate combinatorial input.
'Profile.transfer' states the precise implication for a gap from another model.
-/

namespace Strip.Concrete

/-- The numerator of the error after multiplying by the positive denominator. -/
def errorNum (f : Nat → Int) (a b : Nat) (m : Nat) : Int :=
  (b : Int) * f m - (a : Int) * m

/-- Height periods count rows, hence the parity requirement on the shift
is imposed separately in 'Profile'. -/
def PeriodFrom (f : Nat → Int) (a b B t : Nat) : Prop :=
  ∀ m : Nat, B ≤ m → m % 2 = 1 → errorNum f a b (m + t) = errorNum f a b m

/-- The two conditions on the right classify *all* legal starts and shifts.
In particular neither postponing the start nor enlarging the shift can lower
the other minimum. The 'step' field also gives the unscaled increment. -/
structure Profile (f : Nat → Int) (a b M P G : Nat) : Prop where
  valid : 3 ≤ M ∧ M % 2 = 1 ∧ 0 < P ∧ P % 2 = 0 ∧ 0 < b
  rate : (b : Int) * G = (a : Int) * P
  step : ∀ m : Nat, M ≤ m → m % 2 = 1 → f (m + P) = f m + G
  periods : ∀ B t : Nat, 3 ≤ B → B % 2 = 1 → 0 < t → t % 2 = 0 →
    (PeriodFrom f a b B t ↔ M ≤ B ∧ P ∣ t)

/-- A legal shift can be iterated any number of times. -/
theorem multiple {f : Nat → Int} {a b M P : Nat}
    (hp : PeriodFrom f a b M P) (even : P % 2 = 0) (q m : Nat)
    (hm : M ≤ m) (ho : m % 2 = 1) :
    errorNum f a b (m + P * q) = errorNum f a b m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : (P * q) % 2 = 0 := by rw [Nat.mul_mod, even]; simp
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (hp (m + P * q) (by omega) (by omega)).trans ih

/-- If the two shifts agree on a common tail and the proposed period fails
at M−2, no positive even shift can work already at M−2. Compare the four
corners h, h+P, h+t, h+P+t. -/
theorem certify {f : Nat → Int} {a b M P G : Nat}
    (legal : 3 ≤ M ∧ M % 2 = 1 ∧ 0 < P ∧ P % 2 = 0 ∧ 0 < b)
    (rate : (b : Int) * G = (a : Int) * P)
    (step : ∀ m : Nat, M ≤ m → m % 2 = 1 → f (m + P) = f m + G)
    (last : M = 3 ∨ ∃ h : Nat, h + 2 = M ∧ h % 2 = 1 ∧
      errorNum f a b h ≠ errorNum f a b (h + P))
    (necessary : ∀ B t : Nat, 3 ≤ B → B % 2 = 1 → 0 < t → t % 2 = 0 →
      PeriodFrom f a b B t → P ∣ t) :
    Profile f a b M P G := by
  have ep := legal.2.2.2.1
  have base : PeriodFrom f a b M P := by
    intro m hm ho
    unfold errorNum
    rw [step m hm ho, Int.natCast_add, Int.mul_add, Int.mul_add, rate]
    omega
  refine ⟨legal, rate, step, ?_⟩
  intro B t hB oB ht et
  constructor
  · intro hp
    refine ⟨?_, necessary B t hB oB ht et hp⟩
    rcases last with hstart | ⟨h, hM, odd, bad⟩
    · omega
    · by_cases le : M ≤ B
      · exact le
      · have e₁ := hp h (by omega) odd
        have e₂ := hp (h + P) (by omega) (by omega)
        have e₃ := base (h + t) (by omega) (by omega)
        rw [show h + t + P = h + P + t by omega] at e₃
        exact False.elim (bad ((e₁.symm.trans e₃.symm).trans e₂))
  · rintro ⟨hMB, q, rfl⟩
    intro m hm ho
    exact multiple base ep q m (by omega) ho

/-- Transfer to any other integer gap, using equality only on legal inputs. -/
theorem Profile.transfer {f actual : Nat → Int} {a b M P G : Nat}
    (h : Profile f a b M P G)
    (formula : ∀ m : Nat, 3 ≤ m → m % 2 = 1 → actual m = f m) :
    Profile actual a b M P G := by
  have hM := h.valid.1
  have hp := h.valid.2.2.2.1
  refine ⟨h.valid, h.rate, ?_, ?_⟩
  · intro m ge odd
    rw [formula (m + P) (by omega) (by omega), formula m (by omega) odd]
    exact h.step m ge odd
  · intro B t ge odd ht et
    rw [← h.periods B t ge odd ht et]
    constructor <;> intro per m hm om <;> have v := per m hm om
    · unfold errorNum at v
      rw [formula (m + t) (by omega) (by omega), formula m (by omega) om] at v
      exact v
    · unfold errorNum
      rw [formula (m + t) (by omega) (by omega), formula m (by omega) om]
      exact v

/-! ## The explicit gap formulas

All finite corrections are written directly. In a conditional expression
only the indicated exceptional heights take the special values. -/

def gap3 (m : Nat) : Int :=
  if m = 3 then 1 else (m : Int) - 4

def gap4 (m : Nat) : Int :=
  (if m % 3 = 0 then 0 else 2) -
    (if m = 5 then 2 else if m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 then 1 else 0)

def gap5 (m : Nat) : Int :=
  (m : Int) - 2 - 4 * ↑(m / 22) -
    (if m % 22 = 5 then 1 else if 7 ≤ m % 22 then 4 else 0)

def gap6 (m : Nat) : Int :=
  if m = 3 then 0 else
    2 * (↑(m / 3) : Int) + 4 * ↑(m % 3) - 6 - (if m % 3 = 2 then 2 else 0)

def gap7 (m : Nat) : Int :=
  if m = 3 then 3 else (2 * (m : Int) - 1) / 7

def gap8 (m : Nat) : Int :=
  if m = 3 ∨ m = 9 then 0 else
    ((m : Int) + (if m % 6 = 1 then -1 else if m % 6 = 3 then -15 else 7)) / 3

def gap9 (m : Nat) : Int :=
  if m = 3 then 5 else if m = 5 then 3 else
    (m : Int) - 3 - (if m = 13 then 4 else if m = 7 ∨ m = 15 ∨ m = 23 then 2 else 0)

def gap10 (m : Nat) : Int :=
  if m < 17 then
    match m with
    | 5 => 6
    | 7 => 3
    | 11 | 13 => 4
    | _ => 0
  else (2 * (m : Int) + 8) / 7 - (if m % 3 = 0 then 6 else 0)

/-- The complete odd residue table for H₂(m,11), before the three exceptions. -/
def b11 : Nat → Int
  | 1 => 2   | 3 => 15   | 5 => 25   | 7 => 42   | 9 => 53
  | 11 => 63 | 13 => 82  | 15 => 92  | 17 => 102 | 19 => 114
  | 21 => 124 | 23 => 142 | 25 => 152 | 27 => 163 | 29 => 182
  | 31 => 192 | 33 => 202 | 35 => 214 | 37 => 224 | 39 => 242
  | 41 => 252 | 43 => 263 | 45 => 282 | 47 => 292 | 49 => 302
  | 51 => 313 | 53 => 323 | 55 => 342 | 57 => 352 | _ => 0

def gap11 (m : Nat) : Int :=
  46 * (↑(m / 58) : Int) + 7 * ↑(m % 58) - 4 - b11 (m % 58) +
    (if m = 3 then 5 else if m = 5 ∨ m = 11 then -1 else
     if m = 9 then 2 else if m = 15 then 1 else 0)

def gap12 (m : Nat) : Int :=
  if m < 13 then
    match m with
    | 5 => 8
    | 7 => 3
    | 11 => 9
    | _ => 0
  else 2 * (↑(m / 3) : Int) + 8 * ↑(m % 3) - 9 - (if m % 3 = 2 then 2 else 0)

def gap13 (m : Nat) : Int :=
  if m < 11 then
    match m with
    | 3 => 9
    | 5 => 7
    | 7 => 3
    | _ => 6
  else ((m : Int) + 1) / 3 +
    (if m ≤ 39 ∨ m = 43 ∨ m = 45 ∨ m = 49 then 1 else 0) +
    (if m = 13 ∨ m = 15 ∨ m = 19 ∨ m = 21 ∨ m = 25 then 1 else 0) +
    (if m = 15 then 1 else 0)

def gap15 (m : Nat) : Int :=
  if m = 3 then 11 else if m = 5 then 9 else (m : Int) - 1 +
    (if m = 9 then 2 else 0) -
    (if m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63 then 2 else
     if m = 13 ∨ m = 41 then 4 else if m = 19 then 6 else 0)

def gap18 (m : Nat) : Int :=
  if m = 3 then 0 else if m = 5 then 10 else
    2 * (↑(m / 3) : Int) + 12 * ↑(m % 3) - 12 - (if m % 3 = 2 then 2 else 0) +
    (if m = 7 then 1 else if m = 9 then 6 else if m = 15 then 2 else 0) -
    (if m = 11 then 6 else if m = 17 then 4 else if m = 23 then 2 else 0)

/-! ## Periods in rows

'certify' reduces each claim to four checks. The first two are exact
numerical equalities or inequalities. We next prove the shift for a symbolic
height and exhibit the final failure of this shift. Finally the equality
of the scaled errors gives a divisibility test. At widths 4 and 10 we use
the odd multiple of 3 given by 6B+21 to detect the additional factor 3. -/

theorem width3 : Profile gap3 1 1 5 2 2 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap3,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m + 2 = 3) by omega)]
    omega
  · exact Or.inr ⟨3, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    exact Nat.dvd_of_mod_eq_zero et

theorem width4 : Profile gap4 0 1 19 6 0 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap4,
      if_neg (show ¬ (m = 5) by omega),
      if_neg (show ¬ (m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17) by omega),
      if_neg (show ¬ (m + 6 = 5) by omega),
      if_neg (show ¬ (m + 6 = 7 ∨ m + 6 = 11 ∨ m + 6 = 13 ∨ m + 6 = 17) by omega),
      show (m + 6) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨17, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    let m := 6 * B + 21
    have h : B ≤ m ∧ 19 ≤ m ∧ m % 2 = 1 ∧ m % 3 = 0 := by dsimp [m]; omega
    have le := hp m h.1 h.2.2.1
    unfold errorNum at le
    by_cases c : (m + t) % 3 = 0
    · omega
    · simp only [gap4,
        if_neg (show ¬ (m = 5) by omega),
        if_neg (show ¬ (m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17) by omega),
        if_neg (show ¬ (m + t = 5) by omega),
        if_neg (show ¬ (m + t = 7 ∨ m + t = 11 ∨ m + t = 13 ∨ m + t = 17) by omega),
        if_pos h.2.2.2, if_neg c] at le
      omega

theorem width5 : Profile gap5 9 11 3 22 18 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap5,
      show (m + 22) % 22 = m % 22 by omega]
    omega
  · exact Or.inl rfl
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width6 : Profile gap6 2 3 5 6 4 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap6,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m + 6 = 3) by omega),
      show (m + 6) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨3, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width7 : Profile gap7 2 7 5 14 4 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap7,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m + 14 = 3) by omega)]
    omega
  · exact Or.inr ⟨3, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width8 : Profile gap8 1 3 11 6 2 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap8,
      if_neg (show ¬ (m = 3 ∨ m = 9) by omega),
      if_neg (show ¬ (m + 6 = 3 ∨ m + 6 = 9) by omega),
      show (m + 6) % 6 = m % 6 by omega]
    omega
  · exact Or.inr ⟨9, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width9 : Profile gap9 1 1 25 2 2 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap9,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m = 5) by omega),
      if_neg (show ¬ (m = 13) by omega),
      if_neg (show ¬ (m = 7 ∨ m = 15 ∨ m = 23) by omega),
      if_neg (show ¬ (m + 2 = 3) by omega),
      if_neg (show ¬ (m + 2 = 5) by omega),
      if_neg (show ¬ (m + 2 = 13) by omega),
      if_neg (show ¬ (m + 2 = 7 ∨ m + 2 = 15 ∨ m + 2 = 23) by omega)]
    omega
  · exact Or.inr ⟨23, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    exact Nat.dvd_of_mod_eq_zero et

theorem width10 : Profile gap10 2 7 17 42 12 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap10,
      if_neg (show ¬ (m < 17) by omega),
      if_neg (show ¬ (m + 42 < 17) by omega),
      show (m + 42) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨15, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    let m := 6 * B + 21
    have h : B ≤ m ∧ 19 ≤ m ∧ m % 2 = 1 ∧ m % 3 = 0 := by dsimp [m]; omega
    have le := hp m h.1 h.2.2.1
    unfold errorNum at le
    by_cases c : (m + t) % 3 = 0
    · omega
    · simp only [gap10,
        if_neg (show ¬ (m < 17) by omega),
        if_neg (show ¬ (m + t < 17) by omega),
        if_pos h.2.2.2, if_neg c] at le
      omega

theorem width11 : Profile gap11 23 29 17 58 46 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap11,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m = 5 ∨ m = 11) by omega),
      if_neg (show ¬ (m = 9) by omega),
      if_neg (show ¬ (m = 15) by omega),
      if_neg (show ¬ (m + 58 = 3) by omega),
      if_neg (show ¬ (m + 58 = 5 ∨ m + 58 = 11) by omega),
      if_neg (show ¬ (m + 58 = 9) by omega),
      if_neg (show ¬ (m + 58 = 15) by omega),
      show (m + 58) % 58 = m % 58 by omega]
    omega
  · exact Or.inr ⟨15, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width12 : Profile gap12 2 3 13 6 4 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap12,
      if_neg (show ¬ (m < 13) by omega),
      if_neg (show ¬ (m + 6 < 13) by omega),
      show (m + 6) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨11, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width13 : Profile gap13 1 3 51 6 2 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap13,
      if_neg (show ¬ (m < 11) by omega),
      if_neg (show ¬ (m ≤ 39 ∨ m = 43 ∨ m = 45 ∨ m = 49) by omega),
      if_neg (show ¬ (m = 13 ∨ m = 15 ∨ m = 19 ∨ m = 21 ∨ m = 25) by omega),
      if_neg (show ¬ (m = 15) by omega),
      if_neg (show ¬ (m + 6 < 11) by omega),
      if_neg (show ¬ (m + 6 ≤ 39 ∨ m + 6 = 43 ∨ m + 6 = 45 ∨ m + 6 = 49) by omega),
      if_neg (show ¬ (m + 6 = 13 ∨ m + 6 = 15 ∨ m + 6 = 19 ∨ m + 6 = 21 ∨ m + 6 = 25) by omega),
      if_neg (show ¬ (m + 6 = 15) by omega)]
    omega
  · exact Or.inr ⟨49, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width15 : Profile gap15 1 1 65 2 2 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap15,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m = 5) by omega),
      if_neg (show ¬ (m = 9) by omega),
      if_neg (show ¬ (m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63) by omega),
      if_neg (show ¬ (m = 13 ∨ m = 41) by omega),
      if_neg (show ¬ (m = 19) by omega),
      if_neg (show ¬ (m + 2 = 3) by omega),
      if_neg (show ¬ (m + 2 = 5) by omega),
      if_neg (show ¬ (m + 2 = 9) by omega),
      if_neg (show ¬ (m + 2 = 7 ∨ m + 2 = 21 ∨ m + 2 = 35 ∨ m + 2 = 63) by omega),
      if_neg (show ¬ (m + 2 = 13 ∨ m + 2 = 41) by omega),
      if_neg (show ¬ (m + 2 = 19) by omega)]
    omega
  · exact Or.inr ⟨63, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    exact Nat.dvd_of_mod_eq_zero et

theorem width18 : Profile gap18 2 3 25 6 4 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [gap18,
      if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m = 5) by omega),
      if_neg (show ¬ (m = 7) by omega),
      if_neg (show ¬ (m = 9) by omega),
      if_neg (show ¬ (m = 15) by omega),
      if_neg (show ¬ (m = 11) by omega),
      if_neg (show ¬ (m = 17) by omega),
      if_neg (show ¬ (m = 23) by omega),
      if_neg (show ¬ (m + 6 = 3) by omega),
      if_neg (show ¬ (m + 6 = 5) by omega),
      if_neg (show ¬ (m + 6 = 7) by omega),
      if_neg (show ¬ (m + 6 = 9) by omega),
      if_neg (show ¬ (m + 6 = 15) by omega),
      if_neg (show ¬ (m + 6 = 11) by omega),
      if_neg (show ¬ (m + 6 = 17) by omega),
      if_neg (show ¬ (m + 6 = 23) by omega),
      show (m + 6) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨23, by decide, by decide, by decide⟩
  · intro B t hB oB ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega


/-! ## Partial results for widths 14 and 16

The next two profiles concern H₂, not the gap. The last theorem about Δ
only assumes the established peak characterization for H₃ at width 14.
-/

def eta14 (r : Nat) : Int :=
  if r = 1 then -20 else if r = 3 then 6 else -40

def two14 (m : Nat) : Int :=
  (26 * (m : Int) + eta14 (m % 6)) / 3 + (if m = 11 then 1 else 0)

def two16 (m : Nat) : Int :=
  10 * (m : Int) - 8 + (if m % 3 = 0 then 10 else 0) - (if m = 5 then 7 else 0)

theorem width14_two : Profile two14 26 3 13 6 52 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [two14,
      if_neg (show ¬ (m = 11) by omega),
      if_neg (show ¬ (m + 6 = 11) by omega),
      show (m + 6) % 6 = m % 6 by omega]
    omega
  · exact Or.inr ⟨11, by decide, by decide, by decide⟩
  · intro B t _hB oB _ht et hp
    have eq := hp B (by omega) oB
    unfold errorNum at eq
    omega

theorem width16_two : Profile two16 10 1 7 6 60 := by
  refine certify (by decide) (by decide) ?_ ?_ ?_
  · intro m hm _ho
    simp only [two16,
      if_neg (show ¬ (m = 5) by omega),
      if_neg (show ¬ (m + 6 = 5) by omega),
      show (m + 6) % 3 = m % 3 by omega]
    omega
  · exact Or.inr ⟨5, by decide, by decide, by decide⟩
  · intro B t _hB _oB _ht et hp
    let m := 6 * B + 9
    have h : B ≤ m ∧ 9 ≤ m ∧ m % 2 = 1 ∧ m % 3 = 0 := by dsimp [m]; omega
    have eq := hp m h.1 h.2.2.1
    unfold errorNum at eq
    by_cases c : (m + t) % 3 = 0
    · omega
    · simp only [two16,
        if_neg (show ¬ (m = 5) by omega),
        if_neg (show ¬ (m + t = 5) by omega),
        if_pos h.2.2.2, if_neg c] at eq
      omega

/-- A period of the gap error at width 14 gives 6 ∣ t by integrality.
This also makes t a period of the two-colour error. Adding both identities
preserves the three-colour error, hence every sufficiently large peak. -/
theorem width14_dvd (delta h₃ : Nat → Int)
    (gap : ∀ m : Nat, 15 ≤ m → m % 2 = 1 → delta m = h₃ m - two14 m)
    (peaks : ∀ m : Nat, 15 ≤ m → m % 2 = 1 →
      (h₃ m - 9 * (m : Int) = -3 ↔ m % 12 = 3))
    (B t : Nat) (ht : 0 < t) (et : t % 2 = 0)
    (hp : PeriodFrom delta 1 3 B t) : 12 ∣ t := by
  let m := 12 * B + 15
  have h : B ≤ m ∧ 15 ≤ m ∧ m % 2 = 1 ∧ m % 12 = 3 := by dsimp [m]; omega
  have hnext : 15 ≤ m + t ∧ (m + t) % 2 = 1 := by omega
  have e := hp m h.1 h.2.2.1
  unfold errorNum at e
  have div6 : 6 ∣ t := by omega
  have hp₂ := (width14_two.periods 13 t (by decide) (by decide) ht et).mpr
    ⟨by decide, div6⟩
  have e₂ := hp₂ m (by omega) h.2.2.1
  unfold errorNum at e₂
  have d₁ := gap m h.2.1 h.2.2.1
  have d₂ := gap (m + t) hnext.1 hnext.2
  have pk := (peaks m h.2.1 h.2.2.1).mpr h.2.2.2
  have pk' : h₃ (m + t) - 9 * ((m + t : Nat) : Int) = -3 := by omega
  have r := (peaks (m + t) hnext.1 hnext.2).mp pk'
  omega

/-! ## A single statement for the complete formula table -/

/-- Width, closed gap, slope numerator, denominator, onset, period and increment.
Each constructor records a row of the published table, without asserting that
the gap is attained on the board. -/
inductive ClosedForm : Nat → (Nat → Int) → Nat → Nat → Nat → Nat → Nat → Prop where
  | n3 : ClosedForm 3 gap3 1 1 5 2 2
  | n4 : ClosedForm 4 gap4 0 1 19 6 0
  | n5 : ClosedForm 5 gap5 9 11 3 22 18
  | n6 : ClosedForm 6 gap6 2 3 5 6 4
  | n7 : ClosedForm 7 gap7 2 7 5 14 4
  | n8 : ClosedForm 8 gap8 1 3 11 6 2
  | n9 : ClosedForm 9 gap9 1 1 25 2 2
  | n10 : ClosedForm 10 gap10 2 7 17 42 12
  | n11 : ClosedForm 11 gap11 23 29 17 58 46
  | n12 : ClosedForm 12 gap12 2 3 13 6 4
  | n13 : ClosedForm 13 gap13 1 3 51 6 2
  | n15 : ClosedForm 15 gap15 1 1 65 2 2
  | n18 : ClosedForm 18 gap18 2 3 25 6 4

/-- All thirteen arithmetic theorems in one finite case split. -/
theorem allProfiles {n : Nat} {f : Nat → Int} {a b M P G : Nat}
    (entry : ClosedForm n f a b M P G) : Profile f a b M P G := by
  cases entry with
  | n3 => exact width3
  | n4 => exact width4
  | n5 => exact width5
  | n6 => exact width6
  | n7 => exact width7
  | n8 => exact width8
  | n9 => exact width9
  | n10 => exact width10
  | n11 => exact width11
  | n12 => exact width12
  | n13 => exact width13
  | n15 => exact width15
  | n18 => exact width18

/-- H₂ and H₃ are indexed by height, then width. The formula hypothesis
is essential here. It contains the separate upper and lower board proofs. -/
theorem forGap {n : Nat} {f : Nat → Int} {a b M P G : Nat}
    (entry : ClosedForm n f a b M P G)
    (H₂ H₃ : Nat → Nat → Nat)
    (formula : ∀ m : Nat, 3 ≤ m → m % 2 = 1 → (H₃ m n : Int) - H₂ m n = f m) :
    Profile (fun m => (H₃ m n : Int) - H₂ m n) a b M P G :=
  (allProfiles entry).transfer formula

end Strip.Concrete
