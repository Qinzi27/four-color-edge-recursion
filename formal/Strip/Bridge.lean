import Strip.Profiles
import Strip.Upper

/-!
# Specializing both upper-bound arguments to the four maxima

A map indexed by m is the complete input to the terminal test at height m.
Thus a C++ equality reported just after rows h and h+2 has indices h+1 and
h+3 here. The map includes its phase. Both palettes have their own proof.
This module is conditional on the actual scans and their coverage, the short
upper bounds, and the lower witnesses. It does not assume any gap formula.
-/

namespace Strip.Bridge

open Grid Widths Upper

def Short (n j L : Nat) (target : Nat → Nat) : Prop :=
  ∀ m : Nat, 3 ≤ m → m < L → m%2 = 1 → optimum n j m ≤ target m

/-- The ordinary edges, seeds and the last-row predicate may all depend
on the height. In particular the last-row predicate may exclude even m. -/
def TwoScan (n L : Nat) (a b : Int) (B : Nat → Int) : Prop :=
  ∃ (State : Type) (S : Scan State) (live : Nat → State → Prop) (D : Nat → State → Int),
    Potential S a b live D B ∧
    ∀ m : Nat, L ≤ m → m%2 = 1 → Represents S n 2 m a b (B m)

/-- False denotes K=3, true denotes K=4. Each map records all costs and
the phase of its terminal test. The cost guarantee applies to every actual
minimal board, including boards using fewer than three prescribed colours. -/
def ThreeScan (n H : Nat) (budget : Int) (base : Bool → Nat) : Prop :=
  ∃ (State : Type) (maps : Bool → Nat → State) (hit : Bool → State → Prop),
    (∀ p, Closure (maps p) (hit p) H (base p) 2) ∧
    ∀ m : Nat, H ≤ m → m%2 = 1 →
      ∀ w : List (Pins n), w.length = m → (rect n 3).minimal w →
        cost n m (countWord w) ≤ budget → ∃ p, hit p (maps p m)

def bound18 (m : Nat) : Int :=
  if m%6 = 1 then -28 else if m%6 = 3 then 6 else -56

structure Evidence15 : Prop where
  prefix2 : Short 15 2 65 two15
  prefix3 : Short 15 3 11 three15
  scan2 : TwoScan 15 65 9 1 (fun _ => -7)
  scan3 : ThreeScan 15 11 23 (fun p => if p then 16 else 13)

structure Evidence18 : Prop where
  prefix2 : Short 18 2 29 two18
  prefix3 : Short 18 3 17 three18
  scan2 : TwoScan 18 29 34 3 bound18
  scan3 : ThreeScan 18 17 29 (fun p => if p then 21 else 22)

private theorem via_two {n L m limit : Nat} {a b : Int} {B : Nat → Int}
    (hn : 0 < n) (hm : 0 < m) (le : L ≤ m) (odd : m%2 = 1)
    (positive : 0 < b) (h : TwoScan n L a b B)
    (threshold : B m < score a b m (limit+1)) :
    optimum n 2 m ≤ limit := by
  obtain ⟨State, S, live, D, ok, cover⟩ := h
  exact board_potential hn (by decide) hm ok (cover m le odd) positive threshold

private theorem via_three {n H m limit : Nat} {budget : Int} {base : Bool → Nat}
    (hn : 0 < n) (hm : 0 < m) (le : H ≤ m) (odd : m%2 = 1)
    (h : ThreeScan n H budget base) (threshold : cost n m (limit+1) ≤ budget) :
    optimum n 3 m ≤ limit := by
  obtain ⟨State, maps, hit, ok, cover⟩ := h
  exact board_cost (Palette := Bool) (Map := fun _ => State) (maps := maps)
    (accept := hit) (stride := fun _ => 2) (base := base)
    hn (by decide) hm le ok threshold (cover m le odd)

theorem threshold18 (m : Nat) (le : 29 ≤ m) (odd : m%2 = 1) :
    bound18 m < score 34 3 m (two18 m+1) := by
  have e : extra18 m = 0 := by
    unfold extra18
    rw [if_neg (show m ≠ 11 by omega), if_neg (show m ≠ 17 by omega),
        if_neg (show m ≠ 23 by omega)]
  rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
  unfold bound18 score
  have r : m%3 = (m%6)%3 := (Nat.mod_mod_of_dvd m (show 3 ∣ 6 by decide)).symm
  rcases (show m%6 = 1 ∨ m%6 = 3 ∨ m%6 = 5 by omega) with h | h | h
  · rw [if_pos h, if_neg (show m%3 ≠ 2 by omega)]
    omega
  · rw [if_neg (show m%6 ≠ 1 by omega), if_pos h, if_neg (show m%3 ≠ 2 by omega)]
    omega
  · rw [if_neg (show m%6 ≠ 1 by omega), if_neg (show m%6 ≠ 3 by omega),
        if_pos (show m%3 = 2 by omega)]
    omega

theorem upper15 (h : Evidence15) : Caps 15 two15 three15 := by
  intro m ge odd
  constructor
  · by_cases small : m < 65
    · exact h.prefix2 m ge small odd
    apply via_two (by decide) (by omega) (by omega) odd (by decide) h.scan2
    have e : extra15 m = 0 := by
      unfold extra15
      rw [if_neg (show ¬ (m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63) by omega),
          if_neg (show ¬ (m = 13 ∨ m = 41) by omega), if_neg (show m ≠ 19 by omega)]
    rw [two15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
    unfold score
    omega
  · by_cases small : m < 11
    · exact h.prefix3 m ge small odd
    apply via_three (by decide) (by omega) (by omega) odd h.scan3
    rw [three15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega),
        if_neg (show m ≠ 9 by omega)]
    unfold cost
    omega

theorem upper18 (h : Evidence18) : Caps 18 two18 three18 := by
  intro m ge odd
  constructor
  · by_cases small : m < 29
    · exact h.prefix2 m ge small odd
    exact via_two (by decide) (by omega) (by omega) odd (by decide) h.scan2
      (threshold18 m (by omega) odd)
  · by_cases small : m < 17
    · exact h.prefix3 m ge small odd
    apply via_three (by decide) (by omega) (by omega) odd h.scan3
    have e : bonus18 m = 0 := by
      unfold bonus18
      rw [if_neg (show m ≠ 7 by omega), if_neg (show m ≠ 9 by omega),
          if_neg (show m ≠ 15 by omega)]
    rw [three18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
    unfold cost
    omega

theorem from_scans15 (w : Inputs) (h : Evidence15) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 15 m = Concrete.gap15 m) ∧
      Concrete.Profile (gap 15) 1 1 65 2 2 :=
  ⟨exact15 w (upper15 h), profile15 w (upper15 h)⟩

theorem from_scans18 (w : Inputs) (h : Evidence18) :
    (∀ m : Nat, 3 ≤ m → m%2 = 1 → gap 18 m = Concrete.gap18 m) ∧
      Concrete.Profile (gap 18) 2 3 25 6 4 :=
  ⟨exact18 w (upper18 h), profile18 w (upper18 h)⟩

end Strip.Bridge
