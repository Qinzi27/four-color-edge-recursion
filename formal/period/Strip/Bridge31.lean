import Strip.Probes
import Strip.CutClauses
import Strip.PrefixFees
import Strip.WholeBudget

/-! Two ends and a variable length middle. No height enters the finite test. -/
namespace Strip.Bridge31
open CornerCost PaletteWindow MaskWindow CutClauses

def edge (X : Bits) (i j : Nat) := X i j = true ∧ X (i+1) j = true

def clear (X : Bits) (j : Nat) :=
  X 11 (j-1) ≠ true ∧ X 11 (j+1) ≠ true

def total (p : Nat → Nat) (n : Nat) := ((List.range' 1 n).map p).sum

structure Link (X Y : Bits) (d : Fin 4) (V W : Paint) (p : Nat → Nat) (h : Nat → Prop) : Prop where
  bill : WholeBudget.Bounds (half X false) (half X true)
    (half Y false) (half Y true) (total p 18)
  front : ∀ i, 2 ≤ i → i ≤ 11 → ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ edge X i j
  back : ∀ i, 2 ≤ i → i ≤ 11 → ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ edge Y i j
  across : ∀ j, 2 ≤ j → j ≤ 16 → h j ∨ ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ (Hit X i j ∨ Hit Y i j)
  left : ¬ h 0
  right : ¬ h 18
  zero : ∀ j, 1 ≤ j → j ≤ 18 → p j = 0 →
    (h (j-1) ↔ h j) ∧ (edge X 11 j ↔ edge Y 11 j)
  parity : ∀ j, 2 ≤ j → j ≤ 17 → edge X 11 j → edge Y 11 j →
    p j ≤ 1 → (p j = 0 ∨ clear X j ∧ clear Y j) → (V 11 j = d ↔ W 11 j ≠ d)

def Denial : Prop :=
  ∀ (X Y : Bits) (d : Fin 4) (C E : Bits) (P A Q H V R B S G W : Paint)
    (p : Nat → Nat) (h : Nat → Prop),
    Valid X 7 9 → Valid Y 13 13 → (d = 0 ∨ d = 3) →
    Rules d X C P A H V → Rules d Y E R B G W →
    Probes C P A Q → Probes E R B S → Link X Y d V W p h → False

private theorem sumTail (s : List Nat) (a : Nat) : (s ++ [a]).sum = s.sum+a := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem step (p : Nat → Nat) (n k b : Nat) :
    k ≤ total p n → b ≤ p (n+1) → ¬ k+b ≤ total p (n+1) → False := by
  unfold total
  rw [show List.range' 1 (n+1) = List.range' 1 n ++ [n+1] by
    rw [← List.range'_append,Nat.one_mul]; simp [Nat.add_comm]]
  simp only [List.map_append,List.map_cons,List.map_nil,sumTail]
  omega

theorem limit (a b c d e i j k l r : Nat) (q : WholeBudget.Bounds a b c d e)
    (sum : i+j+k+l+r=8) : 6+i ≤ a → 6+j ≤ b → 6+k ≤ c → 6+l ≤ d → r ≤ e → False := by
  have := q.total
  omega

theorem order (a b c d e i : Nat) (q : WholeBudget.Bounds a b c d e) :
    i ≤ a → ¬ i ≤ b → False := by have := q.halves; omega

theorem small (a b c d e i : Nat) (q : WholeBudget.Bounds a b c d e) :
    i ≤ a → 16-i ≤ b → False := by have := q.first; omega

theorem six (X : Bits) (a b : Nat) (v : Valid X a b) (s : Bool) :
    ¬ 6 ≤ PrefixFees.paid X s 99 → False := by
  rw [PrefixFees.total]; cases s
  · exact fun no => no v.first.1
  · exact fun no => no v.last.1

theorem start (p : Nat → Nat) (n : Nat) : n+1 ≤ total p 0 → False := by simp [total]

theorem carry (p : Nat → Nat) (n k : Nat) :
    k ≤ total p n → ¬ k ≤ total p (n+1) → False :=
  fun t no => step p n k 0 t (Nat.zero_le _) no

theorem one (X : Bits) (i j : Nat) : edge X i j → ¬ X i j = true → False :=
  fun yes no => no yes.1

theorem two (X : Bits) (i j : Nat) : edge X i j → ¬ X (i+1) j = true → False :=
  fun yes no => no yes.2

theorem flipZero (p : Nat) (a b : Prop) (ok : p=0 → (a ↔ b)) :
    (a → ¬ b → ¬ 1 ≤ p → False) ∧ (b → ¬ a → ¬ 1 ≤ p → False) :=
  ⟨fun t no small => no ((ok (by omega)).mp t),fun t no small => no ((ok (by omega)).mpr t)⟩

theorem along (X : Bits) (i : Nat) (w : ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ edge X i j)
    (a1 : ¬ edge X i 1)
    (a2 : ¬ edge X i 2)
    (a3 : ¬ edge X i 3)
    (a4 : ¬ edge X i 4)
    (a5 : ¬ edge X i 5)
    (a6 : ¬ edge X i 6)
    (a7 : ¬ edge X i 7)
    (a8 : ¬ edge X i 8)
    (a9 : ¬ edge X i 9)
    (a10 : ¬ edge X i 10)
    (a11 : ¬ edge X i 11)
    (a12 : ¬ edge X i 12)
    (a13 : ¬ edge X i 13)
    (a14 : ¬ edge X i 14)
    (a15 : ¬ edge X i 15)
    (a16 : ¬ edge X i 16)
    (a17 : ¬ edge X i 17)
    (a18 : ¬ edge X i 18) : False := by
  obtain ⟨j,l,u,g⟩ := w
  have : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem across (X Y : Bits) (h : Nat → Prop) (j : Nat)
    (w : h j ∨ ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ (Hit X i j ∨ Hit Y i j)) (no : ¬ h j)
    (a1 : ¬ Hit X 1 j) (b1 : ¬ Hit Y 1 j)
    (a2 : ¬ Hit X 2 j) (b2 : ¬ Hit Y 2 j)
    (a3 : ¬ Hit X 3 j) (b3 : ¬ Hit Y 3 j)
    (a4 : ¬ Hit X 4 j) (b4 : ¬ Hit Y 4 j)
    (a5 : ¬ Hit X 5 j) (b5 : ¬ Hit Y 5 j)
    (a6 : ¬ Hit X 6 j) (b6 : ¬ Hit Y 6 j)
    (a7 : ¬ Hit X 7 j) (b7 : ¬ Hit Y 7 j)
    (a8 : ¬ Hit X 8 j) (b8 : ¬ Hit Y 8 j)
    (a9 : ¬ Hit X 9 j) (b9 : ¬ Hit Y 9 j)
    (a10 : ¬ Hit X 10 j) (b10 : ¬ Hit Y 10 j)
    (a11 : ¬ Hit X 11 j) (b11 : ¬ Hit Y 11 j) : False := by
  obtain ⟨i,l,u,g⟩ := w.resolve_left no
  have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases g with g|g <;> contradiction

theorem force (d : Fin 4) (allowed : d=0 ∨ d=3) :
    (¬ d=3 → d=0) ∧ (d=3 → d=3) := ⟨allowed.resolve_right,id⟩

theorem oppose (X Y : Bits) (d : Fin 4) (V W : Paint) (p : Nat → Nat)
    (h : Nat → Prop) (l : Link X Y d V W p h) (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 17)
    (c : Fin 4) (U : Prop) (same : U → d = c) :
    let f := V 11 j = c
    let g := W 11 j = c
    let z := edge X 11 j → edge Y 11 j → ¬ 1 ≤ p j →
      U → ((f → g → False) ∧ (¬ f → ¬ g → False))
    let o := edge X 11 j → edge Y 11 j → ¬ 2 ≤ p j →
      X 11 (j-1) ≠ true → X 11 (j+1) ≠ true → Y 11 (j-1) ≠ true → Y 11 (j+1) ≠ true →
      U → ((f → g → False) ∧ (¬ f → ¬ g → False))
    z ∧ o := by
  have pair (x : edge X 11 j) (y : edge Y 11 j)
      (a : p j ≤ 1) (b : p j = 0 ∨ clear X j ∧ clear Y j) (u : U) :
      (V 11 j = c → W 11 j = c → False) ∧ (V 11 j ≠ c → W 11 j ≠ c → False) := by
    rw [← same u]
    have e := l.parity j lo hi x y a b
    exact ⟨e.mp, fun no bad => no (e.mpr bad)⟩
  exact ⟨fun x y n => pair x y (by omega) (.inl (by omega)),
    fun x y n a b c d => pair x y (by omega) (.inr ⟨⟨a,b⟩,⟨c,d⟩⟩)⟩

end Strip.Bridge31
