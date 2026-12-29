import Strip.ChainRelease
import Strip.TurnRow

/-!
# Centre paths and concrete row blocks at width eighteen

A panel has rows numbered from zero up to and including its final index.
Each group has two prescribed flank colours. The centre remains free.
An edit must keep the ordered endpoint pairs and preserve the presence
of a change in each column in both directions. This makes the same
substitution sound for ordinary completions and exterior releases.
-/
namespace Strip.ChainPanel
open Grid TurnRow

abbrev Panel := Nat → Fin 6 → Fin 4 × Fin 4
abbrev Phase := Fin 6 → Bool
abbrev Board := List (Pins 18)

structure Valid (α : Fin 4) (p : Phase) (X : Panel) (n : Nat) : Prop where
  alt : ∀ i : Fin 6, ChainRelease.Alternating n α (p i) (fun t => X t i)
  across : ∀ t, t ≤ n → ∀ i j : Fin 6, i.val+1=j.val → (X t i).2 ≠ (X t j).1
  along : ∀ t, t < n → ∀ i : Fin 6,
    (X t i).1 ≠ (X (t+1) i).1 ∧ (X t i).2 ≠ (X (t+1) i).2
  sides : ∀ t, t < n → ∀ i : Fin 6,
    (i.val = 0 ∨ i.val+1 = 6) → X t i = (X (t+1) i).swap

structure Equivalent (X Y : Panel) (n m : Nat) : Prop where
  first : ∀ i, X 0 i = Y 0 i
  last : ∀ i, X n i = Y m i
  varies : ∀ i, ChainRelease.Varied n (fun t => X t i) ↔ ChainRelease.Varied m (fun t => Y t i)
  parity : n%2=m%2

def row (X : Panel) (t : Nat) : Pins 18 :=
  put (fun i => some (X t i).1) (fun _ => none) (fun i => some (X t i).2)

def rows (X : Panel) (n : Nat) : Board :=
  (List.range (n+1)).map (row X)

@[simp] theorem length (X : Panel) (n : Nat) : (rows X n).length = n+1 := by
  simp [rows]

theorem loc {n t : Nat} (u s : Board) (X : Panel) (le : t ≤ n) :
    (u ++ rows X n ++ s)[u.length+t]? = some (row X t) := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length]; omega)]
  rw [List.getElem?_eq_getElem (by rw [length]; omega)]
  simp [rows]

@[simp] theorem rowL (X : Panel) (t : Nat) (i : Fin 6) :
    row X t (L i) = some (X t i).1 := putL _ _ _ i
@[simp] theorem rowC (X : Panel) (t : Nat) (i : Fin 6) :
    row X t (C i) = none := putC _ _ _ i
@[simp] theorem rowR (X : Panel) (t : Nat) (i : Fin 6) :
    row X t (R i) = some (X t i).2 := putR _ _ _ i

end Strip.ChainPanel
