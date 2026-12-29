import Strip.ShortWord

/-!
# Why deleting just one consecutive pair per column can fail

A word of length fifteen in which each interior group makes one
two-edge excursion. The four excursions move left across the board.
The three horizontal seams force successively earlier deletions.
After the third seam there is no eligible ordinary choice left.
This is a statement about the abstract language only.
-/
namespace Strip.ShortExample
open Truncate ShortWord

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def excursion (t i : Nat) :=
  decide (1 ≤ i ∧ i ≤ 4 ∧ (t + 3*i = 14 ∨ t + 3*i = 15))

def lhs : Letters := fun t i =>
  if excursion t i && decide (t%2 ≠ i%2) then 2 else if t%2 = 0 then 0 else 1

def rhs : Letters := fun t i =>
  if excursion t i && decide (t%2 = i%2) then 2 else if t%2 = 0 then 1 else 0

def frozen (i : Nat) : Bool := decide (i%2 = 0)

private instance allD (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    Decidable (all P n) := by
  induction n with
  | zero => exact isTrue trivial
  | succ n ih =>
    letI : Decidable (all P n) := ih
    rw [all]
    infer_instance

private instance flipD (i t u : Nat) :
    Decidable (Truncate.flip lhs rhs i t u) := by unfold Truncate.flip; infer_instance

private instance stepD (i j t u : Nat) :
    Decidable (step lhs rhs frozen i j t u) := by unfold step; infer_instance

private instance okD (i c : Nat) :
    Decidable (ok lhs rhs frozen i c) := by unfold ok; infer_instance

private instance fitsD (i j c d : Nat) :
    Decidable (fits lhs rhs i j c d) := by unfold fits; infer_instance

theorem valid : input lhs rhs frozen := by
  unfold input groups pairs
  decide

private theorem first : ∀ c : Fin 12, ok lhs rhs frozen 1 c.val → c.val ≤ 8 := by decide

private theorem next : ∀ c : Fin 9, ∀ d : Fin 12,
    ok lhs rhs frozen 2 d.val → fits lhs rhs 1 2 c.val d.val → d.val ≤ 5 := by decide

private theorem third : ∀ c : Fin 6, ∀ d : Fin 12,
    ok lhs rhs frozen 3 d.val → fits lhs rhs 2 3 c.val d.val → d.val ≤ 2 := by decide

private theorem last : ∀ c : Fin 3, ∀ d : Fin 12,
    ok lhs rhs frozen 4 d.val → ¬fits lhs rhs 3 4 c.val d.val := by decide

theorem ordinary (a b c d : Nat) (ha : a < 12) (hb : b < 12) (hc : c < 12) (hd : d < 12) :
    ¬ Together lhs rhs frozen a b c d := by
  rintro ⟨_,_,_,_,x,y,z,w,f,g,h⟩
  have u : a ≤ 8 := first ⟨a,ha⟩ x
  have v : b ≤ 5 := next ⟨a,by omega⟩ ⟨b,hb⟩ y f
  have q : c ≤ 2 := third ⟨b,by omega⟩ ⟨c,hc⟩ z g
  exact last ⟨c,by omega⟩ ⟨d,hd⟩ w h

theorem reordered : Together lhs rhs frozen 0 12 6 3 := by
  unfold Together
  decide

end Strip.ShortExample
