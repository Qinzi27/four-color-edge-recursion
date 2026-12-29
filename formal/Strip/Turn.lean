import Strip.ColourRun
import Strip.PropTrace

/-!
# Finding a common insertion position at width eighteen

Work with the first six editable rows. At each group the alternating
non-missing phase forces a swap. A turn is a row in which swapping
all six ordered pairs preserves the inequalities between groups.
-/
namespace Strip.Turn

open Grid Prune Cells ColourRun

set_option maxHeartbeats 0
set_option maxRecDepth 70000

private abbrev Letters := Nat → Nat → Fin 4
private def five (P : Nat → Prop) := P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4
private def six (P : Nat → Prop) := five P ∧ P 5
private def swap (l r : Letters) (t i : Nat) :=
  l t i = r (t+1) i ∧ r t i = l (t+1) i

private def run (l r : Letters) (a : Fin 4) (p : Nat → Bool) :=
  six (fun t => six (fun i => l t i ≠ a ∧ r t i ≠ a ∧ l t i ≠ r t i) ∧
    five (fun i => r t i ≠ l t (i+1))) ∧
  five (fun t => six (fun i => l t i ≠ l (t+1) i ∧ r t i ≠ r (t+1) i) ∧
    swap l r t 0 ∧ swap l r t 5) ∧
  six (fun i =>
    (p i = false → swap l r 0 i ∧ swap l r 2 i ∧ swap l r 4 i) ∧
    (p i = true → swap l r 1 i ∧ swap l r 3 i))

private def good (l r : Letters) (t : Nat) :=
  five (fun i => l t i ≠ r t (i+1))

private theorem find (l r : Letters) (a : Fin 4) (p : Nat → Bool) :
    run l r a p →
    good l r 0 ∨ good l r 1 ∨ good l r 2 ∨ good l r 3 ∨ good l r 4 ∨ good l r 5 := by
  dsimp only [run,good,six,five,swap,Nat.reduceAdd]
  window_proof

variable {w : List (Pins 18)} {T : List (Cell 18)} {y m : Nat}
  {D : Colours w T}

private def ix (j : Nat) : Fin 6 := ⟨min j 5,by omega⟩
private def group (j : Nat) := triple 6 (ix j)
private def ltr (D : Colours w T) (b : Nat) : Letters :=
  fun t j => left D (group j) (b+t)
private def rtr (D : Colours w T) (b : Nat) : Letters :=
  fun t j => right D (group j) (b+t)
private def openAt (D : Colours w T) (b j : Nat) :=
  decide (down D (group j) b = D.alpha)

private theorem fiveOf {P : Nat → Prop} (h : ∀ i, i < 5 → P i) : five P :=
  ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩
private theorem sixOf {P : Nat → Prop} (h : ∀ i, i < 6 → P i) : six P :=
  ⟨fiveOf (fun i _ => h i (by omega)),h 5 (by decide)⟩

private theorem read (W : Word (k:=6) D y m) {b : Nat} (lo : y < b) (hi : b+6 < y+m) :
    run (ltr D b) (rtr D b) D.alpha (openAt D b) := by
  have inner (t : Nat) (h : t < 6) : Inner y m (b+t) := by unfold Inner; omega
  refine ⟨sixOf ?_,fiveOf ?_,sixOf ?_⟩
  · intro t ht
    refine ⟨sixOf ?_,fiveOf ?_⟩
    · intro j _
      obtain ⟨hl,hr⟩ := W.actual (b+t) (by omega) (by omega) (ix j)
      exact ⟨avoid D ⟨_,hl⟩,avoid D ⟨_,hr⟩,(W.distinct _ (inner _ ht) (ix j)).1⟩
    · intro j hj
      exact W.across _ (inner _ ht) (ix j) (ix (j+1)) (by simp only [ix]; omega)
  · intro t ht
    refine ⟨sixOf ?_,W.sides _ (inner _ (by omega : t < 6)) (inner (t+1) (by omega))
      (ix 0) (by decide),W.sides _ (inner _ (by omega : t < 6)) (inner (t+1) (by omega))
      (ix 5) (by decide)⟩
    intro j _
    exact W.along (b+t) (by omega) (by omega) (ix j)
  · intro j _
    let o := fun t => down D (group j) (b+t) = D.alpha
    have ph (t : Nat) (ht : t < 5) : o t ↔ ¬ o (t+1) := by
      unfold o group
      rw [W.join _ (inner t (by omega)) (inner (t+1) (by omega)) (ix j)]
      exact W.alternate _ (inner (t+1) (by omega)) (ix j)
    have freeze (t : Nat) (ht : t < 5) (h : ¬ o t) : swap (ltr D b) (rtr D b) t j :=
      W.freeze _ (inner t (by omega)) (inner (t+1) (by omega)) (ix j) h
    have p0 := ph 0 (by decide)
    have p1 := ph 1 (by decide)
    have p2 := ph 2 (by decide)
    have p3 := ph 3 (by decide)
    constructor
    · intro eq
      have n0 : ¬ o 0 := of_decide_eq_false eq
      have n2 : ¬ o 2 := fun yes => n0 (p0.mpr (fun h => p1.mp h yes))
      have n4 : ¬ o 4 := fun yes => n2 (p2.mpr (fun h => p3.mp h yes))
      exact ⟨freeze 0 (by decide) n0,freeze 2 (by decide) n2,freeze 4 (by decide) n4⟩
    · intro eq
      have n1 : ¬ o 1 := p0.mp (of_decide_eq_true eq)
      have n3 : ¬ o 3 := fun yes => n1 (p1.mpr (fun h => p2.mp h yes))
      exact ⟨freeze 1 (by decide) n1,freeze 3 (by decide) n3⟩

def CanSwap (D : Colours w T) (t : Nat) : Prop :=
  ∀ i j : Fin 6, i.val+1 = j.val → left D (triple 6 i) t ≠ right D (triple 6 j) t

theorem position (W : Word (k:=6) D y m) {b : Nat} (lo : y < b) (hi : b+6 < y+m) :
    ∃ t, b ≤ t ∧ t < b+6 ∧ CanSwap D t := by
  have ofGood (s : Nat) (small : s < 6) (h : good (ltr D b) (rtr D b) s) :
      ∃ t, b ≤ t ∧ t < b+6 ∧ CanSwap D t := by
    refine ⟨b+s,by omega,by omega,?_⟩
    intro i j adj
    have map : ix i.val = i := Fin.ext (by simp only [ix]; omega)
    have next : ix (i.val+1) = j := Fin.ext (by simp only [ix]; omega)
    have rule (k : Nat) (small : k < 5) : ltr D b s k ≠ rtr D b s (k+1) := by
      obtain ⟨a,c,d,e,f⟩ := h
      have hs : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hs with rfl|rfl|rfl|rfl|rfl
      · exact a
      · exact c
      · exact d
      · exact e
      · exact f
    simpa only [ltr,rtr,group,map,next] using rule i.val (by omega)
  rcases find _ _ _ _ (read W lo hi) with h|h|h|h|h|h
  · exact ofGood 0 (by decide) h
  · exact ofGood 1 (by decide) h
  · exact ofGood 2 (by decide) h
  · exact ofGood 3 (by decide) h
  · exact ofGood 4 (by decide) h
  · exact ofGood 5 (by decide) h

end Strip.Turn
