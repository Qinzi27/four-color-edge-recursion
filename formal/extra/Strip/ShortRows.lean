import Strip.ShortTransfer
import Strip.TurnRow
import Strip.Pump

/-!
# From six columns to an edit of a whole block on the original board

Rows 0 through n are editable. In a grid walk the last full row is fixed.
We encode a prescribed last centre by excluding the other one of its
two available colours at the next row.
-/
namespace Strip.ShortRows

open Grid Prune ColourRun Truncate ShortWord ShortPhysical ShortChain ShortTransfer TurnRow

set_option maxHeartbeats 2000000
variable {w u t : List Row} {T : List (Cell 18)} {D : Colours w T}
  {y n s : Nat} {k : Nat → Nat} {l r : Pos → Column}

def line (l r : Pos → Column) (t : Nat) : Row :=
  put (fun i => some (l i t)) (fun _ => none) (fun i => some (r i t))

def rows (n : Nat) (l r : Pos → Column) := (List.range (n+1)).map (line l r)

def before (D : Colours w T) (y : Nat) :=
  rows 14 (fun i => west D y i.val) (fun i => east D y i.val)

def after (D : Colours w T) (y : Nat) (k : Nat → Nat) :=
  rows 12 (fun i => west D y i.val ∘ pick (k i.val))
    (fun i => east D y i.val ∘ pick (k i.val))

theorem lineL (l r : Pos → Column) (s : Nat) (i : Pos) :
    line l r s (TurnRow.L i) = some (l i s) := putL _ _ _ i
theorem lineR (l r : Pos → Column) (s : Nat) (i : Pos) :
    line l r s (TurnRow.R i) = some (r i s) := putR _ _ _ i
theorem lineC (l r : Pos → Column) (s : Nat) (i : Pos) :
    line l r s (C i) = none := putC _ _ _ i
theorem atRow (l r : Pos → Column) (h : s ≤ n) :
    (rows n l r)[s]? = some (line l r s) := by
  simp [rows,show s < n+1 by omega]
theorem size (n : Nat) (l r : Pos → Column) : (rows n l r).length = n+1 := by
  simp [rows]

structure Proper (n : Nat) (l r : Pos → Column) : Prop where
  diff : ∀ i s, s ≤ n → l i s ≠ r i s
  along : ∀ i s, s < n → l i s ≠ l i (s+1) ∧ r i s ≠ r i (s+1)
  across : ∀ i j : Pos, i.val+1 = j.val → ∀ s, s ≤ n → r i s ≠ l j s
  frame : ∀ s, s ≤ n → l 0 s ≠ 1 ∧ r 5 s ≠ 1

theorem oldProper (W : Word (k:=6) D y 17) :
    Proper 14 (fun i => west D y i.val) (fun i => east D y i.val) := by
  constructor
  · intro i s h
    exact ((original W i.isLt).letters s h).2.2
  · intro i
    exact (original W i.isLt).along
  · intro i j adj s h
    have inside : Inner y 17 (y+1+s) := by unfold Inner; omega
    exact W.across _ inside (pos i.val) (pos j.val) (by simp only [pos]; omega)
  · intro s h
    have l := (W.actual (y+1+s) (by omega) (by omega) 0).1
    have r := (W.actual (y+1+s) (by omega) (by omega) 5).2
    exact ⟨D.proper.border _ (.inl ⟨_,l⟩) (.inr (.inr (.inl rfl))),
      D.proper.border _ (.inl ⟨_,r⟩) (.inr (.inr (.inr rfl)))⟩

theorem properties (W : Word (k:=6) D y 17) (K : Shortens D y k) :
    Proper 12 (fun i => west D y i.val ∘ pick (k i.val))
      (fun i => east D y i.val ∘ pick (k i.val)) := by
  constructor
  · intro i s h
    exact ((K.2.1 _ i.isLt).letters s h).2.2
  · intro i
    exact (K.2.1 _ i.isLt).along
  · intro i j adj
    exact K.2.2.1 _ _ adj j.isLt
  · intro s h
    exact ⟨((oldProper W).frame _ (pick_bounds (k 0) s h).1).1,
      ((oldProper W).frame _ (pick_bounds (k 5) s h).1).2⟩

def src (y : Nat) (k : Nat → Nat) (r : Nat) (i : Pos) : Nat :=
  if y < r ∧ r ≤ y+13 then y+1+pick (k i.val) (r-(y+1)) else if r ≤ y then r else r+2

private theorem srcBounds (k : Nat → Nat) (r : Nat) (i : Pos) (lo : y ≤ r) (hi : r ≤ y+14) :
    y ≤ src y k r i ∧ src y k r i ≤ y+16 ∧ src y k r i%2 = r%2 := by
  unfold src
  split
  · have := pick_bounds (k i.val) (r-(y+1)) (by omega)
    omega
  · split <;> omega

private theorem byTwos (f : Nat → Colour)
    (pair : ∀ t, y ≤ t → t+2 ≤ y+16 → f t = f (t+2))
    (s t : Nat) (ls : y ≤ s) (hs : s ≤ y+16) (lt : y ≤ t) (ht : t ≤ y+16)
    (e : s%2 = t%2) : f s = f t := by
  have base (n : Nat) (lo : y ≤ n) (hi : n ≤ y+16) :
      f n = f (y+(n-y)%2) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases near : n < y+2
      · rw [show y+(n-y)%2 = n by omega]
      have back := pair (n-2) (by omega) (by omega)
      rw [show n-2+2 = n by omega] at back
      rw [← back,ih (n-2) (by omega) (by omega) (by omega),
        show (n-2-y)%2 = (n-y)%2 by omega]
  rw [base s ls hs,base t lt ht,show (s-y)%2 = (t-y)%2 by omega]

theorem rim (B : Band w T y 17) (_W : Word (k:=6) D y 17) (_K : Shortens D y k)
    (i : Pos) (a : Fin 18) (side : a.val = 0 ∨ a.val+1 = 18)
    (flank : a = TurnRow.L i ∨ a = TurnRow.R i) (r : Nat) (lo : y < r) (hi : r ≤ y+13) :
    D.letter (src y k (r-1) i,a) = D.letter (src y k (r+1) i,a) := by
  have pair (s : Nat) (low : y ≤ s) (high : s+2 ≤ y+16) :
      D.letter (s,a) = D.letter (s+2,a) := by
    have inner : Inner y 17 (s+1) := by unfold Inner; omega
    rcases flank with rfl|rfl
    · obtain ⟨e,f⟩ := leftFrame B D (triple 6 i) inner (by simp only [TurnRow.L,triple] at side ⊢; omega)
      exact e.trans f.symm
    · obtain ⟨e,f⟩ := rightFrame B D (triple 6 i) inner (by simp only [TurnRow.R,triple] at side ⊢; omega)
      exact e.trans f.symm
  obtain ⟨u,v,p⟩ := srcBounds (y:=y) k (r-1) i (by omega) (by omega)
  obtain ⟨b,c,q⟩ := srcBounds (y:=y) k (r+1) i (by omega) (by omega)
  exact byTwos (fun s => D.letter (s,a)) pair _ _ u v b c (by omega)

end Strip.ShortRows
