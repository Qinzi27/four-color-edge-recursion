import Strip.Bridge31
import Strip.MaskProject
import Strip.PaletteRead
import Strip.ColumnParity

/-!
# Reading a complete board in the two-end test

Select the cheaper end first and put its cheaper half on the left.
Only the vertical direction changes at the other end, so the middle
columns, the two masks and the edge colours all refer to the same
physical columns. Both windows read one palette and the very same
family of single-pin completions, also used for the neighbour probes.

The only extra hypothesis of the upper bound is the finite denial.
-/
namespace Strip.GlobalUpper
open Grid Prune CornerGrid Incidence PaletteWindow MiddleColumns

variable {w : Board} {T P F : Sites}

private theorem edge (w : Board) (T : Sites) (v u : Bool) {i j : Nat}
    (ri : 1 ≤ i) (lo : 1 ≤ j) (hi : j ≤ 18) :
    Bridge31.edge (bits w.length T v u) i j ↔ active w T v u i j := by
  rw [Bridge31.edge,MaskWindow.read _ _ _ _ _ _ ri lo hi,
    MaskWindow.read _ _ _ _ _ _ (by omega) lo hi]
  rfl

private theorem hit (w : Board) (T : Sites) (v u : Bool) {i j : Nat}
    (ri : 1 ≤ i) (lo : 1 ≤ j) (hi : j ≤ 17) :
    CutClauses.Hit (bits w.length T v u) i j ↔ across w T v u i j := by
  rw [CutClauses.Hit,MaskWindow.read _ _ _ _ _ _ ri lo (by omega),
    MaskWindow.read _ _ _ _ _ _ ri (by omega) (by omega)]
  rfl

private theorem flanks (w : Board) (T : Sites) (v u : Bool) {j : Nat}
    (lo : 2 ≤ j) (hi : j ≤ 17) (h : Bridge31.clear (bits w.length T v u) j) :
    cell w.length v u 11 (j-1) ∉ T ∧ cell w.length v u 11 (j+1) ∉ T := by
  refine ⟨fun a => h.1 ?_,fun a => h.2 ?_⟩
  all_goals exact (MaskWindow.read _ _ _ _ _ _ (by decide) (by omega) (by omega)).mpr a

private theorem front (L : Layout w T P F) (big : 23 ≤ w.length)
    (many : 12*w.length ≤ countWord w + 9) (v u : Bool) (i : Nat)
    (lo : 2 ≤ i) (hi : i ≤ 11) :
    ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ Bridge31.edge (bits w.length T v u) i j := by
  obtain ⟨j,l,r,e⟩ := endCuts L big many v u i lo hi
  exact ⟨j,l,r,(edge w T v u (by omega) l r).mpr e⟩

private theorem bridge (L : Layout w T P F) (big : 23 ≤ w.length)
    (odd : w.length%2=1) (many : 12*w.length ≤ countWord w + 9)
    (p : LocalNine.Palette w T) (v u : Bool)
    (bill : WholeBudget.Bounds (WholeBudget.half w T v u) (WholeBudget.half w T v (!u))
      (WholeBudget.half w T (!v) u) (WholeBudget.half w T (!v) (!u)) (WholeBudget.center w T)) :
    Bridge31.Link (bits w.length T v u) (bits w.length T (!v) u) p.missing
      (fun i j => PaletteWindow.link p v u (i,j) (i+1,j))
      (fun i j => PaletteWindow.link p (!v) u (i,j) (i+1,j))
      (paid w T u) (horiz w T u) where
  bill := by
    rw [MaskWindow.bill,MaskWindow.bill,MaskWindow.bill,MaskWindow.bill,
      Bridge31.total,sumPaid]
    exact bill
  front := front L big many v u
  back := front L big many (!v) u
  across := by
    intro j lo hi
    rcases cross L big many v u j lo hi with h | ⟨i,il,ih,e⟩
    · exact .inl h
    refine .inr ⟨i,il,ih,?_⟩
    rw [hit w T v u il (by omega) (by omega),hit w T (!v) u il (by omega) (by omega)]
    exact e
  left := left w T u
  right := right w T u
  zero := by
    intro j lo hi free
    rw [edge w T v u (by decide) lo hi,edge w T (!v) u (by decide) lo hi]
    exact MiddleColumns.zero L.core big v u j lo hi free
  parity := by
    intro j lo hi a b small clear
    rw [seam p big v u j (by omega) (by omega) a.1 a.2,
      seam p big (!v) u j (by omega) (by omega) b.1 b.2]
    refine ColumnParity.reflected L.core p big odd v u j lo hi
      ((edge w T v u (by decide) (by omega) (by omega)).mp a)
      ((edge w T (!v) u (by decide) (by omega) (by omega)).mp b) small ?_
    rcases clear with free | ⟨first,last⟩
    · exact .inl free
    obtain ⟨l,r⟩ := flanks w T v u lo hi first
    exact .inr ⟨l,r,flanks w T (!v) u lo hi last⟩

/-- Any violation of the target supplies a model of the finite test. -/
theorem upper (reject : Bridge31.Denial) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (odd : w.length%2=1) :
    countWord w + 10 ≤ 12*w.length := by
  apply Nat.le_of_not_gt
  intro more
  have many : 12*w.length ≤ countWord w + 9 := by omega
  have pins : 4 < countWord w := by omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨v,u,bill,_⟩ := WholeBudget.project L h big many
  obtain ⟨p,g,R⟩ := ReleasePair.project L h (by omega)
  obtain ⟨a,b,c,d,_⟩ := bill.caps
  obtain ⟨Q,first⟩ := readProbes p R big v u
  obtain ⟨S,last⟩ := readProbes p R big (!v) u
  exact reject _ _ _ _ _ _ _ Q _ _ _ _ S _ _ _ _
    (MaskWindow.valid L h big pins v u a b)
    (MaskWindow.valid L h big pins (!v) u c d) p.allowed
    (projectReads L.core p R big v u) (projectReads L.core p R big (!v) u)
    first last (bridge L big odd many p v u bill)

end Strip.GlobalUpper
