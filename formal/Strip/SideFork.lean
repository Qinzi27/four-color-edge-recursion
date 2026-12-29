import Strip.ForkRelease

/-! Five consecutive pins along a side of the board. The inward coordinate
is now a finite column, and the positions along the side are row indices. -/
namespace Strip.SideFork
open Grid Prune Cells RowLedger CornerGrid TreeCount Core Cost ColourRun
set_option maxHeartbeats 450000

variable {w : Board} {T P F : Sites}

private theorem letPin {x y : Cell 18} (K : Critical w T)
    (hx : x ∈ T) (xy : Touch x y) (inRange : y.1 < w.length) (out : y ∉ T) :
    Marked w y := by
  apply Classical.byContradiction
  intro no
  exact out (Tight.closed K hx xy ⟨⟨_,List.getElem?_eq_getElem inRange⟩,no⟩)

private def side (m : Nat) (v h : Bool) (i k : Nat) := cell m v h k i

private theorem adjacent {m k : Nat} {v h : Bool} {y : Cell 18}
    (big : 23 ≤ m) (lo : 1 ≤ k) (hi : k ≤ 7)
    (step : Touch (side m v h 2 (k+1)) y) :
    Touch y (side m v h 1 k) ∨ Touch y (side m v h 1 (k+2)) ∨
      y = side m v h 3 (k+1) := by
  have vert : (yAt m v k+1 = yAt m v (k+1) ∧ yAt m v (k+1)+1 = yAt m v (k+2)) ∨
      (yAt m v (k+2)+1 = yAt m v (k+1) ∧ yAt m v (k+1)+1 = yAt m v k) := by
    cases v <;> simp [yAt] <;> omega
  have horiz : ((xAt h 1).val+1=(xAt h 2).val ∧ (xAt h 2).val+1=(xAt h 3).val) ∨
      ((xAt h 3).val+1=(xAt h 2).val ∧ (xAt h 2).val+1=(xAt h 1).val) := by
    cases h <;> decide
  have row (e : y.2 = xAt h 2) (a : y.1+1=yAt m v (k+1) ∨ yAt m v (k+1)+1=y.1) :
      Touch y (side m v h 1 k) ∨ Touch y (side m v h 1 (k+2)) := by
    have atRow (j : Nat) (eq : y.1=yAt m v j) : Touch y (side m v h 1 j) := by
      rcases horiz with z|z
      · exact .inr (.inr ⟨eq.symm,by simp only [side,cell,e]; exact z.1⟩)
      · exact .inl (.inr ⟨eq,by simp only [side,cell,e]; exact z.2⟩)
    rcases (show y.1=yAt m v k ∨ y.1=yAt m v (k+2) by omega) with z|z
    · exact .inl (atRow _ z)
    · exact .inr (atRow _ z)
  have col (e : y.1 = yAt m v (k+1)) (a : y.2.val+1=(xAt h 2).val ∨
      (xAt h 2).val+1=y.2.val) :
      Touch y (side m v h 1 k) ∨ y = side m v h 3 (k+1) := by
    rcases (show y.2.val=(xAt h 1).val ∨ y.2.val=(xAt h 3).val by omega) with r|r
    · left
      rcases vert with z|z
      · exact .inr (.inl ⟨z.1.trans e.symm,Fin.ext r.symm⟩)
      · exact .inl (.inl ⟨by simp only [side,cell]; omega,Fin.ext r⟩)
    · exact .inr (Prod.ext e (Fin.ext r))
  rcases step with (⟨r,c⟩|⟨r,c⟩)|(⟨r,c⟩|⟨r,c⟩)
  · exact (row c.symm (.inr r)).imp_right Or.inl
  · exact (col r.symm (.inr c)).imp_right Or.inr
  · exact (row c (.inl r)).imp_right Or.inl
  · exact (col r (.inl c)).imp_right Or.inr

/-- Apply the frame argument to a triple of consecutive pins. In the
independent witness omitting the tree cell under the middle pin, the
common colour of the two outer pins must appear further inwards. -/
private theorem inward (K : Critical w T) (C : Colours w T)
    (h : (rect 18 3).minimal w) (big : 23 ≤ w.length) (v h' : Bool) (k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ 7)
    (a : Marked w (side w.length v h' 1 k))
    (b : Marked w (side w.length v h' 1 (k+1)))
    (c : Marked w (side w.length v h' 1 (k+2)))
    (x : side w.length v h' 2 (k+1) ∈ T)
    (q : Marked w (side w.length v h' 3 (k+1))) :
    C.letter (side w.length v h' 3 (k+1)) = C.letter (side w.length v h' 1 k) ∧
    C.letter (side w.length v h' 3 (k+1)) = C.letter (side w.length v h' 1 (k+2)) := by
  let z := side w.length v h'
  have ba : Touch (z 1 (k+1)) (z 1 k) := by
    cases v <;> simp [z,side,cell,Touch,Forward,yAt] <;> omega
  have bc : Touch (z 1 (k+1)) (z 1 (k+2)) := by
    cases v <;> simp [z,side,cell,Touch,Forward,yAt] <;> omega
  have top (j : Nat) : Border w (z 1 j) := by
    cases h' <;> simp [z,side,cell,Border,xAt] <;> omega
  have no := C.proper.border (z 1 k) (.inl a) (top _)
  have eq := Prune.frame h (placed C b) (placed C a) (placed C c) ba bc (top _)
    (C.proper.edge _ _ (.inl b) (.inl a) ba) (C.proper.edge _ _ (.inl b) (.inl c) bc)
    (C.proper.border _ (.inl b) (top _)) no (C.proper.border _ (.inl c) (top _))
  have lab := C.omitted _ x
  obtain ⟨y,step,inside,same⟩ := (Core.covered K x lab (C.letter (z 1 k))).resolve_left
    (fun u => no u.2)
  have dir : Touch y (z 1 k) ∨ Touch y (z 1 (k+2)) ∨ y = z 3 (k+1) := by
    exact adjacent big lo hi step
  have down : y = z 3 (k+1) := by
    rcases dir with l|r|d
    · exact False.elim (lab.edge y _ inside (.inl a) l (same.trans (lab.pin _ _ (placed C a)).symm))
    · exact False.elim (lab.edge y _ inside (.inl c) r
        ((same.trans eq).trans (lab.pin _ _ (placed C c)).symm))
    · exact d
  subst y
  have colour := (lab.pin _ _ (placed C q)).symm.trans same
  exact ⟨colour,colour.trans eq⟩

/-- The two applications of inward use the same original middle pin.
No joint release of two pins and no agreement between the two deletion
witnesses on unpinned sites is required. -/
theorem forbid (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (many : 72 < countWord w) (big : 23 ≤ w.length) (v h' : Bool) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 5) : ForkWindow.prohibit (fun i k => mark w.length T v h' k i) j := by
  obtain ⟨C⟩ := obtainColours h L (by omega)
  let z := side w.length v h'
  have up (k : Nat) : Touch (z 2 k) (z 1 k) := by
    cases h' <;> simp [z,side,cell,Touch,Forward,xAt] <;> omega
  have dn (k : Nat) : Touch (z 2 k) (z 3 k) := by
    cases h' <;> simp [z,side,cell,Touch,Forward,xAt] <;> omega
  have across (i k : Nat) (l : 1 ≤ k) (u : k ≤ 8) :
      Touch (z i k) (z i (k+1)) := by
    cases v <;> simp [z,side,cell,Touch,Forward,yAt] <;> omega
  have valid (i k : Nat) (l : 1 ≤ k) (u : k ≤ 9) : (z i k).1 < w.length := by
    cases v <;> simp only [z,side,cell,yAt,Bool.false_eq_true,if_true,if_false] <;> omega
  have diff (i k : Nat) : z 2 i ≠ z 3 k := by
    cases h' <;> simp [z,side,cell,xAt] <;> omega
  have above (k : Nat) (lk : 1 ≤ k) (uk : k ≤ 9)
      (absent : mark w.length T v h' k 1 = false)
      (tree : mark w.length T v h' k 2 = true) : Marked w (z 1 k) := by
    simp [mark,show 0 < k by omega] at absent tree
    exact letPin L.core tree (up k) (valid _ _ (by omega) (by omega)) absent
  intro a0 a1 a2 a3 a4 t0 t1 t2 t3 t4
  have p0 := above j lo (by omega) a0 t0
  have p1 := above (j+1) (by omega) (by omega) a1 t1
  have p2 := above (j+2) (by omega) (by omega) a2 t2
  have p3 := above (j+3) (by omega) (by omega) a3 t3
  have p4 := above (j+4) (by omega) (by omega) a4 t4
  simp [mark] at t1 t2 t3 ⊢
  intro mid
  have a := across 2 (j+1) (by omega) (by omega)
  have b := across 2 (j+2) (by omega) (by omega)
  have c := across 3 (j+1) (by omega) (by omega)
  have d := across 3 (j+2) (by omega) (by omega)
  have q1 := letPin L.core t1 (dn (j+1)) (valid _ _ (by omega) (by omega))
    (fun t => Chart.square L.core t1 t2 t mid a (dn _) (dn _) c (diff _ _) (diff _ _))
  have q3 := letPin L.core t3 (dn (j+3)) (valid _ _ (by omega) (by omega))
    (fun t => Chart.square L.core t3 t2 t mid (Core.flip b) (dn _) (dn _) (Core.flip d)
      (diff _ _) (diff _ _))
  have l := (inward L.core C h big v h' j lo (by omega) p0 p1 p2 t1 q1).2
  have r := (inward L.core C h big v h' (j+2) (by omega) (by omega) p2 p3 p4 t3 q3).1
  have pl : Placed w (z 3 (j+1)) (C.letter (z 1 (j+2))) := l ▸ placed C q1
  have pr : Placed w (z 3 (j+3)) (C.letter (z 1 (j+2))) := r ▸ placed C q3
  have eq := Tight.pins L.core mid pl pr (Core.flip c) d
  cases v <;> simp [z,side,cell,yAt] at eq <;> omega

end Strip.SideFork
