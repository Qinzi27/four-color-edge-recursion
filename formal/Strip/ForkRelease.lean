import Strip.ForkWindow
import Strip.CornerGrid
import Strip.ColourRun

/-!
# The boundary obstruction across all eighteen columns

A run of five boundary pins above five tree vertices cannot have a tree
vertex two rows in from its middle. The first, third and fifth pins
have the same colour by separately releasing the second and fourth pins. In the witnesses
omitting each of the even tree vertices, only its inward neighbour can
supply that colour. A putative middle tree vertex on the third row
would see it on both sides. The argument also works after reflection.
-/
namespace Strip.ForkRelease
open Grid Prune Cells RowLedger CornerGrid TreeCount Core Cost ColourRun
set_option maxHeartbeats 450000

variable {w : Board} {T P F : Sites}

private theorem letPin {x y : Cell 18} (K : Critical w T)
    (hx : x ∈ T) (xy : Touch x y) (inRange : y.1 < w.length) (out : y ∉ T) :
    Marked w y := by
  apply Classical.byContradiction
  intro no
  exact out (Tight.closed K hx xy ⟨⟨_,List.getElem?_eq_getElem inRange⟩,no⟩)

private theorem adjacent {m k : Nat} {v h : Bool} {y : Cell 18}
    (big : 23 ≤ m) (lo : 1 ≤ k) (hi : k ≤ 16)
    (step : Touch (cell m v h 2 (k+1)) y) :
    Touch y (cell m v h 1 k) ∨ Touch y (cell m v h 1 (k+2)) ∨
      y = cell m v h 3 (k+1) := by
  have horiz : ((xAt h k).val+1 = (xAt h (k+1)).val ∧
      (xAt h (k+1)).val+1 = (xAt h (k+2)).val) ∨
      ((xAt h (k+2)).val+1 = (xAt h (k+1)).val ∧
      (xAt h (k+1)).val+1 = (xAt h k).val) := by
    cases h <;> simp [xAt] <;> omega
  have vert : (yAt m v 1+1=yAt m v 2 ∧ yAt m v 2+1=yAt m v 3) ∨
      (yAt m v 3+1=yAt m v 2 ∧ yAt m v 2+1=yAt m v 1) := by
    cases v <;> simp [yAt] <;> omega
  have col (e : y.1 = yAt m v 2) (a : y.2.val+1=(xAt h (k+1)).val ∨
      (xAt h (k+1)).val+1=y.2.val) :
      Touch y (cell m v h 1 k) ∨ Touch y (cell m v h 1 (k+2)) := by
    have atCol (j : Nat) (eq : y.2.val=(xAt h j).val) : Touch y (cell m v h 1 j) := by
      rcases vert with z|z
      · exact .inr (.inl ⟨z.1.trans e.symm,Fin.ext eq.symm⟩)
      · exact .inl (.inl ⟨by simp only [cell]; omega,Fin.ext eq⟩)
    rcases (show y.2.val=(xAt h k).val ∨ y.2.val=(xAt h (k+2)).val by omega) with z|z
    · exact .inl (atCol _ z)
    · exact .inr (atCol _ z)
  have row (e : y.2 = xAt h (k+1)) (a : y.1+1=yAt m v 2 ∨ yAt m v 2+1=y.1) :
      Touch y (cell m v h 1 k) ∨ y = cell m v h 3 (k+1) := by
    rcases (show y.1=yAt m v 1 ∨ y.1=yAt m v 3 by omega) with r|r
    · left
      rcases horiz with z|z
      · exact .inr (.inr ⟨r.symm,by simp only [cell,e]; exact z.1⟩)
      · exact .inl (.inr ⟨r,by simp only [cell,e]; exact z.2⟩)
    · exact .inr (Prod.ext r e)
  rcases step with (⟨r,c⟩|⟨r,c⟩)|(⟨r,c⟩|⟨r,c⟩)
  · exact (row c.symm (.inr r)).imp_right Or.inr
  · exact (col r.symm (.inr c)).imp_right Or.inl
  · exact (row c (.inl r)).imp_right Or.inr
  · exact (col r (.inl c)).imp_right Or.inl

/-- Apply the frame argument to a triple of consecutive pins. In the
independent witness omitting the tree cell under the middle pin, the
common colour of the two outer pins must appear further inwards. -/
private theorem inward (K : Critical w T) (C : Colours w T)
    (h : (rect 18 3).minimal w) (big : 23 ≤ w.length) (v h' : Bool) (k : Nat)
    (lo : 1 ≤ k) (hi : k ≤ 16)
    (a : Marked w (cell w.length v h' 1 k))
    (b : Marked w (cell w.length v h' 1 (k+1)))
    (c : Marked w (cell w.length v h' 1 (k+2)))
    (x : cell w.length v h' 2 (k+1) ∈ T)
    (q : Marked w (cell w.length v h' 3 (k+1))) :
    C.letter (cell w.length v h' 3 (k+1)) = C.letter (cell w.length v h' 1 k) ∧
    C.letter (cell w.length v h' 3 (k+1)) = C.letter (cell w.length v h' 1 (k+2)) := by
  let z := cell w.length v h'
  have ba : Touch (z 1 (k+1)) (z 1 k) := by
    cases h' <;> simp [z,cell,Touch,Forward,xAt] <;> omega
  have bc : Touch (z 1 (k+1)) (z 1 (k+2)) := by
    cases h' <;> simp [z,cell,Touch,Forward,xAt] <;> omega
  have top (j : Nat) : Border w (z 1 j) := by
    cases v <;> simp [z,cell,Border,yAt] <;> omega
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
theorem allStarts (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (many : 72 < countWord w) (big : 23 ≤ w.length) (v h' : Bool) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 14) : ForkWindow.prohibit (mark w.length T v h') j := by
  obtain ⟨C⟩ := obtainColours h L (by omega)
  let z := cell w.length v h'
  have up (k : Nat) : Touch (z 2 k) (z 1 k) := by
    cases v <;> simp [z,cell,Touch,Forward,yAt] <;> omega
  have dn (k : Nat) : Touch (z 2 k) (z 3 k) := by
    cases v <;> simp [z,cell,Touch,Forward,yAt] <;> omega
  have across (i k : Nat) (l : 1 ≤ k) (u : k ≤ 17) :
      Touch (z i k) (z i (k+1)) := by
    cases h' <;> simp [z,cell,Touch,Forward,xAt] <;> omega
  have valid (i k : Nat) (s : i=1 ∨ i=3) : (z i k).1 < w.length := by
    cases v <;> simp only [z,cell,yAt,Bool.false_eq_true,if_true,if_false] <;> omega
  have diff (i k : Nat) : z 2 i ≠ z 3 k := by
    cases v <;> simp [z,cell,yAt] <;> omega
  have above (k : Nat) (lk : 1 ≤ k)
      (absent : mark w.length T v h' 1 k = false)
      (tree : mark w.length T v h' 2 k = true) : Marked w (z 1 k) := by
    simp [mark,show 0 < k by omega] at absent tree
    exact letPin L.core tree (up k) (valid _ _ (.inl rfl)) absent
  intro a0 a1 a2 a3 a4 t0 t1 t2 t3 t4
  have p0 := above j lo a0 t0
  have p1 := above (j+1) (by omega) a1 t1
  have p2 := above (j+2) (by omega) a2 t2
  have p3 := above (j+3) (by omega) a3 t3
  have p4 := above (j+4) (by omega) a4 t4
  simp [mark] at t1 t2 t3 ⊢
  intro mid
  have a := across 2 (j+1) (by omega) (by omega)
  have b := across 2 (j+2) (by omega) (by omega)
  have c := across 3 (j+1) (by omega) (by omega)
  have d := across 3 (j+2) (by omega) (by omega)
  have q1 := letPin L.core t1 (dn (j+1)) (valid _ _ (.inr rfl))
    (fun t => Chart.square L.core t1 t2 t mid a (dn _) (dn _) c (diff _ _) (diff _ _))
  have q3 := letPin L.core t3 (dn (j+3)) (valid _ _ (.inr rfl))
    (fun t => Chart.square L.core t3 t2 t mid (Core.flip b) (dn _) (dn _) (Core.flip d)
      (diff _ _) (diff _ _))
  have l := (inward L.core C h big v h' j lo (by omega) p0 p1 p2 t1 q1).2
  have r := (inward L.core C h big v h' (j+2) (by omega) (by omega) p2 p3 p4 t3 q3).1
  have pl : Placed w (z 3 (j+1)) (C.letter (z 1 (j+2))) := l ▸ placed C q1
  have pr : Placed w (z 3 (j+3)) (C.letter (z 1 (j+2))) := r ▸ placed C q3
  have eq := Tight.pins L.core mid pl pr (Core.flip c) d
  cases h' <;> simp [z,cell,xAt] at eq <;> omega

/-- The corner window uses only the first five starting positions. -/
theorem forbid (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (many : 72 < countWord w) (big : 23 ≤ w.length) (v h' : Bool) (j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 5) : ForkWindow.prohibit (mark w.length T v h') j :=
  allStarts L h many big v h' j lo (by omega)

end Strip.ForkRelease
