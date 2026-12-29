import Strip.CrossDefs
import Strip.EndLedger
import Strip.CentreEdge
import Strip.ForkRelease

/-!
# Reading a crossing window from the actual critical tree

The corner coordinates are one-based. To read a whole row we explicitly
pad at column nineteen, where the corner-coordinate map would clamp
to the last real column. Reflection in the horizontal axis selects
the end containing a crossing edge. We keep the twelfth row as a source
of neighbours and never include it in the payment sum.
-/
namespace Strip.CrossGrid
open Grid Prune Cells RowLedger CornerGrid CornerCost TreeCount Angles
open EndLedger CrossWindow
set_option maxHeartbeats 3000000
variable {w : Board} {T P F : Sites}

/-- The two horizontal padding columns are zero and nineteen. -/
def bits (m : Nat) (T : Sites) (v : Bool) : Bits :=
  fun i j => if j ≤ 18 then mark m T v false i j else false

/-- All charge copies at the physical cell. The restriction to the
selected eleven rows is proved in the sum comparison below. -/
def pay (w : Board) (T P F : Sites) (v : Bool) (p : Point) :=
  (remaining w T P F).count (cell w.length v false p.1 p.2)

private theorem bounds (p : Point) (hp : p ∈ points) :
    1 ≤ p.1 ∧ p.1 ≤ 11 ∧ 1 ≤ p.2 ∧ p.2 ≤ 18 := by
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
  have a : 1 ≤ i ∧ i ≤ 11 := by simp [ys] at hi; omega
  have b : 1 ≤ j ∧ j ≤ 18 := by simp [xs] at hj; omega
  exact ⟨a.1,a.2,b⟩

theorem limited (w : Board) (T P F : Sites) (big : 23 ≤ w.length) (v : Bool) :
    (points.map (pay w T P F v)).sum ≤ (band w.length 11 v (remaining w T P F)).length := by
  let place := fun p : Point => cell w.length v false p.1 p.2
  let S := remaining w T P F
  have restrict : points.map (pay w T P F v) =
      points.map (fun p => (band w.length 11 v S).count (place p)) := by
    apply List.map_congr_left
    intro p hp
    have a := bounds p hp
    symm
    apply List.count_filter
    cases v <;> simp [place,cell,yAt] <;> omega
  rw [restrict]
  apply sumCount _ (by decide +kernel) place
  intro p hp q hq eq
  have a := bounds p hp
  have b := bounds q hq
  apply Prod.ext
  · have t := congrArg Prod.fst eq
    cases v <;> simp [place,cell,yAt] at t <;> omega
  · have t := congrArg (fun z : Cell 18 => z.2.val) eq
    simp only [place,cell,xAt,Bool.false_eq_true,if_false] at t
    omega

private def locate (h : Bool) (p : Point) : Point :=
  if h then (p.1,19-p.2) else p

private theorem cornerPay (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (v s : Bool) :
    6 ≤ ((if s then east else west).map (pay w T P F v)).sum := by
  have index : (if s then east else west) = cells.map (locate s) := by
    cases s <;> decide
  have eq : (if s then east else west).map (pay w T P F v) = cells.map (payment w T P F v s) := by
    rw [index,List.map_map]
    apply List.map_congr_left
    intro p hp
    have bd := within p hp
    have place : cell w.length v false (locate s p).1 (locate s p).2 =
        cell w.length v s p.1 p.2 := by
      cases s
      · rfl
      · refine Prod.ext rfl ?_
        apply Fin.ext
        simp only [cell,locate,xAt,if_true,Bool.false_eq_true,if_false]
        omega
    simp only [Function.comp_def,pay,payment,place,quadrant,band]
    symm
    rw [List.count_filter,List.count_filter]
    · cases v <;> simp [cell,yAt] <;> omega
    · cases s <;> simp [cell,xAt] <;> omega
  rw [eq]
  exact cornerCost L h big many v s

private theorem rowBit (L : Incidence.Layout w T P F) (v : Bool)
    (i : Nat) (il : 1 ≤ i) (j : Nat) :
    (bits w.length T v i j).toNat = X T (yAt w.length v i) j := by
  by_cases right : 18 < j
  · rw [outside T _ _ (.inr right)]
    simp [bits,Nat.not_le.mpr right]
  by_cases left : j=0
  · rw [outside T _ _ (.inl left)]
    simp [bits,mark,left]
  have cj : (xAt false j).val + 1 = j := by simp [xAt]; omega
  have bit1 := bit L.core.nd (yAt w.length v i) j
  have mem := present L.core.nd (yAt w.length v i) (xAt false j)
  rw [cj] at mem
  have pos : 0 < j := by omega
  simp only [bits,if_pos (Nat.le_of_not_gt right),mark,cell,show 0 < i by omega,pos,true_and,← mem]
  by_cases eq : X T (yAt w.length v i) j = 1 <;> simp [eq] <;> omega

/-- Read the two charge flags from an actual board. All support and
degree tests concern the actual neighbours, including on the far cuts. -/
private theorem localFee (L : Incidence.Layout w T P F) (big : 23 ≤ w.length)
    (many : 72 < countWord w) (v : Bool) {i j : Nat}
    (il : 0 < i) (ih : i ≤ 11) (jl : 0 < j) (jh : j ≤ 18) :
    let x := bits w.length T v
    let f := pay w T P F v
    SixWindow.rule (decide (i=1 ∨ j=1 ∨ j=18)) (x i j) (CrossWindow.flag f 1 i j) (CrossWindow.flag f 2 i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)) := by
  let z := cell w.length v false i j
  let A := bits w.length T v
  let f := pay w T P F v
  have eq : A i j = true ↔ z ∈ T := by simp [A,z,bits,jh,mark,il,jl]
  have de := TightCap.add T z
  have site : Here w z := by
    have lt : z.1 < w.length := by cases v <;> simp [z,cell,yAt] <;> omega
    exact ⟨_,List.getElem?_eq_getElem lt⟩
  have off (no : A i j = false) : z ∉ T := by intro a; simp [no] at *; exact eq a
  have vr : TightCap.ver T z = (A (i-1) j).toNat + (A (i+1) j).toNat := by
    have a := vertical L.core (by omega) v false il ih jl
    have b := xhor T (yAt w.length v i) (xAt false j)
    have c := RowLedger.four T (yAt w.length v i) (xAt false j)
    simp only [z,cell,A,bits,if_pos jh] at de a ⊢
    omega
  have hr : TightCap.hor T z = (A i (j-1)).toNat + (A i (j+1)).toNat := by
    rw [show TightCap.hor T z = _ from xhor T (yAt w.length v i) (xAt false j)]
    dsimp only [A]
    rw [rowBit L v i il,rowBit L v i il,show (xAt false j).val = j-1 by simp [xAt]; omega,
        show j-1+2 = j+1 by omega]
  let g := fun S : Sites => S.count z
  have payEq : f (i,j) = g (T.filter (Corners.rim w)) + g (T.filter (EndLedger.spare T P)) +
      g (P.filter (unused T)) + g (F.filter (loose T)) + g (F.filter (loose T)) := by
    simp only [f,pay,g,z,remaining,List.count_append]
  have pos {S : Sites} (mem : z ∈ S) : 1 ≤ g S :=
    List.count_pos_iff.mpr mem
  have side (r : decide (i=1 ∨ j=1 ∨ j=18) = true) (t : z ∈ T) :
      1 ≤ g (T.filter (Corners.rim w)) := by
    apply pos
    refine List.mem_filter.mpr ⟨t,(Corners.rim_iff _ _).mpr ?_⟩
    rcases of_decide_eq_true r with rfl|rfl|rfl
    · cases v <;> simp [z,cell,Border,yAt] <;> omega
    · simp [z,cell,Border,xAt]
    · simp [z,cell,Border,xAt] <;> omega
  apply arithmetic _ (A i j) _ _ _ _ (f (i,j)) _ _ vr hr
  · intro t
    rw [← de]
    exact treeNeed L (by omega) (eq.mp t)
  · intro no zero
    have free : Free w z := ⟨site,fun m => by have := supported L.core m; omega⟩
    have a := pos (S:=F.filter (loose T)) (List.mem_filter.mpr
      ⟨(L.free _).mpr free,by simp [loose,off no]⟩)
    omega
  · intro no sep two
    have pin : z ∈ P := by
      apply (L.marks _).mpr
      apply Classical.byContradiction
      intro bad
      have := unsupported L.core ⟨site,bad⟩ (off no)
      omega
    have empty := emptyBends T z sep
    have a := pos (S:=P.filter (unused T)) (List.mem_filter.mpr
      ⟨pin,by simp only [unused,extra,empty,List.length_nil,decide_eq_true_eq]; omega⟩)
    omega
  · intro r t
    have := side r (eq.mp t)
    omega
  · intro t which
    have tree := eq.mp t
    have sp : EndLedger.spare T P z = true := by
      have a := TightCap.covered L tree
      have b := TightCap.coverVer L tree
      simp only [EndLedger.spare,decide_eq_true_eq]
      omega
    have extra := pos (S:=T.filter (EndLedger.spare T P)) (List.mem_filter.mpr ⟨tree,sp⟩)
    exact ⟨by omega,fun r => by have := side r tree; omega⟩


/-- All fields of the finite window are derived from a single actual
minimal conflict. The edge hypothesis only selects the orientation. -/
theorem read (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (v : Bool)
    (edge : ∃ i, 1 ≤ i ∧ i ≤ 8 ∧ cell w.length v false i 9 ∈ T ∧ cell w.length v false i 10 ∈ T) :
    Local (bits w.length T v) (pay w T P F v) := by
  have side (s : Bool) := (CornerGrid.localRules L (by omega) (by omega) v s).1
  refine ⟨side false,?_,?_,?_,?_,?_,?_,?_,?_,?_,cornerPay L h big many v false,
    cornerPay L h big many v true⟩
  · simpa [bits,mark,cell,xAt] using side true
  · intro j _ _
    simp [bits,mark]
  · intro i _ _
    simp [bits,mark]
  · intro i j il ih jl jh
    simp only [bits,if_pos (show j ≤ 18 by omega),if_pos (show j+1 ≤ 18 by omega)]
    exact noBlock L.core (by omega) v false il ih jl jh
  · intro i j il ih jl jh
    exact localFee L big many v il ih jl jh
  · intro j jl jh
    simp only [ForkWindow.prohibit,bits,if_pos (show j ≤ 18 by omega),if_pos (show j+1 ≤ 18 by omega),
      if_pos (show j+2 ≤ 18 by omega),if_pos (show j+3 ≤ 18 by omega),if_pos (show j+4 ≤ 18 by omega)]
    exact ForkRelease.allStarts L h many big v false j jl jh
  · intro j jl jh
    exact SideFork.forbid L h many big v false j jl jh
  · intro j jl jh
    simpa [ForkWindow.prohibit,bits,mark,cell,xAt] using SideFork.forbid L h many big v true j jl jh
  · obtain ⟨i,il,ih,a,b⟩ := edge
    exact ⟨i,il,ih,by simp [bits,mark,show 0<i by omega,a],by simp [bits,mark,show 0<i by omega,b]⟩

/-- A fee at most twenty-three forces a crossing with at most thirteen
units in its charged rows. -/
theorem cheapWindow (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 23) :
    ∃ v : Bool, Local (bits w.length T v) (pay w T P F v) ∧
      (points.map (pay w T P F v)).sum ≤ 13 := by
  obtain ⟨v,edge⟩ := CentreEdge.cross L h big many cheap
  exact ⟨v,read L h big many v edge,
    Nat.le_trans (limited w T P F big v) (endUpper L h big many cheap v)⟩

end Strip.CrossGrid
