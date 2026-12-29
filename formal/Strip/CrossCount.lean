import Strip.CrossRules
import Strip.CornerGrid

/-!
# Reassembling the three disjoint counts in the end window

The row identity uses all eighteen coordinates, including the
reflected columns in the right corner, exactly once. Every Boolean branch
is converted to a lower bound using the original payment function.
-/
namespace Strip.CrossWindow
open CornerCost SixWindow ForkWindow
set_option maxHeartbeats 2000000
set_option maxRecDepth 80000

private theorem sumAppend (u v : List Nat) : (u ++ v).sum = u.sum + v.sum := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Nat.add_assoc]

private theorem splitRow (i : Nat) (f : Point → Nat) :
    ((axis.map fun j => (i,j)).map f).sum +
    ((axis.map fun j => (i,19-j)).map f).sum +
    ([(i,9),(i,10)].map f).sum =
    ((xs.map fun j => (i,j)).map f).sum := by
  simp only [axis,xs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.reduceSub]
  omega

private theorem splitAll (rs : List Nat) (f : Point → Nat) :
    ((rs.flatMap fun i => axis.map fun j => (i,j)).map f).sum +
    ((rs.flatMap fun i => axis.map fun j => (i,19-j)).map f).sum +
    ((rs.flatMap fun i => [(i,9),(i,10)]).map f).sum =
    ((rs.flatMap fun i => xs.map fun j => (i,j)).map f).sum := by
  induction rs with
  | nil => simp
  | cons i rs ih =>
    have ck := splitRow i f
    simp only [List.flatMap_cons,List.map_append,sumAppend]
    omega

theorem sum (f : Point → Nat) :
    (west.map f).sum + (east.map f).sum + (middle.map f).sum = (points.map f).sum := by
  have y : ys = axis ++ [9,10,11] := rfl
  have e := splitAll axis f
  simp only [points,west,cells,east,middle,y,List.flatMap_append,List.map_append,sumAppend]
  omega

theorem count (f : Point → Nat) (ps : List Point) :
    (four (flag f 1) (flag f 2) ps → 4 ≤ (ps.map f).sum) ∧
    (five (flag f 1) (flag f 2) ps → 5 ≤ (ps.map f).sum) ∧
    (six (flag f 1) (flag f 2) ps → 6 ≤ (ps.map f).sum) ∧
    (sevenPaid (flag f 1) (flag f 2) ps → 7 ≤ (ps.map f).sum) ∧
    (eightPaid (flag f 1) (flag f 2) ps → 8 ≤ (ps.map f).sum) := by
  induction ps with
  | nil => simp [four,five,six,sevenPaid,eightPaid]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [four,five,six,sevenPaid,eightPaid,List.map_cons,List.sum_cons]
    have a : flag f 1 i j = true → 1 ≤ f (i,j) := of_decide_eq_true
    have b : flag f 2 i j = true → 2 ≤ f (i,j) := of_decide_eq_true
    have low := CornerGrid.credit f ps
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (low.2.1 u)
      · exact Nat.add_le_add (a h) (low.2.2 u)
      · exact Nat.le_trans (ih.1 h) (Nat.le_add_left _ _)
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (low.2.2 u)
      · exact Nat.add_le_add (a h) (ih.1 u)
      · exact Nat.le_trans (ih.2.1 h) (Nat.le_add_left _ _)
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (ih.1 u)
      · exact Nat.add_le_add (a h) (ih.2.1 u)
      · exact Nat.le_trans (ih.2.2.1 h) (Nat.le_add_left _ _)
    constructor
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (ih.2.1 u)
      · exact Nat.add_le_add (a h) (ih.2.2.1 u)
      · exact Nat.le_trans (ih.2.2.2.1 h) (Nat.le_add_left _ _)
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (ih.2.2.1 u)
      · exact Nat.add_le_add (a h) (ih.2.2.2.1 u)
      · exact Nat.le_trans (ih.2.2.2.2 h) (Nat.le_add_left _ _)

theorem convert {x : Bits} {f : Point → Nat} (h : Local x f) :
    data x (flag f 1) (flag f 2) := by
  have upto11 (P : Nat → Prop) (a : ∀ i, 1 ≤ i → i ≤ 11 → P i) : all11 P :=
    ⟨⟨⟨a 1 (by decide) (by decide),a 2 (by decide) (by decide),a 3 (by decide) (by decide),
      a 4 (by decide) (by decide),a 5 (by decide) (by decide),
      a 6 (by decide) (by decide),a 7 (by decide) (by decide)⟩,a 8 (by decide) (by decide)⟩,
      a 9 (by decide) (by decide),a 10 (by decide) (by decide),a 11 (by decide) (by decide)⟩
  have upto14 (P : Nat → Prop) (a : ∀ i, 1 ≤ i → i ≤ 14 → P i) : all14 P :=
    ⟨upto11 _ (fun i l u => a i l (by omega)),a 12 (by decide) (by decide),
      a 13 (by decide) (by decide),a 14 (by decide) (by decide)⟩
  have upto17 (P : Nat → Prop) (a : ∀ i, 1 ≤ i → i ≤ 17 → P i) : all17 P :=
    ⟨upto14 _ (fun i l u => a i l (by omega)),a 15 (by decide) (by decide),
      a 16 (by decide) (by decide),a 17 (by decide) (by decide)⟩
  have upto18 (P : Nat → Prop) (a : ∀ i, 1 ≤ i → i ≤ 18 → P i) : all18 P :=
    ⟨upto17 _ (fun i l u => a i l (by omega)),a 18 (by decide) (by decide)⟩
  have upto5 (z : Bits) (a : ∀ i, 1 ≤ i → i ≤ 5 → prohibit z i) : side z :=
    ⟨a 1 (by decide) (by decide),a 2 (by decide) (by decide),a 3 (by decide) (by decide),
      a 4 (by decide) (by decide),a 5 (by decide) (by decide)⟩
  refine ⟨h.left,h.right,upto18 _ h.top,upto11 _ (fun i l u => h.sides i l (by omega)),
    upto11 _ (fun i l u => upto17 _ (fun j => h.square i j l u)),
    upto11 _ (fun i l u => upto18 _ (fun j => h.fee i j l u)),
    upto14 _ h.across,upto5 _ h.downL,upto5 _ h.downR,?_⟩
  obtain ⟨i,lo,hi,a,b⟩ := h.cross
  have choices : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [crosses,a,b]

end Strip.CrossWindow
