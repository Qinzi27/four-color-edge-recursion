import Strip.PackRows
import Strip.CapExtendGrid
import Strip.Eighteen

namespace Strip.FirstCharge
open Grid Prune Cells Cost Strip.Core Band Allocation PackLedger PackSum
variable {w : Board 18} {T P F : List (Point 18)}

/- Each of the two top corners needs a token. With charge at most two
these two payments determine the entire contents of the first zone. -/
private def Due (w : Board 18) (T : List (Point 18)) (t : Token 18) :=
  Valid w T t ∧ zone w (owner w T t) = 1

private def Side (c i : Fin 18) (t : Token 18) :=
  t = .loose (0,c) false ∨ t = .rim (0,i) ∨ t = .rim (1,c)

private theorem looseDue {c : Fin 18} (loose : Loose w T (0,c)) (b : Bool) :
    Due w T (.loose (0,c) b) := by
  refine ⟨loose, ?_⟩
  simp only [owner]
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem corner (K : Critical w T) (big : 5 ≤ w.length)
    (c i : Fin 18) (edge : c = 0 ∧ i = 1 ∨ c = 17 ∧ i = 16) :
    ∃ a, Due w T a ∧ Side c i a := by
  have side : c.val = 0 ∨ c.val + 1 = 18 := by omega
  have nt : (0,c) ∉ T := fun hit => Tight.noCorner K hit ⟨.inl rfl, side⟩
  by_cases pin : Marked w (0,c)
  · obtain ⟨⟨r,j⟩, hit, adj⟩ := K.dominates _ pin
    have poss : r = 0 ∧ j = i ∨ r = 1 ∧ j = c := by
      simp only [Touch, Forward] at adj
      omega
    rcases poss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.rim (0,j), ⟨⟨hit, .inl rfl⟩, rfl⟩, .inr (.inl rfl)⟩
    · exact ⟨.rim (1,j), ⟨⟨hit, .inr (.inr side)⟩, rfl⟩, .inr (.inr rfl)⟩
  · exact ⟨_, looseDue ⟨⟨existsCell (by omega) c,pin⟩,nt⟩ false, .inl rfl⟩

private theorem only (L : Incidence.Layout w T P F) (big : 5 ≤ w.length)
    (low : charge w T P F 1 ≤ 2) {t : Token 18} (due : Due w T t) :
    Side 0 1 t ∨ Side 17 16 t := by
  obtain ⟨a, da, left⟩ := corner L.core big 0 1 (by decide)
  obtain ⟨b, db, right⟩ := corner L.core big 17 16 (by decide)
  have ne : a ≠ b := by
    rcases left with rfl | rfl | rfl <;>
      rcases right with rfl | rfl | rfl <;> decide
  by_cases ta : t = a
  · exact .inl (ta.symm ▸ left)
  by_cases tb : t = b
  · exact .inr (tb.symm ▸ right)
  have many : 3 ≤ charge w T P F 1 := by
    apply Degree.card_le (s := [t,a,b]) (by simp [ta,tb,ne])
    intro u hu
    have ok : Due w T u := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl
      · exact due
      · exact da
      · exact db
    exact List.mem_filter.mpr ⟨Total.covers L ok.1, decide_eq_true ok.2⟩
  omega

private theorem sole {i : Fin 18} (alone : ∀ j, Near i j → (0,j) ∉ T)
    {x : Cell 18} (hit : x ∈ T) (adj : Touch (0,i) x) : (1,i) ∈ T := by
  obtain ⟨r,j⟩ := x
  rcases adj with (⟨a,b⟩|⟨a,b⟩)|(⟨a,b⟩|⟨a,b⟩)
  · change 0 + 1 = r at a
    change i = j at b
    rwa [← a, ← b] at hit
  · change 0 = r at a
    exact False.elim (alone j (.inl b) (a.symm ▸ hit))
  · change r + 1 = 0 at a
    omega
  · change r = 0 at a
    exact False.elim (alone j (.inr b) (a ▸ hit))

/-- When a pin in the top row has no horizontal tree neighbour,
the tree must be directly underneath it. -/
private theorem below (K : Critical w T) {i : Fin 18} (pin : Marked w (0,i))
    (alone : ∀ j, Near i j → (0,j) ∉ T) : (1,i) ∈ T := by
  obtain ⟨⟨r,j⟩, hit, adj⟩ := K.dominates _ pin
  exact sole alone hit adj

/-- Beneath adjacent pins, the tree cannot terminate horizontally.
A third pin would have to avoid both colours. -/
private theorem continueTree (D : Chart.Data w T) (big : 5 ≤ w.length)
    {i j : Fin 18} (ij : Near i j) (hit : (1,i) ∈ T)
    (pi : Marked w (0,i)) (pj : Marked w (0,j)) : (1,j) ∈ T := by
  obtain ⟨a,ha⟩ := pi
  obtain ⟨b,hb⟩ := pj
  have g := D.paint _ hit
  have ab : a ≠ b := fun eq =>
    g.edge _ _ (.inl ⟨_,ha⟩) (.inl ⟨_,hb⟩) (row 0 ij)
      (((g.pin _ _ ha).trans eq).trans (g.pin _ _ hb).symm)
  have side := row 1 ij
  have hh : Here w (1,j) := existsCell (by omega) _
  apply Chart.forced D hit side hh
  intro pal
  rcases Chart.third D (D.pins _ _ ha) (D.pins _ _ hb) ab pal with eq|eq
  · have clash := Chart.unique D hit side (col (.inr rfl) i)
      hh (here ha) (eq.trans (g.pin _ _ ha).symm)
    cases clash
  · exact Chart.pinConflict D hit side hh (col (.inr rfl) j) hb (by simp) eq

/-- A top tree site with only pins beside it needs a downward edge.
The unused non-frame colour must be seen by its omission witness. -/
private theorem down (D : Chart.Data w T) {i : Fin 18} (hit : (0,i) ∈ T)
    (alone : ∀ j, Near i j → (0,j) ∉ T) : (1,i) ∈ T := by
  rcases Core.covered D.core hit (D.paint _ hit) D.s with ⟨_,eq⟩ | ⟨⟨r,j⟩, adj, good, eq⟩
  · exact False.elim (D.sf eq)
  have tree : (r,j) ∈ T := by
    rcases good with ⟨a,pin⟩ | mem
    · have eq' := eq.symm.trans ((D.paint _ hit).pin _ _ pin)
      exact False.elim ((D.pins _ _ pin).elim
        (fun h => D.sa (eq'.trans h)) (fun h => D.sb (eq'.trans h)))
    · exact List.mem_of_mem_erase mem
  exact sole alone tree adj

/-- If the top pair pays only the compulsory two charges, row one
is a standard cut, in zero-based coordinates. -/
theorem standard (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    (big : 5 ≤ w.length) (low : charge w T P F 1 ≤ 2) :
    TwoSmall.Standard T 1 := by
  have probe := @only w T P F L big low
  have pin (i : Fin 18) (abs : (0,i) ∉ T) : Marked w (0,i) := by
    apply Classical.byContradiction
    intro unmarked
    have h := @probe _ (looseDue ⟨⟨existsCell (by omega) i,unmarked⟩, abs⟩ true)
    simp [Side] at h
  have possible (i : Fin 18) (hit : (0,i) ∈ T) : i = 1 ∨ i = 16 := by
    have h := @probe (.rim (0,i)) ⟨⟨hit, .inl rfl⟩,rfl⟩
    simpa [Side] using h
  have straight {i j : Fin 18} {r : Nat} (inside : Centre i)
      (ij : Near i j) (adj : Next 1 r)
      (ti : (1,i) ∈ T) (tj : (1,j) ∈ T) : (r,i) ∉ T := by
    intro arm
    have bend := Angles.fromArms ti tj arm rfl rfl ij adj
    have h := @probe (.bend (r,j) (1,i))
      ⟨⟨Angles.opposite L.core bend,bend⟩,by simp [owner,inside,zone]⟩
    simp [Side] at h
  have clean (i : Fin 18) (avoid : i ≠ 1 ∧ i ≠ 16) : Marked w (0,i) :=
    pin i (fun hit => (possible i hit).elim avoid.1 avoid.2)
  have alone (i : Fin 18) (safe : i = 1 ∨ i = 3 ∨ i = 14 ∨ i = 16)
      (j : Fin 18) (ij : Near i j) : (0,j) ∉ T := by
    intro hit
    have spot := possible j hit
    unfold Near Next at ij
    omega
  have left := below L.core (clean 3 (by decide)) (alone 3 (by decide))
  have right := below L.core (clean 14 (by decide)) (alone 14 (by decide))
  have nt (i : Fin 18) : (0,i) ∉ T := by
    intro hit
    rcases possible i hit with rfl|rfl
    · have atTwo := continueTree D big (j:=2) (.inr rfl) left
        (clean _ (by decide)) (clean _ (by decide))
      exact straight (by unfold Centre; decide) (by unfold Near Next; decide) (.inr rfl)
        (down D hit (alone _ (by decide))) atTwo hit
    · have atFifteen := continueTree D big (j:=15) (.inl rfl) right
        (clean _ (by decide)) (clean _ (by decide))
      exact straight (by unfold Centre; decide) (by unfold Near Next; decide) (.inr rfl)
        (down D hit (alone _ (by decide))) atFifteen hit
  have full (i : Fin 18) : (1,i) ∈ T := below L.core (pin i (nt i)) (fun j _ => nt j)
  refine ⟨full,fun i lo hi => ⟨nt _,?_⟩⟩
  exact straight ⟨lo,by omega⟩ (.inl rfl) (.inl rfl) (full i) (full ⟨i.val+1,by omega⟩)

/-- Retain the surplus of the first zone when summing the internal
interval. At the equality threshold this surplus vanishes. -/
theorem tight (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    (odd : w.length % 2 = 1) (high : 5 ≤ w.length)
    (rich : 34*w.length + 12 ≤ w.length + 3*countWord w)
    (avoid : ∀ i, 2 ≤ i → i+3 ≤ w.length → ¬ TwoSmall.Standard T i) :
    charge w T P F 1 = 2 := by
  classical
  have localPay := PackSum.bound (a:=2) (n:=w.length-4)
    (d:=fun i => charge w T P F i - 2)
    (s:=fun i => if TwoSmall.Standard T i then 1 else 0)
    (fun i l h => PackBill.allowance PackRows.verified L D odd l (by omega))
  have empty : (List.range' 2 (w.length-4)).filter
      (fun i => decide (TwoSmall.Standard T i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hi
    obtain ⟨lo,up⟩ := List.mem_range'_1.mp mem
    exact avoid i lo (by omega) (of_decide_eq_true ok)
  rw [PackSum.filter (TwoSmall.Standard T),empty,List.length_nil] at localPay
  have sub := PackSum.part (fun i => charge w T P F i - 2)
    (a:=2) (n:=w.length-3) (b:=2) (k:=w.length-4) (by omega) (by omega)
  have bill := PackSum.less (charge w T P F) (a:=1) (n:=w.length-2)
    (fun i l h => two L D odd high l (by omega))
  have limit : PackSum.total (charge w T P F) 1 (w.length-2) ≤ Incidence.cost w T P F := size L
  have id := Incidence.identity L
  have front := PackSum.front (fun i => charge w T P F i - 2) 1 (w.length-3)
  rw [show w.length-3+1 = w.length-2 by omega, show 1+1=2 by decide] at front
  have base := two L D odd high (y:=1) (by decide) (by omega)
  omega

/-- A sufficiently heavy two-colour board admits a standard cut,
including the first internal row. -/
theorem cut (h : (rect 18 2).minimal w) (odd : w.length % 2 = 1)
    (high : 5 ≤ w.length) (rich : 34*w.length + 12 ≤ w.length + 3*countWord w) :
    ∃ T y, Critical w T ∧ 1 ≤ y ∧ y+1 < w.length ∧ TwoSmall.Standard T y := by
  have many : 2 < countWord w := by omega
  obtain ⟨T,P,F,L⟩ := Incidence.layout h many
  obtain ⟨D⟩ := Chart.obtainData h many L.core
  by_cases middle : ∃ i, 2 ≤ i ∧ i+3 ≤ w.length ∧ TwoSmall.Standard T i
  · obtain ⟨i,lo,hi,Y⟩ := middle
    exact ⟨T,i,L.core,by omega,by omega,Y⟩
  have bill := tight L D odd high rich (fun i lo hi Y => middle ⟨i,lo,hi,Y⟩)
  exact ⟨T,1,L.core,by decide,by omega,standard L D high (Nat.le_of_eq bill)⟩

/-- At the two remaining heights, any value above the available lower
bound forces a cut. Inserting two combs adds six rows and 68 pins. -/
theorem grow (m : Nat) (cases : m = 37 ∨ m = 65) :
    optimum 18 2 m + 68 ≤ optimum 18 2 (m+6) := by
  have lower := (Lower.all18 (m+6) (by omega) (by omega)).1
  by_cases rich : 34*m + 12 ≤ m + 3*optimum 18 2 m
  · obtain ⟨w,len,h,eq⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
    obtain ⟨T,y,K,lo,hi,Y⟩ := cut h (by omega) (by omega) (by omega)
    have ext := CapRows.extendAt h (by omega) K lo hi Y 2
    rw [len,eq] at ext
    exact (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).2 _ ext
  · rcases cases with rfl|rfl
    · change 478 ≤ _ at lower
      omega
    · change 786 ≤ _ at lower
      omega

end Strip.FirstCharge
