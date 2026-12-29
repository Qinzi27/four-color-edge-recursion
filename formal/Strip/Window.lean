import Strip.WindowDefs
import Strip.Donors

/-!
# Local windows of an actual fifteen-column chart

The cut above or below the middle row has a vertical tree edge.
Odd-height rigidity excludes an all-central row consisting entirely of
pins and horizontally isolated trees. These are global inputs to the
local window, independent of the arithmetic of token counts.
-/

namespace Strip.Window

open Grid Prune Cells Cost Band Allocation Tile

variable {w : Board 15} {T : List (Point 15)} {y r : Nat}

/-- Split the tree between rows k and k+1. A crossing edge must keep
its column and have precisely these two row indices. -/
theorem cut (K : Strip.Core.Critical w T) {a b : Point 15} (ha : a ∈ T) (hb : b ∈ T)
    (k : Nat) (lo : a.1 ≤ k) (hi : k < b.1) :
    ∃ i, (k,i) ∈ T ∧ (k+1,i) ∈ T := by
  obtain ⟨⟨s,i⟩,q,ts,tq,h₁,h₂,adj⟩ :=
    Connected.crossing K (fun a => a.1 ≤ k) ha hb lo (by omega)
  change s ≤ k at h₁
  rcases splitTouch adj with ⟨t,st,rfl⟩ | ⟨j,_,rfl⟩
  · change ¬ t ≤ k at h₂
    unfold Next at st
    have sk : s = k := by omega
    have tk : t = k+1 := by omega
    subst s t
    exact ⟨i,ts,tq⟩
  · exact False.elim (h₂ h₁)

theorem feature (D : Chart.Data w T) (odd : w.length % 2 = 1)
    (deep : Rigidity.Deep w y) (hit : ∃ i, (y,i) ∈ T) :
    (∃ i, Loose w T (y,i)) ∨ (∃ i, (y,i) ∈ T ∧ ¬ Centre i) ∨
    (∃ i j, Near i j ∧ (y,i) ∈ T ∧ (y,j) ∈ T) := by
  by_cases loose : ∃ i, Loose w T (y,i)
  · exact Or.inl loose
  by_cases edge : ∃ i j, Near i j ∧ (y,i) ∈ T ∧ (y,j) ∈ T
  · exact Or.inr (Or.inr edge)
  have mid : Mid w y := by unfold Rigidity.Deep at deep; unfold Mid; omega
  have fill (i : Fin 15) : Inside w T (y,i) := by
    by_cases pin : Marked w (y,i)
    · exact Or.inl pin
    apply Or.inr
    exact Classical.byContradiction (fun no =>
      loose ⟨i,⟨existsCell (by have h := mid.2; omega) i,pin⟩,no⟩)
  have sep : ∀ i j, (y,i) ∈ T → Near i j → (y,j) ∉ T :=
    fun i j ti ij tj => edge ⟨i,j,ij,ti,tj⟩
  exact Or.inr (Or.inl (Rigidity.sideTree D ⟨mid,fill,sep,hit⟩ deep odd))

private theorem all_of {p : Fin 15 → Prop} (h : ∀ i, p i) : allC p :=
  ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14⟩

private theorem adjacent_of {p : Fin 15 → Fin 15 → Prop}
    (h : ∀ i j : Fin 15, i.val + 1 = j.val → p i j) : pairs p :=
  ⟨h 0 1 rfl,
   h 1 2 rfl,
   h 2 3 rfl,
   h 3 4 rfl,
   h 4 5 rfl,
   h 5 6 rfl,
   h 6 7 rfl,
   h 7 8 rfl,
   h 8 9 rfl,
   h 9 10 rfl,
   h 10 11 rfl,
   h 11 12 rfl,
   h 12 13 rfl,
   h 13 14 rfl⟩

private theorem any_of {p : Fin 15 → Prop} (i : Fin 15) (h : p i) : anyC p := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  unfold anyC
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [h, true_or, or_true]

private theorem obtain_any {p : Fin 15 → Prop} (h : anyC p) : ∃ i, p i := by
  rcases h with a | a | a | a | a | a | a | a | a | a | a | a | a | a | a
  · exact ⟨0,a⟩
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩
  · exact ⟨3,a⟩
  · exact ⟨4,a⟩
  · exact ⟨5,a⟩
  · exact ⟨6,a⟩
  · exact ⟨7,a⟩
  · exact ⟨8,a⟩
  · exact ⟨9,a⟩
  · exact ⟨10,a⟩
  · exact ⟨11,a⟩
  · exact ⟨12,a⟩
  · exact ⟨13,a⟩
  · exact ⟨14,a⟩

private theorem adjacent_at {p : Fin 15 → Fin 15 → Prop} (h : pairs p)
    (i j : Fin 15) (e : i.val+1 = j.val) : p i j := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  unfold pairs at h
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq : j = 1 := by omega
    rw [eq]
    exact h.1
  · have eq : j = 2 := by omega
    rw [eq]
    exact h.2.1
  · have eq : j = 3 := by omega
    rw [eq]
    exact h.2.2.1
  · have eq : j = 4 := by omega
    rw [eq]
    exact h.2.2.2.1
  · have eq : j = 5 := by omega
    rw [eq]
    exact h.2.2.2.2.1
  · have eq : j = 6 := by omega
    rw [eq]
    exact h.2.2.2.2.2.1
  · have eq : j = 7 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.1
  · have eq : j = 8 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.1
  · have eq : j = 9 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.1
  · have eq : j = 10 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.2.1
  · have eq : j = 11 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.2.2.1
  · have eq : j = 12 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.2.2.2.1
  · have eq : j = 13 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have eq : j = 14 := by omega
    rw [eq]
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem line_of (D : Chart.Data w T) (r : Nat) (hr : r < w.length) :
    line (code D r) :=
  ⟨all_of (fun i => Tile.good D r i hr),
    adjacent_of (fun i j ij => Tile.horizontal D r i j hr ij),
    Tile.west D r hr, Tile.east D r hr⟩

theorem stack_of (D : Chart.Data w T) (r : Nat) (hr : r+1 < w.length) :
    stack (code D r) (code D (r+1)) := by
  refine ⟨all_of (fun i => Tile.vertical D r i hr), adjacent_of ?_⟩
  intro i j ij a b c d
  have near : Near i j := Or.inl ij
  have step : Next r (r+1) := Or.inl rfl
  exact Chart.square D.core
    ((x_iff D r i (by omega)).mp a) ((x_iff D r j (by omega)).mp b)
    ((x_iff D (r+1) i hr).mp c) ((x_iff D (r+1) j hr).mp d)
    (row r near) (col step i) (col step j) (row (r+1) near)
    (diffRow step i j) (diffRow step j i)

theorem rimN_of (D : Chart.Data w T) (r : Nat) (hr : r < w.length) (eq : r = 0) :
    rimN (code D r) :=
  all_of (fun i => Tile.north D r i hr eq)

theorem rimS_of (D : Chart.Data w T) (r : Nat) (eq : r+1 = w.length) :
    rimS (code D r) :=
  all_of (fun i => Tile.south D r i (by omega) eq)

theorem side_of (D : Chart.Data w T) (hy : y < w.length) (hr : r < w.length)
    (s : side (code D y) (code D r)) : Donors.Side w T y r := by
  obtain ⟨u,hu⟩ := obtain_any s.1
  have loose := (u_iff D r u hr).mp hu
  rcases s.2 with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact ⟨u,0,1,loose,by unfold Centre; omega, (x_iff D r _ hr).mp a,
      (x_iff D y _ hy).mp b, (x_iff D y _ hy).mp c, Or.inl rfl⟩
  · exact ⟨u,14,13,loose,by unfold Centre; omega, (x_iff D r _ hr).mp a,
      (x_iff D y _ hy).mp b, (x_iff D y _ hy).mp c, Or.inr rfl⟩

/-- The finite disjunction records three internal cells and the side
on which the length-four horizontal run continues. -/
private theorem runs (D : Chart.Data w T) (hr : r < w.length)
    {p : Fin 15 → Prop} (known : ∀ i, p i → Donors.Upright T r i)
    (run : five (code D r) p) : Donors.Run T r := by
  have piece (a l i j b : Fin 15) (al : a.val+1 = l.val) (li : l.val+1 = i.val)
      (ij : i.val+1 = j.val) (jb : j.val+1 = b.val)
      (e : p l ∧ p i ∧ p j ∧ (X (code D r) a ∨ X (code D r) b)) :
      Donors.Run T r := by
    obtain ⟨ul,ui,uj,ext⟩ := e
    refine ⟨l,i,j,li,ij,by unfold Centre; omega,by unfold Centre; omega,
      known _ ul, known _ ui, known _ uj, ?_⟩
    rcases ext with ta | tb
    · exact ⟨a,(x_iff D r a hr).mp ta, Or.inl al⟩
    · exact ⟨b,(x_iff D r b hr).mp tb, Or.inr jb⟩
  rcases run with a | a | a | a | a | a | a | a | a | a | a
  · exact piece 0 1 2 3 4 rfl rfl rfl rfl a
  · exact piece 1 2 3 4 5 rfl rfl rfl rfl a
  · exact piece 2 3 4 5 6 rfl rfl rfl rfl a
  · exact piece 3 4 5 6 7 rfl rfl rfl rfl a
  · exact piece 4 5 6 7 8 rfl rfl rfl rfl a
  · exact piece 5 6 7 8 9 rfl rfl rfl rfl a
  · exact piece 6 7 8 9 10 rfl rfl rfl rfl a
  · exact piece 7 8 9 10 11 rfl rfl rfl rfl a
  · exact piece 8 9 10 11 12 rfl rfl rfl rfl a
  · exact piece 9 10 11 12 13 rfl rfl rfl rfl a
  · exact piece 10 11 12 13 14 rfl rfl rfl rfl a


theorem top_of (D : Chart.Data w T) (r : Nat) (mid : Mid w r) :
    top (code D r) :=
  adjacent_of (fun i j ij => Tile.northParallel D r i j mid ij)

theorem bot_of (D : Chart.Data w T) (r : Nat) (mid : Mid w r) :
    bot (code D r) :=
  adjacent_of (fun i j ij => Tile.southParallel D r i j mid ij)

theorem runN_of (D : Chart.Data w T) (lo : 2 ≤ y) (hi : y+2 < w.length)
    (h : runN (code D (y-1)) (code D y)) : Donors.Run T (y-1) := by
  refine runs D (by omega) ?_ h
  intro i hit
  obtain ⟨t,vert⟩ := hit
  refine ⟨(x_iff D (y-1) i (by omega)).mp t, ?_⟩
  rcases vert with below | off
  · exact ⟨y,Or.inl (by omega),(x_iff D y i (by omega)).mp below⟩
  · exact ⟨y-1-1,Or.inr (by omega),Tile.above D (y-1) i ⟨by omega,by omega⟩ t off⟩

theorem runS_of (D : Chart.Data w T) (lo : 2 ≤ y) (hi : y+2 < w.length)
    (h : runS (code D (y+1)) (code D y)) : Donors.Run T (y+1) := by
  refine runs D (by omega) ?_ h
  intro i hit
  obtain ⟨t,vert⟩ := hit
  refine ⟨(x_iff D (y+1) i (by omega)).mp t, ?_⟩
  rcases vert with above | off
  · exact ⟨y,Or.inr rfl,(x_iff D y i (by omega)).mp above⟩
  · exact ⟨y+1+1,Or.inl rfl,Tile.below D (y+1) i ⟨by omega,hi⟩ t off⟩

private theorem support (D : Chart.Data w T) (mid : Mid w y) (i : Fin 15)
    (pin : P (code D y) i) : X (code D (y-1)) i ∨ X (code D (y+1)) i ∨
      ∃ j, Near i j ∧ X (code D y) j := by
  obtain ⟨lo,hi⟩ := mid
  have hy : y < w.length := by omega
  have mark : Marked w (y,i) := by
    apply Classical.byContradiction
    intro no
    exact pin.2 ((u_iff D y i hy).mpr
      ⟨⟨existsCell hy i,no⟩, fun t => pin.1 ((x_iff D y i hy).mpr t)⟩)
  obtain ⟨x,tx,adj⟩ := D.core.dominates _ mark
  rcases splitTouch adj with ⟨v,yv,rfl⟩ | ⟨j,ij,rfl⟩
  · rcases yv with eq | eq
    · subst v
      exact Or.inr (Or.inl ((x_iff D (y+1) i hi).mpr tx))
    · have ev : v = y-1 := by omega
      subst v
      exact Or.inl ((x_iff D (y-1) i (by omega)).mpr tx)
  · exact Or.inr (Or.inr ⟨j,ij,(x_iff D y j hy).mpr tx⟩)

theorem backed_of (D : Chart.Data w T) (mid : Mid w y) :
    backed (code D (y-1)) (code D y) (code D (y+1)) := by
  have first : P (code D y) 0 → X (code D (y-1)) 0 ∨ X (code D (y+1)) 0 ∨
      X (code D y) 1 := by
    intro p
    rcases support D mid 0 p with h | h | ⟨j,ij,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have eq : j = 1 := by unfold Near Next at ij; omega
      subst j
      exact Or.inr (Or.inr h)
  have last : P (code D y) 14 → X (code D (y-1)) 14 ∨ X (code D (y+1)) 14 ∨
      X (code D y) 13 := by
    intro p
    rcases support D mid 14 p with h | h | ⟨j,ij,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have eq : j = 13 := by unfold Near Next at ij; omega
      subst j
      exact Or.inr (Or.inr h)
  have inner (l i r : Fin 15) (li : l.val+1 = i.val) (ir : i.val+1 = r.val) :
      P (code D y) i → X (code D (y-1)) i ∨ X (code D (y+1)) i ∨
      X (code D y) l ∨ X (code D y) r := by
    intro p
    rcases support D mid i p with h | h | ⟨j,ij,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have eq : j = l ∨ j = r := by unfold Near Next at ij; omega
      right; right
      rcases eq with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
  exact ⟨first, inner 0 1 2 rfl rfl,
    inner 1 2 3 rfl rfl,
    inner 2 3 4 rfl rfl,
    inner 3 4 5 rfl rfl,
    inner 4 5 6 rfl rfl,
    inner 5 6 7 rfl rfl,
    inner 6 7 8 rfl rfl,
    inner 7 8 9 rfl rfl,
    inner 8 9 10 rfl rfl,
    inner 9 10 11 rfl rfl,
    inner 10 11 12 rfl rfl,
    inner 11 12 13 rfl rfl,
    inner 12 13 14 rfl rfl, last⟩

/-- Extract an allowed geometric exception to the all-central dry pattern. -/
theorem defect_of (D : Chart.Data w T) (odd : w.length % 2 = 1)
    (deep : Rigidity.Deep w y) (hit : ∃ i, (y,i) ∈ T) : defect (code D y) := by
  have hy : y < w.length := by unfold Rigidity.Deep at deep; omega
  rcases feature D odd deep hit with ⟨i,u⟩ | ⟨i,t,s⟩ | ⟨i,j,ij,ti,tj⟩
  · exact Or.inr (Or.inr (Or.inl (any_of i ((u_iff D y i hy).mpr u))))
  · have edge : i = 0 ∨ i = 14 := by unfold Centre at s; omega
    rcases edge with rfl | rfl
    · exact Or.inl ((x_iff D y 0 hy).mpr t)
    · exact Or.inr (Or.inl ((x_iff D y 14 hy).mpr t))
  · right; right; right
    intro no
    have xi : X (code D y) i := (x_iff D y i hy).mpr ti
    have xj : X (code D y) j := (x_iff D y j hy).mpr tj
    rcases ij with e | e
    · exact adjacent_at no i j e xi xj
    · exact adjacent_at no j i e xj xi

theorem fromBoard {A F : List (Point 15)} (L : Incidence.Layout w T A F)
    (D : Chart.Data w T) (lo : 2 ≤ y) (hi : y+2 < w.length)
    (odd : w.length % 2 = 1) (above : ∃ i, (y-1,i) ∈ T) (below : ∃ j, (y+1,j) ∈ T) :
    middle (code D (y-1)) (code D y) (code D (y+1)) := by
  obtain ⟨i,ti⟩ := above
  obtain ⟨j,tj⟩ := below
  have near : y-1+1 = y := by omega
  have up := cut L.core ti tj (y-1) (Nat.le_refl _) (by change y-1 < y+1; omega)
  rw [near] at up
  obtain ⟨a,ta,ta'⟩ := up
  obtain ⟨b,tb,tb'⟩ := cut L.core ti tj y (by change y-1 ≤ y; omega) (Nat.lt_succ_self _)
  have stackY := stack_of D (y-1) (by omega)
  rw [near] at stackY
  have north : cross (code D (y-1)) (code D y) :=
    any_of a ⟨(x_iff D (y-1) a (by omega)).mpr ta, (x_iff D y a (by omega)).mpr ta'⟩
  have south : cross (code D (y+1)) (code D y) :=
    any_of b ⟨(x_iff D (y+1) b (by omega)).mpr tb', (x_iff D y b (by omega)).mpr tb⟩
  exact ⟨line_of D (y-1) (by omega),line_of D y (by omega),line_of D (y+1) (by omega),
    stackY,stack_of D y (by omega),top_of D (y-1) ⟨by omega,by omega⟩,
    bot_of D (y+1) ⟨by omega,hi⟩,north,south,defect_of D odd ⟨lo,hi⟩ ⟨a,ta'⟩,
    backed_of D ⟨by omega,by omega⟩⟩

end Strip.Window
