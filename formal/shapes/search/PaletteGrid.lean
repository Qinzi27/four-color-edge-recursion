import PaletteView
import Strip.LocalNine
import PaletteCoordinates

/-!
# Projecting a real critical tree to a local colour view

Each visible pin receives its original colour and a selected colour on
release. For an edge we read the label in the direction of increasing
address. Shared labels justify the reversed order. A crossing at the
artificial right cut always points towards the larger address, even
when the exterior endpoint is a pin.

Criticality is used to rule out a tree point at a corner, where two
distinct frame directions would both read colour zero.
-/

namespace Strip.PaletteGrid

open Grid Prune Cells CornerGrid PaletteView PaletteCoordinates
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {w : Board} {T : Sites} {v u : Bool} {W H A x y z : Nat}

private structure Window (w : Board) (T : Sites) (v u : Bool) (W H A : Nat) : Prop where
  big : 23 ≤ w.length
  width : W = 10 ∨ W = 18
  height : H ≤ 11
  seen : ∀ x, inside W H x = true →
    mark w.length T v u (x/20) (x%20) = active A x

private theorem Window.good (g : Window w T v u W H A) (hx : inside W H x = true) :
    PaletteCoordinates.Good x := by
  have w0 := g.width
  have h0 := g.height
  unfold PaletteCoordinates.Good
  simp only [inside,decide_eq_true_eq] at hx
  omega

private theorem Window.tree (g : Window w T v u W H A) (hx : inside W H x = true) :
    active A x = true ↔ pt w.length v u x ∈ T := by
  have bounds := g.good hx
  rw [← g.seen x hx,mark,decide_eq_true_eq]
  exact ⟨fun h => h.2.2,fun h => ⟨bounds.1,bounds.2.2.1,h⟩⟩

private theorem Window.contact (g : Window w T v u W H A)
    (h : pin W H A x y = true) :
    PaletteCoordinates.Good x ∧ LocalNine.contact w T (pt w.length v u x) := by
  simp only [pin,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hx,nx⟩,hy⟩,ty⟩,adj⟩ := h
  have gx := g.good hx
  refine ⟨gx,PaletteCoordinates.here g.big gx,?_,_,(g.tree hy).mp ty,?_⟩
  · intro t
    exact Bool.noConfusion (nx.symm.trans ((g.tree hx).mpr t))
  · exact Core.flip (PaletteCoordinates.touch g.big gx (g.good hy) adj)

private theorem validAddress (h : PaletteCoordinates.Good x) : 0 < x ∧ x < 300 := by
  unfold PaletteCoordinates.Good at h
  omega

private theorem neighbour (hx : inside W H x = true)
    (height : H ≤ 11) (before : x/20 < H) (adj : adjacent x y = true)
    (hf : PaletteView.frame y = false) :
    PaletteCoordinates.Good y ∧ (inside W H y = true ∨ (W < y%20 ∧ x < y)) := by
  simp only [inside,decide_eq_true_eq,adjacent,Bool.or_eq_true,beq_iff_eq,
    PaletteView.frame,Bool.or_eq_false_iff,beq_eq_false_iff_ne,PaletteCoordinates.Good] at *
  omega

private theorem rimOfFrame (hx : PaletteCoordinates.Good x) (adj : adjacent x y = true)
    (f : PaletteView.frame y = true) : PaletteView.rim x = true := by
  simp only [PaletteCoordinates.Good,adjacent,PaletteView.frame,PaletteView.rim,
    Bool.or_eq_true,beq_iff_eq] at *
  omega

private theorem noTwoFrames (K : Strip.Core.Critical w T) (big : 23 ≤ w.length)
    (hx : PaletteCoordinates.Good x) (tx : pt w.length v u x ∈ T)
    (ay : adjacent x y = true) (az : adjacent x z = true) (ne : y ≠ z)
    (fy : PaletteView.frame y = true) (fz : PaletteView.frame z = true) : False := by
  have corner : x/20 = 1 ∧ (x%20 = 1 ∨ x%20 = 18) := by
    simp only [PaletteCoordinates.Good,adjacent,PaletteView.frame,Bool.or_eq_true,beq_iff_eq] at *
    omega
  apply Tight.noCorner K tx
  constructor
  · cases v <;> simp [pt,cell,yAt] <;> omega
  · cases u <;> simp [pt,cell,xAt] <;> omega

private theorem replacements (p : LocalNine.Palette w T) :
    ∃ f : Cell 18 → Fin 4, ∀ t, LocalNine.contact w T t →
      f t ≠ p.pin t ∧ (Border w t → f t ≠ 0) ∧
      ∀ q, LocalNine.contact w T q → Touch t q → f t ≠ p.pin q := by
  classical
  let f := fun t => if h : LocalNine.contact w T t then Classical.choose (p.release t h) else 0
  refine ⟨f,?_⟩
  intro t h
  dsimp only [f]
  rw [dif_pos h]
  exact Classical.choose_spec (p.release t h)

private def colour (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (v u : Bool) (i : Nat) : Fin 4 :=
  if i = 0 then 0
  else if i < 300 then p.pin (pt w.length v u i)
  else if i < 1000 then f (pt w.length v u (i-300))
  else p.label (pt w.length v u ((i-1000)/300)) (pt w.length v u ((i-1000)%300))

private theorem readPin (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (hx : PaletteCoordinates.Good x) :
    colour p f v u x = p.pin (pt w.length v u x) := by
  have h := validAddress hx
  rw [colour,if_neg (by omega), if_pos h.2]

private theorem readAlt (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (hx : PaletteCoordinates.Good x) :
    colour p f v u (300+x) = f (pt w.length v u x) := by
  have h := validAddress hx
  rw [colour, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]

private theorem readEdge (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (hx : PaletteCoordinates.Good x) (hy : PaletteCoordinates.Good y) :
    colour p f v u (edge x y) =
      p.label (pt w.length v u (min x y)) (pt w.length v u (max x y)) := by
  have ax := validAddress hx
  have ay := validAddress hy
  have a : 1000 ≤ edge x y := by unfold edge; omega
  have b : (edge x y - 1000)/300 = min x y := by unfold edge; omega
  have c : (edge x y - 1000)%300 = max x y := by unfold edge; omega
  rw [colour,if_neg (by omega),if_neg (by omega),if_neg (by omega),b,c]

/-- An unpadded neighbour uses a genuine board label. At the artificial
cut the neighbour may lie outside the visible mask. -/
private theorem realRead (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (g : Window w T v u W H A) (hx : inside W H x = true)
    (before : x/20 < H) (tx : pt w.length v u x ∈ T)
    (adj : adjacent x y = true) (hf : PaletteView.frame y = false) :
    PaletteCoordinates.Good y ∧ Touch (pt w.length v u x) (pt w.length v u y) ∧
    colour p f v u (slot W A x y) = p.label (pt w.length v u x) (pt w.length v u y) := by
  have gx := g.good hx
  obtain ⟨gy,kind⟩ := neighbour hx g.height before adj hf
  have step : Touch (pt w.length v u x) (pt w.length v u y) :=
    PaletteCoordinates.touch g.big gx gy adj
  refine ⟨gy,step,?_⟩
  simp only [slot,hf,Bool.false_eq_true,if_false,Bool.or_eq_true,decide_eq_true_eq]
  rcases kind with hy | ⟨outside,lt⟩
  · by_cases ay : active A y = true
    · have ty := (g.tree hy).mp ay
      rw [if_pos (.inr ay),readEdge p f gx gy]
      rcases Nat.le_total x y with le | le
      · rw [Nat.min_eq_left le,Nat.max_eq_right le]
      · rw [Nat.min_eq_right le,Nat.max_eq_left le]
        exact (p.shared _ _ tx ty step).symm
    · have limit : ¬ W < y%20 := by
        simp only [inside,decide_eq_true_eq] at hy
        omega
      rw [if_neg (not_or.mpr ⟨limit,ay⟩),readPin p f gy]
      have contact : LocalNine.contact w T (pt w.length v u y) :=
        ⟨PaletteCoordinates.here g.big gy,fun h => ay ((g.tree hy).mpr h),_,tx,step⟩
      exact (p.readPin _ _ tx contact step).symm
  · rw [if_pos (.inl outside),readEdge p f gx gy,Nat.min_eq_left (Nat.le_of_lt lt),
      Nat.max_eq_right (Nat.le_of_lt lt)]

private theorem frameRead (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4)
    (h : PaletteView.frame y = true) :
    colour p f v u (slot W A x y) = 0 := by
  rw [slot,if_pos h]
  rfl

private theorem different (K : Strip.Core.Critical w T)
    (p : LocalNine.Palette w T) (f : Cell 18 → Fin 4) (g : Window w T v u W H A)
    (h : star W H A x y z = true) :
    colour p f v u (slot W A x y) ≠ colour p f v u (slot W A x z) := by
  simp only [star,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hx,before⟩,ax⟩,ay⟩,az⟩,ne⟩ := h
  have gx := g.good hx
  have tx := (g.tree hx).mp ax
  cases fy : PaletteView.frame y <;> cases fz : PaletteView.frame z
  · obtain ⟨gy,ty,ry⟩ := realRead p f g hx before tx ay fy
    obtain ⟨gz,tz,rz⟩ := realRead p f g hx before tx az fz
    rw [ry,rz]
    intro eq
    exact ne (PaletteCoordinates.injective g.big gy gz (p.different _ _ _ tx
      (PaletteCoordinates.here g.big gy) (PaletteCoordinates.here g.big gz) ty tz eq))
  · obtain ⟨gy,ty,ry⟩ := realRead p f g hx before tx ay fy
    rw [ry,frameRead p f fz]
    exact p.rimLabel _ _ tx (PaletteCoordinates.here g.big gy) ty
      (PaletteCoordinates.border g.big gx (rimOfFrame gx az fz))
  · obtain ⟨gz,tz,rz⟩ := realRead p f g hx before tx az fz
    rw [frameRead p f fy,rz]
    exact Ne.symm (p.rimLabel _ _ tx (PaletteCoordinates.here g.big gz) tz
      (PaletteCoordinates.border g.big gx (rimOfFrame gx ay fy)))
  · exact False.elim (noTwoFrames K g.big gx tx ay az ne fy fz)

/-- A real palette supplies a satisfying local view in every orientation
whose visible tree positions agree with the given mask. -/
theorem project (K : Strip.Core.Critical w T) (p : LocalNine.Palette w T)
    (big : 23 ≤ w.length) (v u : Bool) (W H A : Nat)
    (width : W = 10 ∨ W = 18) (height : H ≤ 11)
    (seen : ∀ x, PaletteView.inside W H x = true →
      CornerGrid.mark w.length T v u (x/20) (x%20) = PaletteView.active A x) :
    Nonempty (PaletteView.View W H A p.missing.val) := by
  have g : Window w T v u W H A := ⟨big,width,height,seen⟩
  obtain ⟨f,alt⟩ := replacements p
  refine ⟨colour p f v u,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x i h
    obtain ⟨gx,cx⟩ := g.contact h
    rw [readPin p f gx]
    exact fun eq => p.excluded _ cx (Fin.ext eq)
  · intro x i h
    obtain ⟨pinx,rimx⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨gx,cx⟩ := g.contact pinx
    rw [readPin p f gx]
    exact p.rimPin _ cx (PaletteCoordinates.border big gx rimx)
  · intro x i h
    obtain ⟨pinx,rimx⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨gx,cx⟩ := g.contact pinx
    rw [readAlt p f gx]
    exact (alt _ cx).2.1 (PaletteCoordinates.border big gx rimx)
  · intro x i h
    obtain ⟨gx,cx⟩ := g.contact h
    rw [readAlt p f gx,readPin p f gx]
    exact (alt _ cx).1
  · intro x i y j h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨pinx,piny⟩,adj⟩ := h
    obtain ⟨gx,cx⟩ := g.contact pinx
    obtain ⟨gy,cy⟩ := g.contact piny
    rw [readPin p f gx,readPin p f gy]
    exact p.proper _ _ cx cy (PaletteCoordinates.touch big gx gy adj)
  · intro x i y j h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨pinx,piny⟩,adj⟩ := h
    obtain ⟨gx,cx⟩ := g.contact pinx
    obtain ⟨gy,cy⟩ := g.contact piny
    rw [readAlt p f gx,readPin p f gy]
    exact (alt _ cx).2.2 _ cy (PaletteCoordinates.touch big gx gy adj)
  · intro x y z h
    exact different K p f g h

end Strip.PaletteGrid
