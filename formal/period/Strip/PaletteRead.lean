import Strip.Probes
import Strip.ReleasePair

/-!
# Reading shared edge labels and pin colours at a reflected end

The same slot represents an edge for both of its endpoints. At a
tree–pin edge the label is taken from the tree endpoint. A direction
leaving the board reads the frame colour zero. Two such directions at
a tree point are impossible by criticality.
-/
namespace Strip.PaletteWindow

open Grid Prune Cells CornerGrid CornerCost LocalNine
set_option maxHeartbeats 3000000

variable {w : Board} {T : Sites} {u v : Bool} {x y z : Point}

def valid (m : Nat) (x : Point) : Prop :=
  1 ≤ x.1 ∧ x.1 ≤ m ∧ 1 ≤ x.2 ∧ x.2 ≤ 18

private instance (m : Nat) (x : Point) : Decidable (valid m x) := by
  unfold valid
  infer_instance

private def onRim (x : Point) := x.1 = 1 ∨ x.2 = 1 ∨ x.2 = 18

private def near (x y : Point) :=
  (x.1 = y.1 ∧ (x.2+1 = y.2 ∨ y.2+1 = x.2)) ∨
  (x.2 = y.2 ∧ (x.1+1 = y.1 ∨ y.1+1 = x.1))

def pt (m : Nat) (v u : Bool) (x : Point) := cell m v u x.1 x.2

private theorem here (gx : valid w.length x) :
    Here w (pt w.length v u x) := by
  have h : (pt w.length v u x).1 < w.length := by
    unfold valid at gx
    cases v <;> simp [pt,cell,yAt] <;> omega
  exact ⟨_,List.getElem?_eq_getElem h⟩

private theorem rim (gx : valid w.length x) (r : onRim x) :
    Border w (pt w.length v u x) := by
  unfold valid at gx
  unfold onRim at r
  cases v <;> cases u <;> simp [Border,pt,cell,yAt,xAt] <;> omega

private theorem step {m : Nat} (gx : valid m x) (gy : valid m y) (a : near x y) :
    Touch (pt m v u x) (pt m v u y) := by
  unfold valid at gx gy
  unfold near at a
  cases v <;> cases u <;> simp [Touch,Forward,pt,cell,yAt,xAt,Fin.ext_iff] <;> omega

private theorem inj {m : Nat} (gx : valid m x) (gy : valid m y)
    (e : pt m v u x = pt m v u y) : x = y := by
  unfold valid at gx gy
  cases v <;> cases u <;> simp [pt,cell,yAt,xAt,Fin.ext_iff] at e <;>
    apply Prod.ext <;> omega

def link (p : Palette w T) (v u : Bool) (x y : Point) : Fin 4 :=
  if valid w.length x ∧ valid w.length y then
    if pt w.length v u x ∈ T then p.label (pt w.length v u x) (pt w.length v u y)
    else p.label (pt w.length v u y) (pt w.length v u x)
  else 0

private theorem forward (p : Palette w T) (gx : valid w.length x)
    (tx : pt w.length v u x ∈ T) :
    link p v u x y =
      if valid w.length y then p.label (pt w.length v u x) (pt w.length v u y) else 0 := by
  simp only [link,gx,tx,true_and,if_true]

private theorem backward (p : Palette w T) (gx : valid w.length x)
    (tx : pt w.length v u x ∈ T) (a : near x y) :
    link p v u y x = link p v u x y := by
  rw [forward p gx tx]
  by_cases gy : valid w.length y
  · rw [link,if_pos ⟨gy,gx⟩,if_pos gy]
    split
    · exact (p.shared _ _ tx (by assumption) (step gx gy a)).symm
    · rfl
  · simp [link,gy]

private theorem distinct (K : Strip.Core.Critical w T) (p : Palette w T)
    (gx : valid w.length x) (hi : x.1 < w.length) (tx : pt w.length v u x ∈ T)
    (ay : near x y) (az : near x z) (ne : y ≠ z) :
    link p v u x y ≠ link p v u x z := by
  rw [forward p gx tx,forward p gx tx]
  have edge (a : Point) (adj : near x a) (out : ¬ valid w.length a) : onRim x := by
    unfold near at adj
    unfold valid at gx out
    unfold onRim
    omega
  by_cases gy : valid w.length y <;> by_cases gz : valid w.length z
  · rw [if_pos gy,if_pos gz]
    exact fun e => ne (inj gy gz (p.different _ _ _ tx (here gy) (here gz)
      (step gx gy ay) (step gx gz az) e))
  · rw [if_pos gy,if_neg gz]
    exact p.rimLabel _ _ tx (here gy) (step gx gy ay) (rim gx (edge z az gz))
  · rw [if_neg gy,if_pos gz]
    exact Ne.symm (p.rimLabel _ _ tx (here gz) (step gx gz az) (rim gx (edge y ay gy)))
  · have corner : x.1 = 1 ∧ (x.2 = 1 ∨ x.2 = 18) := by
      unfold near at ay az
      unfold valid at gx gy gz
      have diff : y.1 ≠ z.1 ∨ y.2 ≠ z.2 := Classical.byContradiction fun h =>
        ne (Prod.ext (by omega) (by omega))
      omega
    apply False.elim
    apply Tight.noCorner K tx
    cases v <;> cases u <;> simp [pt,cell,yAt,xAt] <;> omega

private theorem starOf (K : Strip.Core.Critical w T) (p : Palette w T) (i j : Nat)
    (gx : valid w.length (i,j)) (hi : i < w.length) (tx : pt w.length v u (i,j) ∈ T) :
    star (link p v u (i,j-1) (i,j-1+1)) (link p v u (i,j) (i,j+1))
      (link p v u (i-1,j) (i-1+1,j)) (link p v u (i,j) (i+1,j)) := by
  have il : 1 ≤ i := gx.1
  have jl : 1 ≤ j := gx.2.2.1
  have l : near (i,j) (i,j-1) := .inl ⟨rfl,.inr (by simp; omega)⟩
  have r : near (i,j) (i,j+1) := .inl ⟨rfl,.inl rfl⟩
  have t : near (i,j) (i-1,j) := .inr ⟨rfl,.inr (by simp; omega)⟩
  have b : near (i,j) (i+1,j) := .inr ⟨rfl,.inl rfl⟩
  rw [Nat.sub_add_cancel il,Nat.sub_add_cancel jl,backward p gx tx l,backward p gx tx t]
  have d {a b : Point} := @distinct w T u v (i,j) a b
  refine ⟨d K p gx hi tx l r ?_,d K p gx hi tx l t ?_,d K p gx hi tx l b ?_,
    d K p gx hi tx r t ?_,d K p gx hi tx r b ?_,d K p gx hi tx t b ?_⟩ <;>
    simp [Prod.mk.injEq] <;> omega

noncomputable def pinAt (w : Board) (T : Sites) (v u : Bool) (x : Point) : Bool := by
  classical
  exact decide (contact w T (pt w.length v u x))

theorem pinAt_iff :
    pinAt w T v u x = true ↔ contact w T (pt w.length v u x) := by
  classical
  simp [pinAt]

theorem tree_iff (gx : valid w.length x) :
    bits w.length T v u x.1 x.2 = true ↔ pt w.length v u x ∈ T := by
  simp [bits,gx.2.2.2,mark,pt,show 0 < x.1 from gx.1,show 0 < x.2 from gx.2.2.1]

private def Change (p : Palette w T) (f : Cell 18 → Fin 4) :=
  ∀ a, contact w T a → f a ≠ p.pin a ∧ (Border w a → f a ≠ 0) ∧
    ∀ b, contact w T b → Touch a b → f a ≠ p.pin b

private theorem replacements (p : Palette w T) : ∃ f, Change p f := by
  classical
  refine ⟨fun t => if h : contact w T t then Classical.choose (p.release t h) else 0,?_⟩
  intro t h
  simp only [dif_pos h]
  exact Classical.choose_spec (p.release t h)

private theorem pair (p : Palette w T) {f : Cell 18 → Fin 4} (change : Change p f)
    (gx : valid w.length x) (gy : valid w.length y) (a : near x y) :
    adjacent (bits w.length T v u x.1 x.2) (bits w.length T v u y.1 y.2)
      (pinAt w T v u x) (pinAt w T v u y)
      (p.pin (pt w.length v u x)) (p.pin (pt w.length v u y))
      (f (pt w.length v u x)) (f (pt w.length v u y)) (link p v u x y) := by
  have adj := step (v:=v) (u:=u) gx gy a
  simp only [adjacent,← Bool.not_eq_true,tree_iff gx,tree_iff gy,pinAt_iff]
  refine ⟨?_,?_,?_⟩
  · intro tx ny
    have cy : contact w T (pt w.length v u y) := ⟨here gy,ny,_,tx,adj⟩
    rw [forward p gx tx,if_pos gy]
    exact ⟨cy,p.readPin _ _ tx cy adj⟩
  · intro ty nx
    have cx : contact w T (pt w.length v u x) := ⟨here gx,nx,_,ty,Core.flip adj⟩
    rw [link,if_pos ⟨gx,gy⟩,if_neg nx]
    exact ⟨cx,p.readPin _ _ ty cx (Core.flip adj)⟩
  · intro cx cy
    exact ⟨p.proper _ _ cx cy adj,(change _ cx).2.2 _ cy adj,(change _ cy).2.2 _ cx (Core.flip adj)⟩

private theorem borderOf (p : Palette w T) {f : Cell 18 → Fin 4} (change : Change p f)
    (gx : valid w.length x) (r : onRim x) {e : Fin 4} (zero : e = 0) :
    frame (pinAt w T v u x) (p.pin (pt w.length v u x)) (f (pt w.length v u x)) e := by
  refine ⟨zero,fun yes => ?_⟩
  have h := pinAt_iff.mp yes
  exact ⟨p.rimPin _ h (rim gx r),(change _ h).2.1 (rim gx r)⟩

private theorem usingChange (K : Strip.Core.Critical w T) (p : Palette w T)
    {f : Cell 18 → Fin 4} (ch : Change p f) (big : 23 ≤ w.length) (v u : Bool) :
    Rules p.missing (bits w.length T v u)
      (fun i j => pinAt w T v u (i,j))
      (fun i j => p.pin (cell w.length v u i j))
      (fun i j => f (cell w.length v u i j))
      (fun i j => link p v u (i,j) (i,j+1))
      (fun i j => link p v u (i,j) (i+1,j)) := by
  constructor
  · intro i j il ih jl jh
    have gx : valid w.length (i,j) := ⟨il,by simp; omega,jl,jh⟩
    refine ⟨?_,?_⟩
    · intro tree
      have tx := (tree_iff gx).mp tree
      exact ⟨Bool.eq_false_iff.mpr fun e => (pinAt_iff.mp e).2.1 tx,
        starOf K p i j gx (by omega) tx⟩
    · intro c
      have cx := pinAt_iff.mp c
      exact ⟨p.excluded _ cx,(ch _ cx).1⟩
  · intro i j il ih jl jh
    exact pair (x:=(i,j)) (y:=(i,j+1)) p ch
      (by simp [valid]; omega) (by simp [valid]; omega) (.inl ⟨rfl,.inl rfl⟩)
  · intro i j il ih jl jh
    exact pair (x:=(i,j)) (y:=(i+1,j)) p ch
      (by simp [valid]; omega) (by simp [valid]; omega) (.inr ⟨rfl,.inl rfl⟩)
  · intro j jl jh
    exact borderOf (x:=(1,j)) p ch (by simp [valid]; omega) (.inl rfl)
      (by simp [link,valid])
  · intro i il ih
    exact borderOf (x:=(i,1)) p ch (by simp [valid]; omega) (.inr (.inl rfl))
      (by simp [link,valid])
  · intro i il ih
    exact borderOf (x:=(i,18)) p ch (by simp [valid]; omega) (.inr (.inr rfl))
      (by simp [link,valid])

/-- Select a release for each pin separately. The same assignments work
throughout the twelve-row rectangle and all of its subrectangles. -/
theorem project (K : Strip.Core.Critical w T) (p : Palette w T) (big : 23 ≤ w.length)
    (v u : Bool) : ∃ C P A H V, Rules p.missing (bits w.length T v u) C P A H V := by
  obtain ⟨f,ch⟩ := replacements p
  exact ⟨_,_,_,_,_,usingChange K p ch big v u⟩

/-- Use the diagonal of a fixed family of released boards. This makes the
replacement colour literally the one used in the corresponding probe. -/
theorem projectReads (K : Strip.Core.Critical w T) (p : Palette w T)
    {g : Cell 18 → ReleasePair.Sheet} (R : ReleasePair.Reads w T p.pin g)
    (big : 23 ≤ w.length) (v u : Bool) :
    Rules p.missing (bits w.length T v u)
      (fun i j => pinAt w T v u (i,j))
      (fun i j => p.pin (cell w.length v u i j))
      (fun i j => g (cell w.length v u i j) (cell w.length v u i j))
      (fun i j => link p v u (i,j) (i,j+1))
      (fun i j => link p v u (i,j) (i+1,j)) :=
  usingChange K p (f := fun x => g x x) R.release big v u

/-- The final vertical label of a window is the common tree-edge
colour in physical coordinates, for either choice of reflections. -/
theorem seam (p : Palette w T) (big : 23 ≤ w.length) (v u : Bool)
    (j : Nat) (jl : 1 ≤ j) (jh : j ≤ 18)
    (x : bits w.length T v u 11 j = true) (_y : bits w.length T v u 12 j = true) :
    link p v u (11,j) (12,j) =
      p.label (cell w.length v u 11 j) (cell w.length v u 12 j) := by
  have a : valid w.length (11,j) := ⟨by simp,by simp; omega,jl,jh⟩
  have b : valid w.length (12,j) := ⟨by simp,by simp; omega,jl,jh⟩
  rw [forward p a ((tree_iff a).mp x),if_pos b]
  rfl

/-- The four probe columns determine their own release coordinates.
Each probe is read in one colouring, including the colours at the
released pin and every retained pin adjacent to the probe. -/
theorem readProbes (p : Palette w T) {g : Cell 18 → ReleasePair.Sheet}
    (R : ReleasePair.Reads w T p.pin g) (big : 23 ≤ w.length) (v u : Bool) :
    ∃ Q, Probes (fun i j => pinAt w T v u (i,j))
      (fun i j => p.pin (cell w.length v u i j))
      (fun i j => g (cell w.length v u i j) (cell w.length v u i j)) Q := by
  let dest (j : Nat) : Point :=
    if j=1 ∨ j=18 then (8,j) else if j=15 then (7,16) else (7,3)
  let Q : Paint := fun i j => g (pt w.length v u (dest j)) (cell w.length v u i j)
  have probe (j y i : Nat) (h : (j=1 ∨ j=18) ∧ y=8 ∧ i=j ∨
      (j=15 ∧ i=16 ∨ j=4 ∧ i=3) ∧ y=7) :
      Q 7 j = g (cell w.length v u y i) (cell w.length v u 7 j) ∧
      valid w.length (7,j) ∧ valid w.length (y,i) ∧
      ReleasePair.Test w T p.pin g (cell w.length v u y i) (cell w.length v u 7 j) := by
    have eq : dest j = (y,i) := by
      unfold dest
      split
      · exact Prod.ext (by simp; omega) (by simp; omega)
      split <;> exact Prod.ext (by simp; omega) (by simp; omega)
    have a : valid w.length (7,j) := by simp only [valid]; omega
    have b : valid w.length (y,i) := by simp only [valid]; omega
    have adj : near (7,j) (y,i) := by simp only [near]; omega
    refine ⟨?_,a,b,R.test (here a) (step a b adj)⟩
    simp only [Q,eq,pt]
  refine ⟨Q,?_⟩
  constructor
  · intro j edge
    obtain ⟨e,a,_,q⟩ := probe j 8 j (.inl ⟨edge,rfl,rfl⟩)
    rw [e]
    exact q.frame (rim a (.inr edge))
  · intro j edge pin
    obtain ⟨e,_,_,q⟩ := probe j 8 j (.inl ⟨edge,rfl,rfl⟩)
    rw [e]
    exact q.different (pinAt_iff.mp pin)
  · intro j k edge pin
    obtain ⟨e,_,_,q⟩ := probe j 7 k (.inr ⟨edge,rfl⟩)
    rw [e]
    exact q.different (pinAt_iff.mp pin)
  · intro j y i k h r kl kh adj ne pin keep
    obtain ⟨e,a,b,q⟩ := probe j y i h
    rw [e]
    have c : valid w.length (r,k) := by simp only [valid]; omega
    have s : near (7,j) (r,k) := by simp only [near]; omega
    refine q.retained (pinAt_iff.mp pin) _ (pinAt_iff.mp keep) ?_ (step a c s)
    intro same
    have eq := inj (v:=v) (u:=u) c b same
    simp only [Prod.mk.injEq] at eq
    omega

end Strip.PaletteWindow
