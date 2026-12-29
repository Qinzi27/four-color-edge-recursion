import Strip.Rigidity
import Strip.Allocation

/-!
This is the width-eighteen specialization of Strip.Tile.

# From a critical chart to a four-direction tile

We rename the actual frame, spare and two prescribed colours by
0, 1, 2 and 3 respectively. At a tree cell each direction is read
in the deletion witness for that cell. At a pin all directions are
set to its prescribed colour. At loose cells no labels are needed.
-/

namespace Strip.PackTile

open Grid Prune Cells Cost Band Allocation

structure CellCode where
  x : Bool
  u : Bool
  n : Fin 4
  w : Fin 4
  s : Fin 4
  e : Fin 4
deriving DecidableEq

def Pin (p : Fin 4) : Prop := p = 2 ∨ p = 3

def Good (a : CellCode) : Prop :=
  (a.x = true → a.u = false ∧ a.n ≠ a.w ∧ a.n ≠ a.s ∧ a.n ≠ a.e ∧
    a.w ≠ a.s ∧ a.w ≠ a.e ∧ a.s ≠ a.e) ∧
  (a.x = false → a.u = true ∨ (Pin a.n ∧ a.n = a.w ∧ a.n = a.s ∧ a.n = a.e))

def Link (a b : CellCode) (p q : Fin 4) : Prop :=
  ((a.x = true ∨ b.x = true) → a.u = false ∧ b.u = false ∧ p = q) ∧
  (a.x = false → b.x = false → a.u = true ∨ b.u = true ∨ p ≠ q)

def Parallel (a b : CellCode) (p q : Fin 4) : Prop :=
  a.x = true → b.x = true → p ≠ q ∧ (Pin p ∨ Pin q)

variable {w : Board 18} {T : List (Point 18)}

set_option maxHeartbeats 3000000

private def tag (D : Chart.Data w T) (c : Fin 4) : Fin 4 :=
  if c = 1 then 0 else if c = D.a then 2 else if c = D.b then 3 else 1

private theorem injective (D : Chart.Data w T) {c d : Fin 4} (same : tag D c = tag D d) :
    c = d := by
  have ab := D.ab
  have af := D.af
  have bf := D.bf
  unfold tag at same
  repeat' first | omega | split at same

private theorem isPin (D : Chart.Data w T) {c : Fin 4} (p : Chart.Pal D c) :
    Pin (tag D c) := by
  rcases p with rfl | rfl
  · exact Or.inl (by simp [tag, D.af])
  · exact Or.inr (by simp [tag, D.bf, Ne.symm D.ab])

private noncomputable def read (D : Chart.Data w T) (p : Point 18) (d : Fin 4) : Fin 4 := by
  classical
  exact if t : p ∈ T then Classical.choose ((Tight.saturated D.core t (D.paint _ t)).1 d)
    else if h : Marked w p then Classical.choose h else 1

private noncomputable def face (D : Chart.Data w T) (p : Point 18) (d : Fin 4) : Fin 4 :=
  tag D (read D p d)

private noncomputable def cell (D : Chart.Data w T) (p : Point 18) : CellCode := by
  classical
  exact ⟨decide (p ∈ T), decide (Loose w T p), face D p 0, face D p 2, face D p 1, face D p 3⟩

/-- The directional indices in Tight are north, south, west, east. -/
noncomputable def code (D : Chart.Data w T) (r : Nat) (i : Fin 18) : CellCode :=
  cell D (r,i)

variable {p q : Point 18} {d e : Fin 4}

private theorem tree (D : Chart.Data w T) (p : Point 18) :
    (cell D p).x = true ↔ p ∈ T := by simp [cell]

private theorem loose (D : Chart.Data w T) (p : Point 18) :
    (cell D p).u = true ↔ Loose w T p := by simp [cell]

/-- For the padded arrays used by the column fee computation, the
bits remain defined even outside the row range of the board. -/
theorem x_all (D : Chart.Data w T) (r : Nat) (i : Fin 18) :
    (code D r i).x = true ↔ (r,i) ∈ T := tree D _

theorem u_all (D : Chart.Data w T) (r : Nat) (i : Fin 18) :
    (code D r i).u = true ↔ Loose w T (r,i) := loose D _

theorem x_iff (D : Chart.Data w T) (r : Nat) (i : Fin 18) (_hr : r < w.length) :
    (code D r i).x = true ↔ (r,i) ∈ T := tree D _

theorem u_iff (D : Chart.Data w T) (r : Nat) (i : Fin 18) (_hr : r < w.length) :
    (code D r i).u = true ↔ Loose w T (r,i) := loose D _

private theorem held (D : Chart.Data w T) (hp : p ∈ T) : (cell D p).u = false := by
  simp [cell, Loose, hp]

private theorem listed (D : Chart.Data w T) (hp : p ∈ T) (d : Fin 4) :
    Tight.Slot w T p (D.L p) d (read D p d) := by
  rw [read, dif_pos hp]
  exact Classical.choose_spec ((Tight.saturated D.core hp (D.paint _ hp)).1 d)

private theorem label (D : Chart.Data w T) (hp : p ∈ T) (hq : Here w q)
    (adj : Touch p q) (step : Tight.Step p q d) :
    face D p d = tag D (D.L p q) := by
  apply congrArg (tag D)
  exact Tight.slotUnique D.core (listed D hp d)
    (Or.inr ⟨q,step,Chart.inner D hp adj hq,rfl⟩)

private theorem unequal (D : Chart.Data w T) (hp : p ∈ T) (ne : d ≠ e) :
    face D p d ≠ face D p e := by
  intro same
  have eq := injective D same
  have a := listed D hp d
  rw [eq] at a
  exact ne ((Tight.saturated D.core hp (D.paint _ hp)).2 d e _ a (listed D hp e))

private theorem actualPin (D : Chart.Data w T) (h : Marked w p) (d : Fin 4) :
    face D p d = tag D (Classical.choose h) := by
  have no : p ∉ T := fun t => (D.core.sub _ t).2 h
  rw [face, read, dif_neg no, dif_pos h]

private theorem pinned (D : Chart.Data w T) (hp : Here w p)
    (off : (cell D p).x = false) (fixed : (cell D p).u ≠ true) :
    Marked w p := by
  apply Classical.byContradiction
  intro no
  apply fixed
  apply (loose D p).mpr
  refine ⟨⟨hp,no⟩,?_⟩
  intro t
  exact Bool.false_ne_true (off.symm.trans ((tree D p).mpr t))

theorem good (D : Chart.Data w T) (r : Nat) (i : Fin 18) (hr : r < w.length) :
    Good (code D r i) := by
  constructor
  · intro tx
    have t := (x_iff D r i hr).mp tx
    exact ⟨held D t, unequal D t (by decide), unequal D t (by decide),
      unequal D t (by decide), unequal D t (by decide), unequal D t (by decide),
      unequal D t (by decide)⟩
  · intro off
    by_cases h : (code D r i).u = true
    · exact Or.inl h
    have pin := pinned D (existsCell hr i) off h
    have val := isPin D (D.pins _ _ (Classical.choose_spec pin))
    right
    change Pin (face D (r,i) 0) ∧ face D (r,i) 0 = face D (r,i) 2 ∧
      face D (r,i) 0 = face D (r,i) 1 ∧ face D (r,i) 0 = face D (r,i) 3
    rw [actualPin D pin 0, actualPin D pin 1, actualPin D pin 2, actualPin D pin 3]
    exact ⟨val,rfl,rfl,rfl⟩

private theorem fromTree (D : Chart.Data w T) (tp : p ∈ T) (hq : Here w q)
    (adj : Touch p q) (forward : Tight.Step p q d) (back : Tight.Step q p e) :
    (cell D p).u = false ∧ (cell D q).u = false ∧ face D p d = face D q e := by
  have known := Chart.inner D tp adj hq
  refine ⟨held D tp, ?_, ?_⟩
  · rcases known with pin | mem
    · simp [cell, Loose, Free, pin]
    · exact held D (List.mem_of_mem_erase mem)
  · rw [label D tp hq adj forward]
    rcases known with pin | mem
    · rw [actualPin D pin e, (D.paint _ tp).pin _ _ (Classical.choose_spec pin)]
    · have tq := List.mem_of_mem_erase mem
      rw [label D tq (D.core.sub _ tp).1 (Core.flip adj) back, D.rev _ _ tp tq adj]

private theorem join (D : Chart.Data w T) (hp : Here w p) (hq : Here w q)
    (adj : Touch p q) (forward : Tight.Step p q d) (back : Tight.Step q p e) :
    Link (cell D p) (cell D q) (face D p d) (face D q e) := by
  constructor
  · rintro (px | qx)
    · exact fromTree D ((tree D p).mp px) hq adj forward back
    · obtain ⟨uq,up,same⟩ := fromTree D ((tree D q).mp qx) hp (Core.flip adj) back forward
      exact ⟨up,uq,same.symm⟩
  · intro px qx
    by_cases pu : (cell D p).u = true
    · exact Or.inl pu
    by_cases qu : (cell D q).u = true
    · exact Or.inr (Or.inl qu)
    have a := pinned D hp px pu
    have b := pinned D hq qx qu
    obtain ⟨x,tx,_⟩ := D.core.dominates _ a
    have g := D.paint _ tx
    right
    right
    rw [actualPin D a d, actualPin D b e]
    intro same
    exact g.edge p q (Or.inl a) (Or.inl b) adj
      ((g.pin _ _ (Classical.choose_spec a)).trans
        ((injective D same).trans (g.pin _ _ (Classical.choose_spec b)).symm))

theorem horizontal (D : Chart.Data w T) (r : Nat) (i j : Fin 18)
    (hr : r < w.length) (ij : i.val + 1 = j.val) :
    Link (code D r i) (code D r j) (code D r i).e (code D r j).w :=
  join D (d := 3) (e := 2) (existsCell hr i) (existsCell hr j) (row r (Or.inl ij))
    (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,ij⟩))) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,ij⟩)))

theorem vertical (D : Chart.Data w T) (r : Nat) (i : Fin 18) (hr : r+1 < w.length) :
    Link (code D r i) (code D (r+1) i) (code D r i).s (code D (r+1) i).n :=
  join D (d := 1) (e := 0) (p := (r,i)) (q := (r+1,i))
    (existsCell (by omega) i) (existsCell hr i) (col (Or.inl rfl) i)
    (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (Or.inl ⟨rfl,rfl,rfl⟩)

private theorem frame (D : Chart.Data w T) (hit : (cell D p).x = true)
    (rim : Tight.Rim w p d) : face D p d = 0 := by
  have eq : read D p d = 1 :=
    Tight.slotUnique D.core (listed D ((tree D p).mp hit) d) (Or.inl ⟨rim,rfl⟩)
  rw [face, eq]
  rfl

theorem west (D : Chart.Data w T) (r : Nat) (_hr : r < w.length) :
    (code D r 0).x = true → (code D r 0).w = 0 :=
  fun h => frame D (p := (r,0)) (d := 2) h (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem east (D : Chart.Data w T) (r : Nat) (_hr : r < w.length) :
    (code D r 17).x = true → (code D r 17).e = 0 :=
  fun h => frame D (p := (r,17)) (d := 3) h (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))

theorem north (D : Chart.Data w T) (r : Nat) (i : Fin 18) (_hr : r < w.length)
    (edge : r = 0) : (code D r i).x = true → (code D r i).n = 0 :=
  fun h => frame D (p := (r,i)) (d := 0) h (Or.inl ⟨rfl,edge⟩)

theorem south (D : Chart.Data w T) (r : Nat) (i : Fin 18) (_hr : r < w.length)
    (edge : r+1 = w.length) : (code D r i).x = true → (code D r i).s = 0 :=
  fun h => frame D (p := (r,i)) (d := 1) h (Or.inr (Or.inl ⟨rfl,edge⟩))

private theorem outward (D : Chart.Data w T) (tp : p ∈ T) (hq : Here w q)
    (adj : Touch p q) (step : Tight.Step p q d)
    (off : ¬ Pin (face D p d)) : q ∈ T := by
  rw [label D tp hq adj step] at off
  exact Chart.forced D tp adj hq (fun c => off (isPin D c))

theorem above (D : Chart.Data w T) (r : Nat) (i : Fin 18) (mid : Mid w r) :
    (code D r i).x = true → ¬ Pin (code D r i).n → (r-1,i) ∈ T := by
  intro h off
  obtain ⟨lo,hi⟩ := mid
  have step : r-1+1 = r := by omega
  exact outward D (d := 0) ((x_iff D r i (by omega)).mp h) (existsCell (by omega) i)
    (col (Or.inr step) i) (Or.inl ⟨rfl,step,rfl⟩) off

theorem below (D : Chart.Data w T) (r : Nat) (i : Fin 18) (mid : Mid w r) :
    (code D r i).x = true → ¬ Pin (code D r i).s → (r+1,i) ∈ T := by
  intro h off
  have hi := mid.2
  exact outward D (d := 1) ((x_iff D r i (by omega)).mp h) (existsCell hi i)
    (col (Or.inl rfl) i) (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) off

/-- Two horizontally adjacent tree cells cannot see the same colour
on opposite ends of parallel vertical edges. Two non-pin colours
would give a square of tree cells. -/
private theorem parallel (D : Chart.Data w T) (r t : Nat) (i j : Fin 18)
    (rt : Next r t) (ht : t < w.length) (ij : i.val + 1 = j.val)
    (dir : ∀ a : Fin 18, Tight.Step (r,a) (t,a) d) :
    Parallel (code D r i) (code D r j) (face D (r,i) d) (face D (r,j) d) := by
  intro x y
  have ti := (tree D (r,i)).mp x
  have tj := (tree D (r,j)).mp y
  have near : Near i j := Or.inl ij
  have vi := col rt i
  have vj := col rt j
  have upper := existsCell ht i
  have lower := existsCell ht j
  constructor
  · rw [label D ti upper vi (dir i), label D tj lower vj (dir j)]
    intro same
    exact Chart.parallel D ti tj (row r near) vi vj (row t near) upper lower
      (diffRow rt i j) (diffRow rt j i) (injective D same)
  · by_cases hit : Pin (face D (r,i) d)
    · exact Or.inl hit
    right
    apply Classical.byContradiction
    intro off
    have a := outward D ti upper vi (dir i) hit
    have b := outward D tj lower vj (dir j) off
    exact Chart.square D.core ti tj a b (row r near) vi vj (row t near)
      (diffRow rt i j) (diffRow rt j i)

theorem northParallel (D : Chart.Data w T) (r : Nat) (i j : Fin 18)
    (mid : Mid w r) (ij : i.val + 1 = j.val) :
    Parallel (code D r i) (code D r j) (code D r i).n (code D r j).n := by
  obtain ⟨lo,hi⟩ := mid
  have step : r-1+1 = r := by omega
  exact parallel D (d := 0) r (r-1) i j (Or.inr step) (by omega) ij
    (fun _ => Or.inl ⟨rfl,step,rfl⟩)

theorem southParallel (D : Chart.Data w T) (r : Nat) (i j : Fin 18)
    (mid : Mid w r) (ij : i.val + 1 = j.val) :
    Parallel (code D r i) (code D r j) (code D r i).s (code D r j).s :=
  parallel D (d := 1) r (r+1) i j (Or.inl rfl) mid.2 ij
    (fun _ => Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))

end Strip.PackTile
