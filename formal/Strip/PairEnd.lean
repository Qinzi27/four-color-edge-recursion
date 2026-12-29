import Strip.Transfers

/-!
# The four-unit bound at the two ends of a fifteen-column board

The argument uses the same local token list at both ends. At cost at
most three there is a token near each corner. Two disjoint triples in
the interior then force a triple of consecutive end pins, giving a
horizontal edge on the adjacent row. An internal turn there absorbs
the only spare token. If there is no such turn the whole adjacent row
is a straight path. In either case the end pins away from columns 1 and
13 force incompatible labels on the path between these columns.
Indices are zero-based.
-/

namespace Strip.PairEnd

open Grid Prune Cells Cost Band Allocation Chart

set_option maxHeartbeats 3000000

variable {w : Board 15} {T P F : List (Point 15)} {r s : Nat} {i j k : Fin 15}

private structure Boundary (w : Board 15) (r s : Nat) : Prop where
  outer : r = 0 ∨ r+1 = w.length
  hr : r < w.length
  mid : Mid w s
  step : Next r s

private theorem border (E : Boundary w r s) (i : Fin 15) : Border w (r,i) :=
  E.outer.elim Or.inl (fun e => Or.inr (Or.inl e))

private theorem rowBound {w : Board 15} {i : Nat} {a : Pins 15}
    (h : w[i]? = some a) : i < w.length := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (ih (i := i) (by simpa using h))

private theorem vertical (E : Boundary w r s) (D : Data w T) {t : Nat}
    (rt : Next r t) (tree : (t,i) ∈ T) : t = s := by
  obtain ⟨a, hrow⟩ := (D.core.sub _ tree).1
  change w[t]? = some a at hrow
  have ht := rowBound hrow
  obtain ⟨edge, _, mid, rs⟩ := E
  unfold Next at rt rs
  unfold Mid at mid
  omega

/-- If an end pin has no horizontal tree neighbour it is supported
by the cell directly across from it. -/
private theorem under (E : Boundary w r s) (D : Data w T)
    (pi : Marked w (r,i)) (none : ∀ j, Near i j → (r,j) ∉ T) : (s,i) ∈ T := by
  obtain ⟨x, hx, adj⟩ := D.core.dominates _ pi
  rcases splitTouch adj with ⟨t, rt, rfl⟩ | ⟨j, ij, rfl⟩
  · have eq := vertical E D rt hx
    rwa [eq] at hx
  · exact False.elim (none j ij hx)

/-- Two end pins facing a horizontal step exclude both pin colours
from its label. This also forces the next cell to be in the tree. -/
private theorem past (E : Boundary w r s) (D : Data w T)
    (pi : Marked w (r,i)) (pj : Marked w (r,j))
    (ti : (s,i) ∈ T) (ij : Near i j) :
    (s,j) ∈ T ∧ ¬ Pal D (D.L (s,i) (s,j)) := by
  obtain ⟨c, pc⟩ := pi
  obtain ⟨d, pd⟩ := pj
  have g := D.paint _ ti
  have cd : c ≠ d := by
    intro eq
    exact g.edge _ _ (Or.inl ⟨c,pc⟩) (Or.inl ⟨d,pd⟩) (row r ij)
      ((g.pin _ _ pc).trans (eq.trans (g.pin _ _ pd).symm))
  have cell := existsCell (w := w) (y := s) (by have h := E.mid.2; omega) j
  have off : ¬ Pal D (D.L (s,i) (s,j)) := by
    intro pal
    rcases third D (D.pins _ _ pc) (D.pins _ _ pd) cd pal with eq | eq
    · exact diffRow (nextFlip E.step) j i
        (unique D ti (row s ij) (col (nextFlip E.step) i) cell (here pc)
          (eq.trans (g.pin _ _ pc).symm))
    · exact pinConflict D ti (row s ij) cell (col (nextFlip E.step) j)
        pd (diffCol s r ij) eq
  exact ⟨forced D ti (row s ij) cell off, off⟩

/-- Meeting two labels outside the pin palette exchanges the two
remaining colours. The frame has colour 1 in Fin 4. -/
private theorem exchange (D : Data w T)
    (ti : (s,i) ∈ T) (tj : (s,j) ∈ T) (tk : (s,k) ∈ T)
    (ij : Near i j) (jk : Near j k) (ne : i ≠ k)
    (a : ¬ Pal D (D.L (s,i) (s,j))) (b : ¬ Pal D (D.L (s,j) (s,k))) :
    D.L (s,j) (s,k) = 1 ↔ D.L (s,i) (s,j) ≠ 1 := by
  have diff : D.L (s,i) (s,j) ≠ D.L (s,j) (s,k) := by
    rw [D.rev _ _ ti tj (row s ij)]
    intro eq
    exact ne (congrArg Prod.snd (unique D tj (row s (nearFlip ij)) (row s jk)
      (D.core.sub _ ti).1 (D.core.sub _ tk).1 eq))
  have ab := D.ab
  have af := D.af
  have bf := D.bf
  unfold Pal at a b
  constructor
  · exact fun e h => diff (h.trans e.symm)
  · intro h
    omega

private def Turn (T : List (Point 15)) (s : Nat) (z x : Point 15) : Prop :=
  x ∈ Angles.bends T z ∧ x.1 = s ∧ Centre x.2

private def SingleTurn (T : List (Point 15)) (s : Nat) : Prop :=
  ∀ z x u v, Turn T s z x → Turn T s u v → z = u

private theorem turn {t : Nat} (ci : Centre i)
    (ti : (s,i) ∈ T) (tj : (s,j) ∈ T) (hi : (t,i) ∈ T)
    (ij : Near i j) (st : Next s t) : Turn T s (t,j) (s,i) :=
  ⟨Angles.fromArms ti tj hi rfl rfl ij st, rfl, ci⟩

/-- A pin at either side of an isolated end tree forces its only
vertical edge to have the unused non-frame colour. -/
private theorem down (E : Boundary w r s) (D : Data w T) (hi : (r,i) ∈ T)
    (none : ∀ j, Near i j → (r,j) ∉ T) :
    (s,i) ∈ T ∧ D.L (r,i) (s,i) = D.s := by
  obtain ⟨q, tq, adj, eq⟩ := Tight.missing D.core hi (D.paint _ hi) D.s
    (fun p h => (D.pins p _ h).elim D.sa D.sb) (fun _ => D.sf)
  rcases splitTouch adj with ⟨t, rt, rfl⟩ | ⟨j, ij, rfl⟩
  · have same := vertical E D rt tq
    subst t
    exact ⟨tq, eq⟩
  · exact False.elim (none j ij tq)

/-- At a tree in column 1 or 13 of the end row, the adjacent
row has only one inward and one outward-to-end tree edge at that
column. A further edge would supply a second internal turn. -/
private theorem inwardTree (E : Boundary w r s) (D : Data w T) (one : SingleTurn T s)
    (ci : Centre i) (hi : (r,i) ∈ T) (tj : (s,j) ∈ T) (ij : Near i j)
    (none : ∀ j, Near i j → (r,j) ∉ T) :
    (s,i) ∈ T ∧ D.L (s,i) (s,j) = 1 := by
  obtain ⟨ti, label⟩ := down E D hi none
  have first := turn ci ti tj hi ij (nextFlip E.step)
  obtain ⟨q, tq, adj, eq⟩ := Tight.missing D.core ti (D.paint _ ti) 1
    (fun p h => (D.pins p _ h).elim (Ne.symm D.af) (Ne.symm D.bf))
    (fun h => False.elim (insideCell E.mid ci h))
  refine ⟨ti, ?_⟩
  rcases splitTouch adj with ⟨u, su, rfl⟩ | ⟨k, ik, rfl⟩
  · have same : r = u := congrArg Prod.fst (one _ _ _ _ first (turn ci ti tj tq ij su))
    subst u
    have rev := D.rev _ _ hi ti (col E.step i)
    exact False.elim (D.sf (label.symm.trans (rev.trans eq)))
  · have same : j = k := congrArg Prod.snd
      (one _ _ _ _ first (turn ci ti tq hi ik (nextFlip E.step)))
    subst k
    exact eq

/-- The two end orientations use the same local argument.
k is the side column, i one step in and j two steps in. -/
private theorem inward (E : Boundary w r s) (D : Data w T)
    (ci : Centre i) (side : k.val = 0 ∨ k.val = 14) (ki : Near k i)
    (ij : Near i j) (ne : k ≠ j) (pk : Marked w (r,k))
    (pj : Marked w (r,j)) (tj : (s,j) ∈ T)
    (caseI : Marked w (r,i) ∨ ((r,i) ∈ T ∧ SingleTurn T s)) :
    (s,i) ∈ T ∧ D.L (s,i) (s,j) = 1 := by
  rcases caseI with pi | ⟨hi, one⟩
  · have tk := under E D pk (by
      intro m km
      have e : m = i := by
        apply Fin.ext
        unfold Near Next at km ki
        omega
      subst m
      exact fun h => (D.core.sub _ h).2 pi)
    obtain ⟨ti, a⟩ := past E D pk pi tk ki
    have b := (past E D pi pj ti ij).2
    have sk : Border w (s,k) := by simp only [Border]; omega
    have avoid := Tight.avoidsFrame D.core tk (D.paint _ tk) sk
      (row s ki) (inner D tk (row s ki) (D.core.sub _ ti).1)
    exact ⟨ti, (exchange D tk ti tj ki ij ne a b).mpr avoid⟩
  · apply inwardTree E D one ci hi tj ij
    intro m im hit
    have e : m = k ∨ m = j := by
      unfold Near Next at im ki ij
      have nk : k.val ≠ j.val := fun eq => ne (Fin.ext eq)
      by_cases mk : m.val = k.val
      · exact Or.inl (Fin.ext mk)
      · exact Or.inr (Fin.ext (by omega))
    rcases e with rfl | rfl
    · exact (D.core.sub _ hit).2 pk
    · exact (D.core.sub _ hit).2 pj

private theorem centreCover (E : Boundary w r s) (D : Data w T)
    (pins : ∀ a : Fin 15, 2 ≤ a.val → a.val ≤ 12 → Marked w (r,a)) :
    ∀ a : Fin 15, 2 ≤ a.val → a.val ≤ 12 → (s,a) ∈ T := by
  have inside (a : Fin 15) (lo : 3 ≤ a.val) (hi : a.val ≤ 11) : (s,a) ∈ T := by
    apply under E D (pins a (by omega) (by omega))
    intro b ab hit
    unfold Near Next at ab
    exact (D.core.sub _ hit).2 (pins b (by omega) (by omega))
  intro a lo hi
  by_cases first : a.val = 2
  · have adj : Near (3 : Fin 15) a := Or.inr (show a.val+1 = 3 by omega)
    exact (past E D (pins 3 (by decide) (by decide)) (pins a lo hi)
      (inside 3 (by decide) (by decide)) adj).1
  by_cases last : a.val = 12
  · have adj : Near (11 : Fin 15) a := Or.inl (show 11+1 = a.val by omega)
    exact (past E D (pins 11 (by decide) (by decide)) (pins a lo hi)
      (inside 11 (by decide) (by decide)) adj).1
  exact inside a (by omega) (by omega)

/-- Between columns 1 and 13 are twelve horizontal edges. Both end
labels would have to be 1, contrary to strict alternation. -/
private theorem conflict (E : Boundary w r s) (D : Data w T)
    (pins : ∀ a : Fin 15, 2 ≤ a.val → a.val ≤ 12 → Marked w (r,a))
    (left : Marked w (r,0)) (right : Marked w (r,14))
    (one : Marked w (r,1) ∨ ((r,1) ∈ T ∧ SingleTurn T s))
    (last : Marked w (r,13) ∨ ((r,13) ∈ T ∧ SingleTurn T s)) : False := by
  have ts := centreCover E D pins
  obtain ⟨t1, f1⟩ := inward E D (i := 1) (j := 2) (k := 0)
    (by constructor <;> decide) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (by decide) left (pins 2 (by decide) (by decide)) (ts 2 (by decide) (by decide)) one
  obtain ⟨t13, f13⟩ := inward E D (i := 13) (j := 12) (k := 14)
    (by constructor <;> decide) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    (by decide) right (pins 12 (by decide) (by decide)) (ts 12 (by decide) (by decide)) last
  have path (a : Fin 15) (lo : 1 ≤ a.val) (hi : a.val ≤ 13) : (s,a) ∈ T := by
    by_cases l : a.val = 1
    · rwa [show a = 1 from Fin.ext l]
    by_cases h : a.val = 13
    · rwa [show a = 13 from Fin.ext h]
    exact ts a (by omega) (by omega)
  have off (a b : Fin 15) (lo : 1 ≤ a.val) (hi : b.val ≤ 13) (ab : a.val+1 = b.val) :
      ¬ Pal D (D.L (s,a) (s,b)) := by
    by_cases l : a.val = 1
    · rw [show a = 1 from Fin.ext l, show b = 2 from Fin.ext (show b.val = 2 by omega), f1]
      exact fun p => notFrame D p rfl
    by_cases h : b.val = 13
    · rw [D.rev _ _ (path a lo (by omega)) (path b (by omega) hi) (row s (Or.inl ab)),
        show b = 13 from Fin.ext h, show a = 12 from Fin.ext (show a.val = 12 by omega), f13]
      exact fun p => notFrame D p rfl
    exact (past E D (pins a (by omega) (by omega)) (pins b (by omega) (by omega))
      (path a lo (by omega)) (Or.inl ab)).2
  have flip (a b c : Fin 15) (lo : 1 ≤ a.val) (hi : c.val ≤ 13)
      (ab : a.val + 1 = b.val) (bc : b.val + 1 = c.val) :
      D.L (s,b) (s,c) = 1 ↔ D.L (s,a) (s,b) ≠ 1 :=
    exchange D (path a lo (by omega)) (path b (by omega) (by omega))
      (path c (by omega) hi) (Or.inl ab) (Or.inl bc)
      (fun e => by have v := congrArg Fin.val e; omega)
      (off a b lo (by omega) ab) (off b c (by omega) hi bc)
  have e3 := (flip 2 3 4 (by decide) (by decide) rfl rfl).mpr
    (fun h => (flip 1 2 3 (by decide) (by decide) rfl rfl).mp h f1)
  have e5 := (flip 4 5 6 (by decide) (by decide) rfl rfl).mpr
    (fun h => (flip 3 4 5 (by decide) (by decide) rfl rfl).mp h e3)
  have e7 := (flip 6 7 8 (by decide) (by decide) rfl rfl).mpr
    (fun h => (flip 5 6 7 (by decide) (by decide) rfl rfl).mp h e5)
  have e9 := (flip 8 9 10 (by decide) (by decide) rfl rfl).mpr
    (fun h => (flip 7 8 9 (by decide) (by decide) rfl rfl).mp h e7)
  have e11 := (flip 10 11 12 (by decide) (by decide) rfl rfl).mpr
    (fun h => (flip 9 10 11 (by decide) (by decide) rfl rfl).mp h e9)
  have e12 := (D.rev _ _ (ts 12 (by decide) (by decide)) t13 (row s (Or.inl rfl))).trans f13
  exact (flip 11 12 13 (by decide) (by decide) rfl rfl).mp e12 e11

private theorem full (E : Boundary w r s) (D : Data w T)
    (all : ∀ a, Marked w (r,a)) : False :=
  conflict E D (fun a _ _ => all a) (all _) (all _) (Or.inl (all _)) (Or.inl (all _))

private def Credit (w : Board 15) (T : List (Point 15)) (r s : Nat) (a : Token 15) : Prop :=
  Valid w T a ∧ (Transfers.row a = r ∨ Transfers.row a = s)

private def key : Token 15 → Nat
  | .rim x => x.2.val
  | .loose x false => x.2.val
  | .loose _ true => 15
  | .bend _ _ => 16
  | .extra _ => 17

private theorem nonpin (E : Boundary w r s) (no : ¬ Marked w (r,i)) :
    ∃ a : Token 15, Valid w T a ∧ Transfers.row a = r ∧ key a = i.val := by
  by_cases hit : (r,i) ∈ T
  · exact ⟨.rim (r,i), ⟨hit, border E i⟩, rfl, rfl⟩
  · exact ⟨.loose (r,i) false, ⟨⟨existsCell E.hr i,no⟩,hit⟩, rfl, rfl⟩

private theorem corner (E : Boundary w r s) (D : Data w T)
    (side : i.val = 0 ∨ i.val + 1 = 15) :
    ∃ a : Token 15, Credit w T r s a ∧ key a ≤ i.val+1 ∧ i.val ≤ key a+1 ∧ key a < 15 := by
  by_cases pin : Marked w (r,i)
  · obtain ⟨q,hq,adj⟩ := D.core.dominates _ pin
    rcases splitTouch adj with ⟨t,rt,rfl⟩ | ⟨j,ij,rfl⟩
    · have same := vertical E D rt hq
      subst t
      exact ⟨.rim (s,i), ⟨⟨hq, Or.inr (Or.inr side)⟩, Or.inr rfl⟩,
        Nat.le_succ _, Nat.le_succ _, i.isLt⟩
    · unfold Near Next at ij
      exact ⟨.rim (r,j), ⟨⟨hq,border E j⟩,Or.inl rfl⟩,
        show j.val ≤ i.val+1 by omega, show i.val ≤ j.val+1 by omega, j.isLt⟩
  · obtain ⟨a, ok, own, eq⟩ := nonpin (T := T) E pin
    exact ⟨a, ⟨ok, Or.inl own⟩, by omega, by omega, by omega⟩

private def SingleSpare (w : Board 15) (T : List (Point 15)) (r s : Nat) : Prop :=
  ∀ a b : Token 15, Credit w T r s a → Credit w T r s b →
    (2 ≤ key a ∧ key a ≤ 12 ∨ 15 ≤ key a) →
    (2 ≤ key b ∧ key b ≤ 12 ∨ 15 ≤ key b) → a = b

private theorem limit (E : Boundary w r s) (D : Data w T) (L : Incidence.Layout w T P F)
    (few : Transfers.rows w T P F r + Transfers.rows w T P F s < 4) :
    SingleSpare w T r s := by
  obtain ⟨u,pu,hu,_,_⟩ := corner E D (i := 0) (Or.inl rfl)
  obtain ⟨v,pv,_,hv,small⟩ := corner E D (i := 14) (Or.inr rfl)
  change key u ≤ 0+1 at hu
  change 14 ≤ key v+1 at hv
  have ne : r ≠ s := by have e := E.step; unfold Next at e; omega
  intro a b pa pb ka kb
  apply Classical.byContradiction
  intro ab
  have uv : u ≠ v := fun e => by have h := congrArg key e; omega
  have ua : u ≠ a := fun e => by have h := congrArg key e; omega
  have ub : u ≠ b := fun e => by have h := congrArg key e; omega
  have va : v ≠ a := fun e => by have h := congrArg key e; omega
  have vb : v ≠ b := fun e => by have h := congrArg key e; omega
  have many : 4 ≤ Transfers.rows w T P F r + Transfers.rows w T P F s := by
    apply Transfers.pairAtLeast L ne [u,v,a,b] (by simp [uv,ua,ub,va,vb,ab])
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact pu
    · exact pv
    · exact pa
    · exact pb
  omega

private theorem edge (E : Boundary w r s) (D : Data w T) (low : SingleSpare w T r s) :
    ∃ i j : Fin 15, (s,i) ∈ T ∧ (s,j) ∈ T ∧ Near i j := by
  have block : (∀ a : Fin 15, 2 ≤ a.val → a.val ≤ 4 → Marked w (r,a)) ∨
      (∀ a : Fin 15, 5 ≤ a.val → a.val ≤ 7 → Marked w (r,a)) := by
    by_cases h : ∃ a : Fin 15, 2 ≤ a.val ∧ a.val ≤ 4 ∧ ¬ Marked w (r,a)
    · obtain ⟨a,lo,hi,no⟩ := h
      obtain ⟨x,vx,ox,kx⟩ := nonpin (T := T) E no
      right
      intro b lb ub
      apply Classical.byContradiction
      intro missing
      obtain ⟨y,vy,oy,ky⟩ := nonpin (T := T) E missing
      have eq := low x y ⟨vx,Or.inl ox⟩ ⟨vy,Or.inl oy⟩ (by omega) (by omega)
      have same := congrArg key eq
      omega
    · left
      intro a lo hi
      exact Classical.byContradiction (fun no => h ⟨a,lo,hi,no⟩)
  have get (a : Fin 15) (pi : Marked w (r,a))
      (pins : ∀ b, Near a b → Marked w (r,b)) (b : Fin 15) (ab : Near a b) :
      (s,a) ∈ T ∧ (s,b) ∈ T := by
    have ta := under E D pi (fun k ak hit => (D.core.sub _ hit).2 (pins k ak))
    exact ⟨ta, (past E D pi (pins b ab) ta ab).1⟩
  rcases block with first | second
  · have adj : Near (3 : Fin 15) 4 := Or.inl rfl
    obtain ⟨x,y⟩ := get 3 (first 3 (by decide) (by decide)) (by
      intro b ab
      change 3+1 = b.val ∨ b.val+1 = 3 at ab
      exact first b (by omega) (by omega)) 4 adj
    exact ⟨3,4,x,y,adj⟩
  · have adj : Near (6 : Fin 15) 7 := Or.inl rfl
    obtain ⟨x,y⟩ := get 6 (second 6 (by decide) (by decide)) (by
      intro b ab
      change 6+1 = b.val ∨ b.val+1 = 6 at ab
      exact second b (by omega) (by omega)) 7 adj
    exact ⟨6,7,x,y,adj⟩

/-- A set of columns closed under horizontal moves and containing
one column contains every column. -/
private theorem spread (Q : Fin 15 → Prop) (start : Q i)
    (step : ∀ a b, Q a → Near a b → Q b) (b : Fin 15) : Q b := by
  have left (d : Nat) (a : Fin 15) (h : a.val+d = i.val) : Q a := by
    induction d generalizing a with
    | zero =>
      have same : a = i := Fin.ext (by omega)
      exact same.symm ▸ start
    | succ d ih =>
      let c : Fin 15 := ⟨a.val+1, by omega⟩
      have hc : c.val = a.val+1 := rfl
      exact step c a (ih c (by omega)) (Or.inr rfl)
  have right (d : Nat) (a : Fin 15) (h : i.val+d = a.val) : Q a := by
    induction d generalizing a with
    | zero =>
      have same : a = i := Fin.ext (by omega)
      exact same.symm ▸ start
    | succ d ih =>
      let c : Fin 15 := ⟨a.val-1, by omega⟩
      have hc : c.val = a.val-1 := rfl
      exact step c a (ih c (by omega)) (Or.inl (by omega))
  by_cases le : b.val ≤ i.val
  · exact left (i.val-b.val) b (by omega)
  · exact right (b.val-i.val) b (by omega)

/-- In the absence of an internal turn, any horizontal edge in the
second row continues to both side columns. The entire end row would
then be pinned. -/
private theorem hasTurn (E : Boundary w r s) (D : Data w T) (low : SingleSpare w T r s) :
    ∃ z x, Turn T s z x := by
  apply Classical.byContradiction
  intro none
  obtain ⟨a,b,ta,tb,ab⟩ := edge E D low
  let Q := fun i : Fin 15 => (s,i) ∈ T ∧ ∃ j, (s,j) ∈ T ∧ Near i j
  have step (i k : Fin 15) (qi : Q i) (ik : Near i k) : Q k := by
    obtain ⟨ti,j,tj,ij⟩ := qi
    refine ⟨?_, i, ti, nearFlip ik⟩
    by_cases eq : k = j
    · exact eq.symm ▸ tj
    have neq : k.val ≠ j.val := fun h => eq (Fin.ext h)
    have ci : Centre i := by
      unfold Near Next at ij ik
      unfold Centre
      omega
    obtain ⟨p,tp,adj,_,avoid⟩ := spare D ti (insideCell E.mid ci) (D.L (s,i) (s,j))
    rcases splitTouch adj with ⟨u,su,rfl⟩ | ⟨m,im,rfl⟩
    · exact False.elim (none ⟨_,_,turn ci ti tj tp ij su⟩)
    · have mj : m.val ≠ j.val := by
        intro h
        have e := Fin.ext h
        subst m
        exact avoid rfl
      have same : k = m := by
        apply Fin.ext
        unfold Near Next at ij ik im
        omega
      exact same.symm ▸ tp
  apply full E D
  intro i
  obtain ⟨ti,j,tj,ij⟩ := spread Q (i := a) ⟨ta,b,tb,ab⟩ step i
  have inR := inner D ti (col (nextFlip E.step) i) (existsCell E.hr i)
  rcases inR with pin | hit
  · exact pin
  · have ri := List.mem_of_mem_erase hit
    have ci : Centre i := by
      have no := Tight.noCorner D.core ri
      have edgeR := E.outer
      change ¬ ((r = 0 ∨ r + 1 = w.length) ∧ (i.val = 0 ∨ i.val+1 = 15)) at no
      unfold Centre
      omega
    exact False.elim (none ⟨_,_, turn ci ti tj ri ij (nextFlip E.step)⟩)

private theorem turnGood (D : Data w T) {z x : Point 15} (h : Turn T s z x) :
    Credit w T r s (.bend z x) := by
  obtain ⟨mem,same,ci⟩ := h
  refine ⟨⟨Angles.opposite D.core mem, mem⟩, Or.inr ?_⟩
  simp [Transfers.row, ci, same]

private theorem impossible (E : Boundary w r s) (D : Data w T)
    (low : SingleSpare w T r s) : False := by
  obtain ⟨z,x,h⟩ := hasTurn E D low
  have good := turnGood (r := r) D h
  have unique : SingleTurn T s := by
    intro p q u v hp hu
    have same := low _ _ (turnGood D hp) (turnGood D hu)
      (Or.inr (show 15 ≤ 16 by decide)) (Or.inr (show 15 ≤ 16 by decide))
    exact (Token.bend.inj same).1
  have inside (i : Fin 15) : Marked w (r,i) ∨ (r,i) ∈ T := by
    by_cases pin : Marked w (r,i)
    · exact Or.inl pin
    right
    apply Classical.byContradiction
    intro off
    have u : Loose w T (r,i) := ⟨⟨existsCell E.hr i,pin⟩,off⟩
    have same := low _ (.loose (r,i) true) good ⟨u,Or.inl rfl⟩
      (Or.inr (show 15 ≤ 16 by decide)) (Or.inr (Nat.le_refl 15))
    cases same
  have midpins (a : Fin 15) (lo : 2 ≤ a.val) (hi : a.val ≤ 12) : Marked w (r,a) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨b,vb,ob,kb⟩ := nonpin (T := T) E no
    have eq := low _ b good ⟨vb, Or.inl ob⟩ (Or.inr (show 15 ≤ 16 by decide)) (by omega)
    have same : 16 = key b := congrArg key eq
    omega
  have side (a : Fin 15) (ha : a.val = 0 ∨ a.val+1 = 15) : Marked w (r,a) :=
    (inside a).resolve_right (fun hit => Tight.noCorner D.core hit ⟨E.outer,ha⟩)
  exact conflict E D midpins (side 0 (Or.inl rfl)) (side 14 (Or.inr rfl))
    ((inside 1).elim Or.inl (fun hi => Or.inr ⟨hi,unique⟩))
    ((inside 13).elim Or.inl (fun hi => Or.inr ⟨hi,unique⟩))

/-- The two conclusions are independent of the height parity. Row
r is outermost and s is the unique adjacent row on either end. -/
theorem endPair (L : Incidence.Layout w T P F) (D : Data w T)
    (h : r = 0 ∧ s = 1 ∨ r + 1 = w.length ∧ s + 1 = r) (hm : 7 ≤ w.length) :
    1 ≤ Transfers.rows w T P F r ∧
    4 ≤ Transfers.rows w T P F r + Transfers.rows w T P F s := by
  have E : Boundary w r s := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · unfold Mid
      omega
    · unfold Next
      omega
  constructor
  · by_cases ex : ∃ a, ¬ Marked w (r,a)
    · obtain ⟨i,no⟩ := ex
      obtain ⟨a,va,ea,_⟩ := nonpin (T := T) E no
      exact Transfers.one L va ea
    · exact False.elim (full E D (fun i => Classical.byContradiction (fun no => ex ⟨i,no⟩)))
  · apply Nat.le_of_not_lt
    intro few
    exact impossible E D (limit E D L few)

end Strip.PairEnd
