import Strip.FeeWords
import Strip.RowWindow
import Strip.CornerGrid
import Strip.WordBound

/-!
# Reading forbidden payment words from the original ledger

Index rows in the window from one, allowing either orientation. Its two
padding rows are on the board. Hence every marked site has its exact
vertical neighbours. Horizontal padding is outside the board.
-/
namespace Strip.FeeGrid

open Grid Prune Cells Incidence RowLedger RowWindow CornerCost FeeWords WordBound
open CornerGrid (flag credit)

set_option maxHeartbeats 3000000

abbrev Board := List (Pins 18)
abbrev Sites := List (Cell 18)

variable {w : Board} {T P F : Sites} {r : Nat → Nat} {i j p : Nat}

private def mark (T : Sites) (r : Nat → Nat) : Bits := fun i j => decide (X T (r i) j = 1)
private def payment (T : Sites) (r : Nat → Nat) (p : Point) :=
  UnitRow.fee 18 (X T (r p.1-1)) (X T (r p.1)) (X T (r p.1+1)) p.2

private theorem reaches (f : Point → Nat) (ps : List Point) :
    (1 ≤ (ps.map f).sum → one (flag f 1) ps) ∧
    (2 ≤ (ps.map f).sum → two (flag f 1) (flag f 2) ps) := by
  induction ps with
  | nil => simp
  | cons z ps ih =>
    obtain ⟨i,j⟩ := z
    simp only [one,two,List.map_cons,List.sum_cons]
    constructor
    · intro h
      by_cases pos : 1 ≤ f (i,j)
      · exact .inl (decide_eq_true pos)
      · exact .inr (ih.1 (by omega))
    · intro h
      by_cases high : 2 ≤ f (i,j)
      · exact .inl (decide_eq_true high)
      by_cases pos : 1 ≤ f (i,j)
      · exact .inr (.inl ⟨decide_eq_true pos,ih.1 (by omega)⟩)
      · exact .inr (.inr (ih.2 (by omega)))

private theorem rowUnits (nd : T.Nodup) (lo : 0 < r i) (hi : r i + 1 < w.length)
    (small : p ≤ 2) (sum : row w T (r i) = p) :
    units (flag (payment T r) 1) (flag (payment T r) 2) i p := by
  have pay : ((costSites i).map (payment T r)).sum = p := by
    rw [← sum,charge_eq nd lo hi]
    rfl
  have a := credit (payment T r) (costSites i)
  have b := reaches (payment T r) (costSites i)
  rw [pay] at a b
  have split : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases split with rfl|rfl|rfl
  · exact fun h => absurd (a.1 h) (by decide)
  · exact ⟨b.1 (by decide), fun h => absurd (a.2.1 h) (by decide)⟩
  · exact ⟨b.2 (by decide), fun h => absurd (a.2.2 h) (by decide)⟩

private def cost (t wall : Bool) (d : Nat) :=
  if t then wall.toNat else if d = 0 then 2 else d-1

private theorem arithmetic (t u v l g wall : Bool)
    (ne : t = true → 1 ≤ u.toNat + v.toNat + l.toNat + g.toNat) :
    let f := cost t wall (u.toNat + v.toNat + l.toNat + g.toNat)
    exactSite t (decide (1 ≤ f)) (decide (2 ≤ f)) u v l g wall := by
  cases t <;> cases u <;> cases v <;> cases l <;> cases g <;> cases wall <;>
    simp [cost,exactSite,CornerCost.site] at ne ⊢

private theorem readBit (nd : T.Nodup) (i j : Nat) :
    (mark T r i j).toNat = X T (r i) j := by
  have bd := bit nd (r i) j
  by_cases eq : X T (r i) j = 1 <;> simp [mark,eq] <;> omega

private theorem rule (L : Layout w T P F) (large : 72 < countWord w)
    (step : Triple (r (i-1)) (r i) (r (i+1))) (lo : 1 ≤ j) (hi : j ≤ 18) :
    let z := mark T r
    let f := payment T r
    exactSite (z i j) (flag f 1 i j) (flag f 2 i j) (z (i-1) j) (z (i+1) j)
      (z i (j-1)) (z i (j+1)) (border j) := by
  let z := mark T r
  let d := (z (i-1) j).toNat + (z (i+1) j).toNat + (z i (j-1)).toNat + (z i (j+1)).toNat
  have deg : d = UnitRow.degree (X T (r i-1)) (X T (r i)) (X T (r i+1)) j := by
    simp only [d,z,readBit L.core.nd,UnitRow.degree]
    rcases step with ⟨a,b⟩ | ⟨a,b⟩
    · rw [← a,Nat.add_sub_cancel] at *
      simp only [b]
    · have a' : r i - 1 = r (i+1) := by omega
      rw [a',b,Nat.add_comm (X T (r (i-1)) j) (X T (r (i+1)) j)]
  have bound : z i j = true → 1 ≤ d := by
    intro yes
    rw [deg]
    have h : X T (r i) j = 1 := of_decide_eq_true yes
    obtain ⟨k,rfl⟩ := atCol lo hi
    have hstep : Triple (r i-1) (r i) (r i+1) := by unfold Triple at *; omega
    rw [full T hstep]
    exact treeNeed L (by omega) ((present L.core.nd _ k).mp h)
  have rim : (border j).toNat = if j = 1 ∨ j = 18 then 1 else 0 := by
    by_cases first : j = 1
    · subst j; rfl
    by_cases last : j = 18
    · subst j; rfl
    rw [if_neg (by omega)]
    unfold border
    split <;> first | rfl | contradiction
  have h : payment T r (i,j) = cost (z i j) (border j) d := by
    simp only [payment,UnitRow.fee,cost,z,mark,decide_eq_true_eq,rim,deg]
  dsimp only [flag]
  rw [h]
  exact arithmetic _ _ _ _ _ _ bound

private theorem noBlock (L : Layout w T P F)
    (step : Triple (r (i-1)) (r i) (r (i+1))) (lo : 1 ≤ j) (hi : j ≤ 17) :
    let z := mark T r
    z i j = true → z (i+1) j = true → z i (j+1) = true → z (i+1) (j+1) = false := by
  simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
  intro a b c d
  obtain ⟨k,hk⟩ := atCol (n:=18) lo (by omega)
  obtain ⟨m,hm⟩ := atCol (n:=18) (i:=j+1) (by omega) (by omega)
  have vert : r i + 1 = r (i+1) ∨ r (i+1) + 1 = r i := by unfold Triple at step; omega
  have hor : k.val + 1 = m.val := by omega
  apply Chart.square L.core
    ((present L.core.nd (r i) k).mp (by rwa [hk]))
    ((present L.core.nd (r (i+1)) k).mp (by rwa [hk]))
    ((present L.core.nd (r i) m).mp (by rwa [hm]))
    ((present L.core.nd (r (i+1)) m).mp (by rwa [hm]))
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · exact .inl (.inr ⟨rfl,hor⟩)
  · exact .inl (.inr ⟨rfl,hor⟩)
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · intro eq
    have same : r i = r (i+1) := congrArg Prod.fst eq
    omega
  · intro eq
    have same : r (i+1) = r i := congrArg Prod.fst eq
    omega

private theorem pairsOf {q : Nat → Prop} (h : ∀ j, 1 ≤ j → j ≤ 17 → q j) : pairs q :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
   h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
   h 7 (by decide) (by decide),h 8 (by decide) (by decide),h 9 (by decide) (by decide),
   h 10 (by decide) (by decide),h 11 (by decide) (by decide),h 12 (by decide) (by decide),
   h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
   h 16 (by decide) (by decide),h 17 (by decide) (by decide)⟩

private theorem columnsOf {q : Nat → Prop} (h : ∀ j, 1 ≤ j → j ≤ 18 → q j) : columns q :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
   h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
   h 7 (by decide) (by decide),h 8 (by decide) (by decide),h 9 (by decide) (by decide),
   h 10 (by decide) (by decide),h 11 (by decide) (by decide),h 12 (by decide) (by decide),
   h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
   h 16 (by decide) (by decide),h 17 (by decide) (by decide),h 18 (by decide) (by decide)⟩

private theorem layerOf (L : Layout w T P F) (large : 72 < countWord w)
    (step : Triple (r (i-1)) (r i) (r (i+1))) (top : r i + 1 < w.length)
    (small : p ≤ 2) (sum : row w T (r i) = p) :
    layer (mark T r) (flag (payment T r) 1) (flag (payment T r) 2) i p := by
  exact ⟨by simp [mark,outside T _ 0 (.inl rfl)],
    by simp [mark,outside T _ 19 (.inr (by decide))],
    pairsOf (fun _ => noBlock L step),columnsOf (fun _ => rule L large step),
    rowUnits L.core.nd (by unfold Triple at step; omega) top small sum⟩

private theorem flatOf (L : Layout w T P F) (large : 72 < countWord w)
    (step : Triple (r (i-1)) (r i) (r (i+1)))
    (left : row w T (r (i-1)) = 0) (right : row w T (r (i+1)) = 0) :
    flat (mark T r) i := by
  apply pairsOf
  intro j lo hi
  have gap := spaced L large step left right j lo (by omega)
  simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

private def Reject (s : List Nat) : Prop :=
  ∀ x a b : Bits,
    (∀ i, 1 ≤ i → i ≤ s.length → layer x a b i (s[i-1]?.getD 0)) →
    (∀ i, 2 ≤ i → i < s.length → s[i-2]?.getD 0 = 0 → s[i]?.getD 0 = 0 → flat x i) →
    False

private theorem invalid (L : Layout w T P F) (large : 72 < countWord w)
    {s : List Nat} (small : ∀ p ∈ s, p ≤ 2) (bad : Reject s)
    (step : ∀ i, 1 ≤ i → i ≤ s.length → Triple (r (i-1)) (r i) (r (i+1)))
    (top : ∀ i, 1 ≤ i → i ≤ s.length → r i + 1 < w.length)
    (get : ∀ i, 1 ≤ i → i ≤ s.length → row w T (r i) = s[i-1]?.getD 0) : False := by
  apply bad (mark T r) (flag (payment T r) 1) (flag (payment T r) 2)
  · intro i lo hi
    refine layerOf L large (step i lo hi) (top i lo hi) ?_ (get i lo hi)
    rw [List.getElem?_eq_getElem (by omega)]
    exact small _ (List.getElem_mem _)
  · intro i lo hi left right
    apply flatOf L large (step i (by omega) (by omega))
    · rw [get _ (by omega) (by omega),Nat.sub_sub]
      exact left
    · rw [get _ (by omega) (by omega),Nat.add_sub_cancel]
      exact right

private theorem both (L : Layout w T P F) (large : 72 < countWord w)
    {s : List Nat} (small : ∀ p ∈ s, p ≤ 2) (bad : Reject s) :
    Forbidden w.length (row w T) s ∧ Forbidden w.length (row w T) s.reverse := by
  constructor
  · intro y lo hi eq
    refine invalid (r:=fun i => y+i-1) L large small bad ?_ ?_ ?_
    · intro i il ih; dsimp only [Triple]; omega
    · intro i il ih; dsimp only; omega
    intro i il ih
    have h := congrArg (fun z : List Nat => z[i-1]?) eq
    simp only [List.getElem?_map,List.getElem?_range,show i-1 < s.length by omega,
      Option.map_some] at h
    dsimp only
    rw [show y+i-1 = y+(i-1) by omega, ← h]
    rfl
  · intro y lo hi eq
    rw [List.length_reverse] at hi eq
    refine invalid (r:=fun i => y+s.length-i) L large small bad ?_ ?_ ?_
    · intro i il ih; dsimp only [Triple]; omega
    · intro i il ih; dsimp only; omega
    intro i il ih
    have h := congrArg (fun z : List Nat => z[s.length-i]?) eq
    simp only [List.getElem?_map,List.getElem?_range,show s.length-i < s.length by omega,
      Option.map_some,List.getElem?_reverse] at h
    dsimp only
    rw [show y+s.length-i = y+(s.length-i) by omega]
    simpa [show s.length - 1 - (s.length-i) = i-1 by omega] using congrArg (fun v => v.getD 0) h

private theorem single {m : Nat} {f : Nat → Nat} (h : IsolatedFree m f) :
    Forbidden m f [0,0,0,1,0,0,0] := by
  intro y lo hi eq
  change y + 7 < m at hi
  change [f (y+0),f (y+1),f (y+2),f (y+3),
    f (y+4),f (y+5),f (y+6)] = [0,0,0,1,0,0,0] at eq
  simp only [List.cons.injEq] at eq
  obtain ⟨a,b,c,d,e,f,g,_⟩ := eq
  exact h (y+3) (by omega) (by omega)
    (by rwa [show y+3-1 = y+2 by omega]) (by rwa [show y+3-2 = y+1 by omega])
    (by rwa [show y+3-3 = y+0 by omega]) e f g d

private theorem bad000020000 : Reject [0,0,0,0,2,0,0,0,0] := by
  intro x a b h g
  exact reject000020000 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 3 (by decide) (by decide) rfl rfl)
    (g 5 (by decide) (by decide) rfl rfl)
    (g 7 (by decide) (by decide) rfl rfl)
    (g 8 (by decide) (by decide) rfl rfl)

private theorem bad0000110000 : Reject [0,0,0,0,1,1,0,0,0,0] := by
  intro x a b h g
  exact reject0000110000 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 3 (by decide) (by decide) rfl rfl)
    (g 8 (by decide) (by decide) rfl rfl)
    (g 9 (by decide) (by decide) rfl rfl)

private theorem bad000010100 : Reject [0,0,0,0,1,0,1,0,0] := by
  intro x a b h g
  exact reject000010100 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 3 (by decide) (by decide) rfl rfl)
    (g 5 (by decide) (by decide) rfl rfl)
    (g 7 (by decide) (by decide) rfl rfl)

private theorem bad00010010 : Reject [0,0,0,1,0,0,1,0] := by
  intro x a b h g
  exact reject00010010 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 4 (by decide) (by decide) rfl rfl)
    (g 7 (by decide) (by decide) rfl rfl)

private theorem bad0001011000 : Reject [0,0,0,1,0,1,1,0,0,0] := by
  intro x a b h g
  exact reject0001011000 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 4 (by decide) (by decide) rfl rfl)
    (g 9 (by decide) (by decide) rfl rfl)

private theorem bad0001001100 : Reject [0,0,0,1,0,0,1,1,0,0] := by
  intro x a b h g
  exact reject0001001100 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 4 (by decide) (by decide) rfl rfl)

private theorem bad0010101000 : Reject [0,0,1,0,1,0,1,0,0,0] := by
  intro x a b h g
  exact reject0010101000 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide))
    (g 3 (by decide) (by decide) rfl rfl)
    (g 5 (by decide) (by decide) rfl rfl)
    (g 7 (by decide) (by decide) rfl rfl)
    (g 9 (by decide) (by decide) rfl rfl)

private theorem bad000100200 : Reject [0,0,0,1,0,0,2,0,0] := by
  intro x a b h g
  exact reject000100200 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl)
    (g 4 (by decide) (by decide) rfl rfl)
    (g 7 (by decide) (by decide) rfl rfl)

/- Three additional patterns of cost four. Flatness is required only
at positions whose two neighbours are free of charge. -/
set_option maxHeartbeats 0
set_option maxRecDepth 90000

private theorem reject000101010100 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 →
    layer x a b 5 0 → layer x a b 6 1 → layer x a b 7 0 → layer x a b 8 1 →
    layer x a b 9 0 → layer x a b 10 1 → layer x a b 11 0 → layer x a b 12 0 →
    flat x 2 → flat x 4 → flat x 6 → flat x 8 → flat x 10 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

private theorem reject000100110100 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 1 →
    layer x a b 5 0 → layer x a b 6 0 → layer x a b 7 1 → layer x a b 8 1 →
    layer x a b 9 0 → layer x a b 10 1 → layer x a b 11 0 → layer x a b 12 0 →
    flat x 2 → flat x 4 → flat x 10 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

private theorem reject00001100011 (x a b : Bits) :
    layer x a b 1 0 → layer x a b 2 0 → layer x a b 3 0 → layer x a b 4 0 →
    layer x a b 5 1 → layer x a b 6 1 → layer x a b 7 0 → layer x a b 8 0 →
    layer x a b 9 0 → layer x a b 10 1 → layer x a b 11 1 →
    flat x 2 → flat x 3 → flat x 8 → False := by
  dsimp only [layer,flat,columns,pairs,Nat.reduceAdd,Nat.reduceSub]
  window_proof

private theorem bad000101010100 : Reject [0,0,0,1,0,1,0,1,0,1,0,0] := by
  intro x a b h g
  exact reject000101010100 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide)) (h 11 (by decide) (by decide)) (h 12 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl) (g 4 (by decide) (by decide) rfl rfl)
    (g 6 (by decide) (by decide) rfl rfl) (g 8 (by decide) (by decide) rfl rfl)
    (g 10 (by decide) (by decide) rfl rfl)

private theorem bad000100110100 : Reject [0,0,0,1,0,0,1,1,0,1,0,0] := by
  intro x a b h g
  exact reject000100110100 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide)) (h 11 (by decide) (by decide)) (h 12 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl) (g 4 (by decide) (by decide) rfl rfl)
    (g 10 (by decide) (by decide) rfl rfl)

private theorem bad00001100011 : Reject [0,0,0,0,1,1,0,0,0,1,1] := by
  intro x a b h g
  exact reject00001100011 x a b
    (h 1 (by decide) (by decide)) (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 5 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide)) (h 9 (by decide) (by decide))
    (h 10 (by decide) (by decide)) (h 11 (by decide) (by decide))
    (g 2 (by decide) (by decide) rfl rfl) (g 3 (by decide) (by decide) rfl rfl)
    (g 8 (by decide) (by decide) rfl rfl)

/-- All twelve obstruction words, in either order, are excluded inside the board. -/
theorem safe (L : Layout w T P F) (large : 72 < countWord w) :
    ∀ s ∈ patterns, Forbidden w.length (row w T) s ∧ Forbidden w.length (row w T) s.reverse := by
  intro s mem
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨single (noOne18 L large),single (noOne18 L large)⟩
  · exact both L large (by decide) bad000020000
  · exact both L large (by decide) bad0000110000
  · exact both L large (by decide) bad000010100
  · exact both L large (by decide) bad00010010
  · exact both L large (by decide) bad0001011000
  · exact both L large (by decide) bad0001001100
  · exact both L large (by decide) bad0010101000
  · exact both L large (by decide) bad000100200
  · exact both L large (by decide) bad000101010100
  · exact both L large (by decide) bad000100110100
  · exact both L large (by decide) bad00001100011

end Strip.FeeGrid
