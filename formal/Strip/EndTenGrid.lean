import Strip.EndTen
import Strip.Pump

namespace Strip.EndTenGrid
open EndTen CornerCost CornerGrid FeeWords Grid Prune Cells Incidence RowLedger TreeCount

set_option maxHeartbeats 1800000
variable {w : Board} {T P F : Sites}

def atMark (m : Nat) (T : Sites) (v : Bool) : Bits :=
  fun i j => decide (0 < i ∧ 0 < j ∧ j ≤ 18 ∧ cell m v false i j ∈ T)

private theorem tallZero (K : Strip.Core.Critical w T) (c : Nat) :
    X T w.length c = 0 := by
  by_cases pos : 0 < X T w.length c
  · obtain ⟨i,_,h⟩ := (seen T w.length c).mp pos
    obtain ⟨a,e⟩ := (K.sub _ h).1
    simp at e
  · omega

private theorem readBit (K : Strip.Core.Critical w T) (v h : Bool)
    (i j : Nat) (ip : 0 < i) (jp : 0 < j) :
    (mark w.length T v h i j).toNat = X T (yAt w.length v i) ((xAt h j).val+1) := by
  have bd := bit K.nd (yAt w.length v i) ((xAt h j).val+1)
  have mem := present K.nd (yAt w.length v i) (xAt h j)
  simp only [mark,cell,ip,jp,true_and,← mem]
  by_cases eq : X T (yAt w.length v i) ((xAt h j).val+1) = 1 <;> simp [eq] <;> omega

private theorem vertical (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 10) (jl : 0 < j) :
    let y := yAt w.length v i
    let c := (xAt h j).val+1
    let z := mark w.length T v h
    (z (i-1) j).toNat + (z (i+1) j).toNat =
      (if y = 0 then 0 else X T (y-1) c) + X T (y+1) c := by
  dsimp only
  rw [readBit K v h (i+1) j (by omega) jl]
  by_cases one : i = 1
  · subst i
    cases v
    · simp [mark, yAt]
    · rw [if_neg (by simp [yAt]; omega)]
      have e : w.length-1+1 = w.length := by omega
      simp [mark,yAt,e,tallZero K,Nat.sub_sub]
  · rw [readBit K v h (i-1) j (by omega) jl,if_neg (by cases v <;> simp [yAt] <;> omega)]
    cases v <;> simp only [yAt, Bool.false_eq_true, if_false, if_true]
    · rw [show i+1-1 = i-1+1 by omega]
    · rw [show w.length-(i-1) = w.length-i+1 by omega, Nat.sub_sub, Nat.add_comm]


private theorem physical (m : Nat) (T : Sites) (v : Bool)
    (i j : Nat) (bound : j ≤ 18) : atMark m T v i j = mark m T v false i j := by
  simp [atMark,mark,bound]

private theorem horiz (K : Strip.Core.Critical w T) (v : Bool)
    {i j : Nat} (il : 0 < i) (jl : 0 < j) (jh : j ≤ 18) :
    let y := yAt w.length v i
    let c := (xAt false j).val
    let z := atMark w.length T v
    (z i (j-1)).toNat + (z i (j+1)).toNat = X T y c + X T y (c+2) := by
  have aux (k : Nat) : (atMark w.length T v i k).toNat = X T (yAt w.length v i) k := by
    by_cases pos : 0 < k
    · by_cases le : k ≤ 18
      · rw [physical _ _ _ _ _ le,readBit K v false i k il pos,
          show (xAt false k).val+1 = k by simp [xAt]; omega]
      · simp [atMark,le,outside T _ k (.inr (by omega))]
    · have eq : k = 0 := by omega
      simp [eq,atMark,outside T _ 0 (.inl rfl)]
  dsimp only
  rw [aux,aux,show (xAt false j).val = j-1 by simp [xAt]; omega,
    show j-1+2 = j+1 by omega]

private theorem noBlock (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 10) (jl : 0 < j) (jh : j ≤ 17) :
    let z := mark w.length T v h
    z i j = true → z (i+1) j = true → z i (j+1) = true → z (i+1) (j+1) = false := by
  simp only [mark, decide_eq_true_eq,decide_eq_false_iff_not]
  rintro ⟨_,_,a⟩ ⟨_,_,b⟩ ⟨_,_,c⟩ ⟨_,_,d⟩
  have vert : yAt w.length v i + 1 = yAt w.length v (i+1) ∨
      yAt w.length v (i+1) + 1 = yAt w.length v i := by cases v <;> simp [yAt] <;> omega
  have hor : (xAt h j).val + 1 = (xAt h (j+1)).val ∨
      (xAt h (j+1)).val + 1 = (xAt h j).val := by cases h <;> simp [xAt] <;> omega
  apply Chart.square K a b c d
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · exact hor.elim (fun e => .inl (.inr ⟨rfl,e⟩)) (fun e => .inr (.inr ⟨rfl,e⟩))
  · exact hor.elim (fun e => .inl (.inr ⟨rfl,e⟩)) (fun e => .inr (.inr ⟨rfl,e⟩))
  · exact vert.elim (fun e => .inl (.inl ⟨e,rfl⟩)) (fun e => .inr (.inl ⟨e,rfl⟩))
  · intro eq
    have same : yAt w.length v i = yAt w.length v (i+1) := congrArg Prod.fst eq
    omega
  · intro eq
    have same : yAt w.length v (i+1) = yAt w.length v i := congrArg Prod.fst eq
    omega

private theorem arithmetic (t u v l r : Bool) (f d : Nat)
    (h : d = u.toNat + v.toNat + l.toNat + r.toNat)
    (ne : t = true → 1 ≤ d)
    (cost : t = false → f = if d = 0 then 2 else d-1) :
    site t (decide (1 ≤ f)) (decide (2 ≤ f)) u v l r := by
  cases t <;> cases u <;> cases v <;> cases l <;> cases r <;>
    simp [site] at h ne cost ⊢ <;> subst d <;> simp at * <;> omega

private theorem each {p : Nat → Prop} (h : ∀ i, 1 ≤ i → i ≤ 18 → p i) : columns p :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
    h 7 (by decide) (by decide),h 8 (by decide) (by decide),h 9 (by decide) (by decide),
    h 10 (by decide) (by decide),h 11 (by decide) (by decide),h 12 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
    h 16 (by decide) (by decide),h 17 (by decide) (by decide),h 18 (by decide) (by decide)⟩

private theorem eachPair {p : Nat → Prop} (h : ∀ i, 1 ≤ i → i ≤ 17 → p i) : pairs p :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
    h 7 (by decide) (by decide),h 8 (by decide) (by decide),h 9 (by decide) (by decide),
    h 10 (by decide) (by decide),h 11 (by decide) (by decide),h 12 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
    h 16 (by decide) (by decide),h 17 (by decide) (by decide)⟩

private theorem eachTen {p : Nat → Prop} (h : ∀ i, 1 ≤ i → i ≤ 10 → p i) : ten p :=
  ⟨⟨⟨⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
    h 7 (by decide) (by decide)⟩,h 8 (by decide) (by decide)⟩,h 9 (by decide) (by decide)⟩,
    h 10 (by decide) (by decide)⟩


private theorem point {p : Nat → Prop} (h : columns p) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 18) : p j := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  have s : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem atX (m : Nat) (T : Sites) (v : Bool) (i : Nat) (ip : 0 < i) (k : Fin 18) :
    atMark m T v i (k.val+1) = true ↔ (yAt m v i,k) ∈ T := by
  have e : xAt false (k.val+1) = k := Fin.ext (by simp [xAt]; omega)
  simp [atMark,cell,ip,e,show k.val+1 ≤ 18 by omega]

private theorem rigid (L : Layout w T P F) (many : 72 < countWord w) (big : 16 ≤ w.length)
    (v : Bool) : noTurn (atMark w.length T v) → flat (atMark w.length T v) 2 := by
  intro no
  apply eachPair
  intro j lo hi
  obtain ⟨a,rfl⟩ := RowWindow.atCol (n:=18) lo (by omega)
  let b : Fin 18 := ⟨a.val+1,by omega⟩
  intro h
  apply Bool.eq_false_iff.mpr
  intro k
  obtain ⟨z,x,lev,bend⟩ := angleOfEdge L many (i:=a) (j:=b) rfl
    ((atX w.length T v 2 (by decide) a).mp h) ((atX w.length T v 2 (by decide) b).mp k)
  obtain ⟨hx,dy,dx,ra,ca⟩ := Angles.mem_bends.mp bend
  have mid := (atX w.length T v 2 (by decide) x.2).mpr (by rw [←lev]; exact hx)
  have step := point no (j:=x.2.val+1) (by omega) (by omega)
  have y : z.1 = yAt w.length v 1 ∨ z.1 = yAt w.length v 3 := by
    cases v <;> simp [yAt] at lev ⊢ <;> omega
  have up : atMark w.length T v 1 (x.2.val+1) = true ∨
      atMark w.length T v 3 (x.2.val+1) = true := by
    rcases y with e|e
    · exact .inl ((atX _ _ _ _ (by decide) _).mpr (by rw [←e]; exact ra))
    · exact .inr ((atX _ _ _ _ (by decide) _).mpr (by rw [←e]; exact ra))
  obtain ⟨left,right⟩ := step mid up
  have arm := (atX w.length T v 2 (by decide) z.2).mpr (by rw [←lev]; exact ca)
  rcases dx with a|a
  · first | rw [show z.2.val+1 = x.2.val+1-1 by omega,left] at arm | rw [show z.2.val+1 = x.2.val+1+1 by omega,right] at arm
    contradiction
  · first | rw [show z.2.val+1 = x.2.val+1-1 by omega,left] at arm | rw [show z.2.val+1 = x.2.val+1+1 by omega,right] at arm
    contradiction

theorem real (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 72 < countWord w) (v : Bool) :
    EndTen.layout (atMark w.length T v)
      (flag (charge w T v false) 1) (flag (charge w T v false) 2) := by
  have edge (i j : Nat) (side : i = 1 ∨ j = 1 ∨ j = 18)
      (tree : atMark w.length T v i j = true) :
      flag (charge w T v false) 1 i j = true := by
    have t := (of_decide_eq_true tree).2.2.2
    have onEdge : Border w (cell w.length v false i j) := by
      rcases side with rfl|rfl|rfl
      · cases v <;> simp [Border,cell,yAt] <;> omega
      · simp [Border,cell,xAt]
      · exact .inr (.inr (.inr rfl))
    simp [flag,charge,RowLedger.fee,t,(Corners.rim_iff _ _).mpr onEdge]
  have cornerX (j : Nat) (side : j = 1 ∨ j = 18) : atMark w.length T v 1 j = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    apply Tight.noCorner L.core (of_decide_eq_true t).2.2.2
    constructor
    · cases v <;> simp [cell,yAt] <;> omega
    · rcases side with rfl|rfl <;> simp [cell,xAt] <;> rfl
  refine ⟨cornerX _ (.inl rfl),cornerX _ (.inr rfl),
    each (fun j _ _ => ⟨by simp [atMark],edge 1 j (.inl rfl)⟩),eachTen ?_,rigid L many big v⟩
  intro i il ih
  refine ⟨by simp [atMark],by simp [atMark],edge _ _ (.inr (.inl rfl)),
    edge _ _ (.inr (.inr rfl)),eachPair ?_,each ?_⟩
  · intro j jl jh
    rw [physical _ _ _ i j (by omega),physical _ _ _ (i+1) j (by omega),
      physical _ _ _ i (j+1) (by omega),physical _ _ _ (i+1) (j+1) (by omega)]
    exact noBlock L.core big v false il ih jl jh
  · intro j jl jh
    apply arithmetic _ _ _ _ _ _ (degree T (cell w.length v false i j))
    · have a := vertical L.core big v false il ih jl
      have b := horiz L.core v il jl jh
      rw [physical _ _ _ (i-1) j jh,physical _ _ _ (i+1) j jh]
      dsimp only [cell] at *
      rw [RowLedger.four]
      omega
    · intro t
      exact treeNeed L (by omega) (of_decide_eq_true t).2.2.2
    · intro no
      have nt : cell w.length v false i j ∉ T := by
        intro t
        have yes : atMark w.length T v i j = true := by simp [atMark,jh,t]; omega
        simp [yes] at no
      simp only [charge,RowLedger.fee,if_neg nt]

private theorem payFive (f : Point → Nat) (ps : List Point)
    (hit : five (flag f 1) (flag f 2) ps) : 5 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|h
    · exact Nat.add_le_add (show 2 ≤ f (i,j) from of_decide_eq_true b) ((credit _ _).2.2 u)
    · exact Nat.add_le_add (show 1 ≤ f (i,j) from of_decide_eq_true a) (CornerEnd.payFour _ _ u)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

def bill (w : Board) (T : Sites) (v : Bool) (ys xs : List Nat) :=
  ((part ys xs).map (charge w T v false)).sum

private theorem addMap (f : Point → Nat) (l r : List Point) :
    ((l ++ r).map f).sum = (l.map f).sum + (r.map f).sum := Pump.weight_append _ _ _

theorem unite (w : Board) (T : Sites) (v : Bool) (ys : List Nat) :
    bill w T v ys west + bill w T v ys east =
    (ys.map (fun i => row w T (yAt w.length v i))).sum := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    have a : bill w T v [i] west + bill w T v [i] east = row w T (yAt w.length v i) := by
      have b : List.finRange 18 = (west.map (xAt false)) ++ (east.map (xAt false)) := by decide
      rw [row,b]
      change _ = Pump.weight (fun j => RowLedger.fee w T (yAt w.length v i,j))
        (west.map (xAt false) ++ east.map (xAt false))
      rw [Pump.weight_append]
      rfl
    unfold bill part at *
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,addMap,List.map_cons,List.sum_cons] at *
    omega

private theorem subset (w : Board) (T : Sites) (v h : Bool) (ys : List Nat) :
    ((part ys axis).map (charge w T v h)).sum ≤ bill w T v ys (if h then east else west) := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons i ys ih =>
    unfold bill part at *
    rw [List.flatMap_cons,List.flatMap_cons,addMap,addMap]
    refine Nat.add_le_add ?_ ih
    have cols (u : Bool) (xs : List Nat) :
        ((xs.map (fun j => (i,j))).map (charge w T v u)).sum =
          ((xs.map (xAt u)).map (fun j => RowLedger.fee w T (yAt w.length v i,j))).sum := by
      simp [Function.comp_def,charge,cell]
    rw [cols,cols]
    cases h
    · rw [if_neg (by decide),show west.map (xAt false) = (axis.map (xAt false)) ++ [8] by decide]
      change _ ≤ Pump.weight _ _
      rw [Pump.weight_append]
      exact Nat.le_add_right _ _
    · rw [if_pos rfl,show east.map (xAt false) = [9,10,11,12,13,14,15,16,17] by decide,
        show axis.map (xAt true) = [17,16,15,14,13,12,11,10] by decide]
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      omega

theorem first (L : Layout w T P F) (big : 16 ≤ w.length) (many : 72 < countWord w)
    (v : Bool) (small : CornerSum.ends w T v ≤ 7)
    (next : row w T (yAt w.length v 9) + row w T (yAt w.length v 10) ≤ 1) :
    6 ≤ row w T (yAt w.length v 1) := by
  let f := charge w T v false
  have split := unite w T v axis
  change _ = CornerSum.ends w T v at split
  have p : 3 ≤ bill w T v axis west :=
    Nat.le_trans (lower L big (by omega) v false) (subset w T v false axis)
  have q : 3 ≤ bill w T v axis east :=
    Nat.le_trans (lower L big (by omega) v true) (subset w T v true axis)
  have tail : bill w T v [9,10] (west++east) ≤ 1 := by
    have b := unite w T v [9,10]
    change _ + _ = row w T (yAt w.length v 9) + (row w T (yAt w.length v 10) + 0) at b
    have merge (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
      induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]
    simp only [bill,part,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,merge] at b ⊢
    omega
  have m1 (xs : List Nat) (h : bill w T v axis xs ≤ 4) : moderate (flag f 1) (flag f 2) xs :=
    fun a => Nat.not_succ_le_self 4 (Nat.le_trans (payFive _ _ a) h)
  have m2 (xs : List Nat) (h : bill w T v axis xs ≤ 3) : low (flag f 1) (flag f 2) xs :=
    fun a => Nat.not_succ_le_self 3 (Nat.le_trans (CornerEnd.payFour _ _ a) h)
  obtain ⟨a,b⟩ := EndTen.sharp _ _ _ (real L big many v) (m1 _ (by omega)) (m1 _ (by omega))
    (by by_cases h : bill w T v axis west ≤ 3
        · exact .inl (m2 _ h)
        · exact .inr (m2 _ (by omega)))
    (fun a => Nat.not_succ_le_self 1 (Nat.le_trans ((credit _ _).2.1 a) tail))
  have h1 : 3 ≤ bill w T v [1] west := (credit _ _).2.2 a
  have h2 : 3 ≤ bill w T v [1] east := (credit _ _).2.2 b
  have h := unite w T v [1]
  change _ + _ = row w T (yAt w.length v 1) + 0 at h
  omega

end Strip.EndTenGrid
