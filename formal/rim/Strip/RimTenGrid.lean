import Strip.RimTen
import Strip.EndTenBudget
import Strip.ColourRun

/-!
# Lifting a cheap ten-row end to six actual boundary centres

Using the two disjoint ends, one of the two bills is at most eight
when the entire tree pays at most seventeen. The opposite corners
then supply two more free rim cells outside the chosen end row.
-/

namespace Strip.RimTen
open EndTen CornerCost CornerGrid FeeWords Grid Prune Cells Incidence RowLedger TreeCount
  EndTenGrid CornerSum BandBudget EndBudget Corners ColourRun
set_option maxHeartbeats 2500000
variable {w : Board} {T P F : Sites}

private theorem eachPair {p : Nat → Prop} (h : ∀ i, 1 ≤ i → i ≤ 17 → p i) : pairs p :=
  ⟨h 1 (by decide) (by decide),h 2 (by decide) (by decide),h 3 (by decide) (by decide),
    h 4 (by decide) (by decide),h 5 (by decide) (by decide),h 6 (by decide) (by decide),
    h 7 (by decide) (by decide),h 8 (by decide) (by decide),h 9 (by decide) (by decide),
    h 10 (by decide) (by decide),h 11 (by decide) (by decide),h 12 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide),h 15 (by decide) (by decide),
    h 16 (by decide) (by decide),h 17 (by decide) (by decide)⟩

private theorem point {p : Nat → Prop} (h : columns p) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 18) : p j := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  have s : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem atX (m : Nat) (T : Sites) (v : Bool) (i : Nat) (ip : 0 < i) (k : Fin 18) :
    atMark m T v i (k.val+1) = true ↔ (yAt m v i,k) ∈ T := by
  have e : xAt false (k.val+1) = k := Fin.ext (by simp [xAt]; omega)
  simp [atMark,cell,ip,e,show k.val+1 ≤ 18 by omega]

private theorem rigid (L : Layout w T P F) (many : 72 < countWord w) (big : 16 ≤ w.length)
    (v : Bool) (i : Nat) (loI : 2 ≤ i) (hiI : i ≤ 8) : straight (atMark w.length T v) i := by
  intro no
  apply eachPair
  intro j lo hi
  obtain ⟨a,rfl⟩ := RowWindow.atCol (n:=18) lo (by omega)
  let b : Fin 18 := ⟨a.val+1,by omega⟩
  intro h
  apply Bool.eq_false_iff.mpr
  intro k
  obtain ⟨z,x,lev,bend⟩ := angleOfEdge L many (i:=a) (j:=b) rfl
    ((atX w.length T v i (by omega) a).mp h) ((atX w.length T v i (by omega) b).mp k)
  obtain ⟨hx,dy,dx,ra,ca⟩ := Angles.mem_bends.mp bend
  have mid := (atX w.length T v i (by omega) x.2).mpr (by rw [←lev]; exact hx)
  have step := point no (j:=x.2.val+1) (by omega) (by omega)
  have y : z.1 = yAt w.length v (i-1) ∨ z.1 = yAt w.length v (i+1) := by
    cases v <;> simp [yAt] at lev ⊢ <;> omega
  have up : atMark w.length T v (i-1) (x.2.val+1) = true ∨
      atMark w.length T v (i+1) (x.2.val+1) = true := by
    rcases y with e|e
    · exact .inl ((atX _ _ _ _ (by omega) _).mpr (by rw [←e]; exact ra))
    · exact .inr ((atX _ _ _ _ (by omega) _).mpr (by rw [←e]; exact ra))
  obtain ⟨left,right⟩ := step mid up
  have arm := (atX w.length T v i (by omega) z.2).mpr (by rw [←lev]; exact ca)
  rcases dx with a|a
  · first | rw [show z.2.val+1 = x.2.val+1-1 by omega,left] at arm | rw [show z.2.val+1 = x.2.val+1+1 by omega,right] at arm
    contradiction
  · first | rw [show z.2.val+1 = x.2.val+1-1 by omega,left] at arm | rw [show z.2.val+1 = x.2.val+1+1 by omega,right] at arm
    contradiction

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

private theorem paySix (f : Point → Nat) (ps : List Point)
    (hit : six (flag f 1) (flag f 2) ps) : 6 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|h
    · exact Nat.add_le_add (show 2 ≤ f (i,j) from of_decide_eq_true b) (CornerEnd.payFour _ _ u)
    · exact Nat.add_le_add (show 1 ≤ f (i,j) from of_decide_eq_true a) (payFive _ _ u)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem addMap (f : Point → Nat) (l r : List Point) :
    ((l ++ r).map f).sum = (l.map f).sum + (r.map f).sum := Pump.weight_append _ _ _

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


private theorem half (L : Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (v h : Bool) :
    3 ≤ bill w T v allRows (if h then east else west) := by
  have s := Nat.le_trans (lower L (by omega) (by omega) v h) (subset w T v h axis)
  have extra : bill w T v allRows (if h then east else west) =
      bill w T v axis (if h then east else west) + bill w T v [9,10] (if h then east else west) := by
    have e : allRows = axis ++ [9,10] := rfl
    unfold bill part
    rw [e,List.flatMap_append]
    exact Pump.weight_append _ _ _
  omega

theorem supports (check : Sharp) (L : Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (v : Bool)
    (few : (allRows.map (fun i => row w T (yAt w.length v i))).sum ≤ 8) :
    ∀ i : Fin 6, (yAt w.length v 1,(triple 6 i).c) ∈ T := by
  let f := charge w T v false
  have s := unite w T v allRows
  have a : 3 ≤ bill w T v allRows west := half L big many v false
  have b : 3 ≤ bill w T v allRows east := half L big many v true
  have m3 (xs : List Nat) (h : bill w T v allRows xs ≤ 3) :
      ¬ CornerSharp.four (flag f 1) (flag f 2) (part allRows xs) :=
    fun z => Nat.not_succ_le_self 3 (Nat.le_trans (CornerEnd.payFour _ _ z) h)
  have m4 (xs : List Nat) (h : bill w T v allRows xs ≤ 4) :
      ¬ five (flag f 1) (flag f 2) (part allRows xs) :=
    fun z => Nat.not_succ_le_self 4 (Nat.le_trans (payFive _ _ z) h)
  have m5 (xs : List Nat) (h : bill w T v allRows xs ≤ 5) :
      ¬ six (flag f 1) (flag f 2) (part allRows xs) :=
    fun z => Nat.not_succ_le_self 5 (Nat.le_trans (paySix _ _ z) h)
  have good : budget (flag f 1) (flag f 2) := by
    by_cases left : bill w T v allRows west ≤ 3
    · exact .inl ⟨m3 _ left,m5 _ (by omega)⟩
    by_cases right : bill w T v allRows east ≤ 3
    · exact .inr (.inr ⟨m5 _ (by omega),m3 _ right⟩)
    exact .inr (.inl ⟨m4 _ (by omega),m4 _ (by omega)⟩)
  obtain ⟨p,q,r,t,u,z⟩ := check _ _ _ (real L (by omega) many v)
    (rigid L many (by omega) v 5 (by decide) (by decide))
    (rigid L many (by omega) v 8 (by decide) (by decide)) good
  intro i
  apply (atX _ _ _ _ (by decide) _).mp
  have div : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases div with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact t
  · exact u
  · exact z

theorem edge (check : Sharp) (L : Layout w T P F) (big : 20 ≤ w.length)
    (many : 72 < countWord w) (small : total w T ≤ 17) :
    ∃ v, ∀ i : Fin 6, (yAt w.length v 1,(triple 6 i).c) ∈ T := by
  let f := row w T
  let bill10 := fun v => (allRows.map (fun i => row w T (yAt w.length v i))).sum
  have upper : bill10 false = tally f 0 10 := by
    have e : List.range 10 = allRows.map (yAt w.length false) := by
      change List.range 10 = allRows.map (fun i => i-1)
      decide
    unfold bill10 tally
    rw [e,List.map_map]
    simp only [Nat.zero_add,Function.comp_def,f]
  have lower : bill10 true = tally f (w.length-10) 10 := by
    have e : List.range 10 = [0,1,2,3,4,5,6,7,8,9] := by decide
    unfold bill10 tally
    rw [e]
    simp only [allRows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,yAt,if_true,f]
    rw [show w.length-10+0=w.length-10 by omega]
    rw [show w.length-10+1=w.length-9 by omega]
    rw [show w.length-10+2=w.length-8 by omega]
    rw [show w.length-10+3=w.length-7 by omega]
    rw [show w.length-10+4=w.length-6 by omega]
    rw [show w.length-10+5=w.length-5 by omega]
    rw [show w.length-10+6=w.length-4 by omega]
    rw [show w.length-10+7=w.length-3 by omega]
    rw [show w.length-10+8=w.length-2 by omega]
    rw [show w.length-10+9=w.length-1 by omega]
    omega
  have all : tally f 0 w.length = total w T := by simp [tally,total,f]
  rw [show tally f 0 w.length = tally f 0 (10+(w.length-20)+10) from
      congrArg _ (by omega),add,add,show 0+(10+(w.length-20)) = w.length-10 by omega] at all
  have low : ∃ v, bill10 v ≤ 8 := by
    by_cases top : bill10 false ≤ 8
    · exact ⟨false,top⟩
    · exact ⟨true,by omega⟩
  obtain ⟨v,smallEnd⟩ := low
  exact ⟨v,supports check L big many v smallEnd⟩

private theorem other (L : Layout w T P F) (big : 20 ≤ w.length)
    (v : Bool) (x : Nat) (edge : x=0 ∨ x=17) :
    ∃ q ∈ F.filter (rim w), q.1 ≠ yAt w.length v 1 ∧
      q.2.val ≤ x+1 ∧ x ≤ q.2.val+1 := by
  let y := yAt w.length (!v) 1
  let p : Cell 18 := (y,⟨x,by omega⟩)
  have inside : y < w.length := by cases v <;> simp [y,yAt] <;> omega
  by_cases mark : Marked w p
  · obtain ⟨q,t,h⟩ := L.core.dominates p mark
    obtain ⟨d,s⟩ := Tight.direction h
    unfold Tight.Step at s
    dsimp only [p] at s
    have side : Border w q := by
      unfold Border
      cases v <;> simp [y,yAt] at s <;> omega
    refine ⟨q,List.mem_filter.mpr ⟨(L.free _).mpr (L.core.sub _ t),
      (rim_iff _ _).mpr side⟩,?_,by omega,by omega⟩
    cases v <;> simp [y,yAt] at s ⊢ <;> omega
  · have h : Here w p := ⟨w[y],by simp [p,inside]⟩
    have side : Border w p := by
      cases v <;> simp [p,y,yAt,Border] <;> omega
    refine ⟨p,List.mem_filter.mpr ⟨(L.free _).mpr ⟨h,mark⟩,
      (rim_iff _ _).mpr side⟩,?_⟩
    cases v <;> simp [p,y,yAt] <;> omega

theorem extra (L : Layout w T P F) (big : 20 ≤ w.length) (v : Bool) :
    (T.filter (fun z => z.1 == yAt w.length v 1)).length + 2 ≤ (F.filter (rim w)).length := by
  let y := yAt w.length v 1
  let S := T.filter (fun z => z.1 == y)
  obtain ⟨p,hp,np,lo,_⟩ := other L big v 0 (.inl rfl)
  obtain ⟨q,hq,nq,_,hi⟩ := other L big v 17 (.inr rfl)
  have ne : p ≠ q := by intro e; subst q; omega
  have info (x : Cell 18) (a : x ∈ S) : x.1 = y ∧ x ∈ F.filter (rim w) := by
    obtain ⟨t,b⟩ := List.mem_filter.mp a
    have e : x.1 = y := eq_of_beq b
    refine ⟨e,List.mem_filter.mpr ⟨(L.free _).mpr (L.core.sub _ t),(rim_iff _ _).mpr ?_⟩⟩
    cases v <;> simp [Border,y,yAt] at e ⊢ <;> omega
  have outP : p ∉ S := fun h => np (info p h).1
  have outQ : q ∉ S := fun h => nq (info q h).1
  have nd : (p :: q :: S).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ne,outP],List.nodup_cons.mpr ⟨outQ,filtered _ _ L.core.nd⟩⟩
  apply Degree.card_le nd
  intro x h
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|h
  · exact hp
  · exact hq
  · exact (info x h).2

end Strip.RimTen
