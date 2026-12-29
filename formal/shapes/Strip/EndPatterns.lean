import Strip.CapEndCost
import Strip.SixCuts
import Strip.HeavyCut
import Strip.SevenCornerKernel

/-!
# Three possible end patterns at charge 26

These are necessary local conditions only. In particular, no external
list of feasible masks is an assumption of the disjunction.
-/
namespace Strip.EndPatterns
open Grid Prune Cells CornerGrid Incidence SevenCornerGrid AngleLower
  RowLedger ColourRun CapEndCost
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {w : Board} {T P F : Sites} {v : Bool} {m : Nat}

def centres (w : Board) (T : Sites) (v : Bool) (r : Nat) :=
  ∀ c : Fin 18, c.val % 3 = 1 → (yAt w.length v r,c) ∈ T

def quiet (w : Board) (T : Sites) (v : Bool) : Prop :=
  centres w T v 1 ∧ ∀ p ∈ side w.length v, p ∈ T → degH T p = 0

def few (w : Board) (T : Sites) (v : Bool) : Prop :=
  centres w T v 6 ∧ ∃ bad, bad.length ≤ 2 ∧ SixCuts.Covers T (side w.length v) bad

def exception (w : Board) (T : Sites) (v : Bool) : Prop :=
  (cost w T v ≤ 13 ∧ ¬quiet w T v) ∨
  (cost w T v ≤ 14 ∧ ¬few w T v) ∨
  (15 ≤ cost w T v ∧ cost w T v ≤ 16 ∧ HeavyCut.Shape w T v)

private theorem onSide (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (c : Fin 18) :
    (yAt m v i,c) ∈ side m v := by
  have grid (h : Bool) (j : Nat) (l : 1 ≤ j) (u : j ≤ 9) (e : xAt h j = c) :
      (yAt m v i,c) ∈ patch m v h := by
    apply List.mem_map.mpr
    refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr ⟨j,?_,rfl⟩⟩,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp [cell,e]
  apply List.mem_append.mpr
  by_cases left : c.val < 9
  · exact .inl (grid false (c.val+1) (by omega) (by omega) (Fin.ext (by simp [xAt];omega)))
  · exact .inr (grid true (18-c.val) (by omega) (by omega) (Fin.ext (by simp [xAt];omega)))

private theorem calm (ok : quiet w T v) {a b : Fin 18} (adj : a.val+1=b.val)
    {y : Nat} (hit : (y,a) ∈ T) (next : (y,b) ∈ T)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (e : y = yAt w.length v i) : False := by
  have mem : (y,a) ∈ side w.length v := e.symm ▸ onSide i lo hi a
  have zero := ok.2 _ mem hit
  have succ := (seen T y (a.val+2)).mpr ⟨b,by omega,next⟩
  simp only [degH] at zero
  omega

private theorem limited (lo : 12 ≤ cost w T v)
    (fix : cost w T v ≤ 13 → quiet w T v) (f : few w T v) :
    SixCuts.Low w T (side w.length v) := by
  refine SixCuts.low_of_cases _ lo ?_ f.2
  intro b i x mem hit _ pos
  exact False.elim ((Nat.ne_of_gt pos) ((fix b).2 x mem hit))
private theorem heavy (L : Layout w T P F) (big : 23 ≤ w.length)
    (low : total w T ≤ 26) (spent : 27 ≤ cost w T false + cost w T true)
    (ok : quiet w T (!v)) : HeavyCut.Shape w T v := by
  apply HeavyCut.force L big v ok.1
  intro y a b adj hit next
  obtain ⟨z,mem,eq⟩ := SixCuts.intersects L (side w.length false) (side w.length true)
    (disjoint big) (here big) spent low adj hit next
  have choose (u : Bool) (h : z ∈ side w.length u) :
      ∃ i, 1 ≤ i ∧ i ≤ 11 ∧ y = yAt w.length v i := by
    obtain ⟨i,l,r,e⟩ := rowOfSide h
    rw [eq] at e
    by_cases same : u = v
    · exact ⟨i,l,r,same ▸ e⟩
    · have opp : u = !v := by cases u <;> cases v <;> simp_all
      subst u
      exact False.elim (calm ok adj hit next i l r e)
  exact (List.mem_append.mp mem).elim (choose false) (choose true)

/-- Every real counterexample with charge at most 26 exhibits a local exception. -/
theorem alternatives (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (low : total w T ≤ 26) :
    ∃ v, exception w T v := by
  have id := RowLedger.identity L
  have many : 4 < countWord w := by omega
  have a := floorCap L h big many false
  have b := floorCap L h big many true
  have budget := totalCap L big
  apply Classical.byContradiction
  intro no
  have clean (v : Bool) (small : cost w T v ≤ 13) : quiet w T v := by
    exact Classical.byContradiction fun bad => no ⟨v,.inl ⟨small,bad⟩⟩
  have meet (v : Bool) (small : cost w T v ≤ 14) : few w T v := by
    exact Classical.byContradiction fun bad => no ⟨v,.inr (.inl ⟨small,bad⟩)⟩
  by_cases l : 15 ≤ cost w T false
  · have other : quiet w T (!false) := clean true (by omega)
    exact no ⟨false,.inr (.inr ⟨l,by omega,heavy L big low (by omega) other⟩)⟩
  by_cases r : 15 ≤ cost w T true
  · have other : quiet w T (!true) := clean false (by omega)
    exact no ⟨true,.inr (.inr ⟨r,by omega,heavy L big low (by omega) other⟩)⟩
  have f := meet false (by omega)
  have g := meet true (by omega)
  have pay := SixCuts.closeA L (side w.length false) (side w.length true)
    (disjoint big) (here big) (fun i => ⟨_,f.1 _ (triple 6 i).centre,
      List.mem_append.mpr (.inl (onSide 6 (by decide) (by decide) _))⟩)
    (limited a (clean false) f) (limited b (clean true) g)
  omega

/-! ## The first alternative is impossible already over the grid

Use the per-end version of the two-half argument, since the total
budget may exceed 25 here. Twelve units lie on the outer row.
Any further horizontal run would require two distinct units.
-/
section Cheap
open CornerCost SevenCorner CornerSharp Strip.Core VerticalEnds Corners
private theorem all8 (p : Nat → Prop) (f : ∀ i, 0 < i → i ≤ 11 → p i) : eight p :=
  ⟨⟨f 1 (by decide) (by decide),f 2 (by decide) (by decide),f 3 (by decide) (by decide),
    f 4 (by decide) (by decide),f 5 (by decide) (by decide),f 6 (by decide) (by decide),
    f 7 (by decide) (by decide)⟩,f 8 (by decide) (by decide)⟩

private theorem all11 (p : Nat → Prop) (f : ∀ i, 0 < i → i ≤ 11 → p i) : eleven p :=
  ⟨⟨all8 p f,f 9 (by decide) (by decide)⟩,f 10 (by decide) (by decide),
    f 11 (by decide) (by decide)⟩

private theorem pay7 (f : Point → Nat) (ps : List Point)
    (hit : cost7 (flag f 1) (flag f 2) ps) : 7 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,k⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|r
    · exact Nat.add_le_add (show 2 ≤ f (i,k) from of_decide_eq_true b) (SixCornerGrid.payFive _ _ u)
    · exact Nat.add_le_add (show 1 ≤ f (i,k) from of_decide_eq_true a) (SixCornerGrid.paySix _ _ u)
    · exact Nat.le_trans (ih r) (Nat.le_add_left _ _)

private theorem exchange (m : Nat) (T : Sites) (v u : Bool) (i : Nat) :
    mark m T v (!u) i 9 = mark m T v u i 10 ∧
    mark m T v (!u) i 10 = mark m T v u i 9 := by
  cases u <;> simp [mark,cell,xAt]

private theorem seamFlip {m : Nat} {v u : Bool}
    (s : seam (mark m T v u)) : seam (mark m T v (!u)) := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  unfold seam
  rw [(exchange m T v u 1).1,(exchange m T v u 1).2,(exchange m T v u 2).1,
      (exchange m T v u 2).2,(exchange m T v u 3).1,(exchange m T v u 3).2]
  exact ⟨b,a,d,c,f,e⟩

private theorem flipEq {u s : Bool} (ne : u ≠ s) : u = !s := by
  cases s <;> cases u <;> first | rfl | exact False.elim (ne rfl)

/-- Both half-rectangles have the standard first two rows. -/
private theorem cheapPair
    (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v : Bool)
    (cost : bill w T v false + bill w T v true ≤ 13) (u : Bool) : row (mark w.length T v u) 1 ∧ row (mark w.length T v u) 2 := by
  obtain ⟨s,cheap⟩ : ∃ s, bill w T v s ≤ 6 := by
    by_cases a : bill w T v false ≤ 6
    · exact ⟨false,a⟩
    · exact ⟨true,by omega⟩
  have bottom := smallBox L h big many v s
  have opp : bill w T v (!s) ≤ 7 := by
    cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  have heavy := real L h big many all8 v (!s)
  have paid := seven w T v (!s) opp
  have not7 : ¬ cost7 (flag (SevenCornerGrid.charge w T v s) 1) (flag (SevenCornerGrid.charge w T v s) 2) tall := by
    intro hit
    have a : 7 ≤ bill w T v s := pay7 _ _ hit
    omega
  rcases low _ _ _ (real L h big many all11 v s) (shifted L h big v s) not7 with
    ⟨left,right⟩|⟨a,b,meet⟩
  · have x := edge _ _ _ heavy paid
    rw [(exchange w.length T v s 1).1,(exchange w.length T v s 1).2] at x
    exact False.elim (Bool.noConfusion ((x right).symm.trans left))
  · by_cases same : u = s
    · subst u
      exact ⟨a,b⟩
    · have rev : u = !s := flipEq same
      rw [rev]
      exact align _ _ _ heavy paid (seamFlip meet)

private theorem standard {x : Bits} {i k : Nat}
    (set : row x i) (lo : 1 ≤ k) (hi : k ≤ 9) :
    x i k = true ↔ k%3 = 2 := by
  obtain ⟨a,b,c,d,e,f,g,h,t⟩ := set
  rcases show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [a,b,c,d,e,f,g,h,t]

theorem rows (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v : Bool)
    (small : bill w T v false + bill w T v true ≤ 13) :
    ∀ y : Nat, (y=1 ∨ y=2) → ∀ i : Fin 18,
      (yAt w.length v y,i) ∈ T ↔ i.val%3=1 := by
  intro y outer i
  have bySide (u : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 9)
      (which : xAt u k = i) (rem : k%3=2 ↔ i.val%3=1) :
      (yAt w.length v y,i) ∈ T ↔ i.val%3=1 := by
    have both := cheapPair L h big many v small u
    have line : row (mark w.length T v u) y := by
      rcases outer with rfl|rfl
      · exact both.1
      · exact both.2
    have ans := (standard line lo hi).trans rem
    simpa only [mark,decide_eq_true_eq,cell,show 0 < y by omega,show 0 < k by omega,
      true_and,which] using ans
  by_cases left : i.val < 9
  · exact bySide false (i.val+1) (by omega) (by omega)
      (Fin.ext (by simp [xAt]; omega)) (by omega)
  · exact bySide true (18-i.val) (by omega) (by omega)
      (Fin.ext (by simp [xAt]; omega)) (by omega)

private theorem margin {n : Nat} {T : List (Cell n)} {w : List (Pins n)} (K : Critical w T) (p : Cell n)
    (endRow : p.1 = 0 ∨ p.1 + 1 = w.length) : degV T p ≤ 1 := by
  have a := bit K.nd (p.1-1) (p.2.val+1)
  have b := bit K.nd (p.1+1) (p.2.val+1)
  unfold degV
  split
  · omega
  · have zero : X T w.length (p.2.val+1) = 0 := by
      by_cases pos : 0 < X T w.length (p.2.val+1)
      · obtain ⟨i,_,h⟩ := (seen _ _ _).mp pos
        obtain ⟨_,e⟩ := (K.sub _ h).1
        simp at e
      · omega
    rw [show p.1+1=w.length by omega,zero]
    omega

private theorem atMargin {n : Nat} {T : List (Cell n)} {w : List (Pins n)} (K : Critical w T) (p : Cell n)
    (t : p ∈ T) (endRow : p.1 = 0 ∨ p.1 + 1 = w.length) :
    1 + (if degH T p = 0 then 1 else 0) + (if degH T p = 1 then 1 else 0) ≤
      TurnFee.sharp w T p := by
  have v := margin K p endRow
  have rimRow : rim w p = true := (rim_iff _ _).mpr (by unfold Border; omega)
  rw [TurnFee.sharp,if_pos t,rimRow]
  simp only [Bool.toNat_true,surplus]
  repeat' first | omega | split

private theorem addPoint {α : Type} (f : α → Bool) (x : α) (s : List α) :
    ((x::s).filter f).length = (if f x then 1 else 0) + (s.filter f).length := by
  cases h : f x <;> simp [h,Nat.add_comm]

private theorem emptyRun (L : Layout w T P F) (big : 23 ≤ w.length) (v : Bool)
    (first : ∀ c : Fin 18, (yAt w.length v 1,c) ∈ T ↔ c.val%3=1)
    (low : CapEndCost.cost w T v ≤ 13) {y : Nat} {i j : Fin 18}
    (step : i.val+1=j.val) (a : (y,i) ∈ T) (b : (y,j) ∈ T)
    (onRow : ∃ k, 1 ≤ k ∧ k ≤ 11 ∧ y = yAt w.length v k) : False := by
  let z := yAt w.length v 1
  have ne : y ≠ z := by
    intro e
    subst y
    have u := (first _).mp a
    have r := (first _).mp b
    omega
  obtain ⟨p,q,pq,_,_,u,r⟩ := SixCuts.twoInRow L step a b
  let cols : List (Fin 18) := [1,4,7,10,13,16]
  let pts := cols.map fun c => (z,c)
  let tail : Sites := [(y,p),(y,q)]
  have nd : (pts ++ tail).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_,by simp [tail,pq],?_⟩
    · apply List.pairwise_map.mpr
      have h : cols.Nodup := by decide +kernel
      exact h.imp fun {c d} ne eq => ne (congrArg Prod.snd eq)
    · intro x hx w' hw' same
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at hw'
      rcases hw' with rfl|rfl <;> exact ne (congrArg Prod.fst same.symm)
  have sub : ∀ x ∈ pts ++ tail, x ∈ side w.length v := by
    intro x mem
    rcases List.mem_append.mp mem with m|m
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
      exact onSide 1 (by decide) (by decide) c
    · obtain ⟨k,l,h,eq⟩ := onRow
      simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> rw [eq] <;> exact onSide k l h _
  have bound := TurnFee.select (TurnFee.sharp w T) (TurnFee.sharp w T) nd sub
    (fun _ _ => Nat.le_refl _)
  have cost (c : Fin 18) (mc : c.val%3=1) : 2 ≤ TurnFee.sharp w T (z,c) := by
    have e : degH T (z,c) = 0 := by
      dsimp [degH]
      by_cases l : 0 < X T z c.val
      · obtain ⟨j,e,t⟩ := (seen _ _ _).mp l
        have := (first j).mp t
        omega
      by_cases h : 0 < X T z (c.val+2)
      · obtain ⟨j,e,t⟩ := (seen _ _ _).mp h
        have := (first j).mp t
        omega
      omega
    have margin : z=0 ∨ z+1=w.length := by cases v <;> simp [z,yAt] <;> omega
    have high := atMargin L.core (z,c) ((first c).mpr mc) margin
    simp [e] at high
    omega
  have c1 := cost 1 (by decide)
  have c2 := cost 4 (by decide)
  have c3 := cost 7 (by decide)
  have c4 := cost 10 (by decide)
  have c5 := cost 13 (by decide)
  have c6 := cost 16 (by decide)
  unfold CapEndCost.cost at low
  simp only [pts,cols,tail,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at bound
  omega
private theorem add (s t : List Nat) : (s ++ t).sum = s.sum + t.sum := by
  induction s with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem quiet13 (L : Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v : Bool)
    (small : CapEndCost.cost w T v ≤ 13) : quiet w T v := by
  have nd : (side w.length v).Nodup := by
    have d := List.nodup_append.mp (disjoint big)
    cases v
    · exact d.1
    · exact d.2.1
  have low := Nat.le_trans (TurnFee.select (TurnFee.fee w T) (TurnFee.sharp w T) nd
      (fun _ h => h) (fun x _ => TurnFee.le_sharp L.core.nd w x)) small
  rw [side,List.map_append,add,patch,patch,List.map_map,List.map_map] at low
  have first := rows L h big many v low 1 (.inl rfl)
  refine ⟨fun c e => (first c).mpr e,?_⟩
  rintro ⟨y,i⟩ mem hit
  have whereRow := rowOfSide mem
  dsimp only [degH]
  by_cases l : 0 < X T y i.val
  · obtain ⟨j,e,t⟩ := (seen _ _ _).mp l
    exact False.elim (emptyRun L big v first small e t hit whereRow)
  by_cases r : 0 < X T y (i.val+2)
  · obtain ⟨j,e,t⟩ := (seen _ _ _).mp r
    exact False.elim (emptyRun L big v first small (by omega) hit t whereRow)
  omega

end Cheap

end Strip.EndPatterns
