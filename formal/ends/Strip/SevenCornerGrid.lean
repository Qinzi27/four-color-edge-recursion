import Strip.SevenCorner
import Strip.SixCornerGrid
import Strip.SixCornerKernel
import Strip.RimMore

/-!
# Two standard rows at both ends at total cost at most 23

Charge all four disjoint 11 by 9 rectangles. Each contains the old
eight by eight box and costs at least six. The global charge limit is
25, so each end costs at most thirteen and at least one half of each
end costs exactly six. Reading that half and its reflection identifies
the six occupied columns on each of the first two rows at that end.
-/
namespace Strip.SevenCornerGrid
open Grid Prune Cells CornerCost CornerGrid Incidence SevenCorner

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {w : Board} {T P F : Sites} {j : Nat}

abbrev charge := SixCornerGrid.charge

private theorem all8 (p : Nat → Prop) (f : ∀ i, 0 < i → i ≤ 11 → p i) : eight p :=
  ⟨⟨f 1 (by decide) (by decide),f 2 (by decide) (by decide),f 3 (by decide) (by decide),
    f 4 (by decide) (by decide),f 5 (by decide) (by decide),f 6 (by decide) (by decide),
    f 7 (by decide) (by decide)⟩,f 8 (by decide) (by decide)⟩

private theorem all9 (p : Nat → Prop) (f : ∀ i, 0 < i → i ≤ 9 → p i) : nine p :=
  ⟨⟨⟨f 1 (by decide) (by decide),f 2 (by decide) (by decide),f 3 (by decide) (by decide),
    f 4 (by decide) (by decide),f 5 (by decide) (by decide),f 6 (by decide) (by decide),
    f 7 (by decide) (by decide)⟩,f 8 (by decide) (by decide)⟩,f 9 (by decide) (by decide)⟩

private theorem all11 (p : Nat → Prop) (f : ∀ i, 0 < i → i ≤ 11 → p i) : eleven p :=
  ⟨⟨all8 p f,f 9 (by decide) (by decide)⟩,f 10 (by decide) (by decide),
    f 11 (by decide) (by decide)⟩

theorem real (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w)
    {rows : (Nat → Prop) → Prop}
    (all : ∀ p : Nat → Prop, (∀ i, 0 < i → i ≤ 11 → p i) → rows p) (v u : Bool) :
    rules rows (mark w.length T v u) (flag (charge w T v u) 1)
      (flag (charge w T v u) 2) := by
  have side := RimFork.both L h (by omega) v u
  refine ⟨all9 _ ?_,all _ ?_,all _ ?_,SixCornerGrid.noFork side.1,SixCornerGrid.noFork side.2⟩
  · intro k lo hi
    have a := (SixCornerGrid.point L (by omega) many v u
      (i:=1) (by decide) (by decide) lo hi).2 (.inl rfl)
    exact ⟨by simp [mark],a⟩
  · intro i lo hi
    have b := (SixCornerGrid.point L (by omega) many v u
      lo hi (j:=1) (by decide) (by decide)).2 (.inr rfl)
    exact ⟨by simp [mark],b⟩
  · intro i lo hi
    exact all9 _ (fun k l r => (SixCornerGrid.point L (by omega) many v u lo hi l r).1)

theorem shifted (L : Layout w T P F) (h : (rect 18 j).minimal w) (big : 23 ≤ w.length)
    (v u : Bool) : SixCorner.forkFree (fun i k => mark w.length T v u i (k+3)) := by
  apply SixCornerGrid.noFork
  intro all
  apply RimFork.more L h big v u
  intro k lo hi
  have a := all (k-3) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 3 ≤ k)] at a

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

private theorem pay8 (f : Point → Nat) (ps : List Point)
    (hit : cost8 (flag f 1) (flag f 2) ps) : 8 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,k⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|r
    · exact Nat.add_le_add (show 2 ≤ f (i,k) from of_decide_eq_true b) (SixCornerGrid.paySix _ _ u)
    · exact Nat.add_le_add (show 1 ≤ f (i,k) from of_decide_eq_true a) (pay7 _ _ u)
    · exact Nat.le_trans (ih r) (Nat.le_add_left _ _)

private theorem include8 (p : Point) (in8 : p ∈ cells) : p ∈ tall := by
  obtain ⟨i,lo,r⟩ := List.mem_flatMap.mp in8
  obtain ⟨k,hi,rfl⟩ := List.mem_map.mp r
  apply List.mem_flatMap.mpr
  refine ⟨i,?_,List.mem_map.mpr ⟨k,?_,rfl⟩⟩
  all_goals simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at lo hi ⊢; omega

private theorem include9 (p : Point) (in9 : p ∈ short) : p ∈ tall := by
  obtain ⟨i,lo,r⟩ := List.mem_flatMap.mp in9
  apply List.mem_flatMap.mpr
  refine ⟨i,?_,r⟩
  simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at lo ⊢
  omega

def bill (w : Board) (T : Sites) (v u : Bool) := (tall.map (charge w T v u)).sum

theorem smallBox (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (v u : Bool) :
    6 ≤ bill w T v u := by
  have side := RimFork.both L h (by omega) v u
  have low := SixCornerGrid.lower SixCorner.sharp L (by omega) many v u
    (SixCornerGrid.noFork side.1) (SixCornerGrid.noFork side.2)
  exact Nat.le_trans low (TurnFee.select _ _ (by decide +kernel) include8
    (fun _ _ => Nat.le_refl _))

theorem seven (w : Board) (T : Sites) (v u : Bool) (b : bill w T v u ≤ 7) :
    ¬ cost8 (flag (charge w T v u) 1) (flag (charge w T v u) 2) short := by
  intro hit
  have bound : (short.map (charge w T v u)).sum ≤ bill w T v u :=
    TurnFee.select _ _ (by decide +kernel) include9 (fun _ _ => Nat.le_refl _)
  have high := pay8 _ _ hit
  omega

def patch (m : Nat) (v h : Bool) : Sites :=
  tall.map (fun p => cell m v h p.1 p.2)

def side (m : Nat) (v : Bool) : Sites :=
  patch m v false ++ patch m v true

def corners (m : Nat) : Sites := side m false ++ side m true

private theorem bounds {p : Point} (mem : p ∈ tall) :
    (1 ≤ p.1 ∧ p.1 ≤ 11) ∧ (1 ≤ p.2 ∧ p.2 ≤ 9) := by
  obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hk
  dsimp only
  omega

private theorem uniquePatch {m : Nat} (big : 23 ≤ m) (v h : Bool) :
    (patch m v h).Nodup := by
  have nd : tall.Nodup := by decide +kernel
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne same
  obtain ⟨al,ar⟩ := bounds ha
  obtain ⟨bl,br⟩ := bounds hb
  apply ne
  apply Prod.ext
  · have eq := congrArg Prod.fst same
    cases v <;> simp [cell,yAt] at eq <;> omega
  · have eq := congrArg (fun p : Cell 18 => p.2.val) same
    cases h <;> simp [cell,xAt] at eq <;> omega

private theorem uniqueSide {m : Nat} (big : 23 ≤ m) (v : Bool) :
    (side m v).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨uniquePatch big v false,uniquePatch big v true,?_⟩
  intro a ha b hb same
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  have left := (bounds hp).2
  have right := (bounds hq).2
  have eq := congrArg (fun x : Cell 18 => x.2.val) same
  simp [cell,xAt] at eq
  omega

private theorem endRow {m : Nat} (big : 23 ≤ m) (v : Bool)
    {p : Cell 18} (mem : p ∈ side m v) :
    p.1 < m ∧ (if v then m-11 ≤ p.1 else p.1 < 11) := by
  have inPatch (h : Bool) (hit : p ∈ patch m v h) :
      p.1 < m ∧ (if v then m-11 ≤ p.1 else p.1 < 11) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    have rowBound := (bounds hq).1
    cases v <;> simp [cell,yAt] <;> omega
  exact (List.mem_append.mp mem).elim (inPatch false) (inPatch true)

theorem disjoint {m : Nat} (big : 23 ≤ m) : (corners m).Nodup := by
  refine List.nodup_append.mpr ⟨uniqueSide big false,uniqueSide big true,?_⟩
  rintro a ha b hb rfl
  have lo : a.1 < 11 := (endRow big false ha).2
  have hi : m-11 ≤ a.1 := (endRow big true hb).2
  omega

theorem here {m : Nat} (big : 23 ≤ m) (x : Cell 18) (mem : x ∈ corners m) :
    x.1 < m := by
  rcases List.mem_append.mp mem with h|h
  · exact (endRow big false h).1
  · exact (endRow big true h).1

private theorem add (w : Board) (T : Sites) (s t : Sites) :
    ((s++t).map (TurnFee.fee w T)).sum =
    (s.map (TurnFee.fee w T)).sum + (t.map (TurnFee.fee w T)).sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]


theorem reserve (L : Layout w T P F) (big : 23 ≤ w.length) :
    (bill w T false false + bill w T false true) +
    (bill w T true false + bill w T true true) ≤ RowLedger.total w T + 2 := by
  have bound := TurnFee.bound L (corners w.length) (disjoint big) (here big)
  rw [corners,add,side,side,add,add] at bound
  simp only [patch,List.map_map] at bound
  exact bound

theorem atMost (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w)
    (small : RowLedger.total w T ≤ 23) (v : Bool) :
    bill w T v false + bill w T v true ≤ 13 := by
  have f := reserve L big
  have x := smallBox L h big many (!v) false
  have y := smallBox L h big many (!v) true
  cases v
  · change 6 ≤ bill w T true false at x
    change 6 ≤ bill w T true true at y
    omega
  · change 6 ≤ bill w T false false at x
    change 6 ≤ bill w T false true at y
    omega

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
theorem pair (low : Low) (edge : Edge) (align : Align)
    (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (small : RowLedger.total w T ≤ 23)
    (v u : Bool) : row (mark w.length T v u) 1 ∧ row (mark w.length T v u) 2 := by
  have cost := atMost L h big many small v
  obtain ⟨s,cheap⟩ : ∃ s, bill w T v s ≤ 6 := by
    by_cases a : bill w T v false ≤ 6
    · exact ⟨false,a⟩
    · exact ⟨true,by omega⟩
  have bottom := smallBox L h big many v s
  have opp : bill w T v (!s) ≤ 7 := by
    cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  have heavy := real L h big many all8 v (!s)
  have paid := seven w T v (!s) opp
  have not7 : ¬ cost7 (flag (charge w T v s) 1) (flag (charge w T v s) 2) tall := by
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

/-- Columns of the original board are zero-based, the corner certificate is one-based. -/
theorem atEnd (low : Low) (edge : Edge) (align : Align)
    (L : Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 23 ≤ w.length) (many : 4 < countWord w) (small : RowLedger.total w T ≤ 23) :
    ∀ (v : Bool) (y : Nat), (y=1 ∨ y=2) → ∀ i : Fin 18,
      (yAt w.length v y,i) ∈ T ↔ i.val%3=1 := by
  intro v y outer i
  have bySide (u : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 9)
      (which : xAt u k = i) (rem : k%3=2 ↔ i.val%3=1) :
      (yAt w.length v y,i) ∈ T ↔ i.val%3=1 := by
    have both := pair low edge align L h big many small v u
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

end Strip.SevenCornerGrid
