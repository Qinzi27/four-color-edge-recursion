import Strip.SixCorner
import Strip.TurnFee

/-!
# Linking the six-unit corner certificate to the actual tree

Reflections preserve the vertical and horizontal degrees separately.
The first two payment flags are read directly from TurnFee.fee.
Every true frame vertex of the tree pays for the frame in addition to
the charge when either of its directional degrees equals one.
-/
namespace Strip.SixCornerGrid
open Grid Prune Cells CornerCost CornerGrid Incidence TreeCount RowLedger
  AngleLower VerticalEnds

set_option maxHeartbeats 2400000
variable {w : Board} {T P F : Sites}

def charge (w : Board) (T : Sites) (v h : Bool) (p : Point) :=
  TurnFee.fee w T (cell w.length v h p.1 p.2)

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
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 11) (jl : 0 < j) :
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

private theorem horizontal (K : Strip.Core.Critical w T)
    (v h : Bool) {i j : Nat} (il : 0 < i) (jl : 0 < j) (jh : j ≤ 9) :
    let y := yAt w.length v i
    let c := (xAt h j).val
    let z := mark w.length T v h
    (z i (j-1)).toNat + (z i (j+1)).toNat = X T y c + X T y (c+2) := by
  dsimp only
  rw [readBit K v h i (j+1) il (by omega)]
  by_cases one : j = 1
  · subst j
    cases h
    · simp [mark,xAt,outside T _ 0 (.inl rfl)]
    · simp [mark,xAt]
      change X T (yAt w.length v i) 17 = X T (yAt w.length v i) 17 + X T (yAt w.length v i) 19
      rw [outside T _ 19 (.inr (by decide)), Nat.add_zero]
  · rw [readBit K v h i (j-1) il (by omega)]
    cases h
    · rw [show (xAt false (j-1)).val+1 = (xAt false j).val by simp [xAt]; omega,
        show (xAt false (j+1)).val+1 = (xAt false j).val+2 by simp [xAt]; omega]
    · rw [show (xAt true (j-1)).val+1 = (xAt true j).val+2 by simp [xAt]; omega,
        show (xAt true (j+1)).val+1 = (xAt true j).val by simp [xAt]; omega,Nat.add_comm]

private def pay (t : Bool) (r V H : Nat) : Nat :=
  if t then r + (if V=1 ∨ H=1 then 1 else 0)
  else if V=0 ∧ H=0 then 2
  else if (V=2 ∧ H=0) ∨ (V=0 ∧ H=2) then 1
  else 0

private theorem arithmetic (t u v l r : Bool) (f d : Nat)
    (value : f = pay t d (u.toNat + v.toNat) (l.toNat + r.toNat))
    (ne : t = true → 1 ≤ (u.toNat + v.toNat) + (l.toNat + r.toNat)) :
    SixCorner.site t (decide (1 ≤ f)) (decide (2 ≤ f)) u v l r ∧
    (d = 1 → (t = true → decide (1 ≤ f) = true) ∧
      SixCorner.turn t (decide (2 ≤ f)) u v l r) := by
  subst f
  cases t <;> cases u <;> cases v <;> cases l <;> cases r <;>
    simp [SixCorner.site,SixCorner.turn,pay] at ne ⊢ <;> omega

theorem point (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v h : Bool)
    {i j : Nat} (il : 0 < i) (ih : i ≤ 11) (jl : 0 < j) (jh : j ≤ 9) :
    let x := mark w.length T v h
    let a := flag (charge w T v h) 1
    let b := flag (charge w T v h) 2
    SixCorner.site (x i j) (a i j) (b i j)
      (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1)) ∧
    (i=1 ∨ j=1 → (x i j = true → a i j = true) ∧
      SixCorner.turn (x i j) (b i j) (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1))) := by
  let p := cell w.length v h i j
  let x := mark w.length T v h
  have vert : (x (i-1) j).toNat + (x (i+1) j).toNat = degV T p :=
    vertical L.core big v h il ih jl
  have hor : (x i (j-1)).toNat + (x i (j+1)).toNat = degH T p :=
    horizontal L.core v h il jl jh
  have value : TurnFee.fee w T p =
      pay (x i j) (Corners.rim w p).toNat (degV T p) (degH T p) := by
    simp only [TurnFee.fee,pay,x,mark,decide_eq_true_eq,il,jl,true_and,p]
  have need (yes : x i j = true) : 1 ≤ degV T p + degH T p := by
    have e := treeNeed L many (of_decide_eq_true yes).2.2
    change 1 ≤ degree T (yAt w.length v i,xAt h j) at e
    rw [RowLedger.four,Nat.add_assoc _ (X T _ (xAt h j).val) _] at e
    exact e
  rw [← vert,← hor] at value need
  have ok := arithmetic (x i j) (x (i-1) j) (x (i+1) j) (x i (j-1)) (x i (j+1))
    _ _ value need
  refine ⟨ok.1,fun edge => ok.2 ?_⟩
  have on : Border w p := by
    rcases edge with rfl|rfl
    · cases v <;> simp [Border,p,cell,yAt] <;> omega
    · cases h <;> simp [Border,p,cell,xAt] <;> first | decide | omega
  rw [(Corners.rim_iff _ _).mpr on]
  rfl

private theorem every (p : Nat → Prop) (all : ∀ i, 0 < i → i ≤ 8 → p i) : eight p :=
  ⟨⟨all 1 (by decide) (by decide),all 2 (by decide) (by decide),
    all 3 (by decide) (by decide),all 4 (by decide) (by decide),
    all 5 (by decide) (by decide),all 6 (by decide) (by decide),
    all 7 (by decide) (by decide)⟩,all 8 (by decide) (by decide)⟩

theorem real (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v h : Bool) :
    SixCorner.layout (mark w.length T v h) (flag (charge w T v h) 1)
      (flag (charge w T v h) 2) := by
  refine ⟨every _ ?_,every _ ?_⟩
  · intro i lo hi
    have a := (point L big many v h (i:=1) (by decide) (by decide) lo (by omega)).2 (.inl rfl)
    have b := (point L big many v h lo (by omega) (j:=1) (by decide) (by decide)).2 (.inr rfl)
    exact ⟨by simp [mark],by simp [mark],a.1,b.1,a.2,b.2⟩
  · intro i lo hi
    exact every _ (fun j l h' => (point L big many v h lo (by omega) l (by omega)).1)

theorem noFork {x : Bits}
    (ban : (∀ i, 3 ≤ i → i ≤ 7 → x 1 i = false ∧ x 2 i = true) → x 3 5 = false) :
    SixCorner.forkFree x := by
  intro a b c d e f g h i j
  apply ban
  intro k l u
  rcases show k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega with rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> assumption

theorem payFive (f : Point → Nat) (ps : List Point)
    (hit : EndTen.five (flag f 1) (flag f 2) ps) : 5 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|h
    · exact Nat.add_le_add (show 2 ≤ f (i,j) from of_decide_eq_true b) ((credit _ _).2.2 u)
    · exact Nat.add_le_add (show 1 ≤ f (i,j) from of_decide_eq_true a) (CornerEnd.payFour _ _ u)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem paySix (f : Point → Nat) (ps : List Point)
    (hit : RimTen.six (flag f 1) (flag f 2) ps) : 6 ≤ (ps.map f).sum := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [List.map_cons,List.sum_cons]
    rcases hit with ⟨b,u⟩|⟨a,u⟩|h
    · exact Nat.add_le_add (show 2 ≤ f (i,j) from of_decide_eq_true b) (CornerEnd.payFour _ _ u)
    · exact Nat.add_le_add (show 1 ≤ f (i,j) from of_decide_eq_true a) (payFive _ _ u)
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem lower (check : SixCorner.Sharp) (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v h : Bool)
    (ban : SixCorner.forkFree (mark w.length T v h))
    (other : SixCorner.forkFree (fun i j => mark w.length T v h j i)) :
    6 ≤ (cells.map (charge w T v h)).sum :=
  paySix _ _ (check _ _ _ (real L big many v h) ban other)

/-! ## The four reflected patches are disjoint -/

def patch (m : Nat) (v h : Bool) : Sites :=
  cells.map (fun p => cell m v h p.1 p.2)

def side (m : Nat) (v : Bool) : Sites :=
  patch m v false ++ patch m v true

def corners (m : Nat) : Sites := side m false ++ side m true

private theorem axisBound {i : Nat} (mem : i ∈ axis) : 1 ≤ i ∧ i ≤ 8 := by
  simp only [axis,List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

private theorem bounds {p : Point} (mem : p ∈ cells) :
    (1 ≤ p.1 ∧ p.1 ≤ 8) ∧ (1 ≤ p.2 ∧ p.2 ≤ 8) := by
  obtain ⟨i,hi,r⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
  exact ⟨axisBound hi,axisBound hj⟩

private theorem uniquePatch {m : Nat} (big : 16 ≤ m) (v h : Bool) :
    (patch m v h).Nodup := by
  have nd : cells.Nodup := by decide +kernel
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

private theorem uniqueSide {m : Nat} (big : 16 ≤ m) (v : Bool) :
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

private theorem endRow {m : Nat} (big : 16 ≤ m) (v : Bool)
    {p : Cell 18} (mem : p ∈ side m v) :
    p.1 < m ∧ (if v then m-8 ≤ p.1 else p.1 < 8) := by
  have inPatch (h : Bool) (hit : p ∈ patch m v h) :
      p.1 < m ∧ (if v then m-8 ≤ p.1 else p.1 < 8) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    have rowBound := (bounds hq).1
    cases v <;> simp [cell,yAt] <;> omega
  exact (List.mem_append.mp mem).elim (inPatch false) (inPatch true)

theorem disjoint {m : Nat} (big : 16 ≤ m) : (corners m).Nodup := by
  refine List.nodup_append.mpr ⟨uniqueSide big false,uniqueSide big true,?_⟩
  rintro a ha b hb rfl
  have lo : a.1 < 8 := (endRow big false ha).2
  have hi : m-8 ≤ a.1 := (endRow big true hb).2
  omega

theorem here {m : Nat} (big : 16 ≤ m) (x : Cell 18) (mem : x ∈ corners m) :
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

def ban (x : Bits) : Prop :=
  (∀ i, 3 ≤ i → i ≤ 7 → x 1 i = false ∧ x 2 i = true) → x 3 5 = false

def clear (m : Nat) (T : Sites) : Prop :=
  ∀ v h : Bool, ban (mark m T v h) ∧ ban (fun i j => mark m T v h j i)

theorem twentyFour (check : SixCorner.Sharp) (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (safe : clear w.length T) :
    24 ≤ ((corners w.length).map (TurnFee.fee w T)).sum := by
  have one (v h : Bool) :
      6 ≤ ((patch w.length v h).map (TurnFee.fee w T)).sum := by
    rw [patch,List.map_map]
    exact lower check L big many v h (noFork (safe v h).1) (noFork (safe v h).2)
  have both (v : Bool) : 12 ≤ ((side w.length v).map (TurnFee.fee w T)).sum := by
    rw [side,add]
    exact Nat.add_le_add (one v false) (one v true)
  rw [corners,add]
  exact Nat.add_le_add (both false) (both true)

theorem cap (check : SixCorner.Sharp) (L : Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (safe : clear w.length T) : 23 ≤ total w T := by
  have reserve := twentyFour check L big many safe
  have account := TurnFee.bound L (corners w.length) (disjoint big) (here big)
  have exactCost := RowLedger.identity L
  omega

end Strip.SixCornerGrid
