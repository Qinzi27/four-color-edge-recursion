import Strip.CornerCost
import Strip.RowLedger
import Strip.Chart

/-!
# Four open corners on the actual width-eighteen board

Read one-based coordinates inward from the two incident sides. A zero
coordinate is padding, never a point of the tree. The far sides are open.
-/

namespace Strip.CornerGrid
open CornerCost Grid Prune Cells TreeCount RowLedger
set_option maxHeartbeats 3000000

abbrev Board := List (Pins 18)
abbrev Sites := List (Cell 18)

variable {w : Board} {T P F : Sites}

def yAt (m : Nat) (v : Bool) (i : Nat) : Nat := if v then m-i else i-1
def xAt (h : Bool) (j : Nat) : Fin 18 :=
  ⟨min 17 (if h then 18-j else j-1), by omega⟩

def cell (m : Nat) (v h : Bool) (i j : Nat) : Cell 18 := (yAt m v i,xAt h j)

def mark (m : Nat) (T : Sites) (v h : Bool) : Bits :=
  fun i j => decide (0 < i ∧ 0 < j ∧ cell m v h i j ∈ T)

def charge (w : Board) (T : Sites) (v h : Bool) (p : Point) :=
  fee w T (cell w.length v h p.1 p.2)

def flag (f : Point → Nat) (k : Nat) : Bits :=
  fun i j => decide (k ≤ f (i,j))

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
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 7) (jl : 0 < j) :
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
    (v h : Bool) {i j : Nat} (il : 0 < i) (jl : 0 < j) (jh : j ≤ 7) :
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

private theorem noBlock (K : Strip.Core.Critical w T) (big : 16 ≤ w.length)
    (v h : Bool) {i j : Nat} (il : 0 < i) (ih : i ≤ 7) (jl : 0 < j) (jh : j ≤ 7) :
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

theorem localRules (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v h : Bool) :
    rules (mark w.length T v h) (flag (charge w T v h) 1) (flag (charge w T v h) 2) := by
  have edge (i j : Nat) (il : 0 < i) (jl : 0 < j) (side : i = 1 ∨ j = 1)
      (tree : mark w.length T v h i j = true) :
      flag (charge w T v h) 1 i j = true := by
    have t := (of_decide_eq_true tree).2.2
    have onEdge : Border w (cell w.length v h i j) := by
      rcases side with rfl | rfl
      · cases v <;> simp [Border,cell,yAt] <;> omega
      · cases h <;> simp [Border,cell,xAt] <;> first | decide | omega
    simp [flag,charge,fee,t,(Corners.rim_iff _ _).mpr onEdge]
  have eightAll (p : Nat → Prop) (all : ∀ i, 0 < i → i ≤ 8 → p i) : eight p :=
    ⟨⟨all 1 (by decide) (by decide),all 2 (by decide) (by decide),
      all 3 (by decide) (by decide),all 4 (by decide) (by decide),
      all 5 (by decide) (by decide),all 6 (by decide) (by decide),
      all 7 (by decide) (by decide)⟩,all 8 (by decide) (by decide)⟩
  have sevenAll (p : Nat → Prop) (all : ∀ i, 0 < i → i ≤ 7 → p i) : seven p :=
    ⟨all 1 (by decide) (by decide),all 2 (by decide) (by decide),
      all 3 (by decide) (by decide),all 4 (by decide) (by decide),
      all 5 (by decide) (by decide),all 6 (by decide) (by decide),
      all 7 (by decide) (by decide)⟩
  refine ⟨?_,eightAll _ ?_,sevenAll _ ?_⟩
  · simp only [mark,decide_eq_false_iff_not]
    rintro ⟨_,_,t⟩
    apply Tight.noCorner L.core t
    constructor
    · cases v <;> simp [cell,yAt] <;> omega
    · cases h <;> simp [cell,xAt] <;> first | decide | omega
  · intro i il _
    exact ⟨by simp [mark],by simp [mark],edge 1 i (by decide) il (.inl rfl),
      edge i 1 il (by decide) (.inr rfl)⟩
  · intro i il ih
    apply sevenAll
    intro j jl jh
    refine ⟨noBlock L.core big v h il ih jl jh,?_⟩
    apply arithmetic _ _ _ _ _ _ (degree T (cell w.length v h i j))
    · have a := vertical L.core big v h il ih jl
      have b := horizontal L.core v h il jl jh
      dsimp only [cell] at *
      rw [four]
      omega
    · intro t
      exact treeNeed L many (of_decide_eq_true t).2.2
    · intro no
      have nt : cell w.length v h i j ∉ T := by
        intro t
        have yes : mark w.length T v h i j = true := by simp [mark,il,jl,t]
        simp [yes] at no
      simp only [charge,fee,if_neg nt]

theorem credit (f : Point → Nat) (ps : List Point) :
    (one (flag f 1) ps → 1 ≤ (ps.map f).sum) ∧
    (two (flag f 1) (flag f 2) ps → 2 ≤ (ps.map f).sum) ∧
    (three (flag f 1) (flag f 2) ps → 3 ≤ (ps.map f).sum) := by
  induction ps with
  | nil => simp [one,two,three]
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    simp only [one,two,three,List.map_cons,List.sum_cons]
    have a : flag f 1 i j = true → 1 ≤ f (i,j) := of_decide_eq_true
    have b : flag f 2 i j = true → 2 ≤ f (i,j) := of_decide_eq_true
    constructor
    · rintro (h|h)
      · exact Nat.le_trans (a h) (Nat.le_add_right _ _)
      · exact Nat.le_trans (ih.1 h) (Nat.le_add_left _ _)
    constructor
    · rintro (h|⟨h,u⟩|h)
      · exact Nat.le_trans (b h) (Nat.le_add_right _ _)
      · exact Nat.add_le_add (a h) (ih.1 u)
      · exact Nat.le_trans (ih.2.1 h) (Nat.le_add_left _ _)
    · rintro (⟨h,u⟩|⟨h,u⟩|h)
      · exact Nat.add_le_add (b h) (ih.1 u)
      · exact Nat.add_le_add (a h) (ih.2.1 u)
      · exact Nat.le_trans (ih.2.2 h) (Nat.le_add_left _ _)

/-- Each real corner contributes at least three, with no colour-budget restriction. -/
theorem lower (L : Incidence.Layout w T P F) (big : 16 ≤ w.length)
    (many : 4 < countWord w) (v h : Bool) :
    3 ≤ (cells.map (charge w T v h)).sum :=
  (credit _ _).2.2 (corner _ _ _ (localRules L big many v h))

end Strip.CornerGrid
