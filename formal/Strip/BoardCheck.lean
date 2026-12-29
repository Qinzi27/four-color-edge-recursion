import Strip.Grid

/-!
# Boolean reference checker for finite upper bounds

The quantifiers over rows are implemented by nested loops over single
cells. They do not first allocate all row functions. The cost of a full
search is exponential. The specification permits a different checker
to supply a proof of the same Boolean result.
-/

namespace Strip.BoardCheck
open Grid
set_option maxHeartbeats 2000000

variable {α : Type} {n : Nat}

def every (s : List α) : (k : Nat) → ((Fin k → α) → Bool) → Bool
  | 0, p => p Fin.elim0
  | k+1, p => s.all fun h => every s k fun t =>
      p (Fin.cases (motive := fun _ => α) h t)

theorem every_iff (s : List α) (full : ∀ a, a ∈ s) (k : Nat) (p : (Fin k → α) → Bool) :
    every s k p = true ↔ ∀ x, p x = true := by
  induction k with
  | zero =>
    rw [every]
    constructor
    · intro h x
      rwa [show x = Fin.elim0 by funext i; exact Fin.elim0 i]
    · exact fun h => h _
  | succ k ih =>
    rw [every,List.all_eq_true]
    constructor
    · intro h x
      have e := (ih _).mp (h (x 0) (full _)) (fun i => x i.succ)
      have eq : Fin.cases (motive := fun _ => α) (x 0) (fun i => x i.succ) = x := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [eq] at e
    · intro h a _
      exact (ih _).mpr (fun _ => h _)

def someFull (p : Full n → Bool) : Bool :=
  !(every [0,1,2,3] n fun x => !(p x))

theorem someFull_iff (p : Full n → Bool) :
    someFull p = true ↔ ∃ x, p x = true := by
  have complete : ∀ i : Fin 4, i ∈ [0,1,2,3] := by decide
  rw [someFull,Bool.not_eq_true',← Bool.not_eq_true,every_iff _ complete]
  simp

def possible (x : Full n) : List (Pins n) → Bool
  | [] => decide (∀ i, x i ≠ 1)
  | a::w => someFull fun y =>
      decide ((∀ i, x i ≠ y i) ∧
      (∀ i k : Fin n, i.val+1 = k.val → y i ≠ y k) ∧
      (∀ i : Fin n, (i.val = 0 ∨ i.val+1 = n) → y i ≠ 1) ∧
      (∀ i c, a i = some c → y i = c)) && possible y w

theorem possible_iff (j : Nat) (x : Full n) (w : List (Pins n)) :
    possible x w = true ↔ ∃ z, (rect n j).walk x w z ∧ (rect n j).stop z := by
  induction w generalizing x with
  | nil => simp [possible,Machine.walk,rect]
  | cons a w ih =>
    rw [possible,someFull_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,ih,Machine.walk]
    constructor
    · rintro ⟨y,e,z,path,h⟩
      exact ⟨z,⟨y,e,path⟩,h⟩
    · rintro ⟨z,⟨y,e,path⟩,h⟩
      exact ⟨y,e,z,path,h⟩

def finish (w : List (Pins n)) := possible (fun _ => 1) w

theorem finish_iff (j : Nat) (w : List (Pins n)) :
    finish w = true ↔ (rect n j).can w := by
  rw [finish,possible_iff j]
  constructor
  · rintro ⟨z,path,stop⟩
    exact ⟨z,⟨_,fun _ => rfl,path⟩,stop⟩
  · rintro ⟨z,⟨x,init,path⟩,stop⟩
    have e : x = fun _ => 1 := funext init
    exact ⟨z,e ▸ path,stop⟩

def edits (a : Pins n) : List (Pins n) :=
  ((List.finRange n).filter fun i => (a i).isSome).map
    fun i k => if k = i then none else a k

theorem edits_iff (j : Nat) (a b : Pins n) :
    b ∈ edits a ↔ (rect n j).release a b := by
  rw [edits,List.mem_map]
  constructor
  · rintro ⟨i,ok,rfl⟩
    obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp ok).2
    exact ⟨i,c,h,fun _ => rfl⟩
  · rintro ⟨i,c,e,all⟩
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr
      ⟨i.val,by simp,Fin.ext (by simp)⟩,by simp [e]⟩,(funext all).symm⟩

def singles : List (Pins n) → List (List (Pins n))
  | [] => []
  | a::w => ((edits a).map fun b => b::w) ++ (singles w).map (a :: ·)

theorem singles_iff (j : Nat) (w v : List (Pins n)) :
    v ∈ singles w ↔ (rect n j).one w v := by
  induction w generalizing v with
  | nil => simp [singles,Machine.one]
  | cons a w ih =>
    rw [singles,List.mem_append]
    simp only [List.mem_map,edits_iff j,ih]
    constructor
    · rintro (⟨b,e,rfl⟩|⟨u,⟨p,q,x,y,e,rfl,rfl⟩,rfl⟩)
      · exact ⟨[],w,a,b,e,rfl,rfl⟩
      · exact ⟨a::p,q,x,y,e,rfl,rfl⟩
    · rintro ⟨p,q,x,y,e,h,rfl⟩
      cases p with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact .inl ⟨y,e,rfl⟩
      | cons d p =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact .inr ⟨_,⟨p,q,x,y,e,rfl,rfl⟩,rfl⟩

def palettes : Nat → List (List (Fin 4))
  | 0 => [[]]
  | j+1 => [] :: [0,1,2,3].flatMap fun c => (palettes j).map (c :: ·)

theorem palettes_iff (j : Nat) (p : List (Fin 4)) : p ∈ palettes j ↔ p.length ≤ j := by
  induction j generalizing p with
  | zero => simp [palettes]
  | succ j ih =>
    cases p <;> simp [palettes,ih] <;> omega

def budget (j : Nat) (w : List (Pins n)) :=
  (palettes j).any fun p => w.all fun a => decide (∀ i c, a i = some c → c ∈ p)

theorem budget_iff (j : Nat) (w : List (Pins n)) :
    budget j w = true ↔ (rect n j).budget ((rect n j).seen w) := by
  simp only [budget,List.any_eq_true,palettes_iff,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,l,h⟩
    refine ⟨p,l,?_⟩
    rintro c ⟨a,m,i,e⟩
    exact h a m i c e
  · rintro ⟨p,l,h⟩
    exact ⟨p,l,fun a m i c e => h c ⟨a,m,i,e⟩⟩

def minimal (j : Nat) (w : List (Pins n)) : Bool :=
  budget j w && !finish w && (singles w).all finish

theorem minimal_iff (j : Nat) (w : List (Pins n)) :
    minimal j w = true ↔ (rect n j).minimal w := by
  simp only [minimal,Bool.and_eq_true,budget_iff,Bool.not_eq_true',← Bool.not_eq_true,
    List.all_eq_true,singles_iff j,finish_iff j,Machine.minimal,and_assoc]

def alphabet : List (Option (Fin 4)) := [none,some 0,some 1,some 2,some 3]

def boards (n : Nat) : Nat → (List (Pins n) → Bool) → Bool
  | 0, p => p []
  | m+1, p => every alphabet n fun r => boards n m fun w => p (r::w)

theorem boards_iff (m : Nat) (p : List (Pins n) → Bool) :
    boards n m p = true ↔ ∀ w, w.length = m → p w = true := by
  induction m generalizing p with
  | zero => simp [boards]
  | succ m ih =>
    have all : ∀ c, c ∈ alphabet := by
      intro c
      cases c with
      | none => decide
      | some c => exact (show ∀ a, some a ∈ alphabet by decide) c
    simp only [boards,every_iff _ all,ih]
    constructor
    · intro h w len
      cases w with
      | nil => simp at len
      | cons a w => exact h a w (Nat.succ.inj len)
    · intro h a w e
      exact h (a::w) (by simp [e])

/-- An inclusive count interval is empty of accepted words. -/
def empty (n j m lo hi : Nat) :=
  boards n m fun w => !(decide (lo ≤ countWord w ∧ countWord w ≤ hi) && minimal j w)

theorem empty_iff (j m lo hi : Nat) :
    empty n j m lo hi = true ↔ ∀ p, lo ≤ p → p ≤ hi → ¬ attained n j m p := by
  rw [empty,boards_iff]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,minimal_iff]
  constructor
  · rintro h p l u ⟨w,len,ok,rfl⟩
    exact h w len ⟨⟨l,u⟩,ok⟩
  · rintro h w len ⟨⟨l,u⟩,ok⟩
    exact h _ l u ⟨w,len,ok,rfl⟩

/-- A frame pin and two equal adjacent non-frame pins are conflicts.
Two frame pins are redundant. An empty palette cannot prescribe a cell. -/
theorem controls : empty 1 3 1 1 1 = false ∧ empty 1 3 2 2 2 = false ∧
    empty 1 0 1 1 1 = true ∧ minimal 2 [(fun _ : Fin 1 => some 1),(fun _ => some 1)] = false := by
  decide +kernel

end Strip.BoardCheck
