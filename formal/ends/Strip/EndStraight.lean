import Strip.TurnFee
import Strip.EndExtra
import Strip.CornerGrid

/-!
# Two occupied end rows force two more units

A centre with no horizontal neighbour contributes a unit in addition
to its rim charge. Each other centre has at least one distinct flank
on the rim. These charges leave all horizontal run endpoints available.
Connectivity between different columns forces at least one such run.
-/
namespace Strip.EndStraight

open Grid Prune Cells Strip.Core TreeCount Corners Incidence RowLedger
  VerticalEnds AngleLower ColourRun CornerGrid

variable {n : Nat} {T : List (Cell n)}

private theorem edge {w : List (Pins n)} (K : Critical w T) {a b : Cell n}
    (ha : a ∈ T) (hb : b ∈ T) (lt : a.2.val < b.2.val) :
    ∃ (y : Nat) (i j : Fin n), (y,i) ∈ T ∧ (y,j) ∈ T ∧ i.val+1 = j.val := by
  obtain ⟨⟨y,i⟩,⟨z,j⟩,u,v,lo,hi,adj⟩ :=
    Connected.crossing K (fun p => p.2.val ≤ a.2.val) ha hb (Nat.le_refl _) (Nat.not_le.mpr lt)
  dsimp only at lo hi
  simp only [Touch,Forward] at adj
  have e : y = z := by omega
  subst z
  exact ⟨y,i,j,u,v,by omega⟩

private theorem extrema (test : Fin n → Prop) (seed : Fin n) (init : test seed)
    (xs : List (Cell n)) :
    ∃ a b : Fin n, test a ∧ test b ∧ a.val ≤ b.val ∧
      ∀ p ∈ xs, test p.2 → a.val ≤ p.2.val ∧ p.2.val ≤ b.val := by
  induction xs with
  | nil => exact ⟨seed,seed,init,init,Nat.le_refl _,by simp⟩
  | cons q xs ih =>
    obtain ⟨a,b,ha,hb,le,bound⟩ := ih
    by_cases hit : test q.2
    · let c := if q.2.val < a.val then q.2 else a
      let d := if b.val < q.2.val then q.2 else b
      have l : test c := by unfold c; split <;> assumption
      have r : test d := by unfold d; split <;> assumption
      refine ⟨c,d,l,r,?_,?_⟩
      · unfold c d
        repeat' first | omega | split
      · intro p mem hp
        unfold c d
        rcases List.mem_cons.mp mem with rfl | later
        · repeat' first | omega | split
        · have := bound p later hp
          repeat' first | omega | split
    · refine ⟨a,b,ha,hb,le,?_⟩
      intro p mem hp
      rcases List.mem_cons.mp mem with rfl | later
      · exact False.elim (hit hp)
      · exact bound p later hp

/-- The leftmost and rightmost horizontal edges in one row give
distinct endpoints even when the two edges coincide. -/
theorem endpoints {w : List (Pins n)} (K : Critical w T) {a b : Cell n}
    (ha : a ∈ T) (hb : b ∈ T) (lt : a.2.val < b.2.val) :
    2 ≤ (T.filter (fun p => decide (degH T p = 1))).length := by
  obtain ⟨y,i,j,u,v,e⟩ := edge K ha hb lt
  let step := fun z : Fin n => (y,z) ∈ T ∧ ∃ q : Fin n, (y,q) ∈ T ∧ z.val+1 = q.val
  obtain ⟨s,t,⟨hs,p,hp,ep⟩,⟨ht,q,hq,eq⟩,le,bound⟩ :=
    extrema step i ⟨u,j,v,e⟩ T
  have left : X T y s.val = 0 := by
    by_cases pos : 0 < X T y s.val
    · obtain ⟨z,ez,hz⟩ := (seen _ _ _).mp pos
      have small : s.val ≤ z.val := (bound (y,z) hz ⟨hz,s,hs,ez⟩).1
      omega
    · omega
  have right : X T y (q.val+2) = 0 := by
    by_cases pos : 0 < X T y (q.val+2)
    · obtain ⟨z,ez,hz⟩ := (seen _ _ _).mp pos
      have large : q.val ≤ t.val := (bound (y,q) hq ⟨hq,z,hz,by dsimp only; omega⟩).2
      omega
    · omega
  have ls : degH T (y,s) = 1 := by
    dsimp only [degH]
    rw [left, show s.val+2=p.val+1 by omega,(present K.nd y p).mpr hp]
  have rq : degH T (y,q) = 1 := by
    dsimp only [degH]
    rw [right, ← eq, (present K.nd y t).mpr ht]
  have ne : s ≠ q := by omega
  apply Degree.card_le (s := [(y,s),(y,q)]) (by simp [ne])
  intro x hx
  simp at hx
  rcases hx with rfl|rfl
  · exact List.mem_filter.mpr ⟨hs,decide_eq_true ls⟩
  · exact List.mem_filter.mpr ⟨hq,decide_eq_true rq⟩

private def bare (T : List (Cell n)) (y : Nat) (p : Cell n) :=
  decide (p.1 = y ∧ degH T p = 0)

private def side (T : List (Cell n)) (y : Nat) (s : List (Cell n)) :=
  (s.filter (fun p => p.1 == y)).length + (s.filter (bare T y)).length

private theorem items {α : Type} (f : α → Nat) (s : List α) :
    s.length ≤ (s.map f).sum + (s.filter (fun i => decide (f i = 0))).length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    by_cases h : f x = 0 <;> simp [h] <;> omega

private theorem half {T : Sites} {y : Nat} (nd : T.Nodup)
    (hit : ∀ i : Fin 6, (y,(triple 6 i).c) ∈ T) :
    12 ≤ side T y T := by
  let f := fun i : Fin 6 => degH T (y,(triple 6 i).c)
  let idle := (List.finRange 6).filter (fun i => decide (f i = 0))
  let tags := (T.filter (bare T y)).map (fun p => p.2.val / 3)
  have card : idle.length ≤ (T.filter (bare T y)).length := by
    have bound : ((idle.map Fin.val)).length ≤ tags.length := by
      have nd' : (idle.map Fin.val).Nodup := by
        have unique : idle.Nodup := filtered _ _ (by decide +kernel)
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj lt eq
        have ni : i < idle.length := by simpa using hi
        have nj : j < idle.length := by simpa using hj
        have ne := List.pairwise_iff_getElem.mp unique i j ni nj lt
        simp only [List.getElem_map] at eq
        exact ne (Fin.ext eq)
      apply Degree.card_le nd'
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have no := of_decide_eq_true (List.mem_filter.mp hi).2
      exact List.mem_map.mpr ⟨(y,(triple 6 i).c),
        List.mem_filter.mpr ⟨hit i,decide_eq_true ⟨rfl,no⟩⟩,
        by dsimp [triple]; omega⟩
    simpa only [List.length_map,tags] using bound
  have one := items f (List.finRange 6)
  have eq := EndExtra.exactRow nd hit
  unfold side
  unfold idle at card
  rw [List.length_finRange] at one
  unfold f at one card
  omega

private theorem margin {w : List (Pins n)} (K : Critical w T) (p : Cell n)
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

private theorem atMargin {w : List (Pins n)} (K : Critical w T) (p : Cell n)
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

private theorem collect {w : List (Pins n)} (K : Critical w T) (big : 2 ≤ w.length)
    (s : List (Cell n)) (sub : ∀ x ∈ s, x ∈ T) :
    side T 0 s + side T (w.length-1) s +
      (s.filter (fun p => decide (degH T p = 1))).length ≤ (s.map (TurnFee.sharp w T)).sum := by
  induction s with
  | nil => simp [side]
  | cons x s ih =>
    have head := sub x (by simp)
    have rest := ih (fun y hy => sub y (List.mem_cons.mpr (.inr hy)))
    simp only [side,addPoint,beq_iff_eq,bare,decide_eq_true_eq,List.map_cons,List.sum_cons] at rest ⊢
    by_cases start : x.1 = 0
    · have paid := atMargin K x head (.inl start)
      simp only [start,show 0 ≠ w.length-1 by omega,false_and,true_and,↓reduceIte]
      omega
    by_cases last : x.1 = w.length-1
    · have paid := atMargin K x head (.inr (by omega))
      simp only [last,show w.length-1 ≠ 0 by omega,false_and,true_and,↓reduceIte]
      omega
    · have h := TurnFee.le_sharp K.nd w x
      rw [TurnFee.fee,if_pos head] at h
      simp only [start,last,false_and,↓reduceIte]
      repeat' first | omega | split at h | split

variable {w : Board} {P F : Sites}

theorem centres {T : Sites} (L : Layout w T P F) (big : 2 ≤ w.length)
    (top : ∀ i : Fin 6, (0,(triple 6 i).c) ∈ T)
    (bottom : ∀ i : Fin 6, (w.length-1,(triple 6 i).c) ∈ T) :
    26 ≤ total w T := by
  have a := half L.core.nd top
  have b := half L.core.nd bottom
  have inside := endpoints L.core (top 0) (top 1) (by decide)
  have pay := collect L.core big T (fun _ h => h)
  have here (x : Cell 18) (hx : x ∈ T) : x.1 < w.length := by
    obtain ⟨r,hr⟩ := (L.core.sub _ hx).1
    exact (List.getElem?_eq_some_iff.mp hr).choose
  have cap := TurnFee.sharpBound L T L.core.nd here
  have id := RowLedger.identity L
  omega

/-- Only inclusion in the two outermost rows is needed. -/
theorem cost {T : Sites} (L : Layout w T P F) (big : 23 ≤ w.length)
    (ends : ∀ (v : Bool) (y : Nat), (y=1 ∨ y=2) → ∀ i : Fin 18,
      (yAt w.length v y,i) ∈ T ↔ i.val%3=1) :
    26 ≤ total w T := by
  refine centres L (by omega) ?_ ?_
  · intro i
    exact (ends false 1 (.inl rfl) _).mpr (triple 6 i).centre
  · intro i
    exact (ends true 1 (.inl rfl) _).mpr (triple 6 i).centre

end Strip.EndStraight
