import Strip.Total

/-!
# Summing three charges per interior row

An ordinary lender may be called upon by either or both of its neighbours.
A second, independent reserve covers the two possible rows two places away
from a wholly loose row. All debits are simultaneous. The row function below
retains loose tokens at their original cells, before any transfers.
-/

namespace Strip.Transfers

open Grid Prune Cells Allocation

variable {n : Nat} {w : Board n} {T P F : List (Point n)}

noncomputable def row : Token n → Nat := by
  classical
  exact fun t => match t with
  | .rim x => x.1
  | .bend z x => if Band.Centre x.2 then x.1 else z.1
  | .extra z => z.1
  | .loose x _ => x.1

noncomputable def rows (w : Board n) (T P F : List (Point n)) (r : Nat) : Nat :=
  ((Total.tokens w T P F).filter (fun a => decide (row a = r))).length

theorem atLeast (L : Incidence.Layout w T P F) {r : Nat} (s : List (Token n))
    (nd : s.Nodup) (ok : ∀ a, a ∈ s → Valid w T a ∧ row a = r) :
    s.length ≤ rows w T P F r := by
  unfold rows
  apply Degree.card_le nd
  intro a ha
  obtain ⟨valid, own⟩ := ok a ha
  exact List.mem_filter.mpr ⟨Total.covers L valid, by simp [own]⟩

theorem one (L : Incidence.Layout w T P F) {r : Nat} {a : Token n}
    (va : Valid w T a) (ea : row a = r) : 1 ≤ rows w T P F r := by
  apply atLeast L [a] (by simp)
  intro t ht
  have e : t = a := by simpa using ht
  subst t
  exact ⟨va,ea⟩

theorem two (L : Incidence.Layout w T P F) {r : Nat} {a b : Token n}
    (ne : a ≠ b) (va : Valid w T a) (vb : Valid w T b)
    (ea : row a = r) (eb : row b = r) : 2 ≤ rows w T P F r := by
  apply atLeast L [a,b] (by simp [ne])
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨va,ea⟩
  · exact ⟨vb,eb⟩

/-- One of the two tokens at each cell of an entirely loose row suffices. -/
theorem empty (L : Incidence.Layout w T P F) {r : Nat} (h : EmptyRow w T r) :
    n ≤ rows w T P F r := by
  have build (k : Nat) (hk : k ≤ n) :
      ∃ s : List (Token n), s.length = k ∧ s.Nodup ∧
        ∀ a ∈ s, ∃ i : Fin n, i.val < k ∧ a = .loose (r,i) false := by
    induction k with
    | zero => exact ⟨[], rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨s,len,nd,items⟩ := ih (by omega)
      let j : Fin n := ⟨k, by omega⟩
      have fresh : Token.loose (r,j) false ∉ s := by
        intro mem
        obtain ⟨i,lt,eq⟩ := items _ mem
        have same : j = i := by simpa using eq
        have val : j.val = k := rfl
        omega
      refine ⟨.loose (r,j) false :: s, by simp [len], List.nodup_cons.mpr ⟨fresh,nd⟩, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with same | old
      · exact ⟨j, Nat.lt_succ_self k, same⟩
      · obtain ⟨i,lt,e⟩ := items _ old
        exact ⟨i, by omega, e⟩
  obtain ⟨s,len,nd,items⟩ := build n (Nat.le_refl _)
  have lower : s.length ≤ rows w T P F r := by
    apply atLeast L s nd
    intro a ha
    obtain ⟨i,_,rfl⟩ := items a ha
    exact ⟨h i,rfl⟩
  rw [len] at lower
  exact lower

private theorem distant (L : Incidence.Layout w T P F) {r : Nat} (hr : r < w.length)
    (far : ∀ p, p ∈ T → p.1 + 1 < r ∨ r + 1 < p.1) : EmptyRow w T r := by
  intro i
  refine ⟨⟨Band.existsCell hr i, ?_⟩, ?_⟩
  · intro pin
    obtain ⟨p, hp, adj⟩ := L.core.dominates _ pin
    have dist := far p hp
    rcases adj with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · intro tree
    have dist := far (r,i) tree
    omega

/-- Missing a neighbouring tree row forces a whole loose row on one
side. Its reserve can be used even if ordinary payments overlap. -/
theorem rescue (L : Incidence.Layout w T P F) (hn : 11 ≤ n) {i : Nat}
    (lo : 2 ≤ i) (hi : i+2 < w.length)
    (miss : ¬ ((∃ a, (i-1,a) ∈ T) ∧ ∃ b, (i+1,b) ∈ T)) :
    11 ≤ rows w T P F (i-2) ∨ 11 ≤ rows w T P F (i+2) := by
  by_cases above : ∃ x ∈ T, x.1 < i
  · obtain ⟨x,hx,low⟩ := above
    have upper (y : Point n) (hy : y ∈ T) : y.1 ≤ i := by
      by_cases large : i+1 ≤ y.1
      · obtain ⟨⟨a,b⟩,h₁,e₁⟩ := Connected.rows L.core hx hy (i-1) (by omega) (by omega)
        obtain ⟨⟨c,d⟩,h₂,e₂⟩ := Connected.rows L.core hx hy (i+1) (by omega) large
        change a = i-1 at e₁
        change c = i+1 at e₂
        subst a
        subst c
        exact False.elim (miss ⟨⟨b,h₁⟩,⟨d,h₂⟩⟩)
      · omega
    right
    apply Nat.le_trans hn
    apply empty L
    apply distant L hi
    intro p hp
    have h := upper p hp
    omega
  · left
    apply Nat.le_trans hn
    apply empty L
    apply distant L (by omega)
    intro p hp
    have h : ¬ p.1 < i := fun h => above ⟨p,hp,h⟩
    omega

/-- The old two-token bound uses a different owner only on completely
loose rows. No such row can send to a row crossed by the tree. -/
theorem crossed (L : Incidence.Layout w T P F) {i : Nat}
    (lo : 2 ≤ i) (hi : i+2 < w.length)
    (above : ∃ a, (i-1,a) ∈ T) (below : ∃ b, (i+1,b) ∈ T)
    (paid : Pays w T i) : 2 ≤ rows w T P F i := by
  have fixed : zone w i = i := by
    unfold zone
    split
    · omega
    · split <;> omega
  have same (t : Token n) (e : zone w (owner w T t) = zone w i) : row t = i := by
    rw [fixed] at e
    have orig : owner w T t = i := by
      unfold zone at e
      split at e
      · omega
      · split at e <;> omega
    cases t with
    | rim x => exact orig
    | bend z x => exact orig
    | extra z => exact orig
    | loose x b =>
      change x.1 = i
      by_cases h : EmptyRow w T x.1
      · have a : x.1 ≠ i-1 := by
          intro eq
          obtain ⟨c,tree⟩ := above
          rw [eq] at h
          exact (h c).2 tree
        have d : x.1 ≠ i+1 := by
          intro eq
          obtain ⟨c,tree⟩ := below
          rw [eq] at h
          exact (h c).2 tree
        simp only [owner,if_pos h] at orig
        split at orig
        · omega
        · split at orig <;> omega
      · simpa only [owner,if_neg h] using orig
  obtain ⟨a,b,ne,va,vb,ea,eb⟩ := paid
  exact two L ne va vb (same a ea) (same b eb)

/-- A side bend has vertex on the requesting row i and pays the
neighbour j. Its label records i even if the same loose or rim cell
is used in the proof of a second request to j. -/
def Flag (w : Board n) (T : List (Point n)) (i j : Nat) : Prop :=
  ∃ u r z x : Point n,
    Loose w T u ∧ u.1 = j ∧ Valid w T (.rim r) ∧ r.1 = j ∧
    Valid w T (.bend z x) ∧ row (.bend z x) = j ∧ x.1 = i

theorem flagFour (L : Incidence.Layout w T P F) {i j : Nat}
    (h : Flag w T i j) : 4 ≤ rows w T P F j := by
  obtain ⟨u,r,z,x,vu,eu,vr,er,vb,eb,_⟩ := h
  apply atLeast L [.loose u false, .loose u true, .rim r, .bend z x] (by simp)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨vu,eu⟩
  · exact ⟨vu,eu⟩
  · exact ⟨vr,er⟩
  · exact ⟨vb,eb⟩

theorem flagFive (L : Incidence.Layout w T P F) {i k j : Nat} (ne : i ≠ k)
    (left : Flag w T i j) (right : Flag w T k j) : 5 ≤ rows w T P F j := by
  obtain ⟨u,r,z,x,vu,eu,vr,er,vb,eb,hi⟩ := left
  obtain ⟨_,_,a,y,_,_,_,_,vy,ey,hk⟩ := right
  have diff : x ≠ y := by
    intro eq
    exact ne ((hi.symm.trans (congrArg Prod.fst eq)).trans hk)
  apply atLeast L [.loose u false, .loose u true, .rim r, .bend z x, .bend a y] (by simp [diff])
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨vu,eu⟩
  · exact ⟨vu,eu⟩
  · exact ⟨vr,er⟩
  · exact ⟨vb,eb⟩
  · exact ⟨vy,ey⟩

/-- A labelled request can draw on four. Without the label it takes five. -/
def Offer (q : Nat → Nat) (flag : Nat → Nat → Prop) (i j : Nat) : Prop :=
  5 ≤ q j ∨ (4 ≤ q j ∧ flag i j)

structure Rules (m : Nat) (q : Nat → Nat) (flag : Nat → Nat → Prop) : Prop where
  first : 1 ≤ q 0
  last : 1 ≤ q (m-1)
  top : 4 ≤ q 0 + q 1
  bottom : 4 ≤ q (m-2) + q (m-1)
  middle : ∀ i, 2 ≤ i → i+2 < m →
    3 ≤ q i ∨ (q i = 2 ∧ (Offer q flag i (i-1) ∨ Offer q flag i (i+1))) ∨
      11 ≤ q (i-2) ∨ 11 ≤ q (i+2)
  both : ∀ j, 0 < j → j+1 < m → flag (j-1) j → flag (j+1) j → 5 ≤ q j

theorem pairAtLeast (L : Incidence.Layout w T P F) {r s : Nat} (_ne : r ≠ s)
    (a : List (Token n)) (nd : a.Nodup)
    (ok : ∀ x, x ∈ a → Valid w T x ∧ (row x = r ∨ row x = s)) :
    a.length ≤ rows w T P F r + rows w T P F s := by
  let test := fun x : Token n => decide (row x = r)
  have left : (a.filter test).length ≤ rows w T P F r := by
    apply atLeast L _ (Cells.filtered test a nd)
    intro x hx
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hx
    exact ⟨(ok x mem).1, by simpa [test] using yes⟩
  have right : (a.filter (fun x => !test x)).length ≤ rows w T P F s := by
    apply atLeast L _ (Cells.filtered (fun x => !test x) a nd)
    intro x hx
    obtain ⟨mem,no⟩ := List.mem_filter.mp hx
    have out : row x ≠ r := by simpa [test] using no
    exact ⟨(ok x mem).1, (ok x mem).2.resolve_left out⟩
  have parts := Cells.partition_length test a
  omega

/- Sums over the actual row interval, including both ends. -/
def addUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => addUp f k + f k

private theorem plus (f g : Nat → Nat) (k : Nat) :
    addUp (fun i => f i + g i) k = addUp f k + addUp g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [addUp]
    omega

private theorem swap (a : Nat → Nat → Nat) (b c : Nat) :
    addUp (fun j => addUp (a j) c) b = addUp (fun i => addUp (fun j => a j i) b) c := by
  induction b with
  | zero =>
    simp only [addUp]
    induction c with
    | zero => rfl
    | succ c ih => exact ih
  | succ b ih =>
    simp only [addUp]
    rw [plus (fun i => addUp (fun j => a j i) b) (a b) c]
    rw [ih]

private theorem singleTerm (f : Nat → Nat) (k i : Nat) (hi : i < k) : f i ≤ addUp f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [addUp]
    by_cases e : i = k
    · subst i
      omega
    · have h := ih (by omega)
      omega

private def send (dest amount i : Nat) : Nat := if dest = i then amount else 0

private theorem once (dest amount k : Nat) :
    addUp (send dest amount) k = if dest < k then amount else 0 := by
  induction k with
  | zero => simp [addUp]
  | succ k ih =>
    rw [addUp, ih]
    unfold send
    split <;> split <;> split <;> omega

/-- Distinct row indices filter disjoint sublists, even in a list
with repeated entries. Tokens outside the interval need not be counted. -/
private theorem countRows (s : List (Token n)) (k : Nat) :
    addUp (fun i => (s.filter (fun a => decide (row a = i))).length) k ≤ s.length := by
  induction s with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih => simpa only [addUp, Nat.add_zero] using ih
  | cons a s ih =>
    have eq : (fun i => ((a::s).filter (fun x => decide (row x = i))).length) =
        (fun i => (s.filter (fun x => decide (row x = i))).length + send (row a) 1 i) := by
      funext i
      by_cases h : row a = i <;> simp [send,h]
    rw [eq, plus (fun i => (s.filter (fun x => decide (row x = i))).length) (send (row a) 1),
      once, List.length_cons]
    split <;> omega

variable {m : Nat} {q : Nat → Nat} {flag : Nat → Nat → Prop}

/-- The outermost rows never give ordinary loans. Even unused offers
are debited to the lender, so there is no need to choose among them. -/
private noncomputable def loan (m : Nat) (q : Nat → Nat)
    (flag : Nat → Nat → Prop) (j i : Nat) : Nat := by
  classical
  exact if 0 < j ∧ j+1 < m ∧ Offer q flag i j then 1 else 0

private def reserve (q : Nat → Nat) (j : Nat) : Nat := if 11 ≤ q j then 3 else 0

private noncomputable def move (m : Nat) (q : Nat → Nat)
    (flag : Nat → Nat → Prop) (j i : Nat) : Nat :=
  send (j-1) (loan m q flag j (j-1)) i + send (j+1) (loan m q flag j (j+1)) i +
  (send (j-2) (reserve q j) i + send (j+2) (reserve q j) i)

private noncomputable def debit (m : Nat) (q : Nat → Nat)
    (flag : Nat → Nat → Prop) (j : Nat) : Nat :=
  addUp (move m q flag j) m

private noncomputable def credit (m : Nat) (q : Nat → Nat)
    (flag : Nat → Nat → Prop) (i : Nat) : Nat :=
  addUp (fun j => move m q flag j i) m

private theorem chargeLimit (j : Nat) :
    debit m q flag j ≤ loan m q flag j (j-1) + loan m q flag j (j+1) + 2 * reserve q j := by
  let a := send (j-1) (loan m q flag j (j-1))
  let b := send (j+1) (loan m q flag j (j+1))
  let c := send (j-2) (reserve q j)
  let d := send (j+2) (reserve q j)
  change addUp (fun i => a i + b i + (c i + d i)) m ≤ _
  rw [plus (fun i => a i + b i) (fun i => c i + d i), plus a b, plus c d]
  unfold a b c d
  have lim (i k : Nat) : addUp (send i k) m ≤ k := by
    rw [once]
    split <;> omega
  have l := lim (j-1) (loan m q flag j (j-1))
  have r := lim (j+1) (loan m q flag j (j+1))
  have u := lim (j-2) (reserve q j)
  have v := lim (j+2) (reserve q j)
  omega

private theorem normal (h : Rules m q flag) (j : Nat) :
    loan m q flag j (j-1) + loan m q flag j (j+1) + min (q j) 3 ≤ q j := by
  unfold loan
  split
  · rename_i a
    split
    · rename_i b
      have five : 5 ≤ q j := by
        rcases a.2.2 with five | left
        · exact five
        rcases b.2.2 with five | right
        · exact five
        exact h.both j a.1 a.2.1 left.2 right.2
      omega
    · have four : 4 ≤ q j := by rcases a.2.2 with e | e <;> omega
      omega
  · split
    · rename_i b
      have four : 4 ≤ q j := by rcases b.2.2 with e | e <;> omega
      omega
    · omega

private theorem retained (h : Rules m q flag) (j : Nat) :
    min (q j) 3 + debit m q flag j ≤ q j := by
  have cap := chargeLimit (m := m) (q := q) (flag := flag) j
  by_cases high : 11 ≤ q j
  · have lim (i : Nat) : loan m q flag j i ≤ 1 := by unfold loan; split <;> omega
    have up := lim (j-1)
    have down := lim (j+1)
    rw [reserve, if_pos high] at cap
    omega
  · rw [reserve, if_neg high] at cap
    have keep := normal h j
    omega

private theorem outer (j : Nat) (edge : j = 0 ∨ j+1 = m) :
    min (q j) 4 + debit m q flag j ≤ q j := by
  have cap := chargeLimit (m := m) (q := q) (flag := flag) j
  have stop (i : Nat) : loan m q flag j i = 0 := by
    unfold loan
    exact if_neg (fun a => by omega)
  rw [stop, stop, reserve] at cap
  split at cap <;> omega

private theorem pair (h : Rules m q flag) (a b : Nat) (edge : a = 0 ∨ a+1 = m)
    (oneFee : 1 ≤ q a) (enough : 4 ≤ q a + q b) :
    4 + debit m q flag a + debit m q flag b ≤ q a + q b := by
  have ha := outer (m := m) (q := q) (flag := flag) a edge
  have hb := retained h b
  omega

private theorem creditOne {i j : Nat} (lo : 2 ≤ i) (hi : i+2 < m)
    (near : j = i-1 ∨ j = i+1) (offer : Offer q flag i j) :
    1 ≤ credit m q flag i := by
  have take : loan m q flag j i = 1 := by
    unfold loan
    exact if_pos ⟨by omega, by omega,offer⟩
  refine Nat.le_trans ?_ (singleTerm (fun j => move m q flag j i) m j (by omega))
  change 1 ≤ move m q flag j i
  unfold move
  rcases near with h | h
  · have e : j+1 = i := by omega
    rw [e, take, show send i 1 i = 1 by simp [send]]
    omega
  · have e : j-1 = i := by omega
    rw [e, take, show send i 1 i = 1 by simp [send]]
    omega

private theorem creditThree {i j : Nat} (lo : 2 ≤ i) (hi : i+2 < m)
    (near : j = i-2 ∨ j = i+2) (high : 11 ≤ q j) :
    3 ≤ credit m q flag i := by
  refine Nat.le_trans ?_ (singleTerm (fun j => move m q flag j i) m j (by omega))
  change 3 ≤ move m q flag j i
  unfold move
  rw [reserve, if_pos high]
  rcases near with h | h
  · have e : j+2 = i := by omega
    rw [e, show send i 3 i = 3 by simp [send]]
    omega
  · have e : j-2 = i := by omega
    rw [e, show send i 3 i = 3 by simp [send]]
    omega

private theorem balanced (h : Rules m q flag) (i : Nat) (lo : 2 ≤ i) (hi : i+2 < m) :
    3 + debit m q flag i ≤ q i + credit m q flag i := by
  have keep := retained h i
  rcases h.middle i lo hi with enough | normalLoan | above | below
  · omega
  · obtain ⟨twoFee,left | right⟩ := normalLoan
    · have plusOne := creditOne lo hi (Or.inl rfl) left
      omega
    · have plusOne := creditOne lo hi (Or.inr rfl) right
      omega
  · have plusThree := creditThree (flag := flag) lo hi (Or.inl rfl) above
    omega
  · have plusThree := creditThree (flag := flag) lo hi (Or.inr rfl) below
    omega

/-- Each end pair keeps four. All other rows keep three. The matrix of
actual payments has the same total whether summed by lender or recipient. -/
theorem sum (hm : 7 ≤ m) (h : Rules m q flag) :
    3*m ≤ addUp q m + 4 := by
  let out := debit m q flag
  let inc := credit m q flag
  have firstPair : 4 + out 0 + out 1 ≤ q 0 + q 1 :=
    pair h 0 1 (Or.inl rfl) h.first h.top
  have partialSum (k : Nat) (lo : 2 ≤ k) (hi : k+2 ≤ m) :
      3*k + addUp out k ≤ addUp q k + addUp inc k + 2 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases early : k = 1
      · subst k
        change 3*2 + (0 + out 0 + out 1) ≤ (0 + q 0 + q 1) + (0 + inc 0 + inc 1) + 2
        omega
      · have prev := ih (by omega) (by omega)
        have nextRow : 3 + out k ≤ q k + inc k := balanced h k (by omega) (by omega)
        simp only [addUp]
        omega
  have body := partialSum (m-2) (by omega) (by omega)
  have lastPair : 4 + out (m-1) + out (m-2) ≤ q (m-1) + q (m-2) :=
    pair h (m-1) (m-2) (Or.inr (by omega)) h.last (by have b := h.bottom; omega)
  have whole (f : Nat → Nat) :
      addUp f m = addUp f (m-2) + f (m-2) + f (m-1) := by
    have e : m-2+1 = m-1 := by omega
    have e' : m-1+1 = m := by omega
    exact (congrArg (addUp f) e'.symm).trans
      (congrArg (fun k => addUp f k + f (m-1)) e.symm)
  have same : addUp out m = addUp inc m := swap (move m q flag) m m
  rw [whole out,whole inc] at same
  rw [whole q]
  omega

theorem bound (L : Incidence.Layout w T P F) (hm : 7 ≤ w.length)
    {flag : Nat → Nat → Prop} (h : Rules w.length (rows w T P F) flag) :
    3*w.length ≤ Incidence.cost w T P F + 4 := by
  have low := sum hm h
  have middle : addUp (rows w T P F) w.length ≤ (Total.tokens w T P F).length :=
    countRows (Total.tokens w T P F) w.length
  have high := Total.size L
  omega

end Strip.Transfers
