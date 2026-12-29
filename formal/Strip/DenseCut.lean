import Strip.Exchange
import Strip.CodeBook
import Strip.StateSize
import Strip.DenseIndex

/-!
# A simultaneous shorter and longer critical word at width eighteen

For each fixed key only 729 ordinary seam rows need to be considered.
Use one ternary symbol per candidate. The modulus and protected
prefix can be chosen independently. The original application uses
modulo six and keeps at least 26 rows.
-/
namespace Strip.DenseCut

set_option exponentiation.threshold 800

open Grid Exchange

/-- The code of a dense cut must satisfy the following necessities. -/
def Possible (j : Nat) (c : Code 18) : Prop :=
  ∃ l r, Mark j l r c ∧ 12 ≤ pinCount c.1.1 ∧
    ∀ i, c.1.1 i = none → c.1.2 i = fun _ => 0

private theorem perKey (j : Nat) (k : Key 18) :
    ∃ ys : List (Sets 18), ys.length ≤ 3^729 ∧ ∀ y, Possible j (k,y) → y ∈ ys := by
  by_cases many : 12 ≤ pinCount k.1
  · obtain ⟨xs,len,cover⟩ := StateSize.rows _ many
    obtain ⟨ys,bd,all⟩ := CodeBook.pairs xs 729 len
    refine ⟨ys,bd,?_⟩
    rintro ⟨a,b⟩ ⟨l,r,h,_,_⟩
    apply all a b (disjoint h)
    · intro z hz
      obtain ⟨u,eq,_⟩ := h.seam
      have mem := h.front
      rw [eq] at mem
      have ok := fits (show (rect 18 j).ends (u ++ [k.1]) z from mem ▸ hz)
      exact cover z ok.1 ok.2
    · intro z hz
      have ok : fit k.1 z ∧ exits j r z := by
        change (k,(a,b)).2.2 z at hz
        rw [h.back] at hz
        exact hz
      exact cover z ok.1.1 ok.1.2
  · exact ⟨[],Nat.zero_le _,fun _ ⟨_,_,_,large,_⟩ => False.elim (many large)⟩

/-- Sum the conditional counts. Multiplication by the key count is
valid even though the candidate rows depend on the prescribed letter. -/
theorem extend (j : Nat) (ks : List (Key 18)) :
    ∃ xs : List (Code 18), xs.length ≤ ks.length * 3^729 ∧
      ∀ c, Possible j c → c.1 ∈ ks → c ∈ xs := by
  induction ks with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ bad => by simp at bad⟩
  | cons k ks ih =>
    obtain ⟨ys,bound,hit⟩ := perKey j k
    obtain ⟨xs,size,old⟩ := ih
    refine ⟨xs ++ ys.map (Prod.mk k),?_,?_⟩
    · rw [List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add size bound
    · rintro ⟨a,b⟩ h mem
      rcases List.mem_cons.mp mem with e | prev
      · change a = k at e
        subst a
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,hit b h,rfl⟩))
      · exact List.mem_append.mpr (.inl (old _ h prev))

private theorem clash (s d : Nat) (pos : 0 < d) {j : Nat} {w : Word 18}
    (h : (rect 18 j).minimal w) (xs : List (Code 18))
    (cover : ∀ c, Possible j c → c ∈ xs)
    (high : 11*w.length + 7*(d*xs.length+s) < countWord w) :
    ∃ i k : Nat, s+1 ≤ i ∧ i < k ∧ k ≤ w.length ∧ i%d = k%d ∧
      ∃ c, Mark j (w.take i) (w.drop i) c ∧ Mark j (w.take k) (w.drop k) c := by
  obtain ⟨f,selected,inc⟩ := DenseIndex.after w s (d*xs.length) high
  have ex (i : Nat) : ∃ c, i ≤ d*xs.length →
      c ∈ xs ∧ Mark j (w.take (f i)) (w.drop (f i)) c := by
    by_cases le : i ≤ d*xs.length
    · obtain ⟨_,_,u,p,eq,many⟩ := selected i le
      have same : (u ++ [p]) ++ w.drop (f i) = w := by rw [← eq,List.take_append_drop]
      obtain ⟨c,pc,hc,clear⟩ := mark (show (rect 18 j).minimal ((u ++ [p]) ++ w.drop (f i))
        from same.symm ▸ h)
      have mem := cover c ⟨_,_,hc,by rw [pc]; exact many,clear⟩
      rw [eq]
      exact ⟨c,fun _ => ⟨mem,hc⟩⟩
    · exact ⟨((fun _ => none,fun _ _ => 0),(fun _ => False,fun _ => False)),
        fun bad => False.elim (le bad)⟩
  let code := fun i => Classical.choose (ex i)
  let obs := fun i => (f i % d, code i)
  obtain ⟨ys,size,all⟩ := CodeBook.product (List.range d) xs
  rw [List.length_range] at size
  have has (i : Nat) (hi : i ≤ d*xs.length) : obs i ∈ ys :=
    all _ (List.mem_range.mpr (Nat.mod_lt _ pos)) _ (Classical.choose_spec (ex i) hi).1
  obtain ⟨a,b,lt,le,eq⟩ := Cycles.collision _ obs ys size has
  obtain ⟨phase,same⟩ := Prod.mk.inj eq
  have ha : a ≤ d*xs.length := by omega
  refine ⟨f a,f b,(selected a ha).1,inc a b lt le,(selected b le).2.1,phase,
    code a,(Classical.choose_spec (ex a) ha).2,?_⟩
  rw [same]
  exact (Classical.choose_spec (ex b) le).2

/-- Heights and pin counts balance separately. Inclusion minimality
is asserted for each edited board, including the longer one. -/
theorem splitAfter (s d : Nat) (pos : 0 < d) {j : Nat} {w : Word 18}
    (h : (rect 18 j).minimal w) (xs : List (Code 18))
    (cover : ∀ c, Possible j c → c ∈ xs)
    (high : 11*w.length + 7*(d*xs.length+s) < countWord w) :
    ∃ u v : Word 18, (rect 18 j).minimal u ∧ (rect 18 j).minimal v ∧
      s+1 ≤ u.length ∧ u.length < w.length ∧ u.length % d = w.length % d ∧
      v.length % d = w.length % d ∧ u.length + v.length = 2*w.length ∧
      countWord u + countWord v = 2*countWord w := by
  obtain ⟨i,k,lo,lt,le,phase,c,a,b⟩ := clash s d pos h xs cover high
  have same : w.take i ++ w.drop i = w.take k ++ w.drop k := by simp
  refine ⟨_,_,hybrid a b same,hybrid b a same.symm,?_⟩
  have balance (p : Nat) : countWord (w.take p) + countWord (w.drop p) = countWord w := by
    have eq := Pump.weight_append pinCount (w.take p) (w.drop p)
    rw [List.take_append_drop] at eq
    exact eq.symm
  have add (l r : Word 18) : countWord (l ++ r) = countWord l + countWord r :=
    Pump.weight_append _ _ _
  rw [add,add,List.length_append,List.length_append,List.length_take_of_le (by omega),
    List.length_take_of_le (by omega),List.length_drop,List.length_drop]
  have bi := balance i
  have bk := balance k
  have small : (i + (w.length-k)) % d = w.length % d := by
    rw [Nat.add_mod,phase,← Nat.add_mod,Nat.add_sub_of_le le]
  have large : (k + (w.length-i)) % d = w.length % d := by
    rw [Nat.add_mod,← phase,← Nat.add_mod,Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt lt) le)]
  omega

theorem split {j : Nat} {w : Word 18}
    (h : (rect 18 j).minimal w) (xs : List (Code 18))
    (cover : ∀ c, Possible j c → c ∈ xs)
    (high : 11*w.length + 7*(6*xs.length+25) < countWord w) :
    ∃ u v : Word 18, (rect 18 j).minimal u ∧ (rect 18 j).minimal v ∧
      26 ≤ u.length ∧ u.length < w.length ∧ u.length % 6 = w.length % 6 ∧
      v.length % 6 = w.length % 6 ∧ u.length + v.length = 2*w.length ∧
      countWord u + countWord v = 2*countWord w :=
  splitAfter 25 6 (by decide) h xs cover high

end Strip.DenseCut
