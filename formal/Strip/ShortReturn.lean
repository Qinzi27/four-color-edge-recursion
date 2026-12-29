import Strip.Anchors

/-!
# An early neutral return on every high-scoring width-eighteen board

A rise in prefix score can only occur at a dense row and is at most
twenty. Last crossings of twenty-spaced levels force distinct tags.
This bounds how much a suffix can recover and forces a dense prefix.
-/
namespace Strip.ShortReturn
open Grid Anchors Upper

variable {j i k s d : Nat} {w : Board}

/-- Both normalisations fall at a row with eleven or fewer pins. -/
theorem increase (j : Nat) (p : Pins 18) :
    mass j [p] ≤ 20 ∧ (0 < mass j [p] → 12 ≤ pinCount p) := by
  have b := pinCount_le p
  simp only [mass,score,countWord,List.length_singleton,List.map_singleton,List.sum_cons,List.sum_nil,Nat.add_zero]
  split <;> omega

private theorem cross (h : s ≤ w.length) (t : Int)
    (low : mass j (w.take s) ≤ t) (high : t < mass j w) :
    ∃ i, s < i ∧ i ≤ w.length ∧ t < mass j (w.take i) ∧ mass j (w.take i) ≤ t+20 ∧
      ∃ u p, w.take i = u ++ [p] ∧ 12 ≤ pinCount p := by
  let P := fun a => s ≤ a ∧ a ≤ w.length ∧ mass j (w.take a) ≤ t
  obtain ⟨a,⟨ls,le,small⟩,last⟩ := top_exists P w.length ⟨s,Nat.le_refl _,h,low⟩
    (fun _ ha => ha.2.1)
  have lt : a < w.length := by
    by_cases e : a = w.length
    · rw [e,List.take_length] at small
      omega
    omega
  have large : t < mass j (w.take (a+1)) := by
    by_cases big : mass j (w.take (a+1)) ≤ t
    · have x := last (a+1) ⟨by omega,by omega,big⟩
      omega
    omega
  have eq := List.take_succ_eq_append_getElem lt
  have val := plus j (w.take a) [w[a]]
  rw [← eq] at val
  obtain ⟨b,rise⟩ := increase j w[a]
  exact ⟨a+1,by omega,by omega,large,by omega,_,_,eq,rise (by omega)⟩

/-- Equal tags imply equal *integer* scores. Use the final upward
crossing of each of size+1 disjoint half-open intervals. -/
theorem recovery (pal : j=2 ∨ j=3) (h : Good j w) (lo : 25 ≤ s) (hi : s ≤ w.length) :
    mass j w ≤ mass j (w.take s) + 20 * (size : Int) := by
  obtain ⟨xs,len,cover⟩ := tags j
  by_cases le : mass j w ≤ mass j (w.take s) + 20 * (size : Int)
  · exact le
  let level := fun b : Nat => mass j (w.take s) + 20 * (b : Int)
  have ex (b : Nat) : ∃ t : Tag, b ≤ xs.length → t ∈ xs ∧
      ∃ i c, s < i ∧ i ≤ w.length ∧ level b < mass j (w.take i) ∧
        mass j (w.take i) ≤ level b+20 ∧ At j w i c ∧ t = tag j w i c := by
    by_cases bound : b ≤ xs.length
    · obtain ⟨i,l,u,p,q,hit⟩ := cross hi (level b) (j := j)
        (by unfold level; omega) (by unfold level; omega)
      obtain ⟨c,a,mem⟩ := cover w h.1 i hit
      exact ⟨_,fun _ => ⟨mem,i,c,l,u,p,q,a,rfl⟩⟩
    · exact ⟨(((fun _ => none,fun _ _ => 0), (fun _ => False, fun _ => False)),0,0),
        fun bad => False.elim (bound bad)⟩
  let f := fun b => Classical.choose (ex b)
  obtain ⟨a,b,lt,ub,same⟩ := Cycles.collision xs.length f xs rfl
    (fun b hb => (Classical.choose_spec (ex b) hb).1)
  obtain ⟨i,c,li,hi',al,au,atI,ei⟩ := (Classical.choose_spec (ex a) (by omega)).2
  obtain ⟨k,e,lk,hk,bl,bu,atK,ek⟩ := (Classical.choose_spec (ex b) ub).2
  have z := (equal pal h atI atK (by omega) (by omega) hi' hk
    (ei.symm.trans (same.trans ek))).2.2
  unfold level at au bl
  omega

def span : Nat := 21*(size+25)+20*size+57

/-- The first span rows suffice to find a loop. -/
theorem rich (pal : j=2 ∨ j=3) (h : Good j w) (long : span ≤ w.length) :
    11*(w.take span).length + 7*(size+25) < countWord (w.take span) := by
  have cap := recovery pal h (s := span) (by unfold span; omega) long
  have bound := h.2.2
  have small : -56 - 20 * (size : Int) ≤ mass j (w.take span) := by omega
  unfold mass score at small
  rw [List.length_take_of_le long] at small ⊢
  have eq : span = 21*(size+25)+20*size+57 := rfl
  split at small <;> omega

/-- Any sufficiently dense subprefix admits a return at a prescribed
positive modulus, with the initial s rows protected. -/
theorem findPair (pal : j=2 ∨ j=3) (h : Good j w) (ls : 25 ≤ s) (pos : 0 < d)
    {u : Board} (pre : u = w.take u.length)
    (high : 11*u.length + 7*(d*size+s) < countWord u) :
    ∃ i k c, s < i ∧ i < k ∧ k ≤ u.length ∧ k ≤ w.length ∧
      i%d = k%d ∧ i%2 = k%2 ∧ At j w i c ∧ At j w k c ∧
      mass j (w.take i) = mass j (w.take k) := by
  obtain ⟨xs,len,cover⟩ := tags j
  obtain ⟨ys,sz,all⟩ := CodeBook.product (List.range d) xs
  rw [List.length_range] at sz
  have bound : ys.length ≤ d*size := by rw [sz]; exact Nat.mul_le_mul_left d len
  obtain ⟨g,sel,inc⟩ := DenseIndex.after u s (d*size) high
  have sub : u.length ≤ w.length := by
    have e := congrArg List.length pre
    rw [List.length_take] at e
    omega
  have ex (a : Nat) : ∃ c, a ≤ ys.length →
      At j w (g a) c ∧ tag j w (g a) c ∈ xs := by
    by_cases b : a ≤ ys.length
    · obtain ⟨_,le,l,p,eq,dense⟩ := sel a (by omega)
      have t : w.take (g a) = u.take (g a) := by
        conv => rhs; rw [pre,List.take_take,Nat.min_eq_left le]
      obtain ⟨c,a',b'⟩ := cover w h.1 _ ⟨l,p,t.trans eq,dense⟩
      exact ⟨c,fun _ => ⟨a',b'⟩⟩
    · exact ⟨((fun _ => none,fun _ _ => 0), (fun _ => False, fun _ => False)),
        fun bad => False.elim (b bad)⟩
  let f := fun a => (g a % d,tag j w (g a) (Classical.choose (ex a)))
  obtain ⟨a,b,lt,le,eq⟩ := Cycles.collision ys.length f ys rfl (fun a ha =>
    all _ (List.mem_range.mpr (Nat.mod_lt _ pos)) _ (Classical.choose_spec (ex a) ha).2)
  obtain ⟨phase,same⟩ := Prod.mk.inj eq
  have left := (Classical.choose_spec (ex a) (by omega)).1
  have right := (Classical.choose_spec (ex b) le).1
  obtain ⟨la,ua,_⟩ := sel a (by omega)
  obtain ⟨lb,ub,_⟩ := sel b (by omega)
  obtain ⟨matchCode,p,v⟩ := equal pal h left right (by omega) (by omega)
    (by omega) (by omega) same
  rw [← matchCode] at right
  exact ⟨_,_,_,la,inc a b lt (by omega),ub,by omega,phase,p,left,right,v⟩
end Strip.ShortReturn
