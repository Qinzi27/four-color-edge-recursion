import Strip.CapExtend

/-!
# From a standard row of the actual critical tree to comb insertion

The blank standard row separates two words whose adjacent rows have
sixteen interior pins. Both words have locked interfaces. The same
extraction is available for splicing pieces from different boards.
-/
namespace Strip.CapRows
open Grid Prune CornerGrid TwoSmall

variable {w : Word} {T : Sites} {y : Nat}

def Locked (u v : Word) : Prop :=
  Pair u v ∧ ∃ a b : C, Lock u a b ∧ Lock v b a ∧ a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b

theorem locked {u v : Word} (h : M.minimal (join u v)) (l : Inside u) (r : Inside v)
    (many : 2 < countWord (join u v)) : Locked u v := by
  obtain ⟨a,b,ab,af,bf,pins⟩ := TwoPalette.reduce h many
  have pal : Uses (join u v) a b := by
    rintro c ⟨s,mem,i,e⟩
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
    exact pins (j,i) c ⟨s,(List.getElem?_eq_getElem hj).trans (congrArg some eq),e⟩
  have up : Uses u a b := by
    rintro c ⟨s,mem,i,e⟩
    exact pal c ⟨s,List.mem_append.mpr (.inl mem),i,e⟩
  have down : Uses v a b := by
    rintro c ⟨s,mem,i,e⟩
    exact pal c ⟨s,List.mem_append.mpr (.inr
      (List.mem_cons.mpr (.inr (List.mem_reverse.mpr mem)))),i,e⟩
  refine ⟨pair h,?_⟩
  rcases lock (pair h) up down l r af bf ab with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨a,b,hx,hy,af,bf,ab⟩
  · exact ⟨b,a,hx,hy,bf,af,ab.symm⟩

theorem lockedAt (h : M.minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) (lo : 1 ≤ y) (hi : y+1 < w.length)
    (Y : Standard T y) :
    Locked (w.take y) (w.drop (y+1)).reverse := by
  have lt : y < w.length := by omega
  have eq : w[y] = space := by
    funext i
    cases e : w[y] i with
    | none => rfl
    | some c => exact False.elim ((K.sub _ (Y.1 i)).2 ⟨c,_,List.getElem?_eq_getElem lt,e⟩)
  have whole : join (w.take y) (w.drop (y+1)).reverse = w := by
    unfold join
    rw [List.reverse_reverse,←eq,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  refine locked (by rw [whole]; exact h) ?_ ?_ (by rw [whole]; exact many)
  · have lt' : y-1 < w.length := by omega
    refine ⟨w.take (y-1),w[y-1],?_,side K Y lt' (.inl (by omega))⟩
    rw [←List.take_succ_eq_append_getElem lt',show y-1+1=y by omega]
  · refine ⟨(w.drop (y+2)).reverse,w[y+1],?_,side K Y hi (.inr rfl)⟩
    rw [List.drop_eq_getElem_cons hi,List.reverse_cons]

theorem extendAt (h : M.minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) (lo : 1 ≤ y) (hi : y+1 < w.length)
    (Y : Standard T y) (k : Nat) :
    attained 18 2 (w.length + 3*k) (countWord w + 34*k) := by
  obtain ⟨p,a,b,l,r,af,bf,ab⟩ := lockedAt h many K lo hi Y
  obtain ⟨u,m,len,cost⟩ := extendPair p l r af bf ab k
  refine ⟨u,?_,m,?_⟩
  · rw [List.length_take_of_le (by omega),List.length_reverse,List.length_drop] at len
    omega
  · rw [divide K Y (by omega)]
    rw [countReverse] at cost
    exact cost

theorem extend (h : M.minimal w) (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (mid : TwoSmall.middle T w.length) :
    attained 18 2 (w.length + 6) (countWord w + 68) := by
  obtain ⟨j,lo,hi,Y⟩ := mid
  exact extendAt h many K (by omega) (by omega) Y 2

end Strip.CapRows
