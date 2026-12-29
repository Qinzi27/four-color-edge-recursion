import Strip.CapComb
import Strip.TwoSmall

/-!
# Reclosing both ends of a two-colour board

The proof uses the critical region only to read the three rows at the
cut. All subsequent exchanges use genuine full-row walks. In particular,
releases of retained pins can reuse the opposite reachable row, and
releases in the new end can reuse the row from the original piece.
-/

namespace Strip.CapRows
open Grid Prune CornerGrid TwoSmall

private theorem replace {u v : Word} {a b : C} (h : Pair u v)
    (l : Lock u a b) (r : Lock v b a) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) :
    CanClose u.length (countWord u) := by
  intro n
  obtain ⟨s,t,g,i,j,len,cost⟩ := comb n a b af bf ab
  refine ⟨join u t,?_,exchange h g l r i j,?_⟩
  · simp only [join,List.length_append,List.length_cons,List.length_reverse,len,strip]
    omega
  · have eq : join u t = (u ++ [space]) ++ t.reverse := by simp [join]
    rw [eq,Wide.count_append,Wide.count_append,countReverse,cost,
      show countWord [space] = 0 by decide +kernel]
    unfold add
    omega

private theorem both {u v : Word} {a b : C} (h : Pair u v)
    (l : Lock u a b) (r : Lock v b a) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) :
    CanClose u.length (countWord u) ∧ CanClose v.length (countWord v) :=
  ⟨replace h l r af bf ab, replace h.flip r l bf af ab.symm⟩

/-- A blank row whose neighbours have all sixteen interior pins suffices,
regardless of the height, its parity, or the membership of the rim cells. -/
theorem blank {u v : Word} (h : M.minimal (join u v)) (l : Inside u) (r : Inside v)
    (many : 2 < countWord (join u v)) :
    CanClose u.length (countWord u) ∧ CanClose v.length (countWord v) := by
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
  rcases lock (pair h) up down l r af bf ab with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact both (pair h) hx hy af bf ab
  · exact both (pair h) hx hy bf af ab.symm

variable {w : Word} {T : Sites} {y : Nat}

theorem side (K : Strip.Core.Critical w T) (Y : Standard T y)
    {j : Nat} (hj : j < w.length) (adj : j+1 = y ∨ y+1 = j) :
    ∀ i : Fin 18, 0 < i.val → i.val < 17 → w[j] i ≠ none := by
  intro i lo hi none
  have edge : Touch (y,i) (j,i) := by
    rcases adj with e|e
    · exact .inr (.inl ⟨e,rfl⟩)
    · exact .inl (.inl ⟨e,rfl⟩)
  have mem : (j,i) ∈ T := by
    apply Tight.closed K (Y.1 i) edge
    refine ⟨⟨_,List.getElem?_eq_getElem hj⟩,?_⟩
    rintro ⟨c,s,row,pin⟩
    have eq := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans row)
    subst s
    change w[j] i = some c at pin
    rw [none] at pin
    cases pin
  rcases adj with e|e
  · exact (Y.2 i lo hi).1 (by rw [show y-1=j by omega]; exact mem)
  · exact (Y.2 i lo hi).2 (by rw [e]; exact mem)

/-- One row on each side already gives a valid piece. -/
theorem standard (h : M.minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) (lo : 1 ≤ y) (hi : y+1 < w.length)
    (Y : Standard T y) :
    CanClose y (countWord (w.take y)) ∧
    CanClose (w.length-y-1) (countWord (w.drop (y+1))) := by
  have lt : y < w.length := by omega
  have eq : w[y] = space := by
    funext i
    cases e : w[y] i with
    | none => rfl
    | some c => exact False.elim ((K.sub _ (Y.1 i)).2 ⟨c,_,List.getElem?_eq_getElem lt,e⟩)
  let u := w.take y
  let v := (w.drop (y+1)).reverse
  have whole : join u v = w := by
    unfold join u v
    rw [List.reverse_reverse,←eq,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  have left : Inside u := by
    have lt' : y-1 < w.length := by omega
    refine ⟨w.take (y-1),w[y-1],?_,side K Y lt' (.inl (by omega))⟩
    rw [←List.take_succ_eq_append_getElem lt',show y-1+1=y by omega]
  have right : Inside v := by
    refine ⟨(w.drop (y+2)).reverse,w[y+1],?_,side K Y hi (.inr rfl)⟩
    rw [show v = (w.drop (y+1)).reverse from rfl,List.drop_eq_getElem_cons hi,
      List.reverse_cons]
  have out := blank (by rw [whole]; exact h) left right (by rw [whole]; exact many)
  have lu : u.length = y := List.length_take_of_le (by omega)
  have lv : v.length = w.length-y-1 := by
    simp only [v,List.length_reverse,List.length_drop]
    omega
  rw [lu,lv,show countWord v = countWord (w.drop (y+1)) from countReverse _] at out
  exact out

theorem reclose : TwoSmall.Reclose := by
  intro w T h _ _ many K y lo hi Y
  exact standard h many K (by omega) (by omega) Y

end Strip.CapRows
