import Strip.CapShorten

/-!
# Trimming the two exceptional four-row pieces

The tests at smaller odd heights cannot close the longer piece of a
single four-row cut. With four-row pieces at both ends, replace each
by a one-row end. The intervening word has arbitrary length.
-/
namespace Strip.CapDouble
open Grid Prune CornerGrid CapRows TwoSmall

private theorem regroup (u v m : Word) :
    join u (join v m) = join (join u m.reverse) v := by
  simp [join]

private theorem combined (u v : Word) : countWord (join u v) = countWord u + countWord v := by
  rw [show join u v = (u ++ [space]) ++ v.reverse by simp [join],
    Wide.count_append,Wide.count_append,countReverse,
    show countWord [space] = 0 by decide +kernel,Nat.add_zero]

private theorem keep (u : Word) {m : Word} (h : Inside m) : Inside (join u m.reverse) := by
  obtain ⟨s,p,rfl,r⟩ := h
  exact ⟨u ++ space :: s,p,by simp [join],r⟩

private theorem swapEnds {u v m : Word} (h : Locked u (join v m))
    (right : Inside v) (endM : Inside m) :
    attained 18 2 (m.length+4) (countWord m+36) := by
  obtain ⟨pair0,a,b,l,r,af,bf,ab⟩ := h
  obtain ⟨s,c,g,ls,rc,len,cost⟩ := comb 0 b a bf af ab.symm
  have small := exchange pair0.flip g r l ls rc
  have first : M.minimal (join (join c m.reverse) v) := by
    rw [← regroup]
    exact (pair small).flip.minimal rc.palette.flip r.palette
  have many : 2 < countWord (join (join c m.reverse) v) := by
    rw [combined,combined]; omega
  have cap := (blank first (keep c endM) right many).1 0
  rw [strip,TwoSmall.add,combined,countReverse] at cap
  have size : (join c m.reverse).length = m.length+2 := by
    simp [join,len]; omega
  rw [size,cost] at cap
  rwa [show m.length+2+3*0+2=m.length+4 by omega,
    show 34*0+18+countWord m+34*0+18=countWord m+36 by omega] at cap

private theorem four {p : Nat} (cap : CanClose 4 p) : p ≤ 52 := by
  have ok := (optimum_spec 18 2 27 (by decide) (by decide) (by decide)).2 _ (cap 7)
  have bound := Eighteen.ceiling 27 (by decide) (by decide)
  unfold TwoSmall.add at ok
  omega

private theorem suffix {w : Word} {T : Sites} {y z : Nat}
    (K : Strip.Core.Critical w T) (Z : Standard T z) (gap : y+1 < z) (hi : z < w.length) :
    (w.drop (y+1)).reverse =
      join (w.drop (z+1)).reverse ((w.take z).drop (y+1)) := by
  have clear : w[z] = space := by
    funext i
    cases e : w[z] i with
    | none => rfl
    | some c => exact False.elim ((K.sub _ (Z.1 i)).2 ⟨c,_,List.getElem?_eq_getElem hi,e⟩)
  have eq : w.drop (y+1) = (w.take z).drop (y+1) ++ space :: w.drop (z+1) := by
    have part := congrArg (List.drop (y+1)) (List.take_append_drop z w)
    rw [List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega),
      List.drop_eq_getElem_cons hi,clear] at part
    exact part.symm
  rw [eq,List.reverse_append,List.reverse_cons]
  simp [join]

/-- Four rows at each end allow a joint reduction by six. -/
theorem trim {w : Word} {T : Sites} (h : M.minimal w)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (big : 31 ≤ w.length) (Y : Standard T 4) (Z : Standard T (w.length-5)) :
    ∃ p, attained 18 2 (w.length-6) p ∧ countWord w ≤ p+68 := by
  let y := 4
  let z := w.length-5
  have lo : 1 ≤ y := by decide
  have hi : z+1 < w.length := by unfold z; omega
  have gap : y+1 < z := by unfold y z; omega
  let m := (w.take z).drop (y+1)
  let v := (w.drop (z+1)).reverse
  have shape : (w.drop (y+1)).reverse = join v m := suffix K Z (by omega) (by omega)
  have upper := lockedAt h many K lo (by omega) Y
  rw [shape] at upper
  have last : Inside v := by
    refine ⟨(w.drop (z+2)).reverse,w[z+1],?_,side K Z hi (.inr rfl)⟩
    unfold v
    rw [List.drop_eq_getElem_cons hi,List.reverse_cons]
  have endM : Inside m := by
    have prev : z-1 < w.length := by omega
    refine ⟨(w.take (z-1)).drop (y+1),w[z-1],?_,side K Z prev (.inl (by omega))⟩
    have eq := List.take_succ_eq_append_getElem prev
    rw [show z-1+1=z by omega] at eq
    unfold m
    rw [eq,List.drop_append_of_le_length (by rw [List.length_take_of_le (by omega)]; omega)]
  have cap := swapEnds upper last endM
  have size : m.length + 4 = w.length-6 := by
    unfold m
    rw [List.length_drop,List.length_take_of_le (by omega)]
    unfold y z
    omega
  rw [size] at cap
  refine ⟨_,cap,?_⟩
  have left := four (standard h many K (by decide : 1 ≤ 4) (by omega) Y).1
  have right := (standard h many K (by omega) (by omega) Z).2
  have eq : w.length - (w.length-5) - 1 = 4 := by omega
  rw [eq] at right
  have low := four right
  rw [divide K Y (by omega),←countReverse (w.drop (4+1)),shape,combined]
  unfold v
  rw [countReverse]
  unfold z
  omega

end Strip.CapDouble
