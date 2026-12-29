import Strip.Cap25

/-!
# Reusable end pieces and a short interval between two cuts

A piece of height h and weight p has deficit 34h + 20 − 3p.
Two such deficits add to the deficit 34m + 6 − 3P of a board joined
at one standard row. The one-row comb end has zero deficit. Replace
the entire prefix ending at an earlier cut by this one-row end. At a
later cut the resulting prefix is again a usable piece, of length
exactly the distance between cuts plus one. Its deficit is no larger
than the original board's, since both discarded ends have nonnegative
deficit. All exchanges use the release witnesses of the original pair.
-/
namespace Strip.CapGap
open Grid CornerGrid CapRows TwoSmall CapDouble

def Piece (h p : Nat) : Prop :=
  ∃ u v : Word, Locked u v ∧ u.length = h ∧ countWord u = p

variable {h k p q : Nat} {w : Board} {T : Sites}

theorem splice (a : Piece h p) (b : Piece k q) (n : Nat) :
    attained 18 2 (h+1+k+3*n) (p+q+34*n) := by
  obtain ⟨u,v,⟨f,x,y,l,r,fx,fy,xy⟩,rfl,rfl⟩ := a
  obtain ⟨s,t,⟨g,i,j,d,e,fi,fj,ij⟩,rfl,rfl⟩ := b
  obtain ⟨z,ok,len,num⟩ := extendEnds f l r fx fy xy g.flip e d fj fi ij.symm n
  exact ⟨z,len,ok,num⟩

theorem single : Piece 1 18 := by
  obtain ⟨s,t,g,l,r,len,cost⟩ := comb 0 0 2 (by decide) (by decide) (by decide)
  exact ⟨t,s,⟨g.flip,2,0,r,l,by decide,by decide,by decide⟩,len,cost⟩

theorem double : Piece 2 18 := by
  obtain ⟨s,t,⟨g,i,j,l,r,fi,fj,ij⟩,len,cost⟩ := Cap25.two
  exact ⟨t,s,⟨g.flip,j,i,r,l,fj,fi,ij.symm⟩,len,cost⟩

/-- Closing against the one-row end and choosing the correct parity
lets the unconditional odd-height estimate apply to every piece. -/
theorem floor (a : Piece h p) : 3*p ≤ 34*h + 20 := by
  let k := if h%2=1 then 2 else 3
  have sz : 7 ≤ h+1+1+3*k := by unfold k; split <;> omega
  have odd : (h+1+1+3*k)%2=1 := by unfold k; split <;> omega
  have cap := Eighteen.ceiling _ sz odd
  have le := (optimum_spec 18 2 _ (by decide) (by decide) (by omega : 0 < h+1+1+3*k)).2 _
    (splice a single k)
  omega

theorem ends (real : (rect 18 2).minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) {y : Nat} (lo : 1 ≤ y) (hi : y+1 < w.length)
    (Y : Standard T y) :
    Piece y (countWord (w.take y)) ∧
    Piece (w.length-y-1) (countWord (w.drop (y+1))) := by
  obtain ⟨g,i,j,l,r,fi,fj,ij⟩ := lockedAt real many K lo hi Y
  refine ⟨⟨_,_,⟨g,i,j,l,r,fi,fj,ij⟩,List.length_take_of_le (by omega),rfl⟩,
          ⟨_,_,⟨g.flip,j,i,r,l,fj,fi,ij.symm⟩,?_,countReverse _⟩⟩
  rw [List.length_reverse,List.length_drop]; omega

private theorem replace {u v m : Word} (h : Locked u (join v m))
    (right : Inside v) (endM : Inside m) :
    Piece (m.length+2) (countWord m+18) := by
  obtain ⟨pair0,a,b,l,r,af,bf,ab⟩ := h
  obtain ⟨s,c,g,ls,rc,len,cost⟩ := comb 0 b a bf af ab.symm
  have small := exchange pair0.flip g r l ls rc
  have first : M.minimal (join (join c m.reverse) v) := by
    rw [← regroup]
    exact (pair small).flip.minimal rc.palette.flip r.palette
  have many : 2 < countWord (join (join c m.reverse) v) := by
    rw [combined,combined]; omega
  refine ⟨_,_,locked first (keep c endM) right many,?_,?_⟩
  · simp [join,len]; omega
  · rw [combined,countReverse]; omega

/-- Turn a short interval in the interior into a genuine end that
can in particular be spliced to a second copy of itself. -/
theorem factor (real : (rect 18 2).minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) {y z : Nat} (Y : Standard T y) (Z : Standard T z)
    (lo : 1 ≤ y) (gap : y+1 < z) (hi : z+1 < w.length) :
    ∃ p, Piece (z-y+1) p ∧ countWord (w.take z) + 18 = countWord (w.take y) + p := by
  let m := (w.take z).drop (y+1)
  let v := (w.drop (z+1)).reverse
  have shape : (w.drop (y+1)).reverse = join v m := CapDouble.suffix K Z gap (by omega)
  have upper := lockedAt real many K lo (by omega) Y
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
  have cap := replace upper last endM
  have sz : m.length + 2 = z-y+1 := by
    unfold m; rw [List.length_drop,List.length_take_of_le (by omega)]; omega
  rw [sz] at cap
  refine ⟨_,cap,?_⟩
  have sum := divide K Z (by omega)
  have sum2 := divide K Y (by omega)
  rw [← countReverse (w.drop (y+1)),shape,combined] at sum2
  unfold v at sum2
  rw [countReverse] at sum2
  omega

theorem interval (real : (rect 18 2).minimal w) (many : 2 < countWord w)
    (K : Strip.Core.Critical w T) {y z : Nat} (Y : Standard T y) (Z : Standard T z)
    (lo : 1 ≤ y) (gap : y+1 < z) (hi : z+1 < w.length) :
    ∃ p, Piece (z-y+1) p ∧ 34*(z-y+1)+20+3*countWord w ≤ 34*w.length+6+3*p := by
  obtain ⟨p,P,eq⟩ := factor real many K Y Z lo gap hi
  have left := floor (ends real many K lo (by omega) Y).1
  have right := floor (ends real many K (by omega) hi Z).2
  have same := divide K Z (by omega)
  exact ⟨p,P,by omega⟩

end Strip.CapGap
