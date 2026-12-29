import Strip.HalfPaid

/-! # Two payments exclude a jump of more than 68 -/
namespace Strip.HalfEnd
open Grid CornerGrid CapRows CapGap TwoSmall PinCuts ThinEnd
set_option maxHeartbeats 3000000

variable {m c h : Nat} {w : Word} {T : Sites}

private theorem suffixPaid (F : Frame m c) (B : Better w m T) (Y : Standard T h)
    (lo : 2 ≤ h) (hi : h+3 ≤ w.length) (remd : h%3=c%3) :
    Paid m (w.length-h-1) (countWord (w.drop (h+1))) := by
  obtain ⟨pair,a,b,l,r,_,_,_⟩ := lockedAt B.real B.many B.core (by omega) (by omega) Y
  have cut := (iffCut B.core (by omega) (by omega)).mp Y
  have real : M.minimal w.reverse := by
    have whole : join (w.take h) (w.drop (h+1)).reverse = w := by
      obtain ⟨_,_,e,_⟩ := cut
      rw [join,List.reverse_reverse,←e,←List.drop_eq_getElem_cons (by omega : h < w.length),
        List.take_append_drop]
    have rev := congrArg List.reverse whole
    rw [show (join (w.take h) (w.drop (h+1)).reverse).reverse =
        join (w.drop (h+1)).reverse (w.take h) by simp [join]] at rev
    rw [←rev]
    exact pair.flip.minimal r.palette l.palette.flip
  have len := B.length
  have size := F.size
  have many := B.many
  have better := B.large
  have rev := countReverse w
  have rlen : w.reverse.length = w.length := List.length_reverse
  obtain ⟨T',K'⟩ := Strip.Core.extract real (by omega)
  have Br : Better w.reverse m T' := ⟨by omega,real,by omega,K',by omega⟩
  have rr : Cut w.reverse (w.length-h-1) := by
    rw [reverseCut (by omega) (by omega),show w.length-(w.length-h-1)-1=h by omega]
    exact cut
  have Z := (iffCut K' (by omega) (by omega)).mpr rr
  have q := prefixPaid F Br Z (by omega) (by omega) (by omega)
  rw [List.take_reverse,show w.length-(w.length-h-1)=h+1 by omega,countReverse] at q
  exact q

private theorem regular (F : Frame m c) (B : Better w m T) :
    ∃ h, 2 ≤ h ∧ h+3 ≤ w.length ∧ Standard T h ∧ h%3=c%3 := by
  have high := F.high
  have len := B.length
  have odd := F.odd
  have tight := F.tight
  have large := B.large
  have apart : ¬(Standard T 4 ∧ Standard T (w.length-5)) := by
    rintro ⟨a,b⟩
    obtain ⟨p,hit,le⟩ := CapDouble.trim B.real B.many B.core (by omega) a b
    rw [show w.length-6=m by omega] at hit
    have := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _ hit
    omega
  apply Classical.byContradiction
  intro none
  classical
  let i := if Standard T 4 then 5 else 2
  have ix : (i=5 ∧ ¬ Standard T (w.length-5)) ∨ (i=2 ∧ ¬ Standard T 4) := by
    unfold i
    by_cases q : Standard T 4
    · exact Or.inl ⟨by simp [q],fun e => apart ⟨q,e⟩⟩
    exact Or.inr ⟨by simp [q],q⟩
  have cost := PackRows.shortSegment w T B.real (by omega) (by omega) B.many B.core
    (a:=i) (n:=w.length-7) (by omega) (by omega) (by
      intro y lo hi Y
      rcases exclude F B Y (by omega) (by omega) with e|e|e
      · subst y
        rcases ix with q|q
        · omega
        exact q.2 Y
      · subst y
        rcases ix with q|q
        · exact q.2 Y
        omega
      · exact none ⟨y,by omega,by omega,Y,e⟩)
  omega

theorem down (F : Frame m c) : optimum 18 2 (m+6) ≤ optimum 18 2 m + 68 := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨w,len,real,count⟩ := (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).1
  obtain ⟨T,K⟩ := Strip.Core.extract real (by omega)
  have B : Better w m T := ⟨len,real,by omega,K,by omega⟩
  obtain ⟨h,lo,hi,Y,r⟩ := regular F B
  have p := prefixPaid F B Y lo hi r
  have q := suffixPaid F B Y lo hi r
  have split := divide K Y (by omega)
  unfold Paid at p q
  omega

theorem down37 : optimum 18 2 43 ≤ optimum 18 2 37 + 68 := by
  have x := (Lower.all18 37 (by decide) (by decide)).1
  change 410 ≤ optimum 18 2 37 at x
  exact down (c:=21) ⟨by decide,by decide,by decide,by decide,by omega⟩

theorem down65 : optimum 18 2 71 ≤ optimum 18 2 65 + 68 := by
  have x := (Lower.all18 65 (by decide) (by decide)).1
  change 718 ≤ optimum 18 2 65 at x
  exact down (c:=35) ⟨by decide,by decide,by decide,by decide,by omega⟩

end Strip.HalfEnd
