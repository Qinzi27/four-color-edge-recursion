import Strip.ShortReturn

/-!
# A protected neutral loop and a quadratic bound on the transient

Remove later returns modulo the length of the protected loop. They
leave both marks intact. Reduce to a short representative and then
add arbitrary copies of the protected loop to it.
-/
namespace Strip.Neutral
open Grid Anchors ShortReturn

variable {j d m i k : Nat} {w : Board}

/-- Both endpoints are retained when duplicating the loop. -/
structure Loop (j : Nat) (w : Board) (d : Nat) : Prop where
  good : Good j w
  pos : 0 < d
  even : d%2 = 0
  ends : ∃ i k c, 25 < i ∧ k = i+d ∧ k ≤ span ∧ k ≤ w.length ∧
    At j w i c ∧ At j w k c ∧ mass j (w.take i) = mass j (w.take k)

theorem first (pal : j=2 ∨ j=3) (h : Good j w) (long : span ≤ w.length) :
    ∃ d, Loop j w d := by
  have pre : w.take span = w.take (w.take span).length := by
    rw [List.length_take_of_le long]
  have high := rich pal h long
  obtain ⟨i,k,c,li,ik,uk,kw,_,par,x,y,cost⟩ := findPair pal h (s := 25) (by decide)
    (d := 1) (by decide) pre (by rw [Nat.one_mul]; exact high)
  rw [List.length_take_of_le long] at uk
  exact ⟨k-i,h,by omega,by omega,i,k,c,li,by omega,uk,kw,x,y,cost⟩

theorem Loop.small (a : Loop j w d) : d ≤ span := by
  obtain ⟨_,_,_,_,_,_,_⟩ := a.ends
  omega

/-- One neutral insertion retains its original pair of marked cuts. -/
theorem insert (a : Loop j w d) :
    ∃ v, Loop j v d ∧ v.length = w.length+d ∧ mass j v = mass j w := by
  obtain ⟨i,k,c,li,eq,le,kw,x,y,cost⟩ := a.ends
  have pos := a.pos
  have odd := a.good.2.1
  have even := a.even
  let v := splice w k i
  have len : v.length = w.length+d := by
    have l := changeLen kw (show i ≤ w.length by omega)
    unfold v
    omega
  have same : mass j v = mass j w := by unfold v; rw [changeMass,cost]; omega
  have ok : Good j v :=
    ⟨Exchange.hybrid y x (by simp),by omega,by rw [same]; exact a.good.2.2⟩
  refine ⟨v,⟨ok,pos,even,i,k,c,li,eq,le,by omega,?_,?_,?_⟩,len,same⟩
  · exact preserve y x kw (by omega) (fun _ => rfl) x
  · exact preserve y x kw (Nat.le_refl _) (fun _ => rfl) y
  · rw [show v = splice w k i from rfl,Anchors.take (by omega : i ≤ k) kw,
        Anchors.take (Nat.le_refl k) kw,cost]

theorem pump (a : Loop j w d) (q : Nat) :
    ∃ v, Loop j v d ∧ v.length = w.length+d*q ∧ mass j v = mass j w := by
  induction q with
  | zero => exact ⟨w,a,by simp,rfl⟩
  | succ q ih =>
    obtain ⟨u,b,l,e⟩ := ih
    obtain ⟨v,c,t,f⟩ := insert b
    exact ⟨v,c,by rw [Nat.mul_succ]; omega,f.trans e⟩

/-- The modulus used for the second deletion is d, not the common
multiple of every short length. -/
def bound (d : Nat) := 21*(d*size+span)+57
def start := bound span

theorem smaller (pal : j=2 ∨ j=3) (a : Loop j w d) (long : bound d ≤ w.length) :
    ∃ v, Loop j v d ∧ v.length < w.length ∧ v.length%d = w.length%d ∧
      mass j v = mass j w := by
  obtain ⟨p,q,c,lp,eq,le,qw,x,y,cost⟩ := a.ends
  have high : 11*w.length + 7*(d*size+span) < countWord w := by
    have t := a.good.2.2
    unfold bound at long
    unfold mass Upper.score at t
    split at t <;> omega
  obtain ⟨i,k,e,li,ik,_,kw,rem,par,b,f,same⟩ :=
    findPair pal a.good (s := span) (by unfold span; omega) a.pos
      (u := w) (List.take_length.symm) high
  have iw : i ≤ w.length := by omega
  have pos := a.pos
  let v := splice w i k
  have len : v.length + k = w.length + i := changeLen iw kw
  have massEq : mass j v = mass j w := by unfold v; rw [changeMass,same]; omega
  have odd := a.good.2.1
  have ok : Good j v :=
    ⟨Exchange.hybrid b f (by simp),by omega,by rw [massEq]; exact a.good.2.2⟩
  refine ⟨v,⟨ok,pos,a.even,p,q,c,lp,eq,le,by omega,?_,?_,?_⟩,by omega,?_,massEq⟩
  · exact preserve b f iw (by omega) (by intro; omega) x
  · exact preserve b f iw (by omega) (by intro; omega) y
  · unfold v
    rw [Anchors.take (by omega : p ≤ i) iw,Anchors.take (by omega : q ≤ i) iw,cost]
  · have div : d ∣ k-i := by
      have h := Nat.mod_add_div i d
      have g := Nat.mod_add_div k d
      have a1 : d ∣ d*(k/d) := Nat.dvd_mul_right _ _
      have a2 : d ∣ d*(i/d) := Nat.dvd_mul_right _ _
      rw [show k-i = d*(k/d)-d*(i/d) by omega]
      exact Nat.dvd_sub a1 a2
    obtain ⟨z,hz⟩ := div
    have l : w.length = v.length + d*z := by omega
    rw [l,Nat.add_mul_mod_self_left]

/-- Any sufficiently high target in the same class can realise this
score, even when the target is strictly shorter than the input. -/
theorem reach (pal : j=2 ∨ j=3) (a : Loop j w d) (target : bound d ≤ m)
    (rem : w.length%d = m%d) :
    ∃ v, Loop j v d ∧ v.length = m ∧ mass j v = mass j w := by
  generalize len : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hi : bound d ≤ w.length
    · obtain ⟨u,b,lt,same,cost⟩ := smaller pal a hi
      obtain ⟨v,c,l,h⟩ := ih u.length (by omega) b (same.trans rem) rfl
      exact ⟨v,c,l,h.trans cost⟩
    have h := Nat.mod_add_div m d
    have g := Nat.mod_add_div w.length d
    obtain ⟨v,b,t,e⟩ := pump a (m/d - w.length/d)
    rw [Nat.mul_sub] at t
    exact ⟨v,b,by omega,e⟩

/-- Reduce an accepting board while retaining the same loop length
and its score. This is the finite part of the representation. -/
theorem seed (pal : j=2 ∨ j=3) (a : Loop j w d) :
    ∃ v, Loop j v d ∧ v.length < bound d ∧ v.length%d = w.length%d ∧
      mass j v = mass j w := by
  generalize len : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst n
    by_cases hi : bound d ≤ w.length
    · obtain ⟨u,b,lt,same,cost⟩ := smaller pal a hi
      obtain ⟨v,c,l,r,h⟩ := ih u.length lt b rfl
      exact ⟨v,c,l,r.trans same,h.trans cost⟩
    exact ⟨w,a,by omega,rfl,rfl⟩

end Strip.Neutral
