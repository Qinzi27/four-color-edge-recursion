import Strip.ChainSurface

/-!
# Reassembling a grid after a change of length

Only the interval strictly between the two fixed rows is rewritten.
Outside the interval the row map is injective and preserves every edge.
At the two cuts, centre edges use the transferred chains. Flank edges
use the actual exterior colour and the unchanged ordered endpoint pair.
-/
namespace Strip.ChainGrid

open Grid Prune TurnRow ChainPanel BandRelease
set_option maxHeartbeats 3200000

variable {X Y : Panel} {n m : Nat} {α : Fin 4} {p : Phase}
  {u s : Board} {K : Mask} {g : Paint}

def away (a m : Nat) (x : Cell 18) : Prop :=
  x.1 < a ∨ a+m < x.1

def back (a n m : Nat) (x : Cell 18) : Cell 18 :=
  (if x.1 < a then x.1 else x.1 - m + n, x.2)

theorem inverse {a : Nat} {x : Cell 18} (out : away a m x) :
    back a m n (back a n m x) = x := by
  unfold away at out
  apply Prod.ext
  · simp only [back]
    split <;> first | omega | split <;> omega
  · rfl

theorem retrieve {x : Cell 18} {d : Fin 4} (out : away u.length m x)
    (pin : Placed (u ++ rows Y m ++ s) x d) :
    Placed (u ++ rows X n ++ s) (back u.length n m x) d := by
  obtain ⟨r,e,b⟩ := pin
  refine ⟨r,?_,b⟩
  rcases out with h|h
  · simp only [back,if_pos h,List.append_assoc,List.getElem?_append_left h] at e ⊢
    exact e
  · simp only [back,if_neg (show ¬ x.1 < u.length by omega)]
    rw [List.getElem?_append_right (by simp only [List.length_append,length]; omega)] at e
    rw [List.getElem?_append_right (by simp only [List.length_append,length]; omega)]
    simp only [List.length_append,length] at e ⊢
    rw [show x.1-m+n-(u.length+(n+1)) = x.1-(u.length+(m+1)) by omega,e]

def fill (a n m : Nat) (Y : Panel) (g : Paint) (f : Pos → Nat → Fin 4)
    (x : Cell 18) : Fin 4 :=
  if x.1 < a ∨ a+m < x.1 then g (back a n m x) else
    let t := x.1-a
    put (fun i => (Y t i).1) (fun i => f i t) (fun i => (Y t i).2) x.2

private theorem region {x : Cell 18} {a : Nat} (e : ¬ away a m x) :
    ∃ t, t ≤ m ∧ x.1 = a+t := by
  unfold away at e
  exact ⟨x.1-a,by omega,by omega⟩

/-- The same construction transfers full or partial colourings without
any assumption on the pin values in the retained rows. -/
theorem splice (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (hi : 0 < u.length) (lo : 0 < s.length) (long : 0 < n)
    (h : Surface u s X n K g) : ∃ z, Surface u s Y m K z ∧
      ∀ x, away u.length m x → z x = g (back u.length n m x) := by
  obtain ⟨f,paths⟩ := paths old new eq h hi lo
  let z := fill u.length n m Y g f
  have stay (x : Cell 18) (e : away u.length m x) : z x = g (back u.length n m x) :=
    if_pos e
  have putAt (t : Nat) (le : t ≤ m) (j : Fin 18) : z (u.length+t,j) =
      put (fun i => (Y t i).1) (fun i => f i t) (fun i => (Y t i).2) j := by
    simp only [z,fill,if_neg (show ¬(u.length+t < u.length ∨ u.length+m < u.length+t)
      by omega),Nat.add_sub_cancel_left]
  have l (t : Nat) (le : t ≤ m) (i : Pos) : z (u.length+t,L i) = (Y t i).1 := by
    rw [putAt t le,putL]
  have r (t : Nat) (le : t ≤ m) (i : Pos) : z (u.length+t,R i) = (Y t i).2 := by
    rw [putAt t le,putR]
  have c (t : Nat) (le : t ≤ m) (i : Pos) : z (u.length+t,C i) = f i t := by
    rw [putAt t le,putC]
  have before (t : Nat) (out : t < u.length ∨ u.length+m < t) (j : Fin 18)
      (real : Here (u ++ rows Y m ++ s) (t,j)) :
      Here (u ++ rows X n ++ s) (back u.length n m (t,j)) := by
    simp only [here,List.length_append,length,back] at real ⊢
    split <;> omega
  have enabled (t : Nat) (out : t < u.length ∨ u.length+m < t) (j : Fin 18) :
      Live K u.length n (back u.length n m (t,j)) := by
    apply liveAway
    simp only
    split <;> omega
  have outside (t w : Nat) (j b : Fin 18) (a : Here (u ++ rows Y m ++ s) (t,j))
      (d : Here (u ++ rows Y m ++ s) (w,b)) (out : away u.length m (t,j))
      (out' : away u.length m (w,b)) (adj : Forward (t,j) (w,b)) : z (t,j) ≠ z (w,b) := by
    rw [stay _ out,stay _ out']
    apply h.edge _ _ (before _ out _ a) (before _ out' _ d)
      (enabled _ out _) (enabled _ out' _)
    left
    simp only [Forward,back,away] at adj out out' ⊢
    split <;> split <;> omega
  have horizontal (t : Nat) (le : t ≤ m) (j b : Fin 18) (adj : j.val+1=b.val)
      (v : Live K u.length m (u.length+t,j)) (w : Live K u.length m (u.length+t,b)) :
      z (u.length+t,j) ≠ z (u.length+t,b) := by
    obtain ⟨i,e|e|e⟩ := cols j <;> subst j
    · have e : b = C i := Fin.ext adj.symm
      subst b
      rw [l t le,c t le]
      exact Ne.symm ((paths i (w t le i rfl)).2 t le).1
    · have e : b = R i := Fin.ext adj.symm
      subst b
      rw [c t le,r t le]
      exact ((paths i (v t le i rfl)).2 t le).2
    · let k : Pos := ⟨i.val+1,by simp only [R,ColourRun.triple] at adj; omega⟩
      have e : b = L k := Fin.ext (by
        simp only [L,k,ColourRun.triple]; simp only [R,ColourRun.triple] at adj; omega)
      rw [e,r t le,l t le]
      exact new.across t le i k rfl
  have vertical (t : Nat) (lt : t < m) (j : Fin 18)
      (v : Live K u.length m (u.length+t,j)) :
      z (u.length+t,j) ≠ z (u.length+(t+1),j) := by
    obtain ⟨i,e|e|e⟩ := cols j <;> subst j
    · rw [l t (by omega),l (t+1) lt]
      exact (new.along t lt i).1
    · rw [c t (by omega),c (t+1) lt]
      exact (paths i (v t (by omega) i rfl)).1.2.2 t lt
    · rw [r t (by omega),r (t+1) lt]
      exact (new.along t lt i).2
  have top (j : Fin 18) (v : Live K u.length m (u.length,j)) :
      z (u.length-1,j) ≠ z (u.length,j) := by
    have before' : z (u.length-1,j) = g (u.length-1,j) := by
      rw [stay _ (.inl (by simp only; omega))]
      simp only [back,if_pos (show u.length-1 < u.length by omega)]
    have prior (k : Live K u.length n (u.length,j)) :
        g (u.length-1,j) ≠ g (u.length,j) :=
      h.edge _ _ (here.mpr (by simp only [List.length_append,length]; omega))
        ⟨_,loc u s X (show 0 ≤ n by omega)⟩ (liveAway (.inl (by omega))) k
        (.inl (.inl ⟨by simp only; omega,rfl⟩))
    rw [before']
    change g (u.length-1,j) ≠ z (u.length+0,j)
    obtain ⟨i,e|e|e⟩ := cols j <;> subst j
    · rw [l 0 (by omega),←eq.first,←(h.flank 0 (by omega) i).1]
      exact prior (liveL _ _ _ _ _)
    · rw [c 0 (by omega)]
      exact (paths i (v 0 (by omega) i rfl)).1.1
    · rw [r 0 (by omega),←eq.first,←(h.flank 0 (by omega) i).2]
      exact prior (liveR _ _ _ _ _)
  have bottom (j : Fin 18) (v : Live K u.length m (u.length+m,j)) :
      z (u.length+m,j) ≠ z (u.length+m+1,j) := by
    have after : z (u.length+m+1,j) = g (u.length+n+1,j) := by
      rw [stay _ (.inr (by simp only; omega))]
      simp only [back,if_neg (show ¬u.length+m+1 < u.length by omega),
        show u.length+m+1-m+n = u.length+n+1 by omega]
    have prior (k : Live K u.length n (u.length+n,j)) :
        g (u.length+n,j) ≠ g (u.length+n+1,j) :=
      h.edge _ _ ⟨_,loc u s X (Nat.le_refl n)⟩
        (here.mpr (by simp only [List.length_append,length]; omega)) k
        (liveAway (.inr (by omega))) (.inl (.inl ⟨rfl,rfl⟩))
    rw [after]
    obtain ⟨i,e|e|e⟩ := cols j <;> subst j
    · rw [l m (by omega),←eq.last,←(h.flank n (by omega) i).1]
      exact prior (liveL _ _ _ _ _)
    · rw [c m (by omega)]
      exact (paths i (v m (by omega) i rfl)).1.2.1
    · rw [r m (by omega),←eq.last,←(h.flank n (by omega) i).2]
      exact prior (liveR _ _ _ _ _)
  have fw (x y : Cell 18) (a : Here (u ++ rows Y m ++ s) x)
      (b : Here (u ++ rows Y m ++ s) y)
      (v : Live K u.length m x) (w : Live K u.length m y)
      (adj : Forward x y) : z x ≠ z y := by
    obtain ⟨t,i⟩ := x
    obtain ⟨d,j⟩ := y
    by_cases out : away u.length m (t,i)
    · by_cases out' : away u.length m (d,j)
      · exact outside _ _ _ _ a b out out' adj
      simp only [away,Forward] at adj out out'
      obtain ⟨rfl,rfl⟩ := adj.resolve_right (by omega)
      have e : t = u.length-1 := by omega
      rw [show t+1 = u.length by omega] at w ⊢
      rw [e]
      exact top i w
    obtain ⟨d',le,rfl⟩ := region out
    simp only [Forward] at adj
    rcases adj with ⟨rfl,rfl⟩|⟨rfl,next⟩
    · by_cases last : d' = m
      · subst d'; exact bottom i v
      · exact vertical d' (by omega) i v
    · exact horizontal d' le i j next v w
  refine ⟨z,⟨fun t le i => ⟨l t le i,r t le i⟩,?_,?_⟩,stay⟩
  · rintro ⟨t,j⟩ real rim
    by_cases out : away u.length m (t,j)
    · rw [stay _ out]
      apply h.border _ (before _ out _ real)
      simp only [away,Border,back,List.length_append,length] at out rim ⊢
      split <;> omega
    obtain ⟨d,le,e⟩ := region out
    change t = _ at e
    subst t
    simp only [Border,List.length_append,length] at rim
    obtain ⟨i,e|e|e⟩ := cols j <;> subst j
    · rw [l d le]
      exact (side old new eq long h d le i (by simp only [L,ColourRun.triple] at rim; omega)).1
    · simp only [C,ColourRun.triple] at rim
      omega
    · rw [r d le]
      exact (side old new eq long h d le i (by simp only [R,ColourRun.triple] at rim; omega)).2
  · intro x y a b v w adj
    exact adj.elim (fw x y a b v w) (fun z => Ne.symm (fw y x b a w v z))

end Strip.ChainGrid
