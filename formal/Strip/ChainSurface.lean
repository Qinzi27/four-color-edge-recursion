import Strip.ChainPanel
import Strip.BandRelease

/-!
# Reading the six centre paths from a real colouring

The two retained rows may contain released pins. Each centre path must
therefore use the *actual* colours in those rows. A predicate K specifies
the paths on which the colouring has to be proper. Taking K to be true
treats ordinary and exterior-release colourings. Removing one group from
K also gives the partial colouring needed for internal releases.
-/
namespace Strip.ChainGrid

open Grid Prune TurnRow ChainPanel BandRelease
set_option maxHeartbeats 2000000
abbrev Paint := Cell 18 → Fin 4
abbrev Mask := Pos → Prop

variable {X Y : Panel} {n m : Nat} {α : Fin 4} {p : Phase}
  {u s : Board} {K : Mask} {g : Paint}

def Live (K : Mask) (a n : Nat) (x : Cell 18) : Prop :=
  ∀ t, t ≤ n → ∀ i, x = (a+t,C i) → K i

theorem liveAway {a t n : Nat} {i : Fin 18} (h : t < a ∨ a+n < t) :
    Live K a n (t,i) := by
  intro r le j e
  simp only [Prod.mk.injEq] at e
  omega

theorem liveL (K : Mask) (a n t : Nat) (i : Pos) : Live K a n (t,L i) := by
  intro r le j e
  simp only [Prod.mk.injEq,Fin.ext_iff,L,C,ColourRun.triple] at e
  omega

theorem liveR (K : Mask) (a n t : Nat) (i : Pos) : Live K a n (t,R i) := by
  intro r le j e
  simp only [Prod.mk.injEq,Fin.ext_iff,R,C,ColourRun.triple] at e
  omega

theorem liveC (a n t : Nat) (i : Pos) (k : K i) : Live K a n (t,C i) := by
  intro r le j e
  have eq : i = j := by
    simp only [Prod.mk.injEq,Fin.ext_iff,C,ColourRun.triple] at e
    exact Fin.ext (by omega)
  exact eq ▸ k

theorem full (a n : Nat) (q : Cell 18) : Live (fun _ => True) a n q :=
  fun _ _ _ _ => trivial

theorem skip (a n : Nat) (q : Cell 18) (i : Pos) :
    Live (fun j => j ≠ i) a n q ↔ ¬ Line (C i) a (a+n) q := by
  constructor
  · intro live line
    obtain ⟨lo,hi,c⟩ := line
    exact live (q.1-a) (by omega) i (Prod.ext (by simp only; omega) c) rfl
  · intro miss t le j eq same
    subst j
    rw [eq] at miss
    exact miss ⟨by simp,by simp only; omega,rfl⟩

theorem here {w : Board} {q : Cell 18} : Here w q ↔ q.1 < w.length := by
  constructor
  · rintro ⟨r,e⟩
    exact (List.getElem?_eq_some_iff.mp e).choose
  · intro lt
    exact ⟨_,List.getElem?_eq_getElem lt⟩

structure Surface (u s : Board) (X : Panel) (n : Nat) (K : Mask) (g : Paint) : Prop where
  flank : ∀ t, t ≤ n → ∀ i, g (u.length+t,L i) = (X t i).1 ∧
    g (u.length+t,R i) = (X t i).2
  border : ∀ q, Here (u ++ rows X n ++ s) q → Border (u ++ rows X n ++ s) q → g q ≠ 1
  edge : ∀ q r, Here (u ++ rows X n ++ s) q → Here (u ++ rows X n ++ s) r →
    Live K u.length n q → Live K u.length n r → Touch q r → g q ≠ g r

theorem insidePin (h : Surface u s X n K g) {q : Cell 18} {c : Fin 4}
    (pin : Placed (u ++ rows X n ++ s) q c) (lo : u.length ≤ q.1) (hi : q.1 ≤ u.length+n) :
    g q = c := by
  obtain ⟨t,j⟩ := q
  simp only at lo hi
  obtain ⟨r,le,rfl⟩ : ∃ r, r ≤ n ∧ t = u.length+r := ⟨t-u.length,by omega,by omega⟩
  obtain ⟨a,pos,mark⟩ := pin
  simp only at pos mark
  have eq := Option.some.inj (pos.symm.trans (loc u s X le))
  subst a
  obtain ⟨i,e|e|e⟩ := cols j <;> subst j
  · rw [rowL] at mark
    exact (h.flank r le i).1.trans (Option.some.inj mark)
  · rw [rowC] at mark
    contradiction
  · rw [rowR] at mark
    exact (h.flank r le i).2.trans (Option.some.inj mark)

theorem read (h : Surface u s X n K g) (hi : 0 < u.length) (lo : 0 < s.length)
    (i : Pos) (k : K i) :
    ChainRelease.Completes n (fun t => X t i) (fun t => g (u.length+t,C i))
      (g (u.length-1,C i)) (g (u.length+n+1,C i)) := by
  have inside (t : Nat) (le : t ≤ n) (j : Fin 18) :
      Here (u ++ rows X n ++ s) (u.length+t,j) := ⟨_,loc u s X le⟩
  have live (t : Nat) := liveC u.length n t i k
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact h.edge _ _ (here.mpr (by simp only [List.length_append,length]; omega))
      (inside 0 (by omega) _) (live _) (live _) (.inl (.inl ⟨by simp only; omega,rfl⟩))
  · exact h.edge _ _ (inside n (by omega) _)
      (here.mpr (by simp only [List.length_append,length]; omega))
      (live _) (live _) (.inl (.inl ⟨rfl,rfl⟩))
  · intro t lt
    exact h.edge _ _ (inside t (by omega) _) (inside (t+1) lt _) (live _) (live _)
      (.inl (.inl ⟨rfl,rfl⟩))
  · intro t le
    obtain ⟨l,r⟩ := h.flank t le i
    rw [ChainRelease.Avoids,← l,← r]
    exact ⟨h.edge _ _ (inside t le _) (inside t le _) (live _) (liveL _ _ _ _ _)
        (.inr (.inr ⟨rfl,rfl⟩)),
      h.edge _ _ (inside t le _) (inside t le _) (live _) (liveR _ _ _ _ _)
        (.inl (.inr ⟨rfl,rfl⟩))⟩

/-- The two ordered letters at a side alternate by swapping. Consequently
both of them avoid the frame when two rows of the old block exist. -/
theorem side (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (long : 0 < n) (h : Surface u s X n K g) (t : Nat) (le : t ≤ m) (i : Pos)
    (rim : i.val = 0 ∨ i.val+1 = 6) : (Y t i).1 ≠ 1 ∧ (Y t i).2 ≠ 1 := by
  induction t with
  | zero =>
    rw [←eq.first i]
    have step := old.sides 0 long i rim
    have lx (r : Nat) (small : r ≤ n) (l : i.val = 0) : (X r i).1 ≠ 1 := by
      rw [← (h.flank r small i).1]
      exact h.border _ ⟨_,loc u s X small⟩ (.inr (.inr (.inl (by
        simp only [L,ColourRun.triple]; omega))))
    have rx (r : Nat) (small : r ≤ n) (rgt : i.val+1 = 6) : (X r i).2 ≠ 1 := by
      rw [← (h.flank r small i).2]
      exact h.border _ ⟨_,loc u s X small⟩ (.inr (.inr (.inr (by
        simp only [R,ColourRun.triple]; omega))))
    rcases rim with l|r
    · exact ⟨lx 0 (by omega) l,by rw [step]; exact lx 1 long l⟩
    · exact ⟨by rw [step]; exact rx 1 long r,rx 0 (by omega) r⟩
  | succ t ih =>
    rw [← Prod.swap_swap (Y (t+1) i),←new.sides _ le _ rim]
    exact (ih (by omega)).symm

/-- Choose the six edited paths simultaneously. A skipped path imposes
no colour constraint and can be given dummy colours. -/
theorem paths (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (h : Surface u s X n K g) (hi : 0 < u.length) (lo : 0 < s.length) :
    ∃ f : Pos → Nat → Fin 4, ∀ i, K i → ChainRelease.Completes m (fun t => Y t i)
      (f i) (g (u.length-1,C i)) (g (u.length+n+1,C i)) := by
  apply Classical.axiomOfChoice (α := Pos) (β := fun _ => Nat → Fin 4)
    (r := fun i z => K i → ChainRelease.Completes m (fun t => Y t i)
      z (g (u.length-1,C i)) (g (u.length+n+1,C i)))
  intro i
  by_cases active : K i
  · obtain ⟨z,hz⟩ := ChainRelease.transferAlternating (old.alt i) (new.alt i) eq.parity
      (.inl (eq.first i)) (.inl (eq.last i)) (eq.varies i).mp (read h hi lo i active)
    exact ⟨z,fun _ => hz⟩
  · exact ⟨fun _ => 0,fun k => False.elim (active k)⟩

end Strip.ChainGrid
