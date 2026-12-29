import Strip.CapGap

/-!
# Localizing any high counterexample at height 29

The standard rows in every interval of d+3 positions force a short end
of length divisible by three, either directly or between two successive
standard rows. The maximal pin count gives a matching lower estimate on
its deficit, because the short end can close back up to height 29.
-/
namespace Strip.Block29
open Grid CornerGrid CapGap TwoSmall
set_option maxHeartbeats 2500000

variable {w : Board} {T : Sites} {d h p : Nat}

def Low := ∀ p, 311 ≤ p → p ≤ 319 → ¬ attained 18 2 29 p

/-- Two pieces of length 2 modulo 3 cannot account for a very small
deficit. Closing either one with the two-row end would otherwise give
one of the lower forbidden counts at this same height. -/
private theorem second (low : Low) (a : Piece h p) (small : h ≤ 26)
    (remd : h%3=2) : 3*p+8 ≤ 34*h := by
  have cap := splice a double ((26-h)/3)
  rw [show h+1+2+3*((26-h)/3)=29 by omega] at cap
  have bound := floor a
  apply Nat.le_of_not_gt
  intro too
  exact low _ (by omega) (by omega) cap

private theorem available (real : (rect 18 2).minimal w) (len : w.length=29)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (score : d + 3*countWord w = 992)
    (a : Nat) (lo : 2 ≤ a) (hi : a+d+5 ≤ 29) :
    ∃ y, a ≤ y ∧ y < a+d+3 ∧ Standard T y := by
  apply Classical.byContradiction
  intro none
  have bound := PackRows.shortSegment w T real (by omega) (by omega) many K
    (a:=a) (n:=d+3) lo (by omega) (fun y l r t => none ⟨y,l,by omega,t⟩)
  omega

/-- Slide a window of d+3 possible separators one row at a time.
If all its available separators start on residue one, the first
failure either ends on residue two or follows a residue-one cut. -/
private theorem find (S : Nat → Prop) (small : d ≤ 20)
    (haveCut : ∀ a, 2 ≤ a → a+d+5 ≤ 29 → ∃ y, a ≤ y ∧ y < a+d+3 ∧ S y)
    (never : ∀ y, 2 ≤ y → y ≤ 26 → S y → y%3 ≠ 2)
    (start : ∀ y, 2 ≤ y → y ≤ d+4 → S y → y%3 ≠ 0)
    (stop : ∀ y, 24-d ≤ y → y ≤ 26 → S y → y%3 ≠ 1) :
    ∃ y z, 2 ≤ y ∧ z ≤ 26 ∧ S y ∧ S z ∧ y+1 < z ∧
      z-y+1 ≤ d+4 ∧ (z-y+1)%3=0 := by
  apply Classical.byContradiction
  intro no
  have advance (n : Nat) (fit : n+d ≤ 22) :
      ∃ y, n+2 ≤ y ∧ y < n+d+5 ∧ S y ∧ y%3=1 := by
    induction n with
    | zero =>
      obtain ⟨y,l,r,t⟩ := haveCut 2 (by decide) (by omega)
      have h := start y l (by omega) t
      have k := never y l (by omega) t
      exact ⟨y,by omega,by omega,t,by omega⟩
    | succ n ih =>
      obtain ⟨y,l,r,t,one⟩ := ih (by omega)
      by_cases move : n+3 ≤ y
      · exact ⟨y,by omega,by omega,t,one⟩
      obtain ⟨z,a,b,e⟩ := haveCut (n+3) (by omega) (by omega)
      have k := never z (by omega) (by omega) e
      refine ⟨z,by omega,by omega,e,?_⟩
      apply Classical.byContradiction
      intro wrong
      exact no ⟨y,z,by omega,by omega,t,e,by omega,by omega,by omega⟩
  obtain ⟨y,l,r,t,one⟩ := advance (22-d) (by omega)
  exact stop y (by omega) (by omega) t one

/-- In a high board there is a reusable end of length at most d+4
whose deficit does not exceed that of the whole board. -/
theorem localize (low : Low) (real : (rect 18 2).minimal w) (len : w.length=29)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    (score : d + 3*countWord w = 992) (small : d ≤ 20) :
    ∃ h p, Piece h p ∧ h ≤ d+4 ∧ h%3=0 ∧ 34*h+20 ≤ 3*p+d := by
  apply Classical.byContradiction
  intro no
  have never (y : Nat) (l : 2 ≤ y) (r : y ≤ 26) (Y : Standard T y) : y%3 ≠ 2 := by
    intro remd
    obtain ⟨a,b⟩ := ends real many K (by omega) (by omega) Y
    have x := second low a r remd
    have z := second low b (by omega) (by omega)
    have same := divide K Y (by omega)
    omega
  have start (y : Nat) (l : 2 ≤ y) (r : y ≤ d+4) (Y : Standard T y) : y%3 ≠ 0 := by
    intro remd
    obtain ⟨a,b⟩ := ends real many K (by omega) (by omega) Y
    have x := floor b
    have same := divide K Y (by omega)
    exact no ⟨_,_,a,r,remd,by omega⟩
  have stop (y : Nat) (l : 24-d ≤ y) (r : y ≤ 26) (Y : Standard T y) : y%3 ≠ 1 := by
    intro remd
    obtain ⟨a,b⟩ := ends real many K (by omega) (by omega) Y
    have x := floor a
    have same := divide K Y (by omega)
    exact no ⟨_,_,b,by omega,by omega,by omega⟩
  obtain ⟨y,z,l,r,Y,Z,gap,fit,remd⟩ :=
    find (Standard T) small (available real len many K score) never start stop
  obtain ⟨_,piece,cost⟩ := interval real many K Y Z (by omega) gap (by omega)
  exact no ⟨_,_,piece,fit,remd,by omega⟩

/-- Duplication is exact for the optimal count. The residual can be
read off at any requested height 1 modulo 6 large enough for both ends. -/
theorem reflect (low : Low) (score : d+3*optimum 18 2 29=992) (small : d ≤ 20)
    (m : Nat) (long : 2*(d+4)+1 ≤ m) (res : m%3=1) :
    ∃ q, attained 18 2 m q ∧ 3*q+2*d = 34*m+6 := by
  obtain ⟨w,len,real,pins⟩ := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).1
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract real many
  obtain ⟨h,p,endpiece,fit,remd,bill⟩ := localize low real len many K (d:=d) (by omega) small
  have once := splice endpiece single ((27-h)/3)
  rw [show h+1+1+3*((27-h)/3)=29 by omega] at once
  have upper := (optimum_spec 18 2 29 (by decide) (by decide) (by decide)).2 _ once
  have twice := splice endpiece endpiece ((m-(2*h+1))/3)
  rw [show h+1+h+3*((m-(2*h+1))/3)=m by omega] at twice
  exact ⟨_,twice,by omega⟩

end Strip.Block29
