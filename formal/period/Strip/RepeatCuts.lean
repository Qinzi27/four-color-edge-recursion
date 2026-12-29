import Strip.CapClose

/-! A density bound forces two standard rows on the same progression.
Counting residues modulo six makes the row separation at least six. -/
namespace Strip.RepeatCuts
open Grid CornerGrid TwoSmall

def Density : Prop :=
  ∀ (w : Board) (T : Sites), (rect 18 2).minimal w → 31 ≤ w.length →
  w.length%2=1 → 2 < countWord w → Strip.Core.Critical w T →
  ∃ S : List Nat, S.Nodup ∧ (∀ y ∈ S, 2 ≤ y ∧ y+3 ≤ w.length ∧ Standard T y) ∧
    w.length + 3*countWord w ≤ 34*w.length+12+3*S.length

def Longer : Prop :=
  ∀ (w : Board) (T : Sites), (rect 18 2).minimal w → 2 < countWord w →
    Strip.Core.Critical w T → (∃ y, 2 ≤ y ∧ y+3 ≤ w.length ∧ Standard T y) →
    attained 18 2 (w.length+6) (countWord w+68)

def Shorter : Prop :=
  ∀ (w : Board) (T : Sites), (rect 18 2).minimal w → 2 < countWord w →
    Strip.Core.Critical w T → ∀ y z t : Nat, Standard T y → Standard T z →
    z=y+3*t → 1 ≤ y → z+1 < w.length → 2 ≤ t →
    ∃ v, (rect 18 2).minimal v ∧ v.length + 6 = w.length ∧ countWord w ≤ countWord v + 68

theorem repeatSix (S : List Nat) (nd : S.Nodup) (long : 7 ≤ S.length) :
    ∃ y ∈ S, ∃ z ∈ S, ∃ t, 2 ≤ t ∧ z=y+3*t := by
  apply Classical.byContradiction
  intro no
  have inj (y : Nat) (hy : y ∈ S) (z : Nat) (hz : z ∈ S) (e : y%6=z%6) : y=z := by
    by_cases lt : y < z
    · exact (no ⟨y,hy,z,hz,(z-y)/3,by omega,by omega⟩).elim
    by_cases gt : z < y
    · exact (no ⟨z,hz,y,hy,(y-z)/3,by omega,by omega⟩).elim
    omega
  have map : (S.map (· % 6)).Nodup := by
    clear no long
    induction S with
    | nil => simp
    | cons a l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih rest (fun y hy z hz => inj y (by simp [hy]) z (by simp [hz]))⟩
      intro hit
      obtain ⟨z,mem,e⟩ := List.mem_map.mp hit
      exact fresh ((inj z (by simp [mem]) a (by simp) e) ▸ mem)
  have small := Degree.card_le (t:=List.range 6) map (by
    intro x hx
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range]
    omega)
  simp only [List.length_map,List.length_range] at small
  omega

theorem witness (m : Nat) (ge : 25 ≤ m) (odd : m%2=1) :
    34*m ≤ 3*optimum 18 2 m + 56 := by
  have e := (Eighteen.twoError m (by omega) odd).1
  unfold Affine.residual heightMax at e
  omega

theorem grow (dense : Density) (extend : Longer) (m : Nat)
    (ge : 69 ≤ m) (odd : m%2=1) : optimum 18 2 m + 68 ≤ optimum 18 2 (m+6) := by
  obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).1
  have lower := witness m (by omega) odd
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract h many
  obtain ⟨S,_,inside,bill⟩ := dense w T h (by omega) (by omega) many K
  obtain ⟨y,mem⟩ := List.length_pos_iff_exists_mem.mp (show 0 < S.length by omega)
  have a := extend w T h many K ⟨y,inside y mem⟩
  rw [len,p] at a
  exact (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).2 _ a

theorem shrink (dense : Density) (cut : Shorter) (m : Nat)
    (ge : 79 ≤ m) (odd : m%2=1) : optimum 18 2 (m+6) ≤ optimum 18 2 m + 68 := by
  obtain ⟨w,len,h,p⟩ := (optimum_spec 18 2 (m+6) (by decide) (by decide) (by omega)).1
  have lower := witness m (by omega) odd
  by_cases low : countWord w ≤ optimum 18 2 m + 68
  · omega
  have many : 2 < countWord w := by omega
  obtain ⟨T,K⟩ := Strip.Core.extract h many
  obtain ⟨S,nd,inside,bill⟩ := dense w T h (by omega) (by omega) many K
  obtain ⟨y,hy,z,hz,t,tk,g⟩ := repeatSix S nd (by omega)
  obtain ⟨lo,_,Y⟩ := inside y hy
  obtain ⟨_,hi,Z⟩ := inside z hz
  obtain ⟨v,real,l,q⟩ := cut w T h many K y z t Y Z g (by omega) (by omega) tk
  have best := (optimum_spec 18 2 m (by decide) (by decide) (by omega)).2 _
    ⟨v,by omega,real,rfl⟩
  omega

end Strip.RepeatCuts
