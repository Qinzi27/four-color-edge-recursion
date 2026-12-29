import Strip.SmallKey
import Strip.DenseCut
import Strip.TailCut

/-!
# Explicit finite windows for the two width-eighteen upper bounds

No table assumptions. On each residue class, the largest normalized
optimum has a representative strictly below the stated cutoff. This
bound is designed for a proof of finiteness, not direct enumeration.
-/
namespace Strip.Peak

open Grid Exchange Upper

set_option exponentiation.threshold 900
set_option maxHeartbeats 1800000

/-- 5^18 pin letters, at most 3^84 seam-release tuples and 3^729
disjoint pairs per tuple. The phase is counted separately. -/
def codes : Nat := 5^18 * 2187^12 * 3^729

theorem codeCount (j : Nat) : ∃ xs : List (Code 18), xs.length ≤ codes ∧
    ∀ c, DenseCut.Possible j c → c ∈ xs := by
  obtain ⟨ks,len,hit⟩ := SmallKey.keys j
  obtain ⟨xs,bound,all⟩ := DenseCut.extend j ks
  refine ⟨xs,Nat.le_trans bound (Nat.mul_le_mul_right _ len),?_⟩
  rintro c ⟨l,r,h,dense,free⟩
  exact all c ⟨l,r,h,dense,free⟩ (hit l r c h dense free)

def limitAt (j N : Nat) : Nat :=
  if j = 2 then 21*(6*N+25)+57 else 7*(6*N+25)+11

def limit (j : Nat) : Nat := limitAt j codes

def first (j : Nat) : Nat := if j = 2 then 25 else 23

/-- Use a common shift of 56 to make the optimal scores nonnegative. -/
noncomputable def value (j m : Nat) : Int :=
  (if j = 2 then score 34 3 m (optimum 18 j m) else score 12 1 m (optimum 18 j m)) + 56

def ok (j m : Nat) : Prop := first j ≤ m ∧ m%2 = 1

variable {j m : Nat}

theorem bounded (palette : j = 2 ∨ j = 3) (hm : ok j m) :
    0 ≤ value j m ∧ value j m ≤ 62 := by
  unfold ok first at hm
  rcases palette with rfl | rfl
  · have e := Eighteen.twoError m (by simp at hm; omega) hm.2
    unfold Affine.residual heightMax at e
    unfold value score
    rw [if_pos rfl]
    omega
  · have low := (Lower.all18 m (by simp at hm; omega) hm.2).2
    have high := (Structural.strips m 3 (by simp at hm; omega) (by decide)).2
    simp at hm
    unfold Widths.three18 at low
    rw [if_neg (show m ≠ 3 by omega),if_neg (show m ≠ 5 by omega)] at low
    unfold value score
    rw [if_neg (by decide)]
    omega

/-- An optimum at a sufficiently large height has enough dense cuts.
The different constants come from gains 1/3 and 1 over the baseline 11. -/
theorem density (palette : j = 2 ∨ j = 3) (hm : ok j m) (N : Nat)
    (large : limitAt j N ≤ m) :
    11*m + 7*(6*N+25) < optimum 18 j m := by
  have h := (bounded palette hm).1
  unfold value score at h
  unfold limitAt at large
  rcases palette with rfl | rfl
  · rw [if_pos rfl] at h large
    omega
  · rw [if_neg (by decide)] at h large
    have low := (Lower.all18 m (by omega) hm.2).2
    unfold Widths.three18 at low
    rw [if_neg (show m ≠ 3 by omega),if_neg (show m ≠ 5 by omega)] at low
    omega

/-- At a long optimum, simultaneous editing preserves the combined
normalized score before re-optimizing. Maximizing at both new heights
can only improve that sum. -/
theorem balance (palette : j = 2 ∨ j = 3) (hm : ok j m) (large : limit j ≤ m) :
    ∃ a b, ok j a ∧ ok j b ∧ a < m ∧ a%6 = m%6 ∧ b%6 = m%6 ∧
      2*value j m ≤ value j a + value j b := by
  have pos : 0 < j := by omega
  have late : 23 ≤ m := by unfold ok first at hm; split at hm <;> omega
  obtain ⟨w,len,real,weight⟩ := (optimum_spec 18 j m (by decide) pos (by omega)).1
  obtain ⟨xs,size,all⟩ := codeCount j
  have enough := density palette hm codes large
  have high : 11*w.length + 7*(6*xs.length+25) < countWord w := by
    rw [len,weight]
    omega
  obtain ⟨u,v,hu,hv,lt,less,ra,rb,add,cost⟩ := DenseCut.split real xs all high
  rw [len] at less ra rb add
  rw [weight] at cost
  have ha := (optimum_spec 18 j u.length (by decide) pos (by omega)).2 _ ⟨u,rfl,hu,rfl⟩
  have hb := (optimum_spec 18 j v.length (by decide) pos (by omega)).2 _ ⟨v,rfl,hv,rfl⟩
  have odd := hm.2
  have beginBd : first j ≤ 25 := by unfold first; split <;> omega
  refine ⟨u.length,v.length,⟨by omega,by omega⟩,⟨by omega,by omega⟩,less,ra,rb,?_⟩
  unfold value score
  split <;> omega

/-- Select a maximum on a fixed residue class. At any maximizing height
above the cutoff, the longer edited board cannot beat the maximum. The
shorter one must therefore attain the maximum too. -/
theorem peak (palette : j = 2 ∨ j = 3) (hm : ok j m) :
    ∃ k, ok j k ∧ k%6 = m%6 ∧ k < limit j ∧
      ∀ r, ok j r → r%6 = m%6 → value j r ≤ value j k := by
  let P := fun d : Nat => ∃ r, ok j r ∧ r%6 = m%6 ∧ value j r = (d : Int)
  have nonempty : ∃ d, P d :=
    ⟨(value j m).toNat,m,hm,rfl,(Int.toNat_of_nonneg (bounded palette hm).1).symm⟩
  have cap (d : Nat) (h : P d) : d ≤ 62 := by
    obtain ⟨r,hr,_,eq⟩ := h
    have hi := (bounded palette hr).2
    omega
  obtain ⟨d,⟨r,hr,same,eq⟩,best⟩ := top_exists P 62 nonempty cap
  have bound (t : Nat) (ht : ok j t) (rem : t%6 = m%6) : value j t ≤ (d : Int) := by
    have lo := (bounded palette ht).1
    have le := best (value j t).toNat ⟨t,ht,rem,(Int.toNat_of_nonneg lo).symm⟩
    omega
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases small : r < limit j
    · exact ⟨r,hr,same,small,fun t ht rem => by rw [eq]; exact bound t ht rem⟩
    obtain ⟨a,b,ha,hb,lt,ra,rb,e⟩ := balance palette hr (by omega)
    have left := bound a ha (ra.trans same)
    have right := bound b hb (rb.trans same)
    exact ih a lt ha (ra.trans same) (by omega)

end Strip.Peak
