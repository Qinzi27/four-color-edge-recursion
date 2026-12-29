import Strip.MiddleColumns
import Strip.BranchLabel

/-!
# The two vertical edge labels of a column with at most one unit

The middle has odd length. A vertical line with no horizontal branch
alternates between the missing colour and a different colour. This
still holds with one branch if both neighbours of the line are absent
on the two bounding rows. Indeed the only possible branch has two
clear rows next to it, so `BranchLabel.avoid` prevents the missing
colour from going into that branch.
-/
namespace Strip.ColumnParity

open Grid Prune CornerGrid RowLedger AngleLower LocalNine MiddleColumns

variable {w : Board} {T : Sites} {i j k : Fin 18}

private theorem alternating (P : Nat → Prop) (n : Nat) (odd : n % 2 = 1)
    (step : ∀ r, r < n → (P r ↔ ¬ P (r+1))) : P 0 ↔ ¬ P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|n
    · omega
    · exact step 0 (by decide)
    have h := ih n (by omega) (by omega) (fun r lr => step r (by omega))
    rwa [step n (by omega),step (n+1) (by omega),Classical.not_not] at h

private theorem four (a b c d f : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (cf : c ≠ f) (df : d ≠ f) :
    a = f ↔ b ≠ f := by omega

private def Along (i j : Fin 18) := j.val+1=i.val ∨ i.val+1=j.val

private theorem touch (y : Nat) (side : Along i j) : Touch (y,i) (y,j) := by
  rcases side with h|h
  · exact .inr (.inr ⟨rfl,h⟩)
  · exact .inl (.inr ⟨rfl,h⟩)

private theorem one {y : Nat} (side : Along i j) (branch : (y,j) ∈ T) :
    0 < degH T (y,i) := by
  dsimp only [degH]
  rcases side with l|r
  · have e := (seen T y i.val).mpr ⟨j,l,branch⟩
    omega
  · have e := (seen T y (i.val+2)).mpr ⟨j,by omega,branch⟩
    omega

private theorem both {y : Nat} (near :
    (j.val+1=i.val ∧ i.val+1=k.val) ∨ (k.val+1=i.val ∧ i.val+1=j.val))
    (p : (y,j) ∈ T) (q : (y,k) ∈ T) : 2 ≤ degH T (y,i) := by
  dsimp only [degH]
  rcases near with ⟨l,r⟩|⟨l,r⟩
  · have a := (seen T y i.val).mpr ⟨j,l,p⟩
    have b := (seen T y (i.val+2)).mpr ⟨k,by omega,q⟩
    omega
  · have a := (seen T y i.val).mpr ⟨k,l,q⟩
    have b := (seen T y (i.val+2)).mpr ⟨j,by omega,p⟩
    omega

private theorem horizontal (C : Palette w T) {y : Nat} (hi : y+2 < w.length)
    (near : (j.val+1=i.val ∧ i.val+1=k.val) ∨ (k.val+1=i.val ∧ i.val+1=j.val))
    (t : (y+1,i) ∈ T) (u : (y,i) ∈ T) (d : (y+2,i) ∈ T)
    (low : degH T (y+1,i) ≤ 1)
    (clear : 0 < degH T (y+1,i) →
      (y,j) ∉ T ∧ (y,k) ∉ T ∧ (y+2,j) ∉ T ∧ (y+2,k) ∉ T) :
    C.label (y+1,i) (y+1,j) ≠ C.missing := by
  have side : Along i j := by unfold Along; omega
  by_cases b : (y+1,j) ∈ T
  · obtain ⟨uj,uk,dj,dk⟩ := clear (one side b)
    have n : (y+1,k) ∉ T := fun hit => (by have := both near b hit; omega)
    exact BranchLabel.avoid C hi near t u d b n uj uk dj dk
  have adj := touch (y+1) side
  have p : contact w T (y+1,j) :=
    ⟨⟨_,List.getElem?_eq_getElem (by dsimp; omega)⟩,b,_,t,adj⟩
  rw [C.readPin _ _ t p adj]
  exact C.excluded _ p

private theorem step (C : Palette w T) {y : Nat} (hi : y+2 < w.length)
    (near : (j.val+1=i.val ∧ i.val+1=k.val) ∨ (k.val+1=i.val ∧ i.val+1=j.val))
    (t : (y+1,i) ∈ T) (u : (y,i) ∈ T) (d : (y+2,i) ∈ T)
    (low : degH T (y+1,i) ≤ 1)
    (clear : 0 < degH T (y+1,i) →
      (y,j) ∉ T ∧ (y,k) ∉ T ∧ (y+2,j) ∉ T ∧ (y+2,k) ∉ T) :
    C.label (y,i) (y+1,i) = C.missing ↔ C.label (y+1,i) (y+2,i) ≠ C.missing := by
  have above : Touch (y+1,i) (y,i) := .inr (.inl ⟨rfl,rfl⟩)
  have below : Touch (y+1,i) (y+2,i) := .inl (.inl ⟨rfl,rfl⟩)
  have left := touch (y+1) (show Along i j by unfold Along; omega)
  have right := touch (y+1) (show Along i k by unfold Along; omega)
  have here (r : Nat) (q : Fin 18) (h : r ≤ y+2) : Here w (r,q) :=
    ⟨_,List.getElem?_eq_getElem (by dsimp; omega)⟩
  have sides (h : 0 < degH T (y+1,i)) :
      (y,k) ∉ T ∧ (y,j) ∉ T ∧ (y+2,k) ∉ T ∧ (y+2,j) ∉ T := by
    obtain ⟨a,b,c,e⟩ := clear h
    exact ⟨b,a,e,c⟩
  rw [C.shared _ _ u t (Strip.Core.flip above)]
  have diff {a b : Cell 18} (ha : Touch (y+1,i) a) (hb : Touch (y+1,i) b)
      (aa : Here w a) (bb : Here w b) (ne : a ≠ b) :
      C.label (y+1,i) a ≠ C.label (y+1,i) b :=
    fun e => ne (C.different _ _ _ t aa bb ha hb e)
  refine four _ _ _ _ _ (diff above below ?_ ?_ ?_)
    (diff above left ?_ ?_ ?_) (diff above right ?_ ?_ ?_)
    (diff below left ?_ ?_ ?_) (diff below right ?_ ?_ ?_) (diff left right ?_ ?_ ?_)
    (horizontal C hi near t u d low clear) (horizontal C hi near.symm t u d low sides)
  all_goals first | exact here _ _ (by omega) | simp only [Ne,Prod.mk.injEq]; omega

/-- Read both end labels from the outside toward the middle. With no charge
in the column we need no information on the four flanking end sites. -/
theorem parity (K : Strip.Core.Critical w T) (C : Palette w T)
    (big : 23 ≤ w.length) (odd : w.length % 2 = 1)
    (near : (j.val+1=i.val ∧ i.val+1=k.val) ∨ (k.val+1=i.val ∧ i.val+1=j.val))
    (a : (10,i) ∈ T ∧ (11,i) ∈ T)
    (b : (w.length-12,i) ∈ T ∧ (w.length-11,i) ∈ T)
    (small : price w T i ≤ 1)
    (flanks : price w T i = 0 ∨
      ((10,j) ∉ T ∧ (10,k) ∉ T ∧ (w.length-11,j) ∉ T ∧ (w.length-11,k) ∉ T)) :
    C.label (10,i) (11,i) = C.missing ↔
      C.label (w.length-11,i) (w.length-12,i) ≠ C.missing := by
  have line := straight K big a b small
  have tree (r : Nat) (l : 10 ≤ r) (h : r+11 ≤ w.length) : (r,i) ∈ T := by
    by_cases first : r = 10
    · exact first.symm ▸ a.1
    by_cases last : r = w.length-11
    · exact last.symm ▸ b.2
    exact (line r (by omega) (by omega)).1
  let P (r : Nat) := C.label (10+r,i) (10+r+1,i) = C.missing
  have next (r : Nat) (lt : r < w.length-22) : P r ↔ ¬ P (r+1) := by
    obtain ⟨t,bound,lone⟩ := line (10+r+1) (by omega) (by omega)
    refine step C (y := 10+r) (by omega) near t (tree _ (by omega) (by omega))
      (tree _ (by omega) (by omega)) (Nat.le_trans bound small) ?_
    intro branch
    obtain ⟨fj,fk,lj,lk⟩ := flanks.resolve_left (by omega)
    have clear (s : Nat) (lo : 10 ≤ s) (hi : s+11 ≤ w.length) (ne : s ≠ 10+r+1) :
        (s,j) ∉ T ∧ (s,k) ∉ T := by
      by_cases first : s = 10
      · exact first.symm ▸ And.intro fj fk
      by_cases last : s = w.length-11
      · exact last.symm ▸ And.intro lj lk
      have zero := lone s (by omega) (by omega) ne branch
      have absent {q : Fin 18} (side : Along i q) (hit : (s,q) ∈ T) : False :=
        (Nat.ne_of_gt (one side hit)) zero
      exact ⟨absent (by unfold Along; omega),absent (by unfold Along; omega)⟩
    have top := clear (10+r) (by omega) (by omega) (by omega)
    exact ⟨top.1,top.2,clear (10+r+2) (by omega) (by omega) (by omega)⟩
  have result := alternating P (w.length-22) (by omega) next
  have adj : Touch (w.length-12,i) (w.length-11,i) := .inl (.inl ⟨by dsimp; omega,rfl⟩)
  dsimp only [P] at result
  rw [show 10+(w.length-22)+1=w.length-11 by omega,
      show 10+(w.length-22)=w.length-12 by omega,
      C.shared _ _ b.1 b.2 adj] at result
  exact result

/-- One-based coordinates in the two reflected caps, with both labels
read from row eleven toward row twelve of their respective cap. -/
theorem reflected (K : Strip.Core.Critical w T) (C : Palette w T)
    (big : 23 ≤ w.length) (odd : w.length % 2 = 1)
    (v u : Bool) (j : Nat) (l : 2 ≤ j) (h : j ≤ 17)
    (a : active w T v u 11 j) (b : active w T (!v) u 11 j)
    (small : paid w T u j ≤ 1)
    (flanks : paid w T u j = 0 ∨
      (cell w.length v u 11 (j-1) ∉ T ∧ cell w.length v u 11 (j+1) ∉ T ∧
       cell w.length (!v) u 11 (j-1) ∉ T ∧ cell w.length (!v) u 11 (j+1) ∉ T)) :
    C.label (cell w.length v u 11 j) (cell w.length v u 12 j) = C.missing ↔
      C.label (cell w.length (!v) u 11 j) (cell w.length (!v) u 12 j) ≠ C.missing := by
  have pos : ((xAt u (j-1)).val+1=(xAt u j).val ∧ (xAt u j).val+1=(xAt u (j+1)).val) ∨
      ((xAt u (j+1)).val+1=(xAt u j).val ∧ (xAt u j).val+1=(xAt u (j-1)).val) := by
    cases u <;> simp [xAt] <;> omega
  cases v <;> simp [MiddleColumns.active,cell,yAt] at a b flanks ⊢
  · exact parity K C big odd pos a b.symm small flanks
  · have r := parity K C big odd pos b a.symm small (flanks.imp_right fun t =>
      ⟨t.2.2.1,t.2.2.2,t.1,t.2.1⟩)
    exact ⟨fun x y => r.mp y x,fun no => Classical.byContradiction fun x => no (r.mpr x)⟩

end Strip.ColumnParity
