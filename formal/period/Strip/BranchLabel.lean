import Strip.LocalNine

/-!
# The missing colour cannot leave a vertical tree line by a lone branch

Look at one of the two rows next to the branch. Its two pins avoid the
missing colour and the shared vertical edge colour, and differ from each
other. The pin across the branch avoids the same two colours and differs
from the pin in its own column. It therefore agrees with the pin on the
branch side. Applying this above and below gives two equal labels at the
branch vertex. No assumption on the distance to the frame is needed.
-/
namespace Strip.BranchLabel
open Grid Prune Cells CornerGrid LocalNine

private theorem third (f g a b c : Fin 4) (fg : f ≠ g)
    (af : a ≠ f) (ag : a ≠ g) (ab : a ≠ b) (bf : b ≠ f) (bg : b ≠ g)
    (cf : c ≠ f) (cg : c ≠ g) (cb : c ≠ b) : a = c := by
  omega

private theorem side {i j : Fin 18} (y : Nat)
    (h : j.val+1=i.val ∨ i.val+1=j.val) : Touch (y,i) (y,j) := by
  rcases h with h|h
  · exact .inr (.inr ⟨rfl,h⟩)
  · exact .inl (.inr ⟨rfl,h⟩)

private theorem along {y z : Nat} (i : Fin 18)
    (h : y+1=z ∨ z+1=y) : Touch (y,i) (z,i) := by
  rcases h with h|h
  · exact .inl (.inl ⟨h,rfl⟩)
  · exact .inr (.inl ⟨h,rfl⟩)

theorem avoid {w : Board} {T : Sites} (C : Palette w T) {y : Nat} {i j k : Fin 18}
    (hi : y+2 < w.length)
    (near : (j.val+1=i.val ∧ i.val+1=k.val) ∨ (k.val+1=i.val ∧ i.val+1=j.val))
    (t : (y+1,i) ∈ T) (u : (y,i) ∈ T) (d : (y+2,i) ∈ T)
    (b : (y+1,j) ∈ T) (n : (y+1,k) ∉ T)
    (uj : (y,j) ∉ T) (uk : (y,k) ∉ T) (dj : (y+2,j) ∉ T) (dk : (y+2,k) ∉ T) :
    C.label (y+1,i) (y+1,j) ≠ C.missing := by
  intro miss
  have jj (r : Nat) : Touch (r,i) (r,j) := side r (by omega)
  have kk (r : Nat) : Touch (r,i) (r,k) := side r (by omega)
  have here (z : Nat) (l : Fin 18) (h : z ≤ y+2) : Here w (z,l) :=
    ⟨w[z]'(by omega),List.getElem?_eq_getElem (by dsimp; omega)⟩
  have mid : contact w T (y+1,k) := ⟨here _ _ (by omega),n,_,t,kk _⟩
  have eq (z : Nat) (adj : y+1+1=z ∨ z+1=y+1)
      (p : (z,i) ∈ T) (a : (z,j) ∉ T) (c : (z,k) ∉ T) :
      C.label (y+1,j) (z,j) = C.pin (y+1,k) := by
    have pj : contact w T (z,j) := ⟨here _ _ (by omega),a,_,p,jj _⟩
    have pk : contact w T (z,k) := ⟨here _ _ (by omega),c,_,p,kk _⟩
    have ti := along i adj
    have it := Strip.Core.flip ti
    rw [C.readPin _ _ b pj (along j adj)]
    refine third C.missing (C.label (z,i) (y+1,i)) _ (C.pin (z,k)) _ ?_
      (C.excluded _ pj) ?_ ?_ (C.excluded _ pk) ?_ (C.excluded _ mid) ?_
      (C.proper _ _ mid pk (along k adj))
    · rw [← miss,← C.shared _ _ t p ti]
      intro bad
      have e := C.different _ _ _ t (here _ _ (by omega)) (here _ _ (by omega))
        (jj _) ti bad
      simp only [Prod.mk.injEq] at e
      omega
    · rw [← C.readPin _ _ p pj (jj _)]
      intro bad
      have e := C.different _ _ _ p pj.1 (here _ _ (by omega)) (jj _) it bad
      simp only [Prod.mk.injEq] at e
      omega
    · rw [← C.readPin _ _ p pj (jj _),← C.readPin _ _ p pk (kk _)]
      intro bad
      have e := C.different _ _ _ p pj.1 pk.1 (jj _) (kk _) bad
      simp only [Prod.mk.injEq] at e
      omega
    · rw [← C.readPin _ _ p pk (kk _)]
      intro bad
      have e := C.different _ _ _ p pk.1 (here _ _ (by omega)) (kk _) it bad
      simp only [Prod.mk.injEq] at e
      omega
    · rw [← C.readPin _ _ t mid (kk _),← C.shared _ _ t p ti]
      intro bad
      have e := C.different _ _ _ t mid.1 (here _ _ (by omega)) (kk _) ti bad
      simp only [Prod.mk.injEq] at e
      omega
  have up := eq y (.inr rfl) u uj uk
  have down := eq (y+2) (.inl rfl) d dj dk
  have e := C.different _ _ _ b (here y j (by omega)) (here (y+2) j (by omega))
    (along j (.inr rfl)) (along j (.inl rfl)) (up.trans down.symm)
  simp only [Prod.mk.injEq] at e
  omega

end Strip.BranchLabel
