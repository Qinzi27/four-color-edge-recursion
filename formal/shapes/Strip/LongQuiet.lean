import Strip.QuietRows

/-!
# Extending a quiet end across further rows with no horizontal edges

For a given centre, separate its first i positions from all other
positions.  Horizontal exits are ruled out in the whole prefix, so
the edge supplied by connectivity must join rows i and i+1.  This
also proves centre inclusion one row beyond the clear interval.
-/
namespace Strip.LongQuiet

open Grid Prune Cells CornerGrid Incidence

variable {w : Board} {T P F : Sites} {v : Bool} {n : Nat}

/-- No horizontal tree edge in the indicated interval of inward rows. -/
def Clear (w : Board) (T : Sites) (v : Bool) (l r : Nat) : Prop :=
  ∀ i, l ≤ i → i ≤ r → ∀ a b : Fin 18, a.val+1 = b.val →
    (yAt w.length v i,a) ∈ T → (yAt w.length v i,b) ∈ T → False

private def near (m : Nat) (v : Bool) (i r : Nat) : Prop :=
  if v then m-i ≤ r else r < i

/-- A single centre cut works at every depth smaller than the height. -/
theorem crossing (L : Layout w T P F) (bound : n < w.length)
    (first : EndPatterns.centres w T v 1) (free : Clear w T v 1 n)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) (c : Fin 18) (centre : c.val % 3 = 1) :
    (yAt w.length v i,c) ∈ T ∧ (yAt w.length v (i+1),c) ∈ T := by
  obtain ⟨d,hd,ne⟩ : ∃ d : Fin 18, d.val % 3 = 1 ∧ d ≠ c := by
    by_cases one : c = 1
    · exact ⟨16,by decide,by rw [one]; decide⟩
    · exact ⟨1,by decide,Ne.symm one⟩
  let Q := fun p : Cell 18 => p.2 = c ∧ near w.length v i p.1
  have inside : Q (yAt w.length v 1,c) := by
    refine ⟨rfl,?_⟩
    cases v <;> simp [yAt,near] <;> omega
  have outside : ¬ Q (yAt w.length v 1,d) := fun q => ne q.1
  obtain ⟨⟨x,a⟩,⟨y,b⟩,hx,hy,⟨ac,xf⟩,yn,adj⟩ :=
    Connected.crossing L.core Q (first c centre) (first d hd) inside outside
  change a = c at ac
  subst a
  change near w.length v i x at xf
  have no (p q : Fin 18) (step : p.val+1 = q.val)
      (hp : (x,p) ∈ T) (hq : (x,q) ∈ T) : False := by
    obtain ⟨_,e⟩ := (L.core.sub _ hx).1
    have lt : x < w.length := (List.getElem?_eq_some_iff.mp e).choose
    obtain ⟨j,jl,jh,eq⟩ : ∃ j, 1 ≤ j ∧ j ≤ n ∧ yAt w.length v j = x := by
      cases v <;> simp [near] at xf
      · exact ⟨x+1,by omega,by omega,rfl⟩
      · exact ⟨w.length-x,by omega,by omega,by simp [yAt]; omega⟩
    exact free j jl jh p q step (by rwa [eq]) (by rwa [eq])
  have vert : (x+1 = y ∨ y+1 = x) ∧ b = c := by
    simp only [Touch,Forward] at adj
    rcases adj with (⟨step,eq⟩|⟨rfl,j⟩)|(⟨step,eq⟩|⟨rfl,j⟩)
    · exact ⟨.inl step,eq.symm⟩
    · exact False.elim (no _ _ j hx hy)
    · exact ⟨.inr step,eq⟩
    · exact False.elim (no _ _ j hy hx)
  obtain ⟨adjY,rfl⟩ := vert
  have yf : ¬ near w.length v i y := fun h => yn ⟨rfl,h⟩
  have cut : x = yAt w.length v i ∧ y = yAt w.length v (i+1) := by
    cases v <;> simp [near,yAt] at xf yf ⊢ <;> omega
  rw [← cut.1,← cut.2]
  exact ⟨hx,hy⟩

/-- This includes both n = 11 and longer clear prefixes. -/
theorem prefixRows (L : Layout w T P F) (bound : n < w.length)
    (first : EndPatterns.centres w T v 1) (free : Clear w T v 1 n)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) (c : Fin 18) :
    (yAt w.length v i,c) ∈ T ↔ c.val % 3 = 1 := by
  have all := crossing L bound first free i lo hi
  refine ⟨?_,fun hc => (all c hc).1⟩
  intro mem
  by_cases centre : c.val % 3 = 1
  · exact centre
  by_cases low : c.val % 3 = 0
  · let d : Fin 18 := ⟨c.val+1,by omega⟩
    exact False.elim (free i lo hi c d rfl mem (all d (by dsimp [d]; omega)).1)
  · let d : Fin 18 := ⟨c.val-1,by omega⟩
    exact False.elim (free i lo hi d c (by dsimp [d]; omega)
      (all d (by dsimp [d]; omega)).1 mem)

theorem extend (L : Layout w T P F) (big : 23 ≤ w.length)
    (calm : EndPatterns.quiet w T v) (clear : Clear w T v 12 n) :
    Clear w T v 1 n := by
  intro i lo hi a b step ha hb
  by_cases low : i ≤ 11
  · have left := (QuietRows.straight L big calm i lo low a).mp ha
    have right := (QuietRows.straight L big calm i lo low b).mp hb
    omega
  · exact clear i (by omega) hi a b step ha hb

theorem straight (L : Layout w T P F) (big : 81 ≤ w.length) (calm : EndPatterns.quiet w T v)
    (clear : ∀ i, 12 ≤ i → i ≤ 19 → ∀ a b : Fin 18, a.val+1 = b.val →
      (yAt w.length v i,a) ∈ T → (yAt w.length v i,b) ∈ T → False)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 19) (c : Fin 18) :
    (yAt w.length v i,c) ∈ T ↔ c.val % 3 = 1 :=
  prefixRows L (n:=19) (by omega) calm.1 (extend L (by omega) calm clear) i lo hi c

end Strip.LongQuiet
