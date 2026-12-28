import Strip.Label

/-!
# Uniqueness after removing one critical cell

Fix a target z in the region. If two colourings with the same hole
disagree at z, sliding both holes along the same edge preserves that
disagreement until a hole reaches a neighbour of z. At such a neighbour
the branch lemma fixes the colour of z. A cut of the connected region
packages this argument without a choice of path.

The assigning functions are total, but uniqueness concerns only the
prescribed cells and the remaining part of the critical region. No
constraint is added at the hole or on other free components.
-/

namespace Strip.Uniqueness

open Grid Prune Cost Strip.Core

variable {n : Nat} {w : List (Pins n)} {T : List (Cell n)}
    {q z : Cell n} {g h : Cell n → Fin 4}

/-- A target anywhere in the critical region has a forced colour whenever
the omitted cell is different from the target. -/
theorem rigid (K : Critical w T) (hq : q ∈ T) (hz : z ∈ T) (ne : q ≠ z)
    (hg : Paint w (T.erase q) g) (hh : Paint w (T.erase q) h) : g z = h z := by
  let Q : Cell n → Prop := fun x => x ≠ z ∧
    ∃ a b, Paint w (T.erase x) a ∧ Paint w (T.erase x) b ∧ a z ≠ b z
  apply Classical.byContradiction
  intro diff
  have start : Q q := ⟨ne, g, h, hg, hh, diff⟩
  have stop : ¬ Q z := fun hz' => hz'.1 rfl
  obtain ⟨x, y, hx, hy, yes, no, adj⟩ := Connected.crossing K Q hq hz start stop
  obtain ⟨xz, a, b, ha, hb, clash⟩ := yes
  by_cases yz : y = z
  · subst y
    exact clash (Label.forced K hx hz adj ha hb)
  obtain ⟨u, hu, _, keepA⟩ := Slide.move K hx hy adj ha
  obtain ⟨v, hv, _, keepB⟩ := Slide.move K hx hy adj hb
  apply no
  refine ⟨yz, u, v, hu, hv, ?_⟩
  rw [keepA z (Ne.symm xz), keepB z (Ne.symm xz)]
  exact clash

/-- Two deletion witnesses agree on the entire domain of the partial board. -/
theorem unique (K : Critical w T) (hq : q ∈ T)
    (hg : Paint w (T.erase q) g) (hh : Paint w (T.erase q) h)
    (target : Inside w (T.erase q) z) : g z = h z := by
  obtain ⟨inside, ne⟩ := (Core.other K hq z).mp target
  rcases inside with ⟨c, pin⟩ | hz
  · exact (hg.pin z c pin).trans (hh.pin z c pin).symm
  · exact rigid K hq hz (Ne.symm ne) hg hh

/-- Existence and uniqueness are relative to the same explicit domain. -/
theorem canonical (K : Critical w T) (hq : q ∈ T) :
    ∃ u, Paint w (T.erase q) u ∧
      ∀ v, Paint w (T.erase q) v → ∀ x, Inside w (T.erase q) x → v x = u x := by
  obtain ⟨u, hu⟩ := K.drop q hq
  exact ⟨u, hu, fun _ hv _ target => unique K hq hv hu target⟩

end Strip.Uniqueness
