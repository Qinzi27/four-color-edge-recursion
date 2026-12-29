import Strip.LocalPath
import Strip.TailCut

/-!
# A 34-phase certificate on the exact row relation

Each vertex is a pair of predicates on complete rows. A single set of
pin colours is fixed along the path. Every transition charges the pins
of one row, including the final row. Consequently the phase at a stop
is the phase of the actual height. The only input to the upper bound
is a table checked by local inequalities on the specified graph.
-/

namespace Strip.PathCap

open Grid Upper TailCut

abbrev Cut := Exchange.Sets 18
abbrev Palette := Fin 4 → Prop

variable {j : Nat} {a b : Int} {test : Nat → Prop} {B : Nat → Int}

private theorem selected (k m : Nat) (early : k ≤ 28) (late : k ≤ m)
    (odd : m%2 = 1) : k ≤ phase m ∧ phase m%2 = 1 := by
  have same := (layers m).2.1
  unfold phase at *
  split <;> omega

/-- The palette is held fixed across every step. -/
def Allowed (j : Nat) (q : Palette) (p : Pins 18) : Prop :=
  ∀ c, (rect 18 j).colors p c → q c

/-- A finite list of phase layers suffices. The live set permits discarding
cuts that cannot reach a selected stop. Taking it to be the whole space
is also allowed. A missing entry means no prefix need be priced there. -/
structure Table (j : Nat) (a b : Int) (test : Nat → Prop) (B : Nat → Int) where
  live : Nat → Cut → Palette → Prop
  value : Nat → Cut → Palette → Option Int
  initial : ∀ s q, (rect 18 j).budget q → s.1 = (rect 18 j).init → live 0 s q →
    ∃ v, value 0 s q = some v ∧ 0 ≤ v
  backward : ∀ i s t q p, i < 34 → (rect 18 j).budget q → Allowed j q p →
    LocalPath.Step j s p t → live (after i) t q → live i s q
  step : ∀ i s t q p v, i < 34 → (rect 18 j).budget q → Allowed j q p →
    LocalPath.Step j s p t → live (after i) t q → value i s q = some v →
      ∃ u, value (after i) t q = some u ∧ v + score a b 1 (pinCount p) ≤ u
  terminal : ∀ i s q, i < 34 → test i → (rect 18 j).budget q →
    s.2 = (rect 18 j).stop → live i s q
  close : ∀ i s q v, i < 34 → test i → (rect 18 j).budget q →
    s.2 = (rect 18 j).stop → value i s q = some v → v ≤ B i

private theorem sumScore (a b : Int) (p : Pins 18) (w : List (Pins 18)) :
    score a b (p :: w).length (countWord (p :: w)) =
      score a b 1 (pinCount p) + score a b w.length (countWord w) := by
  have count : countWord (p :: w) = countWord w + pinCount p :=
    by simp [countWord, Nat.add_comm]
  rw [List.length_cons, count, score_step, Int.add_comm]

/-- Liveness propagates backwards from the last cut. The score then
propagates forwards from any finite entry at the first cut. -/
theorem follow (T : Table j a b test B) {q : Palette} (budget : (rect 18 j).budget q)
    {s t : Cut} {w : List (Pins 18)} (path : LocalPath.Path j s w t)
    (inside : ∀ p ∈ w, Allowed j q p) (m : Nat) (live : T.live (phase (m+w.length)) t q) :
    T.live (phase m) s q ∧ ∀ v, T.value (phase m) s q = some v →
      ∃ u, T.value (phase (m+w.length)) t q = some u ∧
        v + score a b w.length (countWord w) ≤ u := by
  induction path generalizing m with
  | nil =>
    exact ⟨live, fun v eq => ⟨v,eq,by simp [score,countWord]⟩⟩
  | @cons s t u p w edge _ ih =>
    have hp := inside p (by simp)
    have rest : ∀ r ∈ w, Allowed j q r :=
      fun r hr => inside r (List.mem_cons.mpr (.inr hr))
    have len : m + (p :: w).length = m+1 + w.length := by simp; omega
    rw [len] at live ⊢
    obtain ⟨next,advance⟩ := ih rest (m+1) live
    have change := (layers m).2.2.2
    rw [change] at next advance
    refine ⟨T.backward _ _ _ _ _ (layers m).1 budget hp edge next, ?_⟩
    intro v eq
    obtain ⟨y,yval,le⟩ := T.step _ _ _ _ _ _ (layers m).1 budget hp edge next eq
    obtain ⟨z,zval,upper⟩ := advance y yval
    refine ⟨z,zval,?_⟩
    rw [sumScore]
    omega

/-- The exact cut theorem supplies the path and a palette is read from
the board. There is no hypothesis about representing a family of boards. -/
theorem bound (T : Table j a b test B) {w : List (Pins 18)}
    (h : (rect 18 j).minimal w) (accept : test (phase w.length)) :
    score a b w.length (countWord w) ≤ B (phase w.length) := by
  obtain ⟨budget,s,t,start,stop,path⟩ := (LocalPath.exact_iff _ _).mp h
  have live := T.terminal _ _ _ (layers _).1 accept budget stop
  have inside : ∀ p ∈ w, Allowed j ((rect 18 j).seen w) p :=
    fun p hp _ hc => ⟨p,hp,hc⟩
  obtain ⟨first,run⟩ := follow T budget path inside 0 (by simpa using live)
  have zero : phase 0 = 0 := by decide
  rw [zero] at first run
  rw [Nat.zero_add] at run
  obtain ⟨v,hv,pos⟩ := T.initial s _ budget start first
  obtain ⟨u,hu,upper⟩ := run v hv
  have cap := T.close _ t _ u (layers _).1 accept budget stop hu
  omega

/-- The two-colour table also checks the residue 3, where a separate
unconditional bound is known. -/
abbrev Two := Table 2 34 3 (fun i => 25 ≤ i ∧ i%2 = 1) Bridge.bound18

abbrev Three := Table 3 12 1 (fun i => 23 ≤ i ∧ i%2 = 1) (fun _ => -10)

theorem two (T : Two) {w : List (Pins 18)} (h : (rect 18 2).minimal w)
    (late : 25 ≤ w.length) (odd : w.length%2 = 1) :
    score 34 3 w.length (countWord w) ≤ Bridge.bound18 w.length := by
  have cap := bound T h (selected 25 _ (by decide) late odd)
  unfold Bridge.bound18 at cap ⊢
  rw [(layers w.length).2.1] at cap
  exact cap

theorem three (T : Three) {w : List (Pins 18)} (h : (rect 18 3).minimal w)
    (late : 23 ≤ w.length) (odd : w.length%2 = 1) :
    score 12 1 w.length (countWord w) ≤ -10 :=
  bound T h (selected 23 _ (by decide) late odd)

end Strip.PathCap
