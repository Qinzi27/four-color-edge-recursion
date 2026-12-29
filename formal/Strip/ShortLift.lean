import Strip.ChainPanel
import Strip.RampPathWords

/-!
# Passing between actual colours and integer heights

The three letters are the three successors of the omitted colour,
cyclically modulo four. A normalized symbol gives an ordered pair of
distinct letters. Consecutive equal unordered pairs must be swaps,
since equality of the first letters is forbidden. This identifies the
change flags used for terminal fillings with changes of the integer lift.
-/
namespace Strip.ShortLift

open RampPath.Words
open HeightRamp (actual)

set_option maxHeartbeats 2000000

private def colour (α : Fin 4) (i : Nat) : Fin 4 :=
  ⟨(α.val+i+1)%4,by omega⟩

private def decode (α : Fin 4) (s : Nat × Nat) :=
  (colour α s.1,colour α s.2)

/-- The finite verification here concerns one symbol, not a panel. -/
private theorem symbol (α : Fin 4) (t : Nat) (i : Fin 6) :
    let s := actual t i.val
    s.1 < 3 ∧ s.2 < 3 ∧ s.1 ≠ s.2 ∧
      α ≠ (decode α s).1 ∧ α ≠ (decode α s).2 := by
  have table : ∀ a : Fin 4, ∀ u : Fin 2, ∀ j : Fin 6,
      let s := actual u.val j.val
      s.1 < 3 ∧ s.2 < 3 ∧ s.1 ≠ s.2 ∧
        a ≠ (decode a s).1 ∧ a ≠ (decode a s).2 := by decide +kernel
  simpa only [act] using table α ⟨t%2,by omega⟩ i

private theorem encode (α : Fin 4) (t : Nat) (a b : Fin 4)
    (ne : a ≠ b) (ha : α ≠ a) (hb : α ≠ b) :
    ∃ i : Fin 6, decode α (actual t i.val) = (a,b) := by
  have table : ∀ c : Fin 4, ∀ s : Fin 2, ∀ x y : Fin 4,
      x ≠ y → c ≠ x → c ≠ y → ∃ j : Fin 6,
        decode c (actual s.val j.val) = (x,y) := by decide +kernel
  simpa only [act] using table α ⟨t%2,by omega⟩ a b ne ha hb

private def idx (i : Nat) : Fin 6 := ⟨min i 5,by omega⟩
private def phase (p : ChainPanel.Phase) : RampPath.Phase := fun i => p (idx i)
private theorem fix (i : Fin 6) : idx i.val = i := Fin.ext (by simp only [idx]; omega)
private theorem val {i : Nat} (hi : i ≤ 5) : (idx i).val = i := by simp only [idx]; omega

private def read (α : Fin 4) (w : Word) : ChainPanel.Panel :=
  fun t i => decode α (pair w t i.val)

private theorem injective {α : Fin 4} {a b : Nat} (ha : a < 3) (hb : b < 3)
    (eq : colour α a = colour α b) : a = b := by
  simp only [Fin.ext_iff,colour] at eq
  omega

variable {w : Word} {α : Fin 4} {n : Nat} {p : ChainPanel.Phase} {X : ChainPanel.Panel}

private theorem swap_iff (α : Fin 4) (w : Word) (t : Nat) (i : Fin 6) :
    swaps (pair w t i.val) (pair w (t+1) i.val) ↔
      read α w t i = (read α w (t+1) i).swap := by
  constructor
  · intro h
    unfold swaps at h
    rw [read,read,← h]
    rfl
  · intro eq
    have a := symbol α t (w t i.val)
    have b := symbol α (t+1) (w (t+1) i.val)
    apply Prod.ext
    · exact injective a.2.1 b.1 (congrArg Prod.snd eq)
    · exact injective a.1 b.2.1 (congrArg Prod.fst eq)

private theorem wordOf (h : ChainPanel.Valid α p X n) :
    ∃ w : Word, Valid (phase p) 5 n w ∧ ∀ t, t ≤ n → ∀ i, read α w t i = X t i := by
  have choose (t i : Nat) : ∃ j : Fin 6, t ≤ n →
      decode α (actual t j.val) = X t (idx i) := by
    by_cases le : t ≤ n
    · have a := h.alt (idx i)
      obtain ⟨j,hj⟩ := encode α t _ _ (a.distinct t le) (a.avoids t le).1 (a.avoids t le).2
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun e => False.elim (le e)⟩
  let w : Word := fun t i => Classical.choose (choose t i)
  have eq (t : Nat) (le : t ≤ n) (i : Fin 6) : read α w t i = X t i := by
    have e := Classical.choose_spec (choose t i.val) le
    exact e.trans (congrArg (X t) (fix i))
  have vertical (t i : Nat) (lt : t < n) (hi : i ≤ 5)
      (same : X t (idx i) = (X (t+1) (idx i)).swap) :
      swaps (pair w t i) (pair w (t+1) i) := by
    rw [← eq t (by omega),← eq (t+1) lt] at same
    have e := (swap_iff α w t (idx i)).mpr same
    rwa [val hi] at e
  refine ⟨w,⟨?_,?_,?_,?_⟩,eq⟩
  · intro t i le hi
    have a := h.across t le (idx i) (idx (i+1)) (by simp only [idx]; omega)
    rw [← eq t le,← eq t le] at a
    simp only [read,decode,val (show i ≤ 5 by omega),val (show i+1 ≤ 5 by omega)] at a
    exact fun e => a (congrArg (colour α) e)
  · intro t i lt hi
    have a := h.along t lt (idx i)
    rw [← eq t (by omega),← eq (t+1) lt] at a
    simp only [read,decode,val hi] at a
    exact ⟨fun e => a.1 (congrArg (colour α) e),fun e => a.2 (congrArg (colour α) e)⟩
  · intro t i lt hi frozen
    apply vertical t i lt hi
    rcases (h.alt (idx i)).fixed _ lt frozen with e|e
    · exact False.elim ((h.along _ lt (idx i)).1 (congrArg Prod.fst e))
    · exact e
  · intro t i lt side
    apply vertical t i lt (by omega)
    exact h.sides _ lt _ (by simp only [idx]; omega)

private theorem validOf (α : Fin 4) (h : Valid (phase p) 5 n w) :
    ChainPanel.Valid α p (read α w) n := by
  have bounds (t : Nat) (k : Fin 6) := symbol α t (w t k.val)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro t _
      have a := bounds t i
      exact fun e => a.2.2.1 (injective a.1 a.2.1 e)
    · intro t _
      exact (bounds t i).2.2.2
    · intro t lt frozen
      apply Or.inr
      apply (swap_iff _ _ _ _).mp
      apply h.freeze t i.val lt (by omega)
      rw [phase,fix]
      exact frozen
  · intro t le i j next
    have a := h.across t i.val le (by omega)
    rw [next] at a
    exact fun e => a (injective (bounds t i).2.1 (bounds t j).1 e)
  · intro t lt i
    have a := h.along t i.val lt (by omega)
    have b := bounds t i
    have c := bounds (t+1) i
    exact ⟨fun e => a.1 (injective b.1 c.1 e),fun e => a.2 (injective b.2.1 c.2.1 e)⟩
  · intro t lt i side
    exact (swap_iff _ _ _ _).mp (h.sides _ i.val lt (by omega))

private theorem flag (h : ChainPanel.Valid α p X n)
    (eq : ∀ t, t ≤ n → ∀ i, read α w t i = X t i) (i : Fin 6) :
    ChainRelease.Varied n (fun t => X t i) ↔ Varies w n i.val := by
  have iff (t : Nat) (lt : t < n) :
      ChainRelease.Same (X t i) (X (t+1) i) ↔
        swaps (pair w t i.val) (pair w (t+1) i.val) := by
    rw [swap_iff α,eq t (by omega),eq (t+1) lt]
    exact or_iff_right (fun e => (h.along t lt i).1 (congrArg Prod.fst e))
  exact ⟨fun ⟨t,lt,no⟩ => ⟨t,lt,mt (iff t lt).mpr no⟩,
    fun ⟨t,lt,no⟩ => ⟨t,lt,mt (iff t lt).mp no⟩⟩

/-- A shortening lemma on integer paths supplies the actual coloured
panel, with the original endpoints and the exact same set of varied groups. -/
theorem transport
    (compress : ∀ (p : RampPath.Phase) (A B : Int) (X : RampPath.Panel),
      RampPath.Band p 5 A B 0 14 X → ∃ Y, RampPath.Band p 5 A B 0 12 Y ∧
      (∀ i, i ≤ 5 → X 0 i = Y 0 i ∧ X 14 i = Y 12 i) ∧
      ∀ i, i ≤ 5 → (RampPath.Changes X 14 i ↔ RampPath.Changes Y 12 i))
    {α : Fin 4} {p : ChainPanel.Phase} {X : ChainPanel.Panel}
    (h : ChainPanel.Valid α p X 14) :
    ∃ Y, ChainPanel.Valid α p Y 12 ∧ ChainPanel.Equivalent X Y 14 12 := by
  obtain ⟨w,valid,readEq⟩ := wordOf h
  have source := valid.band
  obtain ⟨Z,target,both,keep⟩ := compress _ _ _ _ source
  have ok := validOf α (project_valid target)
  refine ⟨_,ok,?_,?_,?_,by decide⟩
  · intro i
    rw [← readEq 0 (by decide)]
    apply congrArg (decode α)
    apply pair_of_parity _ rfl
    unfold project
    rw [← (both i.val (by omega)).1,lift_code]
  · intro i
    rw [← readEq 14 (by decide)]
    apply congrArg (decode α)
    apply pair_of_parity _ (by decide)
    unfold project
    rw [← (both i.val (by omega)).2,lift_code]
  · intro i
    have a := project_varies source i.val (by omega)
    rw [right_inverse] at a
    rw [flag h readEq i,flag (w:=project Z) ok (fun _ _ _ => rfl) i,
      a,project_varies target _ (by omega)]
    exact keep _ (by omega)

end Strip.ShortLift
