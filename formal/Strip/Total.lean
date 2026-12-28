import Strip.Allocation

/-!
# Summing the local payments on an actual layout

List one token per rim contact and one per angle. A pin with positive
unused contact count supplies a single further token. Every free cell
outside the tree supplies two distinct tokens. The list may be shorter
than the full cost. Filtering by the zone of the owner separates the
payments of different zones.
-/

namespace Strip.Total

open Grid Prune Cells Allocation

variable {n : Nat} {w : Board n} {T P F : List (Point n)}

/-- Charges attributable to a single pin. We use at most one spare. -/
def perPin (T : List (Point n)) (z : Point n) : List (Token n) :=
  ((Angles.bends T z).map (Token.bend z)) ++
    (if 1 ≤ Angles.extra T z then [Token.extra z] else [])

def outside (T F : List (Point n)) : List (Point n) :=
  F.filter (fun x => !(decide (x ∈ T)))

def tokens (w : Board n) (T P F : List (Point n)) : List (Token n) :=
  (T.filter (Corners.rim w)).map Token.rim ++
    (P.flatMap (perPin T) ++
      ((outside T F).map (fun x => Token.loose x false) ++
       (outside T F).map (fun x => Token.loose x true)))

/-- Membership is sufficient. No assumption about the order of any
of the lists or a particular choice of a payment is made here. -/
theorem covers (L : Incidence.Layout w T P F) {a : Token n} (ok : Valid w T a) :
    a ∈ tokens w T P F := by
  unfold tokens
  cases a with
  | rim x =>
    change x ∈ T ∧ Border w x at ok
    obtain ⟨hx, side⟩ := ok
    have hr : x ∈ T.filter (Corners.rim w) :=
      List.mem_filter.mpr ⟨hx, (Corners.rim_iff w x).mpr side⟩
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hr, rfl⟩))
  | bend z x =>
    change Marked w z ∧ x ∈ Angles.bends T z at ok
    obtain ⟨hz, turn⟩ := ok
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_append.mpr
    apply Or.inl
    refine List.mem_flatMap.mpr ⟨z, (L.marks z).mpr hz, ?_⟩
    unfold perPin
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, turn, rfl⟩))
  | extra z =>
    change Marked w z ∧ 1 ≤ Angles.extra T z at ok
    obtain ⟨hz, pos⟩ := ok
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_append.mpr
    apply Or.inl
    refine List.mem_flatMap.mpr ⟨z, (L.marks z).mpr hz, ?_⟩
    unfold perPin
    rw [if_pos pos]
    exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  | loose x b =>
    change Free w x ∧ x ∉ T at ok
    obtain ⟨free, away⟩ := ok
    have mem : x ∈ outside T F :=
      List.mem_filter.mpr ⟨(L.free x).mpr free, by simp [away]⟩
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_append.mpr
    apply Or.inr
    apply List.mem_append.mpr
    cases b with
    | false => exact Or.inl (List.mem_map.mpr ⟨x, mem, rfl⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨x, mem, rfl⟩)

private theorem pin_length (T : List (Point n)) (z : Point n) :
    (perPin T z).length ≤ (Angles.bends T z).length + Angles.extra T z := by
  unfold perPin
  rw [List.length_append, List.length_map]
  by_cases pos : 1 ≤ Angles.extra T z
  · rw [if_pos pos]
    change (Angles.bends T z).length + 1 ≤ (Angles.bends T z).length + Angles.extra T z
    omega
  · rw [if_neg pos]
    change (Angles.bends T z).length + 0 ≤ (Angles.bends T z).length + Angles.extra T z
    omega

private theorem pin_total (T P : List (Point n)) :
    (P.flatMap (perPin T)).length ≤
      (P.map (fun z => (Angles.bends T z).length)).sum + (P.map (Angles.extra T)).sum := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons z P ih =>
    have one := pin_length T z
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

private theorem outside_length (L : Incidence.Layout w T P F) :
    (outside T F).length ≤ F.length - T.length := by
  let test := fun x => decide (x ∈ T)
  have sub : T.length ≤ (F.filter test).length := by
    apply Degree.card_le L.core.nd
    intro x mem
    exact List.mem_filter.mpr ⟨(L.free x).mpr (L.core.sub x mem), by simp [test, mem]⟩
  have total : (F.filter test).length + (outside T F).length = F.length :=
    Cells.partition_length test F
  omega

theorem size (L : Incidence.Layout w T P F) :
    (tokens w T P F).length ≤ Incidence.cost w T P F := by
  have pins : ∀ z, z ∈ P → Marked w z := fun z h => (L.marks z).mp h
  have lengths := pin_total T P
  have loose := outside_length L
  rw [Angles.cost L.core pins F]
  simp only [tokens, List.length_append, List.length_map]
  omega

/-- The hypothesis supplies two distinct tokens of each index from
one through k. Remove the final index and apply induction to the rest. -/
private theorem by_index (g : Token n → Nat) (k : Nat) (s : List (Token n))
    (pay : ∀ r : Nat, 0 < r → r ≤ k →
      ∃ a b : Token n, a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ g a = r ∧ g b = r) :
    2*k ≤ s.length := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let test := fun a => decide (g a = k+1)
    obtain ⟨a, b, ne, ha, hb, ea, eb⟩ := pay (k+1) (by omega) (by omega)
    have nd : [a,b].Nodup := by simp [ne]
    have sub (x : Token n) (mem : x ∈ [a,b]) : x ∈ s.filter test := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_filter.mpr ⟨ha, by simp [test, ea]⟩
      · exact List.mem_filter.mpr ⟨hb, by simp [test, eb]⟩
    have last : 2 ≤ (s.filter test).length := Degree.card_le nd sub
    have rest : 2*k ≤ (s.filter (fun x => !test x)).length := by
      apply ih
      intro r hr le
      obtain ⟨u, v, diff, mu, mv, eu, ev⟩ := pay r hr (by omega)
      have away : r ≠ k+1 := by omega
      exact ⟨u, v, diff, List.mem_filter.mpr ⟨mu, by simp [test, eu, away]⟩,
        List.mem_filter.mpr ⟨mv, by simp [test, ev, away]⟩, eu, ev⟩
    have total := Cells.partition_length test s
    omega

/-- There are m - 2 row groups. Rows 0 and 1 share index 1,
and the last two rows share index m - 2. -/
theorem bound (L : Incidence.Layout w T P F) (hm : 5 ≤ w.length)
    (paid : ∀ r : Nat, 0 < r → r+1 < w.length → Pays w T r) :
    2*w.length ≤ Incidence.cost w T P F + 4 := by
  let g := fun t => zone w (owner w T t)
  have low : 2 * (w.length - 2) ≤ (tokens w T P F).length := by
    apply by_index g
    intro r hr le
    have fixed : zone w r = r := by
      unfold zone
      split
      · omega
      · split <;> omega
    obtain ⟨a, b, ne, va, vb, ea, eb⟩ := paid r hr (by omega)
    exact ⟨a, b, ne, covers L va, covers L vb, ea.trans fixed, eb.trans fixed⟩
  have high := size L
  omega

end Strip.Total
