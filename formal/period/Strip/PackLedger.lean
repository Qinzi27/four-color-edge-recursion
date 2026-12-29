import Strip.PackFees
import Strip.Settlement

/-!
# The two-colour charges with actual owners

The pairs of outer rows have a single owner each. Loose cells always
belong to their own row except on an entirely loose row, which retains
at least five tokens. Consequently all rows whose charge is small enough
for the local calculation may safely be counted before the transfers.
-/
namespace Strip.PackLedger
open Grid Allocation Prune Cells

variable {w : Board 18} {T P F : List (Point 18)} {y : Nat}

noncomputable def charge (w : Board 18) (T P F : List (Point 18)) (y : Nat) :=
  ((Total.tokens w T P F).filter (fun t => decide (zone w (owner w T t) = y))).length

private theorem partition (s : List (Token 18)) (g : Token 18 → Nat)
    (is : List Nat) (nd : is.Nodup) :
    (is.map (fun i => (s.filter (fun t => decide (g t = i))).length)).sum ≤ s.length := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    let test := fun t => decide (g t = i)
    have eq : (is.map (fun j => (s.filter (fun t => decide (g t = j))).length)) =
        (is.map (fun j => ((s.filter (fun t => !test t)).filter
          (fun t => decide (g t = j))).length)) := by
      apply List.map_congr_left
      intro j hj
      have ne : j ≠ i := by intro e; subst j; exact fresh hj
      have same : (fun t => decide (g t = j) && !test t) =
          (fun t => decide (g t = j)) := by
        funext t
        by_cases e : g t = j <;> simp [test,e,ne]
      rw [List.filter_filter,same]
    rw [List.map_cons,List.sum_cons,eq]
    exact Nat.le_trans (Nat.add_le_add_left (ih _ rest) _) (Nat.le_of_eq (partition_length test s))

theorem size (L : Incidence.Layout w T P F) :
    ((List.range' 1 (w.length-2)).map (charge w T P F)).sum ≤ Incidence.cost w T P F :=
  Nat.le_trans (partition _ _ _ (List.nodup_range' _)) (Total.size L)

private theorem own (lo : 1 ≤ y) (hi : y+1 < w.length) : zone w y = y := by
  unfold zone
  split
  · omega
  split <;> omega

theorem two (L : Incidence.Layout w T P F) (D : Chart.Data w T)
    (odd : w.length%2 = 1) (high : 5 ≤ w.length)
    (lo : 1 ≤ y) (hi : y+1 < w.length) : 2 ≤ charge w T P F y := by
  have ok : Pays w T y := by
    by_cases first : y=1
    · subst y; exact Ends.top (by decide) L.core high
    by_cases last : y=w.length-2
    · subst y; exact Ends.bottom (by decide) L.core high
    exact Settlement.middle (by decide) D odd (by omega) (by omega)
  obtain ⟨a,b,ne,va,vb,ea,eb⟩ := ok
  rw [own lo hi] at ea eb
  unfold charge
  apply Degree.card_le (s := [a,b]) (by simp [ne])
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact List.mem_filter.mpr ⟨Total.covers L va,by simp [ea]⟩
  · exact List.mem_filter.mpr ⟨Total.covers L vb,by simp [eb]⟩

theorem five (L : Incidence.Layout w T P F) (lo : 1 ≤ y)
    (hi : y+1 < w.length) (all : EmptyRow w T y) : 5 ≤ charge w T P F y := by
  let make := fun i : Fin 18 => Token.loose (y,i) false
  let items := [make 2,make 3,make 4,make 5,make 6]
  have nd : items.Nodup := by simp [items,make]
  unfold charge
  apply Degree.card_le nd
  intro x hx
  have spec : ∃ i : Fin 18, x = make i ∧ i.val ≠ 0 ∧ i.val ≠ 1 := by
    simp only [items,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,rfl,by decide,by decide⟩
    · exact ⟨3,rfl,by decide,by decide⟩
    · exact ⟨4,rfl,by decide,by decide⟩
    · exact ⟨5,rfl,by decide,by decide⟩
    · exact ⟨6,rfl,by decide,by decide⟩
  obtain ⟨i,rfl,a,b⟩ := spec
  exact List.mem_filter.mpr ⟨Total.covers L (a := make i) (all i),
    by simp [make,owner,all,a,b,own lo hi]⟩

theorem raw (L : Incidence.Layout w T P F) (lo : 1 ≤ y) (hi : y+1 < w.length)
    {k : Nat} (small : k ≤ 4) (low : charge w T P F y ≤ k) :
    Transfers.rows w T P F y ≤ k := by
  have good : ¬ EmptyRow w T y := fun empty => by have := five L lo hi empty; omega
  have same (t : Token 18) (e : Transfers.row t = y) : zone w (owner w T t) = y := by
    have equal : owner w T t = y := by
      cases t with
      | rim x => exact e
      | bend z x => exact e
      | extra z => exact e
      | loose x b =>
        change x.1 = y at e
        simp [owner,e,good]
    rw [equal]; exact own lo hi
  let test := fun t => decide (zone w (owner w T t) = y)
  let row := fun t : Token 18 => decide (Transfers.row t = y)
  have conform : (fun t => row t && test t) = row := by
    funext t
    by_cases e : Transfers.row t = y
    · simp [test,row,same t e,e]
    · simp [row,e]
  have bound := List.length_filter_le row ((Total.tokens w T P F).filter test)
  rw [List.filter_filter,conform] at bound
  exact Nat.le_trans bound low

private theorem emptyAt (L : Incidence.Layout w T P F) (hi : y < w.length)
    (far : ∀ p ∈ T, p.1 + 1 < y ∨ y+1 < p.1) : EmptyRow w T y := by
  intro i
  refine ⟨⟨Band.existsCell hi i,?_⟩,?_⟩
  · intro mark
    obtain ⟨p,hp,adj⟩ := L.core.dominates _ mark
    have := far p hp
    rcases adj with (⟨u,_⟩|⟨u,_⟩)|(⟨u,_⟩|⟨u,_⟩) <;> omega
  · intro hit
    have := far (y,i) hit
    omega

/-- If the centre has no tree, a neighbouring row must be entirely loose.
Such a row cannot participate in a window with both neighbours cheap. -/
theorem tree (L : Incidence.Layout w T P F) (lo : 2 ≤ y) (hi : y+2 < w.length)
    (up : charge w T P F (y-1) ≤ 4) (down : charge w T P F (y+1) ≤ 4) :
    ∃ i, (y,i) ∈ T := by
  apply Classical.byContradiction
  intro no
  by_cases left : ∃ p ∈ T, p.1 < y
  · obtain ⟨p,hp,lt⟩ := left
    have low : EmptyRow w T (y+1) := by
      apply emptyAt L (by omega)
      intro q hq
      by_cases g : y ≤ q.1
      · obtain ⟨⟨a,i⟩,hit,e⟩ := Connected.rows L.core hp hq y (by omega) g
        change a = y at e
        subst a
        exact False.elim (no ⟨i,hit⟩)
      · omega
    have := five L (by omega) (by omega) low
    omega
  · have high : EmptyRow w T (y-1) := by
      apply emptyAt L (by omega)
      intro q hq
      have lb : y ≤ q.1 := Nat.le_of_not_gt (fun lt => left ⟨q,hq,lt⟩)
      by_cases eq : q.1 = y
      · exact False.elim (no ⟨q.2,by rw [←eq]; exact hq⟩)
      · omega
    have := five L (by omega) (by omega) high
    omega

end Strip.PackLedger
