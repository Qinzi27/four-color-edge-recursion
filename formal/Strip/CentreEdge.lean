import Strip.TightCap
import Strip.EndLedger

/-!
# Where the tree crosses the two central columns

The fee bound forces tree sites within one column of either side.
A path between them crosses the cut after column eight in zero-based
coordinates. A horizontal edge belongs to a run with distinct left
and right endpoints, each of which uses a unit of the ledger. Since
the middle rows share at most one unit, the crossing must be in an
eight-row end region.
-/
namespace Strip.CentreEdge

open Grid Prune Cells RowLedger CornerGrid TreeCount TightCap
set_option maxHeartbeats 1000000

variable {w : Board} {T P F : Sites} {x : Cell 18}

/-- If an entire column has no tree site or contact, then every row
contributes at least two units, contrary to the total fee. -/
private theorem nearColumn (big : 23 ≤ w.length) (cheap : total w T ≤ 23)
    (i : Fin 18) : ∃ x ∈ T, x.2.val ≤ i.val+1 ∧ i.val ≤ x.2.val+1 := by
  apply Classical.byContradiction
  intro no
  have two (t : Nat) : 2 ≤ row w T t := by
    have out : (t,i) ∉ T := fun h => no ⟨(t,i),h,by simp⟩
    have zero : degree T (t,i) = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨ty,step⟩ := List.mem_filter.mp hy
      have e := (adjacent_iff _ _).mp step
      simp only [Touch,Forward,Fin.ext_iff] at e
      exact no ⟨y,ty,by omega⟩
    have bound := fee_le w T t i
    rw [fee,if_neg out,if_pos zero] at bound
    exact bound
  have many (ts : List Nat) : 2 * ts.length ≤ (ts.map (row w T)).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have a := two t
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have bound := many (List.range w.length)
  rw [List.length_range] at bound
  unfold total at cheap
  omega

/-- The sign b chooses which end of the run to find. The distance
to the chosen side decreases strictly whenever there is a further step. -/
private theorem endpoint (L : Incidence.Layout w T P F)
    (hx : x ∈ T) (edge : 0 < hor T x) (b : Bool) :
    ∃ z ∈ T, z.1 = x.1 ∧ hor T z = 1 ∧
      ∀ y ∈ T.filter (lr z), decide (y.2.val < z.2.val) = b := by
  induction index : (if b then 17-x.2.val else x.2.val) using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases step : ∃ y ∈ T.filter (lr x), decide (y.2.val < x.2.val) ≠ b
    · obtain ⟨y,hy,go⟩ := step
      obtain ⟨ty,e⟩ := List.mem_filter.mp hy
      obtain ⟨row,near⟩ := of_decide_eq_true e
      have next : 0 < hor T y := List.length_pos_iff_exists_mem.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true ⟨row.symm,near.symm⟩⟩⟩
      have lt : (if b then 17-y.2.val else y.2.val) < d := by
        cases b <;> simp at go index ⊢ <;> omega
      rw [← row]
      exact ih _ lt ty next rfl
    have dir (y : Cell 18) (hy : y ∈ T.filter (lr x)) :
        decide (y.2.val < x.2.val) = b :=
      Classical.byContradiction (fun h => step ⟨y,hy,h⟩)
    obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp edge
    have one : hor T x ≤ 1 := by
      apply Degree.card_le (t:=[y]) (Cells.filtered _ _ L.core.nd)
      intro z hz
      have dy := dir y hy
      have dz := dir z hz
      have ey := of_decide_eq_true (List.mem_filter.mp hy).2
      have ez := of_decide_eq_true (List.mem_filter.mp hz).2
      apply List.mem_singleton.mpr
      apply Prod.ext (ez.1.trans ey.1.symm)
      apply Fin.ext
      cases b <;> simp at dy dz <;> omega
    exact ⟨x,hx,rfl,by omega,dir⟩

private theorem twoTips (L : Incidence.Layout w T P F) {t : Nat} {i j : Fin 18}
    (adj : i.val+1=j.val) (tx : (t,i) ∈ T) (ty : (t,j) ∈ T) :
    ∃ a ∈ T, ∃ b ∈ T, a.1=t ∧ b.1=t ∧ a ≠ b ∧ hor T a=1 ∧ hor T b=1 := by
  have edge : 0 < hor T (t,i) := List.length_pos_iff_exists_mem.mpr
    ⟨(t,j),List.mem_filter.mpr ⟨ty,decide_eq_true ⟨rfl,.inr adj⟩⟩⟩
  obtain ⟨a,ha,ar,pa,left⟩ := endpoint L tx edge false
  obtain ⟨b,hb,br,pb,right⟩ := endpoint L tx edge true
  refine ⟨a,ha,b,hb,ar,br,?_,pa,pb⟩
  intro eq
  subst b
  obtain ⟨z,hz⟩ := List.length_pos_iff_exists_mem.mp (show 0 < hor T a by omega)
  exact Bool.noConfusion ((left z hz).symm.trans (right z hz))

private theorem bridge (L : Incidence.Layout w T P F)
    (big : 23 ≤ w.length) (cheap : total w T ≤ 23) :
    ∃ t, t < w.length ∧ (t,8) ∈ T ∧ (t,9) ∈ T := by
  obtain ⟨x,hx,a,_⟩ := nearColumn big cheap 0
  obtain ⟨y,hy,_,b⟩ := nearColumn big cheap 17
  change x.2.val ≤ 1 at a
  change 17 ≤ y.2.val+1 at b
  obtain ⟨⟨t,i⟩,⟨s,j⟩,tx,ty,small,large,step⟩ :=
    Connected.crossing L.core (fun z => z.2.val ≤ 8) hx hy (by omega) (by omega)
  simp only [Touch,Forward,Fin.ext_iff] at step small large
  have ei : i = 8 := Fin.ext (by change i.val = 8; omega)
  have ej : j = 9 := Fin.ext (by change j.val = 9; omega)
  have same : t = s := by omega
  obtain ⟨r,get⟩ := (L.core.sub _ tx).1
  have valid : t < w.length := (List.getElem?_eq_some_iff.mp get).choose
  exact ⟨t,valid,ei ▸ tx,by rw [same,← ej]; exact ty⟩

private theorem outside (L : Incidence.Layout w T P F)
    (S : Sites) (pay : ∀ z ∈ T, hor T z = 1 → z ∈ S)
    (bound : (S.filter (fun z => decide (8 ≤ z.1 ∧ z.1 + 8 < w.length))).length ≤ 1)
    (t : Nat) (lo : 8 ≤ t) (hi : t+8 < w.length) (i j : Fin 18)
    (adj : i.val+1=j.val) (tx : (t,i) ∈ T) (ty : (t,j) ∈ T) : False := by
  obtain ⟨a,ha,b,hb,ar,br,ne,pa,pb⟩ := twoTips L adj tx ty
  have nd : [a,b].Nodup := by simp [ne]
  have two : 2 ≤ (S.filter (fun z => decide (8 ≤ z.1 ∧ z.1 + 8 < w.length))).length := by
    apply Degree.card_le nd
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact List.mem_filter.mpr ⟨pay _ ha pa,decide_eq_true (by omega)⟩
    · rw [List.mem_singleton.mp h]
      exact List.mem_filter.mpr ⟨pay _ hb pb,decide_eq_true (by omega)⟩
  omega

private theorem fromEnds (L : Incidence.Layout w T P F)
    (big : 23 ≤ w.length) (cheap : total w T ≤ 23)
    (avoid : ∀ t : Nat, 8 ≤ t → t+8 < w.length → (t,8) ∈ T → (t,9) ∈ T → False) :
    ∃ v : Bool, ∃ i, 1 ≤ i ∧ i ≤ 8 ∧ cell w.length v false i 9 ∈ T ∧
      cell w.length v false i 10 ∈ T := by
  obtain ⟨t,valid,tx,ty⟩ := bridge L big cheap
  by_cases left : t < 8
  · refine ⟨false,t+1,by omega,by omega,?_,?_⟩
    · change (t+1-1,8) ∈ T
      simpa using tx
    · change (t+1-1,9) ∈ T
      simpa using ty
  have short : w.length ≤ t+8 := Nat.le_of_not_gt (fun e => avoid t (by omega) e tx ty)
  have eq : w.length-(w.length-t) = t := by omega
  refine ⟨true,w.length-t,by omega,by omega,?_,?_⟩
  · change (w.length-(w.length-t),8) ∈ T
    rwa [eq]
  · change (w.length-(w.length-t),9) ∈ T
    rwa [eq]

/-- A horizontal edge cannot occur in the rows outside the two
eight-row end regions. -/
theorem noMiddle (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 23)
    (t : Nat) (lo : 8 ≤ t) (hi : t+8 < w.length) (i j : Fin 18)
    (adj : i.val+1=j.val) (tx : (t,i) ∈ T) (ty : (t,j) ∈ T) : False :=
  outside L (EndLedger.remaining w T P F) (fun _ hx e => EndLedger.edgeFee L hx e)
    (EndLedger.middle L h big many cheap) t lo hi i j adj tx ty

/-- The end can be reflected so the crossing is visible among the
first eight rows. Columns nine and ten here use inward coordinates. -/
theorem cross (L : Incidence.Layout w T P F) (h : (rect 18 3).minimal w)
    (big : 23 ≤ w.length) (many : 72 < countWord w) (cheap : total w T ≤ 23) :
    ∃ v : Bool, ∃ i, 1 ≤ i ∧ i ≤ 8 ∧ cell w.length v false i 9 ∈ T ∧
      cell w.length v false i 10 ∈ T :=
  fromEnds L big cheap (fun t lo hi => noMiddle L h big many cheap t lo hi 8 9 rfl)

end Strip.CentreEdge
