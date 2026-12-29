import Strip.MiddleCharge

/-!
# Four disjoint charges on a board of height at least 82

Each eleven-row end is extended through row 19, counted from that end.
The two middle windows start at the zero-based indices 19 and 41. They
end at 41 and 63, respectively, leaving at least nineteen rows below.
-/
namespace Strip.LongCharge
open Grid Prune Cells CornerGrid Incidence SevenCornerGrid

variable {w : Board} {T P F : Sites}

/-- A lower bound witnessed by a list of distinct sites in [a,b). -/
private def Piece (w : Board) (T : Sites) (a b p : Nat) : Prop :=
  ∃ s : Sites, s.Nodup ∧ (∀ x ∈ s, a ≤ x.1 ∧ x.1 < b) ∧ p ≤ SixCuts.bill w T s

private theorem join {a b c p q : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (left : Piece w T a b p) (right : Piece w T b c q) :
    Piece w T a c (p+q) := by
  obtain ⟨s,ns,rs,ps⟩ := left
  obtain ⟨t,nt,rt,pt⟩ := right
  refine ⟨s ++ t, List.nodup_append.mpr ⟨ns,nt,?_⟩, ?_, ?_⟩
  · rintro x hx y hy rfl
    exact Nat.not_lt_of_ge (rt _ hy).1 (rs _ hx).2
  · intro x mem
    rcases List.mem_append.mp mem with h | h
    · exact ⟨(rs _ h).1,Nat.lt_of_lt_of_le (rs _ h).2 bc⟩
    · exact ⟨Nat.le_trans ab (rt _ h).1,(rt _ h).2⟩
  · rw [SixCuts.append]
    exact Nat.add_le_add ps pt

private theorem endPiece (big : 82 ≤ w.length) (v : Bool)
    (floor : 12 ≤ CapEndCost.cost w T v)
    (extra : CapEndCost.cost w T v ≤ 13 →
      ∃ i, 12 ≤ i ∧ i ≤ 19 ∧ ∃ x z : Cell 18,
        x.1 = yAt w.length v i ∧ z.1 = yAt w.length v i ∧ x ≠ z ∧
        0 < TurnFee.sharp w T x ∧ 0 < TurnFee.sharp w T z)
    (a b : Nat) (box : ∀ i, 1 ≤ i → i ≤ 19 →
      a ≤ yAt w.length v i ∧ yAt w.length v i < b) : Piece w T a b 14 := by
  have nd : (side w.length v).Nodup := by
    have sep := List.nodup_append.mp
      (show (side w.length false ++ side w.length true).Nodup from disjoint (by omega))
    cases v
    · exact sep.1
    · exact sep.2.1
  have inside (x : Cell 18) (mem : x ∈ side w.length v) : a ≤ x.1 ∧ x.1 < b := by
    obtain ⟨i,lo,hi,e⟩ := CapEndCost.rowOfSide mem
    rw [e]
    exact box i lo (by omega)
  by_cases enough : 14 ≤ CapEndCost.cost w T v
  · exact ⟨_,nd,inside,enough⟩
  obtain ⟨i,lo,hi,x,z,hx,hz,diff,px,pz⟩ := extra (by omega)
  have fresh (y : Cell 18) (eq : y.1 = yAt w.length v i) : y ∉ side w.length v := by
    intro mem
    obtain ⟨j,jl,jh,e⟩ := CapEndCost.rowOfSide mem
    cases v <;> simp [yAt] at e eq <;> omega
  refine ⟨[x,z] ++ side w.length v, List.nodup_append.mpr ⟨by simp [diff],nd,?_⟩, ?_, ?_⟩
  · rintro y hy t ht rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact fresh _ hx ht
    · exact fresh _ hz ht
  · intro y mem
    rcases List.mem_append.mp mem with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · rw [hx]
        exact box i (by omega) hi
      · rw [hz]
        exact box i (by omega) hi
    · exact inside y h
  · rw [SixCuts.append]
    have paid : 2 ≤ SixCuts.bill w T [x,z] := by
      simp only [SixCuts.bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    exact Nat.add_le_add paid floor

private theorem window (a : Nat)
    (hit : ∃ x : Cell 18, a ≤ x.1 ∧ x.1 < a+22 ∧
      ∃ z : Cell 18, a ≤ z.1 ∧ z.1 < a+22 ∧
        2 ≤ TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z)) :
    Piece w T a (a+22) 2 := by
  obtain ⟨x,lx,hx,z,lz,hz,pay⟩ := hit
  by_cases e : z = x
  · refine ⟨[x], by simp, ?_, ?_⟩
    · intro y h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨lx,hx⟩
    · simpa [SixCuts.bill,e] using pay
  · refine ⟨[x,z], by simp [Ne.symm e], ?_, ?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨lx,hx⟩
      obtain rfl := List.mem_singleton.mp h
      exact ⟨lz,hz⟩
    · simpa [SixCuts.bill,e] using pay

theorem full (L : Layout w T P F) (big : 82 ≤ w.length)
    (floor : ∀ v, 12 ≤ CapEndCost.cost w T v)
    (ends : ∀ v, CapEndCost.cost w T v ≤ 13 →
      ∃ i, 12 ≤ i ∧ i ≤ 19 ∧ ∃ x z : Cell 18,
        x.1 = yAt w.length v i ∧ z.1 = yAt w.length v i ∧ x ≠ z ∧
        0 < TurnFee.sharp w T x ∧ 0 < TurnFee.sharp w T z)
    (hit : ∀ a, 19 ≤ a → a+22+19 ≤ w.length →
      ∃ x : Cell 18, a ≤ x.1 ∧ x.1 < a+22 ∧
        ∃ z : Cell 18, a ≤ z.1 ∧ z.1 < a+22 ∧
          2 ≤ TurnFee.sharp w T x + (if z=x then 0 else TurnFee.sharp w T z)) :
    32 ≤ RowLedger.total w T + 2 := by
  have top := endPiece big false (floor false) (ends false) 0 19
    (by intro i lo hi; simp [yAt]; omega)
  have bot := endPiece big true (floor true) (ends true) 63 w.length
    (by intro i lo hi; simp [yAt]; omega)
  have first := window 19 (hit 19 (by decide) (by omega))
  have second := window 41 (hit 41 (by decide) (by omega))
  have middle : Piece w T 19 63 4 := join (by decide) (by decide) first second
  have upto : Piece w T 0 63 18 := join (by decide) (by decide) top middle
  have all : Piece w T 0 w.length 32 := join (by decide) (by omega) upto bot
  obtain ⟨s,nd,range,pay⟩ := all
  exact Nat.le_trans pay (TurnFee.sharpBound L s nd (fun z h => (range z h).2))

end Strip.LongCharge
