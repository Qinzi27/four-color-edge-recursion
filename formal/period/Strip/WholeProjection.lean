import Strip.Covered
import Strip.WholeBudget
import Strip.ReleasePair
import Strip.InteriorCuts

/-! The four corners, all cuts and all probes use one common tree.
This interface contains no solver result. -/
namespace Strip.WholeProjection
open Grid Prune CornerGrid LocalNine WholeBudget ReleasePair TwentyChecks
set_option maxHeartbeats 2000000

structure Conditions (w : Board) (T : Sites) (C : Palette w T)
    (g : Cell 18 → Sheet) (v u : Bool) : Prop where
  distinct : T.Nodup
  inside : ∀ x ∈ T, Here w x
  corners : ∀ x ∈ T, ¬ ((x.1 = 0 ∨ x.1 + 1 = w.length) ∧
    (x.2.val = 0 ∨ x.2.val + 1 = 18))
  horizontal : ∀ i : Nat, 2 ≤ i → i+2 ≤ w.length →
    ∃ j : Fin 18, (i-1,j) ∈ T ∧ (i,j) ∈ T
  vertical : ∀ (j : Nat) (_lo : 2 ≤ j) (_hi : j ≤ 16),
    ∃ r, r < w.length ∧ (r,⟨j-1,by omega⟩) ∈ T ∧ (r,⟨j,by omega⟩) ∈ T
  sums : Bounds (WholeBudget.half w T v u) (WholeBudget.half w T v (!u))
    (WholeBudget.half w T (!v) u) (WholeBudget.half w T (!v) (!u)) (center w T)
  squares : ∀ r s : Bool, 6 ≤ inner (mark w.length T r s)
  releases : Reads w T C.pin g
  samples : ∀ r s : Bool, let z := cell w.length r s
    Test w T C.pin g (z 8 1) (z 7 1) ∧ Test w T C.pin g (z 7 16) (z 7 15)

def Feasible (m : Nat) : Prop :=
  ∃ (w : Board) (T : Sites) (C : Palette w T) (g : Cell 18 → Sheet) (v u : Bool),
    w.length = m ∧ Conditions w T C g v u

theorem project (m : Nat) (big : 23 ≤ m) (p : attained 18 3 m (12*m-9)) : Feasible m := by
  obtain ⟨w,len,h,count⟩ := p
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  obtain ⟨v,u,S,A⟩ := WholeBudget.project L h (by omega) (by omega)
  obtain ⟨C,g,R⟩ := ReleasePair.project L h (by omega)
  obtain ⟨a,b⟩ := InteriorCuts.cuts h L (by omega) (by omega)
  exact ⟨w,T,C,g,v,u,len,L.core.nd,fun x t => (L.core.sub x t).1,
    fun _ t => Tight.noCorner L.core t,a,b,S,A,R,R.samples (by omega)⟩

theorem thirteenOf (stop : ∀ m ∈ low, ¬ Feasible m) : thirteen = true := by
  apply List.all_eq_true.mpr
  intro m mem
  have e := low_iff.mp mem
  exact (one 9).mpr fun p => stop m mem (project m (by omega) p)

theorem all38 (stop : ∀ m ∈ 23 :: low, ¬ Feasible m) : AnchorCheck.tests 37 = true := by
  rw [← original,twenty,Bool.and_eq_true,Covered.reduced]
  exact ⟨thirteenOf fun m h => stop m (List.mem_cons_of_mem 23 h),
    (one 9).mpr fun p => stop 23 (by simp) (project 23 (by decide) p)⟩

end Strip.WholeProjection
