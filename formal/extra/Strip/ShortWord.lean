import Strip.Truncate

namespace Strip.ShortWord
open Truncate

set_option maxHeartbeats 1000000

variable {l r : Letters} {p : Nat → Bool}

theorem allOf {P : Nat → Prop} {n : Nat} (h : ∀ i, i < n → P i) : all P n := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    exact ⟨ih (fun i low => h i (by omega)),h n (by omega)⟩

theorem fromAll {P : Nat → Prop} {n i : Nat} (h : all P n) (hi : i < n) : P i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all] at h
    by_cases same : i = n
    · exact same.symm ▸ h.2
    · exact ih h.1 (by omega)

def Together (l r : Letters) (p : Nat → Bool) (a b c d : Nat) : Prop :=
  a < 13 ∧ b < 13 ∧ c < 13 ∧ d < 13 ∧
  ok l r p 1 a ∧ ok l r p 2 b ∧ ok l r p 3 c ∧ ok l r p 4 d ∧
  fits l r 1 2 a b ∧ fits l r 2 3 b c ∧ fits l r 3 4 c d

theorem choose (h : input l r p) : ∃ a b c d, Together l r p a b c d := by
  classical
  let g1 (a : Nat) := ok l r p 1 a
  let g2 (b : Nat) := ∃ a, a < 13 ∧ g1 a ∧ ok l r p 2 b ∧ fits l r 1 2 a b
  let g3 (c : Nat) := ∃ b, b < 13 ∧ g2 b ∧ ok l r p 3 c ∧ fits l r 2 3 b c
  let g4 (d : Nat) := ∃ c, c < 13 ∧ g3 c ∧ ok l r p 4 d ∧ fits l r 3 4 c d
  let visit : Reach := fun i x =>
    if i = 1 then decide (g1 x) else if i = 2 then decide (g2 x) else
    if i = 3 then decide (g3 x) else decide (g4 x)
  apply Classical.byContradiction
  intro bad
  apply cross l r p visit h
  · exact allOf (fun _ _ ok => decide_eq_true ok)
  · apply allOf
    intro a ha yes
    have seen : g1 a := of_decide_eq_true yes
    exact allOf (fun _ _ ok fit => decide_eq_true (show g2 _ from ⟨a,ha,seen,ok,fit⟩))
  · apply allOf
    intro b hb yes
    have seen : g2 b := of_decide_eq_true yes
    exact allOf (fun _ _ ok fit => decide_eq_true (show g3 _ from ⟨b,hb,seen,ok,fit⟩))
  · apply allOf
    intro c hc yes
    have seen : g3 c := of_decide_eq_true yes
    exact allOf (fun _ _ ok fit => decide_eq_true (show g4 _ from ⟨c,hc,seen,ok,fit⟩))
  · apply allOf
    intro d hd
    change decide (g4 d) = false
    apply decide_eq_false
    rintro ⟨c,hc,⟨b,hb,⟨a,ha,u,v,x⟩,w,y⟩,z,t⟩
    exact bad ⟨a,b,c,d,ha,hb,hc,hd,u,v,w,z,x,y,t⟩

theorem pick_bounds (c t : Nat) (h : t ≤ 12) : pick c t ≤ 14 ∧ pick c t % 2 = t % 2 := by
  unfold pick
  split
  · split
    · omega
    · split <;> omega
  · split <;> omega

theorem start (c : Nat) : pick c 0 = 0 := by simp [pick]

theorem finish (c : Nat) (h : c < 13) : pick c 12 = 14 := by
  unfold pick; split <;> simp_all <;> omega

theorem get_eq (l : Letters) (t i : Nat) (h : t ≤ 14) : get l t i = l t i := by
  have bound : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 := by omega
  rcases bound with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def fixed (l r : Letters) (i count : Nat) : Prop :=
  ∀ t, t < count → flip l r i t (t+1)

private theorem alternate (h : fixed l r i 14) {t : Nat} (ht : t ≤ 14) :
    (t % 2 = 0 → get l t i = get l 0 i ∧ get r t i = get r 0 i) ∧
    (t % 2 = 1 → get l t i = get r 0 i ∧ get r t i = get l 0 i) := by
  induction t with
  | zero => exact ⟨fun _ => ⟨rfl,rfl⟩,by simp⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := h t (by omega)
    obtain ⟨e,f⟩ := ih (by omega)
    constructor
    · intro p
      obtain ⟨x,y⟩ := f (by omega)
      exact ⟨b.symm.trans y,a.symm.trans x⟩
    · intro p
      obtain ⟨x,y⟩ := e (by omega)
      exact ⟨b.symm.trans y,a.symm.trans x⟩

theorem stable (h : fixed l r i 14) (c t : Nat) (ht : t < 12) :
    flip l r i (pick c t) (pick c (t+1)) := by
  obtain ⟨a,p⟩ := pick_bounds c t (by omega)
  obtain ⟨b,q⟩ := pick_bounds c (t+1) (by omega)
  have x := alternate h a
  have y := alternate h b
  by_cases ev : t % 2 = 0
  · obtain ⟨u,v⟩ := x.1 (by omega)
    obtain ⟨k,m⟩ := y.2 (by omega)
    exact ⟨u.trans m.symm,v.trans k.symm⟩
  · obtain ⟨u,v⟩ := x.2 (by omega)
    obtain ⟨k,m⟩ := y.1 (by omega)
    exact ⟨u.trans m.symm,v.trans k.symm⟩

theorem sameChanges {i c : Nat} (good : ok l r p i c) :
    fixed l r i 14 ↔ ∀ t, t < 12 → flip l r i (pick c t) (pick c (t+1)) := by
  refine ⟨fun h => stable h c,?_⟩
  intro allNew t ht
  exact fromAll (P:=fun u => flip l r i u (u+1)) (good.2 (allOf allNew)) ht

end Strip.ShortWord
