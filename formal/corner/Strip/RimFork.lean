import Strip.CornerGrid

/-!
# A forbidden tree branch behind five boundary pins

Releasing the middle of three consecutive boundary pins forces its
neighbours to agree. In a three-site tree chain the two adjacent tree
sites therefore exclude a common colour. The pin across the chain from
the middle boundary pin must take this colour.
-/
namespace Strip.RimFork
open Grid Prune Cells Cost Strip.Core CornerCost CornerGrid
set_option maxHeartbeats 3500000
variable {w : Board} {T P F : Sites} {j : Nat} {x p q : Cell 18}

private theorem pinned (K : Critical w T) (hx : x ∈ T) (a : Touch x p)
    (inside : Here w p) (off : p ∉ T) : Marked w p := by
  apply Classical.byContradiction
  exact fun h => off (Tight.closed K hx a ⟨inside,h⟩)

private theorem fourth (a b c d u : Fin 4)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) :
    u = d := by omega

private theorem opposite (K : Critical w T) (h : (rect 18 j).minimal w)
    {l r a b : Cell 18} (tx : x ∈ T) (tl : l ∈ T) (tr : r ∈ T)
    (xp : Touch x p) (xl : Touch x l) (xr : Touch x r) (xq : Touch x q)
    (la : Touch l a) (rb : Touch r b) (pa : Touch p a) (pb : Touch p b)
    (lp : l ≠ p) (rp : r ≠ p) (lr : l ≠ r)
    (lq : l ≠ q) (rq : r ≠ q) (pq : p ≠ q)
    (wall : Border w p) (wa : Border w a) (wb : Border w b)
    {z : Fin 4} (atP : Marked w p) (atA : Marked w a)
    (atB : Placed w b z) (atQ : Marked w q) : Placed w q z := by
  obtain ⟨g,G⟩ := K.drop _ tx
  obtain ⟨c,pc⟩ := atP
  obtain ⟨d,ad⟩ := atA
  obtain ⟨u,qu⟩ := atQ
  have il := (other K tx l).mpr ⟨.inr tl,Ne.symm (apart xl)⟩
  have ir := (other K tx r).mpr ⟨.inr tr,Ne.symm (apart xr)⟩
  have ip : Inside w (T.erase x) p := .inl ⟨c,pc⟩
  have ia : Inside w (T.erase x) a := .inl ⟨d,ad⟩
  have ib : Inside w (T.erase x) b := .inl ⟨z,atB⟩
  have iq : Inside w (T.erase x) q := .inl ⟨u,qu⟩
  have e := G.edge _ _ ip ia pa
  have f := G.edge _ _ ip ib pb
  have A := G.border _ ia wa
  have B := G.border _ ib wb
  have C := G.border _ ip wall
  rw [G.pin _ _ pc,G.pin _ _ ad] at e
  rw [G.pin _ _ pc,G.pin _ _ atB] at f
  rw [G.pin _ _ ad] at A
  rw [G.pin _ _ atB] at B
  rw [G.pin _ _ pc] at C
  have same := Prune.frame h pc ad atB pa pb wall e f C A B
  have da : g a = z := (G.pin _ _ ad).trans same
  have db : g b = z := G.pin _ _ atB
  have ne {v t : Cell 18} (u' : Inside w (T.erase x) v) (v' : Inside w (T.erase x) t)
      (av : Touch x v) (bt : Touch x t) (no : v ≠ t) : g v ≠ g t :=
    fun eq => no (Tight.distinct K tx G u' v' av bt eq)
  have goal : g q = z := fourth (g l) (g r) (g p) z (g q)
    (ne il ir xl xr lr) (ne il ip xl xp lp)
    (fun eq => G.edge _ _ il ia la (eq.trans da.symm))
    (ne ir ip xr xp rp) (fun eq => G.edge _ _ ir ib rb (eq.trans db.symm))
    (fun eq => f ((G.pin _ _ pc).symm.trans eq))
    (Ne.symm (ne il iq xl xq lq)) (Ne.symm (ne ir iq xr xq rq)) (Ne.symm (ne ip iq xp xq pq))
  exact (show u = z from (G.pin _ _ qu).symm.trans goal) ▸ qu

abbrev Box := Nat → Nat → Cell 18

structure Rect (w : Board) (c : Box) : Prop where
  here : ∀ i k, 1 ≤ i → i ≤ 3 → 3 ≤ k → k ≤ 7 → Here w (c i k)
  wall : ∀ k, 3 ≤ k → k ≤ 7 → Border w (c 1 k)
  across : ∀ i k l, 1 ≤ i → i ≤ 3 → 3 ≤ k → k ≤ 7 → 3 ≤ l → l ≤ 7 →
    (k+1=l ∨ l+1=k) → Touch (c i k) (c i l)
  inward : ∀ i k, 1 ≤ i → i ≤ 2 → 3 ≤ k → k ≤ 7 → Touch (c i k) (c (i+1) k)
  diff : ∀ i k r l, 1 ≤ i → i ≤ 3 → 3 ≤ k → k ≤ 7 → 1 ≤ r → r ≤ 3 →
    3 ≤ l → l ≤ 7 → (i ≠ r ∨ k ≠ l) → c i k ≠ c r l
theorem branch (K : Critical w T) (h : (rect 18 j).minimal w)
    {c : Box} (R : Rect w c)
    (outer : ∀ i, 3 ≤ i → i ≤ 7 → c 1 i ∉ T ∧ c 2 i ∈ T)
    (inside : c 3 5 ∈ T) : False := by
  have pins (i : Nat) (l : 3 ≤ i) (u : i ≤ 7) : Marked w (c 1 i) :=
    pinned K (outer i l u).2 (flip (R.inward 1 i (by decide) (by decide) l u))
      (R.here 1 i (by decide) (by decide) l u) (outer i l u).1
  obtain ⟨z,mid⟩ := pins 5 (by decide) (by decide)
  have side (i k : Nat) (pos : (i=4 ∧ k=3) ∨ (i=6 ∧ k=7)) :
      Placed w (c 3 i) z := by
    have ix := (outer i (by omega) (by omega)).2
    have kt := (outer k (by omega) (by omega)).2
    have mt := (outer 5 (by decide) (by decide)).2
    have qq : Marked w (c 3 i) := by
      apply pinned K ix (R.inward 2 i (by decide) (by decide) (by omega) (by omega))
        (R.here 3 i (by decide) (by decide) (by omega) (by omega))
      intro tq
      apply Chart.square K ix mt tq inside
      · apply R.across <;> omega
      · apply R.inward <;> omega
      · apply R.inward <;> omega
      · apply R.across <;> omega
      · apply R.diff <;> omega
      · apply R.diff <;> omega
    refine opposite K h ix kt mt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pins i (by omega) (by omega)) (pins k (by omega) (by omega)) mid qq
    · apply Core.flip; apply R.inward <;> omega
    · apply R.across <;> omega
    · apply R.across <;> omega
    · apply R.inward <;> omega
    · apply Core.flip; apply R.inward <;> omega
    · apply Core.flip; apply R.inward <;> omega
    · apply R.across <;> omega
    · apply R.across <;> omega
    all_goals first | (apply R.diff <;> omega) | (apply R.wall <;> omega)
  have a := side 4 3 (by decide)
  have b := side 6 7 (by decide)
  obtain ⟨g,G⟩ := K.drop _ inside
  have eq := Tight.distinct K inside G (.inl ⟨z,a⟩) (.inl ⟨z,b⟩)
    (by apply R.across <;> decide) (by apply R.across <;> decide)
    ((G.pin _ _ a).trans (G.pin _ _ b).symm)
  exact (R.diff 3 4 3 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) eq

def ban (x : Bits) :=
  (∀ i, 3 ≤ i → i ≤ 7 → x 1 i = false ∧ x 2 i = true) → x 3 5 = false
private def coord (n : Nat) (v u sw : Bool) : Box :=
  if sw then fun i k => cell n v u k i else cell n v u

private theorem physical (big : 16 ≤ w.length) (v u sw : Bool) :
    Rect w (coord w.length v u sw) := by
  constructor
  · intro i k _ _ _ _
    have within : (coord w.length v u sw i k).1 < w.length := by
      cases sw <;> cases v <;> simp [coord,cell,yAt] <;> omega
    exact ⟨_,List.getElem?_eq_getElem within⟩
  · intro k _ _
    cases sw <;> cases v <;> cases u <;> simp [Border,coord,cell,yAt,xAt] <;> omega
  · intro i k l _ _ _ _ _ _ _
    cases sw <;> cases v <;> cases u <;>
      simp [Touch,Forward,coord,cell,yAt,xAt,Fin.ext_iff] <;> omega
  · intro i k _ _ _ _
    cases sw <;> cases v <;> cases u <;>
      simp [Touch,Forward,coord,cell,yAt,xAt,Fin.ext_iff] <;> omega
  · intro i k r l _ _ _ _ _ _ _ _ _ eq
    cases sw <;> cases v <;> cases u <;> simp [coord,cell,yAt,xAt,Fin.ext_iff] at eq <;> omega

theorem both (L : Incidence.Layout w T P F) (h : (rect 18 j).minimal w)
    (big : 16 ≤ w.length) (v u : Bool) :
    ban (mark w.length T v u) ∧ ban (fun i k => mark w.length T v u k i) := by
  constructor
  · unfold ban
    simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
    intro hyp o
    apply branch L.core h (physical big v u false) _ o.2.2
    intro i lo hi
    have d := hyp i lo hi
    exact ⟨fun t => d.1 ⟨by decide,by omega,t⟩,d.2.2.2⟩
  · unfold ban
    simp only [mark,decide_eq_true_eq,decide_eq_false_iff_not]
    intro hyp o
    apply branch L.core h (physical big v u true) _ o.2.2
    intro i lo hi
    have d := hyp i lo hi
    exact ⟨fun t => d.1 ⟨by omega,by decide,t⟩,d.2.2.2⟩

end Strip.RimFork
