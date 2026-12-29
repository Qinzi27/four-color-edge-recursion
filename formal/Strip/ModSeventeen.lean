import Strip.EndTenBudget
import Strip.CleanBand

/-!
# Seventeen clean rows from a potential depending on the fee modulo three

A state consists of an actual prefix and three nonnegative credits.  If the
previously read suffix has fee B, we use the entry at r = B mod 3.  The gain
function G(B) = 4B + 7⌊B/3⌋ awards an extra seven units every third fee.
For a new row of fee c the increase is exactly 4c + 7⌊(r+c)/3⌋.  The finite
certificate below checks all three residues at every transition.

The scan starts at credit 16, so n ≤ 16 + 19⌊B/3⌋ + 4(B mod 3).  Trimming
the two ends leaves at most 17 units.  With excess e at least 1, the absence
of a clean interval of length 17 implies m + 19e ≤ 140 and hence m ≤ 121.
-/
namespace Strip.ModSeventeen
open WordBound

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev Node := List Nat × Nat × Nat × Nat

def credit (u : Node) : Nat → Nat
  | 0 => u.2.1
  | 1 => u.2.2.1
  | _ => u.2.2.2

def advance (u v : Node) (c r : Nat) : Bool :=
  decide (1 + credit v ((r+c)%3) ≤ credit u r + 4*c + 7*((r+c)/3))

def allowed (states : List Node) (u : Node) (c : Nat) : Bool :=
  ((blocked 17).any fun w => w.isPrefixOf (c :: u.1)) ||
    (states.any fun v => v.1.isPrefixOf (c :: u.1) &&
      (advance u v c 0 && advance u v c 1 && advance u v c 2))

def valid (states : List Node) : Bool :=
  states.all fun u => allowed states u 0 && allowed states u 1 && allowed states u 2

def start : Node := ([],16,16,16)

/--
The states use proper suffixes from the original nine patterns and the zero word. In particular
the longest all-zero state has length 16. To reconstruct the credits, start
at zero and iterate max-plus relaxation. For a nonblocked transition prepend c, keep the longest prefix
v in the table, and raise u[r] to at least

    1 + v[(r+c)%3] - 4c - 7⌊(r+c)/3⌋.

The proof needs only the checked inequalities, with no requirement that
the credits be minimal or that this particular transition be used.
-/
def table : List Node := [
  ([],16,16,16),
  ([0],15,15,15),
  ([0,0],14,14,14),
  ([1,0],16,16,16),
  ([0,0,0],13,13,13),
  ([0,1,0],15,15,15),
  ([1,0,0],16,16,16),
  ([2,0,0],16,16,16),
  ([0,0,0,0],12,12,12),
  ([0,0,1,0],14,14,14),
  ([0,1,0,0],15,15,15),
  ([0,2,0,0],15,15,15),
  ([1,0,0,0],13,13,6),
  ([1,1,0,0],16,16,16),
  ([0,0,0,0,0],11,11,11),
  ([0,0,2,0,0],14,14,14),
  ([0,1,0,0,0],9,3,3),
  ([0,1,1,0,0],15,15,15),
  ([1,0,0,0,0],10,3,3),
  ([1,0,0,1,0],13,13,6),
  ([1,0,1,0,0],13,13,6),
  ([1,1,0,0,0],16,16,16),
  ([2,0,0,0,0],14,14,7),
  ([0,0,0,0,0,0],10,10,10),
  ([0,0,1,0,0,0],1,1,1),
  ([0,0,1,1,0,0],14,14,14),
  ([0,1,0,0,0,0],9,2,2),
  ([0,1,0,0,1,0],11,4,4),
  ([0,1,0,1,0,0],12,5,5),
  ([0,1,1,0,0,0],15,15,15),
  ([0,2,0,0,0,0],13,13,6),
  ([1,0,0,2,0,0],13,13,6),
  ([1,0,1,0,0,0],13,6,6),
  ([1,1,0,0,0,0],13,13,6),
  ([0,0,0,0,0,0,0],9,9,9),
  ([0,0,1,0,0,1,0],10,3,3),
  ([0,0,1,0,1,0,0],11,4,4),
  ([0,0,2,0,0,0,0],11,4,4),
  ([0,1,0,0,2,0,0],11,4,4),
  ([0,1,0,1,0,0,0],12,5,5),
  ([0,1,1,0,0,0,0],12,5,5),
  ([1,0,0,1,0,0,0],11,4,4),
  ([1,0,0,1,1,0,0],13,13,6),
  ([1,0,1,0,0,0,0],12,5,5),
  ([1,0,1,0,1,0,0],14,14,7),
  ([1,0,1,1,0,0,0],14,14,7),
  ([1,1,0,1,0,0,0],15,15,8),
  ([2,0,0,1,0,0,0],14,14,7),
  ([0,0,0,0,0,0,0,0],8,8,8),
  ([0,0,0,1,0,1,0,0],10,3,3),
  ([0,0,0,2,0,0,0,0],10,3,3),
  ([0,0,1,0,0,2,0,0],10,3,3),
  ([0,0,1,1,0,0,0,0],11,4,4),
  ([0,1,0,0,1,1,0,0],11,4,4),
  ([0,1,0,1,0,0,0,0],11,4,4),
  ([0,1,0,1,0,1,0,0],13,13,6),
  ([0,1,0,1,1,0,0,0],13,13,6),
  ([0,1,1,0,1,0,0,0],14,14,7),
  ([0,2,0,0,1,0,0,0],13,13,6),
  ([1,0,1,0,1,0,0,0],14,14,7),
  ([1,1,0,0,1,0,0,0],14,14,7),
  ([0,0,0,0,0,0,0,0,0],7,7,7),
  ([0,0,0,1,1,0,0,0,0],10,3,3),
  ([0,0,1,0,0,1,1,0,0],10,3,3),
  ([0,0,1,0,1,0,1,0,0],10,3,3),
  ([0,0,1,0,1,1,0,0,0],10,3,3),
  ([0,0,1,1,0,1,0,0,0],13,13,6),
  ([0,1,0,1,0,1,0,0,0],13,13,6),
  ([0,1,1,0,0,1,0,0,0],13,13,6),
  ([0,0,0,0,0,0,0,0,0,0],6,6,6),
  ([0,0,0,0,0,0,0,0,0,0,0],5,5,5),
  ([0,0,0,0,0,0,0,0,0,0,0,0],4,4,4),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0],3,3,3),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0],2,2,2),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],1,1,1),
  ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0,0,0)]

theorem certificate : valid table = true := by decide +kernel

variable {states : List Node} {a b m n : Nat} {f : Nat → Nat}

private theorem transition (checked : valid states = true)
    (init : start ∈ states) (B c : Nat) {u : Node} (hu : u ∈ states)
    (clear : ∀ w ∈ blocked 17, ¬ w <+: (c :: u.1)) :
    ∃ v ∈ states, v.1 <+: (c :: u.1) ∧
      1 + credit v ((B+c)%3) ≤ credit u (B%3) + 4*c + 7*((B%3+c)/3) := by
  by_cases ge : 3 ≤ c
  · have first (r : Nat) : credit start r = 16 := by
      rcases r with _ | _ | _ <;> rfl
    refine ⟨start,init,List.nil_prefix,?_⟩
    rw [first]
    omega
  have test := List.all_eq_true.mp checked u hu
  simp only [Bool.and_eq_true] at test
  have pass : allowed states u c = true := by
    rcases show c = 0 ∨ c = 1 ∨ c = 2 by omega with rfl | rfl | rfl
    · exact test.1.1
    · exact test.1.2
    · exact test.2
  simp only [allowed,advance,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    List.isPrefixOf_iff_prefix,decide_eq_true_eq] at pass
  rcases pass with ⟨w,hw,hit⟩ | ⟨v,hv,pre,⟨zero,one⟩,two⟩
  · exact False.elim (clear w hw hit)
  refine ⟨v,hv,pre,?_⟩
  have eq : (B+c)%3 = (B%3+c)%3 := by omega
  rw [eq]
  rcases show B%3 = 0 ∨ B%3 = 1 ∨ B%3 = 2 by omega with h|h|h
  · rw [h]; exact zero
  · rw [h]; exact one
  · rw [h]; exact two

private theorem uncons : fees f a (n+1) = f a :: fees f (a+1) n := by
  unfold fees
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp_def,Nat.add_zero,Nat.succ_eq_add_one,Nat.add_assoc,
    Nat.add_comm 1]

private theorem exactPrefix {w : List Nat} (h : w <+: fees f a n) :
    fees f a w.length = w := by
  apply List.ext_getElem (by simp [fees])
  intro i _ lt
  rw [h.getElem lt]
  simp only [fees,List.getElem_map,List.getElem_range]

private theorem next (u v : Node) (B c : Nat)
    (bound : n + credit u (B%3) ≤ 4*B + 7*(B/3) + 16)
    (step : 1 + credit v ((B+c)%3) ≤ credit u (B%3) + 4*c + 7*((B%3+c)/3)) :
    n+1 + credit v ((c+B)%3) ≤ 4*(c+B) + 7*((c+B)/3) + 16 := by
  rw [Nat.add_comm c B]
  omega

private theorem scan (checked : valid states = true) (init : start ∈ states)
    (clear : ∀ y, a ≤ y → ∀ w ∈ blocked 17, y + w.length ≤ a+n → fees f y w.length ≠ w) :
    ∃ u ∈ states, u.1 <+: fees f a n ∧ n + credit u ((fees f a n).sum%3) ≤
      4*(fees f a n).sum + 7*((fees f a n).sum/3) + 16 := by
  induction n generalizing a with
  | zero => exact ⟨start,init,List.nil_prefix,by simp [fees,credit,start]⟩
  | succ n ih =>
    obtain ⟨u,hu,hpre,bound⟩ := ih (a := a+1) (by
      intro y hy w hw fit
      exact clear y (by omega) w hw (by omega))
    have extend : f a :: u.1 <+: fees f a (n+1) := by
      obtain ⟨tail,eq⟩ := hpre
      exact ⟨tail, by rw [List.cons_append,eq,uncons]⟩
    obtain ⟨v,hv,pre,step⟩ := transition checked init (fees f (a+1) n).sum (f a) hu (by
      intro w hw hit
      have h := hit.trans extend
      have le := h.length_le
      simp only [fees,List.length_map,List.length_range] at le
      exact clear a (by omega) w hw (by omega) (exactPrefix h))
    refine ⟨v,hv,pre.trans extend,?_⟩
    rw [uncons,List.sum_cons]
    exact next _ _ _ _ bound step

theorem lengthBound (safe : ∀ w ∈ patterns, Forbidden m f w ∧ Forbidden m f w.reverse)
    (lo : 1 ≤ a) (hi : 1 ≤ b) (fit : a+b ≤ m)
    (no : ¬ ∃ y, a ≤ y ∧ y+17+b ≤ m ∧ ∀ i, i < 17 → f (y+i) = 0) :
    m-a-b ≤ 19*((fees f a (m-a-b)).sum/3) + 16 + 4*((fees f a (m-a-b)).sum%3) := by
  suffices clear : ∀ y, a ≤ y → ∀ w ∈ blocked 17, y + w.length ≤ a+(m-a-b) →
      fees f y w.length ≠ w by
    obtain ⟨_,_,_,bound⟩ := scan certificate (by decide) clear
    omega
  intro y hy w hw endAt
  simp only [blocked,List.mem_cons,List.mem_append,List.mem_map] at hw
  rcases hw with rfl | mem | ⟨v,mem,rfl⟩
  · intro eq
    rw [List.length_replicate] at endAt eq
    apply no
    refine ⟨y,hy,by omega,?_⟩
    intro i lt
    have h := congrArg (fun u : List Nat => u[i]?) eq
    change (fees f y 17)[i]? = (List.replicate 17 0)[i]? at h
    rw [List.getElem?_replicate,if_pos lt] at h
    simpa [fees,List.getElem?_eq_getElem,lt] using h
  · exact (safe w mem).1 y (by omega) (by omega)
  · exact (safe v mem).2 y (by omega) (by omega)

open Grid CornerGrid RowLedger StandardRun ColourRun

variable {w : Board} {T P F : Sites}

theorem narrow (lay : Incidence.Layout w T P F)
    (big : 20 ≤ w.length) (above : 12*w.length < countWord w + 10)
    (absent : ¬ ∃ y, 0 < y ∧ y+17 < w.length ∧ Run w T y 17) :
    w.length + 19*(countWord w+10-12*w.length) ≤ 140 := by
  obtain ⟨a,b,p,q,lo,hi,fit,l,r,_,_,_,_,bill⟩ := EndTenBudget.trim lay big (by omega)
  have bound := lengthBound (FeeGrid.safe lay (by omega)) lo hi fit (by
    rintro ⟨y,low,high,ok⟩
    refine absent ⟨y,by omega,by omega,by omega,?_⟩
    intro t ht gt
    have z := ok (t-y) (by omega)
    rwa [Nat.add_sub_of_le ht] at z)
  have id := RowLedger.identity lay
  have six : 6 ≤ p ∧ 6 ≤ q := by omega
  -- With B+p+q = 32-3e and p+q ≥ 12, we get B+3e ≤ 20.
  have quotient : (fees (row w T) a (w.length-a-b)).sum/3 +
      (countWord w+10-12*w.length) ≤ 6 := by omega
  have left : 23+a ≤ 4*p := by omega
  have right : 23+b ≤ 4*q := by omega
  -- m ≤ 4(B+p+q) + 7⌊B/3⌋ + 16 - 46 ≤ 4(32-3e) + 7(6-e) - 30.
  omega

theorem paid (h : (rect 18 3).minimal w) (above : 12*w.length < countWord w+10)
    (big : 20 ≤ w.length) (large : 140 < w.length+19*(countWord w+10-12*w.length)) :
    CleanBand.Found w 17 := by
  obtain ⟨T,P,F,L⟩ := Incidence.layout h (by omega)
  have present : ∃ y, 0 < y ∧ y+17 < w.length ∧ Run w T y 17 := by
    apply Classical.byContradiction
    intro absent
    have lim := narrow L (by omega) above absent
    omega
  obtain ⟨y,p,q,run⟩ := present
  obtain ⟨C,letters⟩ := extract18 h L (by omega) run (by omega)
  exact ⟨T,P,F,y,C,L,p,q,band18 h L (by omega) run (by omega),letters⟩

theorem seventeen (h : (rect 18 3).minimal w) (above : 12*w.length < countWord w+10)
    (large : 121 < w.length) : CleanBand.Found w 17 :=
  paid h above (by omega) (by omega)

end Strip.ModSeventeen
