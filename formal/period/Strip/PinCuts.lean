import Strip.PackRows
import Strip.CapExtendGrid

/-!
# Recognising standard cuts from the pin word

The two flanking rows each provide a pin whose neighbour in the critical
region lies on the corresponding side of the blank row. Connectivity
therefore puts a tree vertex on that row. Closure along its free sites
fills the row. This allows the cut to be read without choosing a tree.
-/
namespace Strip.PinCuts
open Grid CapRows CornerGrid TwoSmall Prune Cells

def Coat (p : Pins 18) : Prop := ∀ i : Fin 18, 0 < i.val → i.val < 17 → p i ≠ none

def Cut (w : Word) (y : Nat) : Prop :=
  ∃ h : y+1 < w.length, 1 ≤ y ∧ w[y]'(by omega) = space ∧
    Coat (w[y-1]'(by omega)) ∧ Coat (w[y+1]'h)

variable {w : Word} {T : Sites} {y : Nat}

private theorem marked {r : Nat} (hr : r < w.length) (cover : Coat w[r])
    (i : Fin 18) (l : 0 < i.val) (h : i.val < 17) : Marked w (r,i) := by
  obtain ⟨c,pin⟩ := Option.ne_none_iff_exists'.mp (cover i l h)
  exact ⟨c,_,List.getElem?_eq_getElem hr,pin⟩

private theorem fill (K : Strip.Core.Critical w T) (lt : y < w.length)
    (blank : w[y] = space) (hit : ∃ i, (y,i) ∈ T) : ∀ i : Fin 18, (y,i) ∈ T := by
  have free (i : Fin 18) : Free w (y,i) := by
    refine ⟨⟨_,List.getElem?_eq_getElem lt⟩,?_⟩
    rintro ⟨c,s,row,pin⟩
    have eq := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans row)
    subst s
    change w[y] i = some c at pin
    rw [blank] at pin
    cases pin
  have same : ∀ i : Fin 18, (y,0) ∈ T ↔ (y,i) ∈ T := by
    refine Fin.induction Iff.rfl ?_
    intro i ih
    have adj : Touch (y,i.castSucc) (y,i.succ) := .inl (.inr ⟨rfl,rfl⟩)
    exact ih.trans ⟨fun a => Tight.closed K a adj (free _),
      fun b => Tight.closed K b (Strip.Core.flip adj) (free _)⟩
  obtain ⟨j,hj⟩ := hit
  exact fun i => (same i).mp ((same j).mpr hj)

theorem iffCut (K : Strip.Core.Critical w T) (lo : 1 ≤ y) (hi : y+1 < w.length) :
    Standard T y ↔ Cut w y := by
  have lt : y < w.length := by omega
  have prev : y-1 < w.length := by omega
  constructor
  · intro Y
    refine ⟨hi,lo,?_,side K Y prev (.inl (by omega)),side K Y hi (.inr rfl)⟩
    funext i
    cases e : w[y] i with
    | none => rfl
    | some c => exact False.elim ((K.sub _ (Y.1 i)).2 ⟨c,_,List.getElem?_eq_getElem lt,e⟩)
  · rintro ⟨_,_,blank,up,down⟩
    refine ⟨fill K lt blank ?_,fun i l h =>
      ⟨fun a => (K.sub _ a).2 (marked prev up i l h),
       fun b => (K.sub _ b).2 (marked hi down i l h)⟩⟩
    obtain ⟨a,ta,ea⟩ := K.dominates _ (marked prev up 8 (by decide) (by decide))
    obtain ⟨b,tb,eb⟩ := K.dominates _ (marked hi down 8 (by decide) (by decide))
    have left : a.1 ≤ y := by simp only [Touch,Forward] at ea; omega
    have right : y ≤ b.1 := by simp only [Touch,Forward] at eb; omega
    rcases Nat.eq_or_lt_of_le right with same|later
    · exact ⟨b.2,by rw [same]; exact tb⟩
    obtain ⟨i,hit,_⟩ := PackWindow.cut K ta tb y left later
    exact ⟨i,hit⟩

theorem separate (a : Cut w y) (b : Cut w (y+1)) : False := by
  obtain ⟨_,_,_,_,down⟩ := a
  obtain ⟨_,_,blank,_⟩ := b
  rw [blank] at down
  exact down 8 (by decide) (by decide) rfl

end Strip.PinCuts
