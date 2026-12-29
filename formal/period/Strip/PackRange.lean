import Strip.PackBill

/-!
# Density in an arbitrary interval of internal rows

Use the supplied critical set throughout. The enumeration of pins and
free cells does not pick a different critical set. We retain a list of
distinct standard rows so that subsequent arguments can select two cuts.
-/

namespace Strip.PackRange
open Grid CornerGrid

theorem collection (test : PackBill.Test) (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 5 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    {a n : Nat} (lo : 2 ≤ a) (hi : a+n+2 ≤ w.length) :
    ∃ S : List Nat, S.Nodup ∧
      (∀ y ∈ S, a ≤ y ∧ y < a+n ∧ TwoSmall.Standard T y) ∧
      n + 3*countWord w ≤ 34*w.length + 8 + 3*S.length := by
  classical
  obtain ⟨P,F,np,nf,marks,free,count,area⟩ := Cells.enumerate w
  have ne : T ≠ [] := by
    intro e
    obtain ⟨g,painted⟩ := Cost.start h np marks (by omega)
    exact K.bad g (e.symm ▸ painted)
  have L : Incidence.Layout w T P F := ⟨K,ne,np,nf,marks,free,count,area⟩
  obtain ⟨D⟩ := Chart.obtainData h many K
  refine ⟨(List.range' a n).filter (fun i => decide (TwoSmall.Standard T i)),
    Cells.filtered _ _ (List.nodup_range' _), ?_, PackBill.segment test L D odd high lo hi⟩
  intro y mem
  obtain ⟨inR,std⟩ := List.mem_filter.mp mem
  obtain ⟨i,lt,e⟩ := List.mem_range'.mp inR
  simp only [Nat.one_mul] at e
  exact ⟨by omega,by omega,of_decide_eq_true std⟩

theorem dense (test : PackBill.Test) (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 31 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T) :
    ∃ S : List Nat, S.Nodup ∧
      (∀ y ∈ S, 5 ≤ y ∧ y+6 ≤ w.length ∧ TwoSmall.Standard T y) ∧
      w.length + 3*countWord w ≤ 34*w.length + 18 + 3*S.length := by
  obtain ⟨S,nd,ok,pay⟩ :=
    collection test w T h (by omega) odd many K (a:=5) (n:=w.length-10) (by decide) (by omega)
  refine ⟨S,nd,?_,by omega⟩
  intro y mem
  obtain ⟨lo,hi,std⟩ := ok y mem
  exact ⟨lo,by omega,std⟩

theorem wide (test : PackBill.Test) (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 31 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T) :
    ∃ S : List Nat, S.Nodup ∧
      (∀ y ∈ S, 2 ≤ y ∧ y+3 ≤ w.length ∧ TwoSmall.Standard T y) ∧
      w.length + 3*countWord w ≤ 34*w.length + 12 + 3*S.length := by
  obtain ⟨S,nd,ok,pay⟩ :=
    collection test w T h (by omega) odd many K (a:=2) (n:=w.length-4) (by decide) (by omega)
  refine ⟨S,nd,?_,by omega⟩
  intro y mem
  obtain ⟨lo,hi,std⟩ := ok y mem
  exact ⟨lo,by omega,std⟩

theorem shortSegment (test : PackBill.Test) (w : Board) (T : Sites)
    (h : (rect 18 2).minimal w) (high : 5 ≤ w.length) (odd : w.length%2=1)
    (many : 2 < countWord w) (K : Strip.Core.Critical w T)
    {a n : Nat} (lo : 2 ≤ a) (hi : a+n+2 ≤ w.length)
    (avoid : ∀ y, a ≤ y → y < a+n → ¬ TwoSmall.Standard T y) :
    n + 3*countWord w ≤ 34*w.length + 8 := by
  obtain ⟨S,_,ok,pay⟩ := collection test w T h high odd many K lo hi
  cases S with
  | nil => simpa using pay
  | cons y S =>
    obtain ⟨l,r,std⟩ := ok y (by simp)
    exact (avoid y l r std).elim

theorem pay (test : PackBill.Test) : TwoSmall.Pack := by
  intro w T h high odd many K avoid a b c fit
  have bill := shortSegment test w T h (by omega) odd many K (a:=5)
    (n:=w.length-10) (by decide) (by omega)
    (fun y l r std => avoid ⟨y,l,by omega,std⟩)
  omega

end Strip.PackRange
