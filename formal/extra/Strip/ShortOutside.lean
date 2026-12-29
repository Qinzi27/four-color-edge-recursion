import Strip.BandRelease
import Strip.Wide

/-!
# Replacing a middle block with equal terminal relations

Transfer exterior releases by factoring a released word. Inside the block
a witness is needed only at the released pin. The two blocks may have
different lengths and need not carry the same number of pins.
-/
namespace Strip.ShortOutside
open Grid Prune Cells
set_option maxHeartbeats 1800000

variable {n j : Nat} {u s : List (Pins n)}

private theorem here_iff {w : List (Pins n)} {p : Cell n} :
    Here w p ↔ p.1 < w.length := by
  constructor
  · rintro ⟨r,e⟩
    exact (List.getElem?_eq_some_iff.mp e).choose
  · intro lt
    exact ⟨_,List.getElem?_eq_getElem lt⟩

private theorem atPin {r d : Pins n} {i : Fin n} {col : Fin 4}
    (_pin : r i = some col) (rest : ∀ k, d k = if k = i then none else r k)
    {f : Cell n → Fin 4} (ok : Good (u ++ r :: s) (u.length,i) f) :
    (rect n j).can (u ++ d :: s) := by
  have same (q : Cell n) : Here (u ++ d :: s) q → Here (u ++ r :: s) q := by
    simp [here_iff]
  refine Colouring.complete j f (by simp) ?_
    (fun q t hq ht => ok.edge q t (same _ hq) (same _ ht))
    (fun q hq rim => ok.border q (same _ hq) (by simpa [Border] using rim))
  rintro ⟨t,k⟩ a ⟨row,data,mark⟩
  simp only at data mark
  by_cases pre : t < u.length
  · rw [List.getElem?_append_left pre] at data
    exact ok.pin _ a ⟨row,by simp only; rw [List.getElem?_append_left pre,data],mark⟩
      (by simp only [ne_eq,Prod.mk.injEq]; omega)
  have after : u.length ≤ t := by omega
  rw [List.getElem?_append_right after] at data
  by_cases mid : t = u.length
  · subst t
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at data
    subst row
    rw [rest] at mark
    split at mark
    · contradiction
    · rename_i ne
      exact ok.pin _ a ⟨r,by simp,mark⟩
        (by simp [ne])
  · rw [show t-u.length = (t-u.length-1)+1 by omega,List.getElem?_cons_succ] at data
    apply ok.pin _ a
    · exact ⟨row,by simp only; rw [List.getElem?_append_right after,
        show t-u.length = (t-u.length-1)+1 by omega,List.getElem?_cons_succ,data],mark⟩
    · simp [mid]

variable {a b : List (Pins n)}

theorem context (eq : ∀ x z, (rect n j).walk x a z ↔ (rect n j).walk x b z)
    (u s : List (Pins n)) :
    (rect n j).can (u++a++s) ↔ (rect n j).can (u++b++s) := by
  simp only [Machine.can,Machine.finished,Machine.ends,Machine.walk_append,eq]

private theorem front {v : List (Pins n)} (e : (rect n j).one u v) (r : List (Pins n)) :
    (rect n j).one (u++r) (v++r) := by
  obtain ⟨l,t,x,y,del,rfl,rfl⟩ := e
  exact ⟨l,t++r,x,y,del,by simp,by simp⟩

private theorem back {v : List (Pins n)} (e : (rect n j).one u v) (r : List (Pins n)) :
    (rect n j).one (r++u) (r++v) := by
  obtain ⟨l,t,x,y,del,rfl,rfl⟩ := e
  exact ⟨r++l,t,x,y,del,by simp,by simp⟩
theorem minimal (old : (rect n j).minimal (u++a++s))
    (eq : ∀ x z, (rect n j).walk x a z ↔ (rect n j).walk x b z)
    (palette : (rect n j).budget ((rect n j).seen (u++b++s)))
    (internal : ¬ (rect n j).can (u++b++s) →
      ∀ p c, Placed (u++b++s) p c → u.length ≤ p.1 → p.1 < u.length+b.length →
        ∃ g, Good (u++b++s) p g) :
    (rect n j).minimal (u++b++s) := by
  have no := fun h => old.2.1 ((context eq u s).mpr h)
  refine ⟨palette,no,?_⟩
  intro v rel
  rcases Wide.release_append rel with ⟨v,change,rfl⟩|⟨v,change,rfl⟩
  · rcases Wide.release_append change with ⟨v,first,rfl⟩|⟨v,middle,rfl⟩
    · exact (context eq v s).mp (old.2.2 _ (front (front first a) s))
    · obtain ⟨l,t,x,z,⟨i,c,pin,rest⟩,rfl,rfl⟩ := middle
      have atRow : Placed ((u++l) ++ x :: (t++s)) ((u++l).length,i) c :=
        ⟨x,by simp,pin⟩
      have placed : Placed (u++(l++x::t)++s) ((u++l).length,i) c := by
        simpa only [List.append_assoc,List.cons_append] using atRow
      obtain ⟨g,good⟩ := internal no _ _ placed (by simp) (by simp)
      have h : Good ((u++l)++x::(t++s)) ((u++l).length,i) g := by
        simpa only [List.append_assoc,List.cons_append] using good
      simpa only [List.append_assoc,List.cons_append] using atPin (j:=j) pin rest h
  · exact (context eq u v).mp (old.2.2 _ (back change (u++a)))

end Strip.ShortOutside
