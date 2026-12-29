import Strip.MaskWindow

/-!
# Row and column witnesses for the end shapes

A hit is an occupied horizontal edge. A centre is active if one of
its two cuts has a hit in the first eleven rows. Choosing four of the
six centres leaves only two outside the chosen set, so three different
active centres must include at least one of the four.
-/
namespace Strip.CutClauses
open CornerCost MaskWindow

def Hit (X : Bits) (i j : Nat) := X i j = true ∧ X i (j+1) = true

theorem first (X : Bits) (i j : Nat) (h : Hit X i j) (no : ¬ X i j = true) : False :=
  no h.1

theorem second (X : Bits) (i j : Nat) (h : Hit X i j) (no : ¬ X i (j+1) = true) : False :=
  no h.2

private theorem eleven (Q : Nat → Prop)
    (n1 : Q 1) (n2 : Q 2) (n3 : Q 3) (n4 : Q 4) (n5 : Q 5) (n6 : Q 6)
    (n7 : Q 7) (n8 : Q 8) (n9 : Q 9) (n10 : Q 10) (n11 : Q 11)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) : Q i := by
  have split : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem active (X : Bits) (j : Nat) (h : Active X j)
    (l1 : ¬ Hit X 1 (j-1)) (r1 : ¬ Hit X 1 j)
    (l2 : ¬ Hit X 2 (j-1)) (r2 : ¬ Hit X 2 j)
    (l3 : ¬ Hit X 3 (j-1)) (r3 : ¬ Hit X 3 j)
    (l4 : ¬ Hit X 4 (j-1)) (r4 : ¬ Hit X 4 j)
    (l5 : ¬ Hit X 5 (j-1)) (r5 : ¬ Hit X 5 j)
    (l6 : ¬ Hit X 6 (j-1)) (r6 : ¬ Hit X 6 j)
    (l7 : ¬ Hit X 7 (j-1)) (r7 : ¬ Hit X 7 j)
    (l8 : ¬ Hit X 8 (j-1)) (r8 : ¬ Hit X 8 j)
    (l9 : ¬ Hit X 9 (j-1)) (r9 : ¬ Hit X 9 j)
    (l10 : ¬ Hit X 10 (j-1)) (r10 : ¬ Hit X 10 j)
    (l11 : ¬ Hit X 11 (j-1)) (r11 : ¬ Hit X 11 j) : False := by
  obtain ⟨cj,i,lo,hi,t,a|b⟩ := h
  · exact eleven (fun k => ¬ Hit X k (j-1)) l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
      i lo hi ⟨a,by rwa [Nat.sub_add_cancel cj.1]⟩
  · exact eleven (fun k => ¬ Hit X k j) r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 i lo hi ⟨t,b⟩

def centres : List Nat := [2,5,8,11,14,17]

private theorem listed {j : Nat} (h : Centre j) : j ∈ centres := by
  unfold Centre at h
  simp [centres]
  omega

def covers (p q a b c d : Nat) : Bool :=
  centres.all fun j => [p,q,a,b,c,d].contains j

theorem four (X : Bits) (m : A X) (p q a b c d : Nat) (ok : covers p q a b c d = true)
    (e2 : X 6 2 = true) (e5 : X 6 5 = true) (e8 : X 6 8 = true)
    (e11 : X 6 11 = true) (e14 : X 6 14 = true) (e17 : X 6 17 = true)
    (na : ¬ Active X a) (nb : ¬ Active X b) (nc : ¬ Active X c) (nd : ¬ Active X d) :
    False := by
  have out (j : Nat) (h : Active X j) : j = p ∨ j = q := by
    have mem := List.all_eq_true.mp ok j (listed h.1)
    simp at mem
    rcases mem with e|e|e|e|e|e
    · exact .inl e
    · exact .inr e
    · exact False.elim (na (e ▸ h))
    · exact False.elim (nb (e ▸ h))
    · exact False.elim (nc (e ▸ h))
    · exact False.elim (nd (e ▸ h))
  rcases m with ⟨j,h,n⟩ | ⟨i,j,k,ij,jk,ai,aj,ak⟩
  · have l := listed h
    simp [centres] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [Bool.false_eq_true]
  · have s := out i ai
    have t := out j aj
    have u := out k ak
    omega

theorem entry (X : Bits) (m : B X) (j : Nat)
    (ok : decide (1 ≤ j ∧ j ≤ 18 ∧ j%3 = 2) = true) (no : ¬ X 11 j = true) : False :=
  no (m.entry j (by unfold Centre; exact of_decide_eq_true ok))

theorem guardOn (X : Bits) (m : B X) (j : Nat)
    (ok : decide (1 ≤ j ∧ j ≤ 18 ∧ j%3 = 2) = true) (no : ¬ X 12 j = true) : False := by
  obtain ⟨lo,hi,eq⟩ := of_decide_eq_true ok
  exact no ((m.guardRow j lo hi).mpr eq)

theorem guardOff (X : Bits) (m : B X) (j : Nat)
    (ok : decide (1 ≤ j ∧ j ≤ 18 ∧ j%3 ≠ 2) = true) (yes : X 12 j = true) : False := by
  obtain ⟨lo,hi,ne⟩ := of_decide_eq_true ok
  exact ne ((m.guardRow j lo hi).mp yes)

theorem cut (X : Bits) (m : B X) (j : Nat) (ok : decide (2 ≤ j ∧ j ≤ 16) = true)
    (n1 : ¬ Hit X 1 j) (n2 : ¬ Hit X 2 j) (n3 : ¬ Hit X 3 j)
    (n4 : ¬ Hit X 4 j) (n5 : ¬ Hit X 5 j) (n6 : ¬ Hit X 6 j)
    (n7 : ¬ Hit X 7 j) (n8 : ¬ Hit X 8 j) (n9 : ¬ Hit X 9 j)
    (n10 : ¬ Hit X 10 j) (n11 : ¬ Hit X 11 j) : False := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  obtain ⟨i,l,h,t⟩ := m.cut j lo hi
  exact eleven (fun k => ¬ Hit X k j) n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 i l h t

theorem rectangle (X : Bits) (a b : Nat) (v : Valid X a b)
    (t5 : X 2 5 = true) (t6 : X 2 6 = true) (t7 : X 2 7 = true)
    (t8 : X 2 8 = true) (t9 : X 2 9 = true) (t10 : X 2 10 = true)
    (t11 : X 2 11 = true) (t12 : X 2 12 = true) (t13 : X 2 13 = true) (t14 : X 2 14 = true)
    (b5 : X 5 5 = true) (b6 : X 5 6 = true) (b7 : X 5 7 = true)
    (b8 : X 5 8 = true) (b9 : X 5 9 = true) (b10 : X 5 10 = true)
    (b11 : X 5 11 = true) (b12 : X 5 12 = true) (b13 : X 5 13 = true) (b14 : X 5 14 = true)
    (l3 : X 3 5 = true) (r3 : X 3 14 = true) (l4 : X 4 5 = true) (r4 : X 4 14 = true) :
    False := by
  apply v.rectangle
  constructor
  · intro j lo hi
    have h : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
        j = 12 ∨ j = 13 ∨ j = 14 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> assumption
  · intro i lo hi
    have h : i = 3 ∨ i = 4 := by omega
    rcases h with rfl|rfl <;> constructor <;> assumption

end Strip.CutClauses
