import Strip.Wide
import Strip.Main

/-!
# Six repeatable templates and 25 fixed witnesses suffice

All finite obligations are parameters. In particular an upper bound must
still be supplied for each budget before one may subtract the two optima.
The intended finite witnesses are described in formal/wide/PLAN.md.
-/

namespace Strip.Widths

open Grid

/-- Row counts h and l and pin counts c and s refer respectively to
the two exterior pieces combined and to one ordinary repeated block. -/
def Template (n j h l c s : Nat) : Prop :=
  ∃ a d z : List (Pins n), Wide.Certificate (rect n j) a d z ∧
    a.length + z.length = h ∧ d.length = l ∧
    countWord a + countWord z = c ∧ countWord d = s

theorem template_lower {n j h l c s : Nat} (hn : 0 < n) (hj : 0 < j)
    (hl : 0 < l) (cert : Template n j h l c s) (k : Nat) :
    c + s*(k+1) ≤ optimum n j (h+l*(k+1)) := by
  obtain ⟨a, d, z, good, rows, len, total, pins⟩ := cert
  have hd : 0 < d.length := by omega
  have bound := Wide.board_lower hn hj hd good k
  rw [len, pins] at bound
  rw [show h+l*(k+1) = a.length + l*(k+1) + z.length by omega]
  omega

def extra15 (m : Nat) : Nat :=
  if m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63 then 2 else
  if m = 13 ∨ m = 41 then 4 else if m = 19 then 6 else 0

def extra18 (m : Nat) : Nat :=
  if m = 11 then 6 else if m = 17 then 4 else if m = 23 then 2 else 0

def bonus18 (m : Nat) : Nat :=
  if m = 7 then 1 else if m = 9 then 6 else if m = 15 then 2 else 0

def two15 (m : Nat) : Nat :=
  if m = 3 then 16 else if m = 5 then 34 else 9*m-7 + extra15 m

def three15 (m : Nat) : Nat :=
  if m = 3 then 27 else if m = 5 then 43 else 10*m-8 + (if m = 9 then 2 else 0)

def two18 (m : Nat) : Nat :=
  if m = 3 then 36 else if m = 5 then 42 else
  34*(m/3)+2+(if m%3 = 2 then 2 else 0) + extra18 m

def three18 (m : Nat) : Nat :=
  if m = 3 then 36 else if m = 5 then 52 else 12*m-10 + bonus18 m

/-- Explicit fixed witnesses are required only at the listed heights. -/
def Fixed (n j : Nat) (f : Nat → Nat) (heights : List Nat) : Prop :=
  ∀ m ∈ heights, attained n j m (f m)

structure Inputs : Prop where
  stair : Template 15 2 9 2 74 18
  comb0 : Template 18 2 3 3 36 34
  comb1 : Template 18 2 4 3 36 34
  comb2 : Template 18 2 5 3 38 34
  loop15 : Template 15 3 9 2 82 20
  loop18 : Template 18 3 9 2 98 24
  short2a : Fixed 15 2 two15 [3,5,7,9,13,19,21,35,41,63]
  short3a : Fixed 15 3 three15 [3,5,7,9]
  short2b : Fixed 18 2 two18 [3,5,7,11,17,23]
  short3b : Fixed 18 3 three18 [3,5,7,9,15]

private theorem fixed_lower {n j m : Nat} {f : Nat → Nat} {hs : List Nat}
    (hn : 0 < n) (hj : 0 < j) (hm : 3 ≤ m)
    (w : Fixed n j f hs) (mem : m ∈ hs) :
    f m ≤ optimum n j m :=
  (optimum_spec n j m hn hj (by omega)).2 _ (w m mem)

theorem lower15 (c : Inputs) (m : Nat) (hm : 3 ≤ m) (odd : m%2 = 1) :
    two15 m ≤ optimum 15 2 m ∧ three15 m ≤ optimum 15 3 m := by
  constructor
  · by_cases h : m ∈ ([3,5,7,9,13,19,21,35,41,63] : List Nat)
    · exact fixed_lower (by decide) (by decide) hm c.short2a h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have b := template_lower (by decide) (by decide) (by decide) c.stair ((m-11)/2)
      rw [show 9+2*((m-11)/2+1) = m by omega] at b
      have e : extra15 m = 0 := by
        unfold extra15
        rw [if_neg (show ¬ (m = 7 ∨ m = 21 ∨ m = 35 ∨ m = 63) by omega),
            if_neg (show ¬ (m = 13 ∨ m = 41) by omega), if_neg (show m ≠ 19 by omega)]
      rw [two15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
      omega
  · by_cases h : m ∈ ([3,5,7,9] : List Nat)
    · exact fixed_lower (by decide) (by decide) hm c.short3a h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have b := template_lower (by decide) (by decide) (by decide) c.loop15 ((m-11)/2)
      rw [show 9+2*((m-11)/2+1) = m by omega] at b
      rw [three15, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega),
          if_neg (show m ≠ 9 by omega)]
      omega

theorem lower18 (c : Inputs) (m : Nat) (hm : 3 ≤ m) (odd : m%2 = 1) :
    two18 m ≤ optimum 18 2 m ∧ three18 m ≤ optimum 18 3 m := by
  constructor
  · by_cases h : m ∈ ([3,5,7,11,17,23] : List Nat)
    · exact fixed_lower (by decide) (by decide) hm c.short2b h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have e : extra18 m = 0 := by
        unfold extra18
        rw [if_neg (show m ≠ 11 by omega), if_neg (show m ≠ 17 by omega),
            if_neg (show m ≠ 23 by omega)]
      rw [two18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
      rcases (show m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 by omega) with r | r | r
      · have b := template_lower (by decide) (by decide) (by decide) c.comb0 (m/3-2)
        rw [show 3+3*(m/3-2+1) = m by omega] at b
        rw [if_neg (show m%3 ≠ 2 by omega)]
        omega
      · have b := template_lower (by decide) (by decide) (by decide) c.comb1 (m/3-2)
        rw [show 4+3*(m/3-2+1) = m by omega] at b
        rw [if_neg (show m%3 ≠ 2 by omega)]
        omega
      · have b := template_lower (by decide) (by decide) (by decide) c.comb2 (m/3-2)
        rw [show 5+3*(m/3-2+1) = m by omega] at b
        rw [if_pos r]
        omega
  · by_cases h : m ∈ ([3,5,7,9,15] : List Nat)
    · exact fixed_lower (by decide) (by decide) hm c.short3b h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      have b := template_lower (by decide) (by decide) (by decide) c.loop18 ((m-11)/2)
      rw [show 9+2*((m-11)/2+1) = m by omega] at b
      have e : bonus18 m = 0 := by
        unfold bonus18
        rw [if_neg (show m ≠ 7 by omega), if_neg (show m ≠ 9 by omega),
            if_neg (show m ≠ 15 by omega)]
      rw [three18, if_neg (show m ≠ 3 by omega), if_neg (show m ≠ 5 by omega), e]
      omega

end Strip.Widths
