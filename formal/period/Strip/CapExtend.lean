import Strip.CapClose

/-!
# Inserting any number of periods of the width-eighteen comb

The verified comb has a blank row next to each of its fully pinned
end rows. Exchange the first end with an upper piece. Read the
result at the other blank row and exchange its final end with a
lower piece. The two exchanges retain the release witnesses even
for pins inside the inserted strip.
-/
namespace Strip.CapRows
open Grid ThreeRows CornerGrid TwoSmall
set_option maxHeartbeats 1800000

namespace Insert
open Blocks.comb18r0 Return

private def top : Pins 18 := pins 3145371168322251
private def low : Pins 18 := pins 7148570837096025
private def e : Pins 18 := pins 393171396040281
private def f : Pins 18 := pins 893571354637003
private def tail (n : Nat) : Word := (e :: f :: (copies d n ++ z)).reverse

private theorem topMark {x y : C} (k : Lock [top] x y) : x = 2 := by
  have m := k.existsRow
  change M.ends ([] ++ [top]) (alt x y) at m
  rw [Machine.ends_snoc] at m
  obtain ⟨_,_,_,_,_,pin⟩ := m
  exact pin 0 2 (by decide +kernel)

private theorem lowMark {x y : C} (k : Lock [low] x y) : x = 0 := by
  have m := k.existsRow
  change M.ends ([] ++ [low]) (alt x y) at m
  rw [Machine.ends_snoc] at m
  obtain ⟨_,_,_,_,_,pin⟩ := m
  exact pin 0 0 (by decide +kernel)

private theorem blankEq : (pins 0 : Pins 18) = space := by
  funext i
  decide +revert +kernel

private theorem swapCut (u : Word) (n : Nat) :
    join u (tail n) = join (u ++ copies d (n+1)) [low] := by
  simp [join,tail,copies,d,z,e,f,low,blankEq]

private theorem colors (n : Nat) : Uses (a ++ copies d (n+1) ++ z) 0 2 := by
  intro c seen
  rw [Wide.seen_copies] at seen
  obtain ⟨p,mem,i,pin⟩ := seen
  have flag : Palette p [0,2] := by
    simp only [a,d,z,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  simpa using in_palette flag pin

/-- Read a positive comb at its first blank. -/
private theorem combPair (n : Nat) :
    Pair [top] (tail n) ∧ Lock [top] 2 0 ∧ Lock (tail n) 0 2 := by
  have eq : join [top] (tail n) = a ++ copies d (n+1) ++ z := by
    rw [swapCut]
    simp [join,z,low,blankEq,a,top]
  have g : Pair [top] (tail n) :=
    pair (by rw [eq]; exact Wide.all_minimal Combs.comb18r0.certificate n)
  have l : Inside [top] := ⟨[],top,rfl,by decide +kernel⟩
  have r : Inside (tail n) := ⟨(f :: (copies d n ++ z)).reverse,e,List.reverse_cons,
    by decide +kernel⟩
  have palette : Uses (join [top] (tail n)) 0 2 := by rw [eq]; exact colors n
  have p : Uses [top] 0 2 := by
    rintro c ⟨b,k,i,mark⟩
    exact palette c ⟨b,List.mem_append.mpr (.inl k),i,mark⟩
  have q : Uses (tail n) 0 2 := by
    rintro c ⟨b,k,i,mark⟩
    exact palette c ⟨b,List.mem_append.mpr (.inr
      (List.mem_cons.mpr (.inr (List.mem_reverse.mpr k)))),i,mark⟩
  refine ⟨g,?_⟩
  rcases lock g p q l r (by decide) (by decide) (by decide) with bad|fine
  · exact False.elim ((by decide : (0 : C) ≠ 2) (topMark bad.1))
  · exact fine

/-- Read the new board at its last blank. Its low end fixes the
orientation, allowing the second exchange. -/
private theorem append {u v : Word} (h : Pair u v) (l : Lock u 2 0) (r : Lock v 0 2)
    (n : Nat) :
    Pair (u ++ copies d (n+1)) [low] ∧
    Lock (u ++ copies d (n+1)) 2 0 ∧ Lock [low] 0 2 := by
  obtain ⟨g,i,j⟩ := combPair n
  have whole := exchange h g l r i j
  rw [swapCut] at whole
  have p : Uses (u ++ copies d (n+1)) 0 2 := by
    rintro c ⟨b,k,m,mark⟩
    rcases List.mem_append.mp k with ku|kd
    · exact l.palette.flip c ⟨b,ku,m,mark⟩
    · exact colors n c ⟨b,List.mem_append.mpr
        (.inl (List.mem_append.mpr (.inr kd))),m,mark⟩
  have q : Uses [low] 0 2 := by
    rintro c ⟨b,k,m,mark⟩
    exact colors n c ⟨b,List.mem_append.mpr (.inr
      (List.mem_cons.mpr (.inr k))),m,mark⟩
  have left : Inside (u ++ copies d (n+1)) := by
    rw [copies_snoc]
    exact ⟨u ++ copies d n ++ [pins 0,e],f,by simp [d,e,f],by decide +kernel⟩
  have right : Inside [low] := ⟨[],low,rfl,by decide +kernel⟩
  refine ⟨pair whole,?_⟩
  rcases lock (pair whole) p q left right (by decide) (by decide) (by decide) with bad|fine
  · exact False.elim ((by decide : (2 : C) ≠ 0) (lowMark bad.2))
  · exact fine

theorem minimal {u v s t : Word} (h : Pair u v) (l : Lock u 2 0) (r : Lock v 0 2)
    (g : Pair s t) (i : Lock s 2 0) (j : Lock t 0 2)
    (n : Nat) : M.minimal (join (u ++ copies d n) t) := by
  cases n with
  | zero => simpa [copies] using exchange h g l r i j
  | succ n =>
    obtain ⟨z,x,y⟩ := append h l r n
    exact exchange z g x y i j

end Insert

/-- Relabel each pair independently, preserving the frame and every
release. In the common palette the first piece starts with colour two. -/
private theorem normalize {u v : Word} {a b : C}
    (l : Lock u a b) (r : Lock v b a) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) :
    ∃ p : Change, Lock (p.word u) 2 0 ∧ Lock (p.word v) 0 2 := by
  obtain ⟨p,z,t⟩ := change b a bf af ab.symm
  have m : p.inv.f a = 2 := by rw [← t]; exact p.gf 2
  have n : p.inv.f b = 0 := by rw [← z]; exact p.gf 0
  exact ⟨p.inv,by simpa only [m,n] using l.recolour p.inv,
    by simpa only [m,n] using r.recolour p.inv⟩

open Blocks.comb18r0 Return in
/-- Splice the first end of one pair to the second end of another,
with k complete comb periods between them. -/
theorem extendEnds {u v u' v' : Word} {a b a' b' : Fin 4}
    (h : Pair u v) (l : Lock u a b) (r : Lock v b a)
    (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b)
    (h' : Pair u' v') (l' : Lock u' a' b') (r' : Lock v' b' a')
    (af' : a' ≠ 1) (bf' : b' ≠ 1) (ab' : a' ≠ b') (k : Nat) :
    ∃ w, M.minimal w ∧ w.length = u.length+1+v'.length+3*k ∧
      countWord w = countWord u + countWord v' + 34*k := by
  obtain ⟨p,x,y⟩ := normalize l r af bf ab
  obtain ⟨q,i,j⟩ := normalize l' r' af' bf' ab'
  refine ⟨_,Insert.minimal (h.recolour p) x y (h'.recolour q) i j k,?_,?_⟩
  · simp only [join,List.length_append,List.length_cons,List.length_reverse,
      Change.word,List.length_map,Wide.length_copies,show d.length = 3 from rfl]
    omega
  · change countWord ((p.word u ++ copies d k) ++ ([space] ++ (q.word v').reverse)) = _
    rw [Wide.count_append,Wide.count_append,Wide.count_append,countReverse,
      Change.count,Change.count,Wide.count_copies,show countWord d = 34 by decide +kernel,
      show countWord [space] = 0 by decide +kernel]
    omega

theorem extendPair {u v : Word} {a b : Fin 4} (h : Pair u v) (l : Lock u a b)
    (r : Lock v b a) (af : a ≠ 1) (bf : b ≠ 1) (ab : a ≠ b) (k : Nat) :
    ∃ w, M.minimal w ∧ w.length = u.length+1+v.length+3*k ∧
      countWord w = countWord u + countWord v + 34*k :=
  extendEnds h l r af bf ab h l r af bf ab k

end Strip.CapRows
