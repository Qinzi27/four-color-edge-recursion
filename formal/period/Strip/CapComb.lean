import Strip.CapColour
import Strip.Combs

/-!
# A removable end for each length of the repeating comb

Take the first empty row of a verified positive comb. Read the rest of
the comb from the opposite frame. Its only reachable interface is the
complement of the first row. For zero repeats, use the one-row piece of
a positive comb read in the other orientation.
-/
namespace Strip.CapRows
open Grid Blocks.comb18r0 ThreeRows
set_option maxHeartbeats 1200000

private theorem palette (n : Nat) : Uses (a ++ Return.copies d (n+1) ++ z) 0 2 := by
  intro c seen
  rw [Wide.seen_copies] at seen
  obtain ⟨r,mem,i,pin⟩ := seen
  have cols : ∀ row ∈ (a ++ d ++ z), ThreeRows.Palette row [0,2] := by
    simp only [a,d,z,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false]
    intro row h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  simpa using ThreeRows.in_palette (cols r mem) pin

private theorem flags :
    Inside a ∧ (∀ i : Fin 18, 0 < i.val → i.val < 17 →
      (pins 393171396040281 : Pins 18) i ≠ none) := by
  refine ⟨⟨[],pins 3145371168322251,rfl,?_⟩,?_⟩ <;> decide +kernel

private theorem copy (n : Nat) :
    ∃ v, Pair a v ∧ ((Lock a 0 2 ∧ Lock v 2 0) ∨ (Lock a 2 0 ∧ Lock v 0 2)) ∧
      v.length = 3*(n+1)+1 ∧ countWord v = 34*(n+1)+18 := by
  let trail : Word := pins 893571354637003 :: (Return.copies d n ++ z)
  let v : Word := (pins 393171396040281 :: trail).reverse
  have cut : join a v = a ++ Return.copies d (n+1) ++ z := by
    simp only [join,v,List.reverse_reverse,trail,Return.copies,List.append_assoc]
    rw [show space = (pins 0 : Pins 18) by apply funext; decide +kernel]
    rfl
  have full : M.minimal (join a v) := by
    rw [cut]
    exact Wide.all_minimal Combs.comb18r0.certificate n
  have colors : Uses (join a v) 0 2 := by rw [cut]; exact palette n
  have up : Uses a 0 2 := by
    rintro c ⟨r,h,i,e⟩
    exact colors c ⟨r, List.mem_append.mpr (.inl h),i,e⟩
  have low : Uses v 0 2 := by
    rintro c ⟨r,h,i,e⟩
    exact colors c ⟨r,List.mem_append.mpr (.inr
      (List.mem_cons.mpr (.inr (List.mem_reverse.mpr h)))),i,e⟩
  have fin : Inside v := ⟨trail.reverse,pins 393171396040281,List.reverse_cons,flags.2⟩
  refine ⟨v,pair full,lock (pair full) up low flags.1 fin (by decide) (by decide)
    (by decide),?_,?_⟩
  · have size := congrArg List.length cut
    simp only [join,List.length_append,List.length_cons,List.length_reverse,
      Wide.length_copies,show d.length = 3 from rfl,show z.length = 2 from rfl] at size
    omega
  · have num := congrArg countWord cut
    change countWord (a ++ [space] ++ v.reverse) = _ at num
    rw [Wide.count_append,Wide.count_append,Wide.count_append,Wide.count_append,
      countReverse,Wide.count_copies,show countWord [space] = 0 by decide +kernel,
      show countWord d = 34 by decide +kernel,show countWord z = 18 by decide +kernel] at num
    omega

private theorem positive (n : Nat) (c e : C) (cf : c ≠ 1) (ef : e ≠ 1) (ce : c ≠ e) :
    ∃ u v, Pair u v ∧ Lock u c e ∧ Lock v e c ∧ u.length = 1 ∧ countWord u = 18 ∧
      v.length = 3*(n+1)+1 ∧ countWord v = 34*(n+1)+18 := by
  obtain ⟨v,full,polar,len,count⟩ := copy n
  have cost : countWord a = 18 := by decide +kernel
  rcases polar with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨p,p0,p2⟩ := change c e cf ef ce
    refine ⟨_,_,full.recolour p,?_,?_,by simp [Change.word,a],
      by rw [Change.count,cost],by simp [Change.word,len],by rw [Change.count,count]⟩
    · simpa only [p0,p2] using l.recolour p
    · simpa only [p0,p2] using r.recolour p
  · obtain ⟨p,p0,p2⟩ := change e c ef cf ce.symm
    refine ⟨_,_,full.recolour p,?_,?_,by simp [Change.word,a],
      by rw [Change.count,cost],by simp [Change.word,len],by rw [Change.count,count]⟩
    · simpa only [p0,p2] using l.recolour p
    · simpa only [p0,p2] using r.recolour p

theorem comb (n : Nat) (c e : C) (cf : c ≠ 1) (ef : e ≠ 1) (ce : c ≠ e) :
    ∃ u v, Pair u v ∧ Lock u c e ∧ Lock v e c ∧ v.length = 3*n+1 ∧
      countWord v = 34*n+18 := by
  cases n with
  | zero =>
    obtain ⟨u,v,full,l,r,len,cost,_⟩ := positive 0 e c ef cf ce.symm
    exact ⟨v,u,full.flip,r,l,len,cost⟩
  | succ n =>
    obtain ⟨u,v,full,l,r,_,_,len,cost⟩ := positive n c e cf ef ce
    exact ⟨u,v,full,l,r,len,cost⟩

end Strip.CapRows
