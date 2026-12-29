import Strip.ChainSplice

/-!
# Two-way centre-path replacement in actual minimal-conflict boards

The reverse substitution rules out an ordinary completion. The forward
substitution keeps every exterior release and partial colourings with
one omitted line. Interior releases and the pin budget are separate.
-/
namespace Strip.ChainGrid
open Grid Prune TurnRow ChainPanel BandRelease
set_option maxHeartbeats 2000000
variable {X Y : Panel} {n m : Nat} {α : Fin 4} {p : Phase} {u s : Board}

private theorem colours {w : Board} (can : (rect 18 3).can w) :
    ∃ g : Paint, (∀ q k, Placed w q k → g q = k) ∧
      (∀ q r, Here w q → Here w r → Touch q r → g q ≠ g r) ∧
      (∀ q, Here w q → Border w q → g q ≠ 1) := by
  obtain ⟨z,⟨x,init,path⟩,stop⟩ := can
  obtain ⟨f,first,t,last⟩ := (trace_iff 3 w x z).mp path
  let g : Paint := fun q => f (q.1+1) q.2
  have fw (q r : Cell 18) (hr : Here w r) (step : Forward q r) : g q ≠ g r := by
    obtain ⟨b,rb⟩ := hr
    have ed := t _ _ rb
    unfold g
    rcases step with ⟨rowEq,col⟩ | ⟨rowEq,col⟩
    · rw [rowEq,col]
      exact ed.1 r.2
    · rw [rowEq]
      exact ed.2.1 q.2 r.2 col
  refine ⟨g,?_,?_,?_⟩
  · rintro q k ⟨b,rb,mark⟩
    exact (t _ _ rb).2.2.2 q.2 k mark
  · intro q r hq hr step
    exact step.elim (fw q r hr) (fun e => Ne.symm (fw r q hq e))
  · rintro q ⟨b,rb⟩ side
    have ed := t _ _ rb
    rcases side with top | bottom | lr
    · have up := ed.1 q.2
      have prev : f q.1 q.2 = 1 := by rw [top,first]; exact init q.2
      rw [prev] at up
      exact Ne.symm up
    · unfold g
      rw [bottom,last]
      exact stop q.2
    · exact ed.2.2.1 q.2 lr

theorem ordinary (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (hi : 0 < u.length) (lo : 0 < s.length) (long : 0 < n)
    (can : (rect 18 3).can (u ++ rows X n ++ s)) :
    (rect 18 3).can (u ++ rows Y m ++ s) := by
  obtain ⟨g,pin,edge,border⟩ := colours can
  have surface : Surface u s X n (fun _ => True) g :=
    ⟨fun t le i => ⟨pin _ _ ⟨_,loc u s X le,rowL X t i⟩,
      pin _ _ ⟨_,loc u s X le,rowR X t i⟩⟩,border,fun q r a b _ _ => edge q r a b⟩
  obtain ⟨z,h,ext⟩ := splice old new eq hi lo long surface
  refine Colouring.complete 3 z (Colouring.nonempty
    (q := (u.length+0,L 0)) ⟨_,loc u s Y (show 0 ≤ m by omega),rowL Y 0 0⟩) ?_
    (fun q r a b => h.edge q r a b (full _ _ _) (full _ _ _)) h.border
  intro q d mark
  by_cases out : away u.length m q
  · rw [ext _ out]
    exact pin _ _ (retrieve out mark)
  · unfold away at out
    exact insidePin h mark (by omega) (by omega)

/-- Each single pin outside the replacement keeps a genuine release,
including every pin on either retained row. -/
theorem external (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (hi : 0 < u.length) (lo : 0 < s.length) (long : 0 < n)
    (h : (rect 18 3).minimal (u ++ rows X n ++ s)) :
    ∀ x d, Placed (u ++ rows Y m ++ s) x d →
      (x.1 < u.length ∨ u.length+m < x.1) → ∃ f, Good (u ++ rows Y m ++ s) x f := by
  intro x d pin out
  let y := back u.length n m x
  have source : Placed (u ++ rows X n ++ s) y d := retrieve out pin
  obtain ⟨g,ok,_⟩ := changed h source
  have ne (t : Nat) (le : t ≤ n) (j : Fin 18) : (u.length+t,j) ≠ y := by
    simp only [y,back,ne_eq,Prod.mk.injEq]
    split <;> omega
  have surface : Surface u s X n (fun _ => True) g :=
    ⟨fun t le i => ⟨ok.pin _ _ ⟨_,loc u s X le,rowL X t i⟩ (ne _ le _),
      ok.pin _ _ ⟨_,loc u s X le,rowR X t i⟩ (ne _ le _)⟩,ok.border,
      fun q r a b _ _ => ok.edge q r a b⟩
  obtain ⟨z,valid,ext⟩ := splice old new eq hi lo long surface
  refine ⟨z,?_,fun q r a b => valid.edge q r a b (full _ _ _) (full _ _ _),valid.border⟩
  intro q k mark diff
  by_cases exterior : away u.length m q
  · rw [ext _ exterior]
    apply ok.pin _ _ (retrieve exterior mark)
    intro same
    have e := congrArg (back u.length m n) same
    unfold y at e
    rw [inverse exterior,inverse (show away u.length m x from out)] at e
    exact diff e
  · unfold away at exterior
    exact insidePin valid mark (by omega) (by omega)

/-- For an internal release, omit the entire affected centre path.
All other paths must transfer with their actual boundary colours. -/
theorem omitPath (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (hi : 0 < u.length) (lo : 0 < s.length) (long : 0 < n) (i : Pos)
    (outside : ∃ g, Outside (u ++ rows X n ++ s) (C i) u.length (u.length+n) g) :
    ∃ g, Outside (u ++ rows Y m ++ s) (C i) u.length (u.length+m) g := by
  obtain ⟨g,ok⟩ := outside
  have surface : Surface u s X n (fun j => j ≠ i) g :=
    ⟨fun t le j => ⟨ok.pin _ _ ⟨_,loc u s X le,rowL X t j⟩,
      ok.pin _ _ ⟨_,loc u s X le,rowR X t j⟩⟩,ok.border,
      fun q r a b v w => ok.edge q r a b ((skip _ _ _ i).mp v) ((skip _ _ _ i).mp w)⟩
  obtain ⟨z,valid,ext⟩ := splice old new eq hi lo long surface
  refine ⟨z,?_,valid.border,fun q r a b v w =>
    valid.edge q r a b ((skip _ _ _ i).mpr v) ((skip _ _ _ i).mpr w)⟩
  intro q k mark
  by_cases out : away u.length m q
  · rw [ext _ out]
    exact ok.pin _ _ (retrieve out mark)
  · unfold away at out
    exact insidePin valid mark (by omega) (by omega)

theorem transfer (old : Valid α p X n) (new : Valid α p Y m) (eq : Equivalent X Y n m)
    (hi : 0 < u.length) (lo : 0 < s.length) (long : 0 < n) (short : 0 < m)
    (h : (rect 18 3).minimal (u ++ rows X n ++ s))
    (outside : ∀ k : Fin 6, ∃ g, Outside (u ++ rows X n ++ s) (C k) u.length (u.length+n) g) :
    ¬ (rect 18 3).can (u ++ rows Y m ++ s) ∧
    (∀ k : Fin 6, ∃ g, Outside (u ++ rows Y m ++ s) (C k) u.length (u.length+m) g) ∧
    (∀ x d, Placed (u ++ rows Y m ++ s) x d →
      (x.1 < u.length ∨ u.length+m < x.1) → ∃ f, Good (u ++ rows Y m ++ s) x f) := by
  have rev : Equivalent Y X m n :=
    ⟨fun i => (eq.first i).symm,fun i => (eq.last i).symm,
      fun i => (eq.varies i).symm,eq.parity.symm⟩
  exact ⟨fun can => h.2.1 (ordinary new old rev hi lo short can),
    fun i => omitPath old new eq hi lo long i (outside i),external old new eq hi lo long h⟩

end Strip.ChainGrid
