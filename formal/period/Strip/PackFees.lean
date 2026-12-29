import Strip.Transfers

/-!
This is the width-eighteen specialization of Strip.Fees.

# The local price of a cell in the eighteen-column window

Tree bits to the left and right of the board are false. At a pin the
four potential diagonals account for all bends. We retain just one
extra token when at least one contact remains after the first contact
and those bends. At an interior tree cell each pair of a horizontal
and a vertical arm gives an actual bend. The column of an incoming
bend is that of its pin, not that of its vertex.
-/

namespace Strip.PackFees

open Grid Prune Cells Allocation TreeCount

/-- Local price. Inputs are occupancy, looseness, the four neighbours,
then the four diagonals. The row is internal and columns start at zero. -/
def fee (x u l r b w bl br wl wr : Bool) (i : Fin 18) : Nat :=
  if x then
    if i.val = 0 ∨ i.val = 17 then 1
    else (l.toNat + r.toNat) * (b.toNat + w.toNat)
  else if u then 2
  else
    let left := (l && (b && bl)).toNat + (l && (w && wl)).toNat
    let right := (r && (b && br)).toNat + (r && (w && wr)).toNat
    let d := l.toNat + r.toNat + b.toNat + w.toNat
    (if 1 + (left + right) < d then 1 else 0) +
      (if i.val = 1 then left else 0) + (if i.val = 16 then right else 0)

def costAt (X U : Nat → Nat → Bool) (y : Nat) (i : Fin 18) : Nat :=
  fee (X y i.val) (U y i.val)
    (if i.val = 0 then false else X y (i.val-1)) (X y (i.val+1))
    (X (y-1) i.val) (X (y+1) i.val)
    (if i.val = 0 then false else X (y-1) (i.val-1)) (X (y-1) (i.val+1))
    (if i.val = 0 then false else X (y+1) (i.val-1)) (X (y+1) (i.val+1)) i

variable {α : Type} {w : Board 18} {T P F : List (Point 18)}
    {X U : Nat → Nat → Bool} {y : Nat} {i : Fin 18}

private def pick (a : α) (v : Bool) : List α := if v then [a] else []

private def four (a b c d : α) (p q r s : Bool) : List α :=
  pick a p ++ pick b q ++ (pick c r ++ pick d s)

private theorem lenPick (a : α) (p : Bool) : (pick a p).length = p.toNat := by
  cases p <;> rfl

private theorem lenFour (a b c d : α) (p q r s : Bool) :
    (four a b c d p q r s).length = p.toNat + q.toNat + (r.toNat + s.toNat) := by
  simp only [four, List.length_append,lenPick]

private theorem memPick (x a : α) (v : Bool) : x ∈ pick a v ↔ x = a ∧ v := by
  cases v <;> simp [pick]

private theorem memFour {x a b c d : α} {p q r s : Bool} :
    x ∈ four a b c d p q r s ↔
      (x = a ∧ p ∨ x = b ∧ q) ∨ (x = c ∧ r ∨ x = d ∧ s) := by
  simp only [four,List.mem_append,memPick]

private theorem distinct {a b c d : α} {p q r s : Bool}
    (nd : [a,b,c,d].Nodup) : (four a b c d p q r s).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp [four,pick, nd.1.1,nd.1.2.1,nd.1.2.2,nd.2.1.1,nd.2.1.2,nd.2.2]

private theorem lower [DecidableEq α] {a b c d : α} {p q r s : Bool} {t : List α}
    (nd : [a,b,c,d].Nodup)
    (ha : p → a ∈ t) (hb : q → b ∈ t) (hc : r → c ∈ t) (hd : s → d ∈ t) :
    p.toNat + q.toNat + (r.toNat + s.toNat) ≤ t.length := by
  rw [← lenFour a b c d]
  apply Degree.card_le (distinct nd)
  intro x hx
  rcases memFour.mp hx with (⟨rfl,h⟩ | ⟨rfl,h⟩) | (⟨rfl,h⟩ | ⟨rfl,h⟩)
  · exact ha h
  · exact hb h
  · exact hc h
  · exact hd h

private noncomputable def column : Token 18 → Fin 18 := by
  classical
  exact fun t => match t with
  | .rim x => x.2
  | .bend z x => if Band.Centre x.2 then x.2 else z.2
  | .extra z => z.2
  | .loose x _ => x.2

private noncomputable def bucket (w : Board 18) (T P F : List (Point 18))
    (y : Nat) (i : Fin 18) : List (Token 18) :=
  ((Total.tokens w T P F).filter (fun t => decide (Transfers.row t = y))).filter
    (fun t => decide (column t = i))

private theorem includeToken (L : Incidence.Layout w T P F) {t : Token 18}
    (ok : Valid w T t) (hr : Transfers.row t = y) (hc : column t = i) :
    t ∈ bucket w T P F y i :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨Total.covers L ok, by simp [hr]⟩, by simp [hc]⟩

private theorem combine (s : List (Token 18)) (is : List (Fin 18))
    (nd : is.Nodup) (f : Fin 18 → Nat)
    (le : ∀ i ∈ is, f i ≤ (s.filter (fun t => decide (column t = i))).length) :
    (is.map f).sum ≤ s.length := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    let test := fun t : Token 18 => decide (column t = i)
    have first : f i ≤ (s.filter test).length := le i (by simp)
    have tail : (is.map f).sum ≤ (s.filter (fun t => !test t)).length := by
      apply ih _ rest
      intro j hj
      have ne : j ≠ i := by intro e; subst j; exact fresh hj
      have same : (fun t => decide (column t = j) && !test t) =
                  (fun t => decide (column t = j)) := by
        funext t
        by_cases e : column t = j <;> simp [test,e,ne]
      rw [List.filter_filter, same]
      exact le j (by simp [hj])
    have parts := partition_length test s
    rw [List.map_cons, List.sum_cons]
    omega

private def west (i : Fin 18) : Fin 18 := ⟨i.val-1,by omega⟩
private def east (i : Fin 18) : Fin 18 := ⟨min 17 (i.val+1),by omega⟩
private def ltBit (X : Nat → Nat → Bool) (y : Nat) (i : Fin 18) :=
  if i.val = 0 then false else X y (i.val-1)
private def rtBit (X : Nat → Nat → Bool) (y : Nat) (i : Fin 18) := X y (i.val+1)

private theorem distinctCols (i : Fin 18) : west i ≠ east i := by
  intro e
  have vals := congrArg Fin.val e
  simp only [west,east] at vals
  omega

private def Encodes (X : Nat → Nat → Bool) (T : List (Point 18)) : Prop :=
  ∀ r j, X r j = true ↔ ∃ k : Fin 18, k.val = j ∧ (r,k) ∈ T

private theorem atCol (hx : Encodes X T) (a : Nat) (k : Fin 18) :
    X a k.val = true ↔ (a,k) ∈ T := by
  rw [hx]
  constructor
  · rintro ⟨j,e,h⟩
    have eq : j = k := Fin.ext e
    rwa [eq] at h
  · intro h
    exact ⟨k,rfl,h⟩

private theorem atLeft (hx : Encodes X T) (a : Nat) (i : Fin 18) :
    ltBit X a i = true ↔ (west i).val+1 = i.val ∧ (a,west i) ∈ T := by
  unfold ltBit
  have v : (west i).val = i.val-1 := rfl
  split
  · simp only [Bool.false_eq_true, false_iff]
    omega
  · rw [← v, atCol hx]
    exact (and_iff_right (by omega)).symm

private theorem atRight (hx : Encodes X T) (a : Nat) (i : Fin 18) :
    rtBit X a i = true ↔ i.val+1 = (east i).val ∧ (a,east i) ∈ T := by
  unfold rtBit
  have v : (east i).val = min 17 (i.val+1) := rfl
  rw [hx]
  constructor
  · rintro ⟨j,e,h⟩
    have eq : j = east i := by apply Fin.ext; omega
    subst j
    exact ⟨e.symm,h⟩
  · rintro ⟨e,h⟩
    exact ⟨east i,e.symm,h⟩

/-- Every set occupancy bit contributes a different contact. -/
private theorem contacts (hx : Encodes X T) (lo : 2 ≤ y) (i : Fin 18) :
    (ltBit X y i).toNat + (rtBit X y i).toNat +
      ((X (y-1) i.val).toNat + (X (y+1) i.val).toNat) ≤ degree T (y,i) := by
  have add {x : Point 18} (h : x ∈ T) (adj : Touch (y,i) x) :
      x ∈ T.filter (adjacent (y,i)) := List.mem_filter.mpr ⟨h,(adjacent_iff _ _).mpr adj⟩
  apply lower (a := (y,west i)) (b := (y,east i)) (c := (y-1,i)) (d := (y+1,i))
  · simp [distinctCols, show y ≠ y-1 by omega, show y-1 ≠ y+1 by omega]
  · intro h
    obtain ⟨edge,tree⟩ := (atLeft hx y i).mp h
    exact add tree (Band.row y (.inr edge))
  · intro h
    obtain ⟨edge,tree⟩ := (atRight hx y i).mp h
    exact add tree (Band.row y (.inl edge))
  · intro h
    exact add ((atCol hx (y-1) i).mp h) (Band.col (.inr (by omega)) i)
  · intro h
    exact add ((atCol hx (y+1) i).mp h) (Band.col (.inl rfl) i)

private def leftBend (X : Nat → Nat → Bool) (y a : Nat) (i : Fin 18) : Bool :=
  ltBit X y i && (X a i.val && ltBit X a i)

private def rightBend (X : Nat → Nat → Bool) (y a : Nat) (i : Fin 18) : Bool :=
  rtBit X y i && (X a i.val && rtBit X a i)

private theorem bendL (hx : Encodes X T) {a : Nat} (next : Band.Next y a) :
    leftBend X y a i = true ↔ (a,west i) ∈ Angles.bends T (y,i) := by
  simp only [leftBend, Bool.and_eq_true,atLeft hx,atCol hx,Angles.mem_bends,
    Angles.Square,Angles.rowArm,Angles.colArm]
  have v : (west i).val = i.val-1 := rfl
  constructor
  · rintro ⟨⟨e,p⟩,b,_,d⟩
    exact ⟨d,Band.nextFlip next,Or.inl e,p,b⟩
  · rintro ⟨d,_,dir,p,b⟩
    exact ⟨⟨by omega,p⟩,b,by omega,d⟩

private theorem bendR (hx : Encodes X T) {a : Nat} (next : Band.Next y a) :
    rightBend X y a i = true ↔ (a,east i) ∈ Angles.bends T (y,i) := by
  simp only [rightBend, Bool.and_eq_true,atRight hx,atCol hx,Angles.mem_bends,
    Angles.Square,Angles.rowArm,Angles.colArm]
  have v : (east i).val = min 17 (i.val+1) := rfl
  constructor
  · rintro ⟨⟨e,p⟩,b,_,d⟩
    exact ⟨d,Band.nextFlip next,Or.inr e,p,b⟩
  · rintro ⟨d,_,dir,p,b⟩
    exact ⟨⟨by omega,p⟩,b,by omega,d⟩

/-- All bends at a pin are among its four inspected diagonals. -/
private theorem accounted (L : Incidence.Layout w T P F) (hx : Encodes X T)
    (lo : 2 ≤ y) (i : Fin 18) :
    (Angles.bends T (y,i)).length ≤
      (leftBend X y (y-1) i).toNat + (leftBend X y (y+1) i).toNat +
      ((rightBend X y (y-1) i).toNat + (rightBend X y (y+1) i).toNat) := by
  rw [← lenFour (y-1,west i) (y+1,west i) (y-1,east i) (y+1,east i)]
  apply Degree.card_le (filtered _ _ L.core.nd)
  rintro ⟨a,k⟩ h
  obtain ⟨_,v,d,_,_⟩ := Angles.mem_bends.mp h
  dsimp only at v d
  have step : Band.Next y a := Band.nextFlip v
  have ht : a = y-1 ∨ a = y+1 := by omega
  have width : k = west i ∨ k = east i := by
    rcases d with e | e
    · left
      apply Fin.ext
      simp only [west]
      omega
    · right
      apply Fin.ext
      simp only [east]
      omega
  apply memFour.mpr
  rcases width with rfl | rfl
  · left
    rcases ht with rfl | rfl
    · exact .inl ⟨rfl,(bendL hx step).mpr h⟩
    · exact .inr ⟨rfl,(bendL hx step).mpr h⟩
  · right
    rcases ht with rfl | rfl
    · exact .inl ⟨rfl,(bendR hx step).mpr h⟩
    · exact .inr ⟨rfl,(bendR hx step).mpr h⟩

private theorem interior (L : Incidence.Layout w T P F) (hx : Encodes X T)
    (lo : 2 ≤ y) (tree : (y,i) ∈ T) (mid : Band.Centre i) :
    ((ltBit X y i).toNat + (rtBit X y i).toNat) *
      ((X (y-1) i.val).toNat + (X (y+1) i.val).toNat) ≤ (bucket w T P F y i).length := by
  have turn {j : Fin 18} {a : Nat} (h : (y,j) ∈ T) (near : Band.Near i j)
      (bit : X a i.val) (step : Band.Next y a) :
      Token.bend (a,j) (y,i) ∈ bucket w T P F y i := by
    have vert := (atCol hx a i).mp bit
    have b : (y,i) ∈ Angles.bends T (a,j) :=
      Angles.fromArms tree h vert rfl rfl near step
    exact includeToken L (t := .bend (a,j) (y,i)) ⟨Angles.opposite L.core b,b⟩
      (by simp [Transfers.row,mid]) (by simp [column,mid])
  have times (a b : Bool) : a.toNat * b.toNat = (a && b).toNat := by cases a <;> cases b <;> rfl
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,times,times,times,times]
  apply lower (a := .bend (y-1,west i) (y,i)) (b := .bend (y+1,west i) (y,i))
    (c := .bend (y-1,east i) (y,i)) (d := .bend (y+1,east i) (y,i))
  · simp [distinctCols, show y-1 ≠ y+1 by omega, show y+1 ≠ y-1 by omega]
  · intro e
    obtain ⟨left,b⟩ := Bool.and_eq_true _ _ |>.mp e
    obtain ⟨step,h⟩ := (atLeft hx y i).mp left
    exact turn h (.inr step) b (.inr (by omega))
  · intro e
    obtain ⟨left,b⟩ := Bool.and_eq_true _ _ |>.mp e
    obtain ⟨step,h⟩ := (atLeft hx y i).mp left
    exact turn h (.inr step) b (.inl rfl)
  · intro e
    obtain ⟨right,b⟩ := Bool.and_eq_true _ _ |>.mp e
    obtain ⟨step,h⟩ := (atRight hx y i).mp right
    exact turn h (.inl step) b (.inr (by omega))
  · intro e
    obtain ⟨right,b⟩ := Bool.and_eq_true _ _ |>.mp e
    obtain ⟨step,h⟩ := (atRight hx y i).mp right
    exact turn h (.inl step) b (.inl rfl)

private theorem loose (L : Incidence.Layout w T P F) (h : Loose w T (y,i)) :
    2 ≤ (bucket w T P F y i).length := by
  have token (b : Bool) : Token.loose (y,i) b ∈ bucket w T P F y i :=
    includeToken L (t := .loose (y,i) b) h rfl rfl
  apply Degree.card_le (s := [.loose (y,i) false,.loose (y,i) true]) (by simp)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact token false
  · exact token true

private theorem rim (L : Incidence.Layout w T P F) (tree : (y,i) ∈ T)
    (side : i.val = 0 ∨ i.val = 17) : 1 ≤ (bucket w T P F y i).length := by
  have edge : Border w (y,i) := by simp only [Border]; omega
  have token : Token.rim (y,i) ∈ bucket w T P F y i :=
    includeToken L (t := .rim (y,i)) ⟨tree,edge⟩ rfl rfl
  apply Degree.card_le (s := [.rim (y,i)]) (by simp)
  simpa using token

private theorem incoming (L : Incidence.Layout w T P F) (hx : Encodes X T)
    (lo : 2 ≤ y) (pin : Marked w (y,i)) :
    (if i.val = 1 then
      (leftBend X y (y-1) i).toNat + (leftBend X y (y+1) i).toNat else 0) +
    (if i.val = 16 then
      (rightBend X y (y-1) i).toNat + (rightBend X y (y+1) i).toNat else 0) ≤
    ((bucket w T P F y i).filter (fun t => !decide (t = .extra (y,i)))).length := by
  have side {j : Fin 18} {a : Nat} (outer : ¬ Band.Centre j)
      (b : (a,j) ∈ Angles.bends T (y,i)) :
      Token.bend (y,i) (a,j) ∈ (bucket w T P F y i).filter
        (fun t => !decide (t = .extra (y,i))) := by
    refine List.mem_filter.mpr ⟨?_, by simp⟩
    exact includeToken L (t := .bend (y,i) (a,j)) ⟨pin,b⟩
      (by simp [Transfers.row,outer]) (by simp [column,outer])
  have reduce (k : Nat) (a b : Bool) :
      (if i.val = k then a.toNat + b.toNat else 0) =
      (decide (i.val = k) && a).toNat + (decide (i.val = k) && b).toNat := by
    by_cases e : i.val = k <;> simp [e]
  rw [reduce 1, reduce 16]
  apply lower (a := .bend (y,i) (y-1,west i)) (b := .bend (y,i) (y+1,west i))
    (c := .bend (y,i) (y-1,east i)) (d := .bend (y,i) (y+1,east i))
  · simp [distinctCols, show y-1 ≠ y+1 by omega, show y+1 ≠ y-1 by omega]
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨e,h⟩
    exact side (by simp [Band.Centre,west,e]) ((bendL hx (.inr (by omega))).mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨e,h⟩
    exact side (by simp [Band.Centre,west,e]) ((bendL hx (.inl rfl)).mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨e,h⟩
    exact side (by simp only [Band.Centre,east]; omega) ((bendR hx (.inr (by omega))).mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨e,h⟩
    exact side (by simp only [Band.Centre,east]; omega) ((bendR hx (.inl rfl)).mp h)

private theorem pinFee (L : Incidence.Layout w T P F) (hx : Encodes X T)
    (lo : 2 ≤ y) (pin : Marked w (y,i)) :
    fee false false (ltBit X y i) (rtBit X y i)
      (X (y-1) i.val) (X (y+1) i.val)
      (ltBit X (y-1) i) (rtBit X (y-1) i)
      (ltBit X (y+1) i) (rtBit X (y+1) i) i ≤ (bucket w T P F y i).length := by
  let left := (leftBend X y (y-1) i).toNat + (leftBend X y (y+1) i).toNat
  let right := (rightBend X y (y-1) i).toNat + (rightBend X y (y+1) i).toNat
  let d := (ltBit X y i).toNat + (rtBit X y i).toNat +
    (X (y-1) i.val).toNat + (X (y+1) i.val).toNat
  let test := fun t : Token 18 => decide (t = .extra (y,i))
  let s := bucket w T P F y i
  have angle : (if i.val = 1 then left else 0) + (if i.val = 16 then right else 0) ≤
      (s.filter (fun t => !test t)).length := incoming L hx lo pin
  have spare : (if 1 + (left + right) < d then 1 else 0) ≤ (s.filter test).length := by
    split
    · rename_i needed
      have sumB : (Angles.bends T (y,i)).length ≤ left + right := accounted L hx lo i
      have sumD := contacts hx lo i
      have enough : 1 ≤ Angles.extra T (y,i) := by
        unfold Angles.extra
        unfold d at needed
        omega
      have token : Token.extra (y,i) ∈ s.filter test :=
        List.mem_filter.mpr ⟨includeToken L (t := .extra (y,i)) ⟨pin,enough⟩ rfl rfl,
          by simp [test]⟩
      apply Degree.card_le (s := [.extra (y,i)]) (by simp)
      simpa using token
    · exact Nat.zero_le _
  have parts := partition_length test s
  change (if 1 + (left + right) < d then 1 else 0) +
      (if i.val = 1 then left else 0) + (if i.val = 16 then right else 0) ≤ s.length
  omega

/-- Local geometric soundness of the price at a single column. -/
private theorem perCell (L : Incidence.Layout w T P F)
    (hx : Encodes X T)
    (hu : ∀ r (i : Fin 18), U r i.val = true ↔ Loose w T (r,i))
    (lo : 2 ≤ y) (hi : y+2 < w.length) (i : Fin 18) :
    costAt X U y i ≤ (bucket w T P F y i).length := by
  unfold costAt
  cases e : X y i.val with
  | true =>
    have tree := (atCol hx y i).mp e
    by_cases side : i.val = 0 ∨ i.val = 17
    · simpa only [fee,if_pos side,if_true] using rim L tree side
    · have mid : Band.Centre i := by unfold Band.Centre; omega
      simpa only [fee,if_neg side,if_true,ltBit,rtBit] using interior L hx lo tree mid
  | false =>
    cases u : U y i.val with
    | true => exact loose L ((hu y i).mp u)
    | false =>
      have pin : Marked w (y,i) := by
        apply Classical.byContradiction
        intro no
        have free : Loose w T (y,i) :=
          ⟨⟨Band.existsCell (by omega) i,no⟩,
            fun t => Bool.noConfusion (e.symm.trans ((atCol hx y i).mpr t))⟩
        exact Bool.noConfusion (u.symm.trans ((hu y i).mpr free))
      exact pinFee L hx lo pin

/-- The computed price is bounded by the number of actual tokens.
The one-dimensional partition by column prevents multiple use of a token. -/
theorem bound (L : Incidence.Layout w T P F) {X U : Nat → Nat → Bool}
    (hx : ∀ r j, X r j = true ↔ ∃ i : Fin 18, i.val = j ∧ (r,i) ∈ T)
    (hu : ∀ r (i : Fin 18), U r i.val = true ↔ Loose w T (r,i))
    {y : Nat} (lo : 2 ≤ y) (hi : y+2 < w.length) :
    ((List.finRange 18).map (costAt X U y)).sum ≤ Transfers.rows w T P F y := by
  unfold Transfers.rows
  apply combine _ _ (by decide)
  intro i _
  exact perCell L hx hu lo hi i

end Strip.PackFees
