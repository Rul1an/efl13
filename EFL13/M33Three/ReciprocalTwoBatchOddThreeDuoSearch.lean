module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeDuo
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
open Finset LL NineRows
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
open OddTwo.Small (col colour)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {α : Type}

def joins (f : α → ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun x b => f x ||| b) 0

theorem joins_bit (f : α → ℕ) (xs : List α) (k : ℕ) :
    (joins f xs).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [joins]
  | cons a xs ih =>
    change (f a ||| joins f xs).testBit k = true ↔ _
    simp [Nat.testBit_or,ih]

def selectAll (f : α → ℕ → ℕ) (out : ℕ → Bool) : List α → ℕ → ℕ → Bool
  | [],0,b => out b
  | [],_+1,_ => true
  | _::_,0,b => out b
  | x::xs,n+1,b => selectAll f out xs n (b &&& f x n) && selectAll f out xs (n+1) b

theorem selectAll_ok [DecidableEq α] (f : α → ℕ → ℕ) (out : ℕ → Bool)
    {xs : List α} {n b : ℕ} (h : selectAll f out xs n b = true)
    (S : Finset α) (sub : ∀ x ∈ S, x ∈ xs) (c : S.card = n) :
    ∃ (g : α → ℕ) (a : ℕ), out a = true ∧ Set.InjOn g ↑S ∧
      (∀ x ∈ S, g x < n) ∧ ∀ k, a.testBit k = true →
        b.testBit k = true ∧ ∀ x ∈ S, (f x (g x)).testBit k = true := by
  induction xs generalizing S n b with
  | nil =>
    have emp : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x t => List.not_mem_nil (sub x t))
    subst S
    simp only [card_empty] at c
    subst n
    exact ⟨fun _ => 0,b,h,by simp,by simp,by simp⟩
  | cons x xs ih =>
    cases n with
    | zero =>
      rw [card_eq_zero] at c
      subst S
      exact ⟨fun _ => 0,b,h,by simp,by simp,by simp⟩
    | succ n =>
      rw [selectAll,Bool.and_eq_true] at h
      by_cases m : x ∈ S
      · obtain ⟨g,a,good,inj,lt,hit⟩ := ih h.1 (S.erase x)
          (fun y hy => (List.mem_cons.mp (sub y (mem_erase.mp hy).2)).resolve_left
            (mem_erase.mp hy).1) (by rw [card_erase_of_mem m];omega)
        refine ⟨fun y => if y = x then n else g y,a,good,?_,?_,?_⟩
        · intro y hy z hz eq
          change y ∈ S at hy
          change z ∈ S at hz
          change (if y = x then n else g y) = (if z = x then n else g z) at eq
          split_ifs at eq with h1 h2 h2
          · exact h1.trans h2.symm
          · exact False.elim ((lt z (mem_erase.mpr ⟨h2,hz⟩)).ne eq.symm)
          · exact False.elim ((lt y (mem_erase.mpr ⟨h1,hy⟩)).ne eq)
          exact inj (mem_erase.mpr ⟨h1,hy⟩) (mem_erase.mpr ⟨h2,hz⟩) eq
        · intro y hy
          change (if y = x then n else g y) < n+1
          split
          · exact Nat.lt_succ_self _
          next ne => exact Nat.lt_succ_of_lt (lt y (mem_erase.mpr ⟨ne,hy⟩))
        intro k hk
        obtain ⟨bits,rest⟩ := hit k hk
        rw [Nat.testBit_and,Bool.and_eq_true] at bits
        refine ⟨bits.1,fun y hy => ?_⟩
        change (f y (if y = x then n else g y)).testBit k = true
        split
        next eq => subst y; exact bits.2
        next ne => exact rest y (mem_erase.mpr ⟨ne,hy⟩)
      exact ih h.2 S (fun y hy => (List.mem_cons.mp (sub y hy)).resolve_left
        (fun e => m (e ▸ hy))) c

abbrev Flags := ℕ → ℕ → Cell → ℕ
def amount (q i : ℕ) : ℕ := if i < q then 3 else 5
def slotMask (F : Flags) (q i : ℕ) (x : Cell) :=
  joins (fun r => F i r x) (List.range (amount q i))

def valid (F : Flags) (live : ℕ) (p : List Cell) (q z : ℕ) : Bool :=
  let ids := List.range (q+z)
  ids.all fun i =>
    let rs := List.range (amount q i)
    (rs.all fun r => joins (F i r) p == live &&
      rs.all fun s => r == s || p.all fun x => F i r x &&& F i s x == 0) &&
    (p.all fun x =>
      (p.all fun y => x == y || (x.1 != y.1 && x.2 != y.2) ||
        slotMask F q i x &&& slotMask F q i y == 0) &&
      ids.all fun j => i == j || slotMask F q i x &&& slotMask F q j x == 0)

def hitBoard (F : Flags) (p : List Cell) (q k i : ℕ) : Board :=
  p.toFinset.filter (fun x => (slotMask F q i x).testBit k = true)

theorem never {a b k : ℕ} (e : a &&& b = 0) (x : a.testBit k = true)
    (y : b.testBit k = true) : False := by
  have t : (a &&& b).testBit k = true := by simp [Nat.testBit_and,x,y]
  simp [e] at t

theorem valid_ok {F : Flags} {live : ℕ} {p : List Cell} {q z k : ℕ}
    (h : valid F live p q z = true) (b : live.testBit k = true)
    (i : ℕ) (hi : i < q+z) :
    let V := hitBoard F p q k
    amount q i ≤ (V i).card ∧ Set.InjOn Prod.fst (↑(V i) : Set Cell) ∧
      Set.InjOn Prod.snd (↑(V i) : Set Cell) ∧
      ∀ j, j < q+z → ∀ x ∈ V i, x ∈ V j → i = j := by
  simp only [valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne] at h
  obtain ⟨a,c⟩ := h i hi
  have sep (x) (hx : x ∈ hitBoard F p q k i) (y) (hy : y ∈ hitBoard F p q k i) :
      x = y ∨ x.1 ≠ y.1 ∧ x.2 ≠ y.2 :=
    ((c x (List.mem_toFinset.mp (mem_filter.mp hx).1)).1 y
      (List.mem_toFinset.mp (mem_filter.mp hy).1)).resolve_right
      (fun e => never e (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine ⟨?_,fun x hx y hy e => (sep x hx y hy).resolve_right (fun v => v.1 e),
    fun x hx y hy e => (sep x hx y hy).resolve_right (fun v => v.2 e),?_⟩
  · have ex (r : Fin (amount q i)) : ∃ x ∈ p, (F i r x).testBit k = true := by
      apply (joins_bit _ _ _).mp
      rwa [(a r r.isLt).1]
    choose g gp gb using ex
    have le : (univ : Finset (Fin (amount q i))).card ≤ (hitBoard F p q k i).card := by
      apply card_le_card_of_injOn g
      · intro r _
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr (gp r),(joins_bit _ _ _).mpr
          ⟨r,List.mem_range.mpr r.isLt,gb r⟩⟩
      intro r _ s _ eq
      apply Fin.ext
      exact ((a r r.isLt).2 s s.isLt).resolve_right (fun v =>
        never (v _ (gp r)) (gb r) (by rw [eq]; exact gb s))
    simpa using le
  intro j hj x hx hy
  exact ((c x (List.mem_toFinset.mp (mem_filter.mp hx).1)).2 j hj).resolve_right
    (fun e => never e (mem_filter.mp hx).2 (mem_filter.mp hy).2)
def banned (w : ℕ) (p : List Cell) (F : Flags) (q live m i : ℕ) :=
  live ^^^ joins (fun x : Cell =>
    if m.testBit x.1.val || col w m == x.2 then slotMask F q i x else 0) p

def dead (F : Flags) (q z live : ℕ) (x : Cell) (_ : ℕ) :=
  live ^^^ joins (fun i => slotMask F q i x) (List.range (q+z))

def allGood (w : ℕ) (p : List Cell) (E : List ℕ) (F : Flags) (d q z live : ℕ) : Bool :=
  selectAll (banned w p F q live)
    (selectAll (dead F q z live) (fun a => a != 0) p d) E q live

theorem solveOne {w : ℕ} {p : List Cell} {E : List ℕ} {F : Flags} {d q z live : ℕ}
    (val : valid F live p q z = true)
    (ok : allGood w p E F d q z live = true)
    {S : Family} (sub : ∀ e ∈ S, mask e ∈ E) (size : S.card = q)
    {Z : Finset (Fin 4)} (card : Z.card = z) (le : d ≤ p.toFinset.card) :
    CellTree.Tree (Assignment p.toFinset (colour w) S Z) d ∅ := by
  apply (CellTree.exactTree _ _ _).mpr
  intro U lim
  obtain ⟨D,su,sd,cd⟩ := exists_subsuperset_card_eq
    (inter_subset_right : U ∩ p.toFinset ⊆ p.toFinset)
    ((card_le_card inter_subset_left).trans lim) le
  have sm : ∀ x ∈ S.image mask, x ∈ E := by
    intro x m
    obtain ⟨e,he,rfl⟩ := mem_image.mp m
    exact sub _ he
  unfold allGood at ok
  obtain ⟨g,b,hb,inj,lt,pick⟩ := selectAll_ok _ _ ok (S.image mask) sm
    (by rw [card_image_of_injective _ mask_injective,size])
  obtain ⟨r,a,ha,_,_,avoid⟩ := selectAll_ok _ _ hb D
    (fun _ hx => List.mem_toFinset.mp (sd hx)) cd
  obtain ⟨k,hk⟩ : ∃ k, a.testBit k = true := by
    by_contra! no
    exact (bne_iff_ne.mp ha) (Nat.eq_of_testBit_eq (fun k => by simp [no k]))
  obtain ⟨bk,avoid'⟩ := avoid k hk
  obtain ⟨lk,pick'⟩ := pick k bk
  let V := hitBoard F p q k
  let f := Fintype.equivFin ↥Z
  let eidx (i : Fin 4) := if h : i ∈ Z then (f ⟨i,h⟩).val else 0
  have small (i) (m : i ∈ Z) : eidx i < z := by
    rw [← card,← Fintype.card_coe]
    simp only [eidx,dite_eq_left m]
    exact (f ⟨i,m⟩).isLt
  let idx : Request → ℕ := Sum.elim (fun e => g (mask e)) (fun i => q + eidx i)
  have short (e) (m : e ∈ S) : g (mask e) < q := lt _ (mem_image_of_mem _ m)
  have bound (a) (m : active S Z a) : idx a < q+z := by
    cases a with
    | inl e => exact lt_of_lt_of_le (short _ m) (Nat.le_add_right _ _)
    | inr i => exact Nat.add_lt_add_left (small i m) _
  have unique (x y) (hx : active S Z x) (hy : active S Z y) (eq : idx x = idx y) :
      x = y := by
    cases x with
    | inl e =>
      cases y with
      | inl m => exact congrArg Sum.inl (mask_injective
          (inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) eq))
      | inr j => exact absurd (show g (mask e) = q + eidx j from eq) (by have := short e hx; omega)
    | inr i =>
      cases y with
      | inl m => exact absurd (show g (mask m) = q + eidx i from eq.symm) (by have := short m hy; omega)
      | inr j =>
        have same : eidx i = eidx j := Nat.add_left_cancel (show q + eidx i = q + eidx j from eq)
        change i ∈ Z at hx
        change j ∈ Z at hy
        simp only [eidx,dite_eq_left hx,dite_eq_left hy] at same
        exact congrArg Sum.inr (congrArg Subtype.val (f.injective (Fin.ext same)))
  refine ⟨p.toFinset \ U,⟨fun a => V (idx a),?_,?_⟩,by
    rw [empty_union]
    exact disjoint_left.mpr (fun _ hx hu => (mem_sdiff.mp hx).2 hu)⟩
  · intro a ha'
    have h := bound a ha'
    obtain ⟨quota,points,shades,_⟩ := valid_ok val lk _ h
    refine ⟨⟨?_,points,shades,?_⟩,?_⟩
    · intro x hx
      obtain ⟨px,tx⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨px,?_⟩
      cases a with
      | inr i => simp [row,support]
      | inl e =>
        have okx := pick' (mask e) (mem_image_of_mem _ ha')
        have good : ¬ ((mask e).testBit x.1.val || col w (mask e) == x.2) = true := by
          intro bad
          let J (y : Cell) := if (mask e).testBit y.1.val || col w (mask e) == y.2
            then slotMask F q (g (mask e)) y else 0
          have j : (joins J p).testBit k = true :=
            (joins_bit _ _ _).mpr ⟨x,List.mem_toFinset.mp px,by simp only [J,ite_eq_left bad];exact tx⟩
          change (live ^^^ joins J p).testBit k = true at okx
          simp [Nat.testBit_xor,lk,j] at okx
        simp only [Bool.or_eq_true,beq_iff_eq,bit_mask,not_or] at good
        simpa [row,support,colour] using And.intro good.1 (Ne.symm good.2)
    · cases a with
      | inl e =>
        have cut : idx (.inl e) < q := short _ ha'
        rw [amount,ite_eq_left cut] at quota
        simp only [row,card_singleton,V]
        omega
      | inr i =>
        have cut : ¬idx (.inr i) < q := Nat.not_lt.mpr (Nat.le_add_right q (eidx i))
        rw [amount,ite_eq_right cut] at quota
        simpa [row] using quota
    intro x hx
    obtain ⟨px,tx⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨px,fun ux => ?_⟩
    have ax := avoid' x (su (mem_inter.mpr ⟨ux,px⟩))
    have bx : (joins (fun i => slotMask F q i x) (List.range (q+z))).testBit k = true :=
      (joins_bit _ _ _).mpr ⟨idx a,List.mem_range.mpr h,tx⟩
    simp [dead,Nat.testBit_xor,lk,bx] at ax
  intro a b ma mb x xa xb
  exact unique a b ma mb ((valid_ok val lk _ (bound _ ma)).2.2.2 _ (bound _ mb) x xa xb)

def domain (w : ℕ) (u : Shade) (E : List ℕ) : Bool :=
  (Stripe3.edges X3.roots).all fun m =>
    X3.roots.contains m || col w m == u || E.contains m

theorem domain_ok {w : ℕ} {u : Shade} {E : List ℕ} (h : domain w u E = true)
    (e) (m : e ∈ singles T (colour w) u) : mask e ∈ E := by
  obtain ⟨sub,sz,neq⟩ := mem_filter.mp m
  have lab : Stripe3.Listed T X3.roots := by unfold Stripe3.Listed; decide +kernel
  have r := List.all_eq_true.mp h _ (Stripe3.listed_edges lab sub)
  simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at r
  rcases r with (a|a)|a
  · have s := List.mem_toFinset.mpr a
    rw [← lab] at s
    obtain ⟨f,hf,eq⟩ := mem_image.mp s
    obtain rfl := mask_injective eq
    have := X3.tr f hf
    omega
  · exact absurd a neq
  exact a

def Success (w : ℕ) (u : Shade) (p : List Cell) (d q z : ℕ) : Prop :=
  ∀ S ⊆ singles T (colour w) u, S.card = q → ∀ Z : Finset (Fin 4), Z.card = z →
    CellTree.Tree (Assignment p.toFinset (colour w) S Z) d ∅

theorem byBank {w : ℕ} {u : Shade} {p : List Cell} {E : List ℕ}
    {d q z live : ℕ} {F : Flags} (lab : domain w u E = true)
    (room : d ≤ p.toFinset.card)
    (val : valid F live p q z = true)
    (h : allGood w p E F d q z live = true) : Success w u p d q z := by
  intro S s sq Z sz
  exact solveOne val h (fun e he => domain_ok lab e (s he)) sq sz room

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo
