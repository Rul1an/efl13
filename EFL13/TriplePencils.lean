module
public import EFL13.Critical
public import EFL13.DisjointAnchors
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section

namespace EFL13Pencils
open Finset EFL13Geometry
abbrev Col (S : Family) (k : ℕ) := EFLCritical.Colorable S k

theorem join {S T : Family} {k l : ℕ} (a : Col S k) (b : Col T l) : Col (S ∪ T) (k+l) := by
  classical
  obtain ⟨c,hc,gc⟩ := a
  obtain ⟨d,hd,gd⟩ := b
  refine ⟨fun L => if L ∈ S then c L else k + d L, ?_, ?_⟩
  · intro L hl
    by_cases h : L ∈ S <;> simp only [h,ite_true,ite_false]
    · have := hc L h; omega
    · have := hd L ((mem_union.mp hl).resolve_left h); omega
  · intro L hl M hm ne meet
    by_cases a : L ∈ S <;> by_cases b : M ∈ S <;> simp only [a,b,ite_true,ite_false]
    · exact gc L a M b ne meet
    · have := hc L a; omega
    · have := hc M b; omega
    · have := gd L ((mem_union.mp hl).resolve_left a) M ((mem_union.mp hm).resolve_left b) ne meet
      omega

theorem own {S : Family} {k : ℕ} (bound : S.card ≤ k) : Col S k := by
  classical
  let e := Fintype.equivFin ↥S
  refine ⟨fun L => if h : L ∈ S then (e ⟨L,h⟩).val else 0, ?_, ?_⟩
  · intro L h
    simp only [dite_eq_left h]
    have := (e ⟨L,h⟩).isLt
    simpa only [Fintype.card_coe] using this.trans_le (by simpa using bound)
  · intro L h M h' ne _ eq
    simp only [dite_eq_left h,dite_eq_left h'] at eq
    exact ne (congrArg Subtype.val (e.injective (Fin.ext eq)))

private theorem cross_bound {Q S : Family} (g : LL.Space Q) (sub : S ⊆ Q)
    {x y : Fin 13} {L : Line} (xc : ∀ M ∈ S, x ∈ M) (yc : ∀ M ∈ S, y ∉ M)
    (xl : x ∉ L) (yl : y ∈ L) (l3 : L.card = 3) :
    (S.filter (fun M => (L ∩ M).Nonempty)).card ≤ 2 := by
  have n := LL.countVia (S.filter (fun M => (L ∩ M).Nonempty)) (L.erase y)
    (fun M p => p ∈ M) (by
      intro M m
      obtain ⟨sm,z,hz⟩ := mem_filter.mp m
      obtain ⟨zl,zm⟩ := mem_inter.mp hz
      exact ⟨z,mem_erase.mpr ⟨fun e => yc M sm (e ▸ zm),zl⟩,zm⟩) (by
      intro A a B b p hp ha hb
      have ap := (mem_filter.mp a).1
      have bp := (mem_filter.mp b).1
      exact g.eq (sub ap) (sub bp) (fun e => xl (e ▸ (mem_erase.mp hp).2) : p ≠ x)
        ha (xc A ap) hb (xc B bp))
  rwa [card_erase_of_mem yl,l3] at n

private theorem two_classes {Q A B : Family} (g : LL.Space Q) (aQ : A ⊆ Q) (bQ : B ⊆ Q)
    {x y : Fin 13} (ac : ∀ M ∈ A, x ∈ M ∧ y ∉ M) (bc : ∀ M ∈ B, y ∈ M ∧ x ∉ M)
    (a3 : ∀ M ∈ A, M.card = 3) (b3 : ∀ M ∈ B, M.card = 3)
    {k : ℕ} (four : 4 ≤ k) (ak : A.card ≤ k) (bk : B.card ≤ k) : Col (A ∪ B) k := by
  classical
  let e := Fintype.equivFin ↥A
  let c (M : ↥A) := (e M).val
  have ci : Function.Injective c := fun _ _ h => e.injective (Fin.ext h)
  let bad (L : ↥B) := (A.attach.filter (fun M => (L.val ∩ M.val).Nonempty)).image c
  have badspec (L : ↥B) (v : ℕ) : v ∈ bad L ↔ ∃ M : ↥A, (L.val ∩ M.val).Nonempty ∧ c M = v := by
    simp [bad]
  have block (L : ↥B) : (bad L).card ≤ 2 := by
    have hh := cross_bound g aQ (fun M h => (ac M h).1) (fun M h => (ac M h).2)
      (bc _ L.property).2 (bc _ L.property).1 (b3 _ L.property)
    have incl : ∀ M ∈ A.attach.filter (fun M => (L.val ∩ M.val).Nonempty),
        M.val ∈ A.filter (fun M => (L.val ∩ M).Nonempty) :=
      fun M hm => mem_filter.mpr ⟨M.property,(mem_filter.mp hm).2⟩
    exact card_image_le.trans ((card_le_card_of_injOn Subtype.val incl (fun _ _ _ _ h => Subtype.ext h)).trans hh)
  let allowed (L : ↥B) := range k \ bad L
  have hall (s : Finset ↥B) : s.card ≤ (s.biUnion allowed).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨L,ls⟩
    · simp
    by_cases small : s.card ≤ 2
    · have h := le_card_sdiff (bad L) (range k)
      rw [card_range] at h
      have i := card_le_card (show allowed L ⊆ s.biUnion allowed from
        fun _ h => mem_biUnion.mpr ⟨L,ls,h⟩)
      have := block L
      change _ ≤ (s.biUnion allowed).card at i
      change (range k \ bad L).card ≤ (s.biUnion allowed).card at i
      omega
    · have incl : range k ⊆ s.biUnion allowed := by
        intro v hv
        by_contra miss
        have allbad (N : ↥B) (n : N ∈ s) : v ∈ bad N := by
          by_contra free
          exact miss (mem_biUnion.mpr ⟨N,n,mem_sdiff.mpr ⟨hv,free⟩⟩)
        obtain ⟨M,_,mv⟩ := (badspec L v).mp (allbad L ls)
        have h := cross_bound g bQ (fun N n => (bc N n).1) (fun N n => (bc N n).2)
          (ac _ M.property).2 (ac _ M.property).1 (a3 _ M.property)
        apply small
        apply le_trans _ h
        apply card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ eq => Subtype.ext eq)
        intro N n
        obtain ⟨M',hit,mv'⟩ := (badspec N v).mp (allbad N n)
        obtain rfl : M' = M := ci (mv'.trans mv.symm)
        exact mem_filter.mpr ⟨N.property,by rwa [inter_comm]⟩
      have b := card_le_univ s
      rw [Fintype.card_coe] at b
      have h := card_le_card incl
      rw [card_range] at h
      omega
  obtain ⟨d,di,dh⟩ := (all_card_le_biUnion_card_iff_existsInjective' allowed).mp hall
  let col (M : Line) := if h : M ∈ A then c ⟨M,h⟩ else if h : M ∈ B then d ⟨M,h⟩ else 0
  have aok (M : Line) (m : M ∈ A) : col M = c ⟨M,m⟩ := by simp [col,m]
  have bok (M : Line) (m : M ∈ B) : col M = d ⟨M,m⟩ := by
    have h : M ∉ A := fun a => (ac M a).2 (bc M m).1
    simp [col,h,m]
  have apart {L M : Line} (a : L ∈ A) (b : M ∈ B) (meet : (M ∩ L).Nonempty) :
      col L ≠ col M := by
    rw [aok _ a,bok _ b]
    exact fun eq => (mem_sdiff.mp (dh ⟨M,b⟩)).2 ((badspec _ _).mpr ⟨⟨L,a⟩,meet,eq⟩)
  refine ⟨col,?_,?_⟩
  · intro L h
    rcases mem_union.mp h with a | b
    · rw [aok _ a]
      have h := (e ⟨L,a⟩).isLt
      exact h.trans_le (by simpa using ak)
    · rw [bok _ b]; exact mem_range.mp (mem_sdiff.mp (dh ⟨L,b⟩)).1
  · intro L h M h' ne hit
    rcases mem_union.mp h with a|b <;> rcases mem_union.mp h' with a'|b'
    · rw [aok _ a,aok _ a']; exact fun h => ne (congrArg Subtype.val (ci h))
    · exact apart a b' (by rwa [inter_comm])
    · exact (apart a' b hit).symm
    · rw [bok _ b,bok _ b']; exact fun h => ne (congrArg Subtype.val (di h))

private theorem star_size {Q S : Family} (g : LL.Space Q) (sub : S ⊆ Q)
    {V : Line} (inside : ∀ L ∈ S, L ⊆ V) (tri : ∀ L ∈ S, L.card = 3)
    {x : Fin 13} (xV : x ∈ V) (xc : ∀ L ∈ S, x ∈ L) :
    2 * S.card ≤ V.card - 1 := by
  have dis : (S : Set Line).PairwiseDisjoint (fun L => L.erase x) := by
    intro L hl M hm ne
    apply disjoint_left.mpr
    intro y yl ym
    exact ne (g.eq (sub hl) (sub hm) (mem_erase.mp yl).1
      (mem_erase.mp yl).2 (xc L hl) (mem_erase.mp ym).2 (xc M hm))
  have unionSub : S.biUnion (fun L => L.erase x) ⊆ V.erase x := by
    intro y hy
    obtain ⟨L,hl,h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,inside L hl (mem_erase.mp h).2⟩
  have h := card_le_card unionSub
  rw [card_biUnion dis,card_erase_of_mem xV] at h
  have eq : ∑ L ∈ S, (L.erase x).card = ∑ _L ∈ S, 2 := sum_congr rfl
    (fun L hl => by rw [card_erase_of_mem (xc L hl),tri L hl])
  rw [eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at h
  exact h

/-- Two pencils of triples on at most 2k+1 points can share k colours for k ≥ 5. -/
theorem two_pencils {Q T : Family} (g : LL.Space Q) (sub : T ⊆ Q) {V : Line}
    (inside : ∀ L ∈ T, L ⊆ V) (tri : ∀ L ∈ T, L.card = 3)
    {x y : Fin 13} (xy : x ≠ y) (xV : x ∈ V) (yV : y ∈ V)
    (hit : ∀ L ∈ T, x ∈ L ∨ y ∈ L) {k : ℕ} (five : 5 ≤ k)
    (bound : V.card ≤ 2*k+1) : Col T k := by
  classical
  let A := T.filter (fun L => x ∈ L ∧ y ∉ L)
  let B := T.filter (fun L => y ∈ L ∧ x ∉ L)
  let J := T.filter (fun L => x ∈ L ∧ y ∈ L)
  have incl (L : Line) (hl : L ∈ T) : L ∈ (A ∪ B) ∪ J := by
    rcases hit L hl with a|b
    · by_cases b : y ∈ L
      · exact mem_union_right _ (mem_filter.mpr ⟨hl,a,b⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,a,b⟩))
    · by_cases a : x ∈ L
      · exact mem_union_right _ (mem_filter.mpr ⟨hl,a,b⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,b,a⟩))
  have j1 : J.card ≤ 1 := card_le_one.mpr (fun L hl M hm =>
    g.eq (sub (mem_filter.mp hl).1) (sub (mem_filter.mp hm).1) xy
      (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2 (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)
  have Astar : A ∪ J ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have Bstar : B ∪ J ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have nA := star_size g (Astar.trans sub) (fun L h => inside L (Astar h))
    (fun L h => tri L (Astar h)) xV (fun L h => by
      rcases mem_union.mp h with a|j
      · exact (mem_filter.mp a).2.1
      · exact (mem_filter.mp j).2.1)
  have nB := star_size g (Bstar.trans sub) (fun L h => inside L (Bstar h))
    (fun L h => tri L (Bstar h)) yV (fun L h => by
      rcases mem_union.mp h with b|j
      · exact (mem_filter.mp b).2.1
      · exact (mem_filter.mp j).2.2)
  rw [card_union_of_disjoint (show Disjoint A J from disjoint_left.mpr
    (fun _ a j => (mem_filter.mp a).2.2 (mem_filter.mp j).2.2))] at nA
  rw [card_union_of_disjoint (show Disjoint B J from disjoint_left.mpr
    (fun _ b j => (mem_filter.mp b).2.2 (mem_filter.mp j).2.1))] at nB
  have cl : Col (A ∪ B) (k-J.card) := two_classes g
    ((filter_subset _ _ : A ⊆ T).trans sub) ((filter_subset _ _ : B ⊆ T).trans sub)
    (fun M m => (mem_filter.mp m).2) (fun M m => (mem_filter.mp m).2)
    (fun M m => tri M (mem_filter.mp m).1) (fun M m => tri M (mem_filter.mp m).1)
    (by omega) (show A.card ≤ k - J.card by omega) (show B.card ≤ k - J.card by omega)
  have fin := EFLCritical.restrict (show T ⊆ (A ∪ B) ∪ J from fun L hl => incl L hl)
    (join cl (own (le_refl J.card)))
  rwa [Nat.sub_add_cancel (by omega : J.card ≤ k)] at fin

/-- A four-point transversal of a linear triple family on thirteen points costs at most eleven colours. -/
theorem four_points {Q T : Family} (g : LL.Space Q) (sub : T ⊆ Q)
    (tri : ∀ L ∈ T, L.card = 3) {X : Line} (four : X.card = 4)
    (hit : ∀ L ∈ T, (L ∩ X).Nonempty) : Col T 11 := by
  classical
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp four
  let A := T.filter (fun L => a ∈ L ∨ b ∈ L)
  let B := T \ A
  have sA : A ⊆ T := filter_subset _ _
  have sB : B ⊆ T := sdiff_subset
  have ca : Col A 6 := two_pencils g (sA.trans sub) (V:=univ) (fun _ _ => subset_univ _)
    (fun L h => tri L (sA h)) ab (mem_univ _) (mem_univ _)
    (fun _ h => (mem_filter.mp h).2) (by decide) (by decide)
  have noab (L : Line) (l : L ∈ B) : a ∉ L ∧ b ∉ L := by
    have := (mem_sdiff.mp l).2
    simpa [A,sB l,not_or] using this
  let V : Line := univ \ {a,b}
  have vc : V.card = 11 := by simp [V,card_sdiff_of_subset,card_pair ab]
  have cb : Col B 5 := two_pencils g (sB.trans sub) (V:=V) (by
    intro L l x hx
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨fun e => (noab L l).1 (e ▸ hx), fun e => (noab L l).2 (e ▸ hx)⟩)
    (fun L h => tri L (sB h)) cd (by simp [V,Ne.symm ac,Ne.symm bc])
    (by simp [V,Ne.symm ad,Ne.symm bd]) (by
      intro L h
      obtain ⟨x,hx⟩ := hit L (sB h)
      obtain ⟨xl,mem⟩ := mem_inter.mp hx
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact False.elim ((noab L h).1 xl)
      · exact False.elim ((noab L h).2 xl)
      · exact Or.inl xl
      · exact Or.inr xl) (by decide) (by omega)
  apply EFLCritical.restrict _ (join ca cb)
  intro L l
  by_cases h : L ∈ A
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.mpr ⟨l,h⟩)

end EFL13Pencils
