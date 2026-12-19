module
public import EFL13.Rank5Local.GeometricStar
@[expose] public section

namespace EFLK8Star
open Finset LL EFL13Rank5 EFLSupplyReserve

/-- On K8 every outside point lies on seven lifted lines and on five surviving
lines in Y. For a star of two new pairs the worst left and right inequalities
occur at n = 0 and n = 1 respectively. -/
theorem ends (r r₁ p e α h : ℕ) (degree : α ≤ 7) :
    (∀ n : ℕ, n ≤ 1 →
      r + (p + e) + (7 - α) ≤ 7 + (h + (r₁ + p + e + 5 + n - 6)) ∧
      7 + n ≤ 4 + r + (h + (r₁ + p + e + 5 + n - 6))) ↔
    r + min 1 (r₁ + p + e) ≤ r₁ + α + h ∧ 4 ≤ r + (r₁ + p + e) + h := by
  constructor
  · intro test
    have low := (test 0 (by decide)).1
    have high := (test 1 (by decide)).2
    omega
  · intro tests n hn
    obtain ⟨hl,hr⟩ := tests
    omega

/-- Counting through the other exterior points. On an induced complete pair system,
the surviving lines through a vertex are in bijection with the other vertices. -/
theorem degree_on_pairs {H : Finset Line} {Y : Line} (g : Space F)
    (part : H ⊆ F) (pair : ∀ M ∈ H, (M ∩ Y).card = 2)
    (cover : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∃ M ∈ H, x ∈ M ∧ y ∈ M)
    {x : P} (hx : x ∈ Y) : (thru H x).card = Y.card - 1 := by
  classical
  have one (M : ↥(thru H x)) : ∃! y, y ∈ (M.val ∩ Y).erase x := by
    have hm := mem_thru.mp M.property
    have size := card_erase_of_mem (mem_inter.mpr ⟨hm.2,hx⟩)
    have card2 := pair _ hm.1
    exact card_eq_one.mp (by omega : ((M.val ∩ Y).erase x).card = 1) |>.elim
      (fun z hz => ⟨z,by simp [hz],fun y h => by simpa [hz] using h⟩)
  let f (M : ↥(thru H x)) : P := (one M).exists.choose
  have spec (M : ↥(thru H x)) := (one M).exists.choose_spec
  have image_eq : (univ.image f) = Y.erase x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨M,_,rfl⟩ := mem_image.mp hy
      have q := mem_erase.mp (spec M)
      exact mem_erase.mpr ⟨q.1,(mem_inter.mp q.2).2⟩
    · intro hy
      obtain ⟨ne,inside⟩ := mem_erase.mp hy
      obtain ⟨M,hm,xm,ym⟩ := cover x hx y inside ne.symm
      let S : ↥(thru H x) := ⟨M,mem_thru.mpr ⟨hm,xm⟩⟩
      exact mem_image.mpr ⟨S,mem_univ _,(one S).unique (spec S) (mem_erase.mpr ⟨ne,mem_inter.mpr ⟨ym,inside⟩⟩)⟩
  have inj : Function.Injective f := by
    intro M N eq
    apply Subtype.ext
    by_contra ne
    have m := mem_thru.mp M.property
    have n := mem_thru.mp N.property
    have u := mem_erase.mp (spec M)
    have v := mem_erase.mp (spec N)
    have right : f M ∈ N.val := eq ▸ (mem_inter.mp v.2).1
    have bound := g.linear M.val (part m.1) N.val (part n.1) ne
    have large : 1 < (M.val ∩ N.val).card := one_lt_card.mpr
      ⟨f M,mem_inter.mpr ⟨(mem_inter.mp u.2).1,right⟩,x,mem_inter.mpr ⟨m.2,n.2⟩,u.1⟩
    omega
  have eq := congrArg Finset.card image_eq
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_coe, card_erase_of_mem hx] using eq

abbrev outside (L : Line) : Line := univ \ L
abbrev core (F : Finset Line) (L : Line) := Anc F L ∪ Out F L
abbrev induced (F : Finset Line) (L Y : Line) :=
  (core F L).filter (fun M => M \ L ⊆ Y)
abbrev pairSystem (F : Finset Line) (L : Line) := ∀ M ∈ core F L, (M \ L).card = 2

theorem induced_degree (g : Space F) (pairs : pairSystem F L)
    (sub : Y ⊆ outside L) (hx : x ∈ Y) :
    (thru (induced F L Y) x).card = Y.card - 1 := by
  apply degree_on_pairs g
  · intro M hm
    rcases mem_union.mp (mem_filter.mp hm).1 with h | h <;> exact (mem_filter.mp h).1
  · intro M hm
    obtain ⟨inc,ins⟩ := mem_filter.mp hm
    have same : M ∩ Y = M \ L := by
      ext t
      constructor
      · intro ht
        obtain ⟨m,y⟩ := mem_inter.mp ht
        exact mem_sdiff.mpr ⟨m,(mem_sdiff.mp (sub y)).2⟩
      · intro ht
        exact mem_inter.mpr ⟨(mem_sdiff.mp ht).1,ins ht⟩
    rw [same,pairs M inc]
  · intro i hi j hj ne
    obtain ⟨M,hm,im,jm⟩ := g.complete i j ne
    have ii : i ∈ M \ L := mem_sdiff.mpr ⟨im,(mem_sdiff.mp (sub hi)).2⟩
    have jj : j ∈ M \ L := mem_sdiff.mpr ⟨jm,(mem_sdiff.mp (sub hj)).2⟩
    have two := one_lt_card.mpr ⟨i,ii,j,jj,ne⟩
    have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,Or.inr two⟩
    have ml : M ≠ L := by rintro rfl; exact (mem_sdiff.mp ii).2 im
    have inc : M ∈ core F L := mem_union.mpr ((hp_cases hp).resolve_left ml)
    have eq : M \ L = {i,j} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (insert_subset ii (singleton_subset_iff.mpr jj))
      simp [pairs M inc,ne]
    refine ⟨M,mem_filter.mpr ⟨inc,?_⟩,im,jm⟩
    rw [eq]
    exact insert_subset hi (singleton_subset_iff.mpr hj)
  · exact hx

abbrev remain (L : Line) (u v : P) : Line := univ \ insert u (insert v L)

theorem hy_eq_induced (g : Space F) (hu : u ∉ L) (hv : v ∉ L) :
    hy F L u v = induced F L (remain L u v) := by
  ext M
  constructor
  · intro h
    obtain ⟨hp,ml,um,vm⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_union.mpr ((hp_cases hp).resolve_left ml),?_⟩
    intro x hx
    obtain ⟨xm,nl⟩ := mem_sdiff.mp hx
    simp only [remain,mem_sdiff,mem_univ,true_and,mem_insert]
    exact fun q => q.elim (fun eq => um (eq ▸ xm)) (fun q => q.elim (fun eq => vm (eq ▸ xm)) nl)
  · intro h
    obtain ⟨inc,ins⟩ := mem_filter.mp h
    have hp : M ∈ Hp F L := (mem_union.mp inc).elim (fun ha => anc_subset_hp ha) (fun ho => out_subset_hp g ho)
    have ml : M ≠ L := by
      have n := two_sdiff g inc
      rintro rfl
      simp at n
    have off {x : P} (out : x ∉ L) (hit : x ∈ M) : x ∈ remain L u v := ins (mem_sdiff.mpr ⟨hit,out⟩)
    exact mem_filter.mpr ⟨hp,ml,fun hit => (mem_sdiff.mp (off hu hit)).2 (by simp),
      fun hit => (mem_sdiff.mp (off hv hit)).2 (by simp)⟩

theorem seven (g : Space F) (pairs : pairSystem F L) (h5 : L.card = 5) (hx : x ∉ L) : d F L x = 7 := by
  have equ : induced F L (outside L) = core F L := by
    apply filter_true_of_mem
    intro M _ y h
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  have dt := induced_degree g pairs (Subset.rfl : outside L ⊆ outside L) (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  rw [equ,show thru (core F L) x = thru (Anc F L) x ∪ thru (Out F L) x from filter_union _ _ _] at dt
  have dis : Disjoint (thru (Anc F L) x) (thru (Out F L) x) :=
    anc_disjoint_out.mono (filter_subset _ _) (filter_subset _ _)
  rw [card_union_of_disjoint dis,card_outside_eight h5] at dt
  exact dt

abbrev liveRows (F : Finset Line) (L : Line) (u v a : P) :=
  ((thru (Anc F L) a).filter (fun M => u ∉ M ∧ v ∉ M)).card
abbrev zPairs (F : Finset Line) (L : Line) (u v a : P) :=
  ((E F L).filter (fun e => e.1 = a ∧ (e.2 = u ∨ e.2 = v))).card

theorem unused_pair (g : Space F) (hl : L ∈ F) (ah : a₀ ∈ L) (unused : r F L a₀ = 0)
    (yl : y ∉ L) : (a₀,y) ∈ E F L := by
  have noAnc : thru (Anc F L) a₀ = ∅ := card_eq_zero.mp unused
  obtain ⟨M,hm,am,ym⟩ := g.complete a₀ y (fun eq => yl (eq ▸ ah))
  have lne : M ≠ L := fun eq => yl (eq ▸ ym)
  have small : M.card ≤ 2 := by
    by_contra! h
    have dis : ¬ Disjoint M L := fun dj => disjoint_left.mp dj am ah
    have plus := card_sdiff_add_card_inter M L
    have lin := g.linear M hm L hl lne
    have anc : M ∈ Anc F L := mem_filter.mpr ⟨hm,lne,dis,by omega⟩
    exact notMem_empty M (noAnc ▸ mem_thru.mpr ⟨anc,am⟩)
  have neq : a₀ ≠ y := fun eq => yl (eq ▸ ah)
  have eq : ({a₀,y} : Line) = M := eq_of_subset_of_card_le
    (insert_subset am (singleton_subset_iff.mpr ym)) (by simpa [neq] using small)
  exact mem_E.mpr ⟨ah,yl,eq.symm ▸ hm⟩

/-- Sufficient inequalities for selecting two additional pairs at an unused anchor.
The certificate consists of points and lines and contains no local colours. -/
theorem colorable (g : Space F) (cap : ∀ M ∈ F, M.card ≤ 5)
    (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) (hl : L ∈ F) (h5 : L.card = 5)
    (pairs : pairSystem F L) (hu : u ∉ L) (hv : v ∉ L) (uv : u ≠ v)
    (a₀ : P) (ah : a₀ ∈ L) (unused : r F L a₀ = 0)
    (M₀ : Finset Line)
    (msub : M₀ ⊆ (Hp F L).filter (fun M => M ≠ L ∧ (u ∈ M ∨ v ∈ M)))
    (mout : ∀ M ∈ M₀, M ∈ Out F L)
    (mdis : ∀ M ∈ M₀, ∀ N ∈ M₀, M ≠ N → Disjoint M N)
    (mcap : ∀ D ∈ F, u ∈ D → v ∈ D →
      let k := if D ∈ M₀ then 6 else 5
      ((thru (Hp F L) u).erase D \ M₀).card ≤ k ∧ ((thru (Hp F L) v).erase D \ M₀).card ≤ k)
    (endsOK : ∀ e ∈ (E F L).filter (fun e => e.2 ≠ u ∧ e.2 ≠ v),
      let a := e.1
      let y := e.2
      let r₁ := liveRows F L u v a
      let B := r₁ + zPairs F L u v a + (if a = a₀ then 2 else 0)
      let h := if ∃ M ∈ M₀, y ∈ M then 1 else 0
      r F L a + min 1 B ≤ r₁ + α F L y + h ∧ 4 ≤ r F L a + B + h) :
    EFL13Completion.Colorable F := by
  classical
  let Y := remain L u v
  have y6 : Y.card = 6 := by
    simp [Y,remain,card_sdiff_of_subset (subset_univ _),card_insert_of_notMem,hu,hv,uv,h5]
  have sub : Y ⊆ outside L := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp hx).2 ?_⟩
    exact mem_insert_of_mem (mem_insert_of_mem h)
  have noAnc : thru (Anc F L) a₀ = ∅ := card_eq_zero.mp unused
  have no {M : Line} (hm : M ∈ hy F L u v) : a₀ ∉ M := by
    intro hit
    obtain ⟨hp,ml,_,_⟩ := mem_filter.mp hm
    rcases (hp_cases hp).resolve_left ml with anc | out
    · have h := mem_thru.mpr ⟨anc,hit⟩
      exact notMem_empty M (noAnc ▸ h)
    · exact disjoint_left.mp (mem_filter.mp out).2 hit ah
  have through (x : P) (hx : x ∈ Y) : (thru (hy F L u v) x).card = 5 := by
    rw [hy_eq_induced g hu hv,induced_degree g pairs sub hx,y6]
  have legal : star a₀ Y ⊆ (E F L).filter (fun e => e.2 ≠ u ∧ e.2 ≠ v) := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    have yl := (mem_sdiff.mp (sub hy)).2
    have az := (mem_sdiff.mp hy).2
    exact mem_filter.mpr ⟨unused_pair g hl ah unused yl,
      fun eq => az (eq.symm ▸ mem_insert_self _ _),fun eq => az (eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
  let plan : GeometricStar F := {
    L := L, hL := hl, h5 := h5, z₁ := u, z₂ := v, hz₁ := hu, hz₂ := hv, hzne := uv,
    M₀ := M₀, hM₀_sub := msub, hM₀_out := mout, hM₀_disj := mdis, hM₀_cap := mcap,
    anchor := a₀, possible := Y, required := ∅, need := 2, legal := legal,
    sub := empty_subset _, lower := by simp, upper := by omega,
    cap := fun _ => by simp [noAnc],
    geometric := Or.inr ⟨rfl,rfl,fun _ h => no h,by
      intro y hym
      have eq : EFLSupplyStar.hits (hy F L u v) a₀ y = thru (hy F L u v) y := by
        ext N
        simp only [EFLSupplyStar.hits,thru,mem_filter]
        exact ⟨fun h => ⟨h.1,h.2.resolve_left (no (mem_filter.mpr h.1))⟩,fun h => ⟨h.1,Or.inr h.2⟩⟩
      rw [eq,through _ hym],by
      intro M hm
      obtain ⟨inc,ins⟩ := mem_filter.mp ((hy_eq_induced g hu hv) ▸ hm)
      have card := pairs M inc
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (M \ L).card)
      refine ⟨⟨x,ins hx,(mem_sdiff.mp hx).1⟩,?_⟩
      by_contra! h
      have inc' : Y ⊆ M \ L := fun y hy => mem_sdiff.mpr ⟨h y hy,(mem_sdiff.mp (sub hy)).2⟩
      have := card_le_card inc'
      omega⟩,
    hLR := by
      intro e he n _ hi
      obtain ⟨inh,nu,nv⟩ := mem_filter.mp he
      have yl := (mem_E.mp inh).2.1
      have ymem : e.2 ∈ Y := by simp [Y,remain,nu,nv,yl]
      have full := seven g pairs h5 yl
      have hs : α F L e.2 + o F L e.2 = 7 := full
      have alpha : α F L e.2 ≤ 7 := by omega
      have outsideEq : o F L e.2 = 7 - α F L e.2 := by omega
      have localEq : ((thru (Hp F L) e.2).filter (fun M => M ≠ L ∧ u ∉ M ∧ v ∉ M)).card = 5 := by
        convert through e.2 ymem using 2
        ext M
        simp [hy,thru,and_assoc,and_left_comm,and_comm]
      have h := (ends _ _ _ _ _ _ alpha).2 (endsOK e he) n (by simpa [ymem] using hi)
      dsimp only
      rw [localEq,full,outsideEq]
      refine ⟨h.1, h.2.trans ?_⟩
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _ }
  exact plan.colorable g cap shape

end EFLK8Star
