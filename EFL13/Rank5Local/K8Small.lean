module
public import EFL13.Rank5Local.K8Dense
@[expose] public section

namespace EFLK8Star
open Finset LL EFL13Rank5

/-- The non-crossing lines other than the five project bijectively to the 28 pairs. -/
theorem core_card (g : Space F) (pairs : pairSystem F L) (h5 : L.card = 5) : (core F L).card = 28 := by
  classical
  have eq : (core F L).image (fun M => M \ L) = (outside L).powersetCard 2 := by
    ext B
    constructor
    · intro h
      obtain ⟨M,hm,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,pairs M hm⟩
    · intro h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
      obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
      have xx : x ∈ B := by simp [eq]
      have yy : y ∈ B := by simp [eq]
      obtain ⟨M,hm,xm,ym⟩ := g.complete x y ne
      have mx : x ∈ M \ L := mem_sdiff.mpr ⟨xm,(mem_sdiff.mp (sub xx)).2⟩
      have my : y ∈ M \ L := mem_sdiff.mpr ⟨ym,(mem_sdiff.mp (sub yy)).2⟩
      have big := one_lt_card.mpr ⟨x,mx,y,my,ne⟩
      have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,Or.inr big⟩
      have ml : M ≠ L := fun e => (mem_sdiff.mp mx).2 (e ▸ xm)
      have inc := mem_union.mpr ((hp_cases hp).resolve_left ml)
      refine mem_image.mpr ⟨M,inc,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · rw [eq]; exact insert_subset mx (singleton_subset_iff.mpr my)
      · exact le_of_eq ((pairs M inc).trans sz.symm)
  have incl (M : Line) (hm : M ∈ core F L) : M ∈ F :=
    (mem_union.mp hm).elim (fun ha => (mem_filter.mp ha).1) (fun ho => (mem_filter.mp ho).1)
  have inj : (↑(core F L) : Set Line).InjOn (fun M => M \ L) := by
    intro M hm N hn e
    change M \ L = N \ L at e
    by_contra ne
    have := g.linear M (incl _ hm) N (incl _ hn) ne
    have small : M \ L ⊆ M ∩ N := fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp (e ▸ hx)).1⟩
    have le := card_le_card small
    rw [pairs _ hm] at le
    omega
  have total := congrArg Finset.card eq
  rw [card_image_of_injOn inj,card_powersetCard,card_outside_eight h5] at total
  exact total

theorem cross_budget (g : Space F) (pairs : pairSystem F L) (hl : L ∈ F) (h5 : L.card = 5) :
    29 + (E F L).card ≤ F.card := by
  classical
  let cross (e : P × P) : Line := {e.1,e.2}
  let T := (E F L).image cross
  have neq {e : P × P} (he : e ∈ E F L) : e.1 ≠ e.2 :=
    fun h => (mem_E.mp he).2.1 (h ▸ (mem_E.mp he).1)
  have ti : T.card = (E F L).card := by
    apply card_image_of_injOn
    intro e he f hf eq
    have first : e.1 ∈ cross f := eq ▸ mem_insert_self _ _
    have last : e.2 ∈ cross f := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [cross,mem_insert,mem_singleton] at first last
    obtain ⟨el,en,_⟩ := mem_E.mp he
    obtain ⟨fl,fn',_⟩ := mem_E.mp hf
    exact Prod.ext (first.resolve_right (fun k => fn' (k ▸ el)))
      (last.resolve_left (fun k => en (k.symm ▸ fl)))
  let C := core F L
  have lc : L ∉ C := fun h => by have := pairs L h; simp at this
  have lt' : L ∉ T := by
    intro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    have hcard : (cross e).card = 2 := card_pair (neq he)
    rw [eq,h5] at hcard
    omega
  have dis : Disjoint C T := by
    apply disjoint_left.mpr
    intro M hm ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    have size := pairs _ hm
    have sub : cross e \ L ⊆ {e.2} := by
      intro x hx
      obtain ⟨hx,xl⟩ := mem_sdiff.mp hx
      exact (mem_insert.mp hx).resolve_left (fun eq => xl (eq.symm ▸ (mem_E.mp he).1))
    have := card_le_card sub
    simp at this
    omega
  have coverage : insert L (C ∪ T) ⊆ F := by
    intro M hm
    rcases mem_insert.mp hm with rfl | hm
    · exact hl
    rcases mem_union.mp hm with hc | ht
    · exact (mem_union.mp hc).elim (fun ha => (mem_filter.mp ha).1) (fun ho => (mem_filter.mp ho).1)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      exact (mem_E.mp he).2.2
  have le := card_le_card coverage
  rw [card_insert_of_notMem (by simpa using And.intro lc lt'),card_union_of_disjoint dis,ti,core_card g pairs h5] at le
  omega

theorem few_lines (g : Space F) (cap : ∀ M ∈ F, M.card ≤ 5)
    (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) (hl : L ∈ F) (h5 : L.card = 5)
    (pairs : pairSystem F L) (a₀ : P) (ah : a₀ ∈ L) (unused : r F L a₀ = 0)
    (small : F.card ≤ 39) : EFL13Completion.Colorable F := by
  classical
  let X := E F L
  let A := X.filter (fun e => e.1 = a₀)
  let B := X.filter (fun e => e.1 ≠ a₀)
  have starEq : A = (outside L).image (fun y => (a₀,y)) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,h₀⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨e.2,mem_sdiff.mpr ⟨mem_univ _,(mem_E.mp he).2.1⟩,Prod.ext h₀.symm rfl⟩
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨unused_pair g hl ah unused (mem_sdiff.mp hy).2,rfl⟩
  have ac : A.card = 8 := by
    rw [starEq,card_image_of_injective _ (fun x y eq => congrArg Prod.snd eq),card_outside_eight h5]
  have bc : B.card ≤ 2 := by
    have bd := cross_budget g pairs hl h5
    have partition : A.card+B.card=X.card := card_filter_add_card_filter_not _
    change 29+X.card ≤ F.card at bd
    omega
  have left (a : P) (hal : a ∈ L) (ne : a ≠ a₀) :
      3 ≤ r F L a ∧ (0 < BKW.degL X a → X.filter (fun e => e.1 = a) = B) := by
    have sub : X.filter (fun e => e.1 = a) ⊆ B := by
      intro e he
      obtain ⟨xe,eq⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨xe,fun h => ne (eq.symm.trans h)⟩
    have bd := card_le_card sub
    have budget := left_budget5 g hl h5 hal
    have noEx : ex F L a = 0 := by
      apply sum_eq_zero
      intro M hm
      simp [pairs M (mem_union_left _ (mem_thru.mp hm).1)]
    rw [noEx,Nat.add_zero] at budget
    change BKW.degL X a + 2 * r F L a = 8 at budget
    change BKW.degL X a ≤ B.card at bd
    refine ⟨by omega,fun pos => eq_of_subset_of_card_le sub ?_⟩
    change B.card ≤ BKW.degL X a
    omega
  apply dense g cap shape hl h5 pairs a₀ ah unused (fun a h ne => (left a h ne).1)
  intro x xl
  have right := right_budget5 g hl h5 xl
  suffices BKW.degR X x ≤ 2 by
    change BKW.degR X x + α F L x = 5 at right
    omega
  by_cases empty : B = ∅
  · have sub : X.filter (fun e => e.2 = x) ⊆ {(a₀,x)} := by
      intro e he
      obtain ⟨inh,eq⟩ := mem_filter.mp he
      have same : e.1 = a₀ := by
        by_contra h
        exact notMem_empty e (empty ▸ mem_filter.mpr ⟨inh,h⟩)
      exact mem_singleton.mpr (Prod.ext same eq)
    exact (card_le_card sub).trans (by simp)
  · obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨inh,ne⟩ := mem_filter.mp he
    have pos : 0 < BKW.degL X e.1 := card_pos.mpr ⟨e,mem_filter.mpr ⟨inh,rfl⟩⟩
    have allB := (left e.1 (mem_E.mp inh).1 ne).2 pos
    have sub : X.filter (fun f => f.2 = x) ⊆ {(a₀,x),(e.1,x)} := by
      intro f hf
      obtain ⟨inf,fx⟩ := mem_filter.mp hf
      by_cases same : f.1 = a₀
      · exact mem_insert.mpr (Or.inl (Prod.ext same fx))
      · have hb : f ∈ B := mem_filter.mpr ⟨inf,same⟩
        have hf' := mem_filter.mp (allB.symm ▸ hb)
        exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext hf'.2 fx))
    exact (card_le_card sub).trans (card_insert_le _ _ |>.trans (by simp))

end EFLK8Star
