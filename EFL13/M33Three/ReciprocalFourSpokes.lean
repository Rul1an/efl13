module
public import EFL13.M33Three.ReciprocalBank
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry Finset

theorem fourSpokes {ι : Type} [DecidableEq ι] (S : Finset ι) (hs : S.card ≤ 4)
    (x y : ι → Fin 13 → Prop)
    (xp : ∀ i ∈ S, ∀ u v, x i u → x i v → u = v)
    (yp : ∀ i ∈ S, ∀ u v, y i u → y i v → u = v)
    (xc : ∀ u, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, x i u → x j u → x k u →
      i = j ∨ i = k ∨ j = k)
    (yc : ∀ u, ∀ i ∈ S, ∀ j ∈ S, y i u → y j u → i = j) :
    ∃ f : ι → Fin 13, Set.InjOn f (↑S : Set ι) ∧
      ∀ i ∈ S, 9 ≤ (f i).val ∧ ¬x i (f i) ∧ ¬y i (f i) := by
  classical
  let L : Line := univ.filter (fun u => 9 ≤ u.val)
  have size : L.card = 4 := by decide +kernel
  let a := fun i : ↥S => L.filter (fun u => ¬x i.val u ∧ ¬y i.val u)
  have hall (V : Finset ↥S) : V.card ≤ (V.biUnion a).card := by
    by_contra! h
    let D := L \ V.biUnion a
    have d : 4 ≤ D.card + (V.biUnion a).card := by
      have := card_sdiff_add_card_inter L (V.biUnion a)
      have := card_le_card (inter_subset_right : L ∩ V.biUnion a ⊆ V.biUnion a)
      unfold D
      omega
    have four : V.card ≤ 4 := (card_le_univ V).trans (by simpa using hs)
    have blocked (i) (hi : i ∈ V) (u) (hu : u ∈ D) : x i.val u ∨ y i.val u := by
      obtain ⟨hl,miss⟩ := mem_sdiff.mp hu
      by_contra! no
      exact miss (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hl,no⟩⟩)
    have cap (u) : (V.filter (fun i => y i.val u)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact Subtype.ext (yc u _ i.property _ j.property (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
    have two : D.card ≤ 2 := by
      have sub : D ⊆ D.filter (x i.val) ∪ D.filter (y i.val) := by
        intro u hu
        rcases blocked i hi u hu with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hu,h⟩)
      have p : (D.filter (x i.val)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
        xp _ i.property u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
      have q : (D.filter (y i.val)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
        yp _ i.property u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add p q))
    by_cases big : 1 < D.card
    · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp big
      have sub : V ⊆ V.filter (fun j => y j.val u) ∪ V.filter (fun j => y j.val v) := by
        intro j hj
        rcases blocked j hj u hu with a|b
        · have e := (blocked j hj v hv).resolve_left (fun g => ne (xp _ j.property u v a g))
          exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hj,b⟩)
      have le := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (cap u) (cap v)))
      omega
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
    have twice : (V.filter (fun j => x j.val u)).card ≤ 2 := by
      by_contra! many
      obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp many
      rcases xc u _ i.property _ j.property _ k.property
        (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2 with e|e|e
      · exact ij (Subtype.ext e)
      · exact ik (Subtype.ext e)
      · exact jk (Subtype.ext e)
    have sub : V ⊆ V.filter (fun j => x j.val u) ∪ V.filter (fun j => y j.val u) := by
      intro j hj
      rcases blocked j hj u hu with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
    have le := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add twice (cap u)))
    omega
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' a).mp hall
  refine ⟨fun i => if h : i ∈ S then g ⟨i,h⟩ else 0,?_,?_⟩
  · intro i hi j hj e
    simp only [dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] at e
    exact congrArg Subtype.val (inj e)
  intro i hi
  simp only [dite_eq_left hi]
  obtain ⟨hl,ok⟩ := mem_filter.mp (hg ⟨i,hi⟩)
  exact ⟨(mem_filter.mp hl).2,ok⟩

end EFL13M33Three.NineSplit
