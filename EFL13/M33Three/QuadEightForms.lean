module
public import EFL13.M33Three.QuadEightDelete
public import EFL13.M33Three.QuadSixCycleOutsideForm
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset SixCycles.GraphBook
attribute [local instance 2500] Finset.decidableDforallFinset

/-- Among the six exterior forms only the empty, four-cycle and six-cycle forms
admit a bipartition. -/
private theorem bip : normal.all (fun t => decide (∀ S : Finset (Fin 6),
    (∀ E ∈ graph t, ¬ E ⊆ S ∧ ¬ Disjoint E S) → t ∈ [0,23040,21041])) = true := by decide +kernel

theorem eight_exterior_forms {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    let F := Q \ layer Q O 3
    ∃ t ∈ [0,23040,21041], ∃ f : Fin 6 ↪ Fin 13,
      univ.map f = O ∧ (graph t).image (fun E => E.map f) = outsideEdges F O := by
  let O := (A ∪ B)ᶜ
  let D := layer Q O 3
  let F := Q \ D
  obtain ⟨fa,fb,lf,six,score,_,_⟩ := eight_to_six lin ha hb a b meet many low
  obtain ⟨_,two,flat⟩ := eight_flat lin ha hb a b meet many low
  change D.card = 2 at two
  obtain ⟨U,V,_,duo⟩ := card_eq_two.mp two
  have covers (x) (hx : x ∈ O) : x ∈ U ∨ x ∈ V := by
    have eq : hits D x = 1 := (flat x hx).1
    have pos : 0 < (D.filter (x ∈ ·)).card := by change 0 < hits D x; omega
    obtain ⟨T,ht⟩ := card_pos.mp pos
    obtain ⟨hT,xt⟩ := mem_filter.mp ht
    rw [duo] at hT
    rcases mem_insert.mp hT with rfl | v
    · exact Or.inl xt
    · exact Or.inr ((mem_singleton.mp v) ▸ xt)
  obtain ⟨t,ht,f,fo,edges⟩ := six_exterior_forms lf fa fb a b meet six.ge
    (fun p hp => (score p hp).1.le)
  let S := univ.filter (fun i : Fin 6 => f i ∈ U)
  have different (E) (hE : E ∈ graph t) : ¬ E ⊆ S ∧ ¬ Disjoint E S := by
    have physical : E.map f ∈ outsideEdges F O := edges ▸ mem_image_of_mem _ hE
    obtain ⟨T,ht,eq⟩ := mem_image.mp physical
    have real : T ∈ F := (mem_filter.mp (mem_filter.mp ht).1).1
    have edge : (O ∩ T).card = 2 := (mem_filter.mp ht).2
    have blocked (Z) (hZ : Z ∈ D) (sub : O ∩ T ⊆ Z) : False := by
      have orig : Z ∈ Q := (mem_filter.mp (mem_filter.mp hZ).1).1
      have neq : T ≠ Z := fun same => (mem_sdiff.mp real).2 (same ▸ hZ)
      have bound := lin T (mem_sdiff.mp real).1 Z orig neq
      have incl : O ∩ T ⊆ T ∩ Z := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,sub hx⟩
      have := card_le_card incl
      omega
    constructor
    · intro sub
      apply blocked U (duo ▸ mem_insert_self _ _)
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (eq ▸ hx)
      exact (mem_filter.mp (sub hi)).2
    · intro dis
      apply blocked V (duo ▸ mem_insert_of_mem (mem_singleton_self _))
      intro x hx
      have part := covers x (mem_inter.mp hx).1
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (eq ▸ hx)
      exact part.resolve_left (fun h => disjoint_left.mp dis hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have ok := of_decide_eq_true (List.all_eq_true.mp bip t ht)
  exact ⟨t,ok S different,f,fo,edges⟩
end EFL13M33Three.Outside
