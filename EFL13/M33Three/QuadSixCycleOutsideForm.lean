module
public import EFL13.M33Three.QuadSixCycleGraphEncode
public import EFL13.M33Three.QuadSixCycleGeometry
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset
open EFL13M33Three.SixCycles.GraphBook

/-- On physical points, the mixed triples have one of six possible exterior graphs. -/
theorem six_exterior_forms {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 6 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2) :
    let O := (A ∪ B)ᶜ
    ∃ t ∈ normal, ∃ f : Fin 6 ↪ Fin 13,
      univ.map f = O ∧ (graph t).image (fun E => E.map f) = outsideEdges Q O := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,_,_,osize⟩ := layer_facts lin ha hb a b meet
  change O.card = 6 at osize
  let v := (O.equivFinOfCardEq osize).symm
  let f : Fin 6 ↪ Fin 13 := v.toEmbedding.trans (Function.Embedding.subtype _)
  have covers : univ.map f = O := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (v i).property
    · intro hx
      exact mem_map.mpr ⟨v.symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (v.apply_symm_apply _)⟩
  let G := outsideEdges Q O
  let pull (E : Line) := univ.filter (fun i : Fin 6 => f i ∈ E)
  let F := G.image pull
  obtain ⟨_,edges,_,degrees⟩ := six_cycle_geometry lin ha hb a b meet many low
  have inv (E : Line) (h : E ∈ G) : (pull E).map f = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      have inside : x ∈ O := (edges E h).1 hx
      rw [← covers] at inside
      obtain ⟨i,_,rfl⟩ := mem_map.mp inside
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have inj : Set.InjOn pull ↑G := by
    intro E hE T hT eq
    exact (inv E hE).symm.trans ((congrArg (fun S => Finset.map f S) eq).trans (inv T hT))
  have pairsOnly (E) (h : E ∈ F) : E.card = 2 := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    simpa using (congrArg Finset.card (inv T hT)).trans (edges T hT).2
  have deg (i : Fin 6) : (F.filter (i ∈ ·)).card = hits G (f i) := by
    have eq : F.filter (i ∈ ·) = (G.filter (f i ∈ ·)).image pull := by
      ext S
      simp only [F,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨E,hE,rfl⟩,hi⟩
        exact ⟨E,⟨hE,(mem_filter.mp hi).2⟩,rfl⟩
      · rintro ⟨E,⟨hE,hi⟩,rfl⟩
        exact ⟨⟨E,hE,rfl⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    rw [eq,card_image_of_injOn (inj.mono (filter_subset _ _))]
    rfl
  obtain ⟨t,ht,σ,move⟩ := normalize_family F pairsOnly (fun i => by
    rw [deg]
    exact (degrees (f i) (v i).property).imp And.right And.right)
  let emb := σ.symm.toEmbedding.trans f
  refine ⟨t,ht,emb,?_,?_⟩
  · change univ.map (σ.symm.toEmbedding.trans f) = O
    rw [← map_map]
    have univEq : univ.map σ.symm.toEmbedding = univ := by
      ext x
      simp
    rw [univEq,covers]
  · rw [← move,image_image]
    have cancel (E : Finset (Fin 6)) : (E.map σ.toEmbedding).map emb = E.map f := by
      rw [map_map]
      have eq : σ.toEmbedding.trans emb = f := by ext x; simp [emb]
      rw [eq]
    ext E
    constructor
    · intro h
      obtain ⟨S,hS,eq⟩ := mem_image.mp h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
      have same := (cancel (pull T)).trans (inv T hT)
      exact (eq.symm.trans same) ▸ hT
    · intro h
      exact mem_image.mpr ⟨pull E,mem_image.mpr ⟨E,h,rfl⟩,(cancel _).trans (inv E h)⟩

end EFL13M33Three.Outside
