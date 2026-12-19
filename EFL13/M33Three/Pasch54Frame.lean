module
public import EFL13.M33Three.QuadSevenFlat
public import EFL13.M33Three.CyclePointFrame
@[expose] public section

namespace EFL13M33Three.Pasch54
open EFL13Geometry Outside Finset

def ends (i : Fin 6) : Finset (Fin 4) :=
  ([{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}] : List (Finset (Fin 4)))[i.val]!
private theorem covers_pair : ∀ s : Finset (Fin 4), s.card = 2 → ∃ i, ends i = s := by decide +kernel

/-- Identify the six exterior points with the six edges of the complete graph
on the four wholly exterior triples. Incidence is exactly edge-endpoint membership. -/
theorem coordinates {Q D : Family} {O : Line} (lin : Linear Q) (inc : D ⊆ Q)
    (four : D.card = 4) (six : O.card = 6) (twice : ∀ x ∈ O, hits D x = 2) :
    ∃ (u : Fin 4 ≃ ↥D) (v : ↥O ≃ Fin 6), ∀ (p : ↥O) i,
      p.val ∈ (u i).val ↔ i ∈ ends (v p) := by
  classical
  let u := (D.equivFinOfCardEq four).symm
  let f : Fin 4 ↪ Line := u.toEmbedding.trans (Function.Embedding.subtype _)
  let hit (x : ↥O) := univ.filter (fun i : Fin 4 => x.val ∈ f i)
  have ex (p : ↥O) : ∃ i : Fin 6, ends i = hit p := by
    apply covers_pair
    have eq : (hit p).map f = D.filter (p.val ∈ ·) := by
      ext T
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨(u i).property,(mem_filter.mp hi).2⟩
      · intro h
        obtain ⟨ht,hp⟩ := mem_filter.mp h
        let z : ↥D := ⟨T,ht⟩
        have back : f (u.symm z) = T := congrArg Subtype.val (u.apply_symm_apply z)
        exact mem_map.mpr ⟨u.symm z,mem_filter.mpr ⟨mem_univ _,back ▸ hp⟩,back⟩
    have card := congrArg Finset.card eq
    rw [card_map] at card
    exact card.trans (twice _ p.property)
  choose v hv using ex
  have inj : Function.Injective v := by
    intro x y heq
    have same := (hv x).symm.trans ((congrArg ends heq).trans (hv y))
    have two : (D.filter (x.val ∈ ·)).card = 2 := twice _ x.property
    obtain ⟨S,T,diff,both⟩ := card_eq_two.mp two
    have contain (L : Line) (hl : L ∈ D.filter (x.val ∈ ·)) : x.val ∈ L ∧ y.val ∈ L := by
      obtain ⟨inD,xl⟩ := mem_filter.mp hl
      let z : ↥D := ⟨L,inD⟩
      have back : f (u.symm z) = L := congrArg Subtype.val (u.apply_symm_apply z)
      have hi : u.symm z ∈ hit x := mem_filter.mpr ⟨mem_univ _,back ▸ xl⟩
      rw [same] at hi
      exact ⟨xl,back ▸ (mem_filter.mp hi).2⟩
    have hs : S ∈ D.filter (x.val ∈ ·) := both ▸ mem_insert_self _ _
    have ht : T ∈ D.filter (x.val ∈ ·) := both ▸ mem_insert_of_mem (mem_singleton_self _)
    have cap := lin S (inc (mem_filter.mp hs).1) T (inc (mem_filter.mp ht).1) diff
    have xs := contain S hs
    have xt := contain T ht
    have sub : {x.val,y.val} ⊆ S ∩ T := insert_subset (mem_inter.mpr ⟨xs.1,xt.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨xs.2,xt.2⟩))
    apply Subtype.ext
    by_contra ne
    have bound := (card_le_card sub).trans cap
    simp [ne] at bound
  let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simpa using six⟩)
  refine ⟨u,e,fun p i => ?_⟩
  change p.val ∈ f i ↔ i ∈ ends (v p)
  rw [hv]
  simp [hit]
end EFL13M33Three.Pasch54
