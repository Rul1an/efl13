module
public import EFL13.M33Three.Pasch54Positions
public import EFL13.M33Three.Pasch54Model
@[expose] public section

namespace EFL13M33Three.Pasch54
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset

def base : Family := univ.image outer
def missingPair (i : Fin 3) : Line := line (([33,18,12] : List Nat)[i.val]! * 128)
def mixed (i : Fin 3) (a : Fin 7) := insert (a.castLE (by decide)) (missingPair i)
private theorem base_size : base.card = 4 := by decide +kernel
private theorem pair_size : ∀ i, (missingPair i).card = 2 := by decide +kernel
private theorem outside_anchor : ∀ x : Fin 13, x ∉ standardO → x.val < 7 := by decide +kernel
private theorem free_pair : ∀ x y : Fin 13, x ≠ y → x ∈ standardO → y ∈ standardO →
    (∀ i : Fin 4, ¬ ({x,y} : Line) ⊆ outer i) → ∃ j, ({x,y} : Line) = missingPair j := by decide +kernel

/-- After positioning the four exterior triples the only available exterior pairs
are the three complementary pairs of K4 edges. Exactly one triple uses each. -/
theorem residual {G : Family} (lin : Linear G) (num : G.card = 7) (sub : base ⊆ G)
    (shape : ∀ L ∈ G \ base, L.card = 3 ∧ (standardO ∩ L).card = 2) :
    ∃ v : Fin 3 → Fin 7, G = base ∪ univ.image (fun i => mixed i (v i)) := by
  classical
  let R := G \ base
  have count : R.card = 3 := by
    change (G \ base).card = 3
    rw [card_sdiff_of_subset sub,num,base_size]
  have assign (l : ↥R) : ∃ (i : Fin 3) (a : Fin 7), l.val = mixed i a := by
    let L := l.val
    have inG : L ∈ G := (mem_sdiff.mp l.property).1
    obtain ⟨three,two⟩ := shape L l.property
    obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp two
    have xin : x ∈ standardO ∩ L := eq ▸ mem_insert_self _ _
    have yin : y ∈ standardO ∩ L := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have no (i : Fin 4) (incl : ({x,y} : Line) ⊆ outer i) : False := by
      have hb : outer i ∈ base := mem_image_of_mem _ (mem_univ i)
      have cap := lin L inG _ (sub hb) (fun same => (mem_sdiff.mp l.property).2 (show L ∈ base from same ▸ hb))
      have old : standardO ∩ L ⊆ L ∩ outer i := fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).2,incl (eq ▸ hz)⟩
      have := card_le_card old
      omega
    obtain ⟨i,hi⟩ := free_pair x y diff (mem_inter.mp xin).1 (mem_inter.mp yin).1 no
    have sum := card_sdiff_add_card_inter L standardO
    rw [inter_comm L standardO] at sum
    obtain ⟨z,hz⟩ := card_eq_one.mp (show (L \ standardO).card = 1 by omega)
    have mem : z ∈ L \ standardO := hz ▸ mem_singleton_self _
    let a : Fin 7 := ⟨z.val,outside_anchor _ (mem_sdiff.mp mem).2⟩
    refine ⟨i,a,?_⟩
    change L = insert z (missingPair i)
    rw [← hi,← eq]
    ext p
    constructor
    · intro hp
      by_cases inside : p ∈ standardO
      · exact mem_insert_of_mem (mem_inter.mpr ⟨inside,hp⟩)
      · have rest := mem_sdiff.mpr ⟨hp,inside⟩
        rw [hz] at rest
        exact mem_insert.mpr (Or.inl (mem_singleton.mp rest))
    · intro hp
      rcases mem_insert.mp hp with rfl | both
      · exact (mem_sdiff.mp mem).1
      · exact (mem_inter.mp both).2
  choose i a hi using assign
  have inj : Function.Injective i := by
    intro x y heq
    apply Subtype.ext
    by_contra ne
    have cap := lin _ (mem_sdiff.mp x.property).1 _ (mem_sdiff.mp y.property).1 ne
    have incl : missingPair (i x) ⊆ x.val ∩ y.val := by
      intro p hp
      rw [hi x,hi y,← heq]
      exact mem_inter.mpr ⟨mem_insert_of_mem hp,mem_insert_of_mem hp⟩
    have bound := (card_le_card incl).trans cap
    rw [pair_size] at bound
    omega
  let e := Equiv.ofBijective i ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simpa using count⟩)
  let v := fun j => a (e.symm j)
  have repr (j) : (e.symm j).val = mixed j (v j) := by
    have same : i (e.symm j) = j := e.apply_symm_apply j
    exact (hi (e.symm j)).trans (congrArg (fun k => mixed k (v j)) same)
  refine ⟨v,?_⟩
  ext L
  constructor
  · intro h
    by_cases inB : L ∈ base
    · exact mem_union_left _ inB
    · let q : ↥R := ⟨L,mem_sdiff.mpr ⟨h,inB⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨e q,mem_univ _,(repr (e q)).symm.trans (congrArg Subtype.val (e.symm_apply_apply q))⟩)
  · intro h
    rcases mem_union.mp h with old | new
    · exact sub old
    · obtain ⟨j,_,rfl⟩ := mem_image.mp new
      rw [← repr j]
      exact (mem_sdiff.mp (e.symm j).property).1
end EFL13M33Three.Pasch54
