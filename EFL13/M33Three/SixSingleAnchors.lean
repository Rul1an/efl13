module
public import EFL13.M33Three.PaschTenThirteen
public import EFL13.M33Three.QuadSixABPhysical
@[expose] public section

namespace EFL13M33Three.SixSingles
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars EFLPairDerivation Outside Finset

private theorem moved_family {src dst : List Nat} {w : Nat} (ok : moved w src dst = true) :
    ∃ σ : Equiv.Perm (Fin 13), permFamily σ (decoded src) = decoded dst := by
  simp only [moved,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨full,fw⟩,bw⟩ := ok
  obtain ⟨σ,act⟩ := permutation_of_full w full
  refine ⟨σ,?_⟩
  ext L
  constructor
  · intro hl
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hS
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp fw _ (List.mem_map.mpr ⟨n,List.mem_toFinset.mp hn,rfl⟩))
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr mem,(act n).symm⟩
  · intro hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hl
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp bw _ (List.mem_toFinset.mp hn)))
    exact mem_image.mpr ⟨line k,mem_image.mpr ⟨k,List.mem_toFinset.mpr hk,rfl⟩,(act k).trans (congrArg line eq)⟩

private theorem keys : SixAB.codes.all (SixAB.witnesses.map Prod.fst).contains = true := by decide +kernel
private theorem moves : SixAB.witnesses.all (fun e => SixAB.reps.contains e.2.1 &&
    moved e.2.2 (SixAB.anchors e.1) (SixAB.anchors e.2.1)) = true := by decide +kernel

/-- Normalize six single-exterior triples from their count and point degrees,
for any ambient family of triples. The four target masks coincide with NineMatch. -/
theorem normalize {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (six : (layer Q (A ∪ B)ᶜ 1).card = 6)
    (degrees : ∀ p ∈ (A ∪ B)ᶜ, hits (layer Q (A ∪ B)ᶜ 1) p = 1) :
    ∃ r ∈ SixAB.reps, ∃ σ : Equiv.Perm (Fin 13),
      permFamily σ (insert A (insert B (layer Q (A ∪ B)ᶜ 1))) = decoded (SixAB.anchors r) := by
  let O := (A ∪ B)ᶜ
  let L := layer Q O 1
  let F := insert A (insert B L)
  have sub : F ⊆ Q := insert_subset ha (insert_subset hb ((filter_subset _ _).trans (filter_subset _ _)))
  have eq : tri F = L := by
    ext T
    constructor
    · intro h
      obtain ⟨mem,sz⟩ := mem_filter.mp h
      rcases mem_insert.mp mem with rfl | mem
      · omega
      rcases mem_insert.mp mem with rfl | mem
      · omega
      exact mem
    · intro h
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem h),(mem_filter.mp (mem_filter.mp h).1).2⟩
  have all1 : tri F = layer F O 1 := by
    unfold layer
    rw [eq]
    exact (filter_eq_self.mpr (fun _ h => (mem_filter.mp h).2)).symm
  have d (p) (hp : p ∈ O) : degree F p = 1 := by
    unfold degree
    rw [eq]
    exact degrees p hp
  have six' : count F 3 = 6 := by change (tri F).card = 6; rw [eq]; exact six
  obtain ⟨j,hj,σ,first⟩ := SixAB.six_ab_normal_form
    (Q := F) (fun T hT S hS => lin T (sub hT) S (sub hS))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) a b meet six' all1 d
  rw [eq] at first
  obtain ⟨entry,h,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp keys j hj))
  obtain ⟨hr,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp moves _ h)
  obtain ⟨τ,second⟩ := moved_family ok
  rw [he] at second
  refine ⟨entry.2.1,List.contains_iff_mem.mp hr,σ.trans τ,?_⟩
  rw [← second,← first]
  unfold permFamily
  rw [image_image]
  apply image_congr
  intro T _
  change T.map (σ.toEmbedding.trans τ.toEmbedding) = (T.map σ.toEmbedding).map τ.toEmbedding
  rw [map_map]
end EFL13M33Three.SixSingles
