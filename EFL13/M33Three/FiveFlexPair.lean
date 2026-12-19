module
public import EFL13.M33Three.FiveFlexHeavy
public import EFL13.Rank5Local.K8RealRows
public import EFL13.M33Three.FiveFreeMatch

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset EFLOuter8 EFLRainbow8 EFL13RankSixCatalogue EFL13Completion EFLMask EFL13Geometry
open EFL13M33Three.FiveFree

theorem lightMap (p : Equiv.Perm Point) (F : Family) (L : Line) :
    (light (permFamily p F) (L.map p.toEmbedding)).card ≤ (light F L).card := by
  apply le_trans _ (card_image_le (s:= light F L) (f:=p))
  apply card_le_card
  intro b hb
  obtain ⟨hl,le⟩ := mem_filter.mp hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hl
  refine mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,le_trans ?_ le⟩,rfl⟩
  apply card_le_card_of_injOn (fun M => M.map p.toEmbedding)
  · intro M h
    obtain ⟨m,ma⟩ := LL.mem_thru.mp h
    obtain ⟨fm,ne,hit,sz⟩ := mem_filter.mp m
    obtain ⟨x,mx,lx⟩ := not_disjoint_iff.mp hit
    refine LL.mem_thru.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨M,fm,rfl⟩,
      fun e => ne (map_injective _ e),not_disjoint_iff.mpr ⟨p x,
      mem_map.mpr ⟨x,mx,rfl⟩,mem_map.mpr ⟨x,lx,rfl⟩⟩,?_⟩,mem_map.mpr ⟨a,ma,rfl⟩⟩
    rwa [← Finset.map_sdiff,card_map]
  · exact (map_injective _).injOn

private theorem sdiff_card (M : LL.Line) :
    (M \ EFLOuter8.base).card = (cut outPoint M).card := by rw [← cuts, card_map]

private theorem atlas_pairs :
    allSpaces.all (fun n => !(n.2.all (fun m => (decode 8 m).card == 2)) || decide (n = space68)) = true := by
  decide +kernel

/-- An arbitrary exact space, with no labelling, key or ordering supplied by the caller. -/
theorem pairSmall {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (hl : L ∈ F)
    (five : L.card = 5) (pairs : EFLK8Star.pairSystem F L) (few : (light F L).card ≤ 2) :
    Spare F L := by
  classical
  have cap (M) (hm : M ∈ F) (ne : M ≠ L) : M.card ≤ 4 := by
    have meet := g.linear M hm L hl ne
    have size := card_sdiff_add_card_inter M L
    by_contra! h
    have two : 2 ≤ (M \ L).card := by omega
    have hp : M ∈ LL.Hp F L := mem_filter.mpr ⟨hm,.inr two⟩
    have exactTwo := pairs M (mem_union.mpr ((LL.hp_cases hp).resolve_left ne))
    omega
  obtain ⟨p,image,n,mem,proj⟩ := all_labels g five cap
  have back : L.map p.symm.toEmbedding = EFLOuter8.base := by rw [← image]; simp [map_map]
  have anchored := EFLK8Rows.perm_pairs p.symm F L pairs g hl
  rw [back] at anchored
  have allTwo : n.2.all (fun m => (decode 8 m).card == 2) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    have h : decode 8 m ∈ projected outPoint (permFamily p.symm F) := by
      rw [proj]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩)
    obtain ⟨member,lower⟩ := mem_filter.mp h
    obtain ⟨M,hM,eq⟩ := mem_image.mp member
    rw [← eq, ← sdiff_card] at lower ⊢
    have ne : M ≠ EFLOuter8.base := by rintro rfl; simp at lower
    have hp : M ∈ LL.Hp (permFamily p.symm F) EFLOuter8.base := mem_filter.mpr ⟨hM,.inr lower⟩
    exact beq_iff_eq.mpr (anchored M (mem_union.mpr ((LL.hp_cases hp).resolve_left ne)))
  have unique := List.all_eq_true.mp atlas_pairs n mem
  have id : n = space68 := by simpa [allTwo] using unique
  subst n
  have bf : EFLOuter8.base ∈ permFamily p.symm F := mem_image.mpr ⟨L,hl,back⟩
  have space := EFL13R6Brug.space_perm p.symm g
  obtain ⟨k,_,eq⟩ := encoded space bf proj (all_bound space68 mem)
  change permFamily p.symm F = keyFamily edges k at eq
  have m := (lightMap p.symm F L).trans few
  apply spare_of_perm p.symm
  rw [back] at m ⊢
  rw [eq] at space m ⊢
  apply fewSmall k space
  rw [← EFLK8KeyGeometry.unused_count k (fun n => n ≤ 1)]
  exact m

variable {Q F D : Family} {L : Line}

theorem apartFew (lin : Linear Q) (lo : ∀ M ∈ Q, 2 ≤ M.card) (hl : L ∈ Q)
    (five : L.card = 5) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (apart : (exterior Q L : Set Line).PairwiseDisjoint id)
    (few : (light Q L).card ≤ 2) : Colorable Q := by
  classical
  let D := exterior Q L
  let F := completion (Q \ D)
  have keep : Q \ D ⊆ F := subset_completion _
  have out : ∀ M ∈ D, Disjoint M L := fun _ h => (mem_filter.mp h).2.2
  have g : LL.Space F :=
    ⟨length_completion (fun M m => lo M (mem_sdiff.mp m).1),
     linear_completion (fun M m N n => lin M (mem_sdiff.mp m).1 N (mem_sdiff.mp n).1),
     covers_completion _⟩
  have fl : L ∈ F := keep (mem_sdiff.mpr ⟨hl,fun h => by
    have : L.card = 3 := (mem_filter.mp h).2.1
    omega⟩)
  have pairs : EFLK8Star.pairSystem F L := by
    intro M hm
    have two := LL.two_sdiff g hm
    have ne : M ≠ L := by rintro rfl; simp at two
    have fm : M ∈ F := (mem_union.mp hm).elim (fun h => (mem_filter.mp h).1)
        (fun h => (mem_filter.mp h).1)
    have sz := card_sdiff_add_card_inter M L
    rcases mem_union.mp fm with old | new
    · obtain ⟨m,nd⟩ := mem_sdiff.mp old
      have lim := cap M m ne
      by_contra e
      exact nd (mem_filter.mpr ⟨m,by omega,disjoint_iff_inter_eq_empty.mpr
        (card_eq_zero.mp (by omega))⟩)
    · have h := (mem_missing.mp new).1
      omega
  apply reinsert _ keep out apart
  apply pairSmall g fl five pairs
  apply le_trans _ few
  apply card_le_card
  intro a ha
  obtain ⟨al,h⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨al,le_trans (card_le_card ?_) h⟩
  intro M hm
  obtain ⟨ma,m⟩ := LL.mem_thru.mp hm
  obtain ⟨mem,ne,hit,sz⟩ := mem_filter.mp ma
  have nd : M ∉ D := fun v => hit (out M v)
  exact LL.mem_thru.mpr ⟨mem_filter.mpr ⟨keep (mem_sdiff.mpr ⟨mem,nd⟩),ne,hit,sz⟩,m⟩

end EFL13M33Three.Vacancy.Flex
