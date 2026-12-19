module
public import EFL13.M33Three.FiveFreeGeometry

@[expose] public section
namespace EFL13M33Three.FiveFree
open Finset EFL13Completion EFL13Geometry
variable {Q F D : Family} {L : Line}

theorem reinsert (h : Spare F L) (keep : Q \ D ⊆ F)
    (out : ∀ M ∈ D, Disjoint M L) (apart : (D : Set Line).PairwiseDisjoint id) :
    Colorable Q := by
  classical
  obtain ⟨c,res,proper⟩ := h
  let send (M : ↥Q) (m : M.val ∉ D) : ↥F := ⟨M.val,keep (mem_sdiff.mpr ⟨M.property,m⟩)⟩
  refine ⟨fun M => if m : M.val ∈ D then 12 else c (send M m),?_⟩
  intro M N ne meet
  obtain ⟨x,hx,hy⟩ := meet
  change (if m : M.val ∈ D then (12 : Fin 13) else c (send M m)) ≠
    (if n : N.val ∈ D then 12 else c (send N n))
  split_ifs with m n n
  · exact (disjoint_left.mp (apart (mem_coe.mpr m) (mem_coe.mpr n)
      (fun e => ne (Subtype.ext e))) hx hy).elim
  · intro eq
    have e : N.val = L := res (send N n) eq.symm
    exact disjoint_left.mp (out _ m) hx (e ▸ hy)
  · intro eq
    have e : M.val = L := res (send M m) eq
    exact disjoint_left.mp (out _ n) hy (e ▸ hx)
  · exact proper _ _ (fun e => ne (Subtype.ext (congrArg (fun A : ↥F => A.val) e))) ⟨x,hx,hy⟩

def exterior (Q : Family) (L : Line) := Q.filter fun M => M.card = 3 ∧ Disjoint M L

theorem matching (lin : Linear Q) (lo : ∀ M ∈ Q, 2 ≤ M.card) (hl : L ∈ Q)
    (five : L.card = 5) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (apart : (exterior Q L : Set Line).PairwiseDisjoint id)
    (many : 12 + (exterior Q L).card ≤ count Q 3) : Colorable Q := by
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
  apply geometric g fl five pairs
  have sub : D ⊆ Q.filter (fun M => M.card = 3) := by
    intro M m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
  have le : (Q.filter (fun M => M.card = 3)) \ D ⊆ F.filter (fun M => M.card = 3) := by
    intro M m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨h,s⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨keep (mem_sdiff.mpr ⟨h,b⟩),s⟩
  apply le_trans _ (card_le_card le)
  rw [card_sdiff_of_subset sub]
  change 12 + D.card ≤ (Q.filter (fun M => M.card = 3)).card at many
  omega

theorem fourteen (lin : Linear Q) (lo : ∀ M ∈ Q, 2 ≤ M.card) (hl : L ∈ Q)
    (five : L.card = 5) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (apart : (exterior Q L : Set Line).PairwiseDisjoint id)
    (many : 14 ≤ count Q 3) : Colorable Q := by
  apply matching lin lo hl five cap apart
  let D := exterior Q L
  have sub : D.biUnion id ⊆ univ \ L := by
    intro x h
    obtain ⟨M,m,hx⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (mem_filter.mp m).2.2 hx⟩
  have sz (M) (h : M ∈ D) : (id M).card = 3 := (mem_filter.mp h).2.1
  have le := card_le_card sub
  rw [card_biUnion apart,sum_congr rfl sz,sum_const,smul_eq_mul,card_sdiff_of_subset
    (subset_univ L),five] at le
  have thirteen : (univ : Line).card = 13 := rfl
  change 12 + D.card ≤ _
  omega

end EFL13M33Three.FiveFree
