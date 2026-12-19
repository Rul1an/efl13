module
public import EFL13.M33Three.FiveVacancyKit
public import EFL13.Outer8.AllShapes
public import EFL13.M33Three.FiveFreeMatch

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8 EFL13Completion

def Need (B : Blocks) : Prop :=
  (∀ b ∈ B, b.card ≤ 3) ∧ (trip B).card ≤ 7 ∧
  ∃ x ∈ trip B, ∃ y ∈ trip B, x ≠ y ∧ ¬ Disjoint x y

def Tables : Prop := ∀ n ∈ allSpaces, Need (sys n.2) → CoversRows (sys n.2)

theorem reduce {F : Finset Line} {L : Line} (S : Scene F L) (tables : Tables) : Colorable F := by
  classical
  by_cases bad : ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N
  · obtain ⟨M,m,N,n,ne,hit⟩ := bad
    obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
      (fun X h u => (S.cap X h u).trans (by decide))
    let k := q.symm.toEmbedding.trans j
    have eq : projected k F = sys r.2 := (reindex q j F).trans canon
    have H : Frame F L k := ⟨S,fun x => out (q.symm x)⟩
    apply fromPalette S (one_lt_card.mpr ⟨M,m,N,n,ne⟩)
    apply H.palette
    rw [eq]
    apply tables r mem
    rw [← eq]
    refine ⟨H.limit, H.tripCount.le.trans S.limits.1, ?_⟩
    rw [H.triples]
    obtain ⟨x,mx,nx⟩ := not_disjoint_iff.mp hit
    exact ⟨_,mem_image_of_mem _ m,_,mem_image_of_mem _ n,
      fun e => ne (H.inj (mem_union_right _ (mem_filter.mp m).1)
        (mem_union_right _ (mem_filter.mp n).1) e),
      H.meet (disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 mx) mx nx⟩
  apply FiveFree.fourteen S.g.linear S.g.size S.hl S.five S.cap _ S.many
  have eq : FiveFree.exterior F L = outer F L := by
    ext M
    simp [FiveFree.exterior,outer,Out,and_assoc,and_comm,and_left_comm]
  rw [eq]
  intro M m N n ne
  exact of_not_not fun h => bad ⟨M,m,N,n,ne,h⟩

end EFL13M33Three.Vacancy
