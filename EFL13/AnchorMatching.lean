module
public import EFL13.AnchorOneOutside
public import EFL13.TriplePencils
public import EFL13.PairCompletion
@[expose] public section

namespace EFLAnchorOneOutside
open Finset EFL13Geometry EFL13M25TwoQuads

/-- After a single exterior line is set aside, all remaining exterior lines
can share the five-point anchor's colour when they are pairwise disjoint. -/
def matchingExterior (Q : Family) : Prop :=
  ∃ F ∈ Q, F.card = 5 ∧ ((anchored Q F).filter (fun L => 4 ≤ L.card)).card ≤ 11 ∧
  ∃ C R : Family, exterior Q F = C ∪ R ∧ C.card ≤ 1 ∧ (C.biUnion id).card ≤ 3 ∧
    ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M

theorem color_matching {Q : Family} (g : EFLLeeg15.Lineair Q) (h : matchingExterior Q) :
    EFL13Completion.Colorable Q := by
  obtain ⟨F,hF,f5,big,C,R,eq,small,points,dis⟩ := h
  have ce : C ⊆ exterior Q F := eq ▸ subset_union_left
  have re : R ⊆ exterior Q F := eq ▸ subset_union_right
  have apart : ∀ L ∈ insert F R, ∀ M ∈ insert F R, L ≠ M → Disjoint L M := by
    rintro L hl M hm ne
    rcases mem_insert.mp hl with rfl|lr
    · rcases mem_insert.mp hm with rfl|mr
      · exact (ne rfl).elim
      · exact ((mem_filter.mp (re mr)).2).symm
    · rcases mem_insert.mp hm with rfl|mr
      · exact (mem_filter.mp (re lr)).2
      · exact dis _ lr _ mr ne
  have last : EFL13Pencils.Col (insert F R) 1 :=
    ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ 0, fun L hl M hm ne hit =>
      (hit.ne_empty (disjoint_iff_inter_eq_empty.mp (apart L hl M hm ne))).elim⟩
  have c := EFL13Pencils.join (color g hF f5 big ce small points) last
  have incl : Q ⊆ (anchored Q F ∪ C) ∪ insert F R := by
    intro L hl
    by_cases same : L = F
    · exact mem_union_right _ (mem_insert.mpr (Or.inl same))
    have r : L ∈ Q.erase F := mem_erase.mpr ⟨same,hl⟩
    by_cases d : Disjoint L F
    · have e : L ∈ exterior Q F := mem_filter.mpr ⟨r,d⟩
      rw [eq] at e
      rcases mem_union.mp e with c|t
      · exact mem_union_left _ (mem_union_right _ c)
      · exact mem_union_right _ (mem_insert_of_mem t)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨r,d⟩))
  obtain ⟨f,bound,proper⟩ := EFLCritical.restrict incl c
  refine ⟨fun L => ⟨f L.val,bound L.val L.property⟩,?_⟩
  rintro L M ne ⟨x,lx,mx⟩ e
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e))
    ⟨x,mem_inter.mpr ⟨lx,mx⟩⟩ (congrArg Fin.val e)

end EFLAnchorOneOutside
