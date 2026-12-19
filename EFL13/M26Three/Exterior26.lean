module
public import EFL13.AnchorOneOutside
public import EFL13.M26Five.Reserve26
@[expose] public section

namespace EFL13M26ThreeQuads
open Finset EFL13Geometry EFL13M25TwoQuads EFL13M26FiveQuads
variable {Q : Family} {F : Line}

theorem rank_budget (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3) :
    ((anchored Q F).filter (fun L => 4 ≤ L.card)).card ≤ 11 := by
  have eq : (anchored Q F).filter (fun L => 4 ≤ L.card) = atRank (anchored Q F) 4 := by
    ext L
    simp only [m24_atRank,mem_filter]
    constructor
    · rintro ⟨hl,lo⟩
      have up := (rk L (mem_left hl)).2
      exact ⟨hl,by omega⟩
    · rintro ⟨hl,rfl'⟩
      exact ⟨hl,rfl'.ge⟩
  have b := rank_split26 (Q := Q) 4 f5 (by decide)
  rw [q3] at b
  rw [eq]
  omega

theorem finish (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3)
    {R C D : Family} (re : R ⊆ exterior Q F) (ce : C ⊆ exterior Q F)
    (sep : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (small : C.card ≤ 1) (cs : (C.biUnion id).card ≤ 3)
    (part : exterior Q F ⊆ (R ∪ C) ∪ D)
    (peel : ∀ H ⊆ Q, (∀ L ∈ H, 13 ≤ (EFLCritical.neighbors H L).card) →
      ∀ P ∈ D, P ∉ H) : EFL13Completion.Colorable Q := by
  have c := EFLAnchorOneOutside.color g hF f5 (rank_budget f5 rk q3) ce small cs
  have full := reserve_colour c (reserved R re sep)
  apply convert26
  by_contra bad
  obtain ⟨H,hs,badH,_,crit⟩ := EFLCritical.critical_core Q bad
  apply badH (EFLCritical.restrict ?_ full)
  intro L hl
  by_cases e : L = F
  · subst L
    exact mem_union_right _ (mem_insert_self _ _)
  have he : L ∈ anchored Q F ∪ exterior Q F := by
    rw [(m24_split_around Q F).1]
    exact mem_erase.mpr ⟨e,hs hl⟩
  rcases mem_union.mp he with ha | he
  · exact mem_union_left _ (mem_union_left _ ha)
  · rcases mem_union.mp (part he) with hrc | hd
    · rcases mem_union.mp hrc with hr | hc
      · exact mem_union_right _ (mem_insert_of_mem hr)
      · exact mem_union_left _ (mem_union_right _ hc)
    · exact (peel H hs crit L hd hl).elim

theorem small_exterior (g : EFLLeeg15.Lineair Q) (hF : F ∈ Q) (f5 : F.card = 5)
    (rk : ∀ L ∈ Q.erase F, 2 ≤ L.card ∧ L.card ≤ 4) (q3 : count Q 4 = 3)
    (few : (exterior Q F).card ≤ 3)
    {R C D : Family} (re : R ⊆ exterior Q F) (ce : C ⊆ exterior Q F)
    (sep : ∀ L ∈ R, ∀ M ∈ R, L ≠ M → Disjoint L M)
    (small : C.card ≤ 1) (cs : (C.biUnion id).card ≤ 3)
    (part : exterior Q F ⊆ (R ∪ C) ∪ D)
    (de : D ⊆ exterior Q F) (pairs : ∀ P ∈ D, P.card = 2) :
    EFL13Completion.Colorable Q := by
  apply finish g hF f5 rk q3 re ce sep small cs part
  intro H hs crit P pd ph
  have pe := de pd
  have np := exterior_pair_bound26 g f5 (Subset.rfl : exterior Q F ⊆ exterior Q F) pe (pairs P pd)
  have incl : EFLCritical.neighbors H P ⊆ EFLCritical.neighbors (anchored Q F ∪ exterior Q F) P := by
    intro L hl
    obtain ⟨le,hit⟩ := mem_filter.mp hl
    obtain ⟨ne,lh⟩ := mem_erase.mp le
    have nf : L ≠ F := by
      intro eq
      subst L
      obtain ⟨x,hx⟩ := hit
      exact disjoint_left.mp (mem_filter.mp pe).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,?_⟩,hit⟩
    rw [(m24_split_around Q F).1]
    exact mem_erase.mpr ⟨nf,hs lh⟩
  have b := card_le_card incl
  have c := crit P ph
  omega

end EFL13M26ThreeQuads
