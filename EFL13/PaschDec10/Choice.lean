module
public import EFL13.Rank5Local.Space6
public import EFL13.PaschDec10.Extract
@[expose] public section

namespace EFLPasch
namespace Choice
open Finset EFL13Geometry
namespace EflAux0354
abbrev LocalLinear (S : Finset Tri) := ∀ M ∈ S, ∀ N ∈ S, M ≠ N → (M ∩ N).card ≤ 1

end EflAux0354
open EflAux0354 (LocalLinear)
def missing (F : Finset Tri) : Finset Tri :=
  (univ : Tri).powersetCard 2 \ F.biUnion (fun L => L.powersetCard 2)

def completion (F : Finset Tri) : Finset Tri := F ∪ missing F

theorem mem_missing {F : (Finset Tri)} {p : Tri} :
    p ∈ missing F ↔ p.card = 2 ∧ ∀ L ∈ F, ¬p ⊆ L := by
  constructor
  · intro hp
    obtain ⟨hall, hno⟩ := mem_sdiff.mp hp
    have size := (mem_powersetCard.mp hall).2
    exact ⟨size, fun L hL hs => hno (mem_biUnion.mpr ⟨L, hL, mem_powersetCard.mpr ⟨hs, size⟩⟩)⟩
  · rintro ⟨size, hno⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size⟩, ?_⟩
    intro hp
    obtain ⟨L, hL, hpair⟩ := mem_biUnion.mp hp
    exact hno L hL (mem_powersetCard.mp hpair).1

theorem subset_completion (F : Finset Tri) : F ⊆ completion F :=
  fun _ h => mem_union_left _ h

theorem length_completion {F : (Finset Tri)} (size : ∀ L ∈ F, 2 ≤ L.card) :
    ∀ L ∈ completion F, 2 ≤ L.card := by
  intro L h
  rcases mem_union.mp h with orig | added
  · exact size L orig
  · exact (mem_missing.mp added).1.ge

private theorem covers_pair {p L : Tri} (size : p.card = 2)
    (overlap : 1 < (p ∩ L).card) : p ⊆ L := by
  have eq : p ∩ L = p := eq_of_subset_of_card_le inter_subset_left (by omega)
  calc p = p ∩ L := eq.symm
       _ ⊆ L := inter_subset_right

theorem linear_completion {F : (Finset Tri)} (linear : LocalLinear F) : LocalLinear (completion F) := by
  intro L hL M hM different
  rcases mem_union.mp hL with oldL | newL <;> rcases mem_union.mp hM with oldM | newM
  · exact linear L oldL M oldM different
  · by_contra! h
    rw [inter_comm] at h
    exact (mem_missing.mp newM).2 L oldL (covers_pair (mem_missing.mp newM).1 h)
  · by_contra! h
    exact (mem_missing.mp newL).2 M oldM (covers_pair (mem_missing.mp newL).1 h)
  · by_contra! h
    have hL2 := (mem_missing.mp newL).1
    have hM2 := (mem_missing.mp newM).1
    exact different (eq_of_subset_of_card_le (covers_pair hL2 h) (by omega))

theorem covers_completion (F : Finset Tri) : ∀ x y : Fin 6, x ≠ y → ∃ L ∈ completion F, x ∈ L ∧ y ∈ L := by
  intro x y hxy
  by_cases hold : ∃ L ∈ F, x ∈ L ∧ y ∈ L
  · obtain ⟨L, hL, hx, hy⟩ := hold
    exact ⟨L, subset_completion F hL, hx, hy⟩
  · have size : ({x,y} : Tri).card = 2 := by simp [hxy]
    have added : ({x,y} : Tri) ∈ missing F := mem_missing.mpr ⟨size, by
      intro L hL hp
      exact hold ⟨L,hL,hp (by simp),hp (by simp)⟩⟩
    exact ⟨{x,y}, mem_union_right _ added, by simp, by simp⟩


/-- For any fixed choice of the two discarded exterior points, either the whole
family is already 13-colourable, or the lines on the other six admit the required
six colours, including conflicts between equal anchors. -/
theorem six_or_thirteen {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (e : Equiv.Perm (Fin 13)) (S : Finset Tri) (anc : Tri → Option (Fin 5))
    (sz : ∀ M ∈ S, 2 ≤ M.card ∧ M.card ≤ 5)
    (anchor : anchorLine.map e.toEmbedding ∈ Q)
    (placed : ∀ M ∈ S, (extractLine M (anc M)).map e.toEmbedding ∈ Q) :
    EFL13Completion.Colorable Q ∨ ∃ c : Tri → Fin 6, ∀ M ∈ S, ∀ N ∈ S, M ≠ N →
      (¬ Disjoint M N ∨ ∃ k, anc M = some k ∧ anc N = some k) → c M ≠ c N := by
  classical
  have sameAnchor : ∀ M ∈ S, ∀ N ∈ S, M ≠ N → ∀ k, anc M = some k → anc N = some k → Disjoint M N := by
    intro M hm N hn ne k ha hb
    rw [Finset.disjoint_left]
    intro x hx hy
    exact local_distinct_anchors e lin S anc placed hm hn ne ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ ha hb
  let T := completion S
  let b (M : Tri) : Option (Fin 5) := if M ∈ S then anc M else none
  have old {M : Tri} (h : M ∈ S) : b M = anc M := by simp [b,h]
  have anchored {M : Tri} {k} (h : b M = some k) : M ∈ S := by
    by_contra outside
    simp [b,outside] at h
  have disjT : ∀ M ∈ T, ∀ N ∈ T, M ≠ N → ∀ k, b M = some k → b N = some k → Disjoint M N := by
    intro M _ N _ ne k ha hb
    exact sameAnchor M (anchored ha) N (anchored hb) ne k ((old (anchored ha)).symm.trans ha)
      ((old (anchored hb)).symm.trans hb)
  have st : EFL13Rank6.LinearSpace6 T := by
    refine ⟨length_completion (fun L h => (sz L h).1),?_,linear_completion (local_linear e lin S anc placed),
      covers_completion S⟩
    intro M hm
    rcases mem_union.mp hm with hs | hp
    · exact (sz M hs).2
    · have := (mem_missing.mp hp).1
      omega
  by_cases pasch : EFL13Rank5.IsPaschK7 T b
  · obtain ⟨k,p2,p3,hk⟩ := pasch
    have eq2 : T.filter (·.card = 2) = S.filter (·.card = 2) := by
      ext M
      simp only [mem_filter]
      exact ⟨fun ⟨hm,hs⟩ => ⟨anchored (hk M hm hs),hs⟩,fun ⟨hm,hs⟩ => ⟨subset_completion S hm,hs⟩⟩
    have eq3 : T.filter (·.card = 3) = S.filter (·.card = 3) := by
      ext M
      simp only [mem_filter]
      constructor
      · rintro ⟨hm,hs⟩
        rcases mem_union.mp hm with h | h
        · exact ⟨h,hs⟩
        · have := (mem_missing.mp h).1
          omega
      · exact fun ⟨hm,hs⟩ => ⟨subset_completion S hm,hs⟩
    rw [eq2] at p2
    rw [eq3] at p3
    exact Or.inl (of_local_pasch size lin e S anc
      ⟨k,p2,p3,fun M hm hs => (old hm).symm.trans (hk M (subset_completion S hm) hs)⟩ anchor placed)
  · obtain ⟨c,hc⟩ := EFL13Rank5.space6_r3_six_colorable st b disjT pasch
    refine Or.inr ⟨c,?_⟩
    intro M hm N hn ne conflict
    apply hc M (subset_completion S hm) N (subset_completion S hn) ne
    simpa [old hm,old hn] using conflict

end Choice
end EFLPasch
