module
public import EFL13.M33Three.Quad99Actual
public import EFL13.M33Three.Quad99CoreMask
@[expose] public section
namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13M33Stars EFL13RankSixCatalogue ClaudeM36 StarIso Finset
theorem core_sub {Q : Family} (sz : ∀ a ∈ Q, 2 ≤ a.card) (cap : ∀ a ∈ Q, a.card ≤ 4)
    (cov : Covers Q) (c4 : count Q 4 = 2) {A B : Line} (hA : A ∈ Q) (hB : B ∈ Q) (ne : A ≠ B)
    (hA4 : A.card = 4) (hB4 : B.card = 4) {p : Fin 13} (pA : p ∉ A) (pB : p ∉ B) :
    coreOf A B p (starOf Q p) ⊆ Q := by
  have quads : Q.filter (fun L => L.card = 4) = {A, B} := by
    have sub : ({A, B} : Finset Line) ⊆ Q.filter (fun L => L.card = 4) := by
      intro L hL
      rcases mem_insert.mp hL with rfl | hL
      · exact mem_filter.mpr ⟨hA, hA4⟩
      · rw [mem_singleton.mp hL]; exact mem_filter.mpr ⟨hB, hB4⟩
    exact (eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact c4.le)).symm
  intro L hL
  unfold coreOf at hL
  rcases mem_union.mp hL with hL | hL
  · rcases mem_union.mp hL with hL | hL
    · rcases mem_insert.mp hL with rfl | hL
      · exact hA
      · rw [mem_singleton.mp hL]; exact hB
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hL
      obtain ⟨T, hT, rfl⟩ := mem_image.mp he
      rw [insert_erase (mem_filter.mp hT).2]
      exact (mem_filter.mp (mem_filter.mp hT).1).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hL
    obtain ⟨hxp, hxe⟩ := (mem_filter.mp hx).2
    obtain ⟨M, hM, hpM, hxM⟩ := cov p x (Ne.symm hxp)
    have two : ({p, x} : Finset (Fin 13)).card = 2 := card_pair (Ne.symm hxp)
    have sub : ({p, x} : Finset (Fin 13)) ⊆ M := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hpM
      · rw [mem_singleton.mp hy]; exact hxM
    have lo := sz M hM
    have hi := cap M hM
    have not3 : M.card ≠ 3 := by
      intro h3
      apply hxe (M.erase p) (mem_image.mpr ⟨M, mem_filter.mpr ⟨mem_filter.mpr ⟨hM, h3⟩, hpM⟩, rfl⟩)
      exact mem_erase.mpr ⟨hxp, hxM⟩
    have not4 : M.card ≠ 4 := by
      intro h4
      have : M ∈ ({A, B} : Finset Line) := by rw [← quads]; exact mem_filter.mpr ⟨hM, h4⟩
      rcases mem_insert.mp this with rfl | h
      · exact pA hpM
      · rw [mem_singleton.mp h] at hpM; exact pB hpM
    have : ({p, x} : Finset (Fin 13)) = M :=
      eq_of_subset_of_card_le sub (by rw [two]; omega)
    rw [this]; exact hM


def SigOK (a b : Nat) (p : Fin 13) (r : List Nat) : Prop :=
  (starOf (decoded r) p).val.map (typ (colOf (line a) (line b) p)) = mkM (signature a b p.val r)

theorem covered {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (lin : Linear Q) (cov : Covers Q) (c3 : count Q 3 = 16) (c4 : count Q 4 = 2)
    (s0 : ∀ r ∈ roots0, SigOK 15 240 8 r) (s1 : ∀ r ∈ roots1, SigOK 15 120 7 r) :
    ∃ C ⊆ Q, ∃ r, (r ∈ roots0 ∨ r ∈ roots1) ∧ ∃ σ : Equiv.Perm (Fin 13),
      C.image (fun L => L.map σ.toEmbedding) = decoded r := by
  obtain ⟨A,hA,B,hB,ne,a,b⟩ := two_quads Q c4
  obtain ⟨p,pa,pb,deg,_⟩ := outside_centre Q lin hA hB ne a b (by rw [triples_card]; exact c3)
  exact ⟨_,core_sub sz cap cov c4 hA hB ne a b pa pb,
    physical_at lin hA hB ne a b pa pb deg (fun r hr => ⟨s0 r hr,MaskStars.core0 r hr⟩)
      (fun r hr => ⟨s1 r hr,MaskStars.core1 r hr⟩)⟩
end EFLTwoQuadTypes.Actual
