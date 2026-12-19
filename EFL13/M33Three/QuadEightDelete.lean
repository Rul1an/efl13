module
public import EFL13.M33Three.QuadEightFlat
public import EFL13.M33Three.FreeColour
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset

/-- Deleting all wholly exterior triples from the exceptional eight-triple space
gives exactly the previously studied six-triple equality family. -/
theorem eight_to_six {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 8 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      8 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    let O := (A ∪ B)ᶜ
    let D := layer Q O 3
    let F := Q \ D
    A ∈ F ∧ B ∈ F ∧ Linear F ∧ count F 3 = 6 ∧
    (∀ p ∈ O, degree F p + hits (layer F O 1) p = 2 ∧ degree F p + 1 = degree Q p) ∧
    (∀ L ∈ D, ∀ M ∈ D, L ≠ M → Disjoint L M) ∧
    (EFLCritical.Colorable (completion F) 12 → Colorable Q) := by
  let O := (A ∪ B)ᶜ
  let D := layer Q O 3
  let F := Q \ D
  obtain ⟨eight,two,flat⟩ := eight_flat lin ha hb a b meet many low
  change D.card = 2 at two
  have dt : D ⊆ tri Q := filter_subset _ _
  have sub : F ⊆ Q := sdiff_subset
  have long {L} (hl : L ∈ Q) (four : L.card = 4) : L ∈ F := by
    refine mem_sdiff.mpr ⟨hl,?_⟩
    intro hd
    have := (mem_filter.mp (dt hd)).2
    omega
  have minus : tri F = tri Q \ D := by ext L; simp only [tri,F,mem_filter,mem_sdiff]; tauto
  have number : count F 3 = 6 := by
    change (tri F).card = 6
    change (tri Q).card = 8 at eight
    rw [minus,card_sdiff_of_subset dt,eight,two]
  have singles : layer F O 1 = layer Q O 1 := by
    ext L
    simp only [layer,minus,mem_filter,mem_sdiff]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,n⟩
      exact ⟨⟨h,fun hd => by have three := (mem_filter.mp hd).2; change (O ∩ L).card = 3 at three; omega⟩,n⟩
  have score (p) (hp : p ∈ O) : degree F p + hits (layer F O 1) p = 2 ∧ degree F p + 1 = degree Q p := by
    obtain ⟨one,three⟩ := flat p hp
    change hits D p = 1 at one
    change degree Q p + hits (layer Q O 1) p = 3 at three
    rw [singles]
    have subp : D.filter (p ∈ ·) ⊆ (tri Q).filter (p ∈ ·) := filter_subset_filter _ dt
    have degreeEq : degree F p = degree Q p - hits D p := by
      unfold degree hits
      have eq : ((tri Q \ D).filter (p ∈ ·)) = (tri Q).filter (p ∈ ·) \ D.filter (p ∈ ·) := by
        ext L
        simp only [mem_sdiff,mem_filter]
        tauto
      rw [minus,eq,card_sdiff_of_subset subp]
    have le : hits D p ≤ degree Q p := card_le_card subp
    omega
  have dis (L) (hl : L ∈ D) (M) (hm : M ∈ D) (ne : L ≠ M) : Disjoint L M := by
    apply disjoint_left.mpr
    intro x xl xm
    have incl : L ⊆ O := by
      have n := (mem_filter.mp hl).2
      have sz := (mem_filter.mp (dt hl)).2
      have eq : O ∩ L = L := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact inter_eq_right.mp eq
    have one := (flat x (incl xl)).1
    change hits D x = 1 at one
    have both : ({L,M} : Family) ⊆ D.filter (x ∈ ·) :=
      insert_subset (mem_filter.mpr ⟨hl,xl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hm,xm⟩))
    have impossible := card_le_card both
    change (D.filter (x ∈ ·)).card = 1 at one
    simp [ne,one] at impossible
  refine ⟨long ha a,long hb b,(fun L h M h' => lin L (sub h) M (sub h')),number,score,dis,?_⟩
  apply FreeColour.add_disjoint _ dis
  intro L hl
  by_cases hd : L ∈ D
  · exact mem_union_right _ hd
  · exact mem_union_left _ (subset_completion F (mem_sdiff.mpr ⟨hl,hd⟩))
end EFL13M33Three.Outside
