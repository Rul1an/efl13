module
public import EFL13.M33Three.QuadSixAB
public import EFL13.M33Three.ExactFinish
@[expose] public section

namespace EFL13M33Three.SixAB
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Only the quads and triples have to be matched by the point permutation. -/
def anchors (j : Nat) : List Nat :=
  [15,120] ++ (cells j).zipIdx.map (fun (k,i) => mask (k/3) ||| mask (4+k%3) ||| mask (7+i))

private def geometryOK (j : Nat) : Bool :=
  decide (count (decoded (anchors j)) 3 = 6) &&
  (anchors j).all (whole j).contains &&
  (whole j).all (fun m => (anchors j).contains m ||
    (decide ((line m).card = 2) && (anchors j).all (fun k => !decide (line m ⊆ line k))))

private theorem table : codes.all geometryOK = true := by decide +kernel

/-- A complete space containing the eight specified long lines must contain every
uncovered pair of their completion as soon as these exhaust its triples and quads. -/
theorem six_from_anchors {j : Nat} (hj : j ∈ codes) : ExactSol 6 (decoded (anchors j)) := by
  apply exact_of_covers
  intro Q lin cover sz sub big six
  have dataOK := List.all_eq_true.mp table j hj
  simp only [geometryOK,Bool.and_eq_true,decide_eq_true_eq] at dataOK
  obtain ⟨⟨number,small⟩,extra⟩ := dataOK
  have incl : tri (decoded (anchors j)) ⊆ tri Q := filter_subset_filter _ sub
  have same : tri (decoded (anchors j)) = tri Q := eq_of_subset_of_card_le incl
    (by change count Q 3 ≤ count (decoded (anchors j)) 3; omega)
  have old {L : Line} (hl : L ∈ Q) (h3 : 3 ≤ L.card) : L ∈ decoded (anchors j) := by
    by_cases large : 4 ≤ L.card
    · exact big L hl large
    have mem : L ∈ tri Q := mem_filter.mpr ⟨hl,by omega⟩
    rw [← same] at mem
    exact (mem_filter.mp mem).1
  have toWhole : decoded (anchors j) ⊆ decoded (whole j) := by
    intro L hL
    obtain ⟨k,hk,rfl⟩ : ∃ k ∈ anchors j, line k = L := by simpa [decoded] using hL
    exact mem_image.mpr ⟨k,List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp small k hk)),rfl⟩
  apply all_coloured hj Q lin sz _ (fun L hl h4 => toWhole (big L hl h4))
  intro L hL
  obtain ⟨m,hm,rfl⟩ : ∃ m ∈ whole j, line m = L := by simpa [decoded] using hL
  have spec := List.all_eq_true.mp extra m hm
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at spec
  rcases spec with known | ⟨two,none⟩
  · exact sub (mem_image.mpr ⟨m,List.mem_toFinset.mpr (List.contains_iff_mem.mp known),rfl⟩)
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨K,hK,hx,hy⟩ := cover x y ne
  have contains : line m ⊆ K := by rw [eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)
  by_cases long : 3 ≤ K.card
  · obtain ⟨k,hk,id⟩ : ∃ k ∈ anchors j, line k = K := by simpa [decoded] using old hK long
    have no := List.all_eq_true.mp none k hk
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at no
    exact False.elim (no (id ▸ contains))
  · exact (eq_of_subset_of_card_le contains (by omega)) ▸ hK

theorem after_renumbering {S : Family} {j : Nat} (hj : j ∈ codes)
    (e : Equiv.Perm (Fin 13)) (map_eq : permFamily e S = decoded (anchors j)) :
    ExactSol 6 S := exact_orbit e map_eq (six_from_anchors hj)

end EFL13M33Three.SixAB
