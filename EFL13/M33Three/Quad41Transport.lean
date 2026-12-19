module
public import EFL13.M33Three.Quad41Data
public import EFL13.M33Three.PairDerivationSound
@[expose] public section
namespace EFLTwoQuadTypes
open EFLPairDerivation EFL13M33Three EFL13M33Stars EFL13RankSixCatalogue EFL13Geometry Finset

private theorem orbit_of_masks {src dst w} (ok : moved w src dst = true)
    (sol : CoreSol (decoded dst)) : CoreSol (decoded src) := by
  simp only [moved,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨full,fw⟩,bw⟩ := ok
  obtain ⟨e,he⟩ := permutation_of_full w full
  apply core_orbit e _ sol
  have memD {L : Line} {ms : List Nat} : L ∈ decoded ms ↔ ∃ m ∈ ms, line m = L := by simp [decoded]
  ext L
  constructor
  · intro hl
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := memD.mp hS
    exact memD.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp fw _ (List.mem_map.mpr ⟨n,hn,rfl⟩)),(he n).symm⟩
  · intro hl
    obtain ⟨n,hn,rfl⟩ := memD.mp hl
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp bw _ hn))
    exact mem_image.mpr ⟨line k,memD.mpr ⟨k,hk,rfl⟩,(he k).trans (congrArg line eq)⟩

theorem colours61_of_41 (h : ∀ s ∈ kept41, CoreSol (decoded s)) :
    ∀ s ∈ roots1, CoreSol (decoded s) := by
  intro s hs
  have ok := List.all_eq_true.mp covered41 s hs
  simp only [Bool.or_eq_true] at ok
  rcases ok with direct | step
  · exact h s (List.contains_iff_mem.mp direct)
  · obtain ⟨m,_,move⟩ := List.any_eq_true.mp step
    simp only [hasSwap,Bool.and_eq_true] at move
    exact orbit_of_masks move.2 (h _ (List.contains_iff_mem.mp move.1.2))
end EFLTwoQuadTypes
