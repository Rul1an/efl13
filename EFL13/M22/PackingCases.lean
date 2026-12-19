module
public import EFL13.M22.PackingBatch0
public import EFL13.M22.PackingBatch1
public import EFL13.M22.PackingBatch2
public import EFL13.M22.PackingBatch3
public import EFL13.M22.PackingBatch4
public import EFL13.M22.PackingBatch5
public import EFL13.M22.PackingBatch6
public import EFL13.SixQuad.NF15
@[expose] public section

namespace EFLM22Eleven
open EFL13RankSixCatalogue
set_option maxRecDepth 16384

theorem packed_reps {K : List Nat} (h : K ∈ EFLLeeg15.reps) :
    ∃ tr : Tree, check (witnesses.map (List.map Prod.fst)) 17 tr pool (initial K) 5 K = true := by
  simp only [EFLLeeg15.reps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | h
  · exact ⟨tree0,covers0⟩
  rcases h with rfl | h
  · exact ⟨tree1,covers1⟩
  rcases h with rfl | h
  · exact ⟨tree2,covers2⟩
  rcases h with rfl | h
  · exact ⟨tree3,covers3⟩
  rcases h with rfl | h
  · exact ⟨tree4,covers4⟩
  rcases h with rfl | h
  · exact ⟨tree5,covers5⟩
  rcases h with rfl | h
  · exact ⟨tree6,covers6⟩
  rcases h with rfl | h
  · exact ⟨tree7,covers7⟩
  rcases h with rfl | h
  · exact ⟨tree8,covers8⟩
  rcases h with rfl | h
  · exact ⟨tree9,covers9⟩
  rcases h with rfl | h
  · exact ⟨tree10,covers10⟩
  rcases h with rfl | h
  · exact ⟨tree11,covers11⟩
  rcases h with rfl | h
  · exact ⟨tree12,covers12⟩
  rcases h with rfl | h
  · exact ⟨tree13,covers13⟩
  rcases h with rfl | h
  · exact ⟨tree14,covers14⟩
  rcases h with rfl | h
  · exact ⟨tree15,covers15⟩
  rcases h with rfl | h
  · exact ⟨tree16,covers16⟩
  rcases h with rfl | h
  · exact ⟨tree17,covers17⟩
  rcases h with rfl | h
  · exact ⟨tree18,covers18⟩
  rcases h with rfl | h
  · exact ⟨tree19,covers19⟩
  rcases h with rfl | h
  · exact ⟨tree20,covers20⟩
  rcases h with rfl | h
  · exact ⟨tree21,covers21⟩
  rcases h with rfl | h
  · exact ⟨tree22,covers22⟩
  rcases h with rfl | h
  · exact ⟨tree23,covers23⟩
  rcases h with rfl | h
  · exact ⟨tree24,covers24⟩
  rcases h with rfl | h
  · exact ⟨tree25,covers25⟩
  rcases h with rfl | h
  · exact ⟨tree26,covers26⟩
  subst K
  exact ⟨tree27,covers27⟩

end EFLM22Eleven
