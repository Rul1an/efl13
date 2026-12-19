module
public import EFL13.M33Three.FiveFlexDeck
public import EFL13.M33Three.FiveFlexAny
public import EFL13.M33Three.FiveFlexF66

@[expose] public section

namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point}
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem PlusAtlas.repairTwo (H : SparseFrame F L j) (table : PlusAtlas (projected j F) 3)
    (lo : 3 ≤ (light F L).card) (many : 8 ≤ EFL13Geometry.count F 3) (two : (outer F L).card = 2) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card ≤ 2 := by rw [card_sdiff_of_subset sub,H.five];omega
  obtain ⟨x,hx,y,hy,cover⟩ := coverTwo _ small H.five sdiff_subset
  obtain ⟨u,f,K,⟨T,slots,bonus⟩,rx,ry⟩ := table _ _ (legitimate H x hx) (legitimate H y hy)
  have every (b) (h : b ∈ L \ light F L) : Rain f (part j F L b) := by
    rcases cover _ h with rfl|rfl
    · exact rx
    exact ry
  have get : ∃ W, Plan8 F L j u f W := by
    by_cases hi : (light F L).card ≤ 3
    · exact slots.plan H hi
    have := splitLight F L
    have w := sparseCount H.toSparse many
    exact slots.shareAny H bonus (by omega) (by omega)
  obtain ⟨_,plan⟩ := get
  let a := (L.equivFinOfCardEq H.five).symm
  exact plan.colourable H a (bankOfHeavy a K every)

theorem twoLight (S : Sparse F L) (many : 8 ≤ EFL13Geometry.count F 3)
    (two : (outer F L).card = 2) (lo : 3 ≤ (light F L).card) : Colorable F := by
  obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
    (fun X h u => (S.cap X h u).trans (by decide))
  let k := q.symm.toEmbedding.trans j
  have eq : projected k F = sys r.2 := (reindex q j F).trans canon
  have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
  have key : ∀ t ∈ allSpaces, (∀ b ∈ sys t.2, b.card ≤ 3) → (trip (sys t.2)).card=2 →
      t.2 = F65.input ∨ t.2 = F66.input := by decide +kernel
  have opts := key r mem (by rw [← eq];exact H.limit) (by rw [← eq,H.tripCount,two])
  rcases opts with e|e
  · have data : Kit (sys F65.input) := Or.inl ⟨by decide +kernel,F65.result,D65.result⟩
    rw [e] at eq
    rw [← eq] at data
    exact data.use H many (by omega) lo
  have data := F66.result
  rw [e] at eq
  rw [← eq] at data
  exact data.repairTwo H lo many two

end EFL13M33Three.Vacancy.Flex
