module
public import EFL13.M33Three.Pending20
public import EFL13.M33Three.Profile43
public import EFL13.M33Three.ShortWalkCut
public import EFL13.M33Three.PairReversed0.Conclusion
public import EFL13.M33Three.PairReversed1.Conclusion
public import EFL13.M33Three.PairReversed2.Conclusion
public import EFL13.M33Three.PairReversed3.Conclusion
public import EFL13.M33Three.PairReversed4.Conclusion
public import EFL13.M33Three.PairReversed5.Conclusion
public import EFL13.M33Three.PairReversed6.Conclusion
public import EFL13.M33Three.PairReversed7.Conclusion
public import EFL13.M33Three.PairReversed8.Conclusion
public import EFL13.M33Three.PairReversed9.Conclusion
public import EFL13.M33Three.PairReversed10.Conclusion
public import EFL13.M33Three.PairReversed11.Conclusion
public import EFL13.M33Three.PairReversed12.Conclusion
public import EFL13.M33Three.PairReversed13.Conclusion
public import EFL13.M33Three.PairReversed14.Conclusion
public import EFL13.M33Three.PairReversed15.Conclusion
public import EFL13.M33Three.PairProof16.Conclusion
public import EFL13.M33Three.PairReversed17.Conclusion
public import EFL13.M33Three.PairProof18.Conclusion
public import EFL13.M33Three.PairProof19.Conclusion
@[expose] public section
namespace Erdos19.Profile32
open EFLNextDec10 EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
open EFL13M33Three.Outside EFL13M33Three.TenLinkedGrowth Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem twenty : ∀ t ∈ pending20, CoreSol (decoded t) := by
  rw [show pending20 = [[2352, 4544, 7680, 257, 258, 260, 264, 768, 1280], [2352, 4544, 7680, 268, 257, 258, 768, 1280], [2352, 4544, 7680, 1288, 257, 258, 260, 768], [2352, 4544, 7680, 268, 259, 768, 1280], [2352, 4544, 7680, 268, 1282, 257, 768], [2352, 4544, 7680, 1288, 772, 257, 258], [2352, 4544, 7680, 268, 1282, 769], [4152, 4544, 7680, 4097, 4098, 4100], [4152, 4544, 7680, 4102, 4097], [2104, 4544, 7680, 2049, 2050, 2052, 2112, 2176, 2304], [2104, 4544, 7680, 2054, 2049, 2112, 2176, 2304], [2104, 4544, 7680, 2308, 2049, 2050, 2112, 2176], [2104, 4544, 7680, 2054, 2305, 2112, 2176], [2104, 4544, 7680, 2308, 2178, 2049, 2112], [2104, 4544, 7680, 2308, 2178, 2113], [60, 4544, 7680, 4097, 4098, 4100, 4104, 4112, 4128], [60, 4544, 7680, 4099, 4100, 4104, 4112, 4128], [60, 4544, 7680, 4130, 4097, 4100, 4104, 4112], [60, 4544, 7680, 4130, 4113, 4100, 4104], [30, 480, 7680, 3, 34, 66, 130, 258, 514, 1026, 2050, 4098]] by decide +kernel]
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed0.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed1.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed2.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed3.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed4.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed5.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed6.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed7.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed8.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed9.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed10.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed11.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed12.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed13.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed14.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed15.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairProof16.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairReversed17.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairProof18.complete
  rcases List.mem_cons.mp ht with rfl | ht
  · exact EFLPairProof19.complete
  exact (List.not_mem_nil ht).elim

theorem threeQuads (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q :=
  after_20 twenty Q lin cover size q

def keep (r : TwoCut.Row) := !(decide (r.2.2.2.1 = 3 ∧ r.2.2.2.2 = 0))
def pending := Profile43.pending.filter keep
example : pending = [(33, 14, 18, 0, 1), (35, 15, 19, 1, 0), (35, 17, 17, 0, 1), (37, 18, 18, 1, 0), (37, 20, 16, 0, 1), (38, 18, 20, 0, 0), (39, 21, 17, 1, 0), (39, 23, 15, 0, 1), (40, 21, 19, 0, 0), (41, 24, 16, 1, 0), (41, 26, 14, 0, 1), (42, 24, 18, 0, 0), (43, 27, 15, 1, 0), (43, 29, 13, 0, 1), (44, 27, 17, 0, 0), (45, 30, 14, 1, 0), (45, 32, 12, 0, 1), (46, 30, 16, 0, 0), (47, 33, 13, 1, 0), (47, 35, 11, 0, 1), (48, 33, 15, 0, 0), (49, 36, 12, 1, 0), (49, 38, 10, 0, 1), (50, 36, 14, 0, 0), (51, 39, 11, 1, 0), (51, 41, 9, 0, 1), (53, 42, 10, 1, 0), (53, 44, 8, 0, 1), (54, 42, 12, 0, 0), (55, 45, 9, 1, 0), (56, 45, 11, 0, 0), (57, 48, 8, 1, 0)] ∧ pending.length = 32 ∧ pending.Nodup := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem graph
    (remaining : TwoCut.Cases pending additionalShortCase closedExtra
      smallPairProjection oneUnusedPairProjection nonRest5 (fun Q => PureRestrictions Q ∧ ShortPure.Required Q)) :
    ∀ (V : Type) (C : EFLConfig V 13), C.graph.chromaticNumber=13 := by
  apply Profile43.graph
  intro Q sz lin cov cap mem a b c d e f
  by_cases done : Colorable Q
  · exact done
  have kept : keep (TwoCut.row Q) = true := by
    by_cases h : count Q 4 = 3 ∧ count Q 5 = 0
    · exfalso
      apply done
      apply threeQuads Q lin cov _ h.1
      intro L hl
      refine ⟨sz _ hl,?_⟩
      have ne : L.card ≠ 5 := fun eq => (card_pos.mpr
        (show (Q.filter (fun T => T.card = 5)).Nonempty from ⟨L,mem_filter.mpr ⟨hl,eq⟩⟩)).ne' h.2
      have := cap _ hl
      omega
    simp [keep,TwoCut.row,h]
  exact remaining Q sz lin cov cap (List.mem_filter.mpr ⟨mem,kept⟩) a b c d e
    ⟨f,fun small lo hi => ShortPure.cutWalk lin lo hi sz small done⟩
end Erdos19.Profile32
