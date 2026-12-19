module
public import EFL13.M33Three.DoubleSixFrame
public import EFL13.M33Three.DoubleSixTwo
public import EFL13.M33Three.DoubleSix.R0
public import EFL13.M33Three.DoubleSix.R1
public import EFL13.M33Three.AlmostCore
@[expose] public section

namespace EFL13M33Three.DoubleSix
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular TenTwo Finset

theorem books (s : State) (hs : s ∈ layer6_5) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ ExtraPalette.TwoSol ms := by
  simp only [layer6_5,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact ⟨R0.core,by decide +kernel,R0.colour⟩
  · exact ⟨R1.core,by decide +kernel,R1.colour⟩

theorem colour {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 6) (db : degree Q b = 6) : Colorable Q := by
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  obtain ⟨T,ht,bt⟩ := mem_biUnion.mp (show b ∈ support Q a by rw [full];simp)
  have h : OrderedHubs Q a b := ⟨ab,⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,bt⟩,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := norm lin t h da db
  obtain ⟨ms,eq,paint⟩ := books s hs
  exact two_physical lin t sz cap h da db ms paint σ sa sb (pin.trans eq)
end EFL13M33Three.DoubleSix
