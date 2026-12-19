module
public import EFL13.M33Three.FourD6K00G00
public import EFL13.M33Three.FourD6K01G00
public import EFL13.M33Three.FourD6K02G00
public import EFL13.M33Three.FourD6K03G00
public import EFL13.M33Three.SixFourFrame
public import EFL13.M33Three.FourResidual
public import EFL13.M33Three.SixFiveEnd
@[expose] public section

namespace EFL13M33Three.SixFour
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular TenTwo DoubleSix Finset

theorem books (s : State) (hs : s ∈ layer6_3) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ FourSpare.Solve 4 ms (ExtraPalette.potential ms) := by
  simp only [layer6_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact ⟨FourD6K00.core,by decide +kernel,FourD6K00.colour⟩
  · exact ⟨FourD6K01.core,by decide +kernel,FourD6K01.colour⟩
  · exact ⟨FourD6K02.core,by decide +kernel,FourD6K02.colour⟩
  · exact ⟨FourD6K03.core,by decide +kernel,FourD6K03.colour⟩
theorem colour {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 6) (db : degree Q b = 4) : Colorable Q := by
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  obtain ⟨T,ht,bt⟩ := mem_biUnion.mp (show b ∈ support Q a by rw [full];simp)
  have h : OrderedHubs Q a b := ⟨ab,⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,bt⟩,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normFour lin t h da db
  obtain ⟨ms,eq,paint⟩ := SixFour.books s hs
  apply FourSpare.residual_physical lin t sz cap h ms σ sa sb (pin.trans eq)
  intro D num
  exact paint D (by omega)

theorem others {Q : Family} (lin : Linear Q) (t : count Q 3 = 13)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (no : ¬ Colorable Q) {a b : Fin 13} (da : degree Q a = 6) (ab : a ≠ b) : degree Q b ≤ 3 := by
  have := SixFive.others lin t sz cap no da ab
  by_contra! h
  exact no (SixFour.colour lin t sz cap ab da (by omega))
end EFL13M33Three.SixFour
