module
public import EFL13.M33Three.AnyStrictResidual
public import EFL13.M33Three.SparseSix
public import EFL13.M33Three.Pivot64Case0
public import EFL13.M33Three.Pivot64Case1
public import EFL13.M33Three.Pivot64Case2
public import EFL13.M33Three.Pivot64Case3
@[expose] public section
namespace EFL13M33Three.RealPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Outside.Regular TenTwo DoubleSix Finset

theorem books (s : State) (hs : s ∈ layer6_3) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ Ready ms := by
  simp only [layer6_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact ⟨K0.core,by decide +kernel,K0.colour⟩
  · exact ⟨K1.core,by decide +kernel,K1.colour⟩
  · exact ⟨K2.core,by decide +kernel,K2.colour⟩
  · exact ⟨K3.core,by decide +kernel,K3.colour⟩
theorem colour {Q : Family} (lin : Linear Q) (lo : 10 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 6) (db : degree Q b = 4) : Colorable Q := by
  have full : support Q a = univ := eq_univ_of_card _ (by
    rw [support_size lin a (by omega),da,Fintype.card_fin])
  obtain ⟨T,ht,bt⟩ := mem_biUnion.mp (show b ∈ support Q a by rw [full];simp)
  have h : OrderedHubs Q a b := ⟨ab,⟨T,(mem_filter.mp ht).1,(mem_filter.mp ht).2,bt⟩,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normAnyFour lin h da db
  obtain ⟨ms,eq,paint⟩ := books s hs
  apply residual_physical lin sz cap h ms σ sa sb (pin.trans eq)
  intro D num sub _ P lp size inc part long
  exact use_pivot paint (D:=D) (by omega) (by omega) sub lp size inc part long

theorem others {Q : Family} (lin : Linear Q) (lo : 10 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (no : ¬ Colorable Q) {a b : Fin 13} (da : degree Q a = 6) (ab : a ≠ b) : degree Q b ≤ 3 := by
  have := Padding.others lin (by omega) sz cap no da ab
  by_contra! h
  exact no (colour lin lo hi sz cap ab da (by omega))
end EFL13M33Three.RealPivot
