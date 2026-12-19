module
public import EFL13.M33Three.AnyStrictResidual
public import EFL13.M33Three.AnyBothFrame
public import EFL13.M33Three.Pivot55Case0
public import EFL13.M33Three.Pivot55Case1
public import EFL13.M33Three.Pivot55Case2
public import EFL13.M33Three.Pivot55Case3
public import EFL13.M33Three.Pivot55Case4
public import EFL13.M33Three.Pivot55Case5
public import EFL13.M33Three.Pivot55Case6
public import EFL13.M33Three.Pivot55Case7
public import EFL13.M33Three.Pivot55Case8
public import EFL13.M33Three.Pivot55Case9
public import EFL13.M33Three.Pivot55Case10
public import EFL13.M33Three.Pivot55Case11
public import EFL13.M33Three.Pivot55Case12
public import EFL13.M33Three.Pivot55Case13
public import EFL13.M33Three.Pivot55Case14
@[expose] public section

namespace EFL13M33Three.BothSmall
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside DoubleSix TenLinkedGrowth Finset
theorem books (s : TenTwo.State) (hs : s ∈ layer5_4) :
    ∃ ms : List Nat, decoded (s.1++s.2) = decoded ms ∧ (RealPivot.Ready ms ∨ MarkedPivot.Ready ms) := by
  simp only [layer5_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨K0.core,by decide +kernel,.inl K0.colour⟩
  · exact ⟨K1.core,by decide +kernel,.inl K1.colour⟩
  · exact ⟨K2.core,by decide +kernel,.inl K2.colour⟩
  · exact ⟨K3.core,by decide +kernel,.inl K3.colour⟩
  · exact ⟨K4.core,by decide +kernel,.inl K4.colour⟩
  · exact ⟨K5.core,by decide +kernel,.inl K5.colour⟩
  · exact ⟨K6.core,by decide +kernel,.inl K6.colour⟩
  · exact ⟨K7.core,by decide +kernel,.inl K7.colour⟩
  · exact ⟨K8.core,by decide +kernel,.inl K8.colour⟩
  · exact ⟨K9.core,by decide +kernel,.inl K9.colour⟩
  · exact ⟨K10.core,by decide +kernel,.inr K10.colour⟩
  · exact ⟨K11.core,by decide +kernel,.inr K11.colour⟩
  · exact ⟨K12.core,by decide +kernel,.inr K12.colour⟩
  · exact ⟨K13.core,by decide +kernel,.inr K13.colour⟩
  · exact ⟨K14.core,by decide +kernel,.inr K14.colour⟩

theorem colour {Q : Family} (lin : Linear Q) (lo : 10 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b : Fin 13} (ab : a ≠ b) (da : degree Q a = 5) (db : degree Q b = 5)
    (join : ∃ T ∈ tri Q, a ∈ T ∧ b ∈ T) : Colorable Q := by
  have h : OrderedHubs Q a b := ⟨ab,join,by omega,by omega⟩
  obtain ⟨s,hs,σ,sa,sb,pin⟩ := normAnyBoth lin h da db
  obtain ⟨ms,eq,paint⟩ := books s hs
  apply RealPivot.residual_physical lin sz cap h ms σ sa sb (pin.trans eq)
  intro D num sub _ P lp size inc part long
  rcases paint with clear|guarded
  · exact RealPivot.use_pivot clear (D:=D) (by omega) (by omega) sub lp size inc part long
  exact MarkedPivot.use_pivot guarded (D:=D) (by omega) (by omega) sub lp size inc part long
end EFL13M33Three.BothSmall
