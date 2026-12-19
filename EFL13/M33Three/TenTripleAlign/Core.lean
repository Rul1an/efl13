module
public import EFL13.M33Three.TenTriplePalette.Core

@[expose] public section
namespace EFL13M33Three.TenTripleAlign
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars EFL13M33Three.NineMatch
open EFL13M33Three.TenSlots EFL13M33Three.TenTriplePalette Finset
structure Entry where
  p : Pairing
  q : Pairing
  a : Bool
  b : Bool
  bits : Nat
  inverse : Nat
def point (w : Nat) (x : Fin 13) : Fin 13 := Fin.ofNat 13 ((w >>> (4*x.val)) &&& 15)
def check (e : Entry) : Bool :=
  let f := point e.bits
  let g := point e.inverse
  decide (∀ x : Fin 13, g (f x) = x ∧ f (g x) = x) &&
    f 2 == 2 && thirdZone.image f == thirdZone &&
    (decoded (fanMasks 0 e.p ++ fanMasks 1 e.q)).image (fun L => L.image f) ==
       decoded (fanMasks 0 (firstA e.a) ++ fanMasks 1 (firstB e.b))
theorem move {e : Entry} (ok : check e = true) :
    ∃ τ : Equiv.Perm (Fin 13), τ 2=2 ∧ thirdZone.map τ.toEmbedding=thirdZone ∧
      permFamily τ (decoded (fanMasks 0 e.p ++ fanMasks 1 e.q)) =
        decoded (fanMasks 0 (firstA e.a) ++ fanMasks 1 (firstB e.b)) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have inv (x : Fin 13) := ok.1.1.1 x
  let τ : Equiv.Perm (Fin 13) := ⟨point e.bits,point e.inverse,fun x => (inv x).1,fun x => (inv x).2⟩
  refine ⟨τ,ok.1.1.2,?_,?_⟩
  · rw [map_eq_image]
    exact ok.1.2
  · refine Eq.trans ?_ ok.2
    unfold permFamily
    apply image_congr
    intro L _
    change L.map τ.toEmbedding = L.image (point e.bits)
    exact map_eq_image _ _
end EFL13M33Three.TenTripleAlign
