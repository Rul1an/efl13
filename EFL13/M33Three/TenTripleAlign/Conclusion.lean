module
public import EFL13.M33Three.TenTripleAlign.P00
public import EFL13.M33Three.TenTripleAlign.P01
public import EFL13.M33Three.TenTripleAlign.P02
public import EFL13.M33Three.TenTripleAlign.P03
public import EFL13.M33Three.TenTripleAlign.P04
public import EFL13.M33Three.TenTripleAlign.P05
public import EFL13.M33Three.TenTripleAlign.P06
public import EFL13.M33Three.TenTripleAlign.P07
public import EFL13.M33Three.TenTripleAlign.P08
public import EFL13.M33Three.TenTripleAlign.P09
public import EFL13.M33Three.TenTripleAlign.P10
public import EFL13.M33Three.TenTripleAlign.P11
public import EFL13.M33Three.TenTripleAlign.P12
public import EFL13.M33Three.TenTripleAlign.P13
public import EFL13.M33Three.TenTripleAlign.P14

@[expose] public section
namespace EFL13M33Three.TenTripleAlign
open EFL13M33Three.NineMatch EFL13M33Three.TenSlots EFL13M33Three.TenTriplePalette EFL13RankSixCatalogue EFL13M33Stars
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def parts := [dataP00,dataP01,dataP02,dataP03,dataP04,dataP05,dataP06,dataP07,dataP08,dataP09,dataP10,dataP11,dataP12,dataP13,dataP14]
theorem normalize {p q : Pairing} (hp : p ∈ pairings xsA) (hq : q ∈ pairings xsB) :
    ∃ a b : Bool, ∃ τ : Equiv.Perm (Fin 13), τ 2=2 ∧ thirdZone.map τ.toEmbedding=thirdZone ∧
    permFamily τ (decoded (fanMasks 0 p ++ fanMasks 1 q)) =
      decoded (fanMasks 0 (firstA a) ++ fanMasks 1 (firstB b)) := by
  let all := (pairings xsA).flatMap (fun u => (pairings xsB).map (fun v => (u,v)))
  have cover : parts.flatten.map (fun e => (e.p,e.q)) = all := by decide +kernel
  have target : (p,q) ∈ all := List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  rw [← cover] at target
  obtain ⟨e,he,eq⟩ := List.mem_map.mp target
  obtain ⟨ds,hd,de⟩ := List.mem_flatten.mp he
  have good : parts.all (fun ds => ds.all check) = true := by
    simp only [parts,List.all_cons,List.all_nil,okP00,okP01,okP02,okP03,okP04,okP05,okP06,okP07,okP08,okP09,okP10,okP11,okP12,okP13,okP14,Bool.and_self]
  have result := move (List.all_eq_true.mp (List.all_eq_true.mp good ds hd) _ de)
  rw [← show e.p=p from congrArg Prod.fst eq,← show e.q=q from congrArg Prod.snd eq]
  exact ⟨e.a,e.b,result⟩
end EFL13M33Three.TenTripleAlign
