module
public import EFL13.M33Three.TenHubBook.P00
public import EFL13.M33Three.TenHubBook.P01
public import EFL13.M33Three.TenHubBook.P02
public import EFL13.M33Three.TenHubBook.P03
public import EFL13.M33Three.TenHubBook.P04
public import EFL13.M33Three.TenHubBook.P05
public import EFL13.M33Three.TenHubBook.P06

@[expose] public section
namespace EFL13M33Three.TenHubBook
open EFL13M33Stars
set_option maxRecDepth 8192
def pieces := [dataP00,dataP01,dataP02,dataP03,dataP04,dataP05,dataP06]
def keys := pieces.flatten.map Prod.fst
theorem count_keys : keys.length = 165 ∧ keys.Nodup := by decide +kernel
theorem palette {t : List Nat} (h : t ∈ keys) :
    EFLCritical.Colorable (decoded (MaskCompletion.filled t)) 13 := by
  obtain ⟨⟨u,cs⟩,row,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,hb,hr⟩ := List.mem_flatten.mp row
  have checks : pieces.all (fun rs => rs.all (fun (t,gs) => FreeColour.check (MaskCompletion.filled t) gs 13)) = true := by
    simp only [pieces,List.all_cons,List.all_nil,checkP00,checkP01,checkP02,checkP03,checkP04,checkP05,checkP06,Bool.and_self]
  exact FreeColour.certified (List.all_eq_true.mp (List.all_eq_true.mp checks b hb) _ hr)
end EFL13M33Three.TenHubBook
