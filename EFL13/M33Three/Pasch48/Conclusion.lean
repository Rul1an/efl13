module
public import EFL13.M33Three.Pasch48.Part63
public import EFL13.M33Three.Pasch48.Part95
public import EFL13.M33Three.Pasch48.Part119
public import EFL13.M33Three.Pasch48.Part238
@[expose] public section
namespace EFL13M33Three.Pasch48
open EFL13M33Stars
theorem palette {j : Nat} (h : j ∈ SixAB.reps) {d : List Nat} (hd : d ∈ bank) :
    EFLCritical.Colorable (decoded (ms j d)) 13 := by
  simp only [SixAB.reps,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact paint63 d hd
  · exact paint95 d hd
  · exact paint119 d hd
  · exact paint238 d hd
end EFL13M33Three.Pasch48
