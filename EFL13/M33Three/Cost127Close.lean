module
public import EFL13.M33Three.Cost127All
public import EFL13.M33Three.Cost127Valid
public import EFL13.M33Three.Cost127Route63
public import EFL13.M33Three.Cost127Route64
public import EFL13.M33Three.Cost127Route65
public import EFL13.M33Three.Cost127Route66
public import EFL13.M33Three.Cost127Route67
public import EFL13.M33Three.Cost127Route73
public import EFL13.M33Three.Cost127Route74
public import EFL13.M33Three.Cost127Route75
public import EFL13.M33Three.Cost127Route76
public import EFL13.M33Three.Cost127Route77
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem choices (e a : Point) (v : e = 6 ∨ e = 7) (h : high a) :
    ∃ pick, sectionOK pick e a = true := by
  have hv := in_hs a h
  simp only [HS,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases v with rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨EA63.pick,EA63.verified⟩
  · exact ⟨EA64.pick,EA64.verified⟩
  · exact ⟨EA65.pick,EA65.verified⟩
  · exact ⟨EA66.pick,EA66.verified⟩
  · exact ⟨EA67.pick,EA67.verified⟩
  · exact ⟨EA73.pick,EA73.verified⟩
  · exact ⟨EA74.pick,EA74.verified⟩
  · exact ⟨EA75.pick,EA75.verified⟩
  · exact ⟨EA76.pick,EA76.verified⟩
  · exact ⟨EA77.pick,EA77.verified⟩

theorem finite_route (k : Key) (m : k.Valid) : k.Routed := by
  obtain ⟨pick,ready⟩ := choices k.e k.a m.1 m.2.1
  exact certified k m pick ready

theorem colour (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) : Colorable Q :=
  reduce d sizes finite_route
end EFL13M33Three.Outside.Regular.Cost127
