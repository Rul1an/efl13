module
public import EFL13.M33Three.Cross43Bank0
public import EFL13.M33Three.Cross43Bank1
public import EFL13.M33Three.Cross43Bank2
@[expose] public section
namespace EFL13M33Three.Cross.Norm
theorem coreNormal : CoreNF := by
  apply bySeats
  intro t h
  simp [seeds] at h
  rcases h with rfl|rfl|rfl
  · exact paid0
  · exact paid1
  · exact paid2

theorem twelveFromTables (rect : RectCatalog) (double : DoubleTables)
    (tables : CoreTables) {Q : EFL13Geometry.Family} (lin : EFL13Geometry.Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (t : EFL13Geometry.count Q 3 = 12) : EFL13Completion.Colorable Q :=
  twelveViaCores rect double tables coreNormal lin lo hi t
end EFL13M33Three.Cross.Norm
