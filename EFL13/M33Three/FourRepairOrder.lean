module
public import EFL13.M33Three.FourRepairSelect
@[expose] public section
namespace EFL13M33Three.FourRepair
open EFL13Geometry EFL13Completion Finset BKW NineSplit

theorem permute {F : Family} {U V W : Line} (h : Select F U V W) : Select F W U V := by
  obtain ⟨e,he,x,hx,y,hy,z,hz,xy,xz,yz⟩ := h
  exact ⟨e,he,z,hz,x,hx,y,hy,xz.symm,yz.symm,xy⟩

theorem swap {F : Family} {U V W : Line} (h : Select F U V W) : Select F V U W := by
  obtain ⟨e,he,x,hx,y,hy,z,hz,xy,xz,yz⟩ := h
  exact ⟨e,he,y,hy,x,hx,z,hz,xy.symm,yz,xz⟩

theorem choose {F : Family} (size : F.card = 3)
    (pair : ∀ e ∈ F, e.card = 2)
    (apart : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint e f)
    (x : Fin 13) (Y B C : Line) (b : B.card = 4) (c : C.card = 4)
    (low : 2 + (if x ∈ B then 1 else 0) + (if x ∈ C then 1 else 0) ≤ Y.card) :
    Select F Y (B.erase x) (C.erase x) := by
  have go := sorted_select size pair apart
  by_cases xb : x ∈ B
  · have hb : (B.erase x).card = 3 := by rw [card_erase_of_mem xb,b]
    by_cases xc : x ∈ C
    · have hc : (C.erase x).card = 3 := by rw [card_erase_of_mem xc,c]
      simp only [ite_eq_left xb,ite_eq_left xc] at low
      exact permute (go (B.erase x) (C.erase x) Y (by omega) (by omega) low (by omega))
    have hc : (C.erase x).card = 4 := by rw [erase_eq_of_notMem xc,c]
    simp only [ite_eq_left xb,ite_eq_right xc] at low
    exact go Y (B.erase x) (C.erase x) (by omega) (by omega) (by omega) (by omega)
  have hb : (B.erase x).card = 4 := by rw [erase_eq_of_notMem xb,b]
  by_cases xc : x ∈ C
  · have hc : (C.erase x).card = 3 := by rw [card_erase_of_mem xc,c]
    simp only [ite_eq_right xb,ite_eq_left xc] at low
    exact swap (permute (go Y (C.erase x) (B.erase x) (by omega) (by omega) (by omega) (by omega)))
  have hc : (C.erase x).card = 4 := by rw [erase_eq_of_notMem xc,c]
  exact go Y (B.erase x) (C.erase x) (by omega) (by omega) (by omega) (by omega)
end EFL13M33Three.FourRepair
