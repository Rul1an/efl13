module
public import EFL13.M33Three.ReciprocalTwoBatchGapEight
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {T : Family} {R : Rows4}
theorem growSix {R : Rows4} (tri : ∀ M ∈ T, M.card = 3) {d : ℕ}
    (cap : d ≤ 8) (few : T.card ≤ 6) (valid : ValidRows T R) (lim : mass R ≤ d) :
    ∃ U : Rows4, ValidRows T U ∧ (∀ i, R i ⊆ U i) ∧ mass U = d := by
  by_cases done : mass R = d
  · exact ⟨R,valid,fun _ => Subset.rfl,done⟩
  rcases extendOrMaximal valid with ⟨S,ok,more,inc⟩|blocked
  · obtain ⟨U,h,sub,size⟩ := growSix tri cap few ok (by omega)
    exact ⟨U,h,fun i => (more i).trans (sub i),size⟩
  have := maximalEight tri few valid blocked
  omega
termination_by d - mass R
decreasing_by omega

theorem PaletteAt.uptoEight {extra : (Line → Shade) → Shade → Prop} {d : ℕ}
    (bank : PaletteAt T d extra) (tri : ∀ M ∈ T, M.card = 3)
    (cap : d ≤ 8) (few : T.card ≤ 6) (valid : ValidRows T R) (lim : mass R ≤ d) :
    ∃ c u, Works firstNine T c ∧ extra c u ∧ ∀ i, Fits c u (R i) := by
  obtain ⟨U,h,sub,size⟩ := growSix tri cap few valid lim
  let v (i : Fin 4) := OrderDual.toDual (U i).card
  let π := Tuple.sort v
  let W : Rows4 := fun i => U (π i)
  have ord : Antitone (fun i => (W i).card) := fun _ _ ij => Tuple.monotone_sort v ij
  have ok : ValidRows T W := ⟨fun _ => h.rows _,fun _ => h.sub _,
    fun _ _ ne => h.apart _ _ (π.injective.ne ne)⟩
  have m : mass W = d := (Equiv.sum_comp π (fun i => (U i).card)).trans size
  obtain ⟨c,u,works,e,fits⟩ := bank W ok ord m
  refine ⟨c,u,works,e,fun i => ?_⟩
  have f : Fits c u (U i) := by simpa only [W,Equiv.apply_symm_apply] using fits (π.symm i)
  exact f.restrictRows (sub i)


end EFL13M33Three.QuadNine.Mono39
