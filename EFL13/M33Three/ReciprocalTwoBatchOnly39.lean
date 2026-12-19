module
public import EFL13.M33Three.ReciprocalTwoBatchReuse24
public import EFL13.M33Three.ReciprocalTwoBatchAll39Y13
@[expose] public section
namespace EFL13M33Three.QuadNine
open Mono39 Walk8 EFL13Completion
open EFL13Geometry (Family count)
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def extra39 : Rep := [38,88,97,138,276,385]
def nine39 := leftSix.filter fun t => decide (t ≠ extra39)
theorem counts39 : extra39 ∈ leftSix ∧ nine39.length = 9 ∧ nine39.Nodup ∧
    (lev6.filter fun t => decide (t ∉ readySix ∧ t ≠ extra39)) = nine39 := by
  decide +kernel

theorem fromUniversal {t : Rep} (h : UniversalShort t) : Entry39 t := by
  intro T ls tri U valid _ _ _
  obtain ⟨c,W,work,fits,G,rdy⟩ := h T ls tri U valid.rows valid.sub valid.apart
  exact ⟨c,work,fits,.inr ⟨W,G,rdy⟩⟩

theorem pack39 (rest : ∀ t ∈ nine39, Entry39 t) : MaximalEleven := by
  intro t mem
  by_cases k : t ∈ readySix
  · exact fromUniversal (solved24 t k)
  by_cases extra : t = extra39
  · subst t
    exact Root13.solved
  apply rest t
  rw [← counts39.2.2.2]
  exact List.mem_filter.mpr ⟨mem,decide_eq_true ⟨k,extra⟩⟩

theorem atSix39 (rest : ∀ t ∈ nine39, Entry39 t)
    {F : Family} {L : LL.Line} (S : Quad F L)
    (total : count F 3 = 17) (n : (outer F L).card = 6) : Colorable F :=
  S.sixAtSeventeenViaMaximal total n (pack39 rest)

end EFL13M33Three.QuadNine
