module
public import EFL13.M33Three.QuadNineSmall
public import EFL13.M33Three.QuadNineColsK1
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 4200000
def Twins (t : PairState) :=
  ∀ A B C D : Family, A.image mask = t.1.toFinset → B.image mask = t.2.toFinset →
    Row firstNine C → Row firstNine D → C.card = 1 → D.card = 1 → Disjoint C D →
    ∃ p u, Set.InjOn p (↑firstNine : Set Point) ∧ Rainbow p u A ∧ Rainbow p u B ∧
      Rainbow p u C ∧ Rainbow p u D ∧ 8 ≤ (free firstNine p u C ∪ free firstNine p u D).card

def twinTest (t : PairState) (x : SmallJob) :=
  let j := x.2
  let l := active 1 (jobMask j) j.1 x.1 (jobShade j).val
  jobGood t colsK1 j && backOK j.1 x.1 &&
    l.all fun a => l.all fun b => a.1 == b.1 || decide (8 ≤ nbits (a.2 ||| b.2))

abbrev TwinValid (t : PairState) (a : List SmallJob) := ∀ j ∈ a, twinTest t j = true
theorem TwinValid.append {t : PairState} {a b : List SmallJob}
    (h : TwinValid t a) (k : TwinValid t b) : TwinValid t (a ++ b) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (h _) (k _)

theorem twinsBySweep {t : PairState} {a : List SmallJob} (checks : TwinValid t a)
    (test : sweep (a.map (fun x => jobMask x.2)) 36 0 36 = true) : Twins t := by
  intro A B C D ha hb c d sc sd off
  obtain ⟨i,hi,x⟩ := rowIndex 1 C c sc
  obtain ⟨j,hj,y⟩ := rowIndex 1 D d sd
  rw [rowsOne] at hi hj
  obtain ⟨m,hm,l,r⟩ := sweep_hit test (Nat.zero_le i) hi hj
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  have check := checks z hz
  simp only [twinTest,Bool.and_eq_true] at check
  obtain ⟨⟨good,inv⟩,more⟩ := check
  have h : paintOK t colsK1 z.2.1 (jobShade z.2).val (jobMask z.2) = true := good
  simp only [paintOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨lab,e⟩,f⟩,g⟩ := h
  refine ⟨label z.2.1,jobShade z.2,label_ok lab,rootRain ha e,rootRain hb f,
    scan_rain colsK1_ok g c x l,scan_rain colsK1_ok g d y r,?_⟩
  obtain ⟨u,hu,su⟩ := active_row (u := jobShade z.2) inv c x l
  obtain ⟨v,hv,sv⟩ := active_row (u := jobShade z.2) inv d y r
  have q := List.all_eq_true.mp (List.all_eq_true.mp more _ hu) _ hv
  rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at q
  exact (q.resolve_left (distinct_row off (by omega) x y)).trans
    ((near_room _ _).trans (card_le_card (union_subset_union su sv)))
end EFL13M33Three.QuadNine
