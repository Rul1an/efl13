module
public import EFL13.MixedPairs.OneQuad
@[expose] public section
namespace EFLM30Two
open Finset EFL13Geometry EFLThreeFivesM25 EFLMixedPairs
def cuts (Q : Family) := Q.filter (·.card = 4)
def threeLines (Q : Family) := Q.filter (·.card = 3)
theorem point_budget {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4) (x : Point) :
    deg (pairs Q) x + 2 * deg (threeLines Q) x + 3 * deg (cuts Q) x = 12 := by
  have raw := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at raw
  rw [m24_sum_rank (A := incident Q x) (fun L h => ⟨g.size L (mem_filter.mp h).1,cap L (mem_filter.mp h).1⟩) (· - 1)] at raw
  have form (k : Nat) : (m24_atRank (incident Q x) k).card = deg (Q.filter (·.card = k)) x := by
    simp [deg,incident,m24_atRank,filter_filter,and_comm]
  rw [form,form,form] at raw
  change deg (pairs Q) x * 1 + deg (threeLines Q) x * 2 + deg (cuts Q) x * 3 = 12 at raw
  omega
theorem even_iff {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4) (x : Point) :
    deg (pairs Q) x % 2 = deg (cuts Q) x % 2 := by have := point_budget g cap x;omega
theorem degree_pair_family {U V : Line} (ne : U ≠ V) (x : Point) :
    deg ({U,V} : Family) x = (decide (x∈U)).toNat + (decide (x∈V)).toNat := by
  have one : ({V} : Family).filter (x ∈ ·) = if x ∈ V then {V} else ∅ := by
    ext L;by_cases b : x ∈ V <;> simp [b] <;> aesop
  by_cases a : x ∈ U <;> by_cases b : x ∈ V <;> simp [deg,incident,filter_insert,one,ne,a,b]
theorem quad_symmetric_diff {Q : Family} (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    {U V : Line} (ne : U ≠ V) (eq : cuts Q = {U,V}) : oddSites (pairs Q) = (U \ V) ∪ (V \ U) := by
  ext x
  have parity := even_iff g cap x
  rw [eq,degree_pair_family ne] at parity
  simp only [oddSites,mem_filter,mem_univ,true_and,mem_union,mem_sdiff,parity]
  by_cases a : x ∈ U <;> by_cases b : x ∈ V <;> simp [a,b]
theorem bulk_plan {Q : Family} (g : EFLLeeg15.Lineair Q) (few : count Q 3 ≤ 20)
    (long : (Q.filter (4 ≤ ·.card)).card ≤ 3) {es : List EFLM34Overlap.Edge}
    (p : pairs Q = EFLM34Overlap.family es)
    (ok : peelOK (fun x => (12 - deg (pairs Q) x)/2) ∅ es = true) : EFL13Completion.Colorable Q := by
  let T := bulk Q
  have bound (x : Point) : deg T x ≤ (12 - deg (pairs Q) x)/2 := by dsimp [T];have := local_budget g x;omega
  have palette := bulk_palette g.linear 10 (by decide) few (by omega)
  obtain ⟨c,bd,pr⟩ := palette
  have add : EFLCritical.Colorable (T ∪ {∅}) 13 := by
    refine ⟨fun L => if L=∅ then 0 else c L,?_,?_⟩
    · intro L hl;change (if L=∅ then 0 else c L) < 13;split
      · decide
      · next h => exact bd L ((mem_union.mp hl).resolve_right (fun hs => h (mem_singleton.mp hs)))
    · intro L l M m ne hit
      obtain ⟨x,hx⟩ := hit
      obtain ⟨xl,xm⟩ := mem_inter.mp hx
      have ln : L ≠ ∅ := fun e => notMem_empty x (e ▸ xl)
      have mn : M ≠ ∅ := fun e => notMem_empty x (e ▸ xm)
      simp only [ite_eq_right ln,ite_eq_right mn]
      exact pr L ((mem_union.mp l).resolve_right (fun hs => ln (mem_singleton.mp hs)))
        M ((mem_union.mp m).resolve_right (fun hs => mn (mem_singleton.mp hs))) ne ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩
  apply EFLM26OneQuad.to_completion
  apply EFLCritical.restrict _ (peel_color T _ bound ∅ add es ok)
  intro L l
  by_cases h : L.card=2
  · exact mem_union_right _ (p ▸ (mem_filter.mpr ⟨l,h⟩ : L ∈ pairs Q))
  · have := g.size L l
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨l,by omega⟩))
end EFLM30Two
