module
public import EFL13.QuadHall.Target
@[expose] public section
namespace EFLQuadHall
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap EFLM36Star

attribute [local instance 2500] Finset.decidableDforallFinset

theorem seed {Q R : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 21) (a : Edge) (placed : wellPlaced (P Q) a 0 = true)
    (sub : R ⊆ P Q) (matchR : matching R = true) :
    ∃ d, Valid (T Q ∪ R) d ∧ PairFib (T Q) d ∧ sharedLower (T Q ∪ R) d (gainAt [a]) ∧
      ∀ L ∈ R, d L = 12 := by
  classical
  have td (x : Fin 13) : tdeg (P Q) x = (thru (T Q) x).card := by
    have eq := split_degree g rk x
    change (thru (P Q) x).card + 2*(thru (T Q) x).card = 12 at eq
    unfold tdeg
    omega
  obtain ⟨ne,e,l,h⟩ := (of_decide_eq_true placed : a.1 ≠ a.2 ∧ line a ∈ P Q ∧
    0+1 ≤ tdeg (P Q) a.1 ∧ 0+4 ≤ tdeg (P Q) a.2)
  rw [td] at l h
  obtain ⟨c,v,f,sh,s⟩ := one_seed g rk few ne e l h
  let d (L : EFL13Geometry.Line) := if L ∈ R then 12 else c L
  have tr (L) (t : L ∈ T Q) : d L = c L := by
    have n : L ∉ R := by
      intro r
      have := (mem_filter.mp (sub r)).2
      have := (mem_filter.mp t).2
      omega
    simp [d,n]
  have mr (L) (r : L ∈ R) : d L = 12 := by simp [d,r]
  refine ⟨d,⟨?_,?_⟩,?_,?_,mr⟩
  · intro L l
    rcases mem_union.mp l with t | r
    · exact (tr L t) ▸ v.1 L t
    · rw [mr L r]; decide
  · intro L l M m ne hit
    rcases mem_union.mp l with lt | lr <;> rcases mem_union.mp m with mt | mR
    · rw [tr L lt,tr M mt];exact v.2 L lt M mt ne hit
    · rw [tr L lt,mr M mR];have := sh L lt;omega
    · rw [mr L lr,tr M mt];have := sh M mt;omega
    · have dd := (of_decide_eq_true matchR : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → Disjoint A B) L lr M mR ne
      exact False.elim (hit.ne_empty (disjoint_iff_inter_eq_empty.mp dd))
  · intro L l M m N n eq eq'
    rw [tr L l,tr M m] at eq
    rw [tr L l,tr N n] at eq'
    exact f L l M m N n eq eq'
  · apply gain_shared
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨L,lt,M,mt,xl,ym,eq⟩ := s
    exact ⟨L,mem_union_left _ lt,M,mem_union_left _ mt,xl,ym,(tr L lt).trans (eq.trans (tr M mt).symm)⟩
end EFLQuadHall
