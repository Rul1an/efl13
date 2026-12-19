module
public import EFL13.MixedPairs.Hubs
@[expose] public section

namespace EFLMixedPairs
open Finset EFL13Geometry EFLThreeFivesM25

theorem bulk_palette {Q : Family} (lin : Linear Q) (k : Nat) (ten : 10 ≤ k)
    (few : count Q 3 ≤ 2*k) (spare : k + (Q.filter (4 ≤ ·.card)).card ≤ 13) :
    EFLCritical.Colorable (bulk Q) 13 := by
  classical
  let T := Q.filter (·.card = 3)
  let A := Q.filter (4 ≤ ·.card)
  have st : T ⊆ Q := filter_subset _ _
  obtain ⟨col,proper,_⟩ := EFL13TriplePalette.triples_paired k ten T
    (fun L l M m => lin L (st l) M (st m)) (fun _ m => (mem_filter.mp m).2) few
  let index := Fintype.equivFin ↥A
  let c (L : Line) := if t : L ∈ T then (col ⟨L,t⟩).val else if a : L ∈ A then k+(index ⟨L,a⟩).val else 0
  have separateAll : ∀ L ∈ bulk Q, L ∈ T ∨ L ∈ A := by
    intro L l
    obtain ⟨inQ,low⟩ := mem_filter.mp l
    by_cases t : L.card = 3
    · exact .inl (mem_filter.mpr ⟨inQ,t⟩)
    · exact .inr (mem_filter.mpr ⟨inQ,by omega⟩)
  have injT (L) (l : L ∈ T) : c L = (col ⟨L,l⟩).val := by simp [c,l]
  have injA (L) (l : L ∈ A) : c L = k+(index ⟨L,l⟩).val := by
    have ne : L ∉ T := fun t => by have a := (mem_filter.mp l).2; have b := (mem_filter.mp t).2; omega
    simp [c,ne,l]
  refine ⟨c,?_,?_⟩
  · intro L l
    rcases separateAll L l with t | a
    · rw [injT _ t]; have := (col ⟨L,t⟩).isLt; omega
    · rw [injA _ a]
      have h : (index ⟨L,a⟩).val < A.card := (index ⟨L,a⟩).isLt.trans_le (Fintype.card_coe _).le
      change k+A.card ≤ 13 at spare
      omega
  · intro L l M m ne hit eq
    rcases separateAll L l with t | a <;> rcases separateAll M m with u | b
    · rw [injT L t,injT M u] at eq
      have dis := proper ⟨L,t⟩ ⟨M,u⟩ (fun e => ne (congrArg Subtype.val e)) (Fin.ext eq)
      exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp dis.2)
    · rw [injT L t,injA M b] at eq; have := (col ⟨L,t⟩).isLt; omega
    · rw [injA L a,injT M u] at eq; have := (col ⟨M,u⟩).isLt; omega
    · rw [injA L a,injA M b] at eq
      exact ne (congrArg Subtype.val (index.injective (Fin.ext (Nat.add_left_cancel eq))))

theorem profile29_five (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 5)
    (p8 : count Q 2 ≤ 8) (t20 : count Q 3 ≤ 20) (q0 : count Q 4 = 0) (f1 : count Q 5 ≤ 1) :
    EFL13Completion.Colorable Q := by
  have no4 (L) (l : L ∈ Q) : L.card ≠ 4 := fun eq => by
    have : 0 < count Q 4 := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,eq⟩⟩
    omega
  apply at_most_eight Q g p8
  · intro L l pair
    have := cap L l; have := g.size L l; have := no4 L l
    omega
  · have eq : Q.filter (4 ≤ ·.card) = Q.filter (·.card = 5) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun ⟨l,h⟩ => ⟨l,by have := cap L l; have := no4 L l; omega⟩,fun ⟨l,h⟩ => ⟨l,by omega⟩⟩
    apply bulk_palette g.linear 10 (by decide) t20
    rw [eq]; change 10 + count Q 5 ≤ 13; omega
end EFLMixedPairs
