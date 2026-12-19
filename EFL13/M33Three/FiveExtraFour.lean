module
public import EFL13.M33Three.FiveExtraProtect

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {X U : Finset Point} {G : Board}

theorem fourRows (I : Finset Point) (eight : X.card = 8) (three : U.card = 3)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (wide : ∀ x ∈ U, 2 ≤ (fibre G x).card)
    (thin : ∀ c, ∃ x ∈ U, (x,c) ∉ G)
    (many : I.card ≤ 2 ∨ (I.card ≤ 4 ∧ 18 ≤ G.card) ∨
      (I.card ≤ 3 ∧ 15 ≤ G.card ∧ ∃ x ∈ X, 3 ≤ (fibre G x).card)) : Rows I G := by
  induction I using Finset.induction_on generalizing G with
  | empty => exact lastRows _ (by simp) three wide thin
  | @insert a I ha ih =>
    by_cases few : (insert a I).card ≤ 2
    · exact lastRows _ few three wide thin
    rw [card_insert_of_notMem ha] at many few
    obtain ⟨p,hp,h3⟩ : ∃ p ∈ X, 3 ≤ (fibre G p).card := by
      rcases many with h|h|h
      · omega
      · obtain ⟨p,hp,_,q,_⟩ := extraPick eight three inside small (by omega) ∅ (by simp)
        exact ⟨p,hp,by simpa using q⟩
      exact h.2.2
    have le : 15 ≤ G.card := by omega
    let flag := decide (3 ≤ I.card)
    have flag_ok (on : flag = true) : 18 ≤ G.card := by
      have := of_decide_eq_true on
      omega
    obtain ⟨A,sub,good,keep,save⟩ := protectedRow eight three inside small wide p
      (.inr ⟨le,p,hp,h3⟩) flag flag_ok
    have sm (x) (hx : x ∈ X) : (fibre (G \ A) x).card ≤ 4 := by
      apply le_trans _ (small x hx)
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp h).2).1⟩
    have off (c) : ∃ x ∈ U, (x,c) ∉ G \ A := by
      obtain ⟨x,hx,h⟩ := thin c
      exact ⟨x,hx,fun h' => h (mem_sdiff.mp h').1⟩
    have nextCond : I.card ≤ 2 ∨ (I.card ≤ 4 ∧ 18 ≤ (G \ A).card) ∨
        (I.card ≤ 3 ∧ 15 ≤ (G \ A).card ∧ ∃ x ∈ X, 3 ≤ (fibre (G \ A) x).card) := by
      by_cases last : I.card ≤ 2
      · exact .inl last
      have on : flag = true := decide_eq_true (by omega)
      have := flag_ok on
      exact .inr (.inr ⟨by omega,by rw [card_sdiff_of_subset sub,good.size];omega,p,hp,save on h3⟩)
    obtain ⟨R,m,d⟩ := ih (fun z h => inside z (mem_sdiff.mp h).1) sm keep off nextCond
    let T (b : Point) := if b=a then A else R b
    have right (b) (h : b ∈ I) : T b = R b := ite_eq_right (by rintro rfl;contradiction)
    have left : T a = A := ite_eq_left rfl
    refine ⟨T,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|h
      · rw [left]; exact ⟨sub,good⟩
      rw [right b h]
      exact ⟨(m b h).1.trans sdiff_subset,(m b h).2⟩
    · intro b hb c hc z h k
      rcases mem_insert.mp hb with e|h' <;> rcases mem_insert.mp hc with f|k'
      · exact e.trans f.symm
      · rw [e,left] at h
        rw [right c k'] at k
        exact ((mem_sdiff.mp ((m c k').1 k)).2 h).elim
      · rw [f,left] at k
        rw [right b h'] at h
        exact ((mem_sdiff.mp ((m b h').1 h)).2 k).elim
      · rw [right b h'] at h
        rw [right c k'] at k
        exact d b h' c k' z h k

end EFL13M33Three.Vacancy
