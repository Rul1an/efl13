module
public import EFL13.M33Three.FiveExtraPack

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {F : Finset Line} {L U : Line} {G : Board} {C : Line → Fin 13}
    {J : Type} [Fintype J] {s : ℕ} {M : J → Line} {c : J → Shade}

theorem Pool.afterRows (P : Pool G U s M c) (D : Board)
    (room : Fintype.card J = 0 ∨ Fintype.card J + D.card + 4 ≤ 2*s) :
    ∃ h : J → Cell, Function.Injective h ∧ ∀ j, h j ∈ allowed (G \ D) (M j) (c j) := by
  classical
  let A (j) := allowed (G \ D) (M j) (c j)
  have size (j : J) : Fintype.card J ≤ (A j).card := by
    let B := G.filter (fun z => z.1 ∈ M j)
    have sub : G ⊆ ((A j ∪ D) ∪ B) ∪ missed G (c j) := by
      intro z hz
      by_cases sh : z.2 = c j
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,sh⟩)
      apply mem_union_left
      by_cases pt : z.1 ∈ M j
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,pt⟩)
      apply mem_union_left
      by_cases d : z ∈ D
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,d⟩,pt,sh⟩)
    have cap := (card_le_card sub).trans (card_union_le _ _)
    have p := card_union_le (A j ∪ D) B
    have q := card_union_le (A j) D
    have t : B.card ≤ s+1 := (P.ends j).trans (Nat.add_le_add_left (P.meet j) _)
    have u := P.total
    have v := P.shade j
    omega
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro T
  rcases T.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp
  exact ((card_le_univ T).trans (size j)).trans (card_le_card (subset_biUnion_of_mem A hj))

theorem joinRows {N : ↥(singleA F L) → Line} {b : ↥(singleA F L) → Shade}
    (P : Pool G U s N b) (Rok : Rows (emptyA F L) G)
    (room : (singleA F L).card = 0 ∨ (singleA F L).card + 3*(emptyA F L).card + 4 ≤ 2*s)
    (ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z)
    (sz : ∀ j : ↥(singleA F L), ∀ z ∈ allowed G (N j) (b j), usable F L C j.val z) :
    ∃ T, Patch F L C T := by
  classical
  obtain ⟨R,m,d⟩ := Rok
  let D := (emptyA F L).biUnion R
  have cap : D.card ≤ 3*(emptyA F L).card := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun a ha => (m a ha).2.size),sum_const,smul_eq_mul,mul_comm]
  obtain ⟨h,hi,ok⟩ := P.afterRows D (by rw [Fintype.card_coe];omega)
  let T (a : Point) : Board := if a ∈ emptyA F L then R a
    else if t : a ∈ singleA F L then {h ⟨a,t⟩} else ∅
  have rep (a) (z) (hz : z ∈ T a) : (a ∈ emptyA F L ∧ z ∈ R a) ∨
      (∃ j : ↥(singleA F L), a=j.val ∧ h j=z) := by
    unfold T at hz
    split at hz
    · exact .inl ⟨by assumption,hz⟩
    split at hz
    · next t => exact .inr ⟨⟨a,t⟩,rfl,(mem_singleton.mp hz).symm⟩
    simp at hz
  have off (a) (ha : a ∈ emptyA F L) (j) : h j ∉ R a :=
    fun e => (mem_sdiff.mp (mem_filter.mp (ok j)).1).2 (mem_biUnion.mpr ⟨a,ha,e⟩)
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro a _ z hz
    rcases rep a z hz with ⟨ha,q⟩|⟨j,rfl,rfl⟩
    · exact ez a ha z ((m a ha).1 q)
    obtain ⟨q,r⟩ := mem_filter.mp (ok j)
    exact sz _ _ (mem_filter.mpr ⟨(mem_sdiff.mp q).1,r⟩)
  · intro a _
    unfold T
    split
    · next ha => exact (m a ha).2.pts
    split <;> simp
  · intro a _
    unfold T
    split
    · next ha => exact (m a ha).2.sh
    split <;> simp
  · intro a _ b _ z u v
    rcases rep a z u with ⟨ha,q⟩|⟨j,rfl,rfl⟩
    · rcases rep b z v with ⟨hb,w⟩|⟨j,_,rfl⟩
      · exact d a ha b hb z q w
      exact (off a ha j q).elim
    rcases rep b _ v with ⟨hb,w⟩|⟨i,rfl,e⟩
    · exact (off b hb j w).elim
    exact congrArg Subtype.val (hi e.symm)
  · intro a ha
    by_cases q : r F L a = 0
    · have h0 : a ∈ emptyA F L := mem_filter.mpr ⟨ha,q⟩
      simp [T,h0,(m a h0).2.size,q]
    by_cases t : r F L a = 1
    · have h0 : a ∉ emptyA F L := fun e => q (mem_filter.mp e).2
      have h1 : a ∈ singleA F L := mem_filter.mpr ⟨ha,t⟩
      simp [T,h0,h1,t]
    omega

end EFL13M33Three.Vacancy
