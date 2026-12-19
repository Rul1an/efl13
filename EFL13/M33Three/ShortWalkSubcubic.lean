module
public import EFL13.M33Three.ShortWalkSplit
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q A : Family}

theorem internal (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (sub : A ⊆ Q) (all : tri Q ⊆ A) (p : P) (B : Line) (mem : p ∈ B)
    (incl : ∀ T ∈ A, p ∈ T → T ⊆ B) : d A p + degree Q p + 1 ≤ B.card := by
  let W := atPt A p
  have within : W.biUnion (fun L => L.erase p) ⊆ B.erase p := by
    intro x h
    obtain ⟨L,hl,xl⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hl
    exact mem_erase.mpr ⟨(mem_erase.mp xl).1,incl L a b (mem_erase.mp xl).2⟩
  have dis (L) (hl : L ∈ W) (M) (hm : M ∈ W) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (sub (mem_filter.mp hl).1) (sub (mem_filter.mp hm).1)
      (mem_filter.mp hl).2 (mem_filter.mp hm).2 ne
  have eq (L) (hl : L ∈ W) :
      (L.erase p).card = 1 + if L.card = 3 then 1 else 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp hl
    rw [card_erase_of_mem b]
    have := sz _ (sub a)
    have := cap _ (sub a)
    split <;> omega
  have same : W.filter (fun L => L.card = 3) = atPt (tri Q) p := by
    ext L
    simp only [W,atPt,mem_filter,tri]
    exact ⟨fun h => ⟨⟨sub h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨all (mem_filter.mpr h.1),h.2⟩,h.1.2⟩⟩
  have le := card_le_card within
  rw [card_biUnion dis,sum_congr rfl eq,sum_add_distrib,sum_const,smul_eq_mul,mul_one,
    ← card_filter,same,card_erase_of_mem mem] at le
  have := card_pos.mpr (show B.Nonempty from ⟨p,mem⟩)
  change W.card + (atPt (tri Q) p).card + 1 ≤ B.card
  omega

theorem separate (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, 2 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 3)
    (hi : count Q 3 ≤ 12) (bad : ¬ Six (tri Q)) : Colorable Q := by
  obtain ⟨seven,shape⟩ := islands lin low top hi bad
  let F := high Q
  let A := Q.filter (fun T => T ⊆ F ∨ T ⊆ Fᶜ)
  have sub : A ⊆ Q := filter_subset _ _
  have incl : tri Q ⊆ A := fun T ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,shape T ht⟩
  apply partition seven sz cap top sub
  · intro p
    by_cases h : p ∈ F
    · have dp : degree Q p = 3 := (mem_filter.mp h).2
      have n := internal lin sz cap sub incl p F h (fun T ht pt =>
        (mem_filter.mp ht).2.resolve_right (fun k => mem_compl.mp (k pt) h))
      change F.card = 7 at seven
      omega
    have n := internal lin sz cap sub incl p Fᶜ (mem_compl.mpr h) (fun T ht pt =>
      (mem_filter.mp ht).2.resolve_left (fun k => h (k pt)))
    have eq : Fᶜ.card = 6 := by rw [card_compl,Fintype.card_fin]; change F.card = 7 at seven; omega
    have := low p
    omega
  intro L hl
  obtain ⟨lq,na⟩ := mem_sdiff.mp hl
  have left : ¬ L ⊆ Fᶜ := fun h => na (mem_filter.mpr ⟨lq,.inr h⟩)
  have right : ¬ L ⊆ F := fun h => na (mem_filter.mpr ⟨lq,.inl h⟩)
  obtain ⟨x,xl,xx⟩ := not_subset.mp left
  obtain ⟨y,yl,yy⟩ := not_subset.mp right
  have xf : x ∈ F := by simpa using xx
  have ne : x ≠ y := fun e => yy (e ▸ xf)
  have two : L.card ≤ 2 := by
    by_contra! h
    exact na (incl (mem_filter.mpr ⟨lq,le_antisymm (cap _ lq) h⟩))
  exact ⟨x,xf,y,mem_compl.mpr yy,(eq_of_subset_of_card_le
    (insert_subset xl (singleton_subset_iff.mpr yl)) (by simpa [ne] using two)).symm⟩

theorem subcubic (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (low : ∀ p, 2 ≤ degree Q p) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) : Colorable Q := by
  have n := mass low top
  by_cases ok : Six (tri Q)
  · exact six_suffices lin sz cap low (show 5 ≤ (high Q).card by omega) ok
  have hi : count Q 3 ≤ 12 := by
    by_contra! h
    have sub : high Q ⊆ univ := subset_univ _
    have le := card_le_card sub
    rw [card_univ,Fintype.card_fin] at le
    have eq := eq_of_subset_of_card_le sub (by rw [card_univ,Fintype.card_fin]; omega)
    exact ok (six lin (by omega) (fun p => (mem_filter.mp
      (show p ∈ high Q from eq.symm ▸ mem_univ p)).2))
  exact separate lin sz cap low top hi ok
end EFL13M33Three.Outside.Regular.Walk
