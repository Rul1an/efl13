module
public import EFL13.M33Three.TenTwoTerminal

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset

private theorem all_low :
    decoded lowMasks = ((univ : Line).powersetCard 3).filter (fun L => (0 : Fin 13) ∉ L ∧ 1 ∉ L) := by
  decide +kernel
private theorem distinct : (lowMasks.map line).Nodup := by decide +kernel
private theorem dec_mem {L : Line} {ms : List Nat} : L ∈ decoded ms ↔ ∃ m ∈ ms, line m=L := by
  simp [decoded]
private theorem bound_sub {F G : Family} (sub : F ⊆ G) (small : bounded G = true) : bounded F=true := by
  have b : ∀ x : Fin 13, 2≤x.val → (G.filter (x ∈ ·)).card≤2 := of_decide_eq_true small
  exact decide_eq_true (fun x hx => (card_le_card (filter_subset_filter _ sub)).trans (b x hx))

/-- The sublist checker covers every physical residual family satisfying the outside degree bound. -/
theorem extra_words {G : Family} (lin : Linear G) (small : bounded G=true)
    (s : State) (sub : decoded (s.1++s.2) ⊆ G) {r : Nat}
    (size : (G \ decoded (s.1++s.2)).card=r)
    (outside : ∀ L ∈ G \ decoded (s.1++s.2), L.card=3 ∧ (0 : Fin 13) ∉ L ∧ 1 ∉ L) :
    ∃ ms ∈ extras s r, decoded (s.1++s.2++ms)=G := by
  classical
  let front := s.1++s.2
  let F := decoded front
  let D := G \ F
  let allowed := lowMasks.filter (admissible front)
  let ms := allowed.filter (fun m => decide (line m ∈ D))
  have ok (L) (hl : L ∈ D) {m} (eq : line m=L) : admissible front m = true := by
    obtain ⟨lg,nf⟩ := mem_sdiff.mp hl
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun n hn => decide_eq_true ?_),bound_sub (insert_subset (eq ▸ lg) sub) small⟩
    have old : line n ∈ F := dec_mem.mpr ⟨n,hn,rfl⟩
    rw [eq]
    exact lin _ (sub old) _ lg (fun e => nf (e ▸ old))
  have exactly : decoded ms=D := by
    ext L
    rw [dec_mem]
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    · intro hl
      obtain ⟨three,a,b⟩ := outside L hl
      have low : L ∈ decoded lowMasks := all_low ▸ mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,three⟩,a,b⟩
      obtain ⟨m,hm,eq⟩ := dec_mem.mp low
      exact ⟨m,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm,ok L hl eq⟩,
        decide_eq_true (eq ▸ hl)⟩,eq⟩
  have tot : decoded (s.1++s.2++ms)=G := by
    rw [TenSlots.append_decode,exactly]
    exact union_sdiff_of_subset sub
  have subms : List.Sublist ms allowed := List.filter_sublist
  have sl : List.Sublist allowed lowMasks := List.filter_sublist
  have nd := distinct.sublist ((subms.trans sl).map line)
  have length : ms.length=r := by
    have e : (ms.map line).toFinset=decoded ms := by ext x; simp [decoded]
    have := List.toFinset_card_of_nodup nd
    rw [e,exactly,List.length_map] at this
    exact this.symm.trans size
  refine ⟨ms,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨subms,length⟩,?_⟩,tot⟩
  refine Bool.and_eq_true_iff.mpr ⟨by rw [tot]; exact small,?_⟩
  apply List.all_eq_true.mpr
  intro m hm
  apply List.all_eq_true.mpr
  intro n hn
  by_cases eq : m=n
  · simp [eq]
  · have inj := List.inj_on_of_nodup_map distinct
    have neq : line m ≠ line n := fun h => eq (inj ((subms.trans sl).subset hm) ((subms.trans sl).subset hn) h)
    have mD : line m ∈ D := of_decide_eq_true (List.mem_filter.mp hm).2
    have nD : line n ∈ D := of_decide_eq_true (List.mem_filter.mp hn).2
    have le := lin _ (mem_sdiff.mp nD).1 _ (mem_sdiff.mp mD).1 neq.symm
    simp [le]
end EFL13M33Three.TenTwo
