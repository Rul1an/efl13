module
public import EFL13.Rank5Local.K8Star
@[expose] public section

namespace EFLK8Star
open Finset LL EFL13Rank5 EFLSupplyReserve

private theorem lost_two (g : Space F) (ah : a ∈ L) (hu : u ∉ L) (hv : v ∉ L) :
    r F L a ≤ liveRows F L u v a + 2 := by
  let T := thru (Anc F L) a
  have one (x : P) (out : x ∉ L) : (T.filter (x ∈ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro M hm N hn
    obtain ⟨am,xm⟩ := mem_filter.mp hm
    obtain ⟨an,xn⟩ := mem_filter.mp hn
    obtain ⟨im,am⟩ := mem_thru.mp am
    obtain ⟨jn,an⟩ := mem_thru.mp an
    by_contra ne
    have := g.linear M (mem_filter.mp im).1 N (mem_filter.mp jn).1 ne
    have := one_lt_card.mpr
      ⟨a,mem_inter.mpr ⟨am,an⟩,x,mem_inter.mpr ⟨xm,xn⟩,fun eq => out (eq ▸ ah)⟩
    omega
  have cov : T ⊆ T.filter (fun M => u ∉ M ∧ v ∉ M) ∪
      (T.filter (u ∈ ·) ∪ T.filter (v ∈ ·)) := by
    intro M hm
    by_cases um : u ∈ M
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hm,um⟩))
    by_cases vm : v ∈ M
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hm,vm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hm,um,vm⟩)
  have size := (card_le_card cov).trans (card_union_le _ _)
  have sum := card_union_le (T.filter (u ∈ ·)) (T.filter (v ∈ ·))
  have a1 := one u hu
  have a2 := one v hv
  change T.card ≤ (T.filter (fun M => u ∉ M ∧ v ∉ M)).card + 2
  omega

theorem hp_degree (g : Space F) (pairs : pairSystem F L) (h5 : L.card = 5) (hx : x ∉ L) :
    (thru (Hp F L) x).card = 7 := by
  have eq : thru (Hp F L) x = thru (Anc F L) x ∪ thru (Out F L) x := by
    ext M
    constructor
    · intro hm
      obtain ⟨hp,xm⟩ := mem_thru.mp hm
      rcases hp_cases hp with rfl | ha | ho
      · exact (hx xm).elim
      · exact mem_union_left _ (mem_thru.mpr ⟨ha,xm⟩)
      · exact mem_union_right _ (mem_thru.mpr ⟨ho,xm⟩)
    · intro hm
      rcases mem_union.mp hm with ha | ho
      · exact mem_thru.mpr ⟨anc_subset_hp (mem_thru.mp ha).1,(mem_thru.mp ha).2⟩
      · exact mem_thru.mpr ⟨out_subset_hp g (mem_thru.mp ho).1,(mem_thru.mp ho).2⟩
  have dis : Disjoint (thru (Anc F L) x) (thru (Out F L) x) := anc_disjoint_out.mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint dis]
  exact seven g pairs h5 hx

/-- At least three marks per exterior point and three lines on every other anchor
suffice for every pair-projection family. -/
theorem dense (g : Space F) (cap : ∀ M ∈ F, M.card ≤ 5)
    (shape : countL F 5 = 1 ∧ countL F 4 ≤ 1) (hl : L ∈ F) (h5 : L.card = 5)
    (pairs : pairSystem F L) (a₀ : P) (ah : a₀ ∈ L) (unused : r F L a₀ = 0)
    (anchor : ∀ a ∈ L, a ≠ a₀ → 3 ≤ r F L a)
    (point : ∀ x ∉ L, 3 ≤ α F L x) : EFL13Completion.Colorable F := by
  classical
  have sz := card_outside_eight h5
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (univ \ L).card)
  have xl := (mem_sdiff.mp hx).2
  have seven' := seven g pairs h5 xl
  have budget := right_budget5 g hl h5 xl
  change α F L x + o F L x = 7 at seven'
  have pos : 0 < o F L x := by omega
  obtain ⟨D,hd⟩ := card_pos.mp pos
  obtain ⟨out,xd⟩ := mem_thru.mp hd
  have ds := pairs D (mem_union_right _ out)
  rw [out_sdiff out] at ds
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp ds
  have um : u ∈ D := by simp [eq]
  have vm : v ∈ D := by simp [eq]
  have hu : u ∉ L := disjoint_left.mp (mem_filter.mp out).2 um
  have hv : v ∉ L := disjoint_left.mp (mem_filter.mp out).2 vm
  have df := (mem_filter.mp out).1
  apply colorable g cap shape hl h5 pairs hu hv uv a₀ ah unused {D}
  · rw [singleton_subset_iff]
    exact mem_filter.mpr ⟨out_subset_hp g out,fun e => hu (e ▸ um),Or.inl um⟩
  · intro M hm
    simpa only [mem_singleton.mp hm] using out
  · simp
  · intro M hm mu mv
    have me : M = D := by
      by_contra ne
      have := g.linear M hm D df ne
      have := one_lt_card.mpr ⟨u,mem_inter.mpr ⟨mu,um⟩,v,mem_inter.mpr ⟨mv,vm⟩,uv⟩
      omega
    subst M
    simp only [mem_singleton_self,ite_true]
    constructor <;> apply (card_le_card sdiff_subset).trans
    · rw [card_erase_of_mem (mem_thru.mpr ⟨out_subset_hp g out,um⟩),hp_degree g pairs h5 hu]
    · rw [card_erase_of_mem (mem_thru.mpr ⟨out_subset_hp g out,vm⟩),hp_degree g pairs h5 hv]
  · intro e he
    obtain ⟨eh,_,_⟩ := mem_filter.mp he
    obtain ⟨al,yl,_⟩ := mem_E.mp eh
    have minimum := point e.2 yl
    dsimp only
    by_cases same : e.1 = a₀
    · have h1 := unused_pair g hl ah unused hu
      have h2 := unused_pair g hl ah unused hv
      have p2 : 1 < zPairs F L u v a₀ := one_lt_card.mpr
        ⟨(a₀,u),mem_filter.mpr ⟨h1,rfl,Or.inl rfl⟩,(a₀,v),mem_filter.mpr ⟨h2,rfl,Or.inr rfl⟩,
          fun eq => uv (congrArg Prod.snd eq)⟩
      simp only [same,ite_true,unused]
      omega
    · have big := anchor e.1 al same
      have low := lost_two (F := F) g al hu hv
      simp only [ite_eq_right same]
      omega

end EFLK8Star
