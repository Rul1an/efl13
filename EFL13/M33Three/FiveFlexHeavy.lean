module
public import EFL13.M33Three.FiveFlexLight

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block}
    {f : Block → Shade} {n : ℕ} {T : Fin n → Finset Entry}

theorem coverTwo (B : Finset Point) (h : B.card ≤ 2) (l : L.card=5) (sub : B ⊆ L) :
    ∃ x ∈ L, ∃ y ∈ L, ∀ b ∈ B, b=x ∨ b=y := by
  rcases B.eq_empty_or_nonempty with z|⟨x,hx⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < L.card)
    exact ⟨x,hx,x,hx,by simp [z]⟩
  have one : (B.erase x).card ≤ 1 := by rw [card_erase_of_mem hx];omega
  rcases (B.erase x).eq_empty_or_nonempty with z|⟨y,hy⟩
  · refine ⟨x,sub hx,x,sub hx,?_⟩
    intro b hb
    by_cases q : b=x
    · exact .inl q
    exact (notMem_empty _ (z ▸ mem_erase.mpr ⟨q,hb⟩ : b ∈ (∅ : Line))).elim
  refine ⟨x,sub hx,y,sub (mem_erase.mp hy).2,?_⟩
  intro b hb
  by_cases q : b=x
  · exact .inl q
  exact .inr (card_le_one.mp one _ (mem_erase.mpr ⟨q,hb⟩) _ hy)

theorem bankOfHeavy (a : Fin 5 ≃ ↥L)
    (K : Bank (projected j F) (fun _ => ∅) u f)
    (rain : ∀ b ∈ L \ light F L, Rain f (part j F L b)) :
    Bank (projected j F) (rows F j a) u f := by
  refine ⟨K.reserve,K.proper,?_,K.hits⟩
  intro i x hx y hy ne
  by_cases h : (a i).val ∈ light F L
  · obtain ⟨M,m,rfl⟩ := mem_image.mp hx
    obtain ⟨N,q,rfl⟩ := mem_image.mp hy
    have le : (thru (Anc F L) (a i).val).card ≤ 1 := (mem_filter.mp h).2
    exact (ne (congrArg (cut j) (card_le_one.mp le _ m _ q))).elim
  exact rain _ (mem_sdiff.mpr ⟨(a i).property,h⟩) _ hx _ hy ne

theorem legitimate (H : SparseFrame F L j) (b : Point) (hb : b ∈ L) :
    ValidRow (projected j F) (part j F L b) := by
  let a := (L.equivFinOfCardEq H.five).symm
  obtain ⟨i,e⟩ := a.surjective ⟨b,hb⟩
  have eq : rows F j a i = part j F L b := by unfold rows; rw [e]
  rw [← eq]
  exact ⟨(H.legal a).eligible i,(H.legal a).matching i⟩

theorem Atlas.repair (H : SparseFrame F L j) (table : Atlas (projected j F) n)
    (lo : 3 ≤ (light F L).card) (hi : (light F L).card ≤ n) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card ≤ 2 := by rw [card_sdiff_of_subset sub,H.five];omega
  obtain ⟨x,hx,y,hy,cover⟩ := coverTwo _ small H.five sdiff_subset
  obtain ⟨u,f,K,⟨T,slots⟩,rx,ry⟩ := table _ _ (legitimate H x hx) (legitimate H y hy)
  have every (b) (h : b ∈ L \ light F L) : Rain f (part j F L b) := by
    rcases cover _ h with rfl|rfl
    · exact rx
    exact ry
  obtain ⟨_,plan⟩ := slots.plan H hi
  let a := (L.equivFinOfCardEq H.five).symm
  exact plan.colourable H a (bankOfHeavy a K every)

end EFL13M33Three.Vacancy.Flex
