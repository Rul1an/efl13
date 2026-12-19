module
public import EFL13.M33Three.TenTwoExtras

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

/-- After both fans have been placed, all remaining triples satisfy the terminal enumeration. -/
theorem finish {Q : Family} (lin : Linear Q) (t : count Q 3 = 10)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (apart : ¬ Linked Q 2)
    {a b : Fin 13} (ne : a ≠ b) (hs : highPoints Q 2={a,b})
    {s : State} (pos : placed Q a b (degree Q b) s)
    (ok : terminal s (10-degree Q a-degree Q b) = true) : Colorable Q := by
  classical
  obtain ⟨σ,sa,sb,red,B,subB,num,blue⟩ := pos
  have Bfull : B=fan Q b := eq_of_subset_of_card_le subB (by rw [num]; rfl)
  subst B
  let G := permFamily σ (tri Q)
  have inside (F : Family) (sub : F ⊆ tri Q) : permFamily σ F ⊆ G := image_subset_image sub
  have core : decoded (s.1++s.2) ⊆ G := by
    rw [TenSlots.append_decode,← red,← blue]
    exact union_subset (inside _ (filter_subset _ _)) (inside _ (filter_subset _ _))
  have linearG : Linear G := by
    rintro _ h _ k neq
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    obtain ⟨N,hn,rfl⟩ := mem_image.mp k
    rw [← map_inter,card_map]
    exact lin M (mem_filter.mp hm).1 N (mem_filter.mp hn).1 (fun e => neq (e ▸ rfl))
  have deg (p : Fin 13) : G.filter (σ p ∈ ·) = permFamily σ (fan Q p) := by
    ext L
    constructor
    · intro h
      obtain ⟨g,pg⟩ := mem_filter.mp h
      obtain ⟨N,hn,rfl⟩ := mem_image.mp g
      exact mem_image.mpr ⟨N,mem_filter.mpr ⟨hn,(mem_map' σ.toEmbedding).mp pg⟩,rfl⟩
    · intro h
      obtain ⟨N,hn,rfl⟩ := mem_image.mp h
      obtain ⟨nt,pn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_image.mpr ⟨N,nt,rfl⟩,mem_map_of_mem _ pn⟩
  have cardPerm (F : Family) : (permFamily σ F).card=F.card := card_image_of_injective _ (map_injective _)
  have small : bounded G=true := by
    apply decide_eq_true
    intro x low
    obtain ⟨p,rfl⟩ := σ.surjective x
    rw [deg,cardPerm]
    change degree Q p ≤ 2
    by_contra! h
    have mem : p ∈ highPoints Q 2 := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hs] at mem
    rcases mem_insert.mp mem with e|e
    · subst p
      simp [sa] at low
    · have eq := mem_singleton.mp e
      subst p
      simp [sb] at low
  let D := (tri Q).filter (fun T => a ∉ T ∧ b ∉ T)
  have residual : G \ decoded (s.1++s.2) = permFamily σ D := by
    rw [TenSlots.append_decode,← red,← blue,← deg,← deg]
    ext T
    simp only [mem_sdiff,mem_union,mem_filter]
    constructor
    · rintro ⟨h,no⟩
      obtain ⟨L,hl,rfl⟩ := mem_image.mp h
      have g : L.map σ.toEmbedding ∈ G := mem_image.mpr ⟨_,hl,rfl⟩
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hl,fun al => no (Or.inl ⟨g,mem_map_of_mem _ al⟩),
        fun bl => no (Or.inr ⟨g,mem_map_of_mem _ bl⟩)⟩,rfl⟩
    · intro h
      obtain ⟨L,hl,rfl⟩ := mem_image.mp h
      obtain ⟨lt,al,bl⟩ := mem_filter.mp hl
      exact ⟨mem_image.mpr ⟨_,lt,rfl⟩,fun h => h.elim
        (fun v => al ((mem_map' σ.toEmbedding).mp v.2)) (fun v => bl ((mem_map' σ.toEmbedding).mp v.2))⟩
  have cardD := (ten_two_hubs lin t apart ne hs).2.2
  obtain ⟨ms,hm,eq⟩ := extra_words linearG small s core
    (r:=10-degree Q a-degree Q b) (by rw [residual,cardPerm]; change D.card + _ + _ = 10 at cardD; omega)
    (by
      intro L h
      rw [residual] at h
      obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      obtain ⟨tr,al,bl⟩ := mem_filter.mp ht
      rw [← sa,← sb]
      exact ⟨by simpa using (mem_filter.mp tr).2,fun v => al ((mem_map' σ.toEmbedding).mp v),
        fun v => bl ((mem_map' σ.toEmbedding).mp v)⟩)
  exact terminal_colour ok hm lin sz cap σ eq.symm
end EFL13M33Three.TenTwo
