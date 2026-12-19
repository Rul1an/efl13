module
public import EFL13.M33Three.FiveExtraJoin

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL
variable {X U : Line} {G : Board} {J : Type} [Fintype J] {s : ℕ} {M : J → Line} {c : J → Shade}

/-- The two provisional matchings need not survive the later construction.
They protect two options at every point of U while singletons are chosen. -/
theorem Pool.reserve (P : Pool G U s M c) (room : Fintype.card J + 9 ≤ 2*s) :
    ∃ h : J → Cell, Function.Injective h ∧ (∀ j, h j ∈ allowed G (M j) (c j)) ∧
      ∀ x ∈ U, 2 ≤ (fibre (G \ univ.image h) x).card := by
  classical
  let A (x : ↥U) := fibre G x.val
  have off (b) : ∃ x, b ∉ A x := by
    obtain ⟨x,hx,t⟩ := P.thin b
    exact ⟨⟨x,hx⟩,fun h => t (mem_filter.mp h).2⟩
  obtain ⟨f,safe,_,diff⟩ := twoRows A (by simpa using P.three)
    (fun z => P.wide _ z.property) off (show Fintype.card (Fin 2) ≤ 2 by simp)
  let B (j) := allowed (G \ taken f) (M j) (c j)
  have pick : ∃ h : J → Cell, Function.Injective h ∧ ∀ j, h j ∈ B j := by
    apply (all_card_le_biUnion_card_iff_existsInjective' B).mp
    intro T
    rcases T.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    apply (card_le_univ T).trans
    apply le_trans _ (card_le_card (subset_biUnion_of_mem B hj))
    have l := P.room f j
    simp only [Fintype.card_fin,show (2:ℕ) ≠ 0 by decide,ite_false] at l
    have := P.shade j
    unfold B
    omega
  obtain ⟨h,hi,ok⟩ := pick
  refine ⟨h,hi,?_,?_⟩
  · intro j
    obtain ⟨m,r⟩ := mem_filter.mp (ok j)
    exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,r⟩
  intro x hx
  let z : ↥U := ⟨x,hx⟩
  have sub : (univ.image (fun i => f i z)) ⊆ fibre (G \ univ.image h) x := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨(mem_filter.mp (safe i z)).2,?_⟩⟩
    intro bad
    obtain ⟨j,_,e⟩ := mem_image.mp bad
    exact (mem_sdiff.mp (mem_filter.mp (ok j)).1).2 (mem_image.mpr ⟨(i,z),mem_univ _,e.symm⟩)
  have le := card_le_card sub
  rwa [card_image_of_injective _ (diff z),card_univ,Fintype.card_fin] at le

variable {F : Finset Line} {L : Line} {C : Line → Fin 13}
theorem staged {N : ↥(singleA F L) → Line} {b : ↥(singleA F L) → Shade}
    (P : Pool G U s N b) (eight : X.card = 8)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (room : (singleA F L).card + 9 ≤ 2*s)
    (budget : 2 < (emptyA F L).card → 3*(emptyA F L).card + (singleA F L).card + 5 ≤ 3*s)
    (ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z)
    (sz : ∀ j : ↥(singleA F L), ∀ z ∈ allowed G (N j) (b j), usable F L C j.val z) :
    ∃ T, Patch F L C T := by
  classical
  obtain ⟨h,hi,ok,keep⟩ := P.reserve (by simpa using room)
  let W := (univ.image h)
  have le : W.card ≤ (singleA F L).card := card_image_le.trans (by simp)
  have sm (x) (hx : x ∈ X) : (fibre (G \ W) x).card ≤ 4 := by
    apply le_trans _ (small x hx)
    apply card_le_card
    exact fun _ v => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp v).2).1⟩
  have offS (b) : ∃ x ∈ U, (x,b) ∉ G \ W := by
    obtain ⟨x,hx,v⟩ := P.thin b
    exact ⟨x,hx,fun m => v (mem_sdiff.mp m).1⟩
  have enough (many : 2 < (emptyA F L).card) : 3*(emptyA F L).card+8 ≤ (G \ W).card := by
    apply le_trans _ (le_card_sdiff W G)
    have := budget many
    have := P.total
    omega
  obtain ⟨R,m,d⟩ := packRows (emptyA F L) eight P.three
    (fun z hz => inside z (mem_sdiff.mp hz).1) sm keep offS enough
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
    fun e => (mem_sdiff.mp ((m a ha).1 e)).2 (mem_image_of_mem h (mem_univ j))
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro a _ z hz
    rcases rep a z hz with ⟨ha,q⟩|⟨j,rfl,rfl⟩
    · exact ez a ha z (mem_sdiff.mp ((m a ha).1 q)).1
    exact sz _ _ (ok j)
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
