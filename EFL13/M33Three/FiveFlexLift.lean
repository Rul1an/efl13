module
public import EFL13.M33Three.FiveExtraPalette
public import EFL13.M33Three.FiveFlexIndex

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L U : Line} {j : Pt ↪ Point} {C : Line → Fin 13}
    {f : Block → Shade} {u : Block}

theorem layout (H : SparseFrame F L j) (a : Fin 5 ≃ ↥L)
    (K : Bank (projected j F) (rows F j a) u f) :
    ∃ U C, Seven F L U C ∧
      (∀ M ∈ Anc F L, C M = low (f (cut j M))) ∧
      (∀ z, Free (projected j F) u f z → low z.2 ∉ cols F L C (j z.1)) := by
  classical
  have res := K.reserve
  rw [H.triples] at res
  obtain ⟨U,hu,rfl⟩ := mem_image.mp res
  have out := (mem_filter.mp hu).1
  have ucore : U ∈ core F L := mem_union_right _ out
  let C (M : Line) := if M = L ∨ M = U then (7 : Fin 13) else low (f (cut j M))
  have small (M) : (C M).val < 8 := by unfold C; split <;> simp [low]; omega
  have pre (M) (m : M ∈ core F L) (ne : M ≠ U) : C M = low (f (cut j M)) := by
    simp [C,(H.coreInfo m).2,ne]
  have lowCore (M) (m : M ∈ core F L) (ne : M ≠ U) : C M ≠ 7 := by
    rw [pre M m ne]
    exact (by decide +kernel : ∀ b, low b ≠ 7) _
  have un (M) (m : M ∈ core F L) (ne : M ≠ U) : cut j M ≠ cut j U :=
    fun e => ne (H.inj m ucore e)
  have onHp (M) (h : M ∈ Hp F L) : M = L ∨ M = U ∨ M ∈ core F L ∧ M ≠ U := by
    by_cases q : M = L
    · exact .inl q
    by_cases p : M = U
    · exact .inr (.inl p)
    exact .inr (.inr ⟨mem_union.mpr ((hp_cases h).resolve_left q),p⟩)
  have cl : C L = 7 := by simp [C]
  have cu : C U = 7 := by simp [C]
  refine ⟨U,C,⟨⟨?_,fun M _ => small M⟩,hu,cl,cu,?_,?_⟩,?_,?_⟩
  · intro M m N n ne hit
    rcases onHp M m with rfl|rfl|⟨m',mu⟩ <;>
      rcases onHp N n with rfl|rfl|⟨n',nu⟩
    · exact (ne rfl).elim
    · exact (hit (mem_filter.mp out).2.symm).elim
    · rw [cl];exact (lowCore _ n' nu).symm
    · exact (hit (mem_filter.mp out).2).elim
    · exact (ne rfl).elim
    · rw [cu];exact (lowCore _ n' nu).symm
    · rw [cl];exact lowCore _ m' mu
    · rw [cu];exact lowCore _ m' mu
    rw [pre _ m' mu,pre _ n' nu]
    intro eq
    have diff : cut j M ≠ cut j N := fun h => ne (H.inj m' n' h)
    have same : f (cut j M) = f (cut j N) := Fin.ext (congrArg (fun z : Fin 13 => z.val) eq)
    obtain ⟨x,xm,xn⟩ := not_disjoint_iff.mp hit
    by_cases xl : x ∈ L
    · obtain ⟨i,ei⟩ := a.surjective ⟨x,xl⟩
      have through (B) (hb : B ∈ core F L) (xb : x ∈ B) :
          cut j B ∈ rows F j a i := by
        apply mem_image.mpr
        refine ⟨B,mem_thru.mpr ⟨?_,by rw [ei]; exact xb⟩,rfl⟩
        exact (mem_union.mp hb).resolve_right (fun q => disjoint_left.mp (mem_filter.mp q).2 xb xl)
      exact K.rainbow i _ (through M m' xm) _ (through N n' xn) diff same
    exact K.proper _ (H.member m') _ (H.member n') (un _ m' mu) (un _ n' nu) diff
      (H.meet xl xm xn) same
  · intro M h
    exact ⟨_,pre M (mem_union_left _ h) (fun e => disjoint_left.mp anc_disjoint_out h (e.symm ▸ out))⟩
  · intro b
    obtain ⟨d,hd,ne,fb,meet⟩ := K.hits b
    rw [H.proj] at hd
    obtain ⟨M,m,rfl⟩ := mem_image.mp hd
    obtain ⟨x,xm,xu⟩ := not_disjoint_iff.mp meet
    have hp : M ∈ Hp F L := (mem_union.mp m).elim (fun h => anc_subset_hp h)
      (fun h => out_subset_hp H.g h)
    exact ⟨j x,(mem_cut ..).mp xu,mem_image.mpr ⟨M,mem_thru.mpr ⟨hp,(mem_cut ..).mp xm⟩,
      (pre M m (fun e => ne (congrArg (cut j) e))).trans (congrArg low fb)⟩⟩
  · intro M m
    exact pre M (mem_union_left _ m) (fun e => disjoint_left.mp anc_disjoint_out m (e.symm ▸ out))
  · intro z free hit
    obtain ⟨M,hm,eq⟩ := mem_image.mp hit
    obtain ⟨hp,xm⟩ := mem_thru.mp hm
    rcases onHp M hp with rfl|rfl|⟨m,ne⟩
    · exact H.outside _ xm
    · rw [cu] at eq
      exact (by decide +kernel : ∀ b, (7 : Fin 13) ≠ low b) z.2 eq
    rw [pre _ m ne] at eq
    exact free _ (H.member m) (un _ m ne) ((mem_cut ..).mpr xm)
      (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq))

def place (j : Pt ↪ Point) (z : Entry) : Cell := (j z.1,z.2)

theorem atPoint (P : Seven F L U C) (S : Sparse F L)
    (a) (ha : a ∈ L) (z : Cell) (outside : z.1 ∉ L) (free : low z.2 ∉ cols F L C z.1)
    (off : ∀ M ∈ thru (Anc F L) a, z.1 ∉ M ∧ C M ≠ low z.2) :
    usable F L C a z := by
  have ne : a ≠ z.1 := fun e => outside (e ▸ ha)
  have miss (M) (hp : M ∈ Hp F L) (ma : a ∈ M) (ml : M ≠ L) :
      z.1 ∉ M ∧ C M ≠ low z.2 := by
    rcases (hp_cases hp).resolve_left ml with anc|out
    · exact off M (mem_thru.mpr ⟨anc,ma⟩)
    exact (disjoint_left.mp (mem_filter.mp out).2 ma ha).elim
  constructor
  · obtain ⟨M,hm,ma,mx⟩ := S.g.complete a z.1 ne
    have nl : M ≠ L := fun e => outside (e ▸ mx)
    have small : (M \ L).card < 2 := by
      by_contra! h
      exact (miss M (mem_filter.mpr ⟨hm,.inr h⟩) ma nl).1 mx
    have one := meet_le S.g S.hl hm nl
    have two := card_sdiff_add_card_inter M L
    have eq : ({a,z.1} : Line) = M := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ma,singleton_subset_iff.mpr mx⟩) (by rw [card_pair ne];omega)
    exact mem_E.mpr ⟨ha,outside,eq.symm ▸ hm⟩
  · intro h
    rcases mem_union.mp h with l|r
    · obtain ⟨M,hm,e⟩ := mem_image.mp l
      obtain ⟨hp,ma⟩ := mem_thru.mp hm
      by_cases eq : M = L
      · rw [eq,P.base] at e
        exact (by decide +kernel : ∀ t, (7 : Fin 13) ≠ low t) _ e
      exact (miss M hp ma eq).2 e
    exact free r



def permit (F : Finset Line) (L : Line) (j : Pt ↪ Point) (f : Block → Shade)
    (a : Point) (z : Entry) :=
  ∀ M ∈ thru (Anc F L) a, z.1 ∉ cut j M ∧ f (cut j M) ≠ z.2

structure Plan8 (F : Finset Line) (L : Line) (j : Pt ↪ Point) (u : Block)
    (f : Block → Shade) (R : Point → Finset Entry) : Prop where
  valid : ∀ a ∈ L, ∀ z ∈ R a, Free (projected j F) u f z ∧ permit F L j f a z
  pts : ∀ a ∈ L, ∀ z ∈ R a, ∀ w ∈ R a, z.1 = w.1 → z = w
  sh : ∀ a ∈ L, ∀ z ∈ R a, ∀ w ∈ R a, z.2 = w.2 → z = w
  sep : ∀ a ∈ L, ∀ b ∈ L, ∀ z ∈ R a, z ∈ R b → a=b
  count : ∀ a ∈ L, 3 ≤ 2*r F L a + (R a).card

theorem Plan8.colourable {R : Point → Finset Entry} (plan : Plan8 F L j u f R)
    (H : SparseFrame F L j) (a : Fin 5 ≃ ↥L)
    (K : Bank (projected j F) (rows F j a) u f) : Colorable F := by
  obtain ⟨U,C,P,anchor,miss⟩ := layout H a K
  let T (b) := (R b).image (place j)
  have inj : Function.Injective (place j) :=
    fun _ _ e => Prod.ext (j.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  suffices patch : Patch F L C T from patch.complete H.g H.hl H.five P.paint
  constructor
  · intro b hb z m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨safe,good⟩ := plan.valid _ hb _ hy
    refine atPoint P H.toSparse b hb _ (H.outside _) (miss _ safe) ?_
    intro M h
    obtain ⟨off,diff⟩ := good M h
    rw [anchor _ (mem_thru.mp h).1]
    exact ⟨fun q => off ((mem_cut ..).mpr q),
      fun e => diff (Fin.ext (congrArg (fun t : Fin 13 => t.val) e))⟩
  · intro b hb z hz w hw eq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact congrArg _ (plan.pts b hb y hy x hx (j.injective eq))
  · intro b hb z hz w hw eq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact congrArg _ (plan.sh b hb y hy x hx eq)
  · intro b hb d hd z hz hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,e⟩ := mem_image.mp hw
    exact plan.sep b hb d hd y hy (inj e ▸ hx)
  · intro b hb
    unfold T
    rw [card_image_of_injective _ inj]
    exact plan.count b hb

end EFL13M33Three.Vacancy.Flex
