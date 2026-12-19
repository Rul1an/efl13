module
public import EFL13.M33Three.FiveFlexOne

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {C : Line → Fin 13}
    {f : Block → Shade} {u : Block}

theorem atBase (base : C L = 7) (S : Sparse F L)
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
      · rw [eq,base] at e
        exact (by decide +kernel : ∀ t, (7 : Fin 13) ≠ low t) _ e
      exact (miss M hp ma eq).2 e
    exact free r



theorem Plan8.withPaint {R : Point → Finset Entry} (plan : Plan8 F L j u f R)
    (H : SparseFrame F L j) (P : Paint F L C) (base : C L = 7)
    (anchor : ∀ M ∈ Anc F L, C M = low (f (cut j M)))
    (miss : ∀ z, Free (projected j F) u f z → low z.2 ∉ cols F L C (j z.1)) : Colorable F := by
  let T (b) := (R b).image (place j)
  have inj : Function.Injective (place j) :=
    fun _ _ e => Prod.ext (j.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  suffices patch : Patch F L C T from patch.complete H.g H.hl H.five P
  constructor
  · intro b hb z m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    obtain ⟨safe,good⟩ := plan.valid _ hb _ hy
    refine atBase base H.toSparse b hb _ (H.outside _) (miss _ safe) ?_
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


structure Stock (B : Blocks) (D : Blocks) (u : Block) (f : Block → Shade) : Prop where
  reserved : u ∈ D
  matchD : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint x y
  safe : ∀ x ∈ B, ∀ y ∈ B, x ∉ D → y ∉ D → x ≠ y → ¬ Disjoint x y → f x ≠ f y

variable {D : Blocks}
def Allowed (D : Blocks) (f : Block → Shade) (R : Blocks) := Disjoint R D ∧ Rain f R

theorem Plan8.withStock {R : Point → Finset Entry} (plan : Plan8 F L j u f R)
    (H : SparseFrame F L j) (K : Stock (projected j F) D u f)
    (good : ∀ a ∈ L, Allowed D f (part j F L a)) : Colorable F := by
  classical
  let C (M : Line) := if M = L ∨ cut j M ∈ D then (7 : Fin 13) else low (f (cut j M))
  have small (M) : (C M).val < 8 := by unfold C; split <;> simp [low]; omega
  have onHp (M) (h : M ∈ Hp F L) : M = L ∨ M ∈ core F L := by
    by_cases q : M = L
    · exact .inl q
    exact .inr (mem_union.mpr ((hp_cases h).resolve_left q))
  have through {M : Line} (m : M ∈ core F L) {x : Point} (xm : x ∈ M) (xl : x ∈ L) :
      cut j M ∈ part j F L x := by
    refine mem_image.mpr ⟨M,mem_thru.mpr ⟨?_,xm⟩,rfl⟩
    exact (mem_union.mp m).resolve_right (fun q => disjoint_left.mp (mem_filter.mp q).2 xm xl)
  have no {M : Line} (m : M ∈ core F L) {x : Point} (xm : x ∈ M) (xl : x ∈ L) :
      cut j M ∉ D := fun h => disjoint_left.mp (good x xl).1 (through m xm xl) h
  have pre (M) (m : M ∈ core F L) (off : cut j M ∉ D) : C M = low (f (cut j M)) := by
    simp [C,(H.coreInfo m).2,off]
  have base : C L = 7 := by simp [C]
  have neq : ∀ b, low b ≠ (7 : Fin 13) := by decide +kernel
  apply plan.withPaint H (C:=C) _ base
  · intro M m
    obtain ⟨x,xm,xl⟩ := not_disjoint_iff.mp (mem_filter.mp m).2.2.1
    exact pre M (mem_union_left _ m) (no (mem_union_left _ m) xm xl)
  · intro z free hit
    obtain ⟨M,hm,eq⟩ := mem_image.mp hit
    obtain ⟨hp,xm⟩ := mem_thru.mp hm
    rcases onHp M hp with rfl|m
    · exact H.outside _ xm
    by_cases r : cut j M ∈ D
    · rw [show C M = 7 by simp [C,r]] at eq
      exact neq _ eq.symm
    rw [pre _ m r] at eq
    exact free _ (H.member m) (fun e => r (e.symm ▸ K.reserved)) ((mem_cut ..).mpr xm)
      (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq))
  refine ⟨?_,fun M _ => small M⟩
  intro M hm N hn ne hit eq
  obtain ⟨x,xm,xn⟩ := not_disjoint_iff.mp hit
  rcases onHp M hm with rfl|m <;> rcases onHp N hn with rfl|n
  · exact ne rfl
  · rw [base,pre _ n (no n xn xm)] at eq
    exact neq _ eq.symm
  · rw [base,pre _ m (no m xm xn)] at eq
    exact neq _ eq
  have diff : cut j M ≠ cut j N := fun h => ne (H.inj m n h)
  by_cases xl : x ∈ L
  · rw [pre _ m (no m xm xl),pre _ n (no n xn xl)] at eq
    exact (good x xl).2 _ (through m xm xl) _ (through n xn xl) diff
      (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq))
  have touch := H.meet xl xm xn
  by_cases d : cut j M ∈ D <;> by_cases e : cut j N ∈ D
  · exact touch (K.matchD _ d _ e diff)
  · rw [show C M = 7 by simp [C,d],pre _ n e] at eq
    exact neq _ eq.symm
  · rw [pre _ m d,show C N = 7 by simp [C,e]] at eq
    exact neq _ eq
  rw [pre _ m d,pre _ n e] at eq
  exact K.safe _ (H.member m) _ (H.member n) d e diff touch
    (Fin.ext (congrArg (fun t : Fin 13 => t.val) eq))

end EFL13M33Three.Vacancy.Flex
