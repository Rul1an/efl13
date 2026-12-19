module
public import EFL13.M33Three.FiveVacancyProjection

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8 EFL13Completion
abbrev Blocks := EFLOuter8.System

/-- Only the pair rows enter this finite problem. Empty rows and singleton
rows impose no constraints on the colouring. -/
structure Legal (B : Blocks) (R : Fin 5 → Blocks) : Prop where
  eligible : ∀ i, ∀ b ∈ R i, b ∈ B ∧ b.card = 2
  matching : ∀ i, ∀ b ∈ R i, ∀ d ∈ R i, b ≠ d → Disjoint b d
  unique : ∀ i k, ∀ b ∈ R i, b ∈ R k → i = k

structure Bank (B : Blocks) (R : Fin 5 → Blocks) (u : Block) (f : Block → Shade) : Prop where
  reserve : u ∈ trip B
  proper : ∀ b ∈ B, ∀ d ∈ B, b ≠ u → d ≠ u → b ≠ d → ¬ Disjoint b d → f b ≠ f d
  rainbow : ∀ i, ∀ b ∈ R i, ∀ d ∈ R i, b ≠ d → f b ≠ f d
  hits : ∀ c, ∃ b ∈ B, b ≠ u ∧ f b = c ∧ ¬ Disjoint b u

def CoversRows (B : Blocks) : Prop :=
  ∀ R, Legal B R → ∃ u f, Bank B R u f

variable {F : Finset Line} {L M N : Line} {j : Pt ↪ Point}
def rows (F : Finset Line) (j : Pt ↪ Point) (a : Fin 5 ≃ ↥L) (i : Fin 5) :=
  part j F L (a i).val

theorem Frame.member (H : Frame F L j) (m : M ∈ core F L) : cut j M ∈ projected j F := by
  rw [H.proj]
  exact mem_image_of_mem _ m

theorem Frame.legal (H : Frame F L j) (a : Fin 5 ≃ ↥L) :
    Legal (projected j F) (rows F j a) := by
  constructor
  · intro i b h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    have anc := (mem_thru.mp m).1
    exact ⟨H.member (mem_union_left _ anc),(H.size M).trans (H.anc anc).2.2⟩
  · intro i b h d k ne
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨N,n,rfl⟩ := mem_image.mp k
    obtain ⟨am,ma⟩ := mem_thru.mp m
    obtain ⟨an,na⟩ := mem_thru.mp n
    apply disjoint_left.mpr
    intro x xm xn
    have off : (a i).val ≠ j x := fun e => H.outside x (e ▸ (a i).property)
    exact ne (congrArg (cut j) (H.g.eq (mem_filter.mp am).1 (mem_filter.mp an).1 off ma
      ((mem_cut ..).mp xm) na ((mem_cut ..).mp xn)))
  · intro i k b h q
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨N,n,eq⟩ := mem_image.mp q
    obtain ⟨am,ma⟩ := mem_thru.mp m
    obtain ⟨an,na⟩ := mem_thru.mp n
    have same := H.inj (mem_union_left _ an) (mem_union_left _ am) eq
    subst N
    exact a.injective (Subtype.ext (card_le_one.mp (H.anc am).2.1.le _
      (mem_inter.mpr ⟨ma,(a i).property⟩) _ (mem_inter.mpr ⟨na,(a k).property⟩)))

theorem Frame.palette (H : Frame F L j) (table : CoversRows (projected j F)) :
    ∃ U C, Seven F L U C := by
  classical
  let a := (L.equivFinOfCardEq H.five).symm
  obtain ⟨u,f,K⟩ := table _ (H.legal a)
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
  refine ⟨U,C,⟨?_,fun M _ => small M⟩,hu,cl,cu,?_,?_⟩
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

end EFL13M33Three.Vacancy
