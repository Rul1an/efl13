module
public import EFL13.M33Three.LeafReserveStrong
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

structure Loose (G : ι → ι → Prop) (F : ι → Finset C) (T : Finset C)
    (B : ι → ι → Option C) (W : ι → Finset C) : Prop where
  symm : ∀ a b, B a b = B b a
  edge : ∀ a b, B a b ≠ none → G a b
  free : ∀ a b i, B a b = some i → i ∉ F a ∧ i ∉ W a
  proper : ∀ a b d i, B a b = some i → B a d = some i → b = d
  pay : ∀ a, 5 ≤ 2 * (F a).card + (assigned B a).card + (W a).card
  gap : ∀ a b d, G a b → G a d → B a b = none → B a d = none →
    2 * (F a).card + (assigned B a).card ≤ 5 → 2 * (F b).card + (assigned B b).card ≤ 5 → 2 * (F d).card + (assigned B d).card ≤ 5 → b = d
  cross : ∀ a b, G a b → B a b = none → W a = ∅
  openC : ∀ a i, i ∈ W a → i ∈ T ∧ i ∉ F a
  twice : ∀ i, (univ.filter fun a => i ∈ W a).card ≤ 2

def Fits (G : ι → ι → Prop) (F : ι → Finset C) (T : Finset C) :=
  ∃ B W, Loose G F T B W

theorem Plan.relax (s : Plan G F T B W) : Loose G F T B W :=
  ⟨s.symm,s.edge,s.free,s.proper,s.pay,fun a b d x y m n _ _ _ => s.gap a b d x y m n,
    s.cross,s.openC,s.twice⟩

theorem Loose.point (s : Loose G F T B W) (u : tags v B U i) (m : p ∈ U) :
    ∃ a b, v a = p ∧ U = {v a,v b} ∧ B a b = some i := by
  obtain ⟨x,y,rfl,e⟩ := u
  rcases mem_insert.mp m with rfl|u
  · exact ⟨x,y,rfl,rfl,e⟩
  exact ⟨y,x,(mem_singleton.mp u).symm,pair_comm _ _,(s.symm _ _).trans e⟩

theorem Loose.sub (s : Loose (links Q v) F T B W) : edges v B ⊆ pairs Q := by
  intro U m
  obtain ⟨i,a,b,rfl,e⟩ := memEdges.mp m
  exact s.edge a b (by simp [e])

theorem Loose.paint (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Loose (links Q v) (bans Q c v) T B W) :
    ∃ f : Line → C, Valid (tri Q ∪ edges v B) f ∧ (∀ U ∈ tri Q, f U = c U) ∧
      ∀ U ∈ edges v B, tags v B U (f U) := by
  have old : Valid (tri Q) c := by
    intro x U u V r h
    obtain ⟨m,a⟩ := mem_filter.mp u
    obtain ⟨n,b⟩ := mem_filter.mp r
    exact by_contra (fun ne => ok U m V n ne ⟨x,mem_inter.mpr ⟨a,b⟩⟩ h)
  have dis : Disjoint (tri Q) (edges v B) := by
    apply disjoint_left.mpr
    intro U u r
    have := (mem_filter.mp (s.sub r)).2
    have := (mem_filter.mp u).2
    omega
  have has (U) (u : U ∈ edges v B) := memEdges.mp u
  choose! g hg using has
  let f := fun U => if U ∈ edges v B then g U else c U
  have keep (U) (t : U ∈ tri Q) : f U = c U :=
    ite_eq_right (fun k => disjoint_left.mp dis t k)
  have pick (U) (m : U ∈ edges v B) : tags v B U (f U) := by simpa [f,m] using hg U m
  have neq (U V) (x) (u : U ∈ edges v B) (r : V ∈ tri Q) (i : x ∈ U) (j : x ∈ V) :
      f U ≠ f V := by
    obtain ⟨a,b,rfl,_,e⟩ := s.point (pick U u) i
    intro bad
    exact (s.free a b _ e).1 (mem_image.mpr
      ⟨V,mem_filter.mpr ⟨r,j⟩,(keep _ r).symm.trans bad.symm⟩)
  refine ⟨f,?_,keep,pick⟩
  intro x U hu V hv e
  obtain ⟨m,i⟩ := mem_filter.mp hu
  obtain ⟨n,j⟩ := mem_filter.mp hv
  rcases mem_union.mp m with u|u <;> rcases mem_union.mp n with r|r
  · rw [keep U u,keep V r] at e
    exact old x (mem_filter.mpr ⟨u,i⟩) (mem_filter.mpr ⟨r,j⟩) e
  · exact (neq V U x r u j i e.symm).elim
  · exact (neq U V x u r i j e).elim
  obtain ⟨a,b,ax,h,ab⟩ := s.point (pick U u) i
  obtain ⟨d,k,dx,g,dk⟩ := s.point (pick V r) j
  have ad := inj (ax.trans dx.symm)
  subst d
  rw [← e] at dk
  rw [h,g,s.proper a b k _ ab dk]

theorem Loose.small (lin : Linear Q) (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Loose (links Q v) (bans Q c v) T B W) (a : ι) :
    d (pairs Q \ edges v B) (v a) ≤ 7 + (req v W (v a)).card := by
  have bound := countPairs lin s.sub (v a)
  have pay := s.pay a
  rw [banSize ok] at pay
  have lower := Duo.lower (H:=edges v B) (v a) ((assigned B a).image v) (by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩)
  rw [card_image_of_injective _ inj] at lower
  rw [onReq inj]
  omega

theorem Loose.tight (lin : Linear Q) (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Loose (links Q v) (bans Q c v) T B W) (a : ι)
    (h : 7 ≤ d (pairs Q \ edges v B) (v a)) :
    2 * (bans Q c v a).card + (assigned B a).card ≤ 5 := by
  have bound := countPairs lin s.sub (v a)
  have lower := Duo.lower (H:=edges v B) (v a) ((assigned B a).image v) (by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩)
  rw [card_image_of_injective _ inj] at lower
  rw [banSize ok]
  omega

theorem Loose.inside (lin : Linear Q) (inj : Function.Injective v) (ok : Paint (tri Q) c)
    (s : Loose (links Q v) (bans Q c v) T B W) :
    ∀ p ∈ lows v, ∀ q ∈ lows v, ∀ r ∈ lows v, ({p,q} : Line) ∈ pairs Q \ edges v B →
      ({p,r} : Line) ∈ pairs Q \ edges v B → 
      7 ≤ d (pairs Q \ edges v B) p → 7 ≤ d (pairs Q \ edges v B) q → 7 ≤ d (pairs Q \ edges v B) r → q = r := by
  intro p h q j r k m n
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨b,_,rfl⟩ := mem_image.mp j
  obtain ⟨d,_,rfl⟩ := mem_image.mp k
  obtain ⟨x,g⟩ := gapEdge m
  obtain ⟨y,e⟩ := gapEdge n
  intro f j k
  exact congrArg v (s.gap a b d x y g e (s.tight lin inj ok a f) (s.tight lin inj ok b j) (s.tight lin inj ok d k))

theorem Loose.solve (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (inj : Function.Injective v) (outer : ∀ p ∉ lows v, 3 ≤ degree Q p)
    (ok : Paint (tri Q) c) (light : ∀ i ∈ T, (zoneOf Q c i).card ≤ 6)
    (s : Loose (links Q v) (bans Q c v) T B W) : Colorable Q := by
  let M := edges v B
  let R := pairs Q \ M
  obtain ⟨f,valid,keep,tag⟩ := s.paint inj ok
  have pair : Pairs R := fun U m => (mem_filter.mp (mem_sdiff.mp m).1).2
  have dis : Disjoint (tri Q ∪ M) R := by
    apply disjoint_left.mpr
    intro U u r
    have := (mem_filter.mp ((mem_union.mp u).resolve_right (mem_sdiff.mp r).2)).2
    have := pair U r
    omega
  have out (p) (m : p ∉ lows v) : d R p ≤ 6 := Duo.otherCap lin s.sub (outer p m)
  have pay (p) : d R p ≤ 7 + (req v W p).card := by
    by_cases h : p ∈ lows v
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact s.small lin inj ok a
    have := out p h
    omega
  have openC (p i) (m : i ∈ req v W p) :
      p ∈ lows v ∧ neighbours R p ⊆ (lows v)ᶜ ∧ i ∉ used (tri Q ∪ M) f p := by
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ m
    refine ⟨mem_image_of_mem _ (mem_univ _),?_,?_⟩
    · intro q e
      apply mem_compl.mpr
      intro ql
      obtain ⟨b,_,rfl⟩ := mem_image.mp ql
      obtain ⟨g,n⟩ := gapEdge (near.mp e)
      rw [s.cross a b g n] at u
      exact notMem_empty _ u
    intro h
    obtain ⟨U,t,rfl⟩ := mem_image.mp h
    obtain ⟨w,x⟩ := mem_filter.mp t
    rcases mem_union.mp w with l|l
    · exact (s.openC a _ u).2 (mem_image.mpr ⟨U,mem_filter.mpr ⟨l,x⟩,(keep _ l).symm⟩)
    obtain ⟨d,b,e,_,k⟩ := s.point (tag U l) x
    have eq := inj e
    subst d
    exact (s.free a b _ k).2 u
  have small (p i) (m : i ∈ req v W p) :
      ((lows v)ᶜ.filter fun q => i ∈ used (tri Q ∪ M) f q).card ≤ 6 := by
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ m
    apply le_trans _ (light i (s.openC a i u).1)
    apply card_le_card
    intro q r
    obtain ⟨ql,w⟩ := mem_filter.mp r
    obtain ⟨U,t,rfl⟩ := mem_image.mp w
    obtain ⟨j,x⟩ := mem_filter.mp t
    rcases mem_union.mp j with l|l
    · exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨l,(keep _ l).symm⟩,x⟩
    obtain ⟨d,_,rfl,_⟩ := s.point (tag U l) x
    exact (mem_compl.mp ql (mem_image_of_mem _ (mem_univ _))).elim
  have twice (i) : (univ.filter fun p => i ∈ req v W p).card ≤ 2 := by
    apply le_trans _ ((card_image_le (f:=v)).trans (s.twice i))
    apply card_le_card
    intro p m
    obtain ⟨a,rfl,u⟩ := outsideReq _ _ (mem_filter.mp m).2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,u⟩)
  obtain ⟨b,hb,_⟩ := Reserve.extendStrong valid dis pair pay out (s.inside lin inj ok) openC small twice
  have sub : Q ⊆ (tri Q ∪ M) ∪ R := by
    intro U m
    by_cases pa : U.card = 2
    · by_cases insideU : U ∈ M
      · exact mem_union_left _ (mem_union_right _ insideU)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,pa⟩,insideU⟩)
    have := sz U m
    have := cap U m
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,by omega⟩))
  refine ⟨fun U => b U.val,?_⟩
  rintro X Y ne ⟨p,hp,hq⟩ h
  exact ne (Subtype.ext (hb p (mem_filter.mpr ⟨sub X.property,hp⟩)
    (mem_filter.mpr ⟨sub Y.property,hq⟩) h))

end Table
end EFL13M33Three.Outside.Regular.Leaf
