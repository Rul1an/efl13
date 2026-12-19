module
public import EFL13.Rank5Local.K8Small
@[expose] public section

namespace EFLK8Rows
open Finset LL EFLK8Star
variable {F : Finset Line} {L B C M : Line} {a b x : P}

def edges (L : Line) := (univ \ L).powersetCard 2

def row (F : Finset Line) (L : Line) (a : P) :=
  (edges L).filter (fun B => insert a B ∈ F)

private theorem extPt (h : B ∈ edges L) (hx : x ∈ B) : x ∉ L :=
  (mem_sdiff.mp ((mem_powersetCard.mp h).1 hx)).2

private theorem edgeSize (h : B ∈ edges L) : B.card = 2 := (mem_powersetCard.mp h).2

private theorem uniqueLift (g : Space F) (e : B ∈ edges L) (hm : M ∈ F)
    {N : Line} (hn : N ∈ F) (bm : B ⊆ M) (bn : B ⊆ N) : M = N := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (edgeSize e)
  have hx : x ∈ B := by simp [eq]
  have hy : y ∈ B := by simp [eq]
  exact g.eq hm hn ne (bm hx) (bm hy) (bn hx) (bn hy)

/-- Two edges in one anchor row cannot touch. Distinct anchor rows cannot reuse an edge. -/
theorem matching (g : Space F) (ha : a ∈ L) (hb : B ∈ row F L a)
    (hc : C ∈ row F L a) (ne : B ≠ C) : Disjoint B C := by
  apply disjoint_left.mpr
  intro x xb xc
  obtain ⟨be,bf⟩ := mem_filter.mp hb
  obtain ⟨ce,cf⟩ := mem_filter.mp hc
  have eq := g.eq bf cf (show a ≠ x from fun e => extPt be xb (e ▸ ha))
    (mem_insert_self _ _) (mem_insert_of_mem xb) (mem_insert_self _ _) (mem_insert_of_mem xc)
  apply ne
  have ba : a ∉ B := fun h => extPt be h ha
  have ca : a ∉ C := fun h => extPt ce h ha
  simpa [ba,ca] using congrArg (fun S : Line => S.erase a) eq

set_option linter.unusedVariables false in
theorem separate (g : Space F) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
    Disjoint (row F L a) (row F L b) := by
  apply disjoint_left.mpr
  intro B ba bb
  obtain ⟨be,bf⟩ := mem_filter.mp ba
  have eq := uniqueLift g be bf (mem_filter.mp bb).2 (subset_insert _ _) (subset_insert _ _)
  have mem : a ∈ insert b B := eq ▸ mem_insert_self _ _
  exact extPt be ((mem_insert.mp mem).resolve_left ne) ha

private theorem ancForm (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L)
    (hm : M ∈ Anc F L) : ∃ a ∈ L, ∃ B ∈ row F L a, M = insert a B := by
  obtain ⟨a,am,al⟩ := not_disjoint_iff.mp (mem_filter.mp hm).2.2.1
  let B := M \ L
  have edge : B ∈ edges L := mem_powersetCard.mpr
    ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,pairs M (mem_union_left _ hm)⟩
  have eq : M = insert a B := by
    ext x
    constructor
    · intro xm
      by_cases xl : x ∈ L
      · exact mem_insert.mpr (.inl (card_le_one.mp (meet_le g hl (mem_filter.mp hm).1 (mem_filter.mp hm).2.1) x (mem_inter.mpr ⟨xm,xl⟩) a (mem_inter.mpr ⟨am,al⟩)))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨xm,xl⟩)
    · intro h
      rcases mem_insert.mp h with rfl | xb
      · exact am
      · exact (mem_sdiff.mp xb).1
  exact ⟨a,al,B,mem_filter.mpr ⟨edge,eq ▸ (mem_filter.mp hm).1⟩,eq⟩

private theorem outsideIff (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L)
    (be : B ∈ edges L) : B ∈ F ↔ ∀ a ∈ L, B ∉ row F L a := by
  constructor
  · intro bf a ah br
    have eq := uniqueLift g be bf (mem_filter.mp br).2 (Subset.rfl) (subset_insert _ _)
    exact extPt be (eq.symm ▸ mem_insert_self _ _) ah
  · intro empty
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (edgeSize be)
    have xb : x ∈ B := by simp [eq]
    have yb : y ∈ B := by simp [eq]
    obtain ⟨M,hm,xm,ym⟩ := g.complete x y ne
    have sub : B ⊆ M \ L := by
      rw [eq]
      exact insert_subset (mem_sdiff.mpr ⟨xm,extPt be xb⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ym,extPt be yb⟩))
    have big := card_le_card sub
    rw [edgeSize be] at big
    have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,.inr big⟩
    rcases hp_cases hp with rfl | an | ou
    · exact (extPt be xb xm).elim
    · obtain ⟨a,al,C,cr,mc⟩ := ancForm g hl pairs an
      have bc : B = C := by
        apply eq_of_subset_of_card_le
        · intro z zb
          have zm := (mem_sdiff.mp (sub zb)).1
          rw [mc] at zm
          exact (mem_insert.mp zm).resolve_left (fun e => extPt be zb (e.symm ▸ al))
        · rw [edgeSize be,edgeSize (mem_filter.mp cr).1]
      exact (empty a al (bc.symm ▸ cr)).elim
    · have eqM := eq_of_subset_of_card_le sub (le_of_eq ((pairs M (mem_union_right _ ou)).trans (edgeSize be).symm))
      rw [out_sdiff ou] at eqM
      exact eqM.symm ▸ hm

private theorem crossIff (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L)
    (ah : a ∈ L) (xl : x ∉ L) :
    ({a,x} : Line) ∈ F ↔ ∀ B ∈ row F L a, x ∉ B := by
  constructor
  · intro cf B br xb
    obtain ⟨be,bf⟩ := mem_filter.mp br
    have eq := g.eq cf bf (show a ≠ x from fun e => xl (e ▸ ah))
      (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      (mem_insert_self _ _) (mem_insert_of_mem xb)
    have sizes := congrArg Finset.card eq
    rw [card_pair (show a ≠ x from fun e => xl (e ▸ ah)),card_insert_of_notMem (fun h => extPt be h ah),edgeSize be] at sizes
    omega
  · intro empty
    rcases pair_or_anc g hl ah xl with cp | ⟨N,hn,an,xn⟩
    · exact cp
    obtain ⟨b,bl,B,br,eq⟩ := ancForm g hl pairs hn
    rw [eq] at an xn
    have ab := (mem_insert.mp an).resolve_right (fun ab => extPt (mem_filter.mp br).1 ab ah)
    subst b
    exact (empty B br ((mem_insert.mp xn).resolve_left (fun e => xl (e.symm ▸ ah)))).elim

/-- All four kinds of lines are determined by the anchor and its matching rows. -/
def presentation (L : Line) (R : P → Finset Line) (M : Line) : Prop :=
  M = L ∨ (∃ a ∈ L, ∃ B ∈ R a, M = insert a B) ∨
    (M ∈ edges L ∧ ∀ a ∈ L, M ∉ R a) ∨
    ∃ a ∈ L, ∃ x ∉ L, M = {a,x} ∧ ∀ B ∈ R a, x ∉ B

theorem reconstruct (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L) :
    M ∈ F ↔ presentation L (row F L) M := by
  constructor
  · intro hm
    by_cases hp : M ∈ Hp F L
    · rcases hp_cases hp with eq | an | ou
      · exact .inl eq
      · exact .inr (.inl (ancForm g hl pairs an))
      · have be : M ∈ edges L := mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
             ⟨mem_univ _,disjoint_left.mp (mem_filter.mp ou).2 hx⟩,
             out_sdiff ou ▸ pairs M (mem_union_right _ ou)⟩
        exact .inr (.inr (.inl ⟨be,(outsideIff g hl pairs be).mp hm⟩))
    · obtain ⟨ah,xl,eq,_⟩ := cross_of_not_hp g hl hm hp
      exact .inr (.inr (.inr ⟨_,ah,_,xl,eq,(crossIff g hl pairs ah xl).mp (eq ▸ hm)⟩))
  · rintro (rfl | ⟨a,_,B,br,rfl⟩ | ⟨be,empty⟩ | ⟨a,ah,x,xl,rfl,empty⟩)
    · exact hl
    · exact (mem_filter.mp br).2
    · exact (outsideIff g hl pairs be).mpr empty
    · exact (crossIff g hl pairs ah xl).mpr empty

private theorem lift_in (ah : a ∈ L) (hb : B ∈ row F L a) : insert a B ∈ Anc F L := by
  obtain ⟨be,bf⟩ := mem_filter.mp hb
  have diff : insert a B \ L = B := by
    ext x
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl | xb,xl⟩
      · exact (xl ah).elim
      · exact xb
    · intro xb
      exact ⟨.inr xb,extPt be xb⟩
  have ne : insert a B ≠ L := by
    intro eq
    rw [eq,sdiff_self] at diff
    have := edgeSize be
    simp [← diff] at this
  have an : insert a B ∈ Anc F L := mem_filter.mpr ⟨bf,ne,
    not_disjoint_iff.mpr ⟨a,mem_insert_self _ _,ah⟩,by rw [diff,edgeSize be]⟩
  exact an

theorem row_card (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L)
    (ah : a ∈ L) : (row F L a).card = r F L a := by
  have eq : (row F L a).image (insert a) = thru (Anc F L) a := by
    ext M
    constructor
    · intro h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      exact mem_thru.mpr ⟨lift_in ah hb,mem_insert_self _ _⟩
    · intro h
      obtain ⟨an,am⟩ := mem_thru.mp h
      obtain ⟨b,bl,B,br,me⟩ := ancForm g hl pairs an
      rw [me] at am
      have ab := (mem_insert.mp am).resolve_right (fun h => extPt (mem_filter.mp br).1 h ah)
      subst b
      exact mem_image.mpr ⟨B,br,me.symm⟩
  have inj : (↑(row F L a) : Set Line).InjOn (insert a) := by
    intro B hb C hc same
    have ba : a ∉ B := fun h => extPt (mem_filter.mp hb).1 h ah
    have ca : a ∉ C := fun h => extPt (mem_filter.mp hc).1 h ah
    simpa [ba,ca] using congrArg (fun S : Line => S.erase a) same
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)

theorem row_empty (g : Space F) (hl : L ∈ F) (pairs : pairSystem F L)
    (ah : a ∈ L) : row F L a = ∅ ↔ r F L a = 0 := by
  rw [← row_card g hl pairs ah,card_eq_zero]

theorem determined {G : Finset Line} (g : Space F) (h : Space G) (hf : L ∈ F) (hg : L ∈ G)
    (pf : pairSystem F L) (pg : pairSystem G L)
    (same : ∀ a ∈ L, row F L a = row G L a) : F = G := by
  ext M
  rw [reconstruct g hf pf,reconstruct h hg pg]
  have move (R S : P → Finset Line) (eq : ∀ a ∈ L, R a = S a) :
      presentation L R M → presentation L S M := by
    rintro (e | ⟨a,al,B,br,e⟩ | ⟨be,free⟩ | ⟨a,al,x,xl,e,free⟩)
    · exact .inl e
    · exact .inr (.inl ⟨a,al,B,(eq a al) ▸ br,e⟩)
    · exact .inr (.inr (.inl ⟨be,fun a al => (eq a al) ▸ free a al⟩))
    · exact .inr (.inr (.inr ⟨a,al,x,xl,e,(eq a al) ▸ free⟩))
  exact ⟨move _ _ same,move _ _ (fun a al => (same a al).symm)⟩

end EFLK8Rows
