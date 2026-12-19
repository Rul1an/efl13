module
public import EFL13.M33Three.FiveExtraSpace

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L M N : Line} {j : Pt ↪ Point}

structure SparseFrame (F : Finset Line) (L : Line) (j : Pt ↪ Point) : Prop extends Sparse F L where
  outside : ∀ i, j i ∉ L

theorem SparseFrame.back (H : SparseFrame F L j) (M : Line) : (cut j M).map j = M \ L := by
  have full : (univ : Block).map j = ext L :=
    eq_of_subset_of_card_le (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,H.outside i⟩)
      (by rw [H.eight,card_map,card_univ,Fintype.card_fin])
  ext x
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := mem_map.mp h
    exact mem_sdiff.mpr ⟨(mem_cut ..).mp m,H.outside i⟩
  · intro h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    obtain ⟨i,_,rfl⟩ := mem_map.mp (show x ∈ (univ : Block).map j by
      rw [full]; exact mem_sdiff.mpr ⟨mem_univ _,n⟩)
    exact mem_map.mpr ⟨i,(mem_cut ..).mpr m,rfl⟩

theorem SparseFrame.size (H : SparseFrame F L j) (M : Line) : (cut j M).card = (M \ L).card := by
  rw [← H.back,card_map]

theorem SparseFrame.proj (H : SparseFrame F L j) :
    projected j F = (core F L).image (cut j) := by
  ext b
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_filter.mp h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp m
    rw [H.size] at n
    have ne : M ≠ L := by rintro rfl;simp at n
    have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,.inr n⟩
    exact mem_image.mpr ⟨M,mem_union.mpr ((hp_cases hp).resolve_left ne),rfl⟩
  · intro h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,(H.coreInfo hm).1,rfl⟩,by
      rw [H.size]
      exact two_sdiff H.g hm⟩

theorem SparseFrame.inj (H : SparseFrame F L j) : Set.InjOn (cut j) (core F L) := by
  intro M hm N hn e
  have large := two_sdiff H.g hm
  have eq : M \ L = N \ L := by rw [← H.back,← H.back,e]
  by_contra ne
  have sub : M \ L ⊆ M ∩ N := by
    intro x h
    exact mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp (eq ▸ h : x ∈ N \ L)).1⟩
  have le := (card_le_card sub).trans (H.g.linear _ (H.coreInfo hm).1 _ (H.coreInfo hn).1 ne)
  omega

theorem SparseFrame.limit (H : SparseFrame F L j) (b) (h : b ∈ projected j F) : b.card ≤ 3 := by
  rw [H.proj] at h
  obtain ⟨M,hm,rfl⟩ := mem_image.mp h
  rw [H.size]
  exact (card_le_card sdiff_subset).trans (H.cap M (H.coreInfo hm).1 (H.coreInfo hm).2)

theorem SparseFrame.triples (H : SparseFrame F L j) :
    trip (projected j F) = (outer F L).image (cut j) := by
  unfold trip
  rw [H.proj]
  ext b
  constructor
  · intro h
    obtain ⟨m,n⟩ := mem_filter.mp h
    obtain ⟨M,hm,rfl⟩ := mem_image.mp m
    rw [H.size] at n
    rcases mem_union.mp hm with anc|out
    · have := (H.anc anc).2.2
      omega
    rw [out_sdiff out] at n
    exact mem_image.mpr ⟨M,mem_filter.mpr ⟨out,n⟩,rfl⟩
  · intro h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨out,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image.mpr ⟨M,mem_union_right _ out,rfl⟩,by
      rw [H.size,out_sdiff out,n]⟩

theorem SparseFrame.tripCount (H : SparseFrame F L j) :
    (trip (projected j F)).card = (outer F L).card := by
  rw [H.triples]
  exact card_image_of_injOn (fun _ m _ n => H.inj (mem_union_right _ (mem_filter.mp m).1)
    (mem_union_right _ (mem_filter.mp n).1))

theorem SparseFrame.meet (H : SparseFrame F L j) {x : Point} (off : x ∉ L) (m : x ∈ M) (n : x ∈ N) :
    ¬ Disjoint (cut j M) (cut j N) := by
  have h : x ∈ (cut j M).map j := by rw [H.back];exact mem_sdiff.mpr ⟨m,off⟩
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  exact not_disjoint_iff.mpr ⟨i,hi,(mem_cut ..).mpr n⟩

theorem SparseFrame.member (H : SparseFrame F L j) (m : M ∈ core F L) : cut j M ∈ projected j F := by
  rw [H.proj]
  exact mem_image_of_mem _ m

theorem SparseFrame.legal (H : SparseFrame F L j) (a : Fin 5 ≃ ↥L) :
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

theorem SparseFrame.palette (H : SparseFrame F L j) (table : CoversRows (projected j F)) :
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


theorem Sparse.palette (S : Sparse F L) (tables : Tables) (few : (outer F L).card ≤ 7)
    (bad : ∃ M ∈ outer F L, ∃ N ∈ outer F L, M ≠ N ∧ ¬ Disjoint M N) :
    ∃ U C, Seven F L U C := by
  classical
  · obtain ⟨M,m,N,n,ne,hit⟩ := bad
    obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
      (fun X h u => (S.cap X h u).trans (by decide))
    let k := q.symm.toEmbedding.trans j
    have eq : projected k F = sys r.2 := (reindex q j F).trans canon
    have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
    apply H.palette
    rw [eq]
    apply tables r mem
    rw [← eq]
    refine ⟨H.limit, H.tripCount.le.trans few, ?_⟩
    rw [H.triples]
    obtain ⟨x,mx,nx⟩ := not_disjoint_iff.mp hit
    exact ⟨_,mem_image_of_mem _ m,_,mem_image_of_mem _ n,
      fun e => ne (H.inj (mem_union_right _ (mem_filter.mp m).1)
        (mem_union_right _ (mem_filter.mp n).1) e),
      H.meet (disjoint_left.mp (mem_filter.mp (mem_filter.mp m).1).2 mx) mx nx⟩


end EFL13M33Three.Vacancy
