module
public import EFL13.M33Three.ReciprocalTwoBatchLow332
public import EFL13.M33Three.ReciprocalTwoBatchNeonHigh
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 5500000
variable {Q R S V W D A B C : Family} {T Y : Line} {a b c x : Fin 13}

/-- Palette witness for two retained long rows and one short row. -/
def Ready332 (Y : Line) (D A B C : Family) : Prop :=
  ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C ∧
  ∃ k : Shade, k ∉ A.image g ∧ k ∉ B.image g ∧ k ∉ C.image g ∧
    ∃ x y i j, x ≠ y ∧ i ≠ j ∧ SlimAt Y D C g k x i ∧ SlimAt Y D C g k y j

/-- Palette witness for two short rows. Their chosen cells are disjoint. -/
def Ready322 (Y : Line) (D A B C : Family) : Prop :=
  ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C ∧
  ∃ k : Shade, k ∉ A.image g ∧ k ∉ B.image g ∧ k ∉ C.image g ∧
    ∃ x y i j u v r s, x ≠ y ∧ i ≠ j ∧ SlimAt Y D C g k x i ∧ SlimAt Y D C g k y j ∧
      u ≠ v ∧ r ≠ s ∧ SlimAt Y D B g k u r ∧ SlimAt Y D B g k v s ∧
      (x,i) ≠ (u,r) ∧ (y,j) ≠ (u,r) ∧ (x,i) ≠ (v,s) ∧ (y,j) ≠ (v,s)

theorem Ready332.ofSlimFree (size : A.card + B.card + C.card ≤ 8)
    (g : Line → Shade) (good : Works Y D g)
    (ra : Rain60 g A) (rb : Rain60 g B) (rc : Rain60 g C)
    (extra : SlimFree Y D C g) : Ready332 Y D A B C := by
  have bound : ((A ∪ B ∪ C).image g).card < (univ : Finset Shade).card := by
    rw [card_univ,Fintype.card_fin]
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨k,_,miss⟩ := exists_mem_notMem_of_card_lt_card bound
  simp only [image_union,mem_union,not_or] at miss
  exact ⟨g,good,ra,rb,rc,k,miss.1.1,miss.1.2,miss.2,extra k miss.2⟩

/-- Each retained triple removes two units of weight from the high row. -/
theorem longHigh332 (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (xt : x ∈ T)
    (sub : R ⊆ fan60 Q T x) (sz : 3 ≤ R.card) : HighRow (freshRow Q T x R) := by
  let G := freshRow Q T x R
  have sizes : ∀ L ∈ G, L.card = 2 ∨ L.card = 3 := by
    intro L l
    have m := (mem_filter.mp (mem_erase.mp (mem_sdiff.mp l).1).2).1
    have := q.size _ m
    have := cap _ m
    omega
  have inc : G.filter (fun L => L.card = 3) ⊆ fan60 Q T x \ R := by
    intro L l
    obtain ⟨u,z⟩ := mem_filter.mp l
    obtain ⟨m,n⟩ := mem_sdiff.mp u
    obtain ⟨ne,v⟩ := mem_erase.mp m
    obtain ⟨lq,lx⟩ := mem_filter.mp v
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr ⟨lq,z⟩,lx⟩⟩,n⟩
  have cnt := card_le_card inc
  rw [card_sdiff_of_subset sub] at cnt
  have total : G.card + degree Q x + R.card ≤ 11 := by
    have := incidence60 q.linear q.complete q.size cap x
    have m : T ∈ through Q x := mem_filter.mpr ⟨(mem_filter.mp t).1,xt⟩
    have mul := card_le_card (sub.trans (fanThrough Q T x))
    rw [card_erase_of_mem m] at mul
    unfold G
    rw [freshRow,
      card_sdiff_of_subset (sub.trans (fanThrough Q T x)),card_erase_of_mem m]
    omega
  apply (highRow_iff_weight G).mpr
  refine ⟨sizes,?_⟩
  obtain ⟨one,two⟩ := highRow_partition sizes
  have := fanCount t xt
  have := card_le_card sub
  omega

theorem shortHigh332 (q : LL.Space Q) (t : T ∈ tri Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (xt : x ∈ T) (dx : 3 ≤ degree Q x)
    (sub : V ⊆ freshRow Q T x (fan60 Q T x)) (sz : V.card = 2) :
    PureRow (freshRow Q T x (fan60 Q T x) \ V) := by
  refine ⟨fun _ l => reservePair q cap (mem_sdiff.mp l).1,?_⟩
  have := leftCount q t cap xt (Subset.refl _) (k:=6) (by have := fanCount t xt; omega)
  rw [card_sdiff_of_subset sub,sz]
  omega

private theorem closeLink332 (q : LL.Space Q) (h : Centre60 Q T a b c)
    (ra : HighRow (freshRow Q T a R))
    (rb : HighRow (freshRow Q T b S \ W))
    (rc : PureRow (freshRow Q T c (fan60 Q T c) \ V))
    {f : Line → Fin 13}
    (pf : Proper (retainedTwo Q T a b c R S ∪ V ∪ W) f)
    (lo : ∀ L ∈ retainedTwo Q T a b c R S ∪ V ∪ W, (f L).val < 9) :
    Colorable Q := by
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨_,ph,hi⟩ := joinMixedThree q.linear h.ab h.ac h.bc
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm (mem_sdiff.mp m).1).1)
    (fun _ m => (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp m).1).1)
    (fun _ l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,
      (reserveInfo q h.mem at' bt h.ab l).2.2,(reserveInfo q h.mem at' ct h.ac l).2.2⟩)
    (fun _ l => ⟨(reserveInfo q h.mem bt at' h.ab.symm (mem_sdiff.mp l).1).2.1,
      (reserveInfo q h.mem bt at' h.ab.symm (mem_sdiff.mp l).1).2.2,
      (reserveInfo q h.mem bt ct h.bc (mem_sdiff.mp l).1).2.2⟩)
    (fun _ l => ⟨(reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.1,
      (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.2,
      (reserveInfo q h.mem ct bt h.bc.symm (mem_sdiff.mp l).1).2.2⟩) ra rb rc
  exact closeLow332 pf lo ph hi

private theorem avoid332 {g : Line → Shade} {k : Shade}
    (ma : k ∉ (A.image (fun L => L \ T)).image g)
    (mb : k ∉ (B.image (fun L => L \ T)).image g)
    (mc : k ∉ (C.image (fun L => L \ T)).image g) :
    ∀ L ∈ A ∪ B ∪ C, g (L \ T) ≠ k := by
  intro L l e
  subst k
  simp only [mem_union] at l
  rcases l with (l|l)|l
  · exact ma (mem_image_of_mem _ (mem_image_of_mem _ l))
  · exact mb (mem_image_of_mem _ (mem_image_of_mem _ l))
  exact mc (mem_image_of_mem _ (mem_image_of_mem _ l))

theorem solve332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (dc : 3 ≤ degree Q c) (sub : R ⊆ fan60 Q T a) (subS : S ⊆ fan60 Q T b)
    (sr : 3 ≤ R.card) (ss : 3 ≤ S.card)
    (ready : Ready332 Tᶜ (Outside.away Q T) (R.image (fun L => L \ T))
      (S.image (fun L => L \ T)) (row60 Q T c)) : Colorable Q := by
  obtain ⟨g,good,ra,rb,rc,k,ma,mb,mc,x,y,i,j,xy,ij,hx,hy⟩ := ready
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨sv,vc,f,pf,lo⟩ := low332 q h.mem h.shape cap sub subS g good k
    (avoid332 ma mb mc) (projectedRain q h.mem at' sub g ra)
    (projectedRain q h.mem bt subS g rb) rc xy ij hx hy
  exact closeLink332 (W:=∅) q h (longHigh332 q h.mem cap at' sub sr)
    (by simpa using longHigh332 q h.mem cap bt subS ss)
    (shortHigh332 q h.mem cap ct dc sv vc) (f:=f) (by simpa using pf) (by simpa using lo)

theorem solve322 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (dc : 3 ≤ degree Q c) (sub : R ⊆ fan60 Q T a) (sr : 3 ≤ R.card)
    (ready : Ready322 Tᶜ (Outside.away Q T) (R.image (fun L => L \ T))
      (row60 Q T b) (row60 Q T c)) : Colorable Q := by
  obtain ⟨g,good,ra,rb,rc,k,ma,mb,mc,x,y,i,j,u,v,r,s,xy,ij,hx,hy,uv,rs,hu,hv,xu,yu,xv,yv⟩ := ready
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  obtain ⟨sv,vc,sw,wc,f,pf,lo⟩ := low322 q h.mem h.shape h.bc cap sub g good k
    (avoid332 ma mb mc) (projectedRain q h.mem at' sub g ra)
    rb rc xy ij hx hy uv rs hu hv xu yu xv yv
  exact closeLink332 q h (longHigh332 q h.mem cap at' sub sr)
    (Or.inl (shortHigh332 q h.mem cap bt (dc.trans h.sorted.1) sw wc))
    (shortHigh332 q h.mem cap ct dc sv vc) pf lo


private theorem wholeRow332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : T ∈ tri Q)
    (xt : x ∈ T) : Row Tᶜ (row60 Q T x) ∧ row60 Q T x ⊆ net Tᶜ (Outside.away Q T) ∧
    (row60 Q T x).card + 1 = degree Q x := by
  obtain ⟨r,d⟩ := rowLaw60 q t xt
  refine ⟨r,?_,d⟩
  intro e he
  obtain ⟨M,m,rfl⟩ := mem_image.mp he
  obtain ⟨ne,hx⟩ := mem_erase.mp m
  obtain ⟨mq,sz⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact (projected60 q cap t (M:=M)
    (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl sz⟩)).1

theorem chooseLong332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : T ∈ tri Q)
    (xt : x ∈ T) (dx : 4 ≤ degree Q x) :
    ∃ R ⊆ fan60 Q T x, R.card = 3 ∧ Row Tᶜ (R.image (fun L => L \ T)) ∧
    R.image (fun L => L \ T) ⊆ net Tᶜ (Outside.away Q T) ∧
    (R.image (fun L => L \ T)).card = 3 := by
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq
    (show 3 ≤ (fan60 Q T x).card by have := fanCount t xt; omega)
  obtain ⟨row,inc,_⟩ := wholeRow332 q cap t xt
  have sm : R.image (fun L => L \ T) ⊆ row60 Q T x := image_mono _ sub
  refine ⟨R,sub,sz,?_,sm.trans inc,(card_image_iff.mpr (projInj q t xt sub)).trans sz⟩
  exact ⟨fun _ m => row.inside _ (sm m),fun _ m => row.size _ (sm m),
    fun _ m _ n => row.apart _ (sm m) _ (sm n)⟩

theorem apply332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (db : 4 ≤ degree Q b) (dc : degree Q c = 3)
    (bank : ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
      A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
      C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = 3 → C.card = 2 →
      Ready332 Tᶜ (Outside.away Q T) A B C) : Colorable Q := by
  obtain ⟨R,sub,sr,ra,na,ca⟩ := chooseLong332 q cap h.mem
    (show a ∈ T by simp [h.shape]) (db.trans h.sorted.2)
  obtain ⟨S,subS,ss,rb,nb,cb⟩ := chooseLong332 q cap h.mem (show b ∈ T by simp [h.shape]) db
  obtain ⟨rc,nc,cc⟩ := wholeRow332 q cap h.mem (show c ∈ T by simp [h.shape])
  exact solve332 q cap h dc.ge sub subS sr.ge ss.ge (bank _ _ _ ra rb rc na nb nc ca cb (by omega))

theorem apply322 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 4 ≤ degree Q a) (db : degree Q b = 3) (dc : degree Q c = 3)
    (bank : ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
      A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
      C ⊆ net Tᶜ (Outside.away Q T) → A.card = 3 → B.card = 2 → C.card = 2 →
      Ready322 Tᶜ (Outside.away Q T) A B C) : Colorable Q := by
  obtain ⟨R,sub,sr,ra,na,ca⟩ := chooseLong332 q cap h.mem (show a ∈ T by simp [h.shape]) da
  obtain ⟨rb,nb,cb⟩ := wholeRow332 q cap h.mem (show b ∈ T by simp [h.shape])
  obtain ⟨rc,nc,cc⟩ := wholeRow332 q cap h.mem (show c ∈ T by simp [h.shape])
  exact solve322 q cap h dc.ge sub sr.ge (bank _ _ _ ra rb rc na nb nc ca (by omega) (by omega))

end EFL13M33Three.QuadNine.Walk10
