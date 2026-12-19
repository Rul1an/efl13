module
public import EFL13.M33Three.ReciprocalTwoBatchLink332
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
variable {Q A B C : Family} {T Y : Line} {a b c : Fin 13} {need : ℕ}

/-- Only the number of distinct colours outside k matters in the first row. -/
def ReadyWide332 (need : ℕ) (Y : Line) (D A B C : Family) : Prop :=
  ∃ g, Works Y D g ∧ Rain60 g B ∧ Rain60 g C ∧
  ∃ k : Shade, k ∉ B.image g ∧ k ∉ C.image g ∧ need ≤ ((A.image g).erase k).card ∧
    ∃ x y i j, x ≠ y ∧ i ≠ j ∧ SlimAt Y D C g k x i ∧ SlimAt Y D C g k y j

/-- Select physical triples in the fan, one per retained colour. -/
theorem pickWide332 (g : Line → Shade) (k : Shade)
    (enough : need ≤ (((row60 Q T a).image g).erase k).card) :
    ∃ R ⊆ fan60 Q T a, R.card = need ∧
      Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line) ∧
      ∀ L ∈ R, g (L \ T) ≠ k := by
  obtain ⟨U,subU,sz⟩ := exists_subset_card_eq enough
  let f (L : Line) := g (L \ T)
  have onto : Set.SurjOn f (↑(fan60 Q T a) : Set Line) (↑U : Set Shade) := by
    intro i hi
    obtain ⟨M,m,rfl⟩ := mem_image.mp (mem_erase.mp (subU hi)).2
    obtain ⟨L,l,rfl⟩ := mem_image.mp m
    exact ⟨L,l,rfl⟩
  obtain ⟨R,sub,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  have count : R.card = need := by rw [← card_image_iff.mpr inj,eq,sz]
  refine ⟨R,fun _ m => sub m,count,inj,?_⟩
  intro L l
  have m : f L ∈ U := eq ▸ mem_image_of_mem f l
  exact (mem_erase.mp (subU m)).1

/-- The non-retained row at a may contain four triples. The two other
    high rows consist of pairs, so joinThree suffices. -/
theorem solveWide332 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : 7 ≤ degree Q a + need) (db : 4 ≤ degree Q b) (dc : 3 ≤ degree Q c)
    (ready : ReadyWide332 need Tᶜ (Outside.away Q T)
      (row60 Q T a) (row60 Q T b) (row60 Q T c)) : Colorable Q := by
  obtain ⟨g,good,rb,rc,k,mb,mc,enough,x,y,i,j,xy,ij,hx,hy⟩ := ready
  obtain ⟨R,sub,sz,ra,ma⟩ := pickWide332 g k enough
  have at' : a ∈ T := by simp [h.shape]
  have bt : b ∈ T := by simp [h.shape]
  have ct : c ∈ T := by simp [h.shape]
  have avoid : ∀ L ∈ R ∪ fan60 Q T b ∪ fan60 Q T c, g (L \ T) ≠ k := by
    intro L l
    simp only [mem_union] at l
    rcases l with (l|l)|l
    · exact ma L l
    · exact fun e => mb (mem_image.mpr ⟨_,mem_image_of_mem _ l,e⟩)
    exact fun e => mc (mem_image.mpr ⟨_,mem_image_of_mem _ l,e⟩)
  obtain ⟨sv,vc,f,pf,lo⟩ := low332 q h.mem h.shape cap sub (Subset.refl _) g good k avoid
    ra (projectedRain q h.mem bt (Subset.refl _) g rb) rc xy ij hx hy
  have sa := reserveBound q h.mem cap at' sub (by rw [sz]; exact da)
  have sb := fullReserveBound q h.mem cap bt db
  have sc := shortHigh332 q h.mem cap ct dc sv vc
  obtain ⟨u,ph,hi⟩ := joinThree q.linear h.ab h.ac h.bc
    (fun _ m => (reserveInfo q h.mem at' bt h.ab m).1)
    (fun _ m => (reserveInfo q h.mem bt at' h.ab.symm m).1)
    (fun _ m => (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp m).1).1)
    (fun L l => ⟨(reserveInfo q h.mem at' bt h.ab l).2.1,
      (reserveInfo q h.mem at' bt h.ab l).2.2,(reserveInfo q h.mem at' ct h.ac l).2.2,
      cap L (reserveInfo q h.mem at' bt h.ab l).1⟩)
    (fun _ l => ⟨(reserveInfo q h.mem bt at' h.ab.symm l).2.1,
      (reserveInfo q h.mem bt at' h.ab.symm l).2.2,
      (reserveInfo q h.mem bt ct h.bc l).2.2,reservePair q cap l⟩)
    (fun L l => ⟨(reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.1,
      (reserveInfo q h.mem ct at' h.ac.symm (mem_sdiff.mp l).1).2.2,
      (reserveInfo q h.mem ct bt h.bc.symm (mem_sdiff.mp l).1).2.2,sc.1 L l⟩)
    sa sb sc.2
  exact closeLow332 (Q:=Q) (T:=T) (a:=a) (b:=b) (c:=c) (R:=R) (S:=fan60 Q T b)
    (V:={{c,x},{c,y}}) (W:=∅) (f:=f) (h:=u)
    (by simpa using pf) (by simpa using lo) (by simpa using ph) (by simpa using hi)

theorem solve663 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 6) (db : degree Q b = 6) (dc : degree Q c = 3)
    (ready : ReadyWide332 1 Tᶜ (Outside.away Q T)
      (row60 Q T a) (row60 Q T b) (row60 Q T c)) : Colorable Q :=
  solveWide332 q cap h (by omega) (by omega) dc.ge ready

theorem solve553 (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = 5) (db : degree Q b = 5) (dc : degree Q c = 3)
    (ready : ReadyWide332 2 Tᶜ (Outside.away Q T)
      (row60 Q T a) (row60 Q T b) (row60 Q T c)) : Colorable Q :=
  solveWide332 q cap h (by omega) (by omega) dc.ge ready

/-- Lift an abstract bank for two equal long matchings and one matching of two.
    Parameter r is the long row size, not the degree of the centre points. -/
theorem applyWide332 {r : ℕ} (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (h : Centre60 Q T a b c) (da : degree Q a = r + 1) (db : degree Q b = r + 1)
    (dc : degree Q c = 3) (big : 3 ≤ r)
    (bank : ∀ A B C : Family, Row Tᶜ A → Row Tᶜ B → Row Tᶜ C →
      A ⊆ net Tᶜ (Outside.away Q T) → B ⊆ net Tᶜ (Outside.away Q T) →
      C ⊆ net Tᶜ (Outside.away Q T) → A.card = r → B.card = r → C.card = 2 →
      ReadyWide332 (6 - r) Tᶜ (Outside.away Q T) A B C) : Colorable Q := by
  have row {u : Fin 13} (ut : u ∈ T) : Row Tᶜ (row60 Q T u) ∧
      row60 Q T u ⊆ net Tᶜ (Outside.away Q T) ∧
      (row60 Q T u).card + 1 = degree Q u := by
    obtain ⟨form,count⟩ := rowLaw60 q h.mem ut
    refine ⟨form,?_,count⟩
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,sz⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M:=M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl sz⟩)).1
  obtain ⟨ra,sa,ca⟩ := row (show a ∈ T by simp [h.shape])
  obtain ⟨rb,sb,cb⟩ := row (show b ∈ T by simp [h.shape])
  obtain ⟨rc,sc,cc⟩ := row (show c ∈ T by simp [h.shape])
  exact solveWide332 q cap h (by omega) (by omega) dc.ge
    (bank _ _ _ ra rb rc sa sb sc (by omega) (by omega) (by omega))

end EFL13M33Three.QuadNine.Walk10
