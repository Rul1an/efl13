module
public import EFL13.M33Three.ReciprocalTwoBatchLongSolve
public import EFL13.M33Three.ReciprocalTwoBatchRowMatrix
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

def Entry333 (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  A.card = 3 → B.card = 3 → C.card = 3 →
  ∃ g, Works firstTen T g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C ∧
    ∃ i, i ∈ B.image g ∧ i ∈ C.image g

def Panel333 (source : Layer) := ∀ r ∈ source, Entry333 r

theorem pull333 {Y : Line} {D A B C : Family} {source : Layer} {s : ℕ}
    (st : Stage s source) (p : Panel333 source) (ten : Y.card = 10)
    (lin : Linear D) (tri : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (hs : D.card = s) (ha : A.card = 3) (hb : B.card = 3) (hc : C.card = 3) :
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C ∧ ∃ i, i ∈ B.image g ∧ i ∈ C.image g := by
  obtain ⟨r,m,σ,y,rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M) (i : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,(tri _ n).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  have f := p r m
  unfold Entry333 at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u,i,v1,v2⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc)
  refine ⟨_,pullWorks w,pullRain x,pullRain z,pullRain u,i,?_,?_⟩
  · simpa only [send,image_image,Function.comp_def] using v1
  · simpa only [send,image_image,Function.comp_def] using v2


theorem close333 {source : Layer} {s : ℕ} (st : Stage s source) (p : Panel333 source)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) (db : degree Q b = 4) (dc : degree Q c = 4) : Colorable Q := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ Outside.away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (Outside.away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ Outside.away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (Outside.away Q T) := by
    intro e he
    obtain ⟨M,m,rfl⟩ := mem_image.mp he
    obtain ⟨ne,hx⟩ := mem_erase.mp m
    obtain ⟨mq,d⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact (projected60 q cap h.mem (M := M)
      (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mq⟩,Or.inl d⟩)).1
  have ha : a ∈ T := by simp [h.shape]
  have hb : b ∈ T := by simp [h.shape]
  have hc : c ∈ T := by simp [h.shape]
  obtain ⟨ra,sa⟩ := rowLaw60 q h.mem ha
  obtain ⟨rb,sb⟩ := rowLaw60 q h.mem hb
  obtain ⟨rc,sc⟩ := rowLaw60 q h.mem hc
  obtain ⟨cb,ba⟩ := h.sorted
  obtain ⟨R,r,three⟩ := exists_subset_card_eq
    (show 3 ≤ (fan60 Q T a).card by have := fanCount h.mem ha; omega)
  let A := R.image fun L => L \ T
  have subA : A ⊆ row60 Q T a := image_mono _ r
  have rA : Row Tᶜ A :=
    ⟨fun _ m => ra.inside _ (subA m),fun _ m => ra.size _ (subA m),
      fun _ m _ n => ra.apart _ (subA m) _ (subA n)⟩
  have nA : A.card = 3 := (card_image_of_injOn (projInj q h.mem ha r)).trans three
  obtain ⟨g,w,x,z,u,i,v1,v2⟩ := pull333 st p y lin out rA rb rc
    (subA.trans (row a)) (row b) (row c) hs nA (by omega) (by omega)
  apply reserveFree q h.mem h.shape h.ab h.ac h.bc cap r (by omega) db.ge dc.ge g w _
    (projectedRain q h.mem ha r g x) z u
  let B := (row60 Q T b).image g
  let C := (row60 Q T c).image g
  have meet : 1 ≤ (B ∩ C).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨v1,v2⟩⟩
  have size : (A.image g ∪ B ∪ C).card ≤ 8 := by
    rw [union_assoc]
    have b' : B.card ≤ 3 := card_image_le.trans (by omega)
    have c' : C.card ≤ 3 := card_image_le.trans (by omega)
    have a' : (A.image g).card ≤ 3 := card_image_le.trans nA.le
    have := card_union_add_card_inter B C
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨j,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image g ∪ B ∪ C).card < (univ : Finset Shade).card by
      rw [card_univ,Fintype.card_fin]; omega)
  refine ⟨⟨j.val,by have := j.isLt; omega⟩,j.isLt,?_⟩
  intro L l e
  apply fresh
  rw [← show g (L \ T) = j from Fin.ext e]
  simp only [mem_union] at l ⊢
  rcases l with (l|l)|l
  · exact .inl (.inl (mem_image_of_mem _ (mem_image_of_mem _ l)))
  · exact .inl (.inr (mem_image_of_mem _ (mem_image_of_mem _ l)))
  exact .inr (mem_image_of_mem _ (mem_image_of_mem _ l))

end EFL13M33Three.QuadNine.Walk10
