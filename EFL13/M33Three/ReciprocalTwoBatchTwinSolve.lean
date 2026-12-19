module
public import EFL13.M33Three.ReciprocalTwoBatchDualFree
public import EFL13.M33Three.ReciprocalTwoBatchThreeHits
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q A : Family} {T : Line} {a b c : Fin 13}

theorem pullVaried {σ : P ↪ P} {g : Line → Shade} (h : varied44 g (send σ A)) :
    varied44 (fun L => g (L.map σ)) A := by
  obtain ⟨L,l,M,m,d⟩ := h
  obtain ⟨X,x,rfl⟩ := mem_image.mp l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp m
  exact ⟨X,x,Y,y,d⟩

theorem pullTwin {Y : Line} {D A B C : Family} {source : Layer} {s : ℕ}
    (st : Stage s source) (p : twinPanel source) (ten : Y.card = 10)
    (lin : Linear D) (tri : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (hs : D.card = s) (ha : 4 ≤ A.card) (hb : 4 ≤ B.card) (hc : C.card = 4) :
    ∃ g, Works Y D g ∧ varied44 g A ∧ varied44 g B ∧ Rain60 g C := by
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
  unfold twinEntry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc)
    (ha.trans_eq (send_size σ A).symm) (hb.trans_eq (send_size σ B).symm) ((send_size σ C).trans hc)
  exact ⟨_,pullWorks w,pullVaried x,pullVaried z,pullRain u⟩


theorem retainPair44 {g : Line → Shade} (v : varied44 g (row60 Q T a)) :
    ∃ R ⊆ fan60 Q T a, R.card = 2 ∧
      Set.InjOn (fun L : Line => g (L \ T)) (↑R : Set Line) := by
  obtain ⟨L,l,M,m,d⟩ := v
  obtain ⟨X,x,rfl⟩ := mem_image.mp l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp m
  have ne : X ≠ Y := fun e => d (by rw [e])
  refine ⟨{X,Y},?_,by simp [ne],?_⟩
  · intro N n
    simp only [mem_insert,mem_singleton] at n
    rcases n with rfl|rfl <;> assumption
  intro U r V s eq
  change U ∈ ({X,Y} : Family) at r
  change V ∈ ({X,Y} : Family) at s
  simp only [mem_insert,mem_singleton] at r s
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> first | rfl | exact (d eq).elim | exact (d eq.symm).elim

theorem solveTwin {source : Layer} {s : ℕ} (st : Stage s source) (p : twinPanel source)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (hs : (Outside.away Q T).card = s) (dc : degree Q c = 5) : Colorable Q := by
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
  obtain ⟨g,w,f,e,i⟩ := pullTwin st p y lin out ra rb rc
    (row a) (row b) (row c) hs (by omega) (by omega) (by omega)
  obtain ⟨R,r,r2,ir⟩ := retainPair44 f
  obtain ⟨S,u,s2,is'⟩ := retainPair44 e
  exact dualSize q h.mem h.shape h.ab h.ac h.bc cap r u
    (by omega) (by omega) dc.ge (by omega) g w ir is' i
end EFL13M33Three.QuadNine.Walk10
