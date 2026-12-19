module
public import EFL13.M33Three.ReciprocalCentreWindow18
public import EFL13.M33Three.ReciprocalNarrow54
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4400000
variable {Q : Family} {T M N : Line} {a b c : Fin 13}
def BankSeven18 : Prop := ∀ (Y : Line) (D A B C : Family),
    Y.card = 10 → Linear D → (∀ M ∈ D, M ⊆ Y ∧ M.card = 3) →
    Row Y A → Row Y B → Row Y C →
    A ⊆ net Y D → B ⊆ net Y D → C ⊆ net Y D →
    Disjoint A B → Disjoint A C → Disjoint B C →
    (A.card+1,B.card+1,C.card+1,D.card) ∈ goodSeven →
    ∃ g, Works Y D g ∧ Rain60 g A ∧ Rain60 g B ∧ Rain60 g C

theorem applySeven18 (bank : BankSeven18) (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3)
    (h : Centre60 Q T a b c)
    (shape : (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ goodSeven) : NineCore Q T := by
  have y : Tᶜ.card = 10 := by rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have sub (M) (m : M ∈ away Q T) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear (away Q T) := fun M m N n => q.linear M (sub M m) N (sub N n)
  have out (M) (m : M ∈ away Q T) : M ⊆ Tᶜ ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  have row (x) : row60 Q T x ⊆ net Tᶜ (away Q T) := by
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
  obtain ⟨g,w,pa,pb,pc⟩ := bank _ _ _ _ _ y lin out ra rb rc (row a) (row b) (row c)
    (apart60 q h.mem ha hb h.ab) (apart60 q h.mem ha hc h.ac) (apart60 q h.mem hb hc h.bc)
    (by rw [sa,sb,sc];exact shape)
  apply physical60 q h.mem cap g w
  intro x hx
  simp only [h.shape,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact pa
  · exact pb
  exact pc



theorem eighteenSeven (bank : BankSeven18) (small : Small54) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := by
  obtain ⟨_,u,li,sm,top⟩ := full18 lin sz cap t
  apply of_completion
  have space : LL.Space (completion Q) := ⟨sm,li,covers_completion _⟩
  by_cases n : narrow18 (completion Q)
  · exact small _ space top u (pivot18 li u n) (lower18_all li u n) (pattern18 li u n)
  obtain ⟨T,a,b,c,h,m⟩ := windowReduced18 li u n
  have limits : ∀ v ∈ goodSeven, 5 ≤ v.1 ∧ 4 ≤ v.2.2.1 := by decide +kernel
  obtain ⟨da,dc⟩ := limits _ m
  exact wide_finish li sm top h da dc (applySeven18 bank space top h m)
end EFL13M33Three.Outside
namespace EFL13M33Three.QuadNine.Walk10
open Outside (Rain60 BankSeven18 goodSeven eighteenSeven Small54)
open EFL13Geometry EFL13Completion
set_option maxHeartbeats 3200000
open Finset EFLOuter
theorem reduceBankSeven18
    (input : ∀ a b c s : ℕ, (a+1,b+1,c+1,s) ∈ goodSeven →
      ∃ source, Stage s source ∧ Panel source a b c) : BankSeven18 := by
  intro Y D A B C ten lin tri ra rb rc sa sb sc ab ac bc shape
  obtain ⟨source,stage,panel⟩ := input _ _ _ _ shape
  obtain ⟨r,m,σ,y,rep⟩ := stage Y D ten lin tri rfl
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
  have f := panel r m
  unfold Entry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) (send_apart σ ab) (send_apart σ ac) (send_apart σ bc)
    (send_size σ A) (send_size σ B) (send_size σ C)
  exact ⟨_,pullWorks w,pullRain x,pullRain z,pullRain u⟩
structure SevenPanels18 : Prop where
  p433 : Panel lev7 4 3 3
  p533 : Panel lev6 5 3 3
  p443 : Panel lev6 4 4 3
  p543 : Panel lev5 5 4 3
  p553 : Panel lev4 5 5 3
  p444 : Panel lev5 4 4 4
  p544 : Panel lev4 5 4 4

theorem seven18 (p : SevenPanels18) : BankSeven18 := by
  apply reduceBankSeven18
  intro a b c s h
  simp only [goodSeven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage7,p.p433⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 3 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage6,p.p533⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage6,p.p443⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage5,p.p543⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 5 := by omega
    obtain rfl : c = 3 := by omega
    exact ⟨_,stage4,p.p553⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 4 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage5,p.p444⟩
  · obtain ⟨x,y,z,rfl⟩ := h
    obtain rfl : a = 5 := by omega
    obtain rfl : b = 4 := by omega
    obtain rfl : c = 4 := by omega
    exact ⟨_,stage4,p.p544⟩

theorem fortyTwoFromSeven {Q : Family} (p : SevenPanels18) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := eighteenSeven (seven18 p) Outside.SmallBook.narrowClosed lin sz cap t
end EFL13M33Three.QuadNine.Walk10
