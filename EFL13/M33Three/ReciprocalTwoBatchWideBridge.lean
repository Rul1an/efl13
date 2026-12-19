module
public import EFL13.M33Three.ReciprocalTwoBatchNeonShort
public import EFL13.M33Three.ReciprocalTwoBatchWide332
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10.Wide
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 4800000

def Entry (n : ℕ) (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
    Row firstTen A → Row firstTen B → Row firstTen C →
    A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
    A.card = n → B.card = n → C.card = 2 →
    ReadyWide332 (6-n) firstTen T A B C

private theorem imageEq (σ : P ↪ P) (X : Family) (g : Line → Shade) :
    (send σ X).image g = X.image (fun M => g (M.map σ)) := by
  unfold send
  rw [image_image]
  rfl


theorem pull {Y : Line} {D A B C : Family} {σ : P ↪ P} {need : ℕ}
    (h : ReadyWide332 need (Y.map σ) (send σ D) (send σ A) (send σ B) (send σ C)) :
    ReadyWide332 need Y D A B C := by
  obtain ⟨g,gw,grb,grc,k,hkb,hkc,lim,x',y',i,j,hxy',hij,hx',hy'⟩ := h
  obtain ⟨x,rfl,hx⟩ := pullSlimAt hx'
  obtain ⟨y,rfl,hy⟩ := pullSlimAt hy'
  refine ⟨fun M => g (M.map σ),pullWorks gw,pullRain grb,pullRain grc,
    k,?_,?_,?_,x,y,i,j,fun e => hxy' (congrArg σ e),hij,hx,hy⟩
  · rw [← imageEq σ B g]; exact hkb
  · rw [← imageEq σ C g]; exact hkc
  · rw [← imageEq σ A g]; exact lim

theorem solve {source : Layer} {s n : ℕ} {Q : Family} {T : Line} {a b c : Fin 13}
    (st : Stage s source) (p : ∀ r ∈ source, Entry n r)
    (q : LL.Space Q) (cap : ∀ M ∈ Q, M.card ≤ 3) (h : Centre60 Q T a b c)
    (da : degree Q a = n+1) (db : degree Q b = n+1) (dc : degree Q c = 3)
    (big : 3 ≤ n) (hs : (Outside.away Q T).card = s) : Colorable Q := by
  apply applyWide332 q cap h da db dc big
  intro A B C ra rb rc sa sb sc ha hb hc
  let Y := Tᶜ
  let D := Outside.away Q T
  have ten : Y.card = 10 := by unfold Y; rw [card_compl,Fintype.card_fin,(mem_filter.mp h.mem).2]
  have incl (M) (m : M ∈ D) := (mem_filter.mp (mem_filter.mp m).1).1
  have lin : Linear D := fun M m N l => q.linear M (incl M m) N (incl N l)
  have tri (M) (m : M ∈ D) : M ⊆ Y ∧ M.card = 3 := by
    obtain ⟨mt,sz⟩ := mem_filter.mp m
    have d := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp sz)
    exact ⟨fun _ u => mem_compl.mpr (fun z => disjoint_left.mp d z u),(mem_filter.mp mt).2⟩
  obtain ⟨r, m, σ, hy, rep⟩ := st Y D ten lin tri hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M : Line) (hM : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N, hN, rfl⟩ := mem_image.mp hM
    rw [card_map, (tri _ hN).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N hN
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hN
    exact inNet_send σ (v hM)
  have hr := p r m
  unfold Entry at hr
  rw [← hy] at hr
  exact pull (hr _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc))
end EFL13M33Three.QuadNine.Walk10.Wide
