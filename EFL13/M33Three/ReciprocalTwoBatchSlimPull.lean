module
public import EFL13.M33Three.ReciprocalTwoBatchSlimSolve
@[expose] public section

namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside
set_option maxHeartbeats 4800000

def SlimEntry (roots : Rep) (a b : ℕ) : Prop :=
  ∀ D A B C : Family, Stripe3.Listed D roots → (∀ M ∈ D, M.card = 3) →
  (roots.length = 4 → 7 ≤ (support D).card) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen D → B ⊆ net firstTen D → C ⊆ net firstTen D →
  A.card = a → B.card = b → C.card = 2 →
  ∃ g, Works firstTen D g ∧ varied44 g A ∧ Rain60 g B ∧ Rain60 g C ∧ SlimFree firstTen D C g

def SlimPanel (source : Layer) (a b : ℕ) : Prop := ∀ r ∈ source, SlimEntry r a b

theorem pullSlimFree {Y : Line} {D C : Family} {σ : P ↪ P} {g : Line → Shade}
    (h : SlimFree (Y.map σ) (send σ D) (send σ C) g) :
    SlimFree Y D C (fun M => g (M.map σ)) := by
  let f := fun M : Line => g (M.map σ)
  have eq : (send σ C).image g = C.image f := by
    unfold send
    rw [image_image]
    rfl
  intro t avoid
  obtain ⟨x,y,i,j,d,ne,l,r⟩ := h t (by rw [eq]; exact avoid)
  obtain ⟨u,ux,rfl⟩ := mem_map.mp l.1
  obtain ⟨v,vy,rfl⟩ := mem_map.mp r.1
  have back (z : P) (hz : z ∈ Y) (k : Shade)
      (w : SlimAt (Y.map σ) (send σ D) (send σ C) g t (σ z) k) :
      SlimAt Y D C f t z k := by
    obtain ⟨_,free,kt,missing,hit⟩ := w
    refine ⟨hz,?_,kt,by rw [← eq]; exact missing,?_⟩
    · intro M m p
      exact free _ (mem_image_of_mem (fun L : Line => L.map σ) m) (mem_map_of_mem σ p)
    intro M m p
    exact hit _ (inNet_send σ m) (mem_map_of_mem σ p)
  exact ⟨u,v,i,j,fun e => d (congrArg σ e),ne,back _ ux _ l,back _ vy _ r⟩

theorem pullSlim {Y : Line} {D A B C : Family} {source : Layer} {s a b : ℕ}
    (st : Stage s source) (p : SlimPanel source a b) (ten : Y.card = 10)
    (lin : Linear D) (tri : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (hs : D.card = s) (ha : A.card = a) (hb : B.card = b) (hc : C.card = 2)
    (wide : s ≤ 4 → 7 ≤ (support D).card) :
    ∃ g, Works Y D g ∧ varied44 g A ∧ Rain60 g B ∧ Rain60 g C ∧ SlimFree Y D C g := by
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
  have many (len : r.length = 4) : 7 ≤ (support (send σ D)).card := by
    have le : (send σ D).card ≤ r.length := by
      unfold Stripe3.Listed at ls
      rw [← card_image_of_injective (send σ D) EFLOuter.mask_injective,ls]
      exact List.toFinset_card_le _
    rw [send_size,hs,len] at le
    refine (wide le).trans ?_
    apply card_le_card_of_injOn σ
    · exact fun z hz => (support_send σ D z).mpr hz
    exact σ.injective.injOn
  have f := p r m
  unfold SlimEntry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u,v⟩ := f _ _ _ _ ls triples many (ra.sendTo σ) (rb.sendTo σ)
    (rc.sendTo σ) (sub sa) (sub sb) (sub sc) ((send_size σ A).trans ha)
    ((send_size σ B).trans hb) ((send_size σ C).trans hc)
  exact ⟨_,pullWorks w,pullVaried x,pullRain z,pullRain u,pullSlimFree v⟩

end EFL13M33Three.QuadNine.Walk10
