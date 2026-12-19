module
public import EFL13.M33Three.ReciprocalRefinement
public import EFL13.M33Three.ReciprocalPullSep
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset Outside
open QuadNine (Works Shade)
set_option maxHeartbeats 4800000
variable {Q : Family} {T : Line} {a b c : Fin 13}

/-- Keep any one triple at a. Its shade and those at b,c leave a spare shade. -/
theorem oneSeven (q : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (h : Centre60 Q T a b c) (da : degree Q a = 6) (dc : 4 ≤ degree Q c)
    (g : Line → Shade) (good : Works Tᶜ (away Q T) g)
    (rb : Rain60 g (row60 Q T b)) (rc : Rain60 g (row60 Q T c))
    (used : (((row60 Q T b) ∪ (row60 Q T c)).image g).card ≤ 7) : Colorable Q := by
  have size := fanCount h.mem (show a ∈ T by simp [h.shape])
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < (fan60 Q T a).card by omega)
  let U := (row60 Q T b ∪ row60 Q T c).image g
  have small : (insert (g (L \ T)) U).card ≤ 8 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right used 1)
  obtain ⟨u,_,fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (g (L \ T)) U).card < (univ : Finset Shade).card by
      rw [card_univ,Fintype.card_fin]; omega)
  apply reserveFree (R := {L}) q h.mem h.shape h.ab h.ac h.bc cap (singleton_subset_iff.mpr l)
    (by rw [card_singleton]; omega) (dc.trans h.sorted.1) dc g good _ _ rb rc
  · refine ⟨⟨u.val,by have := u.isLt; omega⟩,u.isLt,?_⟩
    intro N n eq
    have e : g (N \ T) = u := Fin.ext eq
    apply fresh
    rcases mem_union.mp n with p|p
    · rcases mem_union.mp p with m|m
      · obtain rfl := mem_singleton.mp m
        exact mem_insert.mpr (Or.inl e.symm)
      exact mem_insert_of_mem (mem_image.mpr
        ⟨N \ T,mem_union_left _ (mem_image_of_mem _ m),e⟩)
    exact mem_insert_of_mem (mem_image.mpr
      ⟨N \ T,mem_union_right _ (mem_image_of_mem _ p),e⟩)
  intro M m N n _
  exact (mem_singleton.mp m).trans (mem_singleton.mp n).symm

end EFL13M33Three.NineSplit

namespace EFL13M33Three.QuadNine.Walk10
open Outside EFL13Geometry EFL13Completion Finset

def CommonEntry (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  Disjoint A B → Disjoint A C → Disjoint B C →
  A.card = 5 → B.card = 4 → C.card = 4 →
  ∃ g, Works firstTen T g ∧ Rain60 g B ∧ Rain60 g C ∧
    (((B ∪ C).image g).card ≤ 7 ∨ NineSplit.Separates g A B C)

def CommonPanel (source : Layer) : Prop := ∀ r ∈ source, CommonEntry r

theorem keepFull {r : Rep} (h : Entry r 5 4 4) : CommonEntry r := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc ha hb hc
  obtain ⟨g,w,x,y,z⟩ := SepEntry.ofEntryAtLeastThree h (by decide) (by decide)
    T A B C ls tr ra rb rc sa sb sc ab ac bc ha hb hc
  exact ⟨g,w,x,y,Or.inr z⟩

theorem pullCommon {Y : Line} {D A B C : Family} {source : Layer} {s : ℕ}
    (st : Stage s source) (p : CommonPanel source) (ten : Y.card = 10)
    (lin : Linear D) (out : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hs : D.card = s) (ha : A.card = 5) (hb : B.card = 4) (hc : C.card = 4) :
    ∃ g, Works Y D g ∧ Rain60 g B ∧ Rain60 g C ∧
      (((B ∪ C).image g).card ≤ 7 ∨ NineSplit.Separates g A B C) := by
  obtain ⟨r,m,σ,y,rep⟩ := st Y D ten lin out hs
  have ls : Stripe3.Listed (send σ D) r := by
    unfold Stripe3.Listed send
    rw [image_image]
    exact rep
  have triples (M) (i : M ∈ send σ D) : M.card = 3 := by
    obtain ⟨N,n,rfl⟩ := mem_image.mp i
    rw [card_map,(out _ n).2]
  have sub {X : Family} (v : X ⊆ net Y D) : send σ X ⊆ net (Y.map σ) (send σ D) := by
    intro N n
    obtain ⟨M,h,rfl⟩ := mem_image.mp n
    exact inNet_send σ (v h)
  have f := p r m
  unfold CommonEntry at f
  rw [← y] at f
  obtain ⟨g,w,x,z,u⟩ := f _ _ _ _ ls triples (ra.sendTo σ) (rb.sendTo σ) (rc.sendTo σ)
    (sub sa) (sub sb) (sub sc) (send_apart σ ab) (send_apart σ ac) (send_apart σ bc)
    ((send_size σ A).trans ha) ((send_size σ B).trans hb) ((send_size σ C).trans hc)
  refine ⟨_,pullWorks w,pullRain x,pullRain z,?_⟩
  rcases u with bound|sep
  · unfold send at bound
    rw [← image_union,image_image] at bound
    exact Or.inl bound
  exact Or.inr (pullSeparates sep)

end EFL13M33Three.QuadNine.Walk10
