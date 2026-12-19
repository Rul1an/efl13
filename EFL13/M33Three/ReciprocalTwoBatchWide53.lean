module
public import EFL13.M33Three.ReciprocalCommonFour
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open Outside EFL13Geometry EFL13Completion Finset

def WideEntry53 (r : Rep) : Prop :=
  ∀ (T A B C : Family), Stripe3.Listed T r → (∀ M ∈ T, M.card = 3) →
  Row firstTen A → Row firstTen B → Row firstTen C →
  A ⊆ net firstTen T → B ⊆ net firstTen T → C ⊆ net firstTen T →
  Disjoint A B → Disjoint A C → Disjoint B C →
  A.card = 5 → B.card = 5 → C.card = 3 →
  ∃ g, Works firstTen T g ∧ Rain60 g B ∧ Rain60 g C ∧
    (((B ∪ C).image g).card ≤ 7 ∨ NineSplit.Separates g A B C)

def WidePanel53 (source : Layer) : Prop := ∀ r ∈ source, WideEntry53 r

theorem pullWide53 {Y : Line} {D A B C : Family} {source : Layer} {s : ℕ}
    (st : Stage s source) (p : WidePanel53 source) (ten : Y.card = 10)
    (lin : Linear D) (out : ∀ M ∈ D, M ⊆ Y ∧ M.card = 3)
    (ra : Row Y A) (rb : Row Y B) (rc : Row Y C)
    (sa : A ⊆ net Y D) (sb : B ⊆ net Y D) (sc : C ⊆ net Y D)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hs : D.card = s) (ha : A.card = 5) (hb : B.card = 5) (hc : C.card = 3) :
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
  unfold WideEntry53 at f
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

namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter NineSplit Outside
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
variable {D : Stripe3.Board} {roots : Rep}

theorem shareSeven53 {B C : Family} (g : Line → Shade) (hb : B.card = 5) (hc : C.card = 3)
    (hit : ∃ i, i ∈ B.image g ∧ i ∈ C.image g) : ((B ∪ C).image g).card ≤ 7 := by
  obtain ⟨i,b,c⟩ := hit
  have pos := card_pos.mpr (show (B.image g ∩ C.image g).Nonempty from ⟨i,mem_inter.mpr ⟨b,c⟩⟩)
  have size := card_union_add_card_inter (B.image g) (C.image g)
  have lb : (B.image g).card ≤ B.card := card_image_le
  have lc : (C.image g).card ≤ C.card := card_image_le
  rw [image_union]
  omega

theorem oneFiveThree (ok : check roots D = true)
    {X : List Card10}
    (one : ∃ a ∈ X, a.1 = 0)
    (test : Cover X (tickets roots D 5) (tickets roots D 3)) :
    WideEntry53 roots := by
  intro T A B C ls tr ra rb rc sa sb sc _ _ bc x y z
  obtain ⟨a,m,ha⟩ := one
  obtain ⟨b,n,d⟩ := rowList ls tr rb y sb
  obtain ⟨c,p,e⟩ := rowList ls tr rc z sc
  have hit := test a m (mark D b) (List.mem_map.mpr ⟨b,n,rfl⟩)
    (mark D c) (List.mem_map.mpr ⟨c,p,rfl⟩) (by simp [ha]) (by simp [ha]) (distinct d e bc)
  have ex : ∃ k, (a.2 &&& (mark D b).2 &&& (mark D c).2).testBit k = true := by
    by_contra! empty
    exact hit (Nat.eq_of_testBit_eq (fun k => by simp [empty k]))
  obtain ⟨t,ht⟩ := ex
  simp only [Nat.testBit_and,Bool.and_eq_true,mark] at ht
  obtain ⟨i,hi,k,_,u,v⟩ := shared ht.1.2 ht.2
  have b1 : (possible D b).testBit k = true := by
    rw [touch,Nat.testBit_and,Bool.and_eq_true] at u; exact u.1
  have c1 : (possible D c).testBit k = true := by
    rw [touch,Nat.testBit_and,Bool.and_eq_true] at v; exact v.1
  obtain ⟨g,w,f,take⟩ := prefer ls ok (good b1).1 ⟨i,hi⟩
  have seven := shareSeven53 g y z ⟨_,seen d take u,seen e take v⟩
  exact ⟨g,w,rowOK d b1 (fun _ q => f _ (sb q)),rowOK e c1 (fun _ q => f _ (sc q)),
    Or.inl seven⟩

end EFL13M33Three.QuadNine.Walk10.Few
