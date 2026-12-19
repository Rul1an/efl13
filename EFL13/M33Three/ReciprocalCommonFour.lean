module
public import EFL13.M33Three.ReciprocalOneSeven
public import EFL13.M33Three.ReciprocalBalanced
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter NineSplit Outside
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
variable {D : Stripe3.Board} {roots : Rep}

theorem shareSeven {B C : Family} (g : Line → Shade) (hb : B.card = 4) (hc : C.card = 4)
    (hit : ∃ i, i ∈ B.image g ∧ i ∈ C.image g) : ((B ∪ C).image g).card ≤ 7 := by
  obtain ⟨i,b,c⟩ := hit
  have pos := card_pos.mpr (show (B.image g ∩ C.image g).Nonempty from ⟨i,mem_inter.mpr ⟨b,c⟩⟩)
  have size := card_union_add_card_inter (B.image g) (C.image g)
  have lb : (B.image g).card ≤ B.card := card_image_le
  have lc : (C.image g).card ≤ C.card := card_image_le
  rw [image_union]
  omega

theorem oneFour (ok : check roots D = true)
    {X : List Card10}
    (one : ∃ a ∈ X, a.1 = 0)
    (test : Cover X (tickets roots D 4) (tickets roots D 4)) :
    CommonEntry roots := by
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
  have seven := shareSeven g y z ⟨_,seen d take u,seen e take v⟩
  exact ⟨g,w,rowOK d b1 (fun _ q => f _ (sb q)),rowOK e c1 (fun _ q => f _ (sc q)),
    Or.inl seven⟩

end EFL13M33Three.QuadNine.Walk10.Few
