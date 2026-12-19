module
public import EFL13.M33Three.ReciprocalCrowd
public import EFL13.M33Three.ReciprocalTouch
public import EFL13.M33Three.ReciprocalPullSep
public import EFL13.M33Three.ReciprocalPairBound
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Few
open Finset EFLOuter NineSplit Outside
open EFL13Geometry (Family)
open Stripe3 (lit Listed)
set_option maxHeartbeats 4800000
variable {T A B C : Family} {D : Stripe3.Board} {roots r : Rep} {k : ℕ}

theorem close (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3)
    (ra : Row firstTen A) (sa : A ⊆ net firstTen T)
    (no : crowd D.ink 3 (pairs roots) = 0) {g : Line → Shade}
    (valid : ∀ M ∈ net firstTen T, lit D k M (g M))
    (ha : A.card = 4) (six : ((B ∪ C).image g).card ≤ 6) : Separates g A B C := by
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < A.card by omega)
  apply sixSeparate g six
  refine ⟨L,l,?_⟩
  by_contra! same
  have lim := balanced ls tr ra sa no valid (g L)
  have incl : A ⊆ A.filter (fun M => g M = g L) :=
    fun M m => mem_filter.mpr ⟨m,(same M m).symm⟩
  have := (card_le_card incl).trans lim
  omega

theorem three (ok : check roots D = true)
    (no : crowd D.ink 3 (pairs roots) = 0) {X : List Card10}
    (one : ∃ a ∈ X, a.1 = 0)
    (test : Cover X (Pool.pool roots D 3) (Pool.pool roots D 3)) :
    SepEntry roots 4 3 3 := by
  intro T A B C ls tr ra rb rc sa sb sc _ _ bc x y z
  obtain ⟨a,m,ha⟩ := one
  obtain ⟨j,n,d⟩ := Pool.match_ticket D ls tr rb y sb
  obtain ⟨l,p,e⟩ := Pool.match_ticket D ls tr rc z sc
  have hit := test a m j n l p (by simp [ha]) (by simp [ha]) (d.apart e bc)
  have ex : ∃ k, (a.2 &&& j.2 &&& l.2).testBit k = true := by
    by_contra! empty
    exact hit (Nat.eq_of_testBit_eq (fun k => by simp [empty k]))
  obtain ⟨k,hk⟩ := ex
  simp only [Nat.testBit_and,Bool.and_eq_true] at hk
  obtain ⟨g,w,f⟩ := colors ls ok (d.live k hk.1.2)
  exact ⟨g,w,d.valid k g hk.1.2 (fun _ q => f _ (sb q)),e.valid k g hk.2 (fun _ q => f _ (sc q)),
    close ls tr ra sa no f x (rainSmall g y z)⟩

theorem four (ok : check roots D = true)
    (no : crowd D.ink 3 (pairs roots) = 0) {X : List Card10}
    (one : ∃ a ∈ X, a.1 = 0)
    (test : Cover X (tickets roots D 4) (tickets roots D 3)) :
    SepEntry roots 4 4 3 := by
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
  have six := shareSix g y z ⟨_,seen d take u,seen e take v⟩
  exact ⟨g,w,rowOK d b1 (fun _ q => f _ (sb q)),rowOK e c1 (fun _ q => f _ (sc q)),
    close ls tr ra sa no f x six⟩

end EFL13M33Three.QuadNine.Walk10.Few
