module
public import EFL13.M33Three.LeafFiveQuad
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p a b : P} {J T : Line}

def Isolated (Q : Family) (L : Line) (x : P) := ∀ y ∈ L, ¬ link Q x y

theorem second (lin : Linear Q) (cov : Covers Q) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (ht : T ∈ Q) (k : T.card = 3) (hit : a ∈ T) (low : degree Q a = 2)
    (iso : Isolated Q L a) :
    ∃ U ∈ Q, U ≠ T ∧ a ∈ U ∧ L \ T ⊆ U := by
  have t : T ∈ atPt (tri Q) a := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,k⟩,hit⟩
  have size : ((atPt (tri Q) a).erase T).card = 1 := by rw [card_erase_of_mem t]; exact congrArg (· - 1) low
  obtain ⟨U,e⟩ := card_eq_one.mp size
  have u : U ∈ (atPt (tri Q) a).erase T := by rw [e]; simp
  obtain ⟨diff,m⟩ := mem_erase.mp u
  obtain ⟨j,r⟩ := mem_filter.mp m
  refine ⟨U,(mem_filter.mp j).1,diff,r,?_⟩
  intro i hi
  obtain ⟨inL,out⟩ := mem_sdiff.mp hi
  have ne : a ≠ i := by rintro rfl; exact out hit
  obtain ⟨V,hv,y⟩ := missing lin cov cap ne (iso i inL)
  have f : V ∈ (atPt (tri Q) a).erase T := mem_erase.mpr ⟨by rintro rfl; exact out y,hv⟩
  rw [e,mem_singleton] at f
  exact f ▸ y

theorem uniqueIsolated (lin : Linear Q) (cov : Covers Q) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (ext : p ∉ J) (size : J.card = 4) (one : degree Q p = 1)
    (ha : a ∈ J) (hb : b ∈ J) (da : degree Q a = 2) (db : degree Q b = 2)
    (ia : Isolated Q (insert p J) a) (ib : Isolated Q (insert p J) b) : a = b := by
  obtain ⟨T,e⟩ := card_eq_one.mp one
  change atPt (tri Q) p = {T} at e
  have m : T ∈ atPt (tri Q) p := by rw [e]; simp
  obtain ⟨j,pt⟩ := mem_filter.mp m
  obtain ⟨ht,k⟩ := mem_filter.mp j
  have inT (i) (h : i ∈ J) (n : Isolated Q (insert p J) i) : i ∈ T := by
    have ne : p ≠ i := by rintro rfl; exact ext h
    obtain ⟨U,u,l⟩ := missing lin cov cap ne (fun q => n p (mem_insert_self _ _) (flip q))
    rw [e,mem_singleton] at u
    exact u ▸ l
  obtain ⟨U,u,d,au,s⟩ := second lin cov cap ht k (inT a ha ia) da ia
  obtain ⟨V,v,_,bv,t⟩ := second lin cov cap ht k (inT b hb ib) db ib
  have big : 1 < (insert p J \ T).card := by
    have h := le_card_sdiff (s:=T) (t:=insert p J)
    rw [card_insert_of_notMem ext] at h
    omega
  obtain ⟨i,hi,l,hl,ne⟩ := one_lt_card.mp big
  have eq := same lin u v ne (s hi) (s hl) (t hi) (t hl)
  subst V
  by_contra ab
  exact d (same lin u ht ab au bv (inT a ha ia) (inT b hb ib))
end Five
end EFL13M33Three.Outside.Regular.Leaf
