module
public import EFL13.M33Three.LeafLight
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}

def inside (Q : Family) (L : Line) := (pairs Q).filter (· ⊆ L)
def tailPairs (Q : Family) (L : Line) := pairs Q \ inside Q L

theorem internal (three : L.card = 3) (leaves : ∀ x ∈ L, degree Q x = 1)
    (x : P) (hx : x ∈ L) : d (tri Q ∪ inside Q L) x ≤ 3 := by
  let W := atPt (inside Q L) x
  have other (k : W) : ∃ p ∈ L.erase x, k.val = {x,p} := by
    obtain ⟨r,t⟩ := mem_filter.mp k.property
    obtain ⟨a,b⟩ := mem_filter.mp r
    have n : (k.val.erase x).card = 1 := by rw [card_erase_of_mem t,(mem_filter.mp a).2]
    obtain ⟨p,hp⟩ := card_eq_one.mp n
    have m := mem_erase.mp (show p ∈ k.val.erase x by rw [hp]; simp)
    exact ⟨p,mem_erase.mpr ⟨m.1,b m.2⟩,by rw [← hp,insert_erase t]⟩
  choose v hv using other
  have inj : Function.Injective v := fun a b eq => Subtype.ext (by rw [(hv a).2,(hv b).2,eq])
  have sub : univ.image v ⊆ L.erase x := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact (hv k).1
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_erase_of_mem hx,three] at le
  have one : (atPt (tri Q) x).card = 1 := leaves x hx
  have eq : atPt (tri Q ∪ inside Q L) x = atPt (tri Q) x ∪ W := filter_union _ _ _
  unfold d
  rw [eq]
  exact (card_union_le _ _).trans (by omega)

theorem initialPaint (three : L.card = 3) (leaves : ∀ x ∈ L, degree Q x = 1)
    (ok : Paint (tri Q) c) (sub : H ⊆ inside Q L) :
    ∃ b : Line → C, Valid (tri Q ∪ H) b ∧ ∀ T ∈ tri Q, b T = c T := by
  induction H using Finset.induction_on with
  | empty =>
    rw [union_empty]
    refine ⟨c,?_,fun _ _ => rfl⟩
    intro p T ht U hu eq
    obtain ⟨t,pt⟩ := mem_filter.mp ht
    obtain ⟨u,pu⟩ := mem_filter.mp hu
    by_contra ne
    exact ok T t U u ne ⟨p,mem_inter.mpr ⟨pt,pu⟩⟩ eq
  | @insert e F he ih =>
    obtain ⟨b,hb,old⟩ := ih ((subset_insert _ _).trans sub)
    obtain ⟨ep,el⟩ := mem_filter.mp (sub (mem_insert_self e F))
    have two := (mem_filter.mp ep).2
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
    have fresh : ({x,y} : Line) ∉ tri Q ∪ F := by
      intro m
      have := (mem_filter.mp ((mem_union.mp m).resolve_right he)).2
      omega
    have low (p) (hp : p ∈ ({x,y} : Line)) : d (tri Q ∪ F) p ≤ 2 := by
      have le : insert ({x,y} : Line) (tri Q ∪ F) ⊆ tri Q ∪ inside Q L := by
        rw [← union_insert]
        exact union_subset_union (Subset.refl _) sub
      have d' : d (insert ({x,y} : Line) (tri Q ∪ F)) p ≤ 3 :=
        (card_le_card (filter_subset_filter _ le)).trans (internal three leaves p (el hp))
      rw [inc fresh,ite_eq_left (show p = x ∨ p = y by simpa using hp)] at d'
      omega
    have a := low x (by simp)
    have j := low y (by simp)
    obtain ⟨u,hu,keep⟩ := paint b hb fresh (by omega)
    rw [union_insert]
    exact ⟨u,hu,fun T ht => (keep T (mem_union_left _ ht)).trans (old _ ht)⟩

end EFL13M33Three.Outside.Regular.Leaf
