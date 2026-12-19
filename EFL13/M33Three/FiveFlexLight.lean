module
public import EFL13.M33Three.FiveFlexLift

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block}
    {f : Block → Shade} {n : ℕ} {T : Fin n → Finset Entry}

def light (F : Finset Line) (L : Line) := L.filter (fun a => r F L a ≤ 1)

theorem splitLight (F : Finset Line) (L : Line) :
    (light F L).card = (emptyA F L).card + (singleA F L).card := by
  have dis : Disjoint (emptyA F L) (singleA F L) := by
    apply disjoint_left.mpr
    intro x h k
    exact Nat.zero_ne_one ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  rw [← card_union_of_disjoint dis]
  congr 1
  ext x
  simp only [light,emptyA,singleA,mem_union,mem_filter]
  constructor
  · rintro ⟨h,q⟩
    rcases (by omega : r F L x = 0 ∨ r F L x = 1) with b|b
    · exact .inl ⟨h,b⟩
    · exact .inr ⟨h,b⟩
  · rintro (⟨h,q⟩|⟨h,q⟩) <;> exact ⟨h,by omega⟩

theorem Slots.plan (H : SparseFrame F L j) (K : Slots (projected j F) u f T)
    (room : (light F L).card ≤ n) : ∃ R, Plan8 F L j u f R := by
  classical
  let I := light F L
  let ix (a : ↥I) := Fin.castLE (show Fintype.card ↥I ≤ n by simpa using room)
    (Fintype.equivFin ↥I a)
  have inj : Function.Injective ix := by
    intro x y h
    exact (Fintype.equivFin ↥I).injective (Fin.ext (congrArg (fun z : Fin n => z.val) h))
  have pick (a : ↥I) : ∃ W ⊆ T (ix a),
      (∀ z ∈ W, permit F L j f a.val z) ∧ 3 ≤ 2*r F L a.val + W.card := by
    have le : r F L a.val ≤ 1 := (mem_filter.mp a.property).2
    by_cases zero : r F L a.val=0
    · refine ⟨_,subset_rfl,?_,by rw [K.size];omega⟩
      intro z _ M hm
      exact ((card_pos.mpr ⟨M,hm⟩ : 0 < (thru (Anc F L) a.val).card).ne' zero).elim
    have one : (thru (Anc F L) a.val).card = 1 := (show r F L a.val = 1 by omega)
    obtain ⟨M,e⟩ := card_eq_one.mp one
    have anc : M ∈ Anc F L := (mem_thru.mp
      (show M ∈ thru (Anc F L) a.val by rw [e];simp)).1
    obtain ⟨z,hz,off,diff⟩ := K.serves (ix a) _ (H.member (mem_union_left _ anc))
      ((H.size M).trans (H.anc anc).2.2)
    refine ⟨{z},singleton_subset_iff.mpr hz,?_,by rw [card_singleton];omega⟩
    intro w hw N hn
    rw [e,mem_singleton] at hn
    rw [mem_singleton] at hw
    subst w N
    exact ⟨off,diff⟩
  choose W sub ok size using pick
  let R (a : Point) := if h : a ∈ I then W ⟨a,h⟩ else ∅
  have find (a z) (m : z ∈ R a) :
      ∃ h : a ∈ I, z ∈ T (ix ⟨a,h⟩) ∧ permit F L j f a z := by
    unfold R at m
    split at m
    · next h => exact ⟨h,sub _ m,ok _ _ m⟩
    simp at m
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro a _ z m
    obtain ⟨_,q,s⟩ := find a z m
    exact ⟨K.free _ _ q,s⟩
  · intro a _ z m w d h
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨_,p,_⟩ := find a w d
    exact K.pts (ix ⟨a,ha⟩) _ q _ p h
  · intro a _ z m w d h
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨_,p,_⟩ := find a w d
    exact K.sh (ix ⟨a,ha⟩) _ q _ p h
  · intro a _ b _ z m d
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨hb,p,_⟩ := find b z d
    exact congrArg Subtype.val (inj (K.sep (ix ⟨a,ha⟩) (ix ⟨b,hb⟩) _ q p))
  · intro a ha
    by_cases h : a ∈ I
    · simpa only [R,h,↓reduceDIte] using size ⟨a,h⟩
    have : ¬r F L a ≤ 1 := fun q => h (mem_filter.mpr ⟨ha,q⟩)
    omega

end EFL13M33Three.Vacancy.Flex
