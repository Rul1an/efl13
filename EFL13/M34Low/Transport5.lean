module
public import EFL13.M34Low.Cover5
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

def RelevantPairs (P A : Family) : Prop :=
  A = P ∨ (A = internal P (hubs P) ∧ ∃ x y : Fin 13,
    x ≠ y ∧ deg P x = 2 ∧ deg P y = 2 ∧ ({x,y} : Line) ∈ P ∧
    ∀ z, deg P z = 2 → z = x ∨ z = y)

theorem five_hubs_transport {P : Family} (gp : PairGraph P) (p12 : P.card = 12)
    (max4 : ∀ x : Fin 13, deg P x ≤ 4) (even : ∀ x : Fin 13, deg P x % 2 = 0)
    (b5 : (hubs P).card = 5) :
    ∃ (A R S : Family), A ⊆ P ∧ R ⊆ P ∧ S ⊆ P ∧ Disjoint R S ∧ RelevantPairs P A ∧
      (∀ L ∈ A, (L ∩ hubs P).Nonempty) ∧
      (∀ x : Fin 13, deg R x ≤ 1 ∧ deg S x ≤ 1 ∧ deg (A \ (R ∪ S)) x ≤ 2) ∧
      ((∀ L ∈ A \ (R ∪ S), L ⊆ hubs P) ∨ ∃ X : Line, ∀ L ∈ A \ (R ∪ S), (L ∩ X).card = 1) := by
  classical
  obtain ⟨e,G,sub,card,back,d⟩ := normalize_pairs gp p12 max4 even (h := 5) (l := 2) b5 (by decide)
  obtain ⟨R,S,X,rG,sG,dis,limits,cross⟩ := normalized_reserve5 sub card d
  let A' := relevant5 G
  let A := liftEdges e A'
  let r := liftEdges e R
  let s := liftEdges e S
  have asub : A' ⊆ G := by
    unfold A' relevant5
    split <;> first | exact filter_subset _ _ | exact subset_rfl
  have aP : A ⊆ P := by rw [← back]; exact image_subset_image asub
  have rP : r ⊆ P := by rw [← back]; exact image_subset_image rG
  have sP : s ⊆ P := by rw [← back]; exact image_subset_image sG
  have dis' : Disjoint r s := by
    apply disjoint_left.mpr
    intro L l m
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    obtain ⟨J,j,eq⟩ := mem_image.mp m
    obtain rfl := map_injective e eq
    exact disjoint_left.mp dis k j
  have residual : liftEdges e (A' \ (R ∪ S)) = A \ (r ∪ s) := by
    change (A' \ (R ∪ S)).image (Finset.map e) = _
    rw [image_sdiff _ _ (map_injective e),image_union]
    rfl
  have matchDeg (x : Fin 7) : deg P (e x) = if x.val < 5 then 4 else 2 := by
    rw [← back,deg,liftEdges_incident,liftEdges_card]
    exact d x
  have high (x : Fin 7) : e x ∈ hubs P ↔ x ∈ high5 := by
    rw [mem_hubs,matchDeg]
    have equiv : ∀ y : Fin 7, y ∈ high5 ↔ y.val < 5 := by decide
    rw [equiv]
    split <;> simp_all
  have allActive (x : Fin 13) (pos : 0 < deg P x) : ∃ z : Fin 7, e z = x := by
    obtain ⟨L,hL⟩ := card_pos.mp pos
    obtain ⟨hp,xl⟩ := mem_filter.mp hL
    rw [← back] at hp
    obtain ⟨K,km,rfl⟩ := mem_image.mp hp
    obtain ⟨z,_,e⟩ := mem_map.mp xl
    exact ⟨z,e⟩
  have limit (x : Fin 13) : deg r x ≤ 1 ∧ deg s x ≤ 1 ∧ deg (A \ (r ∪ s)) x ≤ 2 := by
    by_cases zero : deg P x = 0
    · have rB : deg r x ≤ deg P x := card_le_card (filter_subset_filter _ rP)
      have sB : deg s x ≤ deg P x := card_le_card (filter_subset_filter _ sP)
      have dB : deg (A \ (r ∪ s)) x ≤ deg P x :=
        card_le_card (filter_subset_filter _ (sdiff_subset.trans aP))
      omega
    · obtain ⟨z,rfl⟩ := allActive x (Nat.pos_of_ne_zero zero)
      rw [← residual]
      simpa only [deg, r, s,liftEdges_incident,liftEdges_card] using limits z
  have sides_eq : (otherSide high5) = ({5,6} : Finset (Fin 7)) := by decide
  have little (z : Fin 7) (h : z ∉ high5) : z = 5 ∨ z = 6 :=
    (by decide : ∀ y : Fin 7, y ∉ high5 → y = 5 ∨ y = 6) z h
  have ll_or (L : Finset (Fin 7)) (h : L ∈ G) :
      (L ∩ high5).Nonempty ∨ L = ll5 := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp ((mem_powersetCard.mp (sub h)).2)
    by_cases xh : x ∈ high5
    · exact Or.inl ⟨x,mem_inter.mpr ⟨by simp,xh⟩⟩
    by_cases yh : y ∈ high5
    · exact Or.inl ⟨y,mem_inter.mpr ⟨by simp,yh⟩⟩
    rcases little x xh with rfl | rfl <;> rcases little y yh with rfl | rfl
    · exact (ne rfl).elim
    · exact Or.inr rfl
    · exact Or.inr (pair_comm _ _)
    · exact (ne rfl).elim
  have both :
      RelevantPairs P A ∧ (∀ L ∈ A, (L ∩ hubs P).Nonempty) ∧
      ((∀ L ∈ A \ (r ∪ s), L ⊆ hubs P) ∨ ∃ Y : Line, ∀ L ∈ A \ (r ∪ s), (L ∩ Y).card = 1) := by
    by_cases h : ll5 ∈ G
    · have aa : A = internal P (hubs P) := by
        ext L
        constructor
        · intro l
          obtain ⟨K,k,rfl⟩ := mem_image.mp l
          change K ∈ relevant5 G at k
          rw [relevant5,ite_eq_left h] at k
          obtain ⟨kg,kh⟩ := mem_filter.mp k
          refine mem_filter.mpr ⟨back ▸ mem_image.mpr ⟨K,kg,rfl⟩,?_⟩
          intro z hz
          obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
          exact (high y).mpr (kh hy)
        · intro l
          obtain ⟨lp,lh⟩ := mem_filter.mp l
          rw [← back] at lp
          obtain ⟨K,k,rfl⟩ := mem_image.mp lp
          have rel : K ∈ relevant5 G := by
            rw [relevant5,ite_eq_left h]
            exact mem_filter.mpr ⟨k,fun x hx => (high x).mp (lh (mem_map.mpr ⟨x,hx,rfl⟩))⟩
          exact mem_image.mpr ⟨K,rel,rfl⟩
      have e5 : deg P (e 5) = 2 := matchDeg 5
      have e6 : deg P (e 6) = 2 := matchDeg 6
      have pp : ({e 5,e 6} : Line) ∈ P := by rw [← back]; exact mem_image.mpr ⟨ll5,h,by simp [ll5]⟩
      have leaves (z : Fin 13) (zd : deg P z = 2) : z = e 5 ∨ z = e 6 := by
        obtain ⟨i,rfl⟩ := allActive z (by omega)
        have im : i ∉ high5 := by
          intro hh
          have := mem_hubs.mp ((high i).mpr hh)
          omega
        rcases little i im with rfl | rfl <;> simp
      refine ⟨Or.inr ⟨aa,e 5,e 6,e.injective.ne (by decide),e5,e6,pp,leaves⟩,?_,Or.inl ?_⟩
      · intro L l
        have l' : L ∈ internal P (hubs P) := aa ▸ l
        obtain ⟨lp,within⟩ := mem_filter.mp l'
        obtain ⟨x,hx⟩ := card_pos.mp (by rw [gp L lp]; decide : 0 < L.card)
        exact ⟨x,mem_inter.mpr ⟨hx,within hx⟩⟩
      · intro L l
        have i : L ∈ internal P (hubs P) := aa ▸ (mem_sdiff.mp l).1
        exact (mem_filter.mp i).2
    · have ag : A' = G := ite_eq_right h
      have aa : A = P := by change liftEdges e A' = _; rw [ag,back]
      refine ⟨Or.inl aa,?_,Or.inr ⟨X.map e,?_⟩⟩
      · intro L l
        obtain ⟨K,k,rfl⟩ := mem_image.mp l
        have kg := asub k
        rcases ll_or K kg with meet | no
        · obtain ⟨z,hz⟩ := meet
          obtain ⟨zk,zh⟩ := mem_inter.mp hz
          exact ⟨e z,mem_inter.mpr ⟨mem_map.mpr ⟨z,zk,rfl⟩,(high z).mpr zh⟩⟩
        · exact (h (no ▸ kg)).elim
      · intro L l
        rw [← residual] at l
        obtain ⟨K,k,rfl⟩ := mem_image.mp l
        have m := cross h K k
        rwa [← map_inter,card_map]
  exact ⟨A,r,s,aP,rP,sP,dis',both.1,both.2.1,limit,both.2.2⟩

end EFLM34Low
