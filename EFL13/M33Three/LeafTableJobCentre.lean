module
public import EFL13.M33Three.LeafTableJobBipartite
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

theorem hub {X Y H K : Finset C} (x : X.card = 1) (y : Y.card = 1)
    (h : H.card = 2) (k : K.card = 2) (ne : X ≠ Y) :
    ∃ a b c d : C, a ∉ X ∧ b ∉ Y ∧ c ∉ Y ∧ d ∉ K ∧
      a ∉ H ∧ b ∉ H ∧ c ∉ H ∧ d ∉ H ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨d,_,nd⟩ := exists_mem_notMem_of_card_lt_card
    (show (H ∪ K).card < (univ : Finset C).card by
      have := card_union_le H K
      rw [card_univ,Fintype.card_fin]
      omega)
  simp only [mem_union,not_or] at nd
  let L := (insert d H)ᶜ
  have size : L.card = 3 := by
    unfold L
    rw [card_compl,card_insert_of_notMem nd.1,h,Fintype.card_fin]
  obtain ⟨z,ez⟩ := card_eq_one.mp y
  have sel : ∃ a ∈ L, a ∉ X ∧ (z ∈ L → z = a) := by
    by_cases inL : z ∈ L
    · refine ⟨z,inL,?_,fun _ => rfl⟩
      intro m
      have same := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simp [x])
      exact ne (same.symm.trans ez.symm)
    obtain ⟨a,ma,na⟩ := exists_mem_notMem_of_card_lt_card (show X.card < L.card by omega)
    exact ⟨a,ma,na,fun u => (inL u).elim⟩
  obtain ⟨a,ma,na,unique⟩ := sel
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show (L.erase a).card = 2 by
    rw [card_erase_of_mem ma,size])
  have mb := mem_erase.mp (show b ∈ L.erase a by simp [eq])
  have mc := mem_erase.mp (show c ∈ L.erase a by simp [eq])
  have info (u) (m : u ∈ L) : u ≠ d ∧ u ∉ H := by simpa [L] using m
  have miss (u) (m : u ≠ a ∧ u ∈ L) : u ∉ Y := by
    rw [ez,mem_singleton]
    rintro rfl
    exact m.1 (unique m.2)
  exact ⟨a,b,c,d,na,miss b mb,miss c mc,nd.2,(info a ma).2,(info b mb.2).2,(info c mc.2).2,
    nd.1,mb.1.symm,mc.1.symm,(info a ma).1,bc,(info b mb.2).1,(info c mc.2).1⟩

theorem spokes {X Y : Finset C} (x : X.card = 1) (y : Y.card = 1) (a b c : C) :
    ∃ u v : C, u ∉ X ∧ u ∉ Y ∧ v ∉ X ∧ v ∉ Y ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ c ≠ v ∧ u ≠ v := by
  have lim := card_union_le X Y
  obtain ⟨u,_,nu⟩ := exists_mem_notMem_of_card_lt_card
    (show (X ∪ Y ∪ {a,b}).card < (univ : Finset C).card by
      have := card_union_le (X ∪ Y) {a,b}
      have : ({a,b} : Finset C).card ≤ 2 := card_le_two
      rw [card_univ,Fintype.card_fin]
      omega)
  obtain ⟨v,_,nv⟩ := exists_mem_notMem_of_card_lt_card
    (show (X ∪ Y ∪ {a,c,u}).card < (univ : Finset C).card by
      have := card_union_le (X ∪ Y) {a,c,u}
      have : ({a,c,u} : Finset C).card ≤ 3 := card_le_three
      rw [card_univ,Fintype.card_fin]
      omega)
  simp only [mem_union,mem_insert,mem_singleton,not_or] at nu nv
  exact ⟨u,v,nu.1.1,nu.1.2,nv.1.1,nv.1.2,Ne.symm nu.2.1,Ne.symm nv.2.1,
    Ne.symm nu.2.2,Ne.symm nv.2.2.1,Ne.symm nv.2.2.2⟩

end Job
end Table
end EFL13M33Three.Outside.Regular.Leaf
