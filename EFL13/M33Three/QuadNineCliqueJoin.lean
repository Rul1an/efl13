module
public import EFL13.M33Three.QuadNineFieldClique
public import EFL13.M33Three.QuadNineMove
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13Geometry (Family)

theorem cliqueShortNe {A B : Family} (σ : Point ↪ Point) (sa : A.card = 2)
    (ab : Disjoint A B) : send σ A ≠ send σ B := by
  intro eq
  have off := send_apart σ ab
  rw [← eq] at off
  have size := send_size σ A
  have empty : send σ A = ∅ := disjoint_self.mp off
  rw [empty,card_empty,sa] at size
  contradiction

theorem cliqueJoin {F : Family} {L : Line} (T : Order4 F L) (σ : Point ↪ Point)
    (out : (outside L).map σ = firstNine) (ρ : Fin 4 → Fin 4) (inj : Function.Injective ρ) :
    ∃ τ : Point ↪ Point, (∀ x ∈ outside L, τ x = σ x) ∧
      (∀ i : Fin 4, τ (T.anchor i).val = (⟨9+(ρ i).val,by omega⟩ : Point)) ∧
      L.map τ = ({9,10,11,12} : Line) := by
  let top (i : Fin 4) : Point := ⟨9+i.val,Nat.add_lt_add_left i.isLt 9⟩
  let f (x : Point) := if x ∈ L then top (ρ (T.index x)) else σ x
  have low (x : Point) (hx : x ∉ L) : (σ x).val < 9 := by
    have mem : σ x ∈ firstNine := out ▸ mem_map_of_mem σ
      (show x ∈ outside L from mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    obtain ⟨j,_,eq⟩ := mem_map.mp mem
    rw [← eq]
    exact j.isLt
  have split (x : Point) (hx : x ∉ L) (i : Fin 4) : σ x ≠ top i := by
    intro e
    have le := low x hx
    rw [e] at le
    change 9 + i.val < 9 at le
    omega
  have injTop : Function.Injective top := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have fi : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split_ifs at eq with hx hy hy
    · exact T.unique hx hy (inj (injTop eq))
    · exact (split y hy _ eq.symm).elim
    · exact (split x hx _ eq).elim
    · exact σ.injective eq
  let τ : Point ↪ Point := ⟨f,fi⟩
  refine ⟨τ,?_,?_,?_⟩
  · intro x hx
    exact ite_eq_right (mem_sdiff.mp hx).2
  · intro i
    change f (T.anchor i).val = top (ρ i)
    simp [f,Order4.index,(T.anchor i).property]
  · have four : L.card = 4 := by
      simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr T.anchor).symm
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      change f y ∈ ({9,10,11,12} : Line)
      rw [show f y = top (ρ (T.index y)) from ite_eq_left hy]
      exact (by decide +kernel : ∀ i : Fin 4, (⟨9+i.val,Nat.add_lt_add_left i.isLt 9⟩ : Point) ∈ ({9,10,11,12} : Line)) _
    · rw [card_map,four]
      decide

end EFL13M33Three.QuadNine
