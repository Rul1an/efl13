module
public import EFL13.M33Three.FanHall
@[expose] public section
namespace EFL13M33Three.ThreeLists
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C]

theorem pick {Y : Finset V} (L : V → Finset C)
    (rich : 3 ≤ (Y.filter fun y => 2 ≤ (L y).card).card)
    (spread : 3 ≤ (Y.biUnion L).card) :
    ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ i ∈ L a, ∃ j ∈ L b, ∃ k ∈ L c, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  let R := Y.filter fun y => 2 ≤ (L y).card
  change 3 ≤ R.card at rich
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (R.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((R.erase a).erase b).card by
    rw [card_erase_of_mem hb,card_erase_of_mem ha]; omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨cb,hc⟩ := mem_erase.mp hc
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨ya,na⟩ := mem_filter.mp ha
  obtain ⟨yb,nb⟩ := mem_filter.mp hb
  obtain ⟨yc,nc⟩ := mem_filter.mp hc
  have spare (y) (big : 2 ≤ (L y).card) (i : C) : ∃ j ∈ L y, j ≠ i := by
    obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset C).card < (L y).card by rw [card_singleton]; omega)
    exact ⟨j,hj,fun e => out (mem_singleton.mpr e)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (L a).card by omega)
  obtain ⟨j,hj,ji⟩ := spare b nb i
  obtain ⟨k,hk,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset C).card < (Y.biUnion L).card by
      have := card_insert_le i ({j} : Finset C)
      rw [card_singleton] at this
      omega)
  obtain ⟨z,yz,kz⟩ := mem_biUnion.mp hk
  simp only [mem_insert,mem_singleton,not_or] at out
  by_cases za : z = a
  · subst z
    obtain ⟨l,hl,lj⟩ := spare c nc j
    by_cases lk : l = k
    · exact ⟨a,ya,b,yb,c,yc,ba.symm,ca.symm,cb.symm,i,hi,j,hj,k,lk ▸ hl,ji.symm,Ne.symm out.1,Ne.symm out.2⟩
    exact ⟨a,ya,b,yb,c,yc,ba.symm,ca.symm,cb.symm,k,kz,j,hj,l,hl,out.2,Ne.symm lk,lj.symm⟩
  by_cases zb : z = b
  · subst z
    obtain ⟨l,hl,li⟩ := spare c nc i
    by_cases lk : l = k
    · exact ⟨a,ya,b,yb,c,yc,ba.symm,ca.symm,cb.symm,i,hi,j,hj,k,lk ▸ hl,ji.symm,Ne.symm out.1,Ne.symm out.2⟩
    exact ⟨a,ya,b,yb,c,yc,ba.symm,ca.symm,cb.symm,i,hi,k,kz,l,hl,Ne.symm out.1,li.symm,Ne.symm lk⟩
  exact ⟨a,ya,b,yb,z,yz,ba.symm,Ne.symm za,Ne.symm zb,i,hi,j,hj,k,kz,ji.symm,Ne.symm out.1,Ne.symm out.2⟩
end EFL13M33Three.ThreeLists
