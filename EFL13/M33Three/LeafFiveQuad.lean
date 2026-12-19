module
public import EFL13.M33Three.LeafFiveForced
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Five
variable {p : P} {J : Line}

theorem quadLink (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (size : J.card = 4) (low : ∀ i ∈ J, degree Q i ≤ 2) :
    ∃ i ∈ J, ∃ j ∈ J, link Q i j := by
  by_contra! no
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < J.card)
  have w := low i hi
  obtain ⟨T,ht,y,hy,z,hz,ne,u,v⟩ := repeatLine lin cov cap (notMem_erase i J)
    (fun j hj => no i hi j (mem_erase.mp hj).2) (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨ix,yy⟩ := mem_erase.mp hy
  obtain ⟨iz,zz⟩ := mem_erase.mp hz
  obtain ⟨j,r⟩ := mem_filter.mp ht
  obtain ⟨m,k⟩ := mem_filter.mp j
  have eq : T = {y,z,i} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset u (insert_subset v (singleton_subset_iff.mpr r)))
    simp [ix,iz,ne,k]
  have sub : T ⊆ J := by
    rw [eq]
    exact insert_subset yy (insert_subset zz (singleton_subset_iff.mpr hi))
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < J.card by omega)
  have lo := low b hb
  obtain ⟨V,atb,s,hs,t,ht',diff,vs,vt⟩ := repeatLine lin cov cap out
    (fun c hc => no b hb c (sub hc)) (by omega)
  obtain ⟨o,bv⟩ := mem_filter.mp atb
  exact out (same lin (mem_filter.mp o).1 m diff vs vt hs ht' ▸ bv)

theorem internal (lin : Linear Q) (cov : Covers Q) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (ext : p ∉ J) (size : J.card = 4) (one : degree Q p = 1)
    (low : ∀ i ∈ J, degree Q i ≤ 2) (c : Line → C) :
    ∃ B, Internal p (insert p J) (link Q) (used (tri Q) c) B := by
  have bound (z) : (used (tri Q) c z).card ≤ degree Q z := card_image_le
  exact internalPalette ext size ((bound p).trans one.le)
    (fun i m => (bound i).trans (low i m)) (fun _ _ => flip) loop
    (leafLinks lin cov cap ext size one) (quadLink lin cov cap size low)
end Five
end EFL13M33Three.Outside.Regular.Leaf
