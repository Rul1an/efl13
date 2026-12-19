module
public import EFL13.M33Three.TenLinkedFirst
public import EFL13.M33Three.TenTwoLinks

@[expose] public section
namespace EFL13M33Three.LinkedStar
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside TenTwo Finset

def Located (Q : Family) (a b : Fin 13) (T : Line) (n : Nat) (s : State) : Prop :=
  ∃ σ : Equiv.Perm (Fin 13), σ a=0 ∧ σ b=1 ∧ permFamily σ (fan Q a) = decoded s.1 ∧
  ∃ B : Family, B ⊆ (fan Q b).erase T ∧ B.card=n ∧ permFamily σ B = decoded s.2

theorem advance {Q : Family} (lin : Linear Q) {a b : Fin 13} {T : Line}
    (ne : a ≠ b) (common : T ∈ tri Q) (atT : a ∈ T) (btT : b ∈ T)
    {n : Nat} (more : n < ((fan Q b).erase T).card) {s : State} (start : Located Q a b T n s)
    {next : List State} (step : Step s next) : ∃ z ∈ next, Located Q a b T (n+1) z := by
  classical
  obtain ⟨σ,sa,sb,red,B,sub,num,blue⟩ := start
  obtain ⟨L,hL,unused⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < ((fan Q b).erase T).card by rw [num]; exact more)
  obtain ⟨other,spoke⟩ := mem_erase.mp hL
  obtain ⟨lt,pL⟩ := mem_filter.mp spoke
  obtain ⟨ql,size⟩ := mem_filter.mp lt
  have noA : a ∉ L := by
    intro al
    have sub2 : ({a,b} : Line) ⊆ L ∩ T := insert_subset (mem_inter.mpr ⟨al,atT⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨pL,btT⟩))
    have low2 := card_le_card sub2
    rw [card_pair ne] at low2
    have bound := lin _ ql _ (mem_filter.mp common).1 other
    omega
  let M := L.map σ.toEmbedding
  have one : (1 : Fin 13) ∈ M := sb ▸ mem_map_of_mem σ.toEmbedding pL
  have zero : (0 : Fin 13) ∉ M := by
    intro m
    obtain ⟨u,ul,eq⟩ := mem_map.mp m
    exact noA ((σ.injective (eq.trans sa.symm)) ▸ ul)
  have sizeM : M.card=3 := by simpa [M] using size
  obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp (show (M.erase 1).card=2 by rw [card_erase_of_mem one,sizeM])
  have xy : ∃ x y : Fin 13, 2 ≤ x.val ∧ x<y ∧ M = added x y := by
    have low (p : Fin 13) (h : p ∈ M.erase 1) : 2 ≤ p.val := by
      have zero' : p ≠ 0 := fun v => zero (v ▸ (mem_erase.mp h).2)
      have one' := (mem_erase.mp h).1
      have no0 : p.val ≠ 0 := fun v => zero' (Fin.ext v)
      have no1 : p.val ≠ 1 := fun v => one' (Fin.ext v)
      omega
    have lx : 2 ≤ x.val := low x (eq ▸ mem_insert_self _ _)
    have ly : 2 ≤ y.val := low y (eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have both : M = added x y := by unfold added; rw [← eq,insert_erase one]
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨x,y,lx,h,both⟩
    · exact ⟨y,x,ly,h,by rw [both]; unfold added; rw [pair_comm x y]⟩
  obtain ⟨i,j,low,order,eqM⟩ := xy
  have test : Allowed s i j := by
    refine ⟨low,order,?_⟩
    intro T ht
    rw [TenSlots.append_decode,← red,← blue] at ht
    have check (N : Line) (nq : N ∈ Q) (diffN : N ≠ L) :
        (N.map σ.toEmbedding ∩ added i j).card ≤ 1 := by
      rw [← eqM]
      change (N.map σ.toEmbedding ∩ L.map σ.toEmbedding).card ≤ 1
      rw [← map_inter,card_map]
      exact lin N nq L ql diffN
    rcases mem_union.mp ht with t|t
    · obtain ⟨N,hn,rfl⟩ := mem_image.mp t
      obtain ⟨nt,an⟩ := mem_filter.mp hn
      exact check N (mem_filter.mp nt).1 (fun e => noA (e ▸ an))
    · obtain ⟨N,hn,rfl⟩ := mem_image.mp t
      exact check N (mem_filter.mp (mem_filter.mp (mem_erase.mp (sub hn)).2).1).1 (fun e => unused (e ▸ hn))
  obtain ⟨z,hz,τ,t0,t1,ar,bl⟩ := step i j test
  refine ⟨z,hz,σ.trans τ,by simp [sa,t0],by simp [sb,t1],?_,insert L B,
    insert_subset hL sub,by rw [card_insert_of_notMem unused,num],?_⟩
  · rw [trans_family,red,ar]
  · have moved : permFamily σ (insert L B)=insert (added i j) (decoded s.2) := by
      rw [← blue,← eqM]
      exact image_insert _ _ _
    rw [trans_family,moved,bl]
end EFL13M33Three.LinkedStar
