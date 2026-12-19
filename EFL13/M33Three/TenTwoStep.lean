module
public import EFL13.M33Three.TenTwoStart
public import EFL13.M33Three.TenRawThree

@[expose] public section
namespace EFL13M33Three.TenTwo
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Three.Outside EFL13M33Stars Finset

abbrev State := List Nat × List Nat
def placed (Q : Family) (a b : Fin 13) (n : Nat) (s : State) : Prop :=
  ∃ σ : Equiv.Perm (Fin 13), σ a=0 ∧ σ b=1 ∧ permFamily σ (fan Q a) = decoded s.1 ∧
  ∃ B : Family, B ⊆ fan Q b ∧ B.card=n ∧ permFamily σ B = decoded s.2

def added (x y : Fin 13) : Line := {1,x,y}
def Allowed (s : State) (x y : Fin 13) : Prop :=
  2 ≤ x.val ∧ x<y ∧ ∀ T ∈ decoded (s.1++s.2), (T ∩ added x y).card ≤ 1

def Step (s : State) (next : List State) : Prop :=
  ∀ x y, Allowed s x y → ∃ z ∈ next, ∃ τ : Equiv.Perm (Fin 13),
    τ 0=0 ∧ τ 1=1 ∧ permFamily τ (decoded s.1)=decoded z.1 ∧
      permFamily τ (insert (added x y) (decoded s.2))=decoded z.2

theorem trans_family (τ σ : Equiv.Perm (Fin 13)) (F : Family) :
    permFamily (σ.trans τ) F = permFamily τ (permFamily σ F) := by
  simp only [permFamily,image_image]
  apply image_congr
  intro L _
  change L.map (σ.toEmbedding.trans τ.toEmbedding) = (L.map σ.toEmbedding).map τ.toEmbedding
  rw [map_map]

/-- At each step any unused spoke of the physical second hub can be chosen. -/
theorem advance {Q : Family} (lin : Linear Q) (apart : ¬ Linked Q 2) {a b : Fin 13}
    (ne : a ≠ b) (ha : 2 < degree Q a) (hb : 2 < degree Q b)
    {n : Nat} (more : n < degree Q b) {s : State} (start : placed Q a b n s)
    {next : List State} (step : Step s next) : ∃ z ∈ next, placed Q a b (n+1) z := by
  classical
  obtain ⟨σ,sa,sb,red,B,sub,num,blue⟩ := start
  obtain ⟨L,hL,unused⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (fan Q b).card by rw [num]; exact more)
  obtain ⟨lt,pL⟩ := mem_filter.mp hL
  obtain ⟨ql,size⟩ := mem_filter.mp lt
  have noA : a ∉ L := fun al => apart ⟨L,lt,a,al,b,pL,ne,ha,hb⟩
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
      exact check N (mem_filter.mp (mem_filter.mp (sub hn)).1).1 (fun e => unused (e ▸ hn))
  obtain ⟨z,hz,τ,t0,t1,ar,bl⟩ := step i j test
  refine ⟨z,hz,σ.trans τ,by simp [sa,t0],by simp [sb,t1],?_,insert L B,
    insert_subset hL sub,by rw [card_insert_of_notMem unused,num],?_⟩
  · rw [trans_family,red,ar]
  · have moved : permFamily σ (insert L B)=insert (added i j) (decoded s.2) := by
      rw [← blue,← eqM]
      exact image_insert _ _ _
    rw [trans_family,moved,bl]
end EFL13M33Three.TenTwo
