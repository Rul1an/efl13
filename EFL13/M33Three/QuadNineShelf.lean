module
public import EFL13.M33Three.QuadNineSieve
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
open EFL13Geometry (Family count)
def net (Y : Line) (T : Family) :=
  T ∪ (Y.powersetCard 2).filter (fun e => ∀ M ∈ T, ¬e ⊆ M)

def Fits (c : Line → Shade) (u : Shade) (A : Family) :=
  Set.InjOn c (↑A : Set Line) ∧ ∀ e ∈ A, c e ≠ u

def Works (Y : Line) (T : Family) (c : Line → Shade) :=
  ∀ M ∈ net Y T, ∀ N ∈ net Y T, M ≠ N → ¬ Disjoint M N → c M ≠ c N

def Shelf (F : Family) (L : Line) :=
  ∃ (c : Line → Shade) (u : Shade), Works (outside L) (outer F L) c ∧
    ∀ a ∈ L, Fits c u (pairsAt F L a)

theorem Quad.onNet (S : Quad F L) (m : M ∈ Hp F L) (ne : M ≠ L) :
    M \ L ∈ net (outside L) (outer F L) := by
  by_cases t : M ∈ outer F L
  · rw [out_sdiff (mem_filter.mp t).1]
    exact mem_union_left _ t
  have two := S.flat t m ne
  refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨off_sub M L,two⟩,?_⟩)
  intro N n sub
  have d : M ≠ N := fun eq => t (eq.symm ▸ n)
  have bd := S.g.linear M (mem_filter.mp m).1 N (mem_filter.mp (mem_filter.mp n).1).1 d
  have le : M \ L ⊆ M ∩ N := fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,sub h⟩
  have := card_le_card le
  omega

theorem Quad.fromShelf (S : Quad F L) (large : ∀ a ∈ L, 3 ≤ r F L a)
    (bank : Shelf F L) : Colorable F := by
  obtain ⟨c,u,works,fits⟩ := bank
  let C (M : Line) := low (if M=L then u else c (M \ L))
  have p : Paint F L C := by
    refine ⟨?_,fun M _ => (show (C M).val < 9 from Fin.isLt (if M=L then u else c (M \ L)))⟩
    intro M m N n ne hit eq
    obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp hit
    unfold C at eq
    have same := low_inj eq
    have unique (ml : M ≠ L) (e : M \ L = N \ L) : False := by
      have bd := S.g.linear M (mem_filter.mp m).1 N (mem_filter.mp n).1 ne
      have sub : M \ L ⊆ M ∩ N := fun _ h =>
        mem_inter.mpr ⟨(mem_sdiff.mp h).1,(mem_sdiff.mp (e ▸ h : _ ∈ N \ L)).1⟩
      have le := card_le_card sub
      have := (mem_filter.mp m).2.resolve_left ml
      omega
    by_cases xl : x ∈ L
    · obtain ⟨inj,free⟩ := fits x xl
      split_ifs at same with ml nl nl
      · exact ne (ml.trans nl.symm)
      · exact free _ (hitAnchor n nl xl kx) same.symm
      · exact free _ (hitAnchor m ml xl hx) same
      · exact unique ml (inj (hitAnchor m ml xl hx) (hitAnchor n nl xl kx) same)
    · have ml : M ≠ L := fun e => xl (e ▸ hx)
      have nl : N ≠ L := fun e => xl (e ▸ kx)
      simp only [ml,nl,↓reduceIte] at same
      exact works _ (S.onNet m ml) _ (S.onNet n nl) (unique ml)
        (not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨hx,xl⟩,mem_sdiff.mpr ⟨kx,xl⟩⟩) same
  have patch : Patch F L C (fun _ => ∅) := by
    constructor
    · simp
    · intro a ha z h;exact (notMem_empty _ h).elim
    · intro a ha z h;exact (notMem_empty _ h).elim
    · simp
    · intro a ha
      have := large _ ha
      omega
  exact patch.complete S.g S.hl S.four p

theorem Quad.threeHub (S : Quad F L) (total : count F 3 = 19) (n : (outer F L).card = 3)
    (palettes : Hub F L → Shelf F L) : Colorable F := by
  by_contra fail
  have h := (S.lanes fail).resolve_left (fun weak => by have := weak.1; omega)
  have full : ∀ a ∈ L, 3 ≤ r F L a := by
    intro a ha
    have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    have bd : (∑ y ∈ L.erase a, r F L y) ≤ ∑ _y ∈ L.erase a, 4 :=
      sum_le_sum fun y m => (S.row y (mem_erase.mp m).2).1
    rw [sum_const,card_erase_of_mem ha,S.four,smul_eq_mul] at bd
    rw [← add_sum_erase L _ ha] at rows
    rw [S.tally] at total
    omega
  exact fail (S.fromShelf full (palettes h))

end EFL13M33Three.QuadNine
