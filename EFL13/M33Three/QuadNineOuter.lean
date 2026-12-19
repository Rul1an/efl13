module
public import EFL13.M33Three.QuadNineRoots
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 2600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}

theorem Quad.flat (S : Quad F L) (exclude : M ∉ outer F L)
    (h : M ∈ Hp F L) (ne : M ≠ L) : (M \ L).card = 2 := by
  rcases hp_cases h with e|m|o
  · contradiction
  · exact (S.anc m).2.2
  rw [out_sdiff o]
  have fm := (mem_filter.mp o).1
  have cap := S.cap M fm ne
  have low := S.g.size M fm
  by_contra v
  exact exclude (mem_filter.mpr ⟨o,by omega⟩)

theorem Quad.core (S : Quad F L)
    (lab : Set.InjOn p (↑(outside L) : Set Point))
    (rb : ∀ a ∈ L, Rainbow p u (pairsAt F L a))
    (hm : M ∈ Hp F L) (hn : N ∈ Hp F L) (ne : M ≠ N) (touch : ¬ Disjoint M N)
    (dm : M ∉ outer F L) (dn : N ∉ outer F L) :
    cyclic L p u M ≠ cyclic L p u N := by
  intro eq
  obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp touch
  have same := low_inj eq
  by_cases xl : x ∈ L
  · have R := rb x xl
    split_ifs at same with ml nl nl
    · exact ne (ml.trans nl.symm)
    · exact R.spare _ (hitAnchor hn nl xl kx) same.symm
    · exact R.spare _ (hitAnchor hm ml xl hx) same
    · have d := R.separate (hitAnchor hm ml xl hx) (hitAnchor hn nl xl kx) same
      exact ne (S.uniquePair (mem_filter.mp hm).1 (mem_filter.mp hn).1 (S.flat dm hm ml) d)
  · have ml : M ≠ L := fun e => xl (e ▸ hx)
    have nl : N ≠ L := fun e => xl (e ▸ kx)
    simp only [ml,nl,↓reduceIte] at same
    have pair := S.flat dm hm ml
    have d := mid_separate lab (off_sub M L) (off_sub N L) pair (S.flat dn hn nl)
      (mem_sdiff.mpr ⟨hx,xl⟩) (mem_sdiff.mpr ⟨kx,xl⟩) same
    exact ne (S.uniquePair (mem_filter.mp hm).1 (mem_filter.mp hn).1 pair d)

def combined (F : Finset Line) (L : Line) (p : Lab) (u : Shade)
    (H : Line → Fin 4) (M : Line) := if M ∈ outer F L then high (H M) else cyclic L p u M

def OutsideProper (F : Finset Line) (L : Line) (H : Line → Fin 4) :=
  ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → ¬ Disjoint M N → H M ≠ H N

theorem high_inj : Function.Injective high := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (show 9+i.val = 9+j.val from congrArg Fin.val h))

theorem away (i : Fin 4) (p : Lab) (u : Shade) (L M : Line) :
    high i ≠ cyclic L p u M := by
  exact (by decide +kernel : ∀ i j, high i ≠ low j) i _

theorem Quad.combine (S : Quad F L) (lab : Set.InjOn p (↑(outside L) : Set Point))
    (rb : ∀ a ∈ L, Rainbow p u (pairsAt F L a)) {H : Line → Fin 4} (proper : OutsideProper F L H)
    (hm : M ∈ Hp F L) (hn : N ∈ Hp F L) (ne : M ≠ N) (touch : ¬ Disjoint M N) :
    combined F L p u H M ≠ combined F L p u H N := by
  unfold combined
  split_ifs with m n n
  · exact fun e => proper M m N n ne touch (high_inj e)
  · exact away _ _ _ _ _
  · exact (away _ _ _ _ _).symm
  · exact S.core lab rb hm hn ne touch m n
end EFL13M33Three.QuadNine
