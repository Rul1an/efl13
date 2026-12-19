module
public import EFL13.M33Three.QuadNineNineSplit
public import EFL13.M33Three.QuadNineCliqueAtlas
public import EFL13.M33Three.QuadNineCliqueTriple
public import EFL13.M33Three.QuadNineSix3321
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
theorem done3321 : Handles (3,3,2,1) := by
  intro F L T S dis form
  by_cases small : (hidden F L).card ≤ 2
  · exact T.pin3321 S dis form small
  have cap := S.vacant _ (T.anchor 0).property
  rw [← T.size S] at cap
  apply T.six3321 S dis form
  simp only [Order4.form,Prod.mk.injEq] at form
  omega

def Open3222 (T : Order4 F L) :=
  T.form = (3,2,2,2) ∧ (support (T.R 1) ≠ support (T.R 2) ∨ support (T.R 1) ≠ support (T.R 3))

theorem remaining (T : Order4 F L) (S : Quad F L) (fail : ¬Colorable F)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 9 ≤ (Anc F L).card) :
    (Anc F L).card = 9 ∧ (T.form = (4,2,2,1) ∨ Open3222 T) := by
  obtain ⟨eq,ex⟩ := residual S fail dis many T
  refine ⟨eq,?_⟩
  rcases ex with h|h|h|h
  · exact (fail (Clique.done4410 T S dis h)).elim
  · exact .inl h
  · exact (fail (done3321 T S dis h)).elim
  right
  refine ⟨h,?_⟩
  by_contra! same
  exact fail (Clique.triple T S dis h same.1 same.2)

theorem emptyAnchor (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (many : 9 ≤ (Anc F L).card) (empty : ∃ a ∈ L, r F L a = 0) : Colorable F := by
  by_contra fail
  obtain ⟨T⟩ := S.order
  obtain ⟨a,ha,zero⟩ := empty
  have low := T.sorted (show T.index a ≤ 3 by exact Nat.le_of_lt_succ (T.index a).isLt)
  change r F L (T.anchor 3).val ≤ r F L (T.anchor (T.index a)).val at low
  rw [T.back a ha,zero,← T.size S] at low
  rcases (remaining T S fail dis many).2 with h|⟨h,_⟩ <;>
    simp only [Order4.form,Prod.mk.injEq] at h <;> omega

def Other3222 := ∀ {Q : Family} {K : Line} (T : Order4 Q K), Quad Q K →
    (∀ M ∈ outer Q K, ∀ N ∈ outer Q K, M ≠ N → Disjoint M N) → Open3222 T → Colorable Q

theorem nineSeparated (one : Handles (4,2,2,1)) (two : Other3222)
    {Q : Family} (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 9 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have S := makeQuad sz lin hl four cap (by omega)
  have more : count Q 3 ≤ count (completion Q) 3 := by
    apply card_le_card
    exact filter_subset_filter _ (subset_completion Q)
  rw [S.tally,outer_completion] at more
  apply of_completion
  by_contra fail
  obtain ⟨T⟩ := S.order
  have sep := separateCompletion dis
  rcases (remaining T S fail sep (by omega)).2 with h|h
  · exact fail (one T S sep h)
  exact fail (two T S sep h)
end NineRows
end EFL13M33Three.QuadNine
