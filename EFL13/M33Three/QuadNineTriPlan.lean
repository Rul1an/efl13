module
public import EFL13.M33Three.QuadNineTriReserve
public import EFL13.M33Three.QuadNineMix
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

namespace Tri
def Edge (Y : Line) (T : Family) (e : Line) :=
  e ⊆ Y ∧ e.card = 2 ∧ ∀ t ∈ T, ¬ e ⊆ t

structure Plan (Y : Line) (T : Family) (A : Fin 4 → Family) where
  u : Shade
  ink : Line → Shade
  W : Fin 4 → Board
  bound : ∀ e, Edge Y T e → (ink e).val < u.val
  star : ∀ e, Edge Y T e → ∀ f, Edge Y T f → ¬ Disjoint e f → ink e = ink f → e = f
  row : ∀ i, Set.InjOn ink (↑(A i) : Set Line)
  valid : ∀ i, ∀ z ∈ W i, z.1 ∈ Y ∧ z.1 ∉ support (A i) ∧ z.2.val < u.val ∧
    (∀ e ∈ A i, ink e ≠ z.2) ∧ (∀ e, Edge Y T e → z.1 ∈ e → ink e ≠ z.2)
  points : ∀ i, Set.InjOn Prod.fst (↑(W i) : Set Cell)
  shades : ∀ i, Set.InjOn Prod.snd (↑(W i) : Set Cell)
  separate : ∀ i j, ∀ z ∈ W i, z ∈ W j → i = j
  quota : ∀ i, u.val ≤ 3 + 2*(A i).card + (W i).card

theorem offEdge (S : Quad F L) {M : Line} (m : M ∈ Hp F L)
    (nl : M ≠ L) (no : M ∉ outer F L) : Edge (outside L) (outer F L) (M \ L) := by
  have two := S.flat no m nl
  refine ⟨off_sub M L,two,?_⟩
  intro t ht sub
  have sz := S.g.linear M (mem_filter.mp m).1 t (mem_filter.mp (mem_filter.mp ht).1).1
    (fun eq => no (eq.symm ▸ ht))
  have le : (M \ L).card ≤ (M ∩ t).card :=
    card_le_card (fun _ h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,sub h⟩)
  omega

variable {P : Order4 F L}
def special (F : Family) (L M : Line) := M = L ∨ M ∈ outer F L
instance (F : Family) (L M : Line) : Decidable (special F L M) := by
  unfold special
  infer_instance

def colour (F : Family) (L : Line) (u : Shade) (ink : Line → Shade) (M : Line) :=
  low (if special F L M then u else ink (M \ L))

theorem common {M N : Line}
    (dis : ∀ m ∈ outer F L, ∀ n ∈ outer F L, m ≠ n → Disjoint m n)
    (hm : special F L M) (hn : special F L N) (ne : M ≠ N) : Disjoint M N := by
  rcases hm with rfl|a <;> rcases hn with rfl|b
  · exact (ne rfl).elim
  · exact (mem_filter.mp (mem_filter.mp b).1).2.symm
  · exact (mem_filter.mp (mem_filter.mp a).1).2
  · exact dis _ a _ b ne

theorem asRow (P : Order4 F L) {a : Point} (ha : a ∈ L) :
    P.R (P.index a) = pairsAt F L a := by
  unfold Order4.R
  rw [P.back _ ha]

theorem ordinary (S : Quad F L) {M : Line} (m : M ∈ Hp F L) (no : ¬ special F L M) :
    Edge (outside L) (outer F L) (M \ L) :=
  offEdge S m (fun e => no (.inl e)) (fun e => no (.inr e))

theorem Plan.proper (D : Plan (outside L) (outer F L) P.R) (S : Quad F L)
    (dis : ∀ m ∈ outer F L, ∀ n ∈ outer F L, m ≠ n → Disjoint m n)
    (M) (m : M ∈ Hp F L) (N) (n : N ∈ Hp F L) (ne : M ≠ N) (meet : ¬ Disjoint M N) :
    colour F L D.u D.ink M ≠ colour F L D.u D.ink N := by
  intro eq
  have same := low_inj eq
  split_ifs at same with a b b
  · exact meet (common dis a b ne)
  · exact (ne_of_lt (D.bound _ (ordinary S n b))) (congrArg Fin.val same.symm)
  · exact (ne_of_lt (D.bound _ (ordinary S m a))) (congrArg Fin.val same)
  obtain ⟨x,hx,kx⟩ := not_disjoint_iff.mp meet
  have e := ordinary S m a
  have f := ordinary S n b
  apply ne
  apply S.uniquePair (mem_filter.mp m).1 (mem_filter.mp n).1 e.2.1
  by_cases xl : x ∈ L
  · have row := D.row (P.index x)
    rw [asRow P xl] at row
    exact row (hitAnchor m (fun h => a (.inl h)) xl hx)
      (hitAnchor n (fun h => b (.inl h)) xl kx) same
  exact D.star _ e _ f (not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨hx,xl⟩,mem_sdiff.mpr ⟨kx,xl⟩⟩) same

end Tri
end EFL13M33Three.QuadNine
