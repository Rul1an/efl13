module
public import EFL13.M33Three.ReciprocalWindow
public import EFL13.M33Three.QuadNineShelf
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset NineSplit
open QuadNine (net Row Works Shade)
set_option maxHeartbeats 4400000
variable {Q : Family} {T M N : Line} {a b : Fin 13}

def fan60 (Q : Family) (T : Line) (x : Fin 13) :=
  ((tri Q).filter (x ∈ ·)).erase T
def row60 (Q : Family) (T : Line) (x : Fin 13) :=
  (fan60 Q T x).image (fun M => M \ T)

theorem fanPair60 (lin : Linear Q) (t : T ∈ tri Q) (x : a ∈ T)
    (m : M ∈ fan60 Q T a) : (M \ T).card = 2 := by
  obtain ⟨ne,u⟩ := mem_erase.mp m
  obtain ⟨mt,am⟩ := mem_filter.mp u
  obtain ⟨mq,d⟩ := mem_filter.mp mt
  have := lin M mq T (mem_filter.mp t).1 ne
  have := card_pos.mpr (show (M ∩ T).Nonempty from ⟨a,mem_inter.mpr ⟨am,x⟩⟩)
  have := card_sdiff_add_card_inter M T
  omega

theorem same60 (g : LL.Space Q) (m : M ∈ Q) (n : N ∈ Q)
    (two : 2 ≤ (M \ T).card) (eq : M \ T = N \ T) : M = N := by
  obtain ⟨P,s,u⟩ := exists_subset_card_eq two
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp u
  have h := s (show x ∈ ({x,y} : Line) by simp)
  have k := s (show y ∈ ({x,y} : Line) by simp)
  exact g.eq m n ne (mem_sdiff.mp h).1 (mem_sdiff.mp k).1
    (mem_sdiff.mp (eq ▸ h : x ∈ N \ T)).1 (mem_sdiff.mp (eq ▸ k : y ∈ N \ T)).1

theorem rowLaw60 (g : LL.Space Q) (t : T ∈ tri Q) (x : a ∈ T) :
    Row Tᶜ (row60 Q T a) ∧ (row60 Q T a).card + 1 = degree Q a := by
  have mq {M} (m : M ∈ fan60 Q T a) : M ∈ Q :=
    (mem_filter.mp (mem_filter.mp (mem_erase.mp m).2).1).1
  constructor
  · constructor
    · intro e h
      obtain ⟨M,_,rfl⟩ := mem_image.mp h
      exact fun _ u => mem_compl.mpr (mem_sdiff.mp u).2
    · intro e h
      obtain ⟨M,m,rfl⟩ := mem_image.mp h
      exact fanPair60 g.linear t x m
    intro e h f k ne
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    obtain ⟨N,n,rfl⟩ := mem_image.mp k
    apply disjoint_left.mpr
    intro p u v
    have d : p ≠ a := fun e => (mem_sdiff.mp u).2 (e.symm ▸ x)
    exact ne (congrArg (fun U => U \ T) (g.eq (mq m) (mq n) d (mem_sdiff.mp u).1
      (mem_filter.mp (mem_erase.mp m).2).2 (mem_sdiff.mp v).1 (mem_filter.mp (mem_erase.mp n).2).2))
  have inj : Set.InjOn (fun M => M \ T) (↑(fan60 Q T a) : Set Line) :=
    fun _ m _ n eq => same60 g (mq m) (mq n) (fanPair60 g.linear t x m).ge eq
  rw [row60,card_image_of_injOn inj]
  exact card_erase_add_one (mem_filter.mpr ⟨t,x⟩)

theorem apart60 (g : LL.Space Q) (t : T ∈ tri Q) (x : a ∈ T) (y : b ∈ T) (ne : a ≠ b) :
    Disjoint (row60 Q T a) (row60 Q T b) := by
  apply disjoint_left.mpr
  intro e h k
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  obtain ⟨N,n,eq⟩ := mem_image.mp k
  obtain ⟨mt,am⟩ := mem_filter.mp (mem_erase.mp m).2
  obtain ⟨nt,bn⟩ := mem_filter.mp (mem_erase.mp n).2
  have mq := (mem_filter.mp mt).1
  have same := same60 g mq (mem_filter.mp nt).1 (fanPair60 g.linear t x m).ge eq.symm
  exact (mem_erase.mp m).1 (g.eq mq (mem_filter.mp t).1 ne am (same.symm ▸ bn) x y)

theorem projected60 (g : LL.Space Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : T ∈ tri Q)
    (m : M ∈ core Q T) : M \ T ∈ net Tᶜ (away Q T) ∧ 2 ≤ (M \ T).card := by
  obtain ⟨u,kind⟩ := mem_filter.mp m
  obtain ⟨ne,mq⟩ := mem_erase.mp u
  have z := g.size _ mq
  have lim := cap _ mq
  have l := g.linear M mq T (mem_filter.mp t).1 ne
  have size := card_sdiff_add_card_inter M T
  have bound : 2 ≤ (M \ T).card := by
    rcases kind with h|h
    · omega
    rw [sdiff_eq_self_of_disjoint h]
    exact z
  refine ⟨?_,bound⟩
  by_cases two : (M \ T).card = 2
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,two⟩,?_⟩)
    intro U k sub
    obtain ⟨tu,none⟩ := mem_filter.mp k
    have diff : M ≠ U := by
      intro e
      subst U
      rw [inter_comm] at none
      have := (mem_filter.mp tu).2
      omega
    have b := g.linear M mq U (mem_filter.mp tu).1 diff
    have h : M \ T ⊆ M ∩ U := subset_inter sdiff_subset sub
    have := card_le_card h
    omega
  have clear : Disjoint M T := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [sdiff_eq_self_of_disjoint clear]
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mq,by omega⟩,by rw [inter_comm];omega⟩)
end EFL13M33Three.Outside
