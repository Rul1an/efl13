module
public import EFL13.M33Three.ReciprocalBank
@[expose] public section

namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset

def Blocks (A : Family) (g : Line → Fin 13) (M : Line) (u : Fin 13) :=
  ∃ L ∈ A, (L ∩ M).Nonempty ∧ g L = u

theorem rowObstruction {Q A S : Family} {a b : Fin 13}
    (lin : Linear Q) (ab : a ≠ b) (aq : A ⊆ Q) (sq : S ⊆ Q)
    (ha : ∀ L ∈ A, a ∈ L ∧ b ∉ L ∧ L.card ≤ 3)
    (hs : ∀ M ∈ S, b ∈ M ∧ a ∉ M ∧ M.card = 2)
    (g : Line → Fin 13) (inj : Set.InjOn g (↑A : Set Line)) :
    (∀ M ∈ S, ∀ u v, Blocks A g M u → Blocks A g M v → u=v) ∧
    (∀ u, ∀ M ∈ S, ∀ N ∈ S, ∀ P ∈ S, Blocks A g M u → Blocks A g N u →
      Blocks A g P u → M=N ∨ M=P ∨ N=P) ∧
    ((∀ L ∈ A, L.card = 2) → ∀ u, ∀ M ∈ S, ∀ N ∈ S, Blocks A g M u →
      Blocks A g N u → M=N) := by
  -- The row conditions already exclude equal anchors when a row is nonempty.
  have _ := ab
  classical
  -- The intersections avoid both anchors.
  have hit {L M : Line} (l : L ∈ A) (m : M ∈ S) (h : (L ∩ M).Nonempty) :
      (L.erase a ∩ M.erase b).Nonempty := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨pl,pm⟩ := mem_inter.mp hp
    exact ⟨p,mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => (hs M m).2.1 (e ▸ pm),pl⟩,
      mem_erase.mpr ⟨fun e => (ha L l).2.1 (e ▸ pl),pm⟩⟩⟩
  let F (u : Fin 13) := S.filter (fun M => Blocks A g M u)
  have bound {L : Line} (l : L ∈ A) : (F (g L)).card ≤ L.card - 1 := by
    let B (M : Line) := L.erase a ∩ M.erase b
    have pos (M) (m : M ∈ F (g L)) : 1 ≤ (B M).card := by
      obtain ⟨sm,K,k,h,e⟩ := mem_filter.mp m
      have eq : K = L := inj k l e
      subst K
      exact card_pos.mpr (hit l sm h)
    have dis (M) (m : M ∈ F (g L)) (N) (n : N ∈ F (g L)) (ne : M ≠ N) :
        Disjoint (B M) (B N) := by
      have sm := (mem_filter.mp m).1
      have sn := (mem_filter.mp n).1
      exact (punctured_disjoint lin b (sq sm) (sq sn) (hs M sm).1 (hs N sn).1 ne).mono
        inter_subset_right inter_subset_right
    have sub : (F (g L)).biUnion B ⊆ L.erase a := by
      intro p h
      obtain ⟨M,_,hp⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hp).1
    have total := card_le_card sub
    rw [card_biUnion dis,card_erase_of_mem (ha L l).1] at total
    simpa only [sum_const,smul_eq_mul,mul_one] using (sum_le_sum pos).trans total
  refine ⟨?_,?_,?_⟩
  · rintro M m u v ⟨L,l,h,rfl⟩ ⟨K,k,t,rfl⟩
    obtain ⟨p,hp⟩ := hit l m h
    obtain ⟨q,hq⟩ := hit k m t
    have one : (M.erase b).card ≤ 1 := by
      rw [card_erase_of_mem (hs M m).1,(hs M m).2.2]
    have eq := card_le_one.mp one p (mem_inter.mp hp).2 q (mem_inter.mp hq).2
    subst q
    apply congrArg g
    by_contra ne
    exact disjoint_left.mp (punctured_disjoint lin a (aq l) (aq k)
      (ha L l).1 (ha K k).1 ne) (mem_inter.mp hp).1 (mem_inter.mp hq).1
  · intro u M m N n P p hm hn hp
    obtain ⟨L,l,h,rfl⟩ := hm
    have hm : Blocks A g M (g L) := ⟨L,l,h,rfl⟩
    have all : ({M,N,P} : Family) ⊆ F (g L) :=
      insert_subset (mem_filter.mpr ⟨m,hm⟩) (insert_subset (mem_filter.mpr ⟨n,hn⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨p,hp⟩)))
    have le := (card_le_card all).trans (bound l)
    have top := (ha L l).2.2
    by_contra! h
    have three : ({M,N,P} : Family).card = 3 := by simp [h.1,h.2.1,h.2.2]
    omega
  · intro two u M m N n hm hn
    obtain ⟨L,l,h,rfl⟩ := hm
    have hm : Blocks A g M (g L) := ⟨L,l,h,rfl⟩
    have le := bound l
    rw [two L l] at le
    exact card_le_one.mp le M (mem_filter.mpr ⟨m,hm⟩) N (mem_filter.mpr ⟨n,hn⟩)

end EFL13M33Three.NineSplit
