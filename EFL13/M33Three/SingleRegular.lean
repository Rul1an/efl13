module
public import EFL13.M33Three.SingleDegrees
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {x h k : Fin 13} {T : Line}

theorem centre (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (small : S.card ≤ 13) (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2)
    (leaf : (low S 1).card = 1) :
    ∃ T ∈ S, (touch S T).card = 6 ∧ ∀ A ∈ S.erase T, (touch (S.erase T) A).card = 6 := by
  obtain ⟨z,hz⟩ := card_eq_one.mp leaf
  have one (p) : degree S p = 1 ↔ p = z := by
    simpa [low] using Finset.ext_iff.mp hz p
  have dz := (one z).mpr rfl
  obtain ⟨T,st,he,zt⟩ := pin lin sub crit cap hh z dz
  have two := (spectrum lin sub crit small cap hh).1
  have four (p) (hp : p ∈ T.erase z) : degree S p = 4 := by
    have mem : p ∈ high S := by rwa [he]
    exact le_antisymm (cap p) (mem_filter.mp mem).2
  have n := touch_score lin sub st
  rw [← add_sum_erase _ _ zt,dz,sum_congr rfl four,sum_const,smul_eq_mul,
    card_erase_of_mem zt,(mem_filter.mp (sub st)).2] at n
  refine ⟨T,st,by omega,?_⟩
  intro A ha
  have sub' := (erase_subset T S).trans sub
  have point (p) (pa : p ∈ A) : degree (S.erase T) p = 3 := by
    have pos : 0 < degree (S.erase T) p := by
      rw [degree,tri_sub sub']
      exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,pa⟩⟩
    have ne : degree S p ≠ 2 := by
      intro eq
      have m : p ∈ low S 2 := mem_filter.mpr ⟨mem_univ _,eq⟩
      rw [card_eq_zero.mp two] at m
      exact notMem_empty _ m
    have relation : degree (S.erase T) p = ((S.filter (p ∈ ·)).erase T).card := by
      rw [degree,tri_sub sub']
      congr 1
      ext U
      simp only [mem_filter,mem_erase]
      tauto
    have size : (S.filter (p ∈ ·)).card = degree S p := by rw [degree,tri_sub sub]
    by_cases pt : p ∈ T
    · rw [relation,card_erase_of_mem (mem_filter.mpr ⟨st,pt⟩),size] at pos ⊢
      have pz : p ≠ z := fun e => by rw [e,dz] at pos; omega
      rw [four p (mem_erase.mpr ⟨pz,pt⟩)]
    have miss : T ∉ S.filter (p ∈ ·) := fun j => pt (mem_filter.mp j).2
    rw [relation,erase_eq_of_notMem miss,size] at pos ⊢
    have no : degree S p ≠ 1 := fun e => pt (((one p).mp e).symm ▸ zt)
    have small : ¬4 ≤ degree S p := by
      intro highP
      have hit : p ∈ high S := mem_filter.mpr ⟨mem_univ _,highP⟩
      rw [he] at hit
      exact pt (mem_erase.mp hit).2
    omega
  have eq := touch_score lin sub' ha
  rw [sum_congr rfl point,sum_const,smul_eq_mul,(mem_filter.mp (sub' ha)).2] at eq
  omega

theorem leaf_clique (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (small : S.card ≤ 13) (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2)
    (leaf : (low S 1).card = 1) : ∃ U ⊆ S, U.card = 7 ∧ AllMeet U := by
  obtain ⟨L,sl,six,reg⟩ := centre lin sub crit small cap hh leaf
  have incl : touch S L ⊆ S.erase L := filter_subset _ _
  have stuck : Stuck S := by
    by_contra no
    apply crit.1
    simpa only [tri_sub sub] using unstuck no
  unfold Stuck at stuck
  rw [tri_sub sub] at stuck
  refine ⟨insert L (touch S L),insert_subset sl (incl.trans (erase_subset _ _)),?_,?_⟩
  · rw [card_insert_of_notMem (by simp [touch]),six]
  intro X hx Y hy
  rcases mem_insert.mp hx with rfl|a
  · rcases mem_insert.mp hy with rfl|b
    · exact card_pos.mp (by rw [inter_self,(mem_filter.mp (sub sl)).2]; decide)
    exact (mem_filter.mp b).2
  rcases mem_insert.mp hy with rfl|b
  · rw [inter_comm]; exact (mem_filter.mp a).2
  by_contra dis
  have empty : (X ∩ Y).card = 0 := by
    by_contra! h
    exact dis (card_pos.mp (by omega))
  have sx := (adjacent_data a).2
  have sy := (adjacent_data b).2
  have xy : X ≠ Y := fun e => by rw [e,inter_self,(mem_filter.mp (sub sy)).2] at empty; contradiction
  obtain ⟨R,rs,rx,ry,⟨U,ru,ux,uy⟩,cost⟩ := stuck X sx Y sy empty
  have miss : L ∉ R := by
    intro rl
    have bound := cost L rl (adjacent_data a).1.symm (adjacent_data b).1.symm
    have both : X ∈ touch R L ∧ Y ∈ touch R L :=
      ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨(adjacent_data a).1,rx⟩,(mem_filter.mp a).2⟩,
       mem_filter.mpr ⟨mem_erase.mpr ⟨(adjacent_data b).1,ry⟩,(mem_filter.mp b).2⟩⟩
    rw [Cost,ite_eq_left both] at bound
    have := card_le_card (touch_mono rs L)
    omega
  exact pins_work (by rw [card_erase_of_mem sl]; omega) reg (incl a) (incl b) xy empty
    (fun V hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv),rs hv⟩) rx ry ru ux uy cost

end EFL13M33Three.Outside.Regular.Single
