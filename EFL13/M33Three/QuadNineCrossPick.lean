module
public import EFL13.M33Three.QuadNineCrossLow
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000
variable {F : Family} {L : Line}

variable {R : Point → Board} {c : Line → Fin 13}

theorem Quad.crossPick (S : Quad F L) {z : Point} (hz : z ∈ outside L)
    (one : deg (Anc F L) z = 1) (many : 12 ≤ (Anc F L).card)
    (few : (saturated F L).card ≤ 2) (f : Point → Point) :
    ∃ a, (a,z) ∈ E F L ∧ r F L a ≤ 3 ∧ a ∉ (wants F L).image f := by
  let G := L.filter (fun a => ({a,z} : Line) ∈ F)
  have size : 3 ≤ G.card := by
    have low := S.rightLower z hz
    rw [degR_eq (mem_sdiff.mp hz).2,one] at low
    exact Nat.le_of_succ_le_succ low
  have pair (a) (ha : a ∈ G) : (a,z) ∈ E F L := mem_E.mpr
    ⟨(mem_filter.mp ha).1,(mem_sdiff.mp hz).2,(mem_filter.mp ha).2⟩
  let U := (wants F L).image f
  have hid : U.card ≤ (hidden F L).card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  have small : U.card + (G ∩ saturated F L).card ≤ 2 := by
    by_cases h : (G ∩ saturated F L).Nonempty
    · obtain ⟨a,ma⟩ := h
      obtain ⟨g,b⟩ := mem_inter.mp ma
      have lim := S.vacantAt (pair a g) (by omega)
      rw [(mem_filter.mp b).2] at lim
      have le := card_le_card (inter_subset_right (s₁:=G) (s₂:=saturated F L))
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    by_cases low : ∃ a ∈ L, 4 ≤ r F L a
    · obtain ⟨a,ha,le⟩ := low
      have lim := S.vacant a ha
      omega
    push Not at low
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < G.card by omega)
    have lim := S.vacantAt (pair a ha) (by omega)
    have rows : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    have m := (mem_filter.mp ha).1
    have bd : (∑ y ∈ L.erase a, r F L y) ≤ ∑ _y ∈ L.erase a, 3 :=
      sum_le_sum fun y e => Nat.le_of_lt_succ (low y (mem_erase.mp e).2)
    rw [sum_const,card_erase_of_mem m,S.four,smul_eq_mul] at bd
    rw [← add_sum_erase L _ m] at rows
    omega
  by_contra! no
  have incl : G ⊆ U ∪ (G ∩ saturated F L) := by
    intro a h
    by_cases short : r F L a ≤ 3
    · exact mem_union_left _ (no a (pair a h) short)
    have ha := (mem_filter.mp h).1
    have cap := (S.row a ha).1
    exact mem_union_right _ (mem_inter.mpr ⟨h,mem_filter.mpr ⟨ha,by omega⟩⟩)
  have le := (card_le_card incl).trans (card_union_le _ _)
  omega

theorem PartialRows.keepTrade (q : PartialRows F L c R) {a x : Point} {b : Shade}
    (m : (a,x) ∈ E F L) (safe : low b ∉ cols F L c a ∪ cols F L c x)
    (fresh : ∀ i ∈ L, ¬marked R (i,x)) :
    ∃ B, PartialRows F L c B ∧ marked B (a,x) ∧ (∀ i ∈ L, (R i).card ≤ (B i).card) ∧ ∀ i, i ≠ a → B i = R i := by
  let W := (R a).filter (fun z => z.2 ≠ b)
  let B (i : Point) := if i=a then insert (x,b) W else R i
  have ha := (mem_E.mp m).1
  have old {i} (hi : i ∈ L) {z : Cell} (mem : z ∈ R i) : z.1 ≠ x := by
    intro eq
    exact fresh i hi ⟨z.2,by rw [← eq];exact mem⟩
  have split {i} {z : Cell} (mem : z ∈ B i) :
      (i=a ∧ z=(x,b)) ∨ (z ∈ R i ∧ (i=a → z.2 ≠ b)) := by
    unfold B at mem
    split at mem
    · next eq =>
        subst i
        rcases mem_insert.mp mem with e|h
        · exact .inl ⟨rfl,e⟩
        · exact .inr ⟨(mem_filter.mp h).1,fun _ => (mem_filter.mp h).2⟩
    · next ne => exact .inr ⟨mem,fun e => (ne e).elim⟩
  refine ⟨B,⟨?_,?_,?_,?_⟩,⟨b,by simp [B]⟩,?_,fun i h => by simp [B,h]⟩
  · intro i hi z mem
    rcases split mem with ⟨rfl,rfl⟩|⟨h,_⟩
    · exact ⟨m,safe⟩
    · exact q.valid i hi z h
  · intro i hi z h w k eq
    rcases split h with ⟨_,rfl⟩|⟨v,_⟩ <;> rcases split k with ⟨_,rfl⟩|⟨t,_⟩
    · rfl
    · exact (old hi t eq.symm).elim
    · exact (old hi v eq).elim
    · exact q.points i hi v t eq
  · intro i hi z h w k eq
    rcases split h with ⟨e,rfl⟩|⟨v,n⟩ <;> rcases split k with ⟨d,rfl⟩|⟨t,s⟩
    · rfl
    · exact (s e eq.symm).elim
    · exact (n d eq).elim
    · exact q.shades i hi v t eq
  · intro i hi j hj z h k
    rcases split h with ⟨e,t⟩|⟨v,_⟩ <;> rcases split k with ⟨d,s⟩|⟨w,_⟩
    · exact e.trans d.symm
    · exact (old hj w (congrArg Prod.fst t)).elim
    · exact (old hi v (congrArg Prod.fst s)).elim
    · exact q.separate i hi j hj z v w
  · intro i _
    unfold B
    split
    · next eq =>
        subst i
        have miss : (x,b) ∉ W := by simp [W]
        rw [card_insert_of_notMem miss]
        have small : ((R a).filter (fun z => ¬z.2 ≠ b)).card ≤ 1 := by
          apply card_le_one.mpr
          intro z h w k
          obtain ⟨v,e⟩ := mem_filter.mp h
          obtain ⟨t,d⟩ := mem_filter.mp k
          exact q.shades a ha v t ((not_ne_iff.mp e).trans (not_ne_iff.mp d).symm)
        have eq := card_filter_add_card_filter_not (s:=R a) (fun z => z.2 ≠ b)
        unfold W
        omega
    · exact le_rfl

end EFL13M33Three.QuadNine
