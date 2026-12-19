module
public import EFL13.M33Three.QuadNinePartial
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
variable {R : Point → Board} {c : Line → Fin 13}

theorem PartialRows.trade (q : PartialRows F L c R) {a x : Point} {b : Shade}
    (m : (a,x) ∈ E F L) (safe : low b ∉ cols F L c a ∪ cols F L c x)
    (fresh : ∀ i ∈ L, ¬marked R (i,x)) :
    ∃ B, PartialRows F L c B ∧ marked B (a,x) ∧ ∀ i ∈ L, (R i).card ≤ (B i).card := by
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
  refine ⟨B,⟨?_,?_,?_,?_⟩,⟨b,by simp [B]⟩,?_⟩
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
