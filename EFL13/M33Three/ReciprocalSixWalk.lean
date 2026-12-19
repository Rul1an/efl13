module
public import EFL13.M33Three.ReciprocalSixTicket
public import EFL13.M33Three.ReciprocalAddress
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def Clean (R : Finset ℕ) (is : List Low) (u : ℕ) : Prop :=
  ∀ i ∈ is, ∀ x ∈ doubles i, x ∈ R → u.testBit (x%64) = false

theorem cover {R : Finset ℕ} {b : List ℕ} (h : Ready R b)
    (is : List Low) (u : ℕ) (a : List ℕ) (nd : is.Nodup)
    (acc : ∀ x ∈ a, x ∈ R) (ok : Clean R is u) :
    ∃ t ∈ walk (is.map (rows b)) u a, ∀ x ∈ t, x ∈ R := by
  induction is generalizing u a with
  | nil => exact ⟨a,by simp [walk],acc⟩
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨p,hp,eq,valid⟩ := chooseTicket h i
    have free : u &&& p.1 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and,eq]
      by_cases hit : (flags p.2).testBit k = true
      · obtain ⟨x,m,rfl⟩ := (flags_mem _ _).mp hit
        rw [ok i (by simp) x (valid x m).2 (valid x m).1]
        simp
      simp [hit]
    have clean : Clean R is (u ||| p.1) := by
      intro j mj y dy my
      rw [Nat.testBit_or,eq,ok j (by simp [mj]) y dy my,Bool.false_or]
      by_contra! hbit
      obtain ⟨x,mx,e⟩ := (flags_mem _ _).mp (by simpa using hbit)
      have ne : i ≠ j := by rintro rfl;exact fresh mj
      have neg := noCollision i j ne x (valid x mx).2 y dy e
      rw [h.lin x (valid x mx).1 y my] at neg
      contradiction
    obtain ⟨t,mt,sub⟩ := ih _ (p.2 ++ a) rest
      (fun x m => (List.mem_append.mp m).elim (fun h => (valid x h).1) (acc x)) clean
    refine ⟨t,?_,sub⟩
    rw [List.map_cons,walk]
    exact List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr free⟩,mt⟩

theorem close (checked : AllPlans) (lin : EFL13Geometry.Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18)
    (σ : Fin 13 ↪ Fin 13) {plan : List ℕ × List Low} (m : plan ∈ plans)
    (h : Ready (Seven.Raw Q σ) plan.1) : Colorable Q := by
  obtain ⟨l,ml,sub⟩ := cover h plan.2 0 plan.1 (uniqueRows _ m) h.fixed
    (by intro i hi x mx r; simp)
  obtain ⟨len,nd,g,ok⟩ := checked _ m l ml
  apply paint lin sz cap (r := (l,g)) _ ok
  refine ⟨σ,Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    exact sub x (List.mem_toFinset.mp hx)
  change _ ≤ l.toFinset.card
  rw [List.toFinset_card_of_nodup nd,len]
  exact le_trans card_image_le (le_of_eq t)
end EFL13M33Three.Outside.SmallBook.Six
