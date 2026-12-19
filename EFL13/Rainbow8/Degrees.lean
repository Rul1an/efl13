module
public import EFL13.Rainbow8.Uncovered
@[expose] public section
namespace EFLRainbow8
open Finset EFLOuter8
def repair (k : Nat → Fin 6) (choice : Fin 8 → Fin 5) (e : Fin 5 × Fin 8) :=
  e.2 ∈ uncovered k ∧ choice e.2 = e.1
instance (k) (choice) (e) : Decidable (repair k choice e) := inferInstanceAs (Decidable (_ ∧ _))
def rest (k : Nat → Fin 6) (choice : Fin 8 → Fin 5) := (crossings k).filter (fun e => ¬ repair k choice e)

private theorem free_of (k : Nat → Fin 6) {a x} (ok : (a,x) ∈ crossings k)
    {m} (hm : m ∈ edges) (key : k m = digit a) : x ∉ vertices m := by
  intro hx
  have n := (mem_filter.mp ok).2
  change (!edges.any fun n => (k n).val == a.val+1 && n.testBit x.val) = true at n
  have on : edges.any (fun n => (k n).val == a.val+1 && n.testBit x.val) = true :=
    List.any_eq_true.mpr ⟨m,hm,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (congrArg Fin.val key),(mem_filter.mp hx).2⟩⟩
  simp [on] at n
private theorem four_allowed : ∀ a ∈ edges, ∀ b ∈ edges, a &&& b = 0 →
    ((univ : Finset (Fin 8)).filter (fun x => x ∉ vertices a ∧ x ∉ vertices b)).card ≤ 4 := by decide +kernel

theorem residual_degree (k : Nat → Fin 6) (choice : Fin 8 → Fin 5)
    (legal : ∀ m ∈ edges, ∀ n ∈ edges, m ≠ n → k m ≠ 0 → k m = k n → m &&& n = 0)
    (heavy : ∀ i, 2 ≤ (assigned k i).card) (e : Fin 5 × Fin 8) :
    max (BKW.degL (rest k choice) e.1) (BKW.degR (rest k choice) e.2) ≤ 4 := by
  apply max_le
  · obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp (heavy e.1)
    obtain ⟨me,mk⟩ := mem_filter.mp hm
    obtain ⟨en,nk⟩ := mem_filter.mp hn
    have nz : k m ≠ 0 := mk ▸ (by decide +kernel : ∀ i, digit i ≠ 0) e.1
    have dis := legal m (List.mem_toFinset.mp me) n (List.mem_toFinset.mp en) ne nz (mk.trans nk.symm)
    let L := (rest k choice).filter fun f => f.1=e.1
    have inj : (↑L : Set (Fin 5 × Fin 8)).InjOn Prod.snd := by
      intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
    change L.card ≤ 4
    rw [← card_image_of_injOn inj]
    refine (card_le_card ?_).trans (four_allowed m (List.mem_toFinset.mp me) n (List.mem_toFinset.mp en) dis)
    intro x hx
    obtain ⟨⟨a,y⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨h,al⟩ := mem_filter.mp hp
    change a=e.1 at al
    exact mem_filter.mpr ⟨mem_univ _,free_of k (mem_filter.mp h).1 (List.mem_toFinset.mp me) (al ▸ mk),
      free_of k (mem_filter.mp h).1 (List.mem_toFinset.mp en) (al ▸ nk)⟩
  · have lost : ∃ a : Fin 5, (a,e.2) ∉ rest k choice := by
      by_cases hx : e.2 ∈ uncovered k
      · exact ⟨choice e.2,fun hr => (mem_filter.mp hr).2 ⟨hx,rfl⟩⟩
      · have someM : ∃ m ∈ edges, e.2 ∈ vertices m ∧ k m ≠ 0 := by
          simpa [uncovered,not_forall] using hx
        obtain ⟨m,hm,xm,nz⟩ := someM
        have index : ∀ z : Fin 6, z ≠ 0 → ∃ a : Fin 5, z = digit a := by decide +kernel
        obtain ⟨a,ka⟩ := index _ nz
        exact ⟨a,fun hr => free_of k (mem_filter.mp hr).1 hm ka xm⟩
    obtain ⟨a,no⟩ := lost
    let R := (rest k choice).filter fun f => f.2=e.2
    have inj : (↑R : Set (Fin 5 × Fin 8)).InjOn Prod.fst := by
      intro f hf g hg eq
      exact Prod.ext eq ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
    change R.card ≤ 4
    rw [← card_image_of_injOn inj]
    refine (card_le_card ?_).trans (show (univ.erase a).card ≤ 4 by simp)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun aa => no ((Prod.ext aa eq : p=(a,e.2)) ▸ h),mem_univ _⟩
end EFLRainbow8
