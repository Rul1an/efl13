module
public import EFL13.Outer8.DigitEnum
@[expose] public section
namespace EFLOuter8
abbrev Digit := Fin 6
/-- Each new anchor receives the next available label; zero denotes an exterior block. -/
def Restricted (k : Nat) : List Digit → Prop
  | [] => True
  | x :: xs => x.val ≤ k+1 ∧ Restricted (max k x.val) xs

theorem first_seen (xs : List Digit) (k : Nat) :
    ∃ p : Equiv.Perm Digit, (∀ a : Digit, a.val ≤ k → p a = a) ∧ Restricted k (xs.map p) := by
  cases xs with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl,True.intro⟩
  | cons x xs =>
    by_cases small : x.val ≤ k+1
    · obtain ⟨p,fix,rest⟩ := first_seen xs (max k x.val)
      have same := fix x (le_max_right ..)
      exact ⟨p,fun a h => fix a (h.trans (le_max_left ..)),by simpa [Restricted,same,small] using rest⟩
    · let y : Digit := ⟨k+1,by omega⟩
      let swap := Equiv.swap x y
      have fixSwap (a : Digit) (ha : a.val ≤ k) : swap a = a := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro e;subst a;omega
        · intro e;subst a;change k+1 ≤ k at ha;omega
      obtain ⟨p,fix,rest⟩ := first_seen (xs.map swap) (k+1)
      refine ⟨swap.trans p,fun a h => ?_,?_⟩
      · simp only [Equiv.trans_apply,fixSwap a h];exact fix a (by omega)
      · have sy : swap x = y := Equiv.swap_apply_left ..
        have py : p y = y := fix y (by simp [y])
        have le : k ≤ y.val := by simp [y]
        simp only [List.map_cons,Restricted,Equiv.trans_apply,sy,py]
        refine ⟨le_rfl,?_⟩
        rw [max_eq_right le]
        simpa only [List.map_map,Equiv.coe_trans] using rest
termination_by xs.length
decreasing_by all_goals simp_all
end EFLOuter8
