module
public import EFL13.M33Three.LeafTableClaw
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}

theorem perm3 (a b d : I4) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    ∃ e : Equiv.Perm I4, e 0 = a ∧ e 1 = b ∧ e 2 = d := by
  obtain ⟨w,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,d} : Finset I4).card < (univ : Finset I4).card by
      rw [card_eq_three.mpr ⟨a,b,d,ab,ad,bd,rfl⟩,card_univ,Fintype.card_fin]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  have inj : Function.Injective (quad a b d w) := by
    intro x y g
    rcases index4 x with rfl|rfl|rfl|rfl <;> rcases index4 y with rfl|rfl|rfl|rfl <;>
      first | rfl | simp [quad] at g
    all_goals grind only
  exact ⟨Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩,rfl,rfl,rfl⟩

theorem perm2 (a b : I4) (ab : a ≠ b) :
    ∃ e : Equiv.Perm I4, e 0 = a ∧ e 1 = b := by
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset I4).card < (univ : Finset I4).card by
      rw [card_eq_two.mpr ⟨a,b,ab,rfl⟩,card_univ,Fintype.card_fin]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨e,g,h,_⟩ := perm3 a b d ab (Ne.symm out.1) (Ne.symm out.2)
  exact ⟨e,g,h⟩

theorem forcedClaw {G : I4 → I4 → Prop} {F : I4 → Finset C}
    (h : Local G F) (size : ∀ i, (F i).card = 1)
    (n : ¬ G 0 1) (m : ¬ G 0 2) : Works G F pale := by
  have k := h.close 0 1 2 (size _) (by decide) (by decide) n m
  have rev (a b) : ¬ G a b → ¬ G b a := mt (h.rev b a)
  have f (i j l : I4) (ij : i ≠ j) (il : i ≠ l) (i3 : i ≠ 3)
      (jl : j ≠ l) (j3 : j ≠ 3) (l3 : l ≠ 3) (p : ¬ G i j) (q : ¬ G i l) : G i 3 := by
    by_contra t
    have le := h.few i (size i) {j,l,3} (by simp [ij,il,i3]) (by
      intro b r
      simp only [mem_insert,mem_singleton] at r
      rcases r with rfl|rfl|rfl
      · exact p
      · exact q
      · exact t)
    rw [card_eq_three.mpr ⟨j,l,3,jl,j3,l3,rfl⟩] at le
    omega
  apply claw h size n m
  intro i ne
  rcases index4 i with rfl|rfl|rfl|rfl
  · exact f 0 1 2 (by decide) (by decide) ne (by decide) (by decide) (by decide) n m
  · exact f 1 0 2 (by decide) (by decide) ne (by decide) (by decide) (by decide) (rev _ _ n) k
  · exact f 2 0 1 (by decide) (by decide) ne (by decide) (by decide) (by decide) (rev _ _ m) (rev _ _ k)
  contradiction

theorem allow1111 : Allows (quad 1 1 1 1) := by
  intro G F h sz
  have size (i) : (F i).card = 1 := by rw [sz]; simp [quad]
  by_cases tri : ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ¬ G a b ∧ ¬ G a d
  · obtain ⟨a,b,d,ab,ad,bd,n,m⟩ := tri
    obtain ⟨e,x,y,z⟩ := perm3 a b d ab ad bd
    exact move e (forcedClaw (LocalMove h e) (fun i => size _) (by rwa [x,y]) (by rwa [x,z]))
  by_cases edge : ∃ a b, a ≠ b ∧ ¬ G a b
  · obtain ⟨a,b,ab,n⟩ := edge
    obtain ⟨e,x,y⟩ := perm2 a b ab
    have u : ¬ G (e 0) (e 1) := by rwa [x,y]
    have yes (i j k : I4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
        (no : ¬ G (e i) (e j)) : G (e i) (e k) := by
      by_contra m
      exact tri ⟨_,_,_,e.injective.ne ij,e.injective.ne ik,e.injective.ne jk,no,m⟩
    have v := mt (h.rev _ _) u
    exact move e (cycle (LocalMove h e) (fun _ => size _)
      (yes 0 1 2 (by decide) (by decide) (by decide) u)
      (yes 0 1 3 (by decide) (by decide) (by decide) u)
      (yes 1 0 2 (by decide) (by decide) (by decide) v)
      (yes 1 0 3 (by decide) (by decide) (by decide) v) (fun g => (u g).elim))
  have all (i j) (n : i ≠ j) : G i j := by_contra fun m => edge ⟨i,j,n,m⟩
  exact cycle h size (all _ _ (by decide)) (all _ _ (by decide)) (all _ _ (by decide))
    (all _ _ (by decide)) (fun _ => all _ _ (by decide))

end Table
end EFL13M33Three.Outside.Regular.Leaf
