module
public import EFL13.M33Three.FiveSafe

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW FiveRup

def Entry (A B C : Line) (r : Nat) (x : Point) :=
  r = 0 ∧ x ∈ A ∨ r = 1 ∧ x ∈ B ∨ r = 2 ∧ x ∈ C

def PaintRows (A B C : Line) (D : Point → Finset Nat) :=
  ∃ F : Nat → Point → Nat, (∀ r x, Entry A B C r x → F r x < 4 ∧ F r x ∉ D x) ∧
    (∀ r x y, Entry A B C r x → Entry A B C r y → x ≠ y → F r x ≠ F r y) ∧
    (∀ r s x, Entry A B C r x → Entry A B C s x → r ≠ s → F r x ≠ F s x)

theorem locate {A B C : Line} {p : Shape} {e : Equiv.Perm Point}
    (move : ∀ x, flags A B C (e x) = code p x) {r x} (h : Entry A B C r x) :
    (r,(e.symm x).val) ∈ cells p := by
  have he := move (e.symm x)
  rw [Equiv.apply_symm_apply,flags,code] at he
  split at he
  · rename_i hw
    simp only [Prod.mk.injEq] at he
    rcases h with ⟨rfl,a⟩|⟨rfl,b⟩|⟨rfl,c⟩
    · simp [cells,hw,← he.1,a]
    · simp [cells,hw,← he.2.1,b]
    · simp [cells,hw,← he.2.2,c]
  · simp only [Prod.mk.injEq,decide_eq_false_iff_not] at he
    rcases h with a|b|c
    · exact (he.1 a.2).elim
    · exact (he.2.1 b.2).elim
    · exact (he.2.2 c.2).elim

theorem complete (allFrames : ∀ p ∈ frames, Solved p) {A B C : Line} {D : Point → Finset Nat}
    (ha : A.card = 2) (hb : B.card = 4) (hc : C.card = 4) (h : Rules A B C D) :
    PaintRows A B C D := by
  obtain ⟨p,hp,g,e,move⟩ := normalize ha hb hc
  obtain ⟨f,ok,sep⟩ := allFrames p hp _ (safe g move h)
  refine ⟨fun r x => f (r,(e.symm x).val),?_,?_,?_⟩
  · intro r x hx
    obtain ⟨small,free,_⟩ := ok _ (locate move hx)
    refine ⟨small,fun bad => ?_⟩
    have pe : pt e (e.symm x).val = x := by
      unfold pt
      simp only [Nat.mod_eq_of_lt (e.symm x).isLt,Fin.eta,Equiv.apply_symm_apply]
    have used := (lookup e D (e.symm x).val _ small).mpr (by rw [pe];exact bad)
    exact Bool.false_ne_true (free.symm.trans used)
  · intro r x y hx hy ne
    exact sep _ (locate move hx) _ (locate move hy)
      (fun he => ne (e.symm.injective (Fin.ext (congrArg Prod.snd he)))) (.inl rfl)
  · intro r s x hr hs ne
    exact sep _ (locate move hr) _ (locate move hs) (fun he => ne (congrArg Prod.fst he)) (.inr rfl)
end EFL13M33Three.FiveBoard
