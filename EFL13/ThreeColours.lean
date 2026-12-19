module
public import EFL13.Cells
public import EFL13.Spiegel
public import EFL13.PairColour
@[expose] public section

namespace EFLThree

/-- The entries of a finite table can discharge this predicate by kernel reduction. -/
def ValidCentres (S T U : EFLPairs.Line 13) (a b c : Fin 13) : Prop :=
  EFLReflection.Reflects id S a ∧ EFLReflection.Reflects id T b ∧
  EFLReflection.Reflects id U c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

instance (S T U : EFLPairs.Line 13) (a b c : Fin 13) : Decidable (ValidCentres S T U a b c) := by
  unfold ValidCentres EFLReflection.Reflects
  infer_instance

private theorem transport_reflection (e : Fin 13 ≃ Fin 13) {L S : EFLPairs.Line 13}
    {a : Fin 13} (mem : ∀ x, e x ∈ S ↔ x ∈ L) (closed : EFLReflection.Reflects id S a) :
    EFLReflection.Reflects e L a := by
  intro x hx
  obtain ⟨y,hy,partner⟩ := closed (e x) ((mem x).mpr hx)
  exact ⟨e.symm y,(mem _).mp (by simpa using hy),by simpa using partner⟩

private def longCenter (A B : EFLPairs.Line 13) (a b c : Fin 13) (L : EFLPairs.Line 13) :=
  if L = A then a else if L = B then b else c

private theorem distinct_long_centres {A B C L M : EFLPairs.Line 13} {a b c : Fin 13}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hl : L=A ∨ L=B ∨ L=C)
    (hm : M=A ∨ M=B ∨ M=C) (eq : longCenter A B a b c L = longCenter A B a b c M) : L = M := by
  unfold longCenter at eq
  split_ifs at eq <;> grind

/-- Reflection centres for three canonical lines give a colouring
of any linear family whose long lines occur among A, B and C. -/
theorem three_coloured (F : EFLPairs.Family 13) (A B C S T U : EFLPairs.Line 13)
    (a b c : Fin 13) (e : Fin 13 ≃ Fin 13)
    (matched : ∀ x, kind S T U (e x) = kind A B C x) (cert : ValidCentres S T U a b c)
    (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (cover : ∀ L ∈ F, 3 ≤ L.card → L = A ∨ L = B ∨ L = C) :
    ∃ k, EFLPairs.Proper F k := by
  obtain ⟨s,t,u,ab,ac,bc⟩ := cert
  have cells := fun x => mem_of_kind_eq S T U A B C (e x) x (matched x)
  have ar := transport_reflection e (fun x => (cells x).1) s
  have br := transport_reflection e (fun x => (cells x).2.1) t
  have cr := transport_reflection e (fun x => (cells x).2.2) u
  let center := longCenter A B a b c
  refine ⟨EFLReflection.color e center, EFLReflection.proper_of_reflections F e e.injective center size linear ?_ ?_⟩
  · intro L member long
    by_cases la : L = A
    · simpa [la,center,longCenter] using ar
    by_cases lb : L = B
    · subst L
      simpa [la,center,longCenter] using br
    have lc : L = C := (cover L member long).resolve_left la |>.resolve_left lb
    subst L
    simpa [center,longCenter,la,lb] using cr
  · intro L lf M mf ll lm x _ _ fixL fixM
    have eq : center L = center M := (sub_eq_iff_eq_add.mp fixL).trans (sub_eq_iff_eq_add.mp fixM).symm
    exact distinct_long_centres ab ac bc (cover L lf ll) (cover M mf lm) eq

end EFLThree
