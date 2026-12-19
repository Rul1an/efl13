module
public import EFL13.M33Three.FiveResRows

@[expose] public section
namespace EFL13M33Three.Vacancy.Res
open Finset EFLOuter8 EFLMask

abbrev bit (R : Rows) := atom (together R)
structure Best (B : Blocks) (v w a b : Nat) (R : Rows) : Prop extends Bad B R where
  top : ∀ S, Bad B S → bit S v w a → bit R v w a
  nextBit : ∀ S, Bad B S → (bit R v w a → bit S v w a) → bit S v w b → bit R v w b

theorem sufficient {B : Blocks} (v w a b : Nat)
    (refute : ∀ R, Best B v w a b R → False) : CoversRows B := by
  classical
  intro R legal
  by_contra no
  have bad : Bad B R := ⟨legal,no⟩
  have pick : ∃ U, Bad B U ∧ ∀ S, Bad B S → bit S v w a → bit U v w a := by
    by_cases q : ∃ U, Bad B U ∧ bit U v w a
    · obtain ⟨U,h,e⟩ := q
      exact ⟨U,h,fun _ _ _ => e⟩
    exact ⟨R,bad,fun S h e => (q ⟨S,h,e⟩).elim⟩
  obtain ⟨U,h,top⟩ := pick
  by_cases q : ∃ T, Bad B T ∧ (bit U v w a → bit T v w a) ∧ bit T v w b
  · obtain ⟨T,g,x,y⟩ := q
    exact refute T ⟨g,fun S z r => x (top S z r),fun _ _ _ _ => y⟩
  exact refute U ⟨h,top,fun T g x y => (q ⟨T,g,x,y⟩).elim⟩

def carries (v w i j : Nat) (e : Pt ↪ Pt) : Prop :=
  ((digit v i).map e = digit v j ∧ (digit w i).map e = digit w j) ∨
  ((digit v i).map e = digit w j ∧ (digit w i).map e = digit v j)

theorem carries.bitMove {v w i j : Nat} {e : Pt ↪ Pt} (t : carries v w i j e)
    {R : Rows} (h : bit R v w i) : bit (shift e R) v w j := by
  have m := moved h e
  rcases t with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at m
  · exact m
  obtain ⟨r,l,k⟩ := m
  exact ⟨r,k,l⟩

variable {B : Blocks} {v w a b : Nat} {R : Rows}
theorem Best.first (H : Best B v w a b R) (e : Pt ↪ Pt) (stable : ∀ x ∈ B, x.map e ∈ B)
    (i : Nat) (p n : Nat) (test : carries v w i a e ∧ p.testBit a ∧ n.testBit i) :
    Clause (bit R v w) p n := by
  intro off on
  exact off _ test.2.1 (H.top _ (H.toBad.shifted e stable) (test.1.bitMove (on _ test.2.2)))

theorem Best.second (H : Best B v w a b R) (e : Pt ↪ Pt) (stable : ∀ x ∈ B, x.map e ∈ B)
    (i : Nat) (p n : Nat) (test : carries v w i b e ∧ p.testBit b ∧ n.testBit i ∧
        (p.testBit a ∨ carries v w a a e)) :
    Clause (bit R v w) p n := by
  intro off on
  apply off _ test.2.1
  apply H.nextBit _ (H.toBad.shifted e stable) _ (test.1.bitMove (on _ test.2.2.1))
  intro h
  rcases test.2.2.2 with z|m
  · exact (off _ z h).elim
  exact m.bitMove h

theorem stableOf {s : List Nat} (e : Pt ↪ Pt)
    (test : ∀ x ∈ s, ∃ y ∈ s, (decode 8 x).map e = decode 8 y) :
    ∀ x ∈ sys s, x.map e ∈ sys s := by
  intro x h
  obtain ⟨b,hb,rfl⟩ := inSystem h
  obtain ⟨y,hy,q⟩ := test b hb
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,q.symm⟩)

end EFL13M33Three.Vacancy.Res
