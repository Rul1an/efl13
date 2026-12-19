module
public import EFL13.M33Three.QuadNineRowFamily
public import EFL13.M33Three.QuadNineRowCommon
public import EFL13.M33Three.QuadNineRowLong
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem byPalette {k : ℕ} (v : Trio) (js : List Job)
    (many : 3 ≤ k) (long : longOK k js = true)
    (short : js.all (commonOK v.1 v.2.1 v.2.2) = true) : Solved k v := by
  intro A h s _
  obtain ⟨j,m,rb⟩ := longOK_sound long h s
  have good := commonOK_sound (List.all_eq_true.mp short j m)
  let R := joinRows A v
  let W := joinRows ∅ v
  have same (i : Fin 4) (ne : i ≠ 0) : R i = W i := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    all_goals rfl
  refine ⟨Function.Embedding.refl _,Equiv.refl _,R,by simp,?_,Or.inl ?_⟩
  · intro i
    change send (Function.Embedding.refl _) (R i) = R i
    simp [send]
  · apply bank (R := R) (W := W) same (s.symm ▸ many : 3 ≤ A.card)
      [(label j.1,jobShade j)]
    · intro b hb
      rw [List.mem_singleton] at hb
      exact hb.symm ▸ good
    exact ⟨_,List.mem_singleton_self _,rb⟩

end EFL13M33Three.QuadNine.NineRows
