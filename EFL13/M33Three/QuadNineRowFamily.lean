module
public import EFL13.M33Three.QuadNineNineSeven
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev Trio := Rep × Rep × Rep
def joinRows (A : Family) (v : Trio) : Fin 4 → Family :=
  ![A,base v.1,base v.2.1,base v.2.2]
def usedRows (v : Trio) := base v.1 ∪ base v.2.1 ∪ base v.2.2
def Solved (k : ℕ) (v : Trio) :=
  ∀ A : Family, Row firstNine A → A.card = k → Disjoint A (usedRows v) → Shows (joinRows A v)
def pool (k : ℕ) (v : Trio) :=
  EFLSlots.matches k (EFLOuter.gen (v.1 ++ v.2.1 ++ v.2.2) 9 2 511)
abbrev LegalShort (v : Trio) :=
  reprOf (usedRows v) (Function.Embedding.refl _) (v.1 ++ v.2.1 ++ v.2.2) ∧
  ∀ e ∈ usedRows v, e.card = 2

theorem solvePool {k : ℕ} {v : Trio} (ok : LegalShort v)
    (all : ∀ a ∈ pool k v, Shows (joinRows (base a) v)) : Solved k v := by
  intro A h s off
  obtain ⟨a,m,ha⟩ := nextRow (by simp : firstNine.map (Function.Embedding.refl _) = firstNine)
    h s ok.1 ok.2 off
  have eq := Clique.readRows ha
  have same : send (Function.Embedding.refl _) A = A := by simp [send]
  rw [← same,eq]
  exact all a m

theorem before {R U : Fin 4 → Family} (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4))
    (stay : firstNine.map γ = firstNine) (align : ∀ i, send γ (R i) = U (ρ i))
    (win : Shows U) : Shows R := by
  obtain ⟨δ,τ,V,fix,mv,plan⟩ := win
  refine ⟨γ.trans δ,ρ.trans τ,V,by rw [← map_map,stay,fix],?_,plan⟩
  intro i
  rw [Clique.compose,align]
  exact mv _

theorem passShort {v w : Trio} {k : ℕ}
    (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4))
    (stay : firstNine.map γ = firstNine) (zero : ρ 0 = 0)
    (align : ∀ A i, send γ (joinRows A v i) = joinRows (send γ A) w (ρ i))
    (win : Solved k w) : Solved k v := by
  intro A row size off
  apply before γ ρ stay (align A)
  refine win _ (stay ▸ row.sendTo γ) ((send_size γ _).trans size) ?_
  have mem (t : Trio) (e : Line) : e ∈ usedRows t ↔
      ∃ i : Fin 4, i ≠ 0 ∧ e ∈ joinRows ∅ t i := by
    simp [usedRows,joinRows,Fin.exists_fin_succ]
  apply disjoint_left.mpr
  intro e he hw
  obtain ⟨i,hi,hi'⟩ := (mem w e).mp hw
  obtain ⟨j,rfl⟩ := ρ.surjective i
  have ne : j ≠ 0 := fun eq => hi (eq ▸ zero)
  have link := align ∅ j
  have emp : send γ ∅ = ∅ := by simp [send]
  rw [emp] at link
  rw [← link] at hi'
  apply disjoint_left.mp (send_apart γ off) he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi'
  exact mem_image_of_mem _ ((mem v f).mpr ⟨j,ne,hf⟩)

end EFL13M33Three.QuadNine.NineRows
