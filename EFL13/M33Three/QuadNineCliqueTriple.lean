module
public import EFL13.M33Three.QuadNineCliqueThree
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
theorem triple (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (3,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3)) : Colorable F := by
  have size := form
  simp only [Order4.form,Prod.mk.injEq] at size
  obtain ⟨t,m,δ,lab,a,d⟩ := NineRows.pair S.nine (T.edge S 0)
    (T.edge S 1) size.1 size.2.1 (T.apart S (by decide)) (by decide)
  have mem : t ∈ NineRows.threeTwo := m
  obtain ⟨γ,h,v,ok⟩ := fixThree t mem
  let σ := δ.trans γ
  let A := send σ (T.R 0)
  have out : (outside L).map σ = firstNine := by rw [← map_map,lab,h]
  have hv : (support (T.R 1)).map σ = square := by rw [← map_map,supp,readRows d,v]
  have painted : GoodThree A := by
    unfold A σ
    rw [compose, readRows a]
    exact ok
  have pick (i : Fin 4) : ∃ j, send σ (T.R i) = pack3 A j := by
    by_cases zero : i = 0
    · subst i; exact ⟨0,rfl⟩
    have facts : (T.R i).card = 2 ∧ support (T.R 1) = support (T.R i) := by
      rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
      · contradiction
      · exact ⟨size.2.1,rfl⟩
      · exact ⟨size.2.2.1,eq12⟩
      exact ⟨size.2.2.2,eq13⟩
    rcases cliqueShortImage (T.edge S i) facts.1 σ (by rw [← facts.2];exact hv) with a|a|a
    · exact ⟨1,a⟩
    · exact ⟨2,a⟩
    exact ⟨3,a⟩
  choose ρ ok using pick
  have inj : Function.Injective ρ := by
    intro i j eq
    by_contra ne
    have off := send_apart σ (T.apart S ne)
    rw [ok i,ok j,eq] at off
    have z := send_size σ (T.R j)
    rw [ok j,disjoint_self.mp off] at z
    change 0 = (T.R j).card at z
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) j with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨τ,ext,lab,hl⟩ := cliqueJoin T σ out ρ inj
  apply close T S dis τ (pack3 A) ρ (Finite.surjective_of_injective inj) hl lab _ painted
  intro i
  rw [← ok i]
  apply image_congr
  intro e he
  change e.map τ = e.map σ
  rw [map_eq_image,map_eq_image]
  exact image_congr (fun _ hx => ext _ ((T.edge S i).inside e he hx))

end Clique
end EFL13M33Three.QuadNine
