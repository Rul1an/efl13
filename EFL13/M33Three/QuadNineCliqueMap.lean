module
public import EFL13.M33Three.QuadNineCliqueShort
public import EFL13.M33Three.QuadNineCliqueLong
public import EFL13.M33Three.QuadNineCliqueJoin
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
def rows (b : Bool) : Fin 4 → Family :=
  ![large b,{{0,1},{2,3}},{{0,2},{1,3}},{{0,3},{1,2}}]
def top (i : Fin 4) : Point := ⟨9+i.val,by omega⟩
def layout (b : Bool) : Family :=
  insert ({9,10,11,12} : Line)
    (univ.biUnion (fun i => (rows b i).image (fun e => insert (top i) e)))

theorem normalize (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3)) :
    ∃ (τ : Point ↪ Point) (b : Bool) (ρ : Fin 4 → Fin 4), Function.Surjective ρ ∧
      L.map τ = ({9,10,11,12} : Line) ∧ (∀ i, τ (T.anchor i).val = top (ρ i)) ∧
      ∀ i, send τ (T.R i) = rows b (ρ i) := by
  obtain ⟨σ,b,out,hv,full⟩ := longRow T S form eq12 eq13
  have size := form
  simp only [Order4.form,Prod.mk.injEq] at size
  have pick (i : Fin 4) : ∃ j, send σ (T.R i) = rows b j := by
    by_cases zero : i = 0
    · subst i; exact ⟨0,full⟩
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
  refine ⟨τ,b,ρ,Finite.surjective_of_injective inj,hl,lab,?_⟩
  intro i
  rw [← ok i]
  apply image_congr
  intro e he
  change e.map τ = e.map σ
  rw [map_eq_image,map_eq_image]
  exact image_congr (fun _ hx => ext _ ((T.edge S i).inside e he hx))
end Clique
end EFL13M33Three.QuadNine
