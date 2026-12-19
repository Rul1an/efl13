module
public import EFL13.M33Three.QuadNineNineEnd
public import EFL13.M33Three.QuadNineCliqueBuild
public import EFL13.M33Three.QuadNineNormalRows
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace NineRows
theorem pull {Y : Line} (R : Fin 4 → Family) (σ : Point ↪ Point)
    (ok : SpaceFor (Y.map σ) (fun i => send σ (R i))) : SpaceFor Y R := by
  obtain ⟨p,u,inj,rain,hall,avail⟩ := ok
  refine ⟨p ∘ σ,u,fun x hx y hy eq => σ.injective
    (inj (mem_map_of_mem σ hx) (mem_map_of_mem σ hy) eq),
    fun i => (rain i).pull,?_,?_⟩
  · intro U
    have le := hall U
    simp only [Requests,send_size,free_send] at le
    unfold Requests
    apply le.trans
    rw [← card_map (f := σ) (s := U.biUnion (fun i => free Y (p ∘ σ) u (R i)))]
    apply card_le_card
    intro x h
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp m
    exact mem_map.mpr ⟨y,mem_biUnion.mpr ⟨i,hi,hy⟩,rfl⟩
  · intro x hx hit
    obtain ⟨i,m⟩ := avail (σ x) (mem_map_of_mem σ hx) (fun i hi =>
      hit i ((support_send σ (R i) x).mp hi))
    rw [free_send] at m
    exact ⟨i,(mem_map' σ).mp m⟩

def Win (R : Fin 4 → Family) :=
  SpaceFor firstNine R ∨ Clique.Paintable 12 (completion (Clique.model R))
def grid (t : PairState) (r s : Rep) : Fin 4 → Family :=
  ![base t.1,base t.2,base r,base s]
def GridCase (a b c d : ℕ) :=
  ∀ t ∈ bases a b, ∀ r ∈ EFLSlots.matches c (EFLOuter.gen (t.1 ++ t.2) 9 2 511),
    ∀ s ∈ EFLSlots.matches d (EFLOuter.gen (t.1 ++ t.2 ++ r) 9 2 511), Win (grid t r s)

theorem atGrid {a b c d : ℕ} (T : Order4 F L) (S : Quad F L)
    (dis : ∀ M ∈ outer F L, ∀ N ∈ outer F L, M ≠ N → Disjoint M N)
    (form : T.form = (a,b,c,d)) (ok : (a = 4 ∨ a = 3) ∧ (b = 3 ∨ b = 2))
    (cover : GridCase a b c d) : Colorable F := by
  obtain ⟨t,m,σ,out,h0,h1,r,mr,h2,s,ms,h3⟩ := T.normalNineRows S form ok
  have eq : (fun i => send σ (T.R i)) = grid t r s := by
    funext i
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact Clique.readRows h0
    · exact Clique.readRows h1
    · exact Clique.readRows h2
    exact Clique.readRows h3
  have available := cover t m r mr s ms
  rw [← eq] at available
  rcases available with left|right
  · exact useSpace T S dis (pull T.R σ (by rw [out];exact left))
  exact Clique.fromModel T S dis σ out right
end NineRows
end EFL13M33Three.QuadNine
