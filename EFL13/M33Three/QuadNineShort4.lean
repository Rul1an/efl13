module
public import EFL13.M33Three.QuadNineCold3
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective bit_mask)
open EFL13Geometry (Family)
def shorts (roots : List ℕ) (D : Board) :=
  (((allRows 3).filter (fun r => r.all (allowed roots))).map (record D)).reverse

variable {T R S : Family} {roots : List ℕ} {D : Board} {v u : Ticket}
theorem match_short (D : Board) (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3) (h : Row firstNine R)
    (size : R.card = 3) (sub : R ⊆ net firstNine T) :
    ∃ v ∈ shorts roots D, Matches D R v := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 3 R h size
  have allowedAll : r.all (allowed roots) = true := by
    apply List.all_eq_true.mpr
    intro e he
    have j := List.mem_toFinset.mpr he
    rw [← eq] at j
    obtain ⟨M,n,rfl⟩ := mem_image.mp j
    rcases mem_union.mp (sub n) with t|t
    · have h3 := tr _ t
      have := h.size M n
      omega
    · exact avoids ls (mem_filter.mp t).2
  refine ⟨record D r,List.mem_reverse.mpr (List.mem_map.mpr
    ⟨r,List.mem_filter.mpr ⟨m,allowedAll⟩,rfl⟩),?_⟩
  constructor
  · intro i
    rw [record,eq,List.mem_toFinset]
    exact marks_bit r i
  · have iff0 : r.any (fun m => m.testBit 0) = true ↔ (0 : Point) ∈ support R := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a,ma,bit⟩
        have j := List.mem_toFinset.mpr ma
        rw [← eq] at j
        obtain ⟨M,n,rfl⟩ := mem_image.mp j
        exact mem_biUnion.mpr ⟨M,n,(bit_mask M 0).mp bit⟩
      · intro i
        obtain ⟨M,n,e⟩ := mem_biUnion.mp i
        exact ⟨mask M,List.mem_toFinset.mp (eq ▸ mem_image_of_mem mask n),(bit_mask M 0).mpr e⟩
    simp only [record,iff0]
  · exact fun _ _ z valid => rowOK eq z valid
  · exact fun _ z => (good (D := D) (r := r) z).1

end Stripe3
end EFL13M33Three.QuadNine
