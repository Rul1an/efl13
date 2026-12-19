module
public import EFL13.M33Three.QuadNinePiles8
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective bit_mask)
open EFL13Geometry (Family)

def tag8 (n : ℕ) (v : Ticket) : Ticket := (v.1,n,v.2.2)
def bunch (roots : List ℕ) (D : Board) (n : ℕ) :=
  (((allRows n).filter (fun r => r.all (allowed roots))).map (fun r => tag8 n (record D r))).reverse

def trim8 (s : ℕ) (B : Piles) : Piles :=
  fun i => if i ≤ 4 ∧ 7 ≤ s+i then B i else []
def Table8 (s : ℕ) (roots : List ℕ) (D : Board) (B : Piles) :=
  ∀ i : Fin 5, 7 ≤ s+i.val → B i.val = bunch roots D i.val

variable {T R : Family} {roots : List ℕ} {D : Board} {B : Piles} {s : ℕ}
theorem sound8 (idx : Table8 s roots D B) : SoundPiles (trim8 s B) := by
  intro i v h
  unfold trim8 at h
  split at h
  · rename_i ok
    have eq : B i = bunch roots D i := idx ⟨i,by omega⟩ ok.2
    rw [eq] at h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    rfl
  · contradiction

theorem match8 (D : Board) (ls : Listed T roots) (tr : ∀ M ∈ T, M.card = 3) (h : Row firstNine R)
    (bd : R.card ≤ 4) (lo : 7 ≤ s + R.card) (sub : R ⊆ net firstNine T)
    (idx : Table8 s roots D B) :
    ∃ v, tag8 R.card v ∈ trim8 s B R.card ∧ Matches D R v := by
  have eqB : B R.card = bunch roots D R.card := idx ⟨R.card,by omega⟩ lo
  rw [trim8,ite_eq_left ⟨bd,lo⟩,eqB]
  obtain ⟨r,m,eq,_⟩ := allRows_cover R.card R h rfl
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
