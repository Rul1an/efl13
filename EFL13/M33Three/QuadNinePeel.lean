module
public import EFL13.M33Three.QuadNineRoots
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
variable {R : Family} {e Y : Line}

theorem Row.erase (h : Row Y R) (e : Line) : Row Y (R.erase e) := by
  refine ⟨fun f hf => h.inside f (mem_of_mem_erase hf),
    fun f hf => h.size f (mem_of_mem_erase hf),?_⟩
  exact fun f hf g hg => h.apart f (mem_of_mem_erase hf) g (mem_of_mem_erase hg)

theorem Row.subset (h : Row Y R) : support R ⊆ Y := by
  intro x hx
  obtain ⟨f,hf,i⟩ := mem_biUnion.mp hx
  exact h.inside _ hf i

theorem Row.peel (h : Row Y R) (mem : e ∈ R) :
    mask (support R) ^^^ mask e = mask (support (R.erase e)) := by
  have off : Disjoint (support (R.erase e)) e := by
    apply disjoint_left.mpr
    intro x hx k
    obtain ⟨f,hf,i⟩ := mem_biUnion.mp hx
    obtain ⟨ne,m⟩ := mem_erase.mp hf
    exact disjoint_left.mp (h.apart _ m _ mem ne) i k
  have eq : support R = e ∪ support (R.erase e) := by
    conv => lhs;rw [← insert_erase mem]
    rw [support,biUnion_insert]
    rfl
  rw [eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases small : j < 13
  · let z : P := ⟨j,small⟩
    have test (u : Line) : (mask u).testBit j = true ↔ z ∈ u := bit_mask _ z
    have yes (u : Line) (m : z ∈ u) := (test u).mpr m
    have no (u : Line) (m : z ∉ u) := Bool.eq_false_iff.mpr (mt (test u).mp m)
    by_cases v : z ∈ e
    · rw [yes _ (mem_union_left _ v),yes _ v,no _ (fun g => disjoint_left.mp off g v)]
      rfl
    · rw [no _ v,Bool.xor_false]
      exact Bool.eq_iff_iff.mpr (by rw [test,test,mem_union];simp [v])
  · have no (u : Line) : (mask u).testBit j = false := by
      apply Bool.eq_false_iff.mpr
      intro w
      have hm := (testBit_mask _ _).mp w
      obtain ⟨x,_,rfl⟩ := mem_map.mp hm
      exact small x.isLt
    rw [no,no,no];rfl

theorem genNine {k : ℕ} (size : e.card = k) (sub : e ⊆ Y) (inside : Y ⊆ firstNine) :
    mask e ∈ gen [] 9 k (mask Y) := by
  have h := gen_complete [] 9 k (mask Y) (e.map Fin.valEmbedding) (by decide)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (inside (sub hz))
      exact i.isLt)
    (by rw [card_map,size])
    (fun x hx => (testBit_mask _ x).mpr (map_subset_map.mpr sub hx))
    (by intros;simp [adj])
  simpa [mask,sum_map] using h

def pivot (m : ℕ) := ((List.range 9).find? m.testBit).getD 0

theorem firstVertex (sub : Y ⊆ firstNine) (pos : Y.Nonempty) :
    ∃ x ∈ Y, pivot (mask Y) = x.val := by
  unfold pivot
  cases h : (List.range 9).find? (mask Y).testBit with
  | none =>
    obtain ⟨x,hx⟩ := pos
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub hx)
    exact False.elim ((List.find?_eq_none.mp h) (nineEmb i).val
      (List.mem_range.mpr i.isLt) ((bit_mask _ _).mpr hx))
  | some j =>
    have hit := (testBit_mask Y j).mp (List.find?_some h)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hit
    exact ⟨x,hx,rfl⟩
end EFL13M33Three.QuadNine
