module
public import EFL13.M33Three.QuadNineCyclic
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2400000
abbrev PairState := List Nat × List Nat
abbrev Duo := Bool → Family

def view (q : PairState) (i : Bool) := if i then q.2 else q.1
def slots (q : PairState) (i : Bool) :=
  (gen [] 9 2 511).filter (fun k => (view q i).all (fun n => n &&& k == 0) &&
    !(view q (!i)).contains k)
def matchRep (Y : Line) (D : Duo) (τ : P ↪ P) (q : PairState) :=
  mask (Y.map τ) = 511 ∧ ∀ i, reprOf (D i) τ (view q i)

variable {Y e f : Line} {τ : P ↪ P} {q : PairState} {D : Duo} {i : Bool}
theorem mask_disjoint (h : Disjoint e f) : mask e &&& mask f = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_mask,testBit_mask]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨a,b⟩
  obtain ⟨x,hx,rfl⟩ := mem_map.mp a
  exact disjoint_left.mp h hx ((mem_map' Fin.valEmbedding).mp b)

theorem nine_gen (size : e.card = 2) (inside : e ⊆ Y) (label : mask (Y.map τ) = 511) :
    mask (e.map τ) ∈ gen [] 9 2 511 := by
  have avail (x) (hx : x ∈ (e.map τ).map Fin.valEmbedding) :
      (511 : ℕ).testBit x = true := by
    rw [← label,testBit_mask]
    exact map_subset_map.mpr (map_subset_map.mpr inside) hx
  have lim : ∀ i : Fin 13, (511 : ℕ).testBit i.val = true → i.val < 9 := by decide +kernel
  have h := gen_complete [] 9 2 511 ((e.map τ).map Fin.valEmbedding) (by decide)
    (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact lim z (avail _ (mem_map_of_mem _ hz)))
    (by rw [card_map,card_map,size]) avail (by intros;simp [adj])
  simpa [mask,sum_map] using h

theorem slots_complete (rep : matchRep Y D τ q) (size : e.card = 2) (inside : e ⊆ Y)
    (off : ∀ f ∈ D i, Disjoint f e) (ne : e ∉ D (!i)) :
    mask (e.map τ) ∈ slots q i := by
  refine List.mem_filter.mpr ⟨nine_gen size inside rep.1,?_⟩
  have entry (j : Bool) {m : ℕ} (hm : m ∈ view q j) :
      ∃ f ∈ D j, mask (f.map τ) = m := by
    have h := List.mem_toFinset.mpr hm
    rw [← rep.2 j] at h
    exact mem_image.mp h
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · intro m hm
    obtain ⟨f,hf,rfl⟩ := entry i hm
    apply mask_disjoint
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨y,hy,rfl⟩ := mem_map.mp u
    exact disjoint_left.mp (off f hf) hy ((mem_map' τ).mp v)
  · intro hm
    obtain ⟨f,hf,eq⟩ := entry (!i) (List.contains_iff_mem.mp hm)
    have same : f = e := map_injective τ (mask_injective eq)
    exact ne (same ▸ hf)
end EFL13M33Three.QuadNine
