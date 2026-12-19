module
public import EFL13.M33Three.QuadNineLink
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFL13Geometry EFL13Completion
def pin (x y : P) (i : Bool) := if i then y else x
def arm (x y : P) (i : Bool) (M : Line) :=
  M.card = 3 ∧ pin x y i ∈ M ∧ pin x y (!i) ∉ M
instance (x y : P) (i : Bool) (M : Line) : Decidable (arm x y i M) := by
  unfold arm
  infer_instance

structure Due (U : Family) (x y : P) (l : List Bool) : Prop where
  length : (U.filter (fun M => 3 ≤ M.card)).card ≤ l.length
  rows : ∀ i, l.count i ≤ (U.filter (arm x y i)).card

variable {Q D U : Family} {x y : P} {i : Bool} {l : List Bool}

theorem Due.take (h : Due U x y (i :: l)) :
    ∃ M ∈ U, arm x y i M ∧ Due (U.erase M) x y l := by
  have pos := h.rows i
  rw [List.count_cons_self] at pos
  obtain ⟨M,hm⟩ := card_pos.mp (by omega : 0 < (U.filter (arm x y i)).card)
  obtain ⟨mem,good⟩ := mem_filter.mp hm
  refine ⟨M,mem,good,?_,?_⟩
  · have m : M ∈ U.filter (fun L => 3 ≤ L.card) := mem_filter.mpr ⟨mem,good.1.ge⟩
    have le := h.length
    rw [List.length_cons] at le
    rw [filter_erase,card_erase_of_mem m]
    omega
  · intro j
    rw [filter_erase]
    by_cases eq : j = i
    · subst j
      rw [card_erase_of_mem hm]
      omega
    have diff : j = !i := by cases j <;> cases i <;> first | rfl | exact (eq rfl).elim
    have absent : M ∉ U.filter (arm x y j) := by
      intro g
      apply good.2.2
      rw [← diff]
      exact (mem_filter.mp g).2.2.1
    rw [erase_eq_of_notMem absent]
    simpa [List.count_cons,eq,Ne.symm eq] using h.rows j

def Ready (l : List Bool) (r : Rep) :=
  ∀ (Q D : Family) (x y : P) (τ : P ↪ P),
  (∀ N ∈ Q, 2 ≤ N.card) → Linear Q → D ⊆ Q → reprOf D τ r →
  τ x = 9 → τ y = 10 → Due (Q \ D) x y l → Colorable Q

theorem advance {r : Rep} (next : Layer) (links : List Nat)
    (ok : checkRow r (pin 9 10 i) next links = true)
    (tail : ∀ t ∈ next, Ready l t) : Ready (i :: l) r := by
  intro Q D x y τ sz lin sub rep px py left
  obtain ⟨M,hm,h,t⟩ := left.take
  obtain ⟨m,out⟩ := mem_sdiff.mp hm
  have label : τ (pin x y i) = pin 9 10 i := by cases i <;> simp [pin,px,py]
  rw [← label] at ok
  obtain ⟨r',hr,σ,dx,dy,new⟩ := extendRepr lin sub rep px py m out h.1 h.2.1 ok
  apply tail r' hr Q (insert M D) x y σ sz lin (insert_subset m sub) new dx dy
  have eq : Q \ insert M D = (Q \ D).erase M := by
    ext z
    simp [and_left_comm]
  rw [eq]
  exact t

end EFL13M33Three.QuadNine
