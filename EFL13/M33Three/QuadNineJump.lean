module
public import EFL13.M33Three.QuadNinePick
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset EFLOuter
open EFL13Geometry (Family)
set_option maxHeartbeats 2600000
def grow (q : PairState) (i : Bool) (k sig : ℕ) : PairState :=
  let step (j : Bool) := sortL ((if j = i then k :: view q j else view q j).map (img sig))
  (step false,step true)
def pairCheck (q : PairState) (i : Bool) (next : List PairState) (k sig : ℕ) :=
  img sig 8191 == 8191 && img sig 511 == 511 && next.contains (grow q i k sig)
def added (D : Duo) (i : Bool) (e : Line) : Duo :=
  fun j => if j = i then insert e (D j) else D j
variable {Y e : Line} {τ : P ↪ P} {q : PairState} {D : Duo} {i : Bool}

theorem view_grow (q : PairState) (i j : Bool) (k sig : ℕ) :
    view (grow q i k sig) j =
    sortL ((if j = i then k :: view q j else view q j).map (img sig)) := by
  cases j <;> rfl

theorem jump (rep : matchRep Y D τ q) (size : e.card = 2) (inside : e ⊆ Y)
    (off : ∀ f ∈ D i, Disjoint f e) (ne : e ∉ D (!i))
    {next : List PairState} {links : List ℕ}
    (ok : zipOK (pairCheck q i next) (slots q i) links = true) :
    ∃ t ∈ next, ∃ σ, matchRep Y (added D i e) σ t := by
  obtain ⟨s,h⟩ := zipOK_mem ok (slots_complete rep size inside off ne)
  simp only [pairCheck,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨all,nine⟩,child⟩ := h
  let ψ := emb s all
  have move (M : Line) : mask (M.map (τ.trans ψ)) = img s (mask (M.map τ)) := by
    rw [img_mask s ψ (fun _ => rfl),map_map]
  refine ⟨_,child,τ.trans ψ,?_,?_⟩
  · rw [move,rep.1,nine]
  intro j
  unfold reprOf
  rw [view_grow,sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
  have old := rep.2 j
  unfold reprOf at old
  simp only [move]
  have comp : (fun M : Line => img s (mask (M.map τ))) = img s ∘ fun M => mask (M.map τ) := rfl
  rw [comp,← image_image]
  unfold added
  split <;> simp [old] <;> ext x <;> simp
end EFL13M33Three.QuadNine
