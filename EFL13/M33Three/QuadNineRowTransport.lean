module
public import EFL13.M33Three.QuadNineNineSeven
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL
open EFL13Geometry (Family)
open EFLOuter (mask img emb sortL img_mask mask_injective)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Move a row of masks by the packed permutation p, ignoring row-internal order. -/
def moveEdgeOK (a w : List ℕ) (p : ℕ) : Bool :=
  a.all (fun e => decide (e < 8192)) && (sortL (a.map (img p)) == sortL w)

namespace EflAux0010
def moveIndex (r : ℕ) (i : Fin 4) : Fin 4 :=
  ⟨(r >>> (4 * i.val)) % 4, Nat.mod_lt _ (by decide)⟩

end EflAux0010
open EflAux0010 (moveIndex)
/-- The four anchor indices are stored in consecutive hexadecimal digits, low first. -/
def moveOK (b c d x y z : List ℕ) (p r : ℕ) : Bool :=
  img p 8191 == 8191 && img p 511 == 511 &&
    moveIndex r 0 == 0 &&
    decide (∀ i j : Fin 4, moveIndex r i = moveIndex r j → i = j) &&
    decide (∀ i : Fin 4, i = 0 ∨
      moveEdgeOK (![[],b,c,d] i) (![[],x,y,z] (moveIndex r i)) p = true)

theorem moveEdgeOK_sound {a w : List ℕ} {p : ℕ} (full : img p 8191 = 8191)
    (h : moveEdgeOK a w p = true) : send (emb p full) (base a) = base w := by
  simp only [moveEdgeOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have eq : (a.map (img p)).toFinset = w.toFinset := by
    have t := congrArg List.toFinset h.2
    simpa only [sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)] using t
  have entry (m : ℕ) (hm : m ∈ a) :
      mask ((EFLMask.decode 13 m).map (emb p full)) = img p m := by
    rw [← img_mask p _ (fun _ => rfl)]
    have same : mask (EFLMask.decode 13 m) = m := EFLMask.mask_decode (n := 13) (h.1 m hm)
    rw [same]
  apply Clique.readRows
  unfold reprOf
  rw [← eq]
  ext n
  rw [mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨M,hM,rfl⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
    exact ⟨m,hm,(entry m hm).symm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩),entry m hm⟩

private theorem baseIndex (A : Family) (b c d : List ℕ) (i : Fin 4) (ne : i ≠ 0) :
    base (![[],b,c,d] i) = ![A,base b,base c,base d] i := by
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  · exact (ne rfl).elim
  all_goals rfl

theorem moveOK_sound {b c d x y z : List ℕ} {p r : ℕ} (h : moveOK b c d x y z p r = true) :
    ∃ (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)), firstNine.map γ = firstNine ∧ ρ 0 = 0 ∧
      (∀ A : Family, ∀ i, send γ (![A,base b,base c,base d] i) =
        ![send γ A,base x,base y,base z] (ρ i)) ∧
      ∀ a w : List ℕ, moveEdgeOK a w p = true → send γ (base a) = base w := by
  simp only [moveOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨full,nine⟩,zero⟩,one⟩,test⟩ := h
  have inj : Function.Injective (moveIndex r) := fun _ _ e => one _ _ e
  let ρ := Equiv.ofBijective (moveIndex r) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let γ := emb p full
  refine ⟨γ,ρ,?_,zero,?_,fun _ _ ok => moveEdgeOK_sound full ok⟩
  · apply mask_injective
    rw [← img_mask p γ (fun _ => rfl),firstMask,nine]
  · intro A i
    change send γ (![A,base b,base c,base d] i) =
      ![send γ A,base x,base y,base z] (moveIndex r i)
    by_cases ne : i = 0
    · rw [ne,zero];rfl
    have nz : moveIndex r i ≠ 0 := fun e => ne (inj (e.trans zero.symm))
    rw [← baseIndex A b c d i ne,← baseIndex (send γ A) x y z _ nz]
    exact moveEdgeOK_sound full ((test i).resolve_left ne)

end EFL13M33Three.QuadNine.NineRows
