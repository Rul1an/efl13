module
public import EFL13.M33Three.QuadNineStageDef
public import EFL13.M33Three.QuadNineRowTransport
@[expose] public section

namespace EFL13M33Three.QuadNine.NineRows
open Finset LL
open EFLOuter (mask img emb digit img_mask mask_injective)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace EflAux0011
def stageIndex (p : ℕ) (i : Fin 4) : Fin 4 :=
  ⟨(digit p (9+i.val) - 9) % 4, Nat.mod_lt _ (by decide)⟩

def stageRow (q : Four) (i : Fin 4) : Rep :=
  ![q.1,q.2.1,q.2.2.1,q.2.2.2] i

def stepAt (n : ℕ) (v t : Four) (p : ℕ) (i : Fin 4) : Bool :=
  if n < i.val then stageIndex p i == i
  else moveEdgeOK (stageRow v i) (stageRow t (stageIndex p i)) p

end EflAux0011
open EflAux0011 (stageIndex stageRow stepAt)
/-- The hexadecimal digits of p act from the actual extension toward the target.
The first nine digits act on points, the last four on the anchor rows. -/
def stageOK (n : ℕ) (q : Four) (r : Rep) (t : Four) (p : ℕ) : Bool :=
  let step := stepAt n (stageFill n q r) t p
  packedOK p && step 0 && step 1 && step 2 && step 3

private theorem named_eq (q : Four) (i : Fin 4) :
    named q i = base (stageRow q i) := by
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
  all_goals rfl

theorem stageOK_sound {n : ℕ} {q : Four} {r : Rep} {t : Four} {p : ℕ}
    (h : stageOK n q r t p = true) :
    ∃ (γ : Point ↪ Point) (ρ : Equiv.Perm (Fin 4)),
      firstNine.map γ = firstNine ∧ (∀ i : Fin 4, n < i.val → ρ i = i) ∧
      (∀ i : Fin 4, i.val ≤ n → send γ (named (stageFill n q r) i) = named t (ρ i)) := by
  simp only [stageOK,packedOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨full,nine⟩,s0⟩,s1⟩,s2⟩,s3⟩ := h
  let γ := emb p full
  have inside : firstNine.map γ = firstNine := by
    apply mask_injective
    rw [← img_mask p γ (fun _ => rfl),firstMask,nine]
  have high (i : Fin 4) : (γ (Clique.top i)).val = 9 + (stageIndex p i).val := by
    have low : 9 ≤ (γ (Clique.top i)).val := by
      by_contra! lt
      have m : γ (Clique.top i) ∈ firstNine :=
        mem_map.mpr ⟨⟨_,lt⟩,mem_univ _,rfl⟩
      rw [← inside,mem_map'] at m
      obtain ⟨j,_,e⟩ := mem_map.mp m
      have impossible : j.val = 9 + i.val := congrArg Fin.val e
      omega
    have hi := (γ (Clique.top i)).isLt
    change (γ (Clique.top i)).val = 9 + ((γ (Clique.top i)).val - 9) % 4
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have inj : Function.Injective (stageIndex p) := by
    intro i j e
    have eq := γ.injective (Fin.ext ((high i).trans (by rw [e,← high j])))
    exact Fin.ext (Nat.add_left_cancel (show 9 + i.val = 9 + j.val from congrArg Fin.val eq))
  let ρ := Equiv.ofBijective (stageIndex p) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have step (i : Fin 4) : stepAt n (stageFill n q r) t p i = true := by
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with rfl|rfl|rfl|rfl
    · exact s0
    · exact s1
    · exact s2
    exact s3
  refine ⟨γ,ρ,inside,?_,?_⟩
  · intro i lt
    have ok := step i
    rw [stepAt,ite_eq_left lt,beq_iff_eq] at ok
    exact ok
  · intro i le
    have ok := step i
    rw [stepAt,ite_eq_right (not_lt.mpr le)] at ok
    rw [named_eq,named_eq]
    exact moveEdgeOK_sound full ok

end EFL13M33Three.QuadNine.NineRows
