module
public import EFL13.M33Three.Cost127Book
public import EFL13.M33Three.Cost127Transfer
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

open EFLTree EFLMask

theorem reorder {a b : List Nat} (same : ∀ i, i ∈ a ↔ i ∈ b)
    (len : a.length = b.length) (ok : Solves b) : Solves a := by
  intro Q lin sizes hits
  apply ok Q lin sizes
  intro L hl
  have yes := hits L hl
  unfold fits at yes ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,
    same,len] at yes ⊢
  exact yes

def Dispatch (Q : Family) (f : Frame Q) : Prop :=
  ∃ (extra : Bool) (σ : Equiv.Perm (Fin 13)) (b : List Nat),
    mask ((normal Q).map σ.toEmbedding) = 7 ∧
    mask ((low Q 4).map σ.toEmbedding) = 248 ∧
    mask (({f.x,f.y} : Line).map σ.toEmbedding) = 768 ∧
    mask (({f.k} : Line).map σ.toEmbedding) = 4 ∧
    b ∈ book ∧ (f.masks extra σ).length = b.length ∧
    ∀ i, i ∈ f.masks extra σ ↔ i ∈ b

theorem colour_of_dispatch (d : Data Q) (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3)
    (route : ∀ f : Frame Q, Dispatch Q f) : Colorable Q := by
  obtain ⟨f⟩ := frame d
  obtain ⟨e,σ,b,mn,mh,ml,mk,mem,len,same⟩ := route f
  exact f.transfer d sizes e σ mn mh ml mk (reorder same len (all_tables b mem))
end EFL13M33Three.Outside.Regular.Cost127
