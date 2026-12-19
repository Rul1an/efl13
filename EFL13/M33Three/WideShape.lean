module
public import EFL13.M33Three.WideDomain
public import EFL13.M33Three.WideMark
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Wide
open EFL13Geometry EFL13Completion Finset EFLMask
def shape (n f l r : Nat) : Bool :=
  (n == 3 && (f == 3 || l == 3 || (f == 1 && r == 2) || (f == 0 && l == 1 && r == 1))) ||
  (n == 2 && ((f == 0 && l == 0 && r == 0) || (f == 1 && decide (l ≤ 1))))

def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 1536 a)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || WideDomain.active.contains a) = true := by decide +kernel

theorem shape_ok {Q : Family} {F L M : Line} (lin : Linear Q) (stat : TagSizes F L M)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (L ∩ T).card (M ∩ T).card = true) : Colorable Q := by
  obtain ⟨σ,hf,hl,hm⟩ := match_labels stat
  apply WideDomain.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (L.map σ.toEmbedding) = 385 := by rw [hl]; decide +kernel
    have m : mask (M.map σ.toEmbedding) = 1536 := by rw [hm]; decide +kernel
    rw [fits,← f,← l,← m,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end EFL13M33Three.Outside.Regular.Wide
