module
public import EFL13.M33Three.PlaneDomains
public import EFL13.M33Three.PlaneTags
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Plane
open EFL13Geometry EFL13Completion Finset EFLMask

def shape (n f a b c : Nat) : Bool :=
  (n == 3 && (f == 3 || a == 3 || b == 3 || c == 3)) ||
  (((n == 2 && decide (f ≤ 1)) || (n == 3 && f == 0)) &&
    decide (a ≤ 1) && decide (b ≤ 1) && decide (c ≤ 1))

variable {Q : Family} {F A B C : Line} {x y z : ℕ}

namespace P000
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 1538 a) (EFLTree.overlap 13 6148 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom0.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 0 0 0)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {1,9,10} {2,11,12} 0 0 0 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom0.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 1538 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 6148 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P000

namespace P001
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 3076 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 642 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom1.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 0 0 1)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {2,10,11} {0,7,8} {1,7,9} 0 0 1 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom1.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 3076 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 385 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 642 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P001

namespace P010
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 3076 a) (EFLTree.overlap 13 642 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom1.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 0 1 0)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {2,10,11} {1,7,9} 0 1 0 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom1.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 3076 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 642 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P010

namespace P011
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 1540 a) (EFLTree.overlap 13 770 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom2.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 0 1 1)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {2,9,10} {1,8,9} 0 1 1 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom2.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 1540 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 770 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P011

namespace P100
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 642 a) (EFLTree.overlap 13 3076 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom1.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 1 0 0)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {1,7,9} {2,10,11} 1 0 0 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom1.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 642 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 3076 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P100

namespace P101
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 770 a) (EFLTree.overlap 13 1540 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom2.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 1 0 1)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {1,8,9} {2,9,10} 1 0 1 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom2.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 770 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 1540 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P101

namespace P110
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 770 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 1540 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom2.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 1 1 0)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {1,8,9} {0,7,8} {2,9,10} 1 1 0 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom2.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 770 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 385 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 1540 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P110

namespace P111
def fits (a : Nat) := shape (EFLTree.overlap 13 a a)
  (EFLTree.overlap 13 127 a) (EFLTree.overlap 13 385 a) (EFLTree.overlap 13 770 a) (EFLTree.overlap 13 644 a)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem lookup : (EFLTree.shortMasks 13).all (fun a =>
    !(fits a) || PlaneDom3.active.contains a) = true := by decide +kernel

theorem solve (lin : Linear Q) (g : Frame F A B C 1 1 1)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have stat : Frame {0,1,2,3,4,5,6} {0,7,8} {1,8,9} {2,7,9} 1 1 1 := by constructor <;> decide +kernel
  obtain ⟨σ,hf,ha,hb,hc⟩ := relabel g stat
  apply PlaneDom3.transport lin
  refine ⟨σ,fun T ht => ?_⟩
  let a := T.map σ.toEmbedding
  have sm := EFLFastCheck.short_of_card a (by simpa [a] using sizes T ht)
  have ok := List.all_eq_true.mp lookup (mask a) (EFLTree.mem_shortMasks sm)
  have hit : fits (mask a) = true := by
    have f : mask (F.map σ.toEmbedding) = 127 := by rw [hf]; decide +kernel
    have l : mask (A.map σ.toEmbedding) = 385 := by rw [ha]; decide +kernel
    have r : mask (B.map σ.toEmbedding) = 770 := by rw [hb]; decide +kernel
    have j : mask (C.map σ.toEmbedding) = 644 := by rw [hc]; decide +kernel
    rw [fits,← f,← l,← r,← j,overlap_mask,overlap_mask,overlap_mask,overlap_mask,overlap_mask,inter_self]
    simp only [a,← map_inter,card_map]
    exact all T ht
  rw [hit] at ok
  exact List.contains_iff_mem.mp ok
end P111

theorem by_frame (lin : Linear Q) (g : Frame F A B C x y z) (u : x ≤ 1) (v : y ≤ 1) (w : z ≤ 1)
    (sizes : ∀ T ∈ Q, T.card = 2 ∨ T.card = 3)
    (all : ∀ T ∈ Q, shape T.card (F ∩ T).card (A ∩ T).card (B ∩ T).card (C ∩ T).card = true) : Colorable Q := by
  have hx : x = 0 ∨ x = 1 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
  · exact P000.solve lin g sizes all
  · exact P001.solve lin g sizes all
  · exact P010.solve lin g sizes all
  · exact P011.solve lin g sizes all
  · exact P100.solve lin g sizes all
  · exact P101.solve lin g sizes all
  · exact P110.solve lin g sizes all
  · exact P111.solve lin g sizes all
end EFL13M33Three.Outside.Regular.Plane
