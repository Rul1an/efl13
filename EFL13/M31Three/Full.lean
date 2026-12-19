module
public import EFL13.M31Three.Roots
public import EFL13.M31Three.Hard11Result
public import EFL13.M31Three.Hard12Result
public import EFL13.M31Three.Hard23Result
@[expose] public section
namespace EFLM31Three.Full
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c0 : Excluded (rawFamily key0) := empty_excluded
theorem c1 : Excluded (rawFamily key1) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c2 : Excluded (rawFamily key2) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c3 : Excluded (rawFamily key3) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c4 : Excluded (rawFamily key4) := excluded_row 0 {2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c5 : Excluded (rawFamily key5) := excluded_row 0 {1,2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c6 : Excluded (rawFamily key6) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c7 : Excluded (rawFamily key7) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c8 : Excluded (rawFamily key8) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c9 : Excluded (rawFamily key9) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c10 : Excluded (rawFamily key10) := excluded_row 0 {1,2,3,4,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c13 : Excluded (rawFamily key13) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c14 : Excluded (rawFamily key14) := excluded_row 0 {2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c15 : Excluded (rawFamily key15) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c16 : Excluded (rawFamily key16) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c17 : Excluded (rawFamily key17) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c18 : Excluded (rawFamily key18) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c19 : Excluded (rawFamily key19) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c20 : Excluded (rawFamily key20) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c21 : Excluded (rawFamily key21) := excluded_row 0 {1,2,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c22 : Excluded (rawFamily key22) := excluded_row 0 {1,2,3,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c24 : Excluded (rawFamily key24) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c25 : Excluded (rawFamily key25) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c26 : Excluded (rawFamily key26) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c27 : Excluded (rawFamily key27) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c28 : Excluded (rawFamily key28) := excluded_row 0 {2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c29 : Excluded (rawFamily key29) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c30 : Excluded (rawFamily key30) := excluded_row 0 {1,2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c31 : Excluded (rawFamily key31) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10,11} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c32 : Excluded (rawFamily key32) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c33 : Excluded (rawFamily key33) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c34 : Excluded (rawFamily key34) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c35 : Excluded (rawFamily key35) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c36 : Excluded (rawFamily key36) := excluded_row 0 {1,2,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c37 : Excluded (rawFamily key37) := excluded_row 0 {1,2,3,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c38 : Excluded (rawFamily key38) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c39 : Excluded (rawFamily key39) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c40 : Excluded (rawFamily key40) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c41 : Excluded (rawFamily key41) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c42 : Excluded (rawFamily key42) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c43 : Excluded (rawFamily key43) := excluded_row 0 {1,2,3,4,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c44 : Excluded (rawFamily key44) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10,11,12} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem all_models : ∀ es ∈ atlas, Excluded (rawFamily es) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,Hard11Result.closed,Hard12Result.closed,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,Hard23Result.closed,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,True.intro⟩
theorem all_spaces (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p12 : count Q 2 = 12) (q3 : count Q 4 = 3) (few : count Q 3 ≤ 18) : EFL13Completion.Colorable Q :=
  profile census_roots shapes all_models Q g cap p12 q3 few
end EFLM31Three.Full
