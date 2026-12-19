module
public import EFL13.TwelvePairs.Census
public import EFL13.M31Three.Roots
public import EFL13.TwelvePairs.Hard11Result
public import EFL13.TwelvePairs.Hard12Result
public import EFL13.TwelvePairs.Hard23Result
@[expose] public section
namespace EFLTwelvePairs.Full
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat}
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c0 : Excluded k (rawFamily key0) := empty_excluded
theorem c1 : Excluded k (rawFamily key1) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c2 : Excluded k (rawFamily key2) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c3 : Excluded k (rawFamily key3) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c4 : Excluded k (rawFamily key4) := excluded_row 0 {2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c5 : Excluded k (rawFamily key5) := excluded_row 0 {1,2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c6 : Excluded k (rawFamily key6) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c7 : Excluded k (rawFamily key7) := excluded_row 0 {1,2,3,4} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c8 : Excluded k (rawFamily key8) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c9 : Excluded k (rawFamily key9) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c10 : Excluded k (rawFamily key10) := excluded_row 0 {1,2,3,4,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c13 : Excluded k (rawFamily key13) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c14 : Excluded k (rawFamily key14) := excluded_row 0 {2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c15 : Excluded k (rawFamily key15) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c16 : Excluded k (rawFamily key16) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c17 : Excluded k (rawFamily key17) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c18 : Excluded k (rawFamily key18) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c19 : Excluded k (rawFamily key19) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c20 : Excluded k (rawFamily key20) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c21 : Excluded k (rawFamily key21) := excluded_row 0 {1,2,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c22 : Excluded k (rawFamily key22) := excluded_row 0 {1,2,3,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c24 : Excluded k (rawFamily key24) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c25 : Excluded k (rawFamily key25) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c26 : Excluded k (rawFamily key26) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c27 : Excluded k (rawFamily key27) := excluded_row 0 {1,2,3,4,5,6} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c28 : Excluded k (rawFamily key28) := excluded_row 0 {2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c29 : Excluded k (rawFamily key29) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c30 : Excluded k (rawFamily key30) := excluded_row 0 {1,2,3,4,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c31 : Excluded k (rawFamily key31) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10,11} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c32 : Excluded k (rawFamily key32) := excluded_row 0 {1,2,3,4,5} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c33 : Excluded k (rawFamily key33) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c34 : Excluded k (rawFamily key34) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c35 : Excluded k (rawFamily key35) := excluded_row 0 {2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c36 : Excluded k (rawFamily key36) := excluded_row 0 {1,2,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c37 : Excluded k (rawFamily key37) := excluded_row 0 {1,2,3,5,6,7,8} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c38 : Excluded k (rawFamily key38) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c39 : Excluded k (rawFamily key39) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c40 : Excluded k (rawFamily key40) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c41 : Excluded k (rawFamily key41) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c42 : Excluded k (rawFamily key42) := excluded_row 0 {1,2,3,4,5,6,7} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c43 : Excluded k (rawFamily key43) := excluded_row 0 {1,2,3,4,5,6,7,8,9} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
theorem c44 : Excluded k (rawFamily key44) := excluded_row 0 {1,2,3,4,5,6,7,8,9,10,11,12} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold ProofRow; decide +kernel)
variable [Regime k]
theorem all_models : ∀ es ∈ atlas, Excluded k (rawFamily es) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,Hard11Result.closed,Hard12Result.closed,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,Hard23Result.closed,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,True.intro⟩
theorem all_spaces (Q : Family) (g : EFLLeeg15.Lineair Q) (cap : ∀ L ∈ Q, L.card ≤ 4)
    (p12 : count Q 2 = 12) (q3 : count Q 4 = k) (few : count Q 3 ≤ 18) : EFL13Completion.Colorable Q :=
  profile EFLM31Three.census_roots shapes all_models Q g cap p12 q3 few
end EFLTwelvePairs.Full
