module
public import EFL13.M33Three.ReciprocalTwoBatchData39Y13
@[expose] public section
namespace EFL13M33Three.QuadNine.Mono39.Root13
open Finset LL Stripe3
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
theorem map0 : S 0 = (MassSix13.B 0).map (tag39 stars) :=
  beq_iff_eq.mp (by decide +kernel)
theorem map1 : S 1 = (MassSix13.B 1).map (tag39 stars) :=
  beq_iff_eq.mp (by decide +kernel)
theorem map2 : S 2 = (MassSix13.B 2).map (tag39 stars) :=
  beq_iff_eq.mp (by decide +kernel)
theorem map3 : S 3 = (MassSix13.B 3).map (tag39 stars) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mapS : ∀ i : Fin 4, S i.val = (MassSix13.B i.val).map (tag39 stars) := by
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact map0
  · exact map1
  · exact map2
  · exact map3

theorem small : reject39 (S 0 ++ S 1) (S 2 ++ S 3) = true := by decide +kernel

theorem twos0 : reject39 block0 (S 2) = true := by decide +kernel
theorem pass0 : check39 block0 (S 3) = true := by decide +kernel

theorem twos1 : reject39 block1 (S 2) = true := by decide +kernel
theorem pass1 : check39 block1 (S 3) = true := by decide +kernel

theorem twos2 : reject39 block2 (S 2) = true := by decide +kernel
theorem pass2 : check39 block2 (S 3) = true := by decide +kernel

theorem twos3 : reject39 block3 (S 2) = true := by decide +kernel
theorem pass3 : check39 block3 (S 3) = true := by decide +kernel

theorem twos4 : reject39 block4 (S 2) = true := by decide +kernel
theorem pass4 : check39 block4 (S 3) = true := by decide +kernel

theorem twos5 : reject39 block5 (S 2) = true := by decide +kernel
theorem pass5 : check39 block5 (S 3) = true := by decide +kernel

theorem twos6 : reject39 block6 (S 2) = true := by decide +kernel
theorem pass6 : check39 block6 (S 3) = true := by decide +kernel

theorem twos7 : reject39 block7 (S 2) = true := by decide +kernel
theorem pass7 : check39 block7 (S 3) = true := by decide +kernel

theorem twos8 : reject39 block8 (S 2) = true := by decide +kernel
theorem pass8 : check39 block8 (S 3) = true := by decide +kernel

theorem twos : reject39 (S 2) (S 2) = true :=
  (rejectJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7) block8 (S 2) (rejectJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6) block7 (S 2) (rejectJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5) block6 (S 2) (rejectJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4) block5 (S 2) (rejectJoin (block0 ++ block1 ++ block2 ++ block3) block4 (S 2) (rejectJoin (block0 ++ block1 ++ block2) block3 (S 2) (rejectJoin (block0 ++ block1) block2 (S 2) (rejectJoin (block0) block1 (S 2) twos0 twos1) twos2) twos3) twos4) twos5) twos6) twos7) twos8)
theorem pass : check39 (S 2) (S 3) = true :=
  (checkJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7) block8 (S 3) (checkJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6) block7 (S 3) (checkJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5) block6 (S 3) (checkJoin (block0 ++ block1 ++ block2 ++ block3 ++ block4) block5 (S 3) (checkJoin (block0 ++ block1 ++ block2 ++ block3) block4 (S 3) (checkJoin (block0 ++ block1 ++ block2) block3 (S 3) (checkJoin (block0 ++ block1) block2 (S 3) (checkJoin (block0) block1 (S 3) pass0 pass1) pass2) pass3) pass4) pass5) pass6) pass7) pass8)
theorem solved : Entry39 Z613.roots :=
  certify39 Z613.ls Z613.ok Z613.free MassSix13.table stars valid S mapS small twos pass
end EFL13M33Three.QuadNine.Mono39.Root13
