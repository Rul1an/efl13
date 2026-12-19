module
public import EFL13.M33Three.FivePaint

@[expose] public section
namespace EFL13M33Three.FiveBoard
open EFL13Geometry EFL13Completion Finset BKW
set_option maxHeartbeats 0
set_option maxRecDepth 8192
deriving instance DecidableEq for Shape
theorem exactFrames : frames = [⟨0,0,0,0,2⟩,⟨0,0,0,1,1⟩,⟨0,0,0,2,0⟩,⟨0,0,1,0,1⟩,⟨0,0,1,1,0⟩,⟨0,0,2,0,0⟩,⟨1,0,0,0,2⟩,⟨1,0,0,1,1⟩,⟨1,0,0,2,0⟩,⟨1,0,1,0,1⟩,⟨1,0,1,1,0⟩,⟨1,0,2,0,0⟩,⟨1,1,0,0,1⟩,⟨1,1,0,1,0⟩,⟨1,1,1,0,0⟩,⟨2,0,0,0,2⟩,⟨2,0,0,1,1⟩,⟨2,0,0,2,0⟩,⟨2,0,1,0,1⟩,⟨2,0,1,1,0⟩,⟨2,0,2,0,0⟩,⟨2,1,0,0,1⟩,⟨2,1,0,1,0⟩,⟨2,1,1,0,0⟩,⟨2,2,0,0,0⟩,⟨3,0,0,0,2⟩,⟨3,0,0,1,1⟩,⟨3,0,1,0,1⟩,⟨3,0,1,1,0⟩,⟨3,1,0,0,1⟩,⟨3,1,0,1,0⟩,⟨3,1,1,0,0⟩,⟨3,2,0,0,0⟩,⟨4,0,0,0,2⟩,⟨4,1,0,0,1⟩,⟨4,2,0,0,0⟩] := by decide +kernel
theorem byFrame
    (h0 : Solved ⟨0,0,0,0,2⟩)
    (h1 : Solved ⟨0,0,0,1,1⟩)
    (h2 : Solved ⟨0,0,0,2,0⟩)
    (h3 : Solved ⟨0,0,1,0,1⟩)
    (h4 : Solved ⟨0,0,1,1,0⟩)
    (h5 : Solved ⟨0,0,2,0,0⟩)
    (h6 : Solved ⟨1,0,0,0,2⟩)
    (h7 : Solved ⟨1,0,0,1,1⟩)
    (h8 : Solved ⟨1,0,0,2,0⟩)
    (h9 : Solved ⟨1,0,1,0,1⟩)
    (h10 : Solved ⟨1,0,1,1,0⟩)
    (h11 : Solved ⟨1,0,2,0,0⟩)
    (h12 : Solved ⟨1,1,0,0,1⟩)
    (h13 : Solved ⟨1,1,0,1,0⟩)
    (h14 : Solved ⟨1,1,1,0,0⟩)
    (h15 : Solved ⟨2,0,0,0,2⟩)
    (h16 : Solved ⟨2,0,0,1,1⟩)
    (h17 : Solved ⟨2,0,0,2,0⟩)
    (h18 : Solved ⟨2,0,1,0,1⟩)
    (h19 : Solved ⟨2,0,1,1,0⟩)
    (h20 : Solved ⟨2,0,2,0,0⟩)
    (h21 : Solved ⟨2,1,0,0,1⟩)
    (h22 : Solved ⟨2,1,0,1,0⟩)
    (h23 : Solved ⟨2,1,1,0,0⟩)
    (h24 : Solved ⟨2,2,0,0,0⟩)
    (h25 : Solved ⟨3,0,0,0,2⟩)
    (h26 : Solved ⟨3,0,0,1,1⟩)
    (h27 : Solved ⟨3,0,1,0,1⟩)
    (h28 : Solved ⟨3,0,1,1,0⟩)
    (h29 : Solved ⟨3,1,0,0,1⟩)
    (h30 : Solved ⟨3,1,0,1,0⟩)
    (h31 : Solved ⟨3,1,1,0,0⟩)
    (h32 : Solved ⟨3,2,0,0,0⟩)
    (h33 : Solved ⟨4,0,0,0,2⟩)
    (h34 : Solved ⟨4,1,0,0,1⟩)
    (h35 : Solved ⟨4,2,0,0,0⟩)
    : ∀ p ∈ frames, Solved p := by
  rw [exactFrames]
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
end EFL13M33Three.FiveBoard
