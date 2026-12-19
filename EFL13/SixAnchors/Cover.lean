module
public import EFL13.SixAnchors.AnchorColor
public import EFL13.SixAnchors.CoverK4A
public import EFL13.SixAnchors.CoverK4B
public import EFL13.SixAnchors.CoverK5A
public import EFL13.SixAnchors.CoverK5B
public import EFL13.Outer.O56_51_1_4_0_0.T0
public import EFL13.Outer.O56_51_1_4_0_0.K0_0
public import EFL13.Outer.O56_51_1_4_0_0.K1_0
public import EFL13.Outer.O56_51_1_4_0_0.K2_0
public import EFL13.Outer.O56_51_1_4_0_0.K3_0
@[expose] public section

namespace EFLSixAnchors
open EFLOuter Finset EFL13Geometry

private def sameCodes : Tab → Tab → Bool
  | .leaf c _, .leaf d _ => c == d
  | .node a b, .node x y => sameCodes a x && sameCodes b y
  | _, _ => false

private theorem sameCodes_get {a b : Tab} (h : sameCodes a b = true) :
    ∀ j, a.get j = b.get j := by
  induction a generalizing b with
  | leaf c data =>
    cases b with
    | leaf d payload => exact fun _ => beq_iff_eq.mp h
    | node l r => simp [sameCodes] at h
  | node l r ihL ihR =>
    cases b with
    | leaf d payload => simp [sameCodes] at h
    | node x y =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      intro j
      simp only [Tab.get,ihL hl _,ihR hr _]

private theorem parentOK_eq {a b : Tab} (h : ∀ j, a.get j = b.get j) (len : Nat) :
    parentOK a len = parentOK b len := by
  have eq : linkOK a = linkOK b := by
    funext rep S link
    simp only [linkOK,h]
  funext code links
  simp only [parentOK,eq]

private theorem four_level_codes :
    sameCodes EFLOuter.O56_51_1_4_0_0.T4 coverT4 = true := by decide +kernel

private def coverTables : Nat → Tab
  | 0 => EFLOuter.O56_51_1_4_0_0.T0
  | 1 => EFLOuter.O56_51_1_4_0_0.T1
  | 2 => EFLOuter.O56_51_1_4_0_0.T2
  | 3 => EFLOuter.O56_51_1_4_0_0.T3
  | 4 => coverT4
  | 5 => coverT5
  | _ => coverT6

private theorem cover_root : Tab.Mem 0 (coverTables 0) := rfl

private theorem cover_level4 : coverT4.all (parentOK coverT5 4) = true := by
  simp only [coverT4,Tab.all,coverK4_00,coverK4_01,coverK4_02,coverK4_03,coverK4_04,coverK4_05,coverK4_06,coverK4_07,coverK4_08,coverK4_09,coverK4_10,Bool.and_self]

private theorem cover_level5 : coverT5.all (parentOK coverT6 4) = true := by
  simp only [coverT5,Tab.all,coverK5_00,coverK5_01,coverK5_02,coverK5_03,coverK5_04,coverK5_05,coverK5_06,coverK5_07,coverK5_08,coverK5_09,coverK5_10,coverK5_11,coverK5_12,coverK5_13,coverK5_14,coverK5_15,coverK5_16,coverK5_17,Bool.and_self]

set_option maxRecDepth 8192 in
private theorem cover_levels : ∀ i < 6, (coverTables i).all (parentOK (coverTables (i+1)) 4) = true := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLOuter.O56_51_1_4_0_0.k0_0
  · exact EFLOuter.O56_51_1_4_0_0.k1_0
  · exact EFLOuter.O56_51_1_4_0_0.k2_0
  · have h := EFLOuter.O56_51_1_4_0_0.k3_0
    rw [parentOK_eq (sameCodes_get four_level_codes) 4] at h
    exact h
  · exact cover_level4
  · exact cover_level5

private def tabCodes : Tab → List Nat
  | .leaf c _ => [c]
  | .node a b => tabCodes a ++ tabCodes b

private theorem mem_tabCodes (c : Nat) (t : Tab) : c ∈ tabCodes t ↔ Tab.Mem c t := by
  induction t with
  | leaf d rows => simp [tabCodes,Tab.Mem]
  | node a b ha hb => simp [tabCodes,Tab.Mem,ha,hb]

private theorem cover_final : (tabCodes coverT6).toFinset = coreCodes.toFinset := by
  decide +kernel

theorem mem_coreCodes {c : Nat} (h : Tab.Mem c coverT6) : c ∈ coreCodes := by
  have m : c ∈ (tabCodes coverT6).toFinset := List.mem_toFinset.mpr ((mem_tabCodes c coverT6).mpr h)
  rw [cover_final] at m
  exact List.mem_toFinset.mp m

theorem reach_six {Q : Family} (lin : Linear Q) (enough : 6 ≤ count Q 4) :
    ∃ c ∈ coreCodes, ∃ τ : Fin 13 ↪ Fin 13,
      (unpack 16 c).toFinset ⊆ Q.image (fun L => mask (L.map τ)) := by
  obtain ⟨c,mem,τ,sub⟩ := reach_selected_anchors lin (by decide : 3 ≤ 4)
    enough coverTables cover_root cover_levels
  exact ⟨c,mem_coreCodes mem,τ,sub⟩

theorem six_from_rows {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : Linear Q) (enough : 6 ≤ count Q 4)
    (rows : ∀ c ∈ coreCodes, ∀ F : Nat → Prop, EFLTree.Linear 13 F →
      (∀ a ∈ unpack 16 c, F a) → (∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) →
      EFLTree.Colourable 13 13 F) : EFL13Completion.Colorable Q :=
  color_from_anchor_rows size lin (by decide : 3 ≤ 4) enough coverTables cover_root cover_levels
    (fun c h => rows c (mem_coreCodes h))

end EFLSixAnchors
