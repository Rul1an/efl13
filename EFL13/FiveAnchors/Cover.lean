module
public import EFL13.FiveAnchors.CoverData
@[expose] public section

namespace EFLFiveAnchors
open EFLOuter Finset EFL13Geometry
open EFLSixAnchors hiding coreCodes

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
  | _ => coverT5

private theorem cover_root : Tab.Mem 0 (coverTables 0) := rfl

private theorem cover_level4 : coverT4.all (parentOK coverT5 4) = true := by
  simp only [coverT4,Tab.all,coverK4_00,coverK4_01,coverK4_02,coverK4_03,coverK4_04,coverK4_05,coverK4_06,coverK4_07,coverK4_08,coverK4_09,coverK4_10,Bool.and_self]

set_option maxRecDepth 8192 in
private theorem cover_levels : ∀ i < 5, (coverTables i).all (parentOK (coverTables (i+1)) 4) = true := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
    rfl | rfl | rfl | rfl | rfl
  · exact EFLOuter.O56_51_1_4_0_0.k0_0
  · exact EFLOuter.O56_51_1_4_0_0.k1_0
  · exact EFLOuter.O56_51_1_4_0_0.k2_0
  · have h := EFLOuter.O56_51_1_4_0_0.k3_0
    rw [parentOK_eq (sameCodes_get four_level_codes) 4] at h
    exact h
  · exact cover_level4

private def tabCodes : Tab → List Nat
  | .leaf c _ => [c]
  | .node a b => tabCodes a ++ tabCodes b

private theorem mem_tabCodes (c : Nat) (t : Tab) : c ∈ tabCodes t ↔ Tab.Mem c t := by
  induction t with
  | leaf d rows => simp [tabCodes,Tab.Mem]
  | node a b ha hb => simp [tabCodes,Tab.Mem,ha,hb]

private theorem cover_final : (tabCodes coverT5).toFinset = coreCodes.toFinset := by
  decide +kernel

theorem mem_coreCodes {c : Nat} (h : Tab.Mem c coverT5) : c ∈ coreCodes := by
  have m : c ∈ (tabCodes coverT5).toFinset := List.mem_toFinset.mpr ((mem_tabCodes c coverT5).mpr h)
  rw [cover_final] at m
  exact List.mem_toFinset.mp m

private def checkedCore (c : Nat) : Bool :=
  ((unpack 16 c).toFinset.card == 5) &&
    (unpack 16 c).all (fun a => EFLTree.overlap 13 a a == 4)

private theorem checked_cores : coreCodes.all checkedCore = true := by decide +kernel

theorem reach_five {Q : Family} (lin : EFL13Geometry.Linear Q) (enough : 5 ≤ count Q 4) :
    ∃ c ∈ coreCodes, ∃ τ : Fin 13 ↪ Fin 13,
      (unpack 16 c).toFinset ⊆ Q.image (fun L => mask (L.map τ)) := by
  obtain ⟨c,mem,τ,sub⟩ := reach_selected_anchors lin (by decide : 3 ≤ 4)
    enough coverTables cover_root cover_levels
  exact ⟨c,mem_coreCodes mem,τ,sub⟩

/-- Under the cap the reached mask set is exactly the image of the quad family. -/
theorem reach_five_exact {Q : Family} (lin : EFL13Geometry.Linear Q) (enough : 5 ≤ count Q 4)
    (cap : count Q 4 < 6) :
    ∃ c ∈ coreCodes, ∃ τ : Fin 13 ↪ Fin 13,
      (unpack 16 c).toFinset =
        (Q.filter (fun L => L.card = 4)).image (fun L => mask (L.map τ)) := by
  obtain ⟨c,hc,τ,raw⟩ := reach_five lin enough
  obtain ⟨ct,ranks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked_cores c hc)
  let A := Q.filter (fun L => L.card = 4)
  have incl : (unpack 16 c).toFinset ⊆ A.image (fun L => mask (L.map τ)) := by
    intro a ha
    obtain ⟨L,hL,rfl⟩ := mem_image.mp (raw ha)
    have h := beq_iff_eq.mp (List.all_eq_true.mp ranks _ (List.mem_toFinset.mp ha))
    change EFLTree.overlap 13 (EFLMask.mask (L.map τ)) (EFLMask.mask (L.map τ)) = 4 at h
    rw [EFLMask.overlap_mask,inter_self,card_map] at h
    exact mem_image.mpr ⟨L,mem_filter.mpr ⟨hL,h⟩,rfl⟩
  have inj : Function.Injective (fun L : EFL13Geometry.Line => mask (L.map τ)) :=
    EFLMask.mask_injective.comp (Finset.map_injective τ)
  have eqCard : count Q 4 = 5 := by omega
  have bounds : (A.image (fun L => mask (L.map τ))).card ≤ (unpack 16 c).toFinset.card := by
    rw [card_image_of_injective _ inj,beq_iff_eq.mp ct]
    exact eqCard.le
  exact ⟨c,hc,τ,eq_of_subset_of_card_le incl bounds⟩

/-- Use a row coloring that may assume there are no other quad masks. -/
theorem five_from_rows {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (lin : EFL13Geometry.Linear Q) (enough : 5 ≤ count Q 4) (cap : count Q 4 < 6)
    (rows : ∀ c ∈ coreCodes, ∀ F : Nat → Prop, EFLTree.Linear 13 F →
      (∀ a ∈ unpack 16 c, F a) →
      (∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a) →
      (∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ unpack 16 c) →
      EFLTree.Colourable 13 13 F) : EFL13Completion.Colorable Q := by
  obtain ⟨c,hc,τ,quadEq⟩ := reach_five_exact lin enough cap
  let F (a : Nat) := ∃ L ∈ Q, EFLMask.mask (L.map τ) = a
  have inj : Function.Injective (fun L : EFL13Geometry.Line => EFLMask.mask (L.map τ)) :=
    EFLMask.mask_injective.comp (Finset.map_injective τ)
  have ov (A B : EFL13Geometry.Line) :
      EFLTree.overlap 13 (EFLMask.mask (A.map τ)) (EFLMask.mask (B.map τ)) = (A ∩ B).card := by
    rw [EFLMask.overlap_mask,← map_inter,card_map]
  have linear : EFLTree.Linear 13 F := by
    rintro a b ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ne
    rw [ov]
    exact lin A hA B hB (fun e => ne (congrArg (fun L : EFL13Geometry.Line => EFLMask.mask (L.map τ)) e))
  have fixed (a) (ha : a ∈ unpack 16 c) : F a := by
    have m : a ∈ (Q.filter (fun L => L.card = 4)).image (fun L => mask (L.map τ)) :=
      quadEq ▸ List.mem_toFinset.mpr ha
    obtain ⟨L,hL,eq⟩ := mem_image.mp m
    exact ⟨L,(mem_filter.mp hL).1,eq⟩
  have sizes : ∀ a, F a → a < 8192 ∧ 2 ≤ EFLTree.overlap 13 a a := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨EFLMask.mask_lt _,by simpa [ov] using size A hA⟩
  have onlyQuads : ∀ a, F a → EFLTree.overlap 13 a a = 4 → a ∈ unpack 16 c := by
    rintro _ ⟨L,hL,rfl⟩ eq
    rw [ov,inter_self] at eq
    have m : EFLMask.mask (L.map τ) ∈ (Q.filter (fun L => L.card = 4)).image
        (fun L => mask (L.map τ)) := mem_image.mpr ⟨L,mem_filter.mpr ⟨hL,eq⟩,rfl⟩
    rw [← quadEq] at m
    exact List.mem_toFinset.mp m
  obtain ⟨col,proper⟩ := rows c hc F linear fixed sizes onlyQuads
  refine ⟨fun L => col (EFLMask.mask (L.val.map τ)),?_⟩
  rintro A B ne ⟨x,xa,xb⟩
  exact proper _ _ ⟨A.val,A.property,rfl⟩ ⟨B.val,B.property,rfl⟩
    (fun e => ne (Subtype.ext (inj e))) (by rw [ov]; exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)

end EFLFiveAnchors
