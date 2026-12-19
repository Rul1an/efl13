module
public import EFL13.M33Three.ExtraPaletteTriangle
@[expose] public section
namespace EFL13M33Three.Triangle
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars ExtraPalette Finset

/-- Each word describes the palettes passing one condition. The last word enforces the index bound. -/
def meetWords (n : Nat) (ws : List Nat) := ws.foldr (· &&& ·) (2^n-1)

theorem pick_word {n : Nat} {ws : List Nat} (h : meetWords n ws ≠ 0) :
    ∃ k < n, ∀ w ∈ ws, w.testBit k=true := by
  obtain ⟨k,bit⟩ := Nat.exists_testBit_of_ne_zero h
  refine ⟨k,?_⟩
  clear h
  induction ws with
  | nil => simpa [meetWords,Nat.testBit_two_pow_sub_one] using bit
  | cons w tail ih =>
    change (w &&& meetWords n tail).testBit k=true at bit
    rw [Nat.testBit_and,Bool.and_eq_true] at bit
    obtain ⟨bound,rest⟩ := ih bit.2
    exact ⟨bound,fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq ▸ bit.1) (rest v)⟩

private theorem at_index {α : Type} (f : α → Bool) (ps : List α) (k : Nat) (hk : k<ps.length) :
    (pack f ps).testBit k=f ps[k] := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p tail ih =>
    cases k with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ k => exact (Nat.testBit_bit_succ _ _ _).trans (ih _ (by simpa using hk))

/-- A common palette for the candidate colours and each intersecting pair colours an arbitrary
finite residual family. For four extras a complete pair table has six pair conditions. -/
theorem colour_of_words {core : List Nat} {xs : Array Nat} {ps : List Plan}
    (checked : ∀ p ∈ ps, valid core xs p=true)
    {D : Family} (idx : D → Fin xs.size)
    (physical : ∀ X, line xs[(idx X).val]! = X.val)
    (ws : List Nat) (nonzero : meetWords ps.length ws ≠ 0)
    (live : ∀ X, pack (fun p => decide (chosen p (idx X)<13)) ps ∈ ws)
    (edges : ∀ X Y : D, X ≠ Y → (X.val ∩ Y.val).Nonempty →
      pack (accepts xs (idx X) (idx Y)) ps ∈ ws)
    {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2≤L.card) (inc : decoded core ⊆ Q)
    (long : ∀ L ∈ Q, 3≤L.card → L ∈ decoded core ∪ D) : Colorable Q := by
  classical
  obtain ⟨k,hk,meets⟩ := pick_word nonzero
  let p := ps[k]
  have pass (f : Plan → Bool) (mem : pack f ps ∈ ws) : f p=true := by
    rw [← at_index f ps k hk]
    exact meets _ mem
  have bound (X : D) : chosen p (idx X) < 13 :=
    of_decide_eq_true (pass _ (live X))
  have ok := Bool.and_eq_true_iff.mp (checked p (List.getElem_mem hk))
  have base := ok.1
  simp only [batchOK,Bool.and_eq_true,beq_iff_eq] at base
  have size : ∀ L ∈ onBook p.base, 2≤L.card := by
    intro L hl
    obtain ⟨v,hv,rfl⟩ := row_mem hl
    exact of_decide_eq_true (List.all_eq_true.mp base.1.2 v hv)
  have covers : onBook p.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) base.1.1.2
  obtain ⟨old,proper,lists⟩ := decode_book p.base base.1.1.1 size
  let shade (L : Line) : Fin 13 := if h : L ∈ D then ⟨chosen p (idx ⟨L,h⟩),bound _⟩ else 0
  refine extend_proper lin (fun L h e => covers.symm ▸ retained lin sz inc long h e) old shade proper ?_ ?_
  · intro L hl
    let X : D := ⟨L,hl⟩
    have allowed' : allowed p.base xs[(idx X).val]! ⟨_,bound X⟩=true := by
      simpa [bound X] using List.all_eq_true.mp ok.2 _ (List.mem_range.mpr (idx X).isLt)
    have h := lists _ _ allowed'
    rw [physical X] at h
    simpa [shade,hl,X] using h
  · intro L hl M hm ne non same
    let X : D := ⟨L,hl⟩
    let Y : D := ⟨M,hm⟩
    have seen := pass _ (edges X Y (fun e => ne (congrArg Subtype.val e)) non)
    have same' : chosen p (idx X)=chosen p (idx Y) := by
      simpa [shade,hl,hm,X,Y] using congrArg Fin.val same
    have dis : xs[(idx X).val]! &&& xs[(idx Y).val]! = 0 := by
      simpa [accepts,bound X,bound Y,same'] using seen
    obtain ⟨v,hv⟩ := non
    obtain ⟨lh,mh⟩ := mem_inter.mp hv
    have x : v ∈ line xs[(idx X).val]! := (physical X).symm ▸ lh
    have y : v ∈ line xs[(idx Y).val]! := (physical Y).symm ▸ mh
    have bit := congrArg (fun w : Nat => w.testBit v.val) dis
    change (xs[(idx X).val]! &&& xs[(idx Y).val]!).testBit v.val=(0 : Nat).testBit v.val at bit
    rw [Nat.testBit_and,mem_line.mp x,mem_line.mp y] at bit
    simp at bit
end EFL13M33Three.Triangle
