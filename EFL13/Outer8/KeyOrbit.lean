module
public import EFL13.Outer8.AnchorAction
public import EFL13.Outer8Keys.Four
@[expose] public section
namespace EFLOuter8
open Finset EFLRestColours EFL13Geometry EFLNextDec10 EFL13Completion EFL13RankSixCatalogue
def keyFamily (s : List Nat) (k : Nat → Digit) := rawFamily (lineMasks s (pack s k))

theorem image_key {s : List Nat} (bound : ∀ m ∈ s, m < 256) (k : Nat → Digit)
    (p : Equiv.Perm Digit) (zero : p 0 = 0) :
    permFamily (act p) (keyFamily s k) = keyFamily s (p ∘ k) := by
  ext M
  constructor
  · intro hm
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hm
    apply (raw_cases s bound _ _).mpr
    rcases (raw_cases s bound k N).mp hn with rfl | ⟨m,h,rfl⟩ | ⟨a,x,free,rfl⟩
    · exact .inl (act_base p zero)
    · exact .inr (.inl ⟨m,h,act_lift p zero m _⟩)
    · obtain ⟨b,eq,atB⟩ := act_succ p zero a
      exact .inr (.inr ⟨b,x,(available_relabel s k p eq x).trans free,by simp [cross,atB,act_out p zero]⟩)
  · intro hm
    apply mem_image.mpr
    rcases (raw_cases s bound _ M).mp hm with rfl | ⟨m,h,rfl⟩ | ⟨b,x,free,rfl⟩
    · exact ⟨base,(raw_cases s bound k _).mpr (.inl rfl),act_base p zero⟩
    · exact ⟨lifted m (k m),(raw_cases s bound k _).mpr (.inr (.inl ⟨m,h,rfl⟩)),act_lift p zero m _⟩
    · obtain ⟨a,eq,atA⟩ := act_succ p.symm ((p.symm_apply_eq).mpr zero.symm) b
      have back : p a.succ = b.succ := by rw [← eq,Equiv.apply_symm_apply]
      obtain ⟨c,pc,atC⟩ := act_succ p zero a
      have same : c = b := Fin.succ_injective _ (pc.symm.trans back)
      subst c
      exact ⟨cross a x,(raw_cases s bound k _).mpr (.inr (.inr ⟨a,x,(available_relabel s k p back x).symm.trans free,rfl⟩)),
        by simp [cross,atC,act_out p zero]⟩

/-- A canonical key suffices, even if the input owner used arbitrary anchor names. -/
def CanonicalOK (n : Nat × List Nat) := ∀ k : Nat → Digit, Restricted 0 (n.2.map k) →
  LL.Space (keyFamily n.2 k) → PendingAfter36 (keyFamily n.2 k) → Colorable (keyFamily n.2 k)

theorem key_of_canonical {n : Nat × List Nat} (hn : n ∈ lowSpaces) (ok : CanonicalOK n) :
    EFLOuter8Keys.KeyOK n := by
  intro k F _ g pending
  obtain ⟨p,fix,valid⟩ := first_seen (n.2.map k) 0
  have zero := fix 0 (by decide)
  have eq := image_key (bounded n hn) k p zero
  have g' := EFL13R6Brug.space_perm (act p) g
  have cnt (j : Nat) : count (permFamily (act p) F) j = count F j := by
    unfold count;rw [EFLM31One.perm_filter (act p) F (·=j),EFL13R6Inv.card_perm]
  have pending' : PendingAfter36 (permFamily (act p) F) := by
    unfold PendingAfter36 at pending ⊢
    simpa only [EFL13R6Inv.card_perm,cnt] using pending
  apply colorable_of_permFamily (act p)
  change Colorable (permFamily (act p) (keyFamily n.2 k))
  change LL.Space (permFamily (act p) (keyFamily n.2 k)) at g'
  change PendingAfter36 (permFamily (act p) (keyFamily n.2 k)) at pending'
  rw [eq] at g' pending' ⊢
  exact ok (p ∘ k) (by simpa only [List.map_map] using valid) g' pending'
end EFLOuter8
