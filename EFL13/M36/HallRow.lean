module
public import EFL13.M34.SpokeCertificate
public import EFL13.M36.HallCuts
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

def boundDeg (P G : Family) (v : Fin 13) := tdeg P v + (thru G v).card
def numerical (P G : Family) (x : Fin 13) (U : EFL13Geometry.Line) (gain : Fin 13 → Nat) :=
  let room := 13-boundDeg P G x
  let b := room+1-U.card
  let need := requiredInc G U b
  let avail := (U.powersetCard 2 \ P).card
  U.card ≤ room ∧ ((∃ y ∈ U, boundDeg P G y < b+gain y) ∨
    6*b < need ∨ avail+2*b < need ∨ avail+6*b < 2*need)

def ProofRow (P G : Family) (x : Fin 13) (N : EFL13Geometry.Line) (gain : Fin 13 → Nat) : Prop :=
  ∀ U ∈ N.powerset, U.Nonempty → numerical P G x U gain

theorem hall_row {Q G : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    {c : EFL13Geometry.Line → Nat} (paired : PairFib (T Q) c)
    (gp : PairGraph G) (vc : Valid G c) (x : Fin 13) (N : EFL13Geometry.Line)
    (gain : Fin 13 → Nat)
    (common : ∀ y ∈ N, gain y ≤ (atColors (T Q ∪ G) c x ∩ atColors (T Q ∪ G) c y).card)
    (cert : ProofRow (P Q) G x N gain) :
    ∃ d : N → Nat, Function.Injective d ∧ ∀ y : N, d y ∈ range 13 \ (atColors (T Q ∪ G) c x ∪ atColors (T Q ∪ G) c y.val) := by
  classical
  let F := T Q ∪ G
  let free := range 13 \ atColors F c x
  let allowed (y : N) := range 13 \ (atColors F c x ∪ atColors F c y.val)
  apply (all_card_le_biUnion_card_iff_existsInjective' allowed).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | non
  · simp
  let U := s.image Subtype.val
  have uu : U.card = s.card := card_image_of_injective _ Subtype.val_injective
  have un : U ⊆ N := by intro z hz; obtain ⟨y,_,rfl⟩ := mem_image.mp hz; exact y.property
  have cc := cert U (mem_powerset.mpr un) (non.image _)
  let room := 13-boundDeg (P Q) G x
  let b := room+1-U.card
  have easy : U.card ≤ room := cc.1
  have degree (y) : (thru F y).card ≤ boundDeg (P Q) G y := by
    have d := split_degree g rk y
    change (thru (P Q) y).card + 2*(thru (T Q) y).card = 12 at d
    have eq : thru F y = thru (T Q) y ∪ thru G y := by ext L; simp [F,thru]; tauto
    rw [eq]
    have lim := card_union_le (thru (T Q) y) (thru G y)
    unfold boundDeg tdeg
    omega
  have lo : room ≤ free.card := by
    have cx : (atColors F c x).card ≤ (thru F x).card := card_image_le
    have pr := degree x
    have bb := le_card_sdiff (atColors F c x) (range 13)
    rw [card_range] at bb
    dsimp only [room,free]
    omega
  by_contra! bad
  let missing := free \ s.biUnion allowed
  have enough : b ≤ missing.card := by
    have h := le_card_sdiff (s.biUnion allowed) free
    dsimp only [b,missing]
    omega
  obtain ⟨B,hB,num⟩ := exists_subset_card_eq enough
  have outside : Disjoint B (atColors F c x) := by
    apply disjoint_left.mpr
    intro k kb kx
    exact (mem_sdiff.mp (mem_sdiff.mp (hB kb)).1).2 kx
  have block (y) (yu : y ∈ U) : B ⊆ atColors F c y := by
    intro k kb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp yu
    have h := mem_sdiff.mp (hB kb)
    have f := mem_sdiff.mp h.1
    by_contra miss
    apply h.2
    exact mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨f.1,fun v => (mem_union.mp v).elim f.2 miss⟩⟩
  have bars := necessary_cuts g rk paired gp vc U B block
  rw [num] at bars
  rcases cc.2 with ⟨y,yu,low⟩ | b₁ | b₂ | b₃
  · have p := point_cut outside (block y yu)
    rw [num] at p
    have h := common y (un yu)
    have d := degree y
    change boundDeg (P Q) G y < b + gain y at low
    change gain y ≤ (atColors F c x ∩ atColors F c y).card at h
    omega
  · exact (Nat.not_lt_of_ge bars.1) b₁
  · exact (Nat.not_lt_of_ge bars.2.1) b₂
  · exact (Nat.not_lt_of_ge bars.2.2) b₃
end EFLM36Star
