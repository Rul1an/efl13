module
public import EFL13.SkStar
@[expose] public section

/-! Lemma A′ (Claude, `claude-skeletdekking/RESULTAAT.md`, section 1): a bundle point `z` on no
skeleton line. Phases: pair lines without `z` in certificate order, triples without `z`, pair
lines through `z` in bundle order, then the skeleton and the triples through `z`. -/
namespace EFLSK
open Finset EFLF3

/-- A bundle certificate: a skeleton certificate whose order avoids `z`, the bundle point `z`
and the removal order of the pair lines through `z`. -/
structure BCert where
  c : Cert
  z : Fin 13
  zorder : List (Fin 13)

def BCert.zidx (b : BCert) (u : Fin 13) : ℕ := b.zorder.findIdx (fun v => decide (v = u))

/-- Points whose pair with `z` comes no earlier than that of `x`. -/
def BCert.late (b : BCert) (x : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun u => u ≠ b.z ∧ b.zidx x ≤ b.zidx u)

def BCert.soon (b : BCert) (x : Fin 13) : Finset (Fin 13) :=
  univ.filter (fun u => u ≠ b.z ∧ b.zidx u < b.zidx x)

/-- Points other than `z` with a residual neighbour other than `z`: a triple through `z` uses two. -/
def BCert.vz (b : BCert) : Finset (Fin 13) :=
  univ.filter (fun u => u ≠ b.z ∧ ∃ w, w ≠ b.z ∧ b.c.resid u w)

/-- C2 of Lemma A′: triangles of `R - z`, with `⌊(d_R(p) - 1)/2⌋` other triples per point. -/
def BCert.Tri (b : BCert) : Prop :=
  ∀ a d e : Fin 13, b.c.resid a d → b.c.resid a e → b.c.resid d e → a ≠ b.z → d ≠ b.z → e ≠ b.z →
    b.c.TriOK 1 a d e

instance (b : BCert) : Decidable b.Tri := by
  unfold BCert.Tri Cert.TriOK; infer_instance

/-- C3 of Lemma A′ in counting form: the pair `{z, x}` sees `k(x)` skeleton lines and the lines
through `z` that are still present. -/
def BCert.Bundle (b : BCert) : Prop :=
  ∀ x : Fin 13, x ≠ b.z → b.c.k x + (2 * (b.late x).card + (b.soon x).card) / 2 ≤ 13

instance (b : BCert) : Decidable b.Bundle := by unfold BCert.Bundle; infer_instance

/-- C1 (without pairs through `z`), C2, C3 and C4 of Lemma A′, plus `z` on no skeleton line
and an order that avoids `z`. -/
def BCert.Check (b : BCert) : Prop :=
  (∀ m ∈ b.c.skel, m.testBit b.z.val = false) ∧
  (∀ p ∈ b.c.order, p.1 ≠ b.z ∧ p.2 ≠ b.z) ∧
  (∀ x y : Fin 13, b.c.resid x y → x ≠ b.z → y ≠ b.z → b.c.beta x y + b.c.beta y x ≤ 14) ∧
  b.Tri ∧ b.Bundle ∧ b.c.lines.card + b.vz.card / 2 ≤ 13

instance (b : BCert) : Decidable b.Check := by unfold BCert.Check; infer_instance

/-- Removal rank of Lemma A′. -/
def BCert.rank (b : BCert) (L : Finset (Fin 13)) : ℕ :=
  if 4 ≤ L.card then b.c.order.length + b.zorder.length + 3
  else if 3 ≤ L.card then
    (if b.z ∈ L then b.c.order.length + b.zorder.length + 3 else b.c.order.length + 1)
  else if b.z ∈ L then b.c.order.length + 2 + b.zorder.findIdx (fun v => decide (v ∈ L ∧ v ≠ b.z))
  else b.c.rank L

theorem BCert.rank_zpair (b : BCert) {u : Fin 13} (uz : u ≠ b.z) :
    b.rank {b.z, u} = b.c.order.length + 2 + b.zidx u := by
  have c2 : ({b.z, u} : Finset (Fin 13)).card = 2 := card_pair uz.symm
  simp only [BCert.rank, c2, show ¬4 ≤ 2 by omega, show ¬3 ≤ 2 by omega, ite_false,
    mem_insert_self, ite_true, BCert.zidx]
  congr 2
  funext v
  exact decide_eq_decide.mpr (by
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, uz⟩)

theorem BCert.rank_top (b : BCert) {L : Finset (Fin 13)} (h : 4 ≤ L.card ∨ (L.card = 3 ∧ b.z ∈ L)) :
    b.rank L = b.c.order.length + b.zorder.length + 3 := by
  rcases h with h | ⟨h, hz⟩
  · simp [BCert.rank, h]
  · simp [BCert.rank, h, hz]

theorem BCert.rank_lt_top (b : BCert) {L : Finset (Fin 13)} (h : ¬(4 ≤ L.card ∨ (L.card = 3 ∧ b.z ∈ L))) :
    b.rank L < b.c.order.length + b.zorder.length + 3 := by
  have l4 : ¬4 ≤ L.card := fun h' => h (Or.inl h')
  by_cases h3 : 3 ≤ L.card
  · have hz : b.z ∉ L := fun hz => h (Or.inr ⟨by omega, hz⟩)
    simp only [BCert.rank, l4, h3, hz, ite_false, ite_true]
    omega
  · by_cases hz : b.z ∈ L
    · simp only [BCert.rank, l4, h3, hz, ite_false, ite_true]
      have := List.findIdx_le_length (p := fun v => decide (v ∈ L ∧ v ≠ b.z)) (xs := b.zorder)
      omega
    · simp only [BCert.rank, l4, h3, hz, ite_false]
      have := rank_small b.c (show L.card < 3 by omega)
      omega

theorem BCert.rank_short (b : BCert) {L : Finset (Fin 13)} (h : L.card < 3) (hz : b.z ∉ L) :
    b.rank L = b.c.rank L := by
  simp [BCert.rank, show ¬4 ≤ L.card by omega, show ¬3 ≤ L.card by omega, hz]

theorem BCert.rank_triple (b : BCert) {L : Finset (Fin 13)} (h : L.card = 3) (hz : b.z ∉ L) :
    b.rank L = b.c.order.length + 1 := by
  simp [BCert.rank, h, hz]

/-- A pair through `z` gets the last certificate position, as the order avoids `z`. -/
theorem BCert.crank_zpair (b : BCert) (avoid : ∀ p ∈ b.c.order, p.1 ≠ b.z ∧ p.2 ≠ b.z)
    {u : Fin 13} (uz : u ≠ b.z) : b.c.rank {b.z, u} = b.c.order.length := by
  have c2 : ({b.z, u} : Finset (Fin 13)).card = 2 := card_pair uz.symm
  simp only [Cert.rank, c2, show ¬3 ≤ 2 by omega, ite_false]
  refine List.findIdx_eq_length.mpr (fun p hp => ?_)
  obtain ⟨h1, h2⟩ := avoid p hp
  simp only [mem_insert, mem_singleton, decide_eq_false_iff_not]
  rintro ⟨a | a, b' | b', ne⟩
  exacts [h1 a, h1 a, h2 b', ne (a.trans b'.symm)]

end EFLSK
