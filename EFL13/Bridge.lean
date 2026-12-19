module
public import EFL13.Configuration
@[expose] public section

/-!
# Van de duale lijnkleuring naar `Erdos19.EFLConfig`

Claude Fable 5.2, privé. Een `EFLConfig V n` bestaat uit `n` klieken van `n` punten die paarsgewijs hoogstens één
punt delen. Duaal: de klieken zijn de `n` *punten*, elk hoekpunt `v` is een *lijn* `lijn C v`, de verzameling klieken
door `v`. Twee verschillende hoekpunten geven lijnen met hoogstens één gemeenschappelijk punt, en een gedeeld
hoekpunt geeft een lijn van minstens twee punten.

`DuaalKleurbaar n` zegt: elke lineaire familie van blokken van minstens twee punten op `Fin n` heeft een kleuring
met `n` kleuren waarin snijdende blokken verschillen. Hoofdresultaat: `DuaalKleurbaar n` geeft
`C.graph.chromaticNumber = n` voor elke `C : EFLConfig V n`, en dus volgt de formele uitspraak van Erdős-probleem 19
uit `∀ n, DuaalKleurbaar n`.
-/

namespace EFLBrug

open Erdos19

/-- De duale uitspraak op `n` punten: elke lineaire familie van blokken van minstens twee punten is met `n` kleuren
te kleuren zo dat twee verschillende blokken met een gemeenschappelijk punt verschillende kleuren hebben. -/
def DuaalKleurbaar (n : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)),
    (∀ a ∈ F, 2 ≤ a.card) →
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
    ∃ c : Finset (Fin n) → ℕ, (∀ a ∈ F, c a < n) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

/-- Controle dat de definitie voor `n = 0` niet onwaar is (kleuren zijn getallen onder `n`, geen functie naar
`Fin 0`): er zijn dan geen blokken van twee punten. -/
theorem duaalKleurbaar_zero : DuaalKleurbaar 0 := by
  intro F h2 _
  have leeg : ∀ a ∈ F, False := by
    intro a ha
    have h1 := h2 a ha
    have h0 : a.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ a
    rw [Fintype.card_fin] at h0
    omega
  exact ⟨fun _ => 0, fun a ha => (leeg a ha).elim, fun a ha => (leeg a ha).elim⟩

variable {V : Type*} {n : ℕ} (C : EFLConfig V n)

open scoped Classical in
/-- De lijn van een hoekpunt: de klieken waar het in ligt. -/
noncomputable def lijn (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v ∈ C.A i)

open scoped Classical in
theorem mem_lijn {v : V} {i : Fin n} : i ∈ lijn C v ↔ v ∈ C.A i := by
  simp [lijn]

open scoped Classical in
/-- Een hoekpunt ligt in de verzameling gedeelde hoekpunten precies als het gedeeld is. -/
theorem mem_sharedSet {v : V} : v ∈ C.sharedSet ↔ C.IsShared v := by
  unfold EFLConfig.sharedSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨i, hi⟩ := C.cover v
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩

open scoped Classical in
/-- Twee hoekpunten die samen in twee verschillende klieken liggen zijn gelijk. -/
theorem eq_of_two_common {u v : V} {i j : Fin n} (hij : i ≠ j)
    (hui : u ∈ C.A i) (huj : u ∈ C.A j) (hvi : v ∈ C.A i) (hvj : v ∈ C.A j) : u = v :=
  Finset.card_le_one.1 (C.inter_le i j hij) u (Finset.mem_inter.2 ⟨hui, huj⟩) v
    (Finset.mem_inter.2 ⟨hvi, hvj⟩)

/-- De lijn van een gedeeld hoekpunt heeft minstens twee punten. -/
theorem two_le_card_lijn {v : V} (hv : C.IsShared v) : 2 ≤ (lijn C v).card := by
  obtain ⟨i, j, hij, hi, hj⟩ := hv
  have hsub : ({i, j} : Finset (Fin n)) ⊆ lijn C v := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (mem_lijn C).2 hi
    · rw [Finset.mem_singleton.1 hx]
      exact (mem_lijn C).2 hj
  calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hij).symm
    _ ≤ (lijn C v).card := Finset.card_le_card hsub

/-- De lijnen van twee verschillende hoekpunten delen hoogstens één punt. -/
theorem card_inter_lijn_le {u v : V} (huv : u ≠ v) : (lijn C u ∩ lijn C v).card ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  intro i hi j hj
  by_contra hij
  obtain ⟨hui, hvi⟩ := Finset.mem_inter.1 hi
  obtain ⟨huj, hvj⟩ := Finset.mem_inter.1 hj
  exact huv (eq_of_two_common C hij ((mem_lijn C).1 hui) ((mem_lijn C).1 huj)
    ((mem_lijn C).1 hvi) ((mem_lijn C).1 hvj))

/-- Een gedeeld hoekpunt is door zijn lijn bepaald. -/
theorem eq_of_lijn_eq {u v : V} (hu : C.IsShared u) (h : lijn C u = lijn C v) : u = v := by
  obtain ⟨i, j, hij, hi, hj⟩ := hu
  have hvi : v ∈ C.A i := (mem_lijn C).1 (h ▸ (mem_lijn C).2 hi)
  have hvj : v ∈ C.A j := (mem_lijn C).1 (h ▸ (mem_lijn C).2 hj)
  exact eq_of_two_common C hij hi hj hvi hvj

/-- De duale familie van een configuratie: de lijnen van de gedeelde hoekpunten. -/
noncomputable def duaal : Finset (Finset (Fin n)) :=
  C.sharedSet.image (lijn C)

theorem two_le_card_of_mem_duaal : ∀ a ∈ duaal C, 2 ≤ a.card := by
  intro a ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
  exact two_le_card_lijn C ((mem_sharedSet C).1 hv)

/-- De duale familie is lineair. -/
theorem card_inter_le_of_mem_duaal :
    ∀ a ∈ duaal C, ∀ b ∈ duaal C, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hab
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
  exact card_inter_lijn_le C (fun h => hab (by rw [h]))

/-- **Brug per configuratie.** Een kleuring van de duale familie van `C` met `n` kleuren waarin snijdende lijnen
verschillen geeft een `n`-kleuring van de graaf van `C`. -/
theorem colorable_of_lijnkleuring (c : Finset (Fin n) → ℕ) (hlt : ∀ a ∈ duaal C, c a < n)
    (hc : ∀ a ∈ duaal C, ∀ b ∈ duaal C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    C.graph.Colorable n := by
  classical
  refine C.colorable_of_sharedColoring (fun v => if h : C.IsShared v then
      (⟨c (lijn C v), hlt _ (Finset.mem_image.2 ⟨v, (mem_sharedSet C).2 h, rfl⟩)⟩ : Fin n)
    else Classical.choose (C.cover v)) ?_
  intro i u v hu hv su sv heq0
  simp only [dite_eq_left su, dite_eq_left sv] at heq0
  have heq : c (lijn C u) = c (lijn C v) := congrArg Fin.val heq0
  by_contra huv
  have hne : lijn C u ≠ lijn C v := fun h => huv (eq_of_lijn_eq C su h)
  have hua : lijn C u ∈ duaal C := Finset.mem_image.2 ⟨u, (mem_sharedSet C).2 su, rfl⟩
  have hva : lijn C v ∈ duaal C := Finset.mem_image.2 ⟨v, (mem_sharedSet C).2 sv, rfl⟩
  have hint : (lijn C u ∩ lijn C v).Nonempty :=
    ⟨i, Finset.mem_inter.2 ⟨(mem_lijn C).2 hu, (mem_lijn C).2 hv⟩⟩
  exact hc _ hua _ hva hne hint heq

/-- **Brug.** Uit de duale uitspraak op `n` punten volgt dat de graaf van elke configuratie `n`-kleurbaar is. -/
theorem colorable_of_duaalKleurbaar (h : DuaalKleurbaar n) : C.graph.Colorable n := by
  obtain ⟨c, hlt, hc⟩ := h (duaal C) (two_le_card_of_mem_duaal C) (card_inter_le_of_mem_duaal C)
  exact colorable_of_lijnkleuring C c hlt hc

/-- Het kleurgetal is dan precies `n`. -/
theorem chromaticNumber_eq_of_duaalKleurbaar (h : DuaalKleurbaar n) :
    C.graph.chromaticNumber = n :=
  le_antisymm (colorable_of_duaalKleurbaar C h).chromaticNumber_le C.le_chromaticNumber

/-- De formele uitspraak van Erdős-probleem 19 (zoals in `FormalConjectures/ErdosProblems/19.lean`) volgt uit de
duale uitspraak voor elke `n`. -/
theorem erdos_19_of_duaalKleurbaar (h : ∀ n, DuaalKleurbaar n) :
    ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), C.graph.chromaticNumber = n :=
  fun _ n C => chromaticNumber_eq_of_duaalKleurbaar C (h n)

end EFLBrug

