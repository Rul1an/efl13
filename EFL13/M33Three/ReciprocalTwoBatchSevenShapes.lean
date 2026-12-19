module
public import EFL13.M33Three.ReciprocalTwoBatchDirectRows
public import EFL13.M33Three.ReciprocalTwoBatchRaiseRows
@[expose] public section

namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Mono39
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4200000

def shape7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4,3,0,0),(4,2,1,0),(4,1,1,1),(3,3,1,0),(3,2,2,0),(3,2,1,1),(2,2,2,1)]

def sizes4 (R : Rows4) := ((R 0).card,(R 1).card,(R 2).card,(R 3).card)

theorem seven {T : Family} {R : Rows4} (h : ValidRows T R)
    (ord : Antitone (fun i => (R i).card)) (size : mass R = 7) : sizes4 R ∈ shape7 := by
  have sub : support (R 0) ⊆ firstNine := by
    intro x h'
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp h'
    exact (h.rows 0).inside e he hx
  have bound := card_le_card sub
  rw [(h.rows 0).card, show firstNine.card = 9 by decide +kernel] at bound
  have a : (R 1).card ≤ (R 0).card := ord (by decide : (0 : Fin 4) ≤ 1)
  have b : (R 2).card ≤ (R 1).card := ord (by decide : (1 : Fin 4) ≤ 2)
  have c : (R 3).card ≤ (R 2).card := ord (by decide : (2 : Fin 4) ≤ 3)
  simp only [mass,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at size
  change (R 0).card + ((R 1).card + ((R 2).card + (R 3).card)) = 7 at size
  simp only [sizes4,shape7,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

def Extra7 := Family → (Line → Shade) → Shade → Prop

def SevenPalette (layer : Layer) (extra : Extra7) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ U : Rows4, ValidRows T U → sizes4 U ∈ shape7 →
    ∃ c u, Works firstNine T c ∧ extra T c u ∧ ∀ i, Fits c u (U i)

def Supply7 (layer : Layer) (extra : Extra7) (low : ℕ) : Prop :=
  ∀ t ∈ layer, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ R : Rows4, ValidRows T R → low ≤ mass R → mass R ≤ 7 →
  ∀ c u, Works firstNine T c → extra T c u → (∀ i, Fits c u (R i)) →
    Nonempty (OddTwo.Plan firstNine T R)

theorem fromSeven {layer : Layer} {extra : Extra7} {d low : ℕ}
    (small : ∀ t ∈ layer, t.toFinset.card ≤ 4)
    (pal : SevenPalette layer extra) (cells : Supply7 layer extra low)
    (lo : low ≤ d) (hi : d ≤ 7) : DirectBank d layer := by
  intro t ht T ls tri R h _ total
  have s : T.card ≤ 4 := by
    have eq : T.image mask = t.toFinset := ls
    rw [← card_image_of_injective T mask_injective, eq]
    exact small _ ht
  have at7 : PaletteAt T 7 (extra T) := fun U v a m => pal _ ht _ ls tri U v (seven v a m)
  obtain ⟨c,u,w,e,f⟩ := at7.below tri (by decide) (by omega) h (by omega)
  exact cells _ ht _ ls tri _ h (by omega) (by omega) c u w e f

theorem directThree {extra : Extra7} (pal : SevenPalette c3 extra)
    (cells : Supply7 c3 extra 5) {d : ℕ} (lo : 5 ≤ d) (hi : d ≤ 7) :
    DirectBank d c3 := fromSeven (by decide +kernel) pal cells lo hi

theorem directFour {extra : Extra7} (pal : SevenPalette lev4 extra)
    (cells : Supply7 lev4 extra 4) {d : ℕ} (lo : 4 ≤ d) (hi : d ≤ 7) :
    DirectBank d lev4 := fromSeven (by decide +kernel) pal cells lo hi

end EFL13M33Three.QuadNine
