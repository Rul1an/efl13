module
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineMarkShapes
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.FourPair
open Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask mask_injective)
set_option maxHeartbeats 4200000
def Cover (r0 : Rep) :=
  ∀ T, Listed T r0 → ∀ R : Fin 4 → Family,
    (∀ i, Row firstNine (R i)) → (∀ i, R i ⊆ net firstNine T) →
    (∀ i j, i ≠ j → Disjoint (R i) (R j)) →
    (∀ i, (R i).card = if i < 2 then 4 else if i = 2 then 3 else 2) →
    ∃ (c : Line → Shade) (p : Lab), Works firstNine T c ∧
        (∀ i, Fits c 8 (R i)) ∧ Vacant firstNine T c p 8
variable {D : Board} {U : Family} {roots : List ℕ} {B : Piles}

theorem certify (ls : Listed U roots) (ok : check roots D = true)
    (se : seals roots D = true) (idx : Table8 5 roots D B)
    (checked : later (trim8 5 B) (full D) 0 = true)
    (tr : ∀ M ∈ U, M.card = 3) : Cover roots := by
  intro T t R h sub apart lens
  unfold Listed at t
  have e : T = U := image_injective mask_injective (t.trans (show U.image mask = _ from ls).symm)
  subst T
  have bd (i) : (R i).card ≤ 4 := by rw [lens]; split_ifs <;> omega
  have lo (i) : 7 ≤ 5 + (R i).card := by rw [lens]; split_ifs <;> omega
  have tags (i : Fin 4) := match8 D ls tr (h i) (bd i) (lo i) (sub i) idx
  choose v mem m using tags
  let f (i : Fin 4) := tag8 (R i).card (v i)
  have off (i j : Fin 4) (ne : i ≠ j) : (f i).1 &&& (f j).1 = 0 := by
    have e := (m i).apart (m j) (apart i j ne)
    exact e
  have ne : f 0 ≠ f 1 := by
    intro eq
    obtain ⟨M,q⟩ := card_pos.mp (by rw [lens]; decide : 0 < (R 0).card)
    have bit : (f 0).1.testBit (mask M) = true :=
      ((m 0).mem (mask M)).mpr (mem_image_of_mem _ q)
    exact clash (off 0 1 (by decide)) bit (eq ▸ bit)
  have pos (i) : f i ∈ trim8 5 B (if i < 2 then 4 else if i = 2 then 3 else 2) := by
    rw [← lens i]
    exact mem i
  obtain ⟨k,w,a,b,c,d⟩ := scan (a := f 0) (b := f 1) (c := f 2) (d := f 3) checked
    (pos 0) (pos 1) (pos 2) (pos 3) ne (off 0 1 (by decide)) (off 1 0 (by decide))
    (off 0 2 (by decide)) (off 0 3 (by decide)) (off 1 2 (by decide))
    (off 1 3 (by decide)) (off 2 3 (by decide))
  have all (i : Fin 4) : (v i).2.2.testBit k = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  obtain ⟨g,works,pick⟩ := colors ls ok w
  obtain ⟨p,vac⟩ := badgeVacant ls se w pick
  exact ⟨g,p,works,fun i => (m i).valid k g (all i) (fun M j => pick M (sub i j)),vac⟩
end EFL13M33Three.QuadNine.Stripe3.FourPair
