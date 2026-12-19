module
public import EFL13.Spiegel
@[expose] public section

namespace EFLPartners
open Finset EFLReflection
variable {P G : Type*} [DecidableEq P] [AddCommGroup G]

/-- At each point of a long line, its colour is shielded by the point itself
or by a pair consumed by any long line in the family. -/
def Protected (F : Finset (Finset P)) (label : P → G) (center : Finset P → G) : Prop :=
  ∀ L ∈ F, 3 ≤ L.card → ∀ x ∈ L, ∃ y,
    label x + label y = center L ∧
    (y = x ∨ ∃ B ∈ F, 3 ≤ B.card ∧ x ∈ B ∧ y ∈ B)

theorem proper (F : Finset (Finset P)) (label : P → G) (inj : Function.Injective label)
    (center : Finset P → G) (size : ∀ L ∈ F, 2 ≤ L.card)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (cert : Protected F label center)
    (separate : ∀ A ∈ F, ∀ B ∈ F, 3 ≤ A.card → 3 ≤ B.card →
      A ≠ B → (A ∩ B).Nonempty → center A ≠ center B) :
    Proper F (color label center) := by
  have endpoint {L : Finset P} {x : P} (two : L.card = 2) (hx : x ∈ L) :
      ∃ y, x ≠ y ∧ L = {x,y} := by
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨b,ab,rfl⟩
    · have eq := mem_singleton.mp hx
      subst x
      exact ⟨a,ab.symm,pair_comm ..⟩
  have mixed {A B : Finset P} (ha : A ∈ F) (hb : B ∈ F)
      (large : 3 ≤ A.card) (two : B.card = 2) {x : P} (xa : x ∈ A) (xb : x ∈ B) :
      color label center A ≠ color label center B := by
    obtain ⟨z,xz,rfl⟩ := endpoint two xb
    obtain ⟨y,ey,h⟩ := cert A ha large x xa
    intro eq
    have big : A.card ≠ 2 := by omega
    have same : center A = label x + label z := by simpa [color,big,xz] using eq
    have yz := inj (add_left_cancel (ey.trans same))
    subst y
    rcases h with fixed | ⟨C,hC,largeC,xc,zc⟩
    · exact xz fixed.symm
    · have sub : ({x,z} : Finset P) ⊆ C :=
        insert_subset_iff.mpr ⟨xc,singleton_subset_iff.mpr zc⟩
      have ne : ({x,z} : Finset P) ≠ C := by
        intro e
        rw [← e,two] at largeC
        omega
      have contradiction := linear _ hb _ hC ne
      rw [inter_eq_left.mpr sub,two] at contradiction
      omega
  intro A hA B hB ne meet
  obtain ⟨x,hx⟩ := meet
  obtain ⟨xa,xb⟩ := mem_inter.mp hx
  by_cases a : A.card = 2 <;> by_cases b : B.card = 2
  · obtain ⟨y,xy,rfl⟩ := endpoint a xa
    obtain ⟨z,xz,rfl⟩ := endpoint b xb
    intro eq
    have sums : label x + label y = label x + label z := by simpa [color,xy,xz] using eq
    exact ne (inj (add_left_cancel sums) ▸ rfl)
  · have := size B hB
    exact (mixed hB hA (by omega) a xb xa).symm
  · have := size A hA
    exact mixed hA hB (by omega) b xa xb
  · have ha := size A hA
    have hb := size B hB
    simpa [color,a,b] using separate A hA B hB (by omega) (by omega) ne ⟨x,hx⟩

end EFLPartners
