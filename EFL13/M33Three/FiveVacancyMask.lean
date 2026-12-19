module
public import EFL13.M33Three.FiveVacancyKit
public import EFL13.Outer8.Walk

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset EFLMask EFLOuter8
def shade (code m : Nat) : Shade := ⟨((code >>> (3*m)) % 8) % 7, Nat.mod_lt _ (by decide)⟩
def testBook (s : List Nat) (r : Fin 5 → List Nat) (u code : Nat) : Prop :=
  (∀ x ∈ s, x < 256) ∧ u ∈ s ∧ (decode 8 u).card = 3 ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ u → y ≠ u → x ≠ y → x &&& y ≠ 0 → shade code x ≠ shade code y) ∧
  (∀ i, ∀ x ∈ r i, x < 256 ∧ ∀ y ∈ r i, x ≠ y → shade code x ≠ shade code y) ∧
  (∀ c : Shade, ∃ x ∈ s, x ≠ u ∧ shade code x = c ∧ x &&& u ≠ 0)

theorem meetDigits {x y : Nat} (a : x < 256) (_b : y < 256) :
    ¬ Disjoint (decode 8 x) (decode 8 y) ↔ x &&& y ≠ 0 := by
  have eq : decode 8 (x &&& y) = decode 8 x ∩ decode 8 y := by
    ext z
    simp [decode,Nat.testBit_and]
  have low : x &&& y < 2^8 := lt_of_le_of_lt Nat.and_le_left a
  rw [disjoint_iff_inter_eq_empty,← eq]
  have zero : decode 8 0 = ∅ := by decide +kernel
  exact not_congr ⟨fun h => by rw [← mask_decode low,h,← zero,mask_decode (by decide : 0 < 2^8)],
    fun h => h.symm ▸ zero⟩

theorem inSystem {x : Block} {s : List Nat} (h : x ∈ sys s) :
    ∃ m ∈ s, decode 8 m = x := List.mem_map.mp (List.mem_toFinset.mp h)

theorem testBook.sound {s : List Nat} {r : Fin 5 → List Nat} {u code : Nat}
    (h : testBook s r u code) :
    Bank (sys s) (fun i => sys (r i)) (decode 8 u) (fun b => shade code (mask b)) := by
  obtain ⟨bound,mem,three,proper,rainbow,hits⟩ := h
  constructor
  · exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,mem,rfl⟩),three⟩
  · intro b hb d hd bu du ne meet
    obtain ⟨x,hx,rfl⟩ := inSystem hb
    obtain ⟨y,hy,rfl⟩ := inSystem hd
    rw [mask_decode (n:=8) (bound x hx),mask_decode (n:=8) (bound y hy)]
    exact proper x hx y hy (fun e => bu (congrArg (decode 8) e)) (fun e => du (congrArg (decode 8) e))
      (fun e => ne (congrArg (decode 8) e)) ((meetDigits (bound x hx) (bound y hy)).mp meet)
  · intro i b hb d hd ne
    obtain ⟨x,hx,rfl⟩ := inSystem hb
    obtain ⟨y,hy,rfl⟩ := inSystem hd
    rw [mask_decode (n:=8) (rainbow i x hx).1,mask_decode (n:=8) (rainbow i y hy).1]
    exact (rainbow i x hx).2 y hy fun e => ne (congrArg (decode 8) e)
  · intro c
    obtain ⟨x,hx,ne,color,hit⟩ := hits c
    refine ⟨decode 8 x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),?_,?_,
      (meetDigits (bound x hx) (bound u mem)).mpr hit⟩
    · intro eq
      apply ne
      simpa only [mask_decode (n:=8) (bound x hx),mask_decode (n:=8) (bound u mem)]
        using congrArg mask eq
    · rw [mask_decode (n:=8) (bound x hx)]
      exact color

end EFL13M33Three.Vacancy
