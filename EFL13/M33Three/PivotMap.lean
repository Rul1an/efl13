module
public import EFL13.M33Three.Pivot
public import EFL13.M22.Kernel
@[expose] public section

namespace EFL13M33Stars
open Finset EFL13RankSixCatalogue

def targetPoint (word x : Nat) := (word >>> (4*x)) &&& 15

private theorem bit_mask (x y : Nat) : (mask x).testBit y = decide (x=y) := by
  simp [mask,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem bit_image (word m y : Nat) : (image word m).testBit y = true ↔
    ∃ x < 13, m.testBit x = true ∧ targetPoint word x = y := by
  let step := fun (acc x : Nat) => if m.testBit x then acc ||| mask (targetPoint word x) else acc
  have aux (xs : List Nat) (acc : Nat) :
      (xs.foldl step acc).testBit y = true ↔
      acc.testBit y = true ∨ ∃ x ∈ xs, m.testBit x = true ∧ targetPoint word x = y := by
    induction xs generalizing acc with
    | nil => simp
    | cons a rest ih =>
      rw [List.foldl_cons,ih]
      by_cases h : m.testBit a = true
      · simp only [step,h,ite_true,Nat.testBit_or,Bool.or_eq_true,bit_mask,decide_eq_true_eq,List.mem_cons]
        grind
      · simp only [step,h,List.mem_cons]
        grind
  simpa [image,points,step,targetPoint,List.mem_range] using aux points 0

private theorem full_bit (y : Nat) : (8191 : Nat).testBit y = true ↔ y < 13 := by
  change (2^13-1 : Nat).testBit y = true ↔ _
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

/-- Acceptance of the universe mask yields an actual point permutation acting
on every decoded line, including lines absent from the certificate. -/
theorem permutation_of_full (word : Nat) (full : image word 8191 = 8191) :
    ∃ e : Equiv.Perm (Fin 13), ∀ m, (line m).map e.toEmbedding = line (image word m) := by
  have bounded (x : Fin 13) : targetPoint word x < 13 := by
    apply (full_bit _).mp
    rw [← full]
    exact (bit_image _ _ _).mpr ⟨x,x.isLt,(full_bit _).mpr x.isLt,rfl⟩
  let f (x : Fin 13) : Fin 13 := ⟨_,bounded x⟩
  have onto : Function.Surjective f := by
    intro y
    have h := (full_bit _).mpr y.isLt
    rw [← full] at h
    obtain ⟨x,hx,_,eq⟩ := (bit_image _ _ _).mp h
    exact ⟨⟨x,hx⟩,Fin.ext eq⟩
  let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  refine ⟨e,?_⟩
  intro m
  ext y
  rw [mem_map,mem_line,bit_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,x.isLt,mem_line.mp hx,rfl⟩
  · rintro ⟨x,hx,hit,eq⟩
    exact ⟨⟨x,hx⟩,mem_line.mpr hit,Fin.ext eq⟩

def decoded (ms : List Nat) : EFL13Geometry.Family := ms.toFinset.image line

private theorem mem_decoded {s : EFL13Geometry.Line} {ms : List Nat} :
    s ∈ decoded ms ↔ ∃ n ∈ ms, line n = s := by simp [decoded]

/-- Boolean acceptance supplies a point permutation between the two real cores. -/
theorem realizes {as : List Nat} {p : Nat} {roots : List (List Nat)} {m : List Nat} {w : Nat × Nat}
    (h : accepts as p roots m w = true) :
    ∃ target ∈ roots, ∃ e : Equiv.Perm (Fin 13),
      permFamily e (decoded (core as p m)) = decoded target := by
  unfold accepts at h
  cases ix : roots[w.1]? with
  | none => simp [ix] at h
  | some target =>
    simp only [ix,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨full,_⟩,_⟩,fw⟩,bw⟩ := h
    obtain ⟨e,he⟩ := permutation_of_full w.2 full
    refine ⟨target,List.mem_of_getElem? ix,e,?_⟩
    ext L
    constructor
    · intro hl
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
      obtain ⟨n,hn,rfl⟩ := mem_decoded.mp hS
      exact mem_decoded.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp fw _ (List.mem_map.mpr ⟨n,hn,rfl⟩)),(he n).symm⟩
    · intro hl
      obtain ⟨n,hn,rfl⟩ := mem_decoded.mp hl
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp bw _ hn))
      exact mem_image.mpr ⟨line k,mem_decoded.mpr ⟨k,hk,rfl⟩,(he k).trans (congrArg line eq)⟩

end EFL13M33Stars
