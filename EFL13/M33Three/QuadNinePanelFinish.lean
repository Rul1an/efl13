module
public import EFL13.M33Three.QuadNinePanelWork
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
open Finset EFLOuter TwoBases
open EFL13Geometry (Family)
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
def tags : List ℕ → ℕ
  | [] => 0
  | x :: r => x ||| tags r
def key (i : ℕ) := ((gen [] 9 4 511)[i/3]?).getD 0
theorem checked : (allRows 2).zipIdx.all (fun r => tags r.1 == key r.2) = true := by decide +kernel

theorem onTag {x : ℕ} {r : List ℕ} :
    (tags r).testBit x = true ↔ ∃ z ∈ r, z.testBit x = true := by
  induction r with
  | nil => simp [tags]
  | cons a r ih => simp [tags,Nat.testBit_or,ih]

theorem inTag {x : Point} {i : ℕ} {C : Family} (row : atRow 2 C i) :
    x ∈ support C ↔ (key i).testBit x.val = true := by
  obtain ⟨r,h,e⟩ := row
  have v : tags r = key i := beq_iff_eq.mp (List.all_eq_true.mp checked (r,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr h))
  rw [← v,onTag]
  constructor
  · intro j
    obtain ⟨f,m,k⟩ := mem_biUnion.mp j
    exact ⟨mask f,by rw [← List.mem_toFinset,← e];exact mem_image_of_mem mask m,
      (bit_mask f x).mpr k⟩
  · rintro ⟨q,m,u⟩
    rw [← List.mem_toFinset,← e] at m
    obtain ⟨f,mf,rfl⟩ := mem_image.mp m
    exact mem_biUnion.mpr ⟨f,mf,(bit_mask f x).mp u⟩

def same (i : ℕ) := ((1 <<< 3)-1 : ℕ) <<< (3*(i/3))
def shared (i : ℕ) := colUnion i (colsK2.map Prod.snd)
def full (m : ℕ) := (List.range 378).all fun i =>
  (cut (m >>> (378*i)) ||| shared i ||| same i) == (1 <<< 378)-1

theorem finish {m : ℕ} {t : PairState} (ok : Works t m) (done : full m = true) : Wide t := by
  intro A B C D a b c d sc sd off diff
  obtain ⟨i,hi,x⟩ := rowIndex 2 C c sc
  obtain ⟨j,hj,y⟩ := rowIndex 2 D d sd
  rw [rowsTwo] at hi hj
  have h := beq_iff_eq.mp (List.all_eq_true.mp done i (List.mem_range.mpr hi))
  have p := congrArg (fun z : ℕ => z.testBit j) h
  change (cut (m >>> (378*i)) ||| shared i ||| same i).testBit j = ((1 <<< 378)-1 : ℕ).testBit j at p
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hj,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at p
  rcases p with (bit|edge)|eq
  · rw [cut,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at bit
    exact ok i j hj bit.1 A B C D a b c d x y
  · obtain ⟨u,v,e,f⟩ := col_hit _ edge
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp v
    obtain ⟨g,l,hg⟩ := mem_image.mp ((col_exact colsK2_ok x k).mp e)
    obtain ⟨w,n,hw⟩ := mem_image.mp ((col_exact colsK2_ok y k).mp f)
    have eql := mask_injective (hg.trans hw.symm)
    exact (disjoint_left.mp off l (eql.symm ▸ n)).elim
  · rw [same,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at eq
    have e : key i = key j := by unfold key;rw [show i/3 = j/3 by omega]
    apply False.elim
    apply diff
    ext z
    rw [inTag x,inTag y,e]
end EFL13M33Three.QuadNine.Panel
