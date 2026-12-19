module
public import EFL13.M33Three.QuadNineRowsTwo
public import EFL13.M33Three.QuadNinePointTwo
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev T := model left3
abbrev PairList := List (List ℕ × List ℕ)
structure Good (R : Family) (n : ℕ) : Prop where
  row : Row firstNine R
  size : R.card = n
  sub : R ⊆ net firstNine T
structure Fixes (σ : Point ↪ Point) : Prop where
  nine : firstNine.map σ = firstNine
  zero : σ 0 = 0
  triples : send σ T = T
variable {A B : Family} {n : ℕ} {r u : List ℕ} {σ : Point ↪ Point}
theorem Good.move (g : Good A n) (p : Fixes σ) : Good (send σ A) n := by
  refine ⟨p.nine ▸ g.row.sendTo σ,(send_size σ A).trans g.size,?_⟩
  intro e h
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  simpa only [p.nine,p.triples] using inNet_send σ (g.sub m)
theorem Fixes.cold (p : Fixes σ) (h : (0 : Point) ∉ support A) :
    (0 : Point) ∉ support (send σ A) := by
  rw [← p.zero,support_send]
  exact h
def auto (s : ℕ) := packedOK s && digit s 0 == 0 &&
  ((img s 7 == 7 && img s 25 == 25) || (img s 7 == 25 && img s 25 == 7))
def act (s : ℕ) (u : List ℕ) := sortL (u.map (img s))
theorem action {s : ℕ} (p : auto s = true) :
    ∃ e : Point ↪ Point, Fixes e ∧ ∀ {A r}, Listed A r → Listed (send e A) (act s r) := by
  simp only [auto,packedOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at p
  obtain ⟨⟨⟨surj,inside⟩,pin⟩,pair⟩ := p
  let e := emb s surj
  refine ⟨e,⟨?_,Fin.ext pin,?_⟩,?_⟩
  · apply mask_injective
    rw [← img_mask s e (fun _ => rfl),firstMask,inside]
  · have l : mask (left3.map e) = img s 7 := by
      rw [← img_mask s e (fun _ => rfl),show mask left3 = 7 by decide +kernel]
    have r : mask (right3.map e) = img s 25 := by
      rw [← img_mask s e (fun _ => rfl),show mask right3 = 25 by decide +kernel]
    have a : mask left3 = 7 := by decide +kernel
    have b : mask right3 = 25 := by decide +kernel
    simp only [T,model,send,image_insert,image_singleton]
    rcases pair with h|h
    · rw [mask_injective (l.trans (h.1.trans a.symm)),mask_injective (r.trans (h.2.trans b.symm))]
    · rw [mask_injective (l.trans (h.1.trans b.symm)),mask_injective (r.trans (h.2.trans a.symm))]
      decide +kernel
  · intro R xs h
    have comp : (fun M : Line => mask (M.map e)) = img s ∘ mask := by
      funext M
      exact (img_mask s e (fun _ => rfl) M).symm
    unfold Listed send act
    rw [image_image,sortL,List.toFinset_eq_of_perm _ _ (List.perm_insertionSort _ _)]
    simp only [Function.comp_def]
    unfold Listed at h
    rw [comp,← image_image,h]
    ext i
    simp
def coldRows := (allRows 4).filter fun r =>
  r.all (allowed roots) && !r.any (fun m => m.testBit 0)
theorem coldMember (g : Good A 4) (h : (0 : Point) ∉ support A) :
    ∃ r ∈ coldRows, Listed A r := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 4 A g.row g.size
  refine ⟨r,List.mem_filter.mpr ⟨m,?_⟩,eq⟩
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',List.any_eq_false]
  have lift (i) (hi : i ∈ r) : ∃ M ∈ A, mask M = i := by
    have j := List.mem_toFinset.mpr hi
    rw [← eq] at j
    exact mem_image.mp j
  constructor
  · intro i hi
    obtain ⟨M,t,rfl⟩ := lift i hi
    rcases mem_union.mp (g.sub t) with tr|pair
    · have sz : M.card = 3 := by
        simp only [T,model,mem_insert,mem_singleton] at tr
        rcases tr with rfl|rfl|rfl <;> decide +kernel
      have := g.row.size M t
      omega
    · exact avoids ls (mem_filter.mp pair).2
  · intro i hi
    obtain ⟨M,t,rfl⟩ := lift i hi
    exact (fun hit => h (mem_biUnion.mpr ⟨M,t,(EFLOuter.bit_mask M 0).mp hit⟩))
end EFL13M33Three.QuadNine.Stripe3.Two
