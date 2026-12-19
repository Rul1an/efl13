module
public import EFL13.M33Three.QuadNineDouble
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
open EFLOuter (mask img digit emb img_mask mask_injective sortL)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Next

structure Valid (H R : Family) (n : ℕ) : Prop where
  row : Row firstNine R
  size : R.card = n
  sub : R ⊆ net firstNine H

structure Stable (H : Family) (σ : Point ↪ Point) : Prop where
  nine : firstNine.map σ = firstNine
  zero : σ 0 = 0
  triples : send σ H = H

variable {H A B : Family} {n : ℕ} {es : List ℕ} {σ : Point ↪ Point}

theorem Valid.move (g : Valid H A n) (p : Stable H σ) : Valid H (send σ A) n := by
  refine ⟨p.nine ▸ g.row.sendTo σ,(send_size σ A).trans g.size,?_⟩
  intro e h
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  simpa only [p.nine,p.triples] using inNet_send σ (g.sub m)

theorem Stable.hub (p : Stable H σ) (A : Family) :
    (0 : Point) ∈ support (send σ A) ↔ (0 : Point) ∈ support A := by
  simpa only [p.zero] using support_send σ A 0

def permutes (es : List ℕ) (s : ℕ) :=
  packedOK s && digit s 0 == 0 && es.all (fun m => es.contains (img s m))

theorem permutes_ok {s : ℕ} (ls : Listed H es) (p : permutes es s = true) :
    ∃ e : Point ↪ Point, Stable H e ∧ ∀ {A r}, Listed A r → Listed (send e A) (act s r) := by
  simp only [permutes,packedOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at p
  obtain ⟨⟨⟨surj,inside⟩,pin⟩,closed⟩ := p
  let e := emb s surj
  refine ⟨e,⟨?_,Fin.ext pin,?_⟩,?_⟩
  · apply mask_injective
    rw [← img_mask s e (fun _ => rfl),firstMask,inside]
  · apply eq_of_subset_of_card_le _ (send_size e H).ge
    intro N h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    unfold Listed at ls
    have old : mask M ∈ es := List.mem_toFinset.mp (ls ▸ mem_image_of_mem mask m)
    have new := List.mem_toFinset.mpr (closed _ old)
    rw [← ls,img_mask s e (fun _ => rfl)] at new
    obtain ⟨D,d,eq⟩ := mem_image.mp new
    exact mask_injective eq ▸ d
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

def candidates (es : List ℕ) (cap : ℕ) := (allRows 4).filter fun r =>
  r.all (allowed es) && (decide (1 < cap) || !r.any (fun m => m.testBit 0))

theorem eligible (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (g : Valid H A 4) (cap : ℕ) (h : 1 < cap ∨ (0 : Point) ∉ support A) :
    ∃ r ∈ candidates es cap, Listed A r := by
  obtain ⟨r,m,eq,_⟩ := allRows_cover 4 A g.row g.size
  refine ⟨r,List.mem_filter.mpr ⟨m,?_⟩,eq⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',List.any_eq_false]
  have lift (i) (hi : i ∈ r) : ∃ M ∈ A, mask M = i := by
    have j := List.mem_toFinset.mpr hi
    rw [← eq] at j
    exact mem_image.mp j
  constructor
  · intro i hi
    obtain ⟨M,t,rfl⟩ := lift i hi
    rcases mem_union.mp (g.sub t) with u|pair
    · have := tr _ u
      have := g.row.size M t
      omega
    · exact avoids ls (mem_filter.mp pair).2
  · apply h.imp_right
    intro cold i hi
    obtain ⟨M,t,rfl⟩ := lift i hi
    exact fun hit => cold (mem_biUnion.mpr ⟨M,t,(EFLOuter.bit_mask M 0).mp hit⟩)
end Next
end EFL13M33Three.QuadNine.Stripe3.Two
