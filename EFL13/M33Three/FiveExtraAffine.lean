module
public import EFL13.M33Three.FiveExtraPalette

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFLOuter8 EFL13Completion EFLMask
set_option maxRecDepth 8192
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point}

def affine := sys [7,25,42,76,112,146,164,193,33,66,20,136]
def direction (b : Block) : Fin 13 :=
  if b ∈ sys [33,76,146] then 0 else
  if b ∈ sys [66,25,164] then 1 else
  if b ∈ sys [20,42,193] then 2 else 3

theorem affineOK : ∀ b ∈ affine, ∀ d ∈ affine, b ≠ d → direction b = direction d →
    Disjoint b d ∧ ¬ (b.card = 2 ∧ d.card = 2) := by decide +kernel

theorem SparseFrame.four (H : SparseFrame F L j) (eq : projected j F = affine) :
    Colorable F := by
  let C (M : Line) := if M = L then (4 : Fin 13) else direction (cut j M)
  let T : Finset (Fin 13) := {0,1,2,3,4}
  have small (M) : C M ∈ T := by
    unfold C direction
    split_ifs <;> decide
  apply LL.extend H.g H.hl C
  · intro M hm N hn ne hit same
    have away (B : Line) (h : B ≠ L) : C B ≠ 4 := by
      simp only [C,h,ite_false,direction]
      split_ifs <;> decide
    have ml : M ≠ L := by
      intro e
      subst M
      exact away N ne.symm (same.symm.trans (by simp [C]))
    have nl : N ≠ L := by
      intro e
      subst N
      exact away M ne (same.trans (by simp [C]))
    have m : M ∈ core F L := mem_union.mpr ((hp_cases hm).resolve_left ml)
    have n : N ∈ core F L := mem_union.mpr ((hp_cases hn).resolve_left nl)
    simp only [C,ml,nl,ite_false] at same
    obtain ⟨dis,notBoth⟩ := affineOK _ (eq ▸ H.member m) _ (eq ▸ H.member n)
      (fun h => ne (H.inj m n h)) same
    obtain ⟨x,xm,xn⟩ := not_disjoint_iff.mp hit
    by_cases xl : x ∈ L
    · have pair (B) (hb : B ∈ core F L) (xb : x ∈ B) : (cut j B).card = 2 := by
        rw [H.size]
        exact (H.anc ((mem_union.mp hb).resolve_right
          (fun q => disjoint_left.mp (mem_filter.mp q).2 xb xl))).2.2
      exact notBoth ⟨pair _ m xm,pair _ n xn⟩
    exact H.meet xl xm xn dis
  · intro e he
    have sub (x) : cols F L C x ⊆ T := by
      intro b hb
      obtain ⟨M,_,rfl⟩ := mem_image.mp hb
      exact small M
    have le := card_le_card (union_subset (sub e.1) (sub e.2))
    have cap : T.card = 5 := by decide
    have room := le_card_sdiff (cols F L C e.1 ∪ cols F L C e.2) univ
    rw [card_univ,Fintype.card_fin] at room
    have h : (e.1,e.2) ∈ E F L := he
    rw [degL_eq (mem_E.mp h).1,degR_eq (mem_E.mp h).2.1]
    have eight : (univ \ L).card = 8 := H.eight
    apply max_le
    · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · have := H.five
      exact (card_le_card (filter_subset _ _)).trans (by omega)

theorem eightPlus (S : Sparse F L) (many : 8 ≤ (outer F L).card) : Colorable F := by
  obtain ⟨j,out,q,r,mem,canon⟩ := all_geometric S.g S.five
    (fun X h u => (S.cap X h u).trans (by decide))
  let k := q.symm.toEmbedding.trans j
  have eq : projected k F = sys r.2 := (reindex q j F).trans canon
  have H : SparseFrame F L k := ⟨S,fun x => out (q.symm x)⟩
  have big : ∀ n ∈ allSpaces, n.1 < 37 → ∃ x ∈ n.2, 3 < (decode 8 x).card := by
    decide +kernel
  have lo : 37 ≤ r.1 := by
    by_contra! h
    obtain ⟨x,hx,t⟩ := big r mem h
    have limit := H.limit
    rw [eq] at limit
    exact t.not_ge (limit _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)))
  have key : ∀ n ∈ allSpaces, 37 ≤ n.1 → 8 ≤ (trip (sys n.2)).card →
      n.2 = [7,25,42,76,112,146,164,193,33,66,20,136] := by decide +kernel
  have n := H.tripCount
  rw [eq] at n
  apply H.four
  rw [eq,key r mem lo (many.trans n.ge)]
  rfl

end EFL13M33Three.Vacancy
