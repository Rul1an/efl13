module
public import EFL13.M34.SpokePlans
public import EFL13.M22.Kernel
@[expose] public section

namespace EFLM34NF
open Finset EFL13Geometry EFLM34Overlap EFL13RankSixCatalogue

abbrev Shape := List Edge
def edges : List Edge := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (7, 8), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]
private theorem lists_pairs : ∀ x y : Fin 13, x ≠ y → x ≠ 12 → y ≠ 12 →
    (x,y) ∈ edges ∨ (y,x) ∈ edges := by decide +kernel

theorem as_edge {L : EFL13Geometry.Line} (sz : L.card = 2) (avoid : 12 ∉ L) :
    ∃ e ∈ edges, EFLM34Overlap.line e = L := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
  have xn : x ≠ 12 := by rintro rfl; exact avoid (mem_insert_self _ _)
  have yn : y ≠ 12 := by rintro rfl; exact avoid (mem_insert_of_mem (mem_singleton_self _))
  rcases lists_pairs x y ne xn yn with h | h
  · exact ⟨(x,y),h,rfl⟩
  · exact ⟨(y,x),h,Finset.pair_comm _ _⟩

def vertex (code : Nat) (i : Fin 13) : Fin 13 :=
  if i = 12 then 12 else Fin.ofNat 13 ((code >>> (4*i.val)) % 16)
def Related (A B : Family) : Prop := ∃ p : Equiv.Perm (Fin 13), p 12 = 12 ∧ permFamily p A = B
def Normal (n : Nat) (level : List Shape) : Prop := ∀ F : Family,
  (∀ L ∈ F, L.card = 2 ∧ 12 ∉ L) → F.card = n → ∃ dst ∈ level, Related F (EFLM34Overlap.family dst)

theorem base : Normal 0 [[]] := by
  intro F h zero
  have eq := card_eq_zero.mp zero
  subst F
  exact ⟨[],by simp,Equiv.refl _,rfl,by simp [permFamily,EFLM34Overlap.family]⟩

structure Route where
  edge : Edge
  dst : Shape
  code : Nat

def valid (src : Shape) (level : List Shape) (r : Route) : Bool :=
  decide (Function.Injective (vertex r.code)) && level.contains r.dst &&
    decide ((EFLM34Overlap.family (r.edge :: src)).image (fun L => L.image (vertex r.code)) = EFLM34Overlap.family r.dst)

theorem from_routes {src : Shape} {level : List Shape} {rows : List Route}
    (pass : rows.all (valid src level) = true)
    (all : edges.all (fun e => src.contains e || (rows.map Route.edge).contains e) = true)
    (e : Edge) (he : e ∈ edges) (new : EFLM34Overlap.line e ∉ EFLM34Overlap.family src) :
    ∃ dst ∈ level, Related (insert (EFLM34Overlap.line e) (EFLM34Overlap.family src)) (EFLM34Overlap.family dst) := by
  have h := List.all_eq_true.mp all e he
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with old | mem
  · exact False.elim (new (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,old,rfl⟩)))
  obtain ⟨r,rr,rfl⟩ := List.mem_map.mp mem
  have hh := List.all_eq_true.mp pass r rr
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hh
  let p := Equiv.ofBijective (vertex r.code) ⟨hh.1.1,Finite.surjective_of_injective hh.1.1⟩
  refine ⟨r.dst,hh.1.2,p,by change vertex r.code 12 = 12; simp [vertex],?_⟩
  have pc : (p.toEmbedding : Fin 13 → Fin 13) = vertex r.code := rfl
  simpa only [permFamily,map_eq_image,pc,EFLM34Overlap.family,List.map_cons,List.toFinset_cons] using hh.2

def Children (src : Shape) (level : List Shape) : Prop := ∀ e ∈ edges,
  EFLM34Overlap.line e ∉ EFLM34Overlap.family src →
  ∃ dst ∈ level, Related (insert (EFLM34Overlap.line e) (EFLM34Overlap.family src)) (EFLM34Overlap.family dst)

theorem grow {n : Nat} {before after : List Shape} (norm : Normal n before)
    (steps : ∀ src ∈ before, Children src after) : Normal (n+1) after := by
  intro F legal sz
  have pos : 0 < F.card := by omega
  obtain ⟨L,lf⟩ := card_pos.mp pos
  let H := F.erase L
  have hs : H.card = n := by simp [H,card_erase_of_mem lf,sz]
  obtain ⟨src,mem,p,fix,old⟩ := norm H (fun M m => legal _ (mem_of_mem_erase m)) hs
  have fresh : L.map p.toEmbedding ∉ EFLM34Overlap.family src := by
    rw [← old]
    intro hit
    obtain ⟨M,m,eq⟩ := mem_image.mp hit
    exact (mem_erase.mp m).1 ((map_injective p.toEmbedding) eq)
  have cs : (L.map p.toEmbedding).card = 2 := by rw [card_map,(legal L lf).1]
  have no : 12 ∉ L.map p.toEmbedding := by
    rintro h
    obtain ⟨x,xl,px⟩ := mem_map.mp h
    exact (legal L lf).2 (p.injective (px.trans fix.symm) ▸ xl)
  obtain ⟨e,he,eq⟩ := as_edge cs no
  obtain ⟨dst,mem',q,fix',next⟩ := steps src mem _ he (eq ▸ fresh)
  refine ⟨dst,mem',p.trans q,by change q (p 12) = 12; rw [fix,fix'],?_⟩
  have add : permFamily p F = insert (L.map p.toEmbedding) (EFLM34Overlap.family src) := by
    rw [← old]
    calc
      permFamily p F = permFamily p (insert L H) := by rw [show insert L H = F from insert_erase lf]
      _ = _ := by simp [permFamily]
  rw [eq,← add] at next
  simpa only [permFamily,image_image,Function.comp_def,map_map,Equiv.trans_toEmbedding] using next

end EFLM34NF
