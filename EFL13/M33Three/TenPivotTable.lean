module
public import EFL13.M33Three.TenPivotStep

@[expose] public section
namespace EFL13M33Three.TenPivot
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

private theorem in_decoded {s : Line} {ms : List Nat} :
    s ∈ decoded ms ↔ ∃ n ∈ ms, line n = s := by simp [decoded]
abbrev Moves := List (Nat × Nat)
def acts (C U : List Nat) (p : Nat) (row : Nat × Nat) :=
  let w := row.2
  image w 8191 == 8191 && image w row.1 == p &&
    C.all (fun m => C.contains (image w m)) && U.all (fun m => U.contains (image w m))

private theorem stays {ms : List Nat} {w : Nat} {e : Equiv.Perm (Fin 13)}
    (he : ∀ m, (line m).map e.toEmbedding = line (image w m))
    (ok : ms.all (fun m => ms.contains (image w m))=true) :
    permFamily e (decoded ms) ⊆ decoded ms := by
  intro L hl
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨m,hm,rfl⟩ := in_decoded.mp hx
  rw [he]
  exact in_decoded.mpr ⟨_,List.contains_iff_mem.mp (List.all_eq_true.mp ok _ hm),rfl⟩

theorem moves_of_rows {C U : List Nat} {p : Nat} {rows : Moves}
    (ok : rows.all (acts C U p)=true) :
    ∀ X ∈ decoded (rows.map Prod.fst), ∃ e : Equiv.Perm (Fin 13), X.map e.toEmbedding=line p ∧
        permFamily e (decoded C)=decoded C ∧ permFamily e (decoded U) ⊆ decoded U := by
  intro X hx
  obtain ⟨m,hm,rfl⟩ := in_decoded.mp hx
  obtain ⟨⟨u,w⟩,hr,rfl⟩ := List.mem_map.mp hm
  have yes := List.all_eq_true.mp ok _ hr
  simp only [acts,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨e,he⟩ := permutation_of_full w yes.1.1.1
  refine ⟨e,(he u).trans (congrArg line yes.1.1.2),?_,stays he yes.2⟩
  apply eq_of_subset_of_card_le (stays he yes.1.2)
  exact (card_image_of_injective _ (map_injective e.toEmbedding)).ge

def compatible (U : Family) (p : Line) := U.filter (fun L => L≠p ∧ (L ∩ p).card≤1)

theorem table_step {C U B V : List Nat} {p : Nat} {rows : Moves}
    (ok : rows.all (acts C U p)=true)
    (domain : compatible (decoded U) (line p) ⊆ decoded B)
    (rest : decoded U \ decoded (rows.map Prod.fst) ⊆ decoded V)
    (accept : Sol 4 (insert (line p) (decoded C)) (decoded B))
    (next : Sol 5 (decoded C) (decoded V)) : Sol 5 (decoded C) (decoded U) := by
  apply step (O:=decoded (rows.map Prod.fst)) (p:=line p) (moves_of_rows ok) _ accept
  · intro D size sub
    exact next D size (sub.trans rest)
  · intro X h ne bound
    exact domain (mem_filter.mpr ⟨h,ne,bound⟩)
end EFL13M33Three.TenPivot
