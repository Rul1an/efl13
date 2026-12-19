module
public import EFL13.M33Three.ReciprocalSelect
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Seven
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def Clean (r : Arms Q) (todo : List I) (u : List ℕ) :=
  ∀ i ∈ todo, ∀ e ∈ u, ¬EdgeAt r i e

theorem prepend {r : Arms Q} {i : I} {is : List I} {u : List ℕ} {t : Duo}
    (lin : EFL13Geometry.Linear Q) (m : Marked r i t)
    (fresh : i ∉ is) (clean : Clean r (i::is) u) : Clean r is (push t u) := by
  intro j hj e he edgeAt
  have ne : i ≠ j := by rintro rfl;exact fresh hj
  simp only [push,List.mem_cons] at he
  rcases he with rfl|rfl|h
  · exact ne (unique_edge lin (marked_edges m).1 edgeAt)
  · exact ne (unique_edge lin (marked_edges m).2 edgeAt)
  · exact clean j (by simp [hj]) e h edgeAt

theorem safe {r : Arms Q} {i : I} {is : List I} {u : List ℕ} {t : Duo}
    (m : Marked r i t) (clean : Clean r (i::is) u) : free u t = true := by
  have no := clean i (by simp)
  have x : t.1 ∉ u := fun h => no _ h (marked_edges m).1
  have y : t.2 ∉ u := fun h => no _ h (marked_edges m).2
  simp [free,x,y]

theorem grow_covers (lin : EFL13Geometry.Linear Q) (r : Arms Q) (σ : Fin 13 ↪ Fin 13)
    (f : I → Duo) (rows : ∀ i, Marked r i (f i) ∧ f i ∈ choices i)
    (masks : ∀ i, ∀ x ∈ three i (f i), x ∈ Raw Q σ)
    (todo : List I) (u a : List ℕ) (nd : todo.Nodup) (clean : Clean r todo u)
    (acc : ∀ x ∈ a, x ∈ Raw Q σ) :
    ∃ t ∈ grow todo u a, ∀ x ∈ t, x ∈ Raw Q σ := by
  induction todo generalizing u a with
  | nil => exact ⟨a,by simp [grow],acc⟩
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨mark,choice⟩ := rows i
    have ok := prepend lin mark fresh clean
    obtain ⟨t,mt,sub⟩ := ih _ (three i (f i) ++ a) rest ok (by
      intro x hx
      exact (List.mem_append.mp hx).elim (masks i x) (acc x))
    exact ⟨t,List.mem_flatMap.mpr ⟨f i,List.mem_filter.mpr ⟨choice,safe mark clean⟩,mt⟩,sub⟩

theorem coverage (lin : EFL13Geometry.Linear Q) (r : Arms Q)
    (f : I → Duo) (first : f 0 = start) (rows : ∀ i, Marked r i (f i) ∧ f i ∈ choices i) :
    ∃ σ : Fin 13 ↪ Fin 13, ∃ d ∈ seconds, ∃ t ∈ layer d, ∀ x ∈ t, x ∈ Raw Q σ := by
  obtain ⟨σ,arm,hold⟩ := addressed r
  have masks (i) : ∀ x ∈ three i (f i), x ∈ Raw Q σ := by
    have go (e) (m : EdgeAt r i e) : wing i + e ∈ Raw Q σ := by
      obtain ⟨a,b,ne,h,rfl⟩ := m
      exact hold i a b ne h
    obtain ⟨one,two⟩ := marked_edges (rows i).1
    intro x hx
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact arm i
    · exact go _ one
    · exact go _ two
  have init : Clean r [0,1,2,3,4,5] [] := by intro i hi e he; simp at he
  have c := prepend lin (rows 0).1 (by decide : (0:I) ∉ [1,2,3,4,5]) init
  have d := prepend lin (rows 1).1 (by decide : (1:I) ∉ [2,3,4,5]) c
  refine ⟨σ,f 1,?_,?_⟩
  · unfold seconds
    rw [← first]
    exact List.mem_filter.mpr ⟨(rows 1).2,safe (rows 1).1 c⟩
  unfold layer
  rw [← first]
  apply grow_covers lin r σ f rows masks _ _ _ (by decide) d
  intro x hx
  exact (List.mem_append.mp hx).elim (masks 1 x) (masks 0 x)
end EFL13M33Three.Outside.SmallBook.Seven
