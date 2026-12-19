module
public import EFL13.M33Three.FiveExtraRow

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset
variable {X U : Finset Point} {G : Board}

def Rows (I : Finset Point) (G : Board) : Prop :=
  ∃ R : Point → Board, (∀ a ∈ I, R a ⊆ G ∧ TripleRow (R a)) ∧
    ∀ a ∈ I, ∀ b ∈ I, ∀ z ∈ R a, z ∈ R b → a = b

theorem lastRows (I : Finset Point) (few : I.card ≤ 2) (three : U.card = 3)
    (wide : ∀ x ∈ U, 2 ≤ (fibre G x).card)
    (thin : ∀ c, ∃ x ∈ U, (x,c) ∉ G) : Rows I G := by
  classical
  let A (x : ↥U) := fibre G x.val
  have off (c) : ∃ x, c ∉ A x := by
    obtain ⟨x,hx,h⟩ := thin c
    exact ⟨⟨x,hx⟩,fun hc => h (mem_filter.mp hc).2⟩
  obtain ⟨f,safe,inj,diff⟩ := twoRows A (by simpa using three)
    (fun z => wide _ z.property) off (show Fintype.card ↥I ≤ 2 by simpa using few)
  let R (a : Point) := if h : a ∈ I then boxes (f ⟨a,h⟩) else ∅
  have rep (a) (ha : a ∈ I) (z) (hz : z ∈ R a) :
      ∃ x : ↥U, (x.val, f ⟨a,ha⟩ x) = z := by simpa [R,ha,boxes] using hz
  refine ⟨R,?_,?_⟩
  · intro a ha
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨x,rfl⟩ := rep _ ha z hz
      exact (mem_filter.mp (safe _ x)).2
    · simp [R,ha,boxes_size,three]
    · intro z hz w hw h
      obtain ⟨x,rfl⟩ := rep _ ha z hz
      obtain ⟨y,rfl⟩ := rep _ ha w hw
      rw [show x = y from Subtype.ext h]
    · intro z hz w hw h
      obtain ⟨x,rfl⟩ := rep _ ha z hz
      obtain ⟨y,rfl⟩ := rep _ ha w hw
      rw [show x = y from inj ⟨a,ha⟩ h]
  · intro a ha b hb z m n
    obtain ⟨x,rfl⟩ := rep _ ha z m
    obtain ⟨y,e⟩ := rep _ hb _ n
    have eq : y=x := Subtype.ext (Prod.mk.inj e).1
    subst y
    exact congrArg Subtype.val (diff x (Prod.mk.inj e).2.symm)

theorem packRows (I : Finset Point) (eight : X.card = 8) (three : U.card = 3)
    (inside : ∀ z ∈ G, z.1 ∈ X) (small : ∀ x ∈ X, (fibre G x).card ≤ 4)
    (wide : ∀ x ∈ U, 2 ≤ (fibre G x).card)
    (thin : ∀ c, ∃ x ∈ U, (x,c) ∉ G)
    (many : 2 < I.card → 3*I.card+8 ≤ G.card) : Rows I G := by
  induction I using Finset.induction_on generalizing G with
  | empty => exact lastRows _ (by simp) three wide thin
  | @insert a I ha ih =>
    by_cases few : (insert a I).card ≤ 2
    · exact lastRows _ few three wide thin
    have le := many (by omega)
    rw [card_insert_of_notMem ha] at le few
    obtain ⟨A,sub,good,keep⟩ := extraRow eight three inside small wide (by omega)
    have sm (x) (hx : x ∈ X) : (fibre (G \ A) x).card ≤ 4 := by
      apply le_trans _ (small x hx)
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp h).2).1⟩
    have off (c) : ∃ x ∈ U, (x,c) ∉ G \ A := by
      obtain ⟨x,hx,h⟩ := thin c
      exact ⟨x,hx,fun h' => h (mem_sdiff.mp h').1⟩
    obtain ⟨R,m,d⟩ := ih (fun z h => inside z (mem_sdiff.mp h).1) sm keep off
      (by rw [card_sdiff_of_subset sub,good.size];omega)
    let T (b : Point) := if b=a then A else R b
    have right (b) (h : b ∈ I) : T b = R b := ite_eq_right (by rintro rfl;contradiction)
    have left : T a = A := ite_eq_left rfl
    refine ⟨T,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|h
      · rw [left]; exact ⟨sub,good⟩
      rw [right b h]
      exact ⟨(m b h).1.trans sdiff_subset,(m b h).2⟩
    · intro b hb c hc z h k
      rcases mem_insert.mp hb with e|h' <;> rcases mem_insert.mp hc with f|k'
      · exact e.trans f.symm
      · rw [e,left] at h
        rw [right c k'] at k
        exact ((mem_sdiff.mp ((m c k').1 k)).2 h).elim
      · rw [f,left] at k
        rw [right b h'] at h
        exact ((mem_sdiff.mp ((m b h').1 h)).2 k).elim
      · rw [right b h'] at h
        rw [right c k'] at k
        exact d b h' c k' z h k

end EFL13M33Three.Vacancy
