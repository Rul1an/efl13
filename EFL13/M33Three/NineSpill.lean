module
public import EFL13.M33Three.NineReserve
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
def Proper (H : Family) (g : Line → Fin 13) :=
  ∀ L ∈ H, ∀ M ∈ H, L ≠ M → (L ∩ M).Nonempty → g L ≠ g M

def through (H : Family) (x : Fin 13) := H.filter (x ∈ ·)

theorem avoid (B C : Family) (g : Line → Fin 13) (nb : B.card ≤ 3) (nc : C.card ≤ 3) :
    ∃ k : Fin 13, k.val < 9 ∧ ∀ L ∈ B ∪ C, g L ≠ k := by
  let S := (univ : Line).filter (fun x => x.val < 9)
  have size : S.card = 9 := by decide +kernel
  by_contra! h
  have sub : S ⊆ (B ∪ C).image g := by
    intro k hk
    obtain ⟨L,hl,eq⟩ := h k (mem_filter.mp hk).2
    exact mem_image.mpr ⟨L,hl,eq⟩
  have := (card_le_card sub).trans (card_image_le.trans (card_union_le B C))
  omega

theorem spill (H : Family) (a b c : Fin 13) (T : Line) (ht : T = {a,b,c})
    (absent : T ∉ H) (cap : ∀ L ∈ H, L.card ≤ 3)
    (nb : (through H b).card ≤ 3) (nc : (through H c).card ≤ 3)
    (g : Line → Fin 13) (low : ∀ L ∈ H, (g L).val < 9) (proper : Proper H g) :
    ∃ D : Line, D.card ≤ 2 ∧ ∃ f : Line → Fin 13, Proper (insert T H) f ∧
      ∀ L ∈ insert T H, (f L).val < 9 ∨ (f L = 12 ∧ L ⊆ insert a D ∧ b ∉ L ∧ c ∉ L) := by
  classical
  obtain ⟨k,small,free⟩ := avoid _ _ g nb nc
  let change (L : Line) := a ∈ L ∧ g L = k
  have unique (L) (hl : L ∈ H) (M) (hm : M ∈ H) (x : change L) (y : change M) : L = M := by
    by_contra ne
    exact proper L hl M hm ne ⟨a,mem_inter.mpr ⟨x.1,y.1⟩⟩ (x.2.trans y.2.symm)
  obtain ⟨D,hd,cover⟩ : ∃ D : Line, D.card ≤ 2 ∧ ∀ L ∈ H, change L → L ⊆ insert a D := by
    by_cases some : ∃ L ∈ H, change L
    · obtain ⟨L,hl,yes⟩ := some
      refine ⟨L.erase a,?_,?_⟩
      · rw [card_erase_of_mem yes.1]; have := cap _ hl; omega
      intro M hm ok
      rw [unique M hm L hl ok yes,insert_erase yes.1]
    exact ⟨∅,by simp,fun L hl t => (some ⟨L,hl,t⟩).elim⟩
  let f (L : Line) := if L = T then k else if change L then (12 : Fin 13) else g L
  have ft : f T = k := by simp [f]
  have val (L) (hl : L ∈ H) : f L = if change L then 12 else g L := by
    have ne : L ≠ T := fun h => absent (h ▸ hl)
    simp [f,ne]
  have pin (L) (hl : L ∈ H) (eq : g L = k) : b ∉ L ∧ c ∉ L :=
    ⟨fun h => free _ (mem_union_left _ (mem_filter.mpr ⟨hl,h⟩)) eq,
     fun h => free _ (mem_union_right _ (mem_filter.mpr ⟨hl,h⟩)) eq⟩
  have clear (L) (hl : L ∈ H) (meet : (L ∩ T).Nonempty) : f L ≠ f T := by
    rw [val _ hl,ft]
    split
    · omega
    next no =>
      intro eq
      obtain ⟨x,hx⟩ := meet
      obtain ⟨xl,xt⟩ := mem_inter.mp hx
      simp only [ht,mem_insert,mem_singleton] at xt
      have := pin L hl eq
      exact no ⟨by grind,eq⟩
  refine ⟨D,hd,f,?_,?_⟩
  · intro L hl M hm ne meet
    rcases mem_insert.mp hl with rfl|l
    · exact (clear M ((mem_insert.mp hm).resolve_left ne.symm) (by rwa [inter_comm])).symm
    rcases mem_insert.mp hm with rfl|m
    · exact clear _ l meet
    rw [val _ l,val _ m]
    have := low L l
    have := low M m
    split <;> split
    · next x y => exact (ne (unique L l M m x y)).elim
    · omega
    · omega
    exact proper L l M m ne meet
  intro L hl
  rcases mem_insert.mp hl with rfl|l
  · exact Or.inl (ft.symm ▸ small)
  rw [val _ l]
  split
  · next yes => exact Or.inr ⟨rfl,cover _ l yes,pin _ l yes.2⟩
  exact Or.inl (low _ l)
end EFL13M33Three.NineSplit
