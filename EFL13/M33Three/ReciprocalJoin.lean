module
public import EFL13.M33Three.NineFrame
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open Outside Outside.Regular
set_option maxHeartbeats 2400000
theorem avoid8 (B C : Family) (g : Line → Fin 13) (limit : B.card + C.card ≤ 8) :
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

theorem spill8 (H : Family) (a b c : Fin 13) (T : Line) (ht : T = {a,b,c})
    (absent : T ∉ H) (cap : ∀ L ∈ H, L.card ≤ 3)
    (limit : (through H b).card + (through H c).card ≤ 8)
    (g : Line → Fin 13) (low : ∀ L ∈ H, (g L).val < 9) (proper : Proper H g) :
    ∃ D : Line, D.card ≤ 2 ∧ ∃ f : Line → Fin 13, Proper (insert T H) f ∧
      ∀ L ∈ insert T H, (f L).val < 9 ∨ (f L = 12 ∧ L ⊆ insert a D ∧ b ∉ L ∧ c ∉ L) := by
  classical
  obtain ⟨k,small,free⟩ := avoid8 _ _ g limit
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
structure WideFrame (Q H : Family) (E : Finset Cell) (a b c : Fin 13) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  absent : ({a,b,c} : Line) ∉ H
  cap : ∀ L ∈ H, L.card ≤ 3
  alt : (through H b).card + (through H c).card ≤ 8 ∨ ∀ i, degL E i ≤ 3
  left : ∀ i, degL E i ≤ 4
  high : ∀ i, degL E i = 4 → i = b ∨ i = c
  right : ∀ x, degR E x ≤ 3
  side : ∀ e ∈ E, e.1 ∈ ({a,b,c} : Line) ∧ e.2 ∉ ({a,b,c} : Line)
  cover : ∀ L ∈ Q, L ∉ insert ({a,b,c} : Line) H → ∃ e ∈ E, pair e = L

theorem joinWide {Q H : Family} {E : Finset Cell} {a b c : Fin 13} (h : WideFrame Q H E a b c)
    (g : Line → Fin 13) (low : ∀ L ∈ H, (g L).val < 9) (proper : Proper H g) :
    Colorable Q := by
  classical
  let T : Line := {a,b,c}
  let G := insert T H
  have palette : ∃ (f : Line → Fin 13) (k : Cell → Fin 13), Proper G f ∧
      (∀ e ∈ E, ∀ t ∈ E, e ≠ t → (e.1 = t.1 ∨ e.2 = t.2) → k e ≠ k t) ∧
      ∀ L ∈ G, ∀ e ∈ E, (L ∩ pair e).Nonempty → f L ≠ k e := by
    rcases h.alt with bound|short
    · obtain ⟨D,hd,f,pf,lowF⟩ := spill8 H a b c T rfl h.absent h.cap bound g low proper
      obtain ⟨k,high,free,pk⟩ := reserve E h.ab h.ac h.bc D hd h.left h.high h.right
      refine ⟨f,k,pf,pk,?_⟩
      intro L hl e he meet eq
      have := high e he
      rcases lowF L hl with small | ⟨v,sub,nb,nc⟩
      · omega
      obtain ⟨ne,clear⟩ := free e he (eq.symm.trans v)
      obtain ⟨i,hi⟩ := meet
      obtain ⟨il,ie⟩ := mem_inter.mp hi
      have side := h.side e he
      simp only [pair,mem_insert,mem_singleton] at ie side
      have ai := mem_insert.mp (sub il)
      grind
    let S : Finset (Fin 13) := {9,10,11}
    have size : S.card = 3 := by decide
    obtain ⟨k,good,pk⟩ := list_edge_colouring E (fun _ => S) (by
      intro e _
      rw [size]
      exact max_le (short _) (h.right _))
    let f (L : Line) := if L = T then (12 : Fin 13) else g L
    have old (L) (hl : L ∈ H) : f L = g L :=
      ite_eq_right (show L ≠ T from fun e => h.absent (show T ∈ H from e ▸ hl))
    have top (L) (hl : L ∈ G) : (f L).val < 9 ∨ f L = 12 := by
      rcases mem_insert.mp hl with rfl|u
      · exact Or.inr (ite_eq_left rfl)
      rw [old L u]
      exact Or.inl (low L u)
    refine ⟨f,k,?_,pk,?_⟩
    · intro L hl M hm ne hit
      by_cases l : L = T
      · subst L
        have m := (mem_insert.mp hm).resolve_left ne.symm
        rw [old M m,show f T = 12 from ite_eq_left rfl]
        have := low M m
        omega
      have u := (mem_insert.mp hl).resolve_left l
      rw [old L u]
      by_cases m : M = T
      · rw [m,show f T = 12 from ite_eq_left rfl]
        have := low L u
        omega
      have v := (mem_insert.mp hm).resolve_left m
      rw [old M v]
      exact proper L u M v ne hit
    intro L hl e he _
    have mem := good e he
    simp only [S,mem_insert,mem_singleton] at mem
    have := top L hl
    omega
  obtain ⟨f,k,pf,pk,mixed⟩ := palette
  have localPair (e) (he : e ∈ E) (t) (ht : t ∈ E) (meet : (pair e ∩ pair t).Nonempty) :
      e.1 = t.1 ∨ e.2 = t.2 := by
    obtain ⟨i,hi⟩ := meet
    have left := h.side e he
    have right := h.side t ht
    simp only [pair,mem_inter,mem_insert,mem_singleton] at hi
    grind
  let cell (L : ↥Q) (no : L.val ∉ G) := (h.cover L.val L.property no).choose
  have valid (L : ↥Q) (no : L.val ∉ G) : cell L no ∈ E ∧ pair (cell L no) = L.val :=
    (h.cover L.val L.property no).choose_spec
  let colour (L : ↥Q) := if hn : L.val ∈ G then f L.val else k (cell L hn)
  refine ⟨colour,?_⟩
  intro L M ne meet
  obtain ⟨i,il,im⟩ := meet
  have cross : (L.val ∩ M.val).Nonempty := ⟨i,mem_inter.mpr ⟨il,im⟩⟩
  unfold colour
  split <;> split
  · next l m => exact pf _ l _ m (fun eq => ne (Subtype.ext eq)) cross
  · next l m =>
    exact mixed _ l _ (valid M m).1 (by rwa [(valid M m).2])
  · next l m =>
    exact (mixed _ m _ (valid L l).1 (by rwa [(valid L l).2,inter_comm])).symm
  next l m =>
    obtain ⟨hl,el⟩ := valid L l
    obtain ⟨hm,em⟩ := valid M m
    apply pk _ hl _ hm
    · intro same
      exact ne (Subtype.ext (el.symm.trans ((congrArg pair same).trans em)))
    exact localPair _ hl _ hm (by rwa [el,em])

end EFL13M33Three.NineSplit
