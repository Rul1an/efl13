module
public import EFL13.Outer8.BoxGraph
public import EFL13.AllRankFive
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFL13Geometry EFLNextDec10
theorem all_limits {n : Nat × List Nat} (hn : n ∈ allSpaces) (key : Nat → Fin 6)
    (F : Finset LL.Line) (bf : base ∈ F) (owner : Owner F n.2 key) (pending : PendingAfter36 F) :
    Limits n.2 key := by
  have five : base.card = 5 := by decide +kernel
  have bf5 : base ∈ F.filter (fun L => L.card = 5) := mem_filter.mpr ⟨bf,five⟩
  have has : 0 < count F 5 := card_pos.mpr ⟨base,bf5⟩
  obtain ⟨q1,f1⟩ := table_large _ pending has
  have bu (m) (hm : m ∈ n.2) : lifted m (key m) ≠ base := by
    intro eq
    have e := congrArg (cut outPoint) eq
    rw [cut_lifted,show cut outPoint base = ∅ by decide +kernel] at e
    have lo := (all_size n hn m hm).1
    rw [e] at lo;simp at lo
  constructor
  · intro m hm
    have sz := (all_size n hn m hm).2
    have max : weight m (key m) ≤ 5 := by unfold weight;split <;> omega
    by_contra! h
    have fiveM : lifted m (key m) ∈ F.filter (fun L => L.card = 5) :=
      mem_filter.mpr ⟨(owner m hm).1,by rw [card_lifted];omega⟩
    exact bu m hm (card_le_one.mp (show (F.filter (fun L => L.card = 5)).card ≤ 1 from f1.le) _ fiveM _ bf5)
  · intro m hm j hj wm wj
    have entry (k) (hk : k ∈ n.2) (wr : weight k (key k) = 4) :
        lifted k (key k) ∈ F.filter (fun L => L.card = 4) := mem_filter.mpr ⟨(owner k hk).1,(card_lifted ..).trans wr⟩
    have eq := card_le_one.mp q1 _ (entry m hm wm) _ (entry j hj wj)
    have deq := congrArg (cut outPoint) eq
    simp only [cut_lifted] at deq
    simpa only [mask_decode (n := 8) (all_bound n hn m hm),mask_decode (n := 8) (all_bound n hn j hj)] using congrArg mask deq


theorem all_owner {n : Nat × List Nat} (hn : n ∈ allSpaces) (k : Nat → Digit) (g : LL.Space (keyFamily n.2 k)) :
    Owner (keyFamily n.2 k) n.2 k := by
  intro m hm
  have real := (raw_cases n.2 (all_bound n hn) k _).mpr (.inr (.inl ⟨m,hm,rfl⟩))
  refine ⟨real,fun M mf eq => unique_fibre g mf real (all_size n hn m hm).1 ?_ ?_⟩
  · rw [eq]
  · rw [cut_lifted]


theorem all_one_quad_box {n : Nat × List Nat} (hn : n ∈ allSpaces) {q : Nat}
    (mq : q ∈ n.2) (sz : (decode 8 q).card = 4) (good : CoverNode n.2 n.2 0 []) : CanonicalOK n := by
  intro k valid g pending
  have own := all_owner hn k g
  have lim := all_limits hn k _ (EFLOuter8Keys.base_mem _ _) own pending
  exact good k ⟨unmarked_large lim mq sz,fun m hm j hj => disjoint_digits (all_bound n hn) g own hm hj⟩
    (by simp [Fits]) valid g

theorem all_free_box {n : Nat × List Nat} (hn : n ∈ allSpaces) (existsBlock : ∃ m, m ∈ options n.2)
    (good : ∀ except ∈ options n.2, EFLFreeBox.CoverNode except n.2 n.2 0 []) : CanonicalOK n := by
  intro k valid g pending
  have own := all_owner hn k g
  have lim := all_limits hn k _ (EFLOuter8Keys.base_mem _ _) own pending
  have four (m) (hm : m ∈ n.2) (large : 3 ≤ (decode 8 m).card) (ne : k m ≠ 0) : weight m (k m) = 4 := by
    have le := lim.size m hm
    simp [weight,ne] at le ⊢
    omega
  have choose : ∃ except ∈ options n.2, ∀ m ∈ n.2, m ≠ except → 3 ≤ (decode 8 m).card → k m = 0 := by
    by_cases some : ∃ m ∈ n.2, 3 ≤ (decode 8 m).card ∧ k m ≠ 0
    · obtain ⟨e,he,big,ne⟩ := some
      refine ⟨e,List.mem_filter.mpr ⟨he,by simpa using big⟩,?_⟩
      intro m hm diff large
      by_contra nz
      exact diff (lim.quads _ hm _ he (four m hm large nz) (four e he big ne))
    · obtain ⟨e,he⟩ := existsBlock
      exact ⟨e,he,fun m hm _ large => by by_contra ne;exact some ⟨m,hm,large,ne⟩⟩
  obtain ⟨e,he,fix⟩ := choose
  exact good e he k ⟨fix,fun m hm j hj => disjoint_digits (all_bound n hn) g own hm hj⟩ (by simp [Fits]) valid g
end EFLOuter8
