module
public import EFL13.Outer8.Encode
public import EFL13.Submission76
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFL13Geometry EFLNextDec10
def weight (m : Nat) (c : Fin 6) := (decode 8 m).card + (if c=0 then 0 else 1)
theorem card_small : ∀ c : Fin 6, (small c).card = if c = 0 then 0 else 1 := by decide +kernel
theorem card_lifted (m : Nat) (c : Fin 6) : (lifted m c).card = weight m c := by
  have dis := (top_out (decode 8 m)).mono_right (small_base c)
  rw [lifted,top,card_union_of_disjoint dis,card_map,card_small,weight]
theorem table_large : ∀ row ∈ after36, 0 < row.2.2.2.2 → row.2.2.2.1 ≤ 1 ∧ row.2.2.2.2 = 1 := by decide +kernel
theorem sizes_named : ∀ n ∈ lowSpaces, ∀ m ∈ n.2, 2 ≤ (decode 8 m).card ∧ (decode 8 m).card ≤ 4 := by decide +kernel

structure Limits (space : List Nat) (key : Nat → Fin 6) : Prop where
  size : ∀ m ∈ space, weight m (key m) ≤ 4
  quads : ∀ m ∈ space, ∀ j ∈ space, weight m (key m) = 4 → weight j (key j) = 4 → m = j

theorem limits {n : Nat × List Nat} (hn : n ∈ lowSpaces) (key : Nat → Fin 6)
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
    have lo := (sizes_named n hn m hm).1
    rw [e] at lo;simp at lo
  constructor
  · intro m hm
    have sz := (sizes_named n hn m hm).2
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
    simpa only [mask_decode (n := 8) (bounded n hn m hm),mask_decode (n := 8) (bounded n hn j hj)] using congrArg mask deq

theorem unmarked_large {space : List Nat} {key : Nat → Fin 6} (lim : Limits space key)
    {q : Nat} (hq : q ∈ space) (sz : (decode 8 q).card = 4) :
    ∀ m ∈ space, 3 ≤ (decode 8 m).card → key m = 0 := by
  have no (m) (hm : m ∈ space) (four : 4 ≤ (decode 8 m).card) : key m = 0 := by
    by_contra ne
    have h := lim.size m hm
    simp [weight,ne] at h;omega
  have qz := no q hq sz.ge
  have qw : weight q (key q) = 4 := by simp [weight,qz,sz]
  intro m hm three
  by_contra ne
  have wm := lim.size m hm
  have four : weight m (key m) = 4 := by simp [weight,ne] at wm ⊢;omega
  exact ne ((lim.quads _ hm _ hq four qw) ▸ qz)

theorem no_two {space : List Nat} {key : Nat → Fin 6} (lim : Limits space key)
    {q r : Nat} (hq : q ∈ space) (hr : r ∈ space) (sq : (decode 8 q).card = 4)
    (sr : (decode 8 r).card = 4) (ne : q ≠ r) : False := by
  have clean := unmarked_large lim hq sq
  exact ne (lim.quads q hq r hr (by simp [weight,clean q hq (by omega),sq]) (by simp [weight,clean r hr (by omega),sr]))
end EFLOuter8
