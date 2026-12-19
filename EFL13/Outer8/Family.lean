module
public import EFL13.Outer8.Lift
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours
def cross (a : Fin 5) (x : Pt) : LL.Line := {anchor a,outPoint x}
def available (space : List Nat) (key : Nat → Fin 6) (a : Fin 5) (x : Pt) :=
  !space.any (fun m => (key m).val == a.val+1 && m.testBit x.val)

theorem cuts (M : LL.Line) : (cut outPoint M).map outPoint = M \ base := by
  ext z
  constructor
  · intro h
    obtain ⟨x,m,rfl⟩ := mem_map.mp h
    exact mem_sdiff.mpr ⟨(mem_cut ..).mp m,fun b => (partition _).mp b x rfl⟩
  · intro h
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    obtain ⟨x,rfl⟩ : ∃ x, outPoint x = z := by simpa [partition] using n
    exact mem_map.mpr ⟨x,(mem_cut ..).mpr m,rfl⟩

theorem anchor_in : ∀ a, anchor a ∈ base := by decide +kernel
theorem hit_small : ∀ (c : Fin 6) (a : Fin 5), anchor a ∈ small c ↔ c.val = a.val + 1 := by decide +kernel
theorem hit_anchor (m : Nat) (c : Fin 6) (a : Fin 5) : anchor a ∈ lifted m c ↔ c.val = a.val+1 := by
  have bad : anchor a ∉ top m := fun h => disjoint_left.mp (top_out _) h (anchor_in a)
  simp [lifted,bad,hit_small]
theorem hit_ext (m : Nat) (c : Fin 6) (x : Pt) : outPoint x ∈ lifted m c ↔ m.testBit x.val = true := by
  have bad : outPoint x ∉ small c := fun h => (partition _).mp (small_base c h) x rfl
  simp [lifted,bad,top,decode]
theorem cut_cross : ∀ a x, (cut outPoint (cross a x)).card = 1 := by decide +kernel
theorem cross_size : ∀ a x, (cross a x).card = 2 := by decide +kernel
theorem cut_lifted (m : Nat) (c : Fin 6) : cut outPoint (lifted m c) = decode 8 m := by
  ext x
  simp [mem_cut,hit_ext,decode]

def Owner (F : Finset LL.Line) (space : List Nat) (key : Nat → Fin 6) :=
  ∀ m ∈ space, lifted m (key m) ∈ F ∧ ∀ M ∈ F, cut outPoint M = decode 8 m → M = lifted m (key m)

theorem exists_owner {F : Finset LL.Line} (g : LL.Space F) (bf : base ∈ F) {space : List Nat}
    (proj : projected outPoint F = sys space) : ∃ key, Owner F space key := by
  classical
  let key (m : Nat) : Fin 6 := if h : m ∈ space then (lifted_owner g bf proj m h).choose else 0
  refine ⟨key,?_⟩
  intro m hm
  simpa only [key,dite_eq_left hm] using (lifted_owner g bf proj m hm).choose_spec

theorem line_cases {F : Finset LL.Line} (g : LL.Space F) (bf : base ∈ F) {space : List Nat}
    (proj : projected outPoint F = sys space) {key} (owner : Owner F space key) {M : LL.Line} (mf : M ∈ F) :
    M = base ∨ (∃ m ∈ space, M = lifted m (key m)) ∨ ∃ a x, M = cross a x := by
  by_cases b : M = base
  · exact .inl b
  by_cases big : 2 ≤ (cut outPoint M).card
  · have mem : cut outPoint M ∈ sys space := proj ▸ (mem_filter.mpr ⟨mem_image.mpr ⟨M,mf,rfl⟩,big⟩ : cut outPoint M ∈ projected outPoint F)
    obtain ⟨m,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact .inr (.inl ⟨m,h,(owner m h).2 M mf eq.symm⟩)
  · have no : M ∉ LL.Hp F base := by
      intro h;obtain ne | sz := (mem_filter.mp h).2
      · exact b ne
      · rw [← cuts,card_map] at sz;exact big sz
    obtain ⟨a,x,eq,_⟩ := LL.cross_of_not_hp g bf mf no
    have a1 : LL.pick (M ∩ base) ∈ univ.image anchor := by rw [← anchors];exact a
    obtain ⟨i,_,hi⟩ := mem_image.mp a1
    obtain ⟨j,hj⟩ : ∃ j, outPoint j = LL.pick (M \ base) := by simpa [partition] using x
    exact .inr (.inr ⟨i,j,by simpa only [cross,hi,hj] using eq⟩)

theorem cross_iff {F : Finset LL.Line} (g : LL.Space F) (bf : base ∈ F) {space : List Nat}
    (proj : projected outPoint F = sys space) {key} (owner : Owner F space key) (a : Fin 5) (x : Pt) :
    cross a x ∈ F ↔ available space key a x = true := by
  have ne : anchor a ≠ outPoint x := fun e => (partition _).mp (anchor_in a) x e.symm
  have subset (M : LL.Line) (am : anchor a ∈ M) (xm : outPoint x ∈ M) : cross a x ⊆ M :=
    insert_subset am (singleton_subset_iff.mpr xm)
  simp only [available,Bool.not_eq_true',List.any_eq_false,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro real m hm both
    obtain ⟨ac,xc⟩ := both
    have eq := g.eq real (owner m hm).1 ne (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
      ((hit_anchor ..).mpr ac) ((hit_ext ..).mpr xc)
    have two := (mem_filter.mp (proj ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩) : decode 8 m ∈ sys space) : decode 8 m ∈ projected outPoint F)).2
    have wrong := congrArg (fun M => (cut outPoint M).card) eq
    rw [cut_cross,cut_lifted] at wrong
    omega
  · intro free
    obtain ⟨M,m,am,xm⟩ := g.complete _ _ ne
    rcases line_cases g bf proj owner m with rfl | ⟨k,h,rfl⟩ | ⟨b,y,eq⟩
    · exact ((partition _).mp xm x rfl).elim
    · exact (free k h ⟨(hit_anchor ..).mp am,(hit_ext ..).mp xm⟩).elim
    · have mc : M.card = 2 := eq ▸ cross_size b y
      have same := eq_of_subset_of_card_le (subset M am xm) (by rw [cross_size,mc])
      exact same ▸ m
end EFLOuter8
