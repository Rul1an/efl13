module
public import EFL13.M33Three.ExtraPaletteMany
public import EFL13.M33Three.ExtraPaletteOne
@[expose] public section
namespace EFL13M33Three.ExtraPalette
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- Each bit selects a candidate triple in the common ordered list. -/
structure Strip where
  ids : Nat
  colour : Fin 13
structure PairBook where
  base : List Entry
  strips : List Strip

def combine (ss : List Strip) (allow : Strip → Bool) : Nat :=
  ss.foldr (fun s acc => if allow s then s.ids ||| acc else acc) 0

private theorem combine_mem (ss : List Strip) (allow : Strip → Bool) (j : Nat)
    (h : (combine ss allow).testBit j = true) :
    ∃ s ∈ ss, allow s = true ∧ s.ids.testBit j = true := by
  induction ss with
  | nil => simp [combine] at h
  | cons s ss ih =>
    change (if allow s then s.ids ||| combine ss allow else combine ss allow).testBit j=true at h
    by_cases ok : allow s=true
    · simp [ok,Nat.testBit_or] at h
      rcases h with yes|tail
      · exact ⟨s,List.mem_cons_self,ok,yes⟩
      · obtain ⟨v,hv,a,b⟩ := ih tail
        exact ⟨v,List.mem_cons_of_mem _ hv,a,b⟩
    · simp [ok] at h
      obtain ⟨v,hv,a,b⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,a,b⟩

def bookOK (core xs : List Nat) (b : PairBook) : Bool :=
  batchOK core ⟨b.base,[]⟩ && b.strips.all (fun s => (List.range xs.length).all
    (fun i => !s.ids.testBit i || allowed b.base xs[i]! s.colour))

def partners (b : PairBook) (i : Nat) : Nat :=
  b.strips.foldr (fun s acc => if s.ids.testBit i then
    combine b.strips (fun v => v.colour != s.colour) ||| acc else acc) 0

private theorem partners_mem (b : PairBook) (i j : Nat) (ok : (partners b i).testBit j=true) :
    ∃ l ∈ b.strips, ∃ r ∈ b.strips, l.ids.testBit i=true ∧ r.ids.testBit j=true ∧ r.colour ≠ l.colour := by
  let f (s : Strip) (acc : Nat) := if s.ids.testBit i then
    combine b.strips (fun v => v.colour != s.colour) ||| acc else acc
  have aux (ss : List Strip) (yes : (ss.foldr f 0).testBit j=true) :
      ∃ l ∈ ss, ∃ r ∈ b.strips, l.ids.testBit i=true ∧ r.ids.testBit j=true ∧ r.colour ≠ l.colour := by
    induction ss with
    | nil => simp at yes
    | cons h tail ih =>
      by_cases good : h.ids.testBit i=true
      · simp only [List.foldr_cons,f,good,ite_true,Nat.testBit_or,Bool.or_eq_true] at yes
        rcases yes with now|later
        · obtain ⟨r,hr,diff,bit⟩ := combine_mem _ _ _ now
          exact ⟨h,List.mem_cons_self,r,hr,good,bit,bne_iff_ne.mp diff⟩
        · obtain ⟨l,hl,r,hr,li,rj,d⟩ := ih later
          exact ⟨l,List.mem_cons_of_mem _ hl,r,hr,li,rj,d⟩
      · simp only [List.foldr_cons,f,good] at yes
        obtain ⟨l,hl,r,hr,li,rj,d⟩ := ih yes
        exact ⟨l,List.mem_cons_of_mem _ hl,r,hr,li,rj,d⟩
  exact aux b.strips ok

def bookUnion (words : List Nat) := words.foldr (· ||| ·) 0
private theorem union_mem (words : List Nat) (j : Nat) (h : (bookUnion words).testBit j=true) :
    ∃ w ∈ words, w.testBit j=true := by
  induction words with
  | nil => simp [bookUnion] at h
  | cons w tail ih =>
    change (w ||| bookUnion tail).testBit j=true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with now|later
    · exact ⟨w,List.mem_cons_self,now⟩
    · obtain ⟨v,hv,bit⟩ := ih later
      exact ⟨v,List.mem_cons_of_mem _ hv,bit⟩

def TwoSol (core : List Nat) := ∀ t ∈ potential core, ∀ u ∈ potential core, ∀ {P : Family},
  Linear P → (∀ L ∈ P, 2≤L.card) → decoded core ⊆ P →
  (∀ L ∈ P, 3≤L.card → L ∈ decoded core ∪ {line t,line u}) → Colorable P

theorem solve_pair {core xs : List Nat} (cov : potential core = xs) (books : List PairBook)
    (valid : ∀ b ∈ books, bookOK core xs b=true)
    (all : ∀ i < xs.length, ∀ j < xs.length,
      (bookUnion (books.map (fun b => partners b i))).testBit j=true) : TwoSol core := by
  intro t ht u hu Q lin sz inc long
  rw [cov] at ht hu
  obtain ⟨i,hi,et⟩ := List.getElem_of_mem ht
  obtain ⟨j,hj,eu⟩ := List.getElem_of_mem hu
  obtain ⟨w,hw,bit⟩ := union_mem _ j (all i hi j hj)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  obtain ⟨l,hl,r,hr,li,rj,ne⟩ := partners_mem b i j bit
  obtain ⟨check,strips⟩ := Bool.and_eq_true_iff.mp (valid b hb)
  simp only [batchOK,Bool.and_eq_true,beq_iff_eq] at check
  have sizes : ∀ L ∈ onBook b.base, 2≤L.card := by
    intro L h
    obtain ⟨v,hv,rfl⟩ := row_mem h
    exact of_decide_eq_true (List.all_eq_true.mp check.1.2 v hv)
  have covers : onBook b.base=completion (decoded core) := by
    rw [← MaskCompletion.physical]
    exact congrArg (fun S : Finset Nat => S.image line) check.1.1.2
  have use (s : Strip) (hs : s ∈ b.strips) (k : Nat) (hk : k<xs.length) (bit : s.ids.testBit k=true) :
      allowed b.base xs[k] s.colour = true := by
    have v := List.all_eq_true.mp (List.all_eq_true.mp strips _ hs) _ (List.mem_range.mpr hk)
    simpa [bit,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hk] using v
  let es : List Entry := [(t,l.colour),(u,r.colour)]
  have dom : onBook es={line t,line u} := by simp [es,onBook,decoded]
  refine from_two_books b.base es check.1.1.1 ?_ sizes ?_ lin ?_
  · simp [correct,es,ne,Ne.symm ne]
  · intro v hv
    simp only [es,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact et ▸ use l hl i hi li
    · exact eu ▸ use r hr j hj rj
  · rw [dom,covers]
    exact fun L h e => retained lin sz inc long h e
end EFL13M33Three.ExtraPalette
