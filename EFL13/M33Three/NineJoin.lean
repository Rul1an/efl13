module
public import EFL13.M33Three.NineSpill
@[expose] public section
namespace EFL13M33Three.NineSplit
open EFL13Geometry EFL13Completion Finset BKW
def pair (e : Cell) : Line := {e.1,e.2}

structure Frame (Q H : Family) (E : Finset Cell) (a b c : Fin 13) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  absent : ({a,b,c} : Line) ∉ H
  cap : ∀ L ∈ H, L.card ≤ 3
  nb : (through H b).card ≤ 3
  nc : (through H c).card ≤ 3
  left : ∀ i, degL E i ≤ 4
  high : ∀ i, degL E i = 4 → i = b ∨ i = c
  right : ∀ x, degR E x ≤ 3
  side : ∀ e ∈ E, e.1 ∈ ({a,b,c} : Line) ∧ e.2 ∉ ({a,b,c} : Line)
  cover : ∀ L ∈ Q, L ∉ insert ({a,b,c} : Line) H → ∃ e ∈ E, pair e = L

theorem join {Q H : Family} {E : Finset Cell} {a b c : Fin 13} (h : Frame Q H E a b c)
    (g : Line → Fin 13) (low : ∀ L ∈ H, (g L).val < 9) (proper : Proper H g) :
    Colorable Q := by
  classical
  let T : Line := {a,b,c}
  let G := insert T H
  obtain ⟨D,hd,f,pf,lowF⟩ := spill H a b c T rfl h.absent h.cap h.nb h.nc g low proper
  obtain ⟨k,high,free,pk⟩ := reserve E h.ab h.ac h.bc D hd h.left h.high h.right
  have mixed (L) (hl : L ∈ G) (e) (he : e ∈ E) (meet : (L ∩ pair e).Nonempty) : f L ≠ k e := by
    intro eq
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

theorem common {ι : Type} [DecidableEq ι] (S A B : Finset ι) (a : A ⊆ S) (b : B ⊆ S)
    (na : S.card < 2 * A.card) (nb : S.card < 2 * B.card) : ∃ i ∈ A, i ∈ B := by
  have le := card_le_card (union_subset a b)
  have := card_union_add_card_inter A B
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
end EFL13M33Three.NineSplit
