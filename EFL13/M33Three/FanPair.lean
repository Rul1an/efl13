module
public import EFL13.M33Three.FanSwap
@[expose] public section
namespace EFLFan
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]
set_option maxHeartbeats 800000

/-- Deleting and reinserting a whole star gives the degree-plus-one bound. -/
theorem pairs_colour (F : Edges V) (sz : Pairs F)
    (bound : ∀ x, (atPt F x).card < Fintype.card C) [Nonempty C] :
    ∃ c : Finset V → C, Valid F c := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases non : F.Nonempty
    · obtain ⟨L,hl⟩ := non
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by rw [sz L hl]; decide)
      let A := atPt F x
      let B := F \ A
      have proper : B ⊂ F := ⟨sdiff_subset, fun sub =>
        (mem_sdiff.mp (sub hl)).2 (mem_filter.mpr ⟨hl,hx⟩)⟩
      have sub (y) : atPt B y ⊆ atPt F y :=
        fun M hm => mem_filter.mpr ⟨proper.1 (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
      have szB : Pairs B := fun M hm => sz M (proper.1 hm)
      have old := ih B proper szB (fun y => (card_le_card (sub y)).trans_lt (bound y))
      have other (i : A) : ∃ y : V, y ≠ x ∧ i.val = {x,y} := by
        obtain ⟨hF,xt⟩ := mem_filter.mp i.property
        have one : (i.val.erase x).card = 1 := by rw [card_erase_of_mem xt,sz _ hF]
        obtain ⟨y,hy⟩ := card_eq_one.mp one
        have yy : y ∈ i.val.erase x := hy.symm ▸ mem_singleton_self _
        exact ⟨y,(mem_erase.mp yy).1,by rw [← hy,insert_erase xt]⟩
      choose v hv using other
      have inj : Function.Injective v := by
        intro i j h
        exact Subtype.ext (by rw [(hv i).2,(hv j).2,h])
      have deg (i) : (atPt B (v i)).card + 2 ≤ Fintype.card C := by
        have ss : atPt B (v i) ⊂ atPt F (v i) := by
          refine ⟨sub _,fun rev => ?_⟩
          have hm : i.val ∈ atPt F (v i) :=
            mem_filter.mpr ⟨(mem_filter.mp i.property).1,by rw [(hv i).2]; simp⟩
          exact (mem_sdiff.mp (mem_filter.mp (rev hm)).1).2 i.property
        have smaller := card_lt_card ss
        have := bound (v i)
        omega
      have room : Fintype.card ↥A ≤ Fintype.card C := by
        rw [Fintype.card_coe]
        exact (bound x).le
      obtain ⟨c,ok,d,injD,avail⟩ := neighbour_assignment szB v inj room deg old
      let e := fun M => if h : M ∈ A then d ⟨M,h⟩ else c M
      have apart (y) (M N : Finset V) (hm : M ∈ atPt F y) (hn : N ∈ atPt F y)
          (a : M ∈ A) (b : N ∉ A) : e M ≠ e N := by
        let i : A := ⟨M,a⟩
        have nb : N ∈ B := mem_sdiff.mpr ⟨(mem_filter.mp hn).1,b⟩
        have ne : y ≠ x := fun hy => b (by subst y; exact hn)
        have ym : y ∈ i.val := (mem_filter.mp hm).2
        rw [(hv i).2,mem_insert,mem_singleton] at ym
        have yn : v i ∈ N := (ym.resolve_left ne) ▸ (mem_filter.mp hn).2
        intro eq
        simp only [e,dite_eq_left a,dite_eq_right b] at eq
        exact avail i (mem_image.mpr ⟨N,mem_filter.mpr ⟨nb,yn⟩,eq.symm⟩)
      refine ⟨e,?_⟩
      intro y M hm N hn eq
      by_cases a : M ∈ A
      · by_cases b : N ∈ A
        · simp only [e,dite_eq_left a,dite_eq_left b] at eq
          exact congrArg Subtype.val (injD eq)
        · exact (apart y M N hm hn a b eq).elim
      · by_cases b : N ∈ A
        · exact (apart y N M hn hm b a eq.symm).elim
        · simp only [e,dite_eq_right a,dite_eq_right b] at eq
          exact ok y (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hm).1,a⟩,(mem_filter.mp hm).2⟩)
            (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hn).1,b⟩,(mem_filter.mp hn).2⟩) eq
    · refine ⟨fun _ => Classical.arbitrary C,?_⟩
      intro x M hm
      exact (non ⟨M,(mem_filter.mp hm).1⟩).elim
end EFLFan
