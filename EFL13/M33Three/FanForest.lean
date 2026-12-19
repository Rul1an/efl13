module
public import EFL13.M33Three.FanStarAssign
public import EFL13.M33Three.FanPair
@[expose] public section
namespace EFLFan
open Finset
variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]
set_option maxHeartbeats 800000


/-- A rank decreasing toward a root in every component of the maximum-degree subgraph
suffices. Each point has at most one neighbour of no larger rank in that subgraph. -/
theorem forest (F : Edges V) (sz : Pairs F)
    (roomF : ∀ p, (atPt F p).card ≤ Fintype.card C)
    (rank : V → ℕ) (parent : V → V)
    (down : ∀ p q, {p,q} ∈ F → (atPt F p).card = Fintype.card C →
      (atPt F q).card = Fintype.card C → rank q ≤ rank p → q = parent p) [Nonempty C] :
    ∃ c : Finset V → C, Valid F c := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    let W := univ.filter (fun p => (atPt F p).card = Fintype.card C)
    by_cases non : W.Nonempty
    · obtain ⟨x,xtop,best⟩ := exists_max_image W rank non
      have top := (mem_filter.mp xtop).2
      obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt F x).card by rw [top]; exact Fintype.card_pos)
      obtain ⟨inF,hx⟩ := mem_filter.mp hl
      let A := atPt F x
      let B := F \ A
      have proper : B ⊂ F := ⟨sdiff_subset, fun sub =>
        (mem_sdiff.mp (sub inF)).2 (mem_filter.mpr ⟨inF,hx⟩)⟩
      have sub (y) : atPt B y ⊆ atPt F y :=
        fun M hm => mem_filter.mpr ⟨proper.1 (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
      have szB : Pairs B := fun M hm => sz M (proper.1 hm)
      have old : ∃ c : Finset V → C, Valid B c := by
        apply ih B proper szB (fun y => (card_le_card (sub y)).trans (roomF y))
        intro p q hp ep eq le
        have full (r) (e : (atPt B r).card = Fintype.card C) :
            (atPt F r).card = Fintype.card C :=
          le_antisymm (roomF r) (e ▸ card_le_card (sub r))
        exact down p q (proper.1 hp) (full p ep) (full q eq) le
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
      have deg (i) : (atPt B (v i)).card + 2 ≤ Fintype.card C + (if v i = parent x then 1 else 0) := by
        have ss : atPt B (v i) ⊂ atPt F (v i) := by
          refine ⟨sub _,fun rev => ?_⟩
          have hm : i.val ∈ atPt F (v i) :=
            mem_filter.mpr ⟨(mem_filter.mp i.property).1,by rw [(hv i).2]; simp⟩
          exact (mem_sdiff.mp (mem_filter.mp (rev hm)).1).2 i.property
        have smaller := card_lt_card ss
        have pair : ({x,v i} : Finset V) ∈ F := (hv i).2 ▸ (mem_filter.mp i.property).1
        have := roomF (v i)
        by_cases hit : (atPt F (v i)).card = Fintype.card C
        · have e := down x (v i) pair top hit (best _ (mem_filter.mpr ⟨mem_univ _,hit⟩))
          rw [ite_eq_left e]
          omega
        omega
      have room : Fintype.card ↥A ≤ Fintype.card C := by
        rw [Fintype.card_coe]
        exact top.le
      obtain ⟨c,ok,d,injD,avail⟩ := star_assignment szB v inj room (parent x) deg old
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
    · exact pairs_colour F sz (fun p => lt_of_le_of_ne (roomF p) (fun e => non ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩⟩))

theorem star_core (F : Edges V) (sz : Pairs F) (centre : V)
    (roomF : ∀ p, (atPt F p).card ≤ Fintype.card C)
    (sep : ∀ p q, {p,q} ∈ F → (atPt F p).card = Fintype.card C →
      (atPt F q).card = Fintype.card C → p = centre ∨ q = centre) [Nonempty C] :
    ∃ c : Finset V → C, Valid F c := by
  apply forest F sz roomF (fun p => if p = centre then 0 else 1) (fun _ => centre)
  intro p q m hp hq le
  have := sep p q m hp hq
  split_ifs at le <;> grind
end EFLFan
