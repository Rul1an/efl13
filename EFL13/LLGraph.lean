module
public import EFL13.LLGreedy
@[expose] public section

/-!
# A matching lemma on six points

`saturate`: in a graph on a six-point set `V` (edges are 2-sets in `G`), a set `D` of at most four
vertices, each with at least three neighbours, is saturated by some matching. Proof: take a
matching covering the most points of `D`; an uncovered `d ∈ D` forces the matching to have two
edges carrying all neighbours of `d`, and then one of three explicit exchanges covers all of `D`.
-/

open Finset

namespace LL

def IsMatch (M : Finset Line) : Prop := ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def score (D : Finset P) (M : Finset Line) : ℕ := (D.filter (fun x => ∃ e ∈ M, x ∈ e)).card

theorem disj_pair {a b c d : P} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Line) {c, d} := by
  rw [disjoint_left]
  intro z hz hz'
  simp only [mem_insert, mem_singleton] at hz hz'
  rcases hz with hz | hz <;> rcases hz' with h | h <;> subst hz <;> simp_all

theorem match_two {e f : Line} (h : Disjoint e f) : IsMatch {e, f} := by
  intro x hx y hy ne
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at ne ⊢
  · exact absurd rfl ne
  · exact h
  · exact h.symm
  · exact absurd rfl ne

theorem match_three {e f k : Line} (h1 : Disjoint e f) (h2 : Disjoint e k) (h3 : Disjoint f k) :
    IsMatch {e, f, k} := by
  intro x hx y hy ne
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at ne ⊢ <;>
    first | exact absurd rfl ne | assumption | exact Disjoint.symm ‹_›

theorem saturate (V : Finset P) (hV : V.card = 6) (G : Finset Line)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ V) (D : Finset P) (hD : D ⊆ V) (hD4 : D.card ≤ 4)
    (deg : ∀ d ∈ D, 3 ≤ (V.filter (fun u => ({d, u} : Line) ∈ G)).card) :
    ∃ M ⊆ G, IsMatch M ∧ ∀ d ∈ D, ∃ e ∈ M, d ∈ e := by
  classical
  obtain ⟨M, hMmem, hmax⟩ := (G.powerset.filter IsMatch).exists_max_image (score D)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset G, by simp [IsMatch]⟩⟩
  obtain ⟨hMG, hMm⟩ := mem_filter.1 hMmem
  have hMG : M ⊆ G := mem_powerset.1 hMG
  have hmax' : ∀ M', M' ⊆ G → IsMatch M' → score D M' ≤ score D M :=
    fun M' h1 h2 => hmax M' (mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)
  refine ⟨M, hMG, hMm, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd, hdc⟩ := hcon
  have lt : score D M < D.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _, fun h => ?_⟩
    obtain ⟨e, he, de⟩ := (mem_filter.1 (h hd)).2
    exact hdc e he de
  have full : ∀ M', M' ⊆ G → IsMatch M' → (∀ x ∈ D, ∃ e ∈ M', x ∈ e) → False := by
    intro M' h1 h2 h3
    have := hmax' M' h1 h2
    have : score D M' = D.card := by
      unfold score; rw [filter_true_of_mem h3]
    omega
  have gain : ∀ M', M' ⊆ G → IsMatch M' → (∃ e ∈ M', d ∈ e) →
      (∀ x ∈ D, (∃ e ∈ M, x ∈ e) → ∃ e ∈ M', x ∈ e) → False := by
    intro M' h1 h2 h3 h4
    have := hmax' M' h1 h2
    have sub : insert d (D.filter (fun x => ∃ e ∈ M, x ∈ e)) ⊆
        D.filter (fun x => ∃ e ∈ M', x ∈ e) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨hd, h3⟩
      · obtain ⟨hxD, hxc⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hxD, h4 x hxD hxc⟩
    have nd : d ∉ D.filter (fun x => ∃ e ∈ M, x ∈ e) := fun h => by
      obtain ⟨e, he, de⟩ := (mem_filter.1 h).2; exact hdc e he de
    have := card_le_card sub
    rw [card_insert_of_notMem nd] at this
    unfold score at *
    omega
  have two : ∀ e ∈ M, e.card = 2 := fun e he => (hG e (hMG he)).1
  -- every neighbour of `d` is covered
  have ncov : ∀ u, ({d, u} : Line) ∈ G → ∃ e ∈ M, u ∈ e := by
    intro u hu
    by_contra hun
    push Not at hun
    apply gain (insert {d, u} M) (insert_subset hu hMG) ?_ ⟨{d, u}, mem_insert_self _ _, by simp⟩
      (fun x _ ⟨e, he, xe⟩ => ⟨e, mem_insert_of_mem he, xe⟩)
    have side : ∀ f ∈ M, Disjoint ({d, u} : Line) f := by
      intro f hf
      rw [disjoint_left]; intro y hy yf
      rcases mem_insert.1 hy with hy | hy
      · rw [hy] at yf; exact hdc f hf yf
      · rw [mem_singleton.1 hy] at yf; exact hun f hf yf
    intro e he f hf ne
    rcases mem_insert.1 he with he | he <;> rcases mem_insert.1 hf with hf | hf
    · exact absurd (he.trans hf.symm) ne
    · rw [he]; exact side f hf
    · rw [hf]; exact (side e he).symm
    · exact hMm e he f hf ne
  -- the partner of a neighbour lies in `D`
  have partner : ∀ u, ({d, u} : Line) ∈ G → ∀ e ∈ M, u ∈ e → ∀ w ∈ e, w ≠ u → w ∈ D := by
    intro u hu e he ue w we wu
    by_contra wD
    have ud : u ≠ d := fun h => hdc e he (h ▸ ue)
    have eq : e = {u, w} := (eq_of_subset_of_card_le (by
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact ue
      · rw [mem_singleton.1 hz]; exact we) (by rw [two e he, card_pair wu.symm])).symm
    apply gain (insert {d, u} (M.erase e)) (insert_subset hu ((erase_subset _ _).trans hMG)) ?_
      ⟨{d, u}, mem_insert_self _ _, by simp⟩
    · intro x hx ⟨f, hf, xf⟩
      by_cases fe : f = e
      · rw [fe, eq] at xf
        rcases mem_insert.1 xf with xf | xf
        · exact ⟨{d, u}, mem_insert_self _ _, by rw [xf]; simp⟩
        · rw [mem_singleton.1 xf] at hx; exact absurd hx wD
      · exact ⟨f, mem_insert_of_mem (mem_erase.2 ⟨fe, hf⟩), xf⟩
    · intro f hf k hk ne
      have side : ∀ f ∈ M.erase e, Disjoint ({d, u} : Line) f := by
        intro f hf
        obtain ⟨fe, hf⟩ := mem_erase.1 hf
        rw [disjoint_left]; intro y hy yf
        rcases mem_insert.1 hy with hy | hy
        · rw [hy] at yf; exact hdc f hf yf
        · rw [mem_singleton.1 hy] at yf
          exact disjoint_left.1 (hMm e he f hf (Ne.symm fe)) ue yf
      rcases mem_insert.1 hf with hf | hf <;> rcases mem_insert.1 hk with hk | hk
      · exact absurd (hf.trans hk.symm) ne
      · rw [hf]; exact side k hk
      · rw [hk]; exact (side f hf).symm
      · exact hMm f (mem_of_mem_erase hf) k (mem_of_mem_erase hk) ne
  have notin : ∀ e ∈ M, ∀ y ∈ e, d ≠ y := fun e he y ye h => hdc e he (h ▸ ye)
  have core : ∀ u v x : P, ∀ e1 e2 : Line, e1 ∈ M → e2 ∈ M → u ∈ e1 → v ∈ e1 → u ≠ v →
      x ∈ e2 → x ≠ u → x ≠ v → ({d, u} : Line) ∈ G → ({d, v} : Line) ∈ G →
      ({d, x} : Line) ∈ G → False := by
    intro u v x e1 e2 h1 h2 ue ve uv xe xu xv Nu Nv Nx
    have e1eq : e1 = {u, v} := (eq_of_subset_of_card_le (by
      intro z hz; rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact ue
      · rw [mem_singleton.1 hz]; exact ve) (by rw [two e1 h1, card_pair uv])).symm
    have ne : e1 ≠ e2 := fun h => by
      rw [← h, e1eq] at xe; simp at xe; tauto
    have dis := hMm e1 h1 e2 h2 ne
    obtain ⟨w, we, wx⟩ := exists_mem_ne (s := e2) (by rw [two e2 h2]; omega) x
    have wu : w ≠ u := fun h => disjoint_left.1 dis ue (h ▸ we)
    have wv : w ≠ v := fun h => disjoint_left.1 dis ve (h ▸ we)
    have du := notin e1 h1 u ue
    have dv := notin e1 h1 v ve
    have dx := notin e2 h2 x xe
    have dw := notin e2 h2 w we
    have uD : u ∈ D := partner v Nv e1 h1 ve u ue uv
    have vD : v ∈ D := partner u Nu e1 h1 ue v ve uv.symm
    have wD : w ∈ D := partner x Nx e2 h2 xe w we wx
    have Dsub : ∀ y ∈ D, y = d ∨ y = u ∨ y = v ∨ y = w := by
      intro y hy
      by_contra hn
      push Not at hn
      have sub : ({y, d, u, v, w} : Finset P) ⊆ D := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
      have := card_le_card sub
      rw [card_insert_of_notMem (by simp; tauto), card_insert_of_notMem (by simp; tauto),
        card_insert_of_notMem (by simp; tauto), card_pair (Ne.symm wv)] at this
      omega
    have inG1 : e1 ∈ G := hMG h1
    have covers : ∀ M' : Finset Line, (∃ e ∈ M', d ∈ e) → (∃ e ∈ M', u ∈ e) →
        (∃ e ∈ M', v ∈ e) → (∃ e ∈ M', w ∈ e) → ∀ y ∈ D, ∃ e ∈ M', y ∈ e := by
      intro M' a b c k y hy
      rcases Dsub y hy with rfl | rfl | rfl | rfl <;> assumption
    by_cases Wd : ({d, w} : Line) ∈ G
    · apply full {e1, {d, w}} (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact inG1
        · exact Wd) (match_two (by rw [e1eq]; exact disj_pair du.symm wu.symm dv.symm wv.symm))
      apply covers
      · exact ⟨{d, w}, by simp, by simp⟩
      · exact ⟨e1, by simp, ue⟩
      · exact ⟨e1, by simp, ve⟩
      · exact ⟨{d, w}, by simp, by simp⟩
    by_cases Wu : ({u, w} : Line) ∈ G
    · apply full {{d, v}, {u, w}} (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact Nv
        · exact Wu) (match_two (disj_pair du dw (Ne.symm uv) wv.symm))
      apply covers
      · exact ⟨{d, v}, by simp, by simp⟩
      · exact ⟨{u, w}, by simp, by simp⟩
      · exact ⟨{d, v}, by simp, by simp⟩
      · exact ⟨{u, w}, by simp, by simp⟩
    by_cases Wv : ({v, w} : Line) ∈ G
    · apply full {{d, u}, {v, w}} (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact Nu
        · exact Wv) (match_two (disj_pair dv dw uv wu.symm))
      apply covers
      · exact ⟨{d, u}, by simp, by simp⟩
      · exact ⟨{d, u}, by simp, by simp⟩
      · exact ⟨{v, w}, by simp, by simp⟩
      · exact ⟨{v, w}, by simp, by simp⟩
    have wV : w ∈ V := (hG e2 (hMG h2)).2 we
    have dw' : w ∈ D := wD
    have Nw := deg w dw'
    obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := V.filter (fun y => ({w, y} : Line) ∈ G))
      (by omega) x
    obtain ⟨yV, Wy⟩ := mem_filter.1 hy
    have pc : ∀ z, ({w, z} : Line) = {z, w} := fun z => pair_comm w z
    have yd : y ≠ d := fun h => Wd (by rw [← pc, ← h]; exact Wy)
    have yu : y ≠ u := fun h => Wu (by rw [← pc, ← h]; exact Wy)
    have yv : y ≠ v := fun h => Wv (by rw [← pc, ← h]; exact Wy)
    have wy : w ≠ y := by
      intro h
      have := (hG _ Wy).1
      rw [h, pair_eq_singleton, card_singleton] at this
      omega
    apply full {e1, {d, x}, {w, y}} (by
        intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact inG1
        · exact Nx
        · exact Wy)
      (match_three (by rw [e1eq]; exact disj_pair du.symm xu.symm dv.symm xv.symm)
        (by rw [e1eq]; exact disj_pair wu.symm (Ne.symm yu) wv.symm (Ne.symm yv))
        (disj_pair dw (Ne.symm yd) (Ne.symm wx) (Ne.symm yx)))
    apply covers
    · exact ⟨{d, x}, by simp, by simp⟩
    · exact ⟨e1, by simp, ue⟩
    · exact ⟨e1, by simp, ve⟩
    · exact ⟨{w, y}, by simp, by simp⟩
  have Nd := deg d hd
  obtain ⟨u, v, x, hu, hv, hx, uv, ux, vx⟩ := two_lt_card_iff.1 (show 2 < _ from Nd)
  have Nu := (mem_filter.1 hu).2
  have Nv := (mem_filter.1 hv).2
  have Nx := (mem_filter.1 hx).2
  obtain ⟨eu, hu', ue⟩ := ncov u Nu
  obtain ⟨ev, hv', ve⟩ := ncov v Nv
  obtain ⟨ex, hx', xe⟩ := ncov x Nx
  by_cases a : eu = ev
  · exact core u v x eu ex hu' hx' ue (a ▸ ve) uv xe (Ne.symm ux) (Ne.symm vx) Nu Nv Nx
  by_cases b : eu = ex
  · exact core u x v eu ev hu' hv' ue (b ▸ xe) ux ve (Ne.symm uv) vx Nu Nx Nv
  by_cases c : ev = ex
  · exact core v x u ev eu hv' hu' ve (c ▸ xe) vx ue uv ux Nv Nx Nu
  have d1 := hMm eu hu' ev hv' a
  have d2 := hMm eu hu' ex hx' b
  have d3 := hMm ev hv' ex hx' c
  have sub : eu ∪ ev ∪ ex ⊆ V.erase d := by
    intro y hy
    simp only [mem_union] at hy
    rcases hy with (hy | hy) | hy
    · exact mem_erase.2 ⟨(notin eu hu' y hy).symm, (hG eu (hMG hu')).2 hy⟩
    · exact mem_erase.2 ⟨(notin ev hv' y hy).symm, (hG ev (hMG hv')).2 hy⟩
    · exact mem_erase.2 ⟨(notin ex hx' y hy).symm, (hG ex (hMG hx')).2 hy⟩
  have := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d2, d3⟩), card_union_of_disjoint d1,
    two eu hu', two ev hv', two ex hx', card_erase_of_mem (hD hd), hV] at this
  omega

end LL

