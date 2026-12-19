module
public import EFL13.Rank5Local.StarDegrees
@[expose] public section

namespace EFLSupplyRecolor
open Finset LL EFLSupplyStar
abbrev Proper (H : Finset Line) (cy : Line → Fin 6) :=
  ∀ M ∈ H, ∀ N ∈ H, M ≠ N → ¬ Disjoint M N → cy M ≠ cy N

private theorem pool_iff {H : Finset Line} {a x : P} {cy : Line → Fin 6} {c : Fin 6} :
    c ∈ pool H cy a x ↔ ∀ M ∈ H, a ∈ M ∨ x ∈ M → cy M ≠ c := by
  simp [pool, hits]

/-- Every local line meets the candidate set and omits at least one candidate.
A globally unused colour permits one recolouring when two distinct free colours
cannot immediately be assigned to two different points. -/
theorem two_free (H : Finset Line) (Y : Finset P) (a : P) (cy : Line → Fin 6)
    (proper : Proper H cy) (two : 1 < Y.card)
    (unused : ∀ M ∈ H, a ∉ M)
    (degree : ∀ y ∈ Y, (hits H a y).card ≤ 5)
    (crossing : ∀ M ∈ H, (∃ x ∈ Y, x ∈ M) ∧ (∃ y ∈ Y, y ∉ M)) :
    ∃ cy' : Line → Fin 6, Proper H cy' ∧
      ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧
      ∃ c ∈ pool H cy' a x, ∃ d ∈ pool H cy' a y, c ≠ d := by
  classical
  by_cases empty : H = ∅
  · subst H
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp two
    exact ⟨cy,proper,x,hx,y,hy,xy,0,by simp [pool,hits],1,by simp [pool,hits],by decide⟩
  have avail (x : P) (hx : x ∈ Y) : (pool H cy a x).Nonempty := by
    apply card_pos.mp
    have low := lower H cy a x
    have bound := degree x hx
    omega
  obtain ⟨z,hz,_,_,_⟩ := one_lt_card.mp two
  obtain ⟨c,hc⟩ := avail z hz
  by_cases used : ∃ M ∈ H, cy M = c
  · obtain ⟨M,hm,hcol⟩ := used
    obtain ⟨x,hx,hit⟩ := (crossing M hm).1
    obtain ⟨d,hd⟩ := avail x hx
    have dx := (pool_iff.mp hd) M hm (Or.inr hit)
    have zx : z ≠ x := by rintro rfl; exact (pool_iff.mp hc M hm (Or.inr hit)) hcol
    exact ⟨cy,proper,z,hz,x,hx,zx,c,hc,d,hd,by simpa [hcol] using dx⟩
  · obtain ⟨M,hm⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨⟨x,hx,hit⟩,⟨y,hy,miss⟩⟩ := crossing M hm
    let cy' (N : Line) := if N = M then c else cy N
    have fresh (N : Line) (hn : N ∈ H) : cy N ≠ c := fun eq => used ⟨N,hn,eq⟩
    have newproper : Proper H cy' := by
      intro N hn O ho ne meet
      by_cases nm : N = M <;> by_cases om : O = M
      · exact (ne (nm.trans om.symm)).elim
      · simpa [cy',nm,om] using (fresh O ho).symm
      · simpa [cy',nm,om] using fresh N hn
      · simpa [cy',nm,om] using proper N hn O ho ne meet
    have fx : cy M ∈ pool H cy' a x := by
      apply pool_iff.mpr
      intro N hn h
      by_cases nm : N = M
      · simpa [cy',nm] using (fresh M hm).symm
      · have xn : x ∈ N := h.resolve_left (unused N hn)
        have meet : ¬ Disjoint N M := fun dj => Finset.disjoint_left.mp dj xn hit
        simpa [cy',nm] using proper N hn M hm nm meet
    have fy : c ∈ pool H cy' a y := by
      apply pool_iff.mpr
      intro N hn h
      have nm : N ≠ M := by rintro rfl; exact miss (h.resolve_left (unused N hn))
      simpa [cy',nm] using fresh N hn
    exact ⟨cy',newproper,x,hx,y,hy,fun eq => miss (eq ▸ hit),cy M,fx,c,fy,fresh M hm⟩

/-- A two-edge matching suffices for every optional-set Hall cut of size two. -/
theorem cuts_of_pair (Y : Finset P) (pool : P → Finset (Fin 6)) {x y : P}
    (hx : x ∈ Y) (hy : y ∈ Y) (xy : x ≠ y) {c d : Fin 6}
    (hc : c ∈ pool x) (hd : d ∈ pool y) (cd : c ≠ d) :
    ∀ t ⊆ Y, t.card ≤ (t.biUnion pool).card + (if t ⊆ ∅ then 0 else Y.card - 2) := by
  intro t ht
  classical
  by_cases empty : t = ∅
  · simp [empty]
  rw [ite_eq_right (fun h => empty (subset_empty.mp h))]
  have size := card_le_card ht
  have rest := card_sdiff_of_subset ht
  have cc (h : x ∈ t) : c ∈ t.biUnion pool := mem_biUnion.mpr ⟨x,h,hc⟩
  have dd (h : y ∈ t) : d ∈ t.biUnion pool := mem_biUnion.mpr ⟨y,h,hd⟩
  by_cases xx : x ∈ t <;> by_cases yy : y ∈ t
  · have := one_lt_card.mpr ⟨c,cc xx,d,dd yy,cd⟩
    omega
  · have := card_pos.mpr ⟨c,cc xx⟩
    have := (card_pos (s := Y \ t)).mpr ⟨y,mem_sdiff.mpr ⟨hy,yy⟩⟩
    omega
  · have := card_pos.mpr ⟨d,dd yy⟩
    have := (card_pos (s := Y \ t)).mpr ⟨x,mem_sdiff.mpr ⟨hx,xx⟩⟩
    omega
  · have := (one_lt_card (s := Y \ t)).mpr
      ⟨x,mem_sdiff.mpr ⟨hx,xx⟩,y,mem_sdiff.mpr ⟨hy,yy⟩,xy⟩
    omega

theorem two_cuts (H : Finset Line) (Y : Finset P) (a : P) (cy : Line → Fin 6)
    (proper : Proper H cy) (two : 1 < Y.card)
    (unused : ∀ M ∈ H, a ∉ M)
    (degree : ∀ y ∈ Y, (hits H a y).card ≤ 5)
    (crossing : ∀ M ∈ H, (∃ x ∈ Y, x ∈ M) ∧ (∃ y ∈ Y, y ∉ M)) :
    ∃ cy' : Line → Fin 6, Proper H cy' ∧ ∀ t ⊆ Y,
      t.card ≤ (t.biUnion (pool H cy' a)).card + (if t ⊆ ∅ then 0 else Y.card-2) := by
  obtain ⟨cy',ok,x,hx,y,hy,xy,c,hc,d,hd,cd⟩ := two_free H Y a cy proper two unused degree crossing
  exact ⟨cy',ok,cuts_of_pair Y _ hx hy xy hc hd cd⟩

end EFLSupplyRecolor
