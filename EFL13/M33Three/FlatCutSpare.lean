module
public import EFL13.M33Three.FlatCutSeed
public import EFL13.M33Three.FanForest
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}
variable {R S : Family}

theorem spare7 (pair : Pairs R) (size : T.card = 3) (out : x ∉ T)
    (room : ∀ p, (atPt R p).card ≤ 6 + (if p = x then 1 else 0))
    (inside : ∀ p ∈ T, (atPt R p).card ≤ 5) :
    ∃ M, T ∈ M ∧ One M ∧ Six (R \ M) := by
  by_cases many : 4 ≤ (atPt R x).card
  · obtain ⟨M,ms,tm,one,⟨E,em,xe,ee⟩,meet⟩ := seeded pair size out many
    have sub (p) : atPt (R \ M) p ⊆ atPt R p := filter_subset_filter _ sdiff_subset
    have smaller (p) (L) (hl : L ∈ R) (pl : p ∈ L) (lm : L ∈ M) :
        (atPt (R \ M) p).card < (atPt R p).card :=
      card_lt_card ⟨sub p,fun rev => (mem_sdiff.mp (mem_filter.mp
        (rev (mem_filter.mpr ⟨hl,pl⟩))).1).2 lm⟩
    have bound (p) : (atPt (R \ M) p).card ≤ 6 := by
      have := room p
      by_cases eq : p = x
      · subst p
        rw [ite_eq_left rfl] at this
        have := smaller x E em xe ee
        omega
      rw [ite_eq_right eq] at this
      exact (card_le_card (sub p)).trans this
    have free (p) (ne : p ≠ x) (hp : (atPt (R \ M) p).card = 6) (U) (hu : U ∈ M) : p ∉ U := by
      intro pu
      by_cases ut : U = T
      · have := (card_le_card (sub p)).trans (inside p (ut ▸ pu))
        omega
      have := smaller p U ((mem_insert.mp (ms hu)).resolve_left ut) pu hu
      have r := room p
      rw [ite_eq_right ne] at r
      omega
    have sep (p q) (pq : ({p,q} : Line) ∈ R \ M) (dp : (atPt (R \ M) p).card = 6)
        (dq : (atPt (R \ M) q).card = 6) : p = x ∨ q = x := by
      by_contra! no
      obtain ⟨U,hu,r,hr⟩ := meet _ (mem_sdiff.mp pq).1
      obtain ⟨h,ru⟩ := mem_inter.mp hr
      rw [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact free _ no.1 dp _ hu ru
      exact free _ no.2 dq _ hu ru
    obtain ⟨c,ok⟩ := star_core (C:=Fin 6) (R \ M) (fun L h => pair L (mem_sdiff.mp h).1)
      x (by simpa using bound) (by simpa using sep)
    refine ⟨M,tm,one,c,?_⟩
    rintro X hx Y hy ne ⟨p,hp⟩ e
    exact ne (ok p (mem_filter.mpr ⟨hx,(mem_inter.mp hp).1⟩)
      (mem_filter.mpr ⟨hy,(mem_inter.mp hp).2⟩) e)
  apply Reserve.spare pair _ inside
  intro p
  have r := room p
  by_cases eq : p = x
  · subst p; omega
  rw [ite_eq_right eq] at r
  omega

theorem finish7 (d : Data Q) (ht : T ∈ tri Q) (out : x ∉ T)
    (sizes : ∀ L ∈ Q, L.card = 2 ∨ L.card = 3) (ok : Six S) (kept : (tri Q).erase T ⊆ S)
    (extra : ∀ p, 6 + (if p ∈ T then 1 else 0) ≤
      2 * degree Q p + (atPt (pairs Q ∩ S) p).card + (if p = x then 1 else 0)) : Colorable Q := by
  have room (p) : (atPt (pairs Q \ S) p).card + (atPt (pairs Q ∩ S) p).card ≤
      13 - (2 * degree Q p + 1) := by
    have h := pairs_bound d.lin p (d.pos p)
    have a : atPt (pairs Q \ S) p = atPt (pairs Q) p \ S := by ext; simp [atPt]; tauto
    have b : atPt (pairs Q ∩ S) p = atPt (pairs Q) p ∩ S := by ext; simp [atPt]; tauto
    rwa [a,b,card_sdiff_add_card_inter]
  have first (p) : (atPt (pairs Q \ S) p).card ≤ 6 + (if p = x then 1 else 0) := by
    have := room p
    have := extra p
    omega
  have second (p) (pt : p ∈ T) : (atPt (pairs Q \ S) p).card ≤ 5 := by
    have ne : p ≠ x := by grind
    have := room p
    have h := extra p
    rw [ite_eq_left pt,ite_eq_right ne] at h
    omega
  obtain ⟨M,tm,one,last⟩ := spare7 (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
    (mem_filter.mp ht).2 out first second
  apply merge ok one last
  intro L hl
  by_cases a : L ∈ S
  · exact .inl a
  by_cases m : L ∈ M
  · exact .inr (.inl m)
  have pair : L.card = 2 := (sizes L hl).resolve_right (fun e =>
    a (kept (mem_erase.mpr ⟨fun eq => m (eq.symm ▸ tm),mem_filter.mpr ⟨hl,e⟩⟩)))
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hl,pair⟩,a⟩,m⟩))
end EFL13M33Three.Outside.Regular.FlatCut
