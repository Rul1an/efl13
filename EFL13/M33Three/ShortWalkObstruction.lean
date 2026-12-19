module
public import EFL13.M33Three.ShortWalkSupport
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset EFLF3
variable {Q S : Family}

theorem obstruction (lin : Linear Q) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12) (bad : ¬ Six (tri Q)) :
    count Q 3 = 11 ∧ ∀ p, 2 ≤ degree Q p := by
  obtain ⟨S,sub,non,full⟩ := core top bad
  let F : Line := S.biUnion id
  have ts : tri S = S := filter_eq_self.mpr fun T ht => (mem_filter.mp (sub ht)).2
  have ls : Linear S := fun T ht U hu => lin T (mem_filter.mp (sub ht)).1 U (mem_filter.mp (sub hu)).1
  have deg (p) (hp : p ∈ F) : degree S p = 3 := by
    change d (tri S) p = 3
    rw [ts]
    exact full p hp
  have inner (T) (ht : T ∈ S) : T ⊆ F := fun _ hz => mem_biUnion.mpr ⟨T,ht,hz⟩
  have same : F.card = S.card := by
    have h := incidence S F
    have val (T) (ht : T ∈ S) : (F ∩ T).card = 3 := by
      rw [inter_eq_right.mpr (inner T ht),(mem_filter.mp (sub ht)).2]
    rw [ts,sum_congr rfl deg,sum_congr rfl val,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
    omega
  have lock (p) (hp : p ∈ F) : atPt S p = atPt (tri Q) p :=
    eq_of_subset_of_card_le (filter_subset_filter _ sub) ((top p).trans (full p hp).ge)
  have dp (p) (hp : p ∈ F) : degree Q p = 3 := by
    change (atPt (tri Q) p).card = 3
    rw [← lock p hp]
    exact full p hp
  have outer (T) (ht : T ∈ tri Q) (ns : T ∉ S) : T ⊆ Fᶜ := by
    intro p pt
    apply mem_compl.mpr
    intro fp
    have m : T ∈ atPt S p := by rw [lock p fp]; exact mem_filter.mpr ⟨ht,pt⟩
    exact ns (mem_filter.mp m).1
  obtain ⟨T,st⟩ := non
  obtain ⟨p,pt⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp (sub st)).2]; decide)
  have ge : 7 ≤ F.card := by
    have incl : support S p ⊆ F := by
      intro z hz
      obtain ⟨U,hu,zu⟩ := mem_biUnion.mp hz
      exact inner U (ts ▸ (mem_filter.mp hu).1) zu
    have h := card_le_card incl
    have e := deg p (inner T st pt)
    rw [support_size ls p (by omega),e] at h
    exact h
  have n : F.card = 7 := by
    by_contra ne
    have n : (tri Q).card ≤ 12 := hi
    have hl := card_le_card sub
    have hS : 8 ≤ count S 3 ∧ count S 3 ≤ 13 := by
      change 8 ≤ (tri S).card ∧ (tri S).card ≤ 13
      rw [ts]; omega
    obtain ⟨a,ok⟩ := Support.six ls hS (fun U hu x hx => deg x (inner U (ts ▸ hu) hx))
    rw [ts] at ok
    have small : Degenerate 5 (tri Q \ S) := by
      intro B sb bn
      obtain ⟨U,hu⟩ := bn
      refine ⟨U,hu,(card_le_card ((show nbrs B U ⊆ B from filter_subset _ _).trans sb)).trans ?_⟩
      rw [card_sdiff_of_subset sub]; omega
    obtain ⟨b,hb⟩ := colour_of_degenerate small
    apply bad
    refine ⟨fun U => if U ∈ S then a U else b U,?_⟩
    intro X xt Y yt xy hit
    obtain ⟨z,zh⟩ := hit
    obtain ⟨zx,zy⟩ := mem_inter.mp zh
    dsimp only
    split <;> split
    · rename_i h j; exact ok X h Y j xy ⟨z,zh⟩
    · rename_i h j; exact (mem_compl.mp (outer Y yt j zy) (inner X h zx)).elim
    · rename_i h j; exact (mem_compl.mp (outer X xt h zx) (inner Y j zy)).elim
    rename_i h j
    exact hb X (mem_sdiff.mpr ⟨xt,h⟩) Y (mem_sdiff.mpr ⟨yt,j⟩) xy ⟨z,zh⟩
  have outside (x) (hx : x ∈ Fᶜ) : degree Q x ≤ 2 := by
    by_cases zero : degree Q x = 0
    · omega
    have incl : support Q x ⊆ Fᶜ := by
      intro y hy
      obtain ⟨U,hu,yu⟩ := mem_biUnion.mp hy
      obtain ⟨ut,xu⟩ := mem_filter.mp hu
      exact outer U ut (fun u => mem_compl.mp hx (inner U u xu)) yu
    have cnt := card_le_card incl
    rw [support_size lin x (by omega),card_compl,Fintype.card_fin,n] at cnt
    omega
  have total : ∑ p : P, degree Q p = count Q 3 * 3 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three,sum_const,smul_eq_mul]
    rfl
  have total' := sum_add_sum_compl F (degree Q)
  rw [total,sum_congr rfl dp,sum_const,smul_eq_mul,n] at total'
  have out := sum_le_sum outside
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,n] at out
  refine ⟨by omega,?_⟩
  intro x
  by_cases h : x ∈ F
  · rw [dp x h]; decide
  have xx := mem_compl.mpr h
  have le := sum_le_sum (s:=Fᶜ.erase x) (fun y hy => outside y (mem_erase.mp hy).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem xx,card_compl,Fintype.card_fin,n] at le
  rw [← add_sum_erase _ _ xx] at total'
  omega

theorem six_or_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (top : ∀ p, degree Q p ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12) :
    Colorable Q ∨ (Six (tri Q) ∧ ∃ x, degree Q x ≤ 1) := by
  by_cases low : ∀ x, 2 ≤ degree Q x
  · exact .inl (subcubic lin sz cap low top lo)
  right
  refine ⟨Classical.byContradiction (fun bad => low (obstruction lin top lo hi bad).2),?_⟩
  push Not at low
  obtain ⟨x,h⟩ := low
  exact ⟨x,by omega⟩
end EFL13M33Three.Outside.Regular.Walk
