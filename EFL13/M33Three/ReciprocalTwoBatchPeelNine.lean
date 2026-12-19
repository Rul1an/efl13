module
public import EFL13.M33Three.FiveExtend13
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry Finset EFLFan
set_option maxHeartbeats 4800000
variable {Q S : Family} {X Y : Line} {x : Fin 13}

theorem peelNine (lin : Linear Q) (low : ∀ p, degree Q p ≤ 4)
    (dx : degree Q x = 3) (px : x ∈ X) (dis : Disjoint X Y)
    (sub : S ⊆ tri Q) (sx : X ∈ S) (sy : Y ∈ S)
    (third : ∃ T ∈ S, T ≠ X ∧ T ≠ Y) :
    ∃ T ∈ S, T ≠ X ∧ T ≠ Y ∧ (touch S T).card < 9 := by
  by_contra! big
  have ts : tri S = S := filter_eq_self.mpr fun T ht => (mem_filter.mp (sub ht)).2
  have ls : Linear S := fun T ht U hu => lin T (mem_filter.mp (sub ht)).1 U (mem_filter.mp (sub hu)).1
  have incl (p) : (tri S).filter (p ∈ ·) ⊆ (tri Q).filter (p ∈ ·) := by
    rw [ts]
    exact filter_subset_filter _ sub
  have full (A) (sa : A ∈ S) (ax : A ≠ X) (ay : A ≠ Y) (p) (pa : p ∈ A) :
      degree Q p = 4 ∧ ∀ B ∈ tri Q, p ∈ B → B ∈ S := by
    have mem : A ∈ tri S := ts.symm ▸ sa
    have ct := (mem_filter.mp mem).2
    have hh := hits_exact ls mem
    change _ + _ = (tri S).card + 2 at hh
    have ins : insert A (touch S A) ⊆ near S A := by
      intro B hb
      rcases mem_insert.mp hb with rfl|b
      · exact near_iff.mpr ⟨mem,card_pos.mp (by rw [inter_self,(mem_filter.mp mem).2]; decide)⟩
      obtain ⟨hB,hit⟩ := mem_filter.mp b
      exact near_iff.mpr ⟨ts.symm ▸ (mem_erase.mp hB).2,hit⟩
    have le := card_le_card ins
    rw [card_insert_of_notMem (by simp [touch]),near,
      card_sdiff_of_subset (show away S A ⊆ tri S from filter_subset _ _)] at le
    have high := big A sa ax ay
    have bd (q) : degree S q ≤ degree Q q := card_le_card (incl q)
    have rest := sum_le_sum (s:=A.erase p) (fun q _ => (bd q).trans (low q))
    rw [sum_const,card_erase_of_mem pa,ct,smul_eq_mul] at rest
    have split := add_sum_erase A (degree S) pa
    have := low p
    have := bd p
    have eq := eq_of_subset_of_card_le (incl p) (show degree Q p ≤ degree S p by omega)
    refine ⟨by omega,fun B hb pb => ?_⟩
    have h : B ∈ (tri S).filter (p ∈ ·) := by rw [eq]; exact mem_filter.mpr ⟨hb,pb⟩
    rw [ts] at h
    exact (mem_filter.mp h).1
  obtain ⟨T,st,tx,ty⟩ := third
  have f := lin T (mem_filter.mp (sub st)).1 X (mem_filter.mp (sub sx)).1 tx
  have g := lin T (mem_filter.mp (sub st)).1 Y (mem_filter.mp (sub sy)).1 ty
  obtain ⟨q,qt,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (T ∩ X ∪ T ∩ Y).card < T.card by
      have := card_union_le (T ∩ X) (T ∩ Y)
      rw [(mem_filter.mp (sub st)).2]
      omega)
  have noX : q ∉ X := fun h => out (mem_union_left _ (mem_inter.mpr ⟨qt,h⟩))
  have noY : q ∉ Y := fun h => out (mem_union_right _ (mem_inter.mpr ⟨qt,h⟩))
  obtain ⟨dq,close⟩ := full T st tx ty q qt
  have meet : support Q q ∩ support Q x ⊆ X.erase x := by
    intro z hz
    obtain ⟨l,r⟩ := mem_inter.mp hz
    obtain ⟨A,ha,za⟩ := mem_biUnion.mp l
    obtain ⟨B,hb,zb⟩ := mem_biUnion.mp r
    obtain ⟨aq,qa⟩ := mem_filter.mp ha
    obtain ⟨bq,xb⟩ := mem_filter.mp hb
    have sa := close A aq qa
    have ax : A ≠ X := fun e => noX (e ▸ qa)
    have ay : A ≠ Y := fun e => noY (e ▸ qa)
    obtain ⟨dz,cl⟩ := full A sa ax ay z za
    have sb := cl B bq zb
    have by' : B ≠ Y := fun e => disjoint_left.mp dis px (e ▸ xb)
    have bx : B = X := by
      by_contra ne
      have := (full B sb ne by' x xb).1
      omega
    exact mem_erase.mpr ⟨by rintro rfl; omega, by subst B; exact zb⟩
  have l := card_le_card meet
  rw [card_erase_of_mem px,(mem_filter.mp (sub sx)).2] at l
  have u := card_le_univ (support Q q ∪ support Q x)
  rw [Fintype.card_fin] at u
  have e := card_union_add_card_inter (support Q q) (support Q x)
  rw [support_size lin q (by omega),support_size lin x (by omega),dx,dq] at e
  omega

end EFL13M33Three.Outside.Regular
