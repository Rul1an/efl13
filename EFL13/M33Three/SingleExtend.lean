module
public import EFL13.M33Three.SinglePicks
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q S : Family} {x y : Fin 13} {c : Line → Fin 6}

theorem select (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (t : count Q 3 = 13) (dx : degree Q x = 1) (rest : ∀ p, p ≠ x → 3 ≤ degree Q p)
    (ok : Six (tri Q)) :
    ∃ A, Six A ∧ tri Q ⊆ A ∧ 3 ≤ (atPt (pairs Q) x ∩ A).card := by
  let Y := (support Q x)ᶜ
  have ten : Y.card = 10 := by
    unfold Y
    rw [card_compl,Fintype.card_fin,support_size lin x (by omega),dx]
  have out (y) (hy : y ∈ Y) : y ≠ x := by
    intro e
    subst y
    obtain ⟨L,hl⟩ := card_pos.mp (show 0 < (atPt (tri Q) x).card by
      change 0 < degree Q x; omega)
    exact mem_compl.mp hy (mem_biUnion.mpr ⟨L,hl,(mem_filter.mp hl).2⟩)
  have pair (y) (hy : y ∈ Y) : ({x,y} : Line) ∈ atPt (pairs Q) x := by
    have ne := out y hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,by simp [Ne.symm ne]⟩,by simp⟩
    apply (forced_pair lin cov (Ne.symm ne)).mpr
    rintro ⟨T,ht,xt,yt,ge⟩
    exact mem_compl.mp hy (mem_biUnion.mpr ⟨T,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩,yt⟩)
  obtain ⟨f,hf,all⟩ := all_colours ok (by change (tri Q).card = 13 at t; omega)
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd,i,ia,j,jb,k,kd,ij,ik,jk⟩ :=
    ThreeLists.pick (choices Q x f) (rich t dx rest f ten) (spread t dx all ten)
  let A := insert ({x,d} : Line) (insert ({x,b} : Line) (insert ({x,a} : Line) (tri Q)))
  refine ⟨A,three hf (available ia) (available jb) (available kd) ij ik jk,
    (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)),?_⟩
  let Z : Line := {a,b,d}
  have sub : Z ⊆ Y := by
    intro z hz
    simp only [Z,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have n : Z.card = 3 := by simp [Z,ab,ad,bd]
  rw [← n]
  apply card_le_card_of_injOn (fun y => ({x,y} : Line))
  · intro y hy
    refine mem_inter.mpr ⟨pair y (sub hy),?_⟩
    change y ∈ Z at hy
    simp only [Z,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [A]
  intro y hy z _ same
  change ({x,y} : Line) = {x,z} at same
  have yz : y ∈ ({x,z} : Line) := same ▸ (by simp : y ∈ ({x,y} : Line))
  exact mem_singleton.mp ((mem_insert.mp yz).resolve_left (out y (sub hy)))

theorem extend (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (dx : degree Q x = 1) (rest : ∀ p, p ≠ x → 3 ≤ degree Q p)
    (sixT : Six (tri Q)) : Colorable Q := by
  obtain ⟨A,ok,triA,three⟩ := select lin cov cap t dx rest sixT
  let R := pairs Q \ A
  have pair : Pairs R := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have small (p) (px : p ≠ x) : (atPt R p).card < 7 := by
    have low := rest p px
    have incl : atPt R p ⊆ atPt (pairs Q) p := filter_subset_filter _ sdiff_subset
    have b := (card_le_card incl).trans (pairs_bound lin p (by omega))
    omega
  have room : (atPt R x).card ≤ 7 := by
    have eq : atPt R x = atPt (pairs Q) x \ A := by
      ext T
      simp only [atPt,R,mem_sdiff,mem_filter]
      tauto
    rw [eq]
    have := card_sdiff_add_card_inter (atPt (pairs Q) x) A
    have := pairs_bound lin x (by omega)
    omega
  obtain ⟨d,hd⟩ := one_centre (C:=Fin 7) R pair x (by simpa using room) (by simpa using small)
  obtain ⟨f,hf⟩ := ok
  have paint (T) (ht : T ∈ Q) (nr : T ∉ R) : T ∈ A := by
    by_cases eq : T.card = 2
    · exact Classical.byContradiction fun no => nr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,eq⟩,no⟩)
    have := sz T ht
    have := cap T ht
    exact triA (mem_filter.mpr ⟨ht,by omega⟩)
  let u := fun T => (⟨(f T).val,by have := (f T).isLt; omega⟩ : Fin 13)
  let v := fun T => (⟨6+(d T).val,by have := (d T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T.val ∈ R then v T.val else u T.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ eq
  have diff : A.val ≠ B.val := fun e => ne (Subtype.ext e)
  dsimp only at eq
  have he := congrArg Fin.val eq
  split at he <;> split at he <;> simp only [u,v] at he
  · rename_i hA hB
    have same : d A.val = d B.val := Fin.ext (Nat.add_left_cancel he)
    exact diff (hd p (mem_filter.mpr ⟨hA,hp⟩) (mem_filter.mpr ⟨hB,hq⟩) same)
  · have := (f B.val).isLt; omega
  · have := (f A.val).isLt; omega
  · rename_i hA hB
    exact hf _ (paint _ A.property hA) _ (paint _ B.property hB) diff ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (Fin.ext he)
end EFL13M33Three.Outside.Regular.Single
