module
public import EFL13.M33Three.FanPair
public import EFL13.M33Three.RegularGreedy
public import EFL13.M33Three.AsymmetricCentres
public import EFL13.PairCompletion
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset EFLFan

def pairs (Q : Family) := Q.filter (fun L => L.card = 2)
variable {Q : Family}

/-- Two disjoint palettes. No assumptions on the lengths of the non-pair lines. -/
theorem split {k : ℕ} (limit : k < 13) (small : ∀ p, (atPt (pairs Q) p).card + k < 13)
    (paint : ∃ c : Line → Fin k, ∀ A ∈ Q, A.card ≠ 2 → ∀ B ∈ Q, B.card ≠ 2 →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) : Colorable Q := by
  let : Nonempty (Fin (13-k)) := ⟨⟨0,by omega⟩⟩
  have two : Pairs (pairs Q) := fun _ h => (mem_filter.mp h).2
  obtain ⟨d,hd⟩ := pairs_colour (C:=Fin (13-k)) _ two (fun p => by
    rw [Fintype.card_fin]; have := small p; omega)
  obtain ⟨c,hc⟩ := paint
  let a := fun L => (⟨(c L).val,by have := (c L).isLt; omega⟩ : Fin 13)
  let b := fun L => (⟨k+(d L).val,by have := (d L).isLt; omega⟩ : Fin 13)
  refine ⟨fun L => if L.val.card = 2 then b L.val else a L.val,?_⟩
  rintro A B ne ⟨p,hp,hq⟩ eq
  have diff : A.val ≠ B.val := fun h => ne (Subtype.ext h)
  dsimp only at eq
  have he := congrArg Fin.val eq
  split at he <;> split at he <;> simp only [a,b] at he
  · rename_i hA hB
    have same : d A.val = d B.val := Fin.ext (Nat.add_left_cancel he)
    exact diff (hd p (mem_filter.mpr ⟨mem_filter.mpr ⟨A.property,hA⟩,hp⟩)
        (mem_filter.mpr ⟨mem_filter.mpr ⟨B.property,hB⟩,hq⟩) same)
  · have := (c B.val).isLt; omega
  · have := (c A.val).isLt; omega
  · rename_i hA hB
    exact hc _ A.property hA _ B.property hB diff ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩ (Fin.ext he)

theorem low_pairs (lin : Linear Q) (reg : ∀ p, degree Q p = 3) (p : Fin 13) :
    (atPt (pairs Q) p).card ≤ 6 := by
  let F := atPt (pairs Q) p
  have size (L) (h : L ∈ F) : (L.erase p).card = 1 := by
    obtain ⟨lt,pl⟩ := mem_filter.mp h
    rw [card_erase_of_mem pl, (mem_filter.mp lt).2]
  have dis (L) (h : L ∈ F) (M) (j : M ∈ F) (ne : L ≠ M) : Disjoint (L.erase p) (M.erase p) :=
    EFL13M33Three.punctured_disjoint lin p (mem_filter.mp (mem_filter.mp h).1).1
      (mem_filter.mp (mem_filter.mp j).1).1 (mem_filter.mp h).2 (mem_filter.mp j).2 ne
  have incl : F.biUnion (fun L => L.erase p) ⊆ (support Q p)ᶜ := by
    intro x hx
    obtain ⟨L,hL,xl⟩ := mem_biUnion.mp hx
    obtain ⟨lp,pl⟩ := mem_filter.mp hL
    obtain ⟨lq,two⟩ := mem_filter.mp lp
    apply mem_compl.mpr
    intro hs
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hs
    obtain ⟨tt,pt⟩ := mem_filter.mp ht
    obtain ⟨tq,three⟩ := mem_filter.mp tt
    have ne : L ≠ T := by intro h; rw [h] at two; omega
    exact disjoint_left.mp (EFL13M33Three.punctured_disjoint lin p lq tq pl pt ne)
      xl (mem_erase.mpr ⟨(mem_erase.mp xl).1,xt⟩)
  have h := card_le_card incl
  rw [card_biUnion dis, sum_congr rfl size, sum_const, smul_eq_mul,mul_one,
    card_compl,Fintype.card_fin,seven lin reg p] at h
  exact h

theorem regular_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (reg : ∀ p, degree Q p = 3) : Colorable Q := by
  refine split (k:=6) (by decide) (fun p => by have := low_pairs lin reg p; omega) ?_
  obtain ⟨c,hc⟩ := six lin t reg
  have triple (A : Line) (ha : A ∈ Q) (ne : A.card ≠ 2) : A ∈ tri Q := by
    have := cap A ha
    have := sz A ha
    exact mem_filter.mpr ⟨ha,by omega⟩
  exact ⟨c,fun A ha na B hb nb => hc _ (triple A ha na) _ (triple B hb nb)⟩

/-- With 13 triples, the only remaining case contains a 4-3 link. -/
theorem reduce (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (mixed : SkewLink Q 3 → Colorable Q) : Colorable Q := by
  rcases skew_or_cap lin 3 (by omega) with link|top
  · exact mixed link
  apply regular_colour lin sz cap t
  intro x
  by_contra ne
  have strict : (∑ p : Fin 13, degree Q p) < ∑ _p : Fin 13, 3 :=
    sum_lt_sum (fun y _ => top y) ⟨x,mem_univ _,lt_of_le_of_ne (top x) ne⟩
  rw [incidence,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at strict
  simp only [univ_inter] at strict
  have size (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
  rw [sum_congr rfl size,sum_const,smul_eq_mul] at strict
  change (tri Q).card = 13 at t
  omega

end EFL13M33Three.Outside.Regular
