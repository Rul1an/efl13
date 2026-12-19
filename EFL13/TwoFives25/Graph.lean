module
public import EFL13.ThreeFives25.Graph
@[expose] public section

namespace EFLTwoFivesM25
open Finset EFL13Geometry EFLThreeFivesM25

private theorem degrees {G : Family} (gp : PairGraph G) :
    (∑ x : Fin 13, deg G x) = 2 * G.card := by
  have e := EFLShortQuadNine.double_count G (fun _ => 1)
  have every (L : Line) (hl : L ∈ G) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

private theorem near {G : Family} {x y : Fin 13} :
    y ∈ around G x ↔ y ≠ x ∧ ({x,y} : Line) ∈ G := by simp [around]

private theorem symm_near {G : Family} {x y : Fin 13} (h : y ∈ around G x) :
    x ∈ around G y := by
  obtain ⟨ne,hp⟩ := near.mp h
  exact near.mpr ⟨ne.symm,by rwa [pair_comm]⟩

private theorem pos_near {G : Family} (gp : PairGraph G) {x y : Fin 13}
    (h : y ∈ around G x) : 0 < deg G y := by
  rw [← card_around gp]
  exact card_pos.mpr ⟨x,symm_near h⟩

theorem light_weighted_edge {H : Family} {F : Line} (gp : PairGraph H)
    (small : H.card ≤ 7) (large : 9 ≤ F.card) (pop : H.Nonempty) :
    ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ H ∧
      deg H x / 2 + deg H y / 2 ≤ 2 + (if x ∈ F then 1 else 0) +
        (if y ∈ F then 1 else 0) := by
  let w (x : Fin 13) : ℕ := if x ∈ F then 1 else 0
  change ∃ x y : Fin 13, x ≠ y ∧ ({x,y} : Line) ∈ H ∧
      deg H x / 2 + deg H y / 2 ≤ 2 + w x + w y
  by_contra! no
  have bad {x y : Fin 13} (hy : y ∈ around H x) :
      2 + w x + w y < deg H x / 2 + deg H y / 2 :=
    no x y (near.mp hy).1.symm (near.mp hy).2
  have total : (∑ x : Fin 13, deg H x) ≤ 14 := by rw [degrees gp]; omega
  have budget (A : Line) : (∑ x ∈ A, deg H x) ≤ 14 :=
    (sum_le_sum_of_subset (subset_univ A)).trans total
  have max7 (x : Fin 13) : deg H x ≤ 7 := (card_le_card (filter_subset _ _)).trans small
  have max5 (x : Fin 13) : deg H x ≤ 5 := by
    by_contra! big
    let A := around H x
    have ax : A.card = deg H x := card_around gp x
    have nx : x ∉ A := by simp [A,around]
    have sumA := budget (insert x A)
    rw [sum_insert nx] at sumA
    have interval (y : Fin 13) (hy : y ∈ A) :
        1 + w x + w y ≤ deg H y := by
      have hh := bad hy
      have hp := pos_near gp hy
      have ub := max7 x
      by_cases hx : x ∈ F <;> by_cases hyF : y ∈ F <;> simp [w,hx,hyF] at hh ⊢ <;> omega
    by_cases xf : x ∈ F
    · have hlower := sum_le_sum (f := fun _ : Fin 13 => 2) (g := deg H)
        (fun y hy => by have h := interval y hy; simp [w,xf] at h; omega)
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hlower
      omega
    · let B := insert x A \ F
      have ubB : B.card ≤ 4 := by
        have hle := card_le_card (show B ⊆ univ \ F from fun _ hz =>
          mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩)
        rw [card_sdiff_of_subset (subset_univ F),card_univ] at hle
        simp at hle
        omega
      have below : (A \ F).card + 1 ≤ B.card := by
        have h : insert x (A \ F) ⊆ B := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_sdiff.mpr ⟨mem_insert_self _ _,xf⟩
          · exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
        have hl := card_le_card h
        rw [card_insert_of_notMem (fun hz => nx (mem_sdiff.mp hz).1)] at hl
        exact hl
      have inter : (A ∩ F).card + (A \ F).card = A.card := by
        rw [add_comm]
        exact card_sdiff_add_card_inter A F
      have hsum : (∑ y ∈ A, w y) = (A ∩ F).card := by
        simp [w]
      have hlower := sum_le_sum (f := fun y : Fin 13 => 1 + w y) (g := deg H)
        (fun y hy => by simpa [w,xf] using interval y hy)
      rw [sum_add_distrib,hsum,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hlower
      omega
  have local_lower {x : Fin 13} (hx : 0 < deg H x) : 2 + 2 * w x ≤ deg H x := by
    obtain ⟨y,hy⟩ := card_pos.mp ((card_around gp x).symm ▸ hx)
    have h := bad hy
    have ub := max5 y
    omega
  have reaches {x y : Fin 13} (hy : y ∈ around H x) :
      (x ∉ F ∧ 4 ≤ deg H x) ∨ (y ∉ F ∧ 4 ≤ deg H y) := by
    have h := bad hy
    have ux := max5 x
    have uy := max5 y
    by_cases xf : x ∈ F <;> by_cases yf : y ∈ F <;> simp [w,xf,yf] at h ⊢ <;> omega
  let High (x : Fin 13) := x ∉ F ∧ 4 ≤ deg H x
  obtain ⟨L,hL⟩ := pop
  obtain ⟨x,y,ne,shape⟩ := card_eq_two.mp (gp L hL)
  have edge : y ∈ around H x := near.mpr ⟨ne.symm,shape ▸ hL⟩
  have exists_high : ∃ a : Fin 13, High a := by
    rcases reaches edge with hx | hy
    · exact ⟨x,hx⟩
    · exact ⟨y,hy⟩
  obtain ⟨a,ha⟩ := exists_high
  have ap : 0 < deg H a := by have := ha.2; omega
  obtain ⟨u,hu⟩ := card_pos.mp ((card_around gp a).symm ▸ ap)
  have up := pos_near gp hu
  have u2 := local_lower up
  have more : 0 < ((around H u).erase a).card := by
    rw [card_erase_of_mem (symm_near hu),card_around gp]
    omega
  obtain ⟨v,hv⟩ := card_pos.mp more
  have second : ∃ b : Fin 13, b ≠ a ∧ High b := by
    rcases reaches (mem_of_mem_erase hv) with high | high
    · exact ⟨u,(near.mp hu).1,high⟩
    · exact ⟨v,ne_of_mem_erase hv,high⟩
  obtain ⟨b,ba,hb⟩ := second
  let S : Line := univ.filter (fun x => 0 < deg H x)
  have apos : a ∈ S := mem_filter.mpr ⟨mem_univ _,ap⟩
  have five : 5 ≤ S.card := by
    have hs : insert a (around H a) ⊆ S := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact apos
      · exact mem_filter.mpr ⟨mem_univ _,pos_near gp hi⟩
    have l := card_le_card hs
    rw [card_insert_of_notMem (by simp [around]),card_around gp] at l
    have := ha.2
    omega
  obtain ⟨c,hc⟩ : (S ∩ F).Nonempty := by
    by_contra hn
    have ss : S ⊆ univ \ F := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hn ⟨i,mem_inter.mpr ⟨hi,h⟩⟩⟩
    have l := card_le_card ss
    rw [card_sdiff_of_subset (subset_univ F),card_univ] at l
    simp at l
    omega
  have cs := (mem_inter.mp hc).1
  have cf := (mem_inter.mp hc).2
  have ca : c ≠ a := fun e => ha.1 (e ▸ cf)
  have cb : c ≠ b := fun e => hb.1 (e ▸ cf)
  have bs : b ∈ S := mem_filter.mpr ⟨mem_univ _,by have := hb.2; omega⟩
  let T : Line := {a,b,c}
  have Tcard : T.card = 3 := by simp [T,ba.symm,ca.symm,cb.symm]
  have cont : T ⊆ S := by
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact apos
    · exact bs
    · exact cs
  have restcard : 2 ≤ (S \ T).card := by
    rw [card_sdiff_of_subset cont]
    omega
  have lo : ∑ i ∈ S \ T, (2 : ℕ) ≤ ∑ i ∈ S \ T, deg H i := by
    apply sum_le_sum
    intro i hi
    have s := (mem_sdiff.mp hi).1
    have b := local_lower (mem_filter.mp s).2
    omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at lo
  have sumT := sum_sdiff (f := deg H) cont
  have calcT : (∑ i ∈ T, deg H i) = deg H a + (deg H b + deg H c) := by
    dsimp [T]
    rw [sum_insert (by simp [ba.symm,ca.symm]), sum_insert (by simp [cb.symm]), sum_singleton]
  have eq := sumT
  rw [calcT] at eq
  clear sumT
  have bd := budget S
  have cc := local_lower (mem_filter.mp cs).2
  simp [w,cf] at cc
  have aa := ha.2
  have bb := hb.2
  omega

end EFLTwoFivesM25
