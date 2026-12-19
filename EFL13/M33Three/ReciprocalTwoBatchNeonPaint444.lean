module
public import EFL13.M33Three.ReciprocalTwoBatchSwapHigh
@[expose] public section

/-!
# High-Color Realization for Swap444 Families (NEON-HOOG444)

Lifts `Swap444.high` (from `EFL13.M33Three.ReciprocalTwoBatchSwapHigh`) to an explicit proper
high coloring (`≥ 9`) on the union of lines `highFamily a b c w v A B U P`, handling all
possible point overlaps among `A, B, U, P, {w, v}`.
-/

namespace EFL13M33Three.NineSplit.Swap444
open EFL13Geometry Finset

/-- The family of high lines in the 444 swap configuration:
- four pairs `{a, x}` (`x ∈ A`),
- four pairs `{b, x}` (`x ∈ B`),
- three pairs `{c, x}` (`x ∈ P`),
- one triple `insert c U`,
- one outside pair `{w, v}`. -/
def highFamily (a b c w v : Fin 13) (A B U P : Line) : Family :=
  (A.image (fun x => ({a, x} : Line)) ∪ B.image (fun x => ({b, x} : Line)) ∪
    P.image (fun x => ({c, x} : Line)) ∪ {insert c U}) ∪ {({w, v} : Line)}

private theorem pair_hit {p q x y : Pt} (pq : p ≠ q)
    (xq : x ≠ q) (yp : y ≠ p)
    (hit : (({p, x} : Line) ∩ {q, y}).Nonempty) : x = y := by
  obtain ⟨z, hz⟩ := hit
  simp only [mem_inter, mem_insert, mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> rcases hz.2 with e | e
  · exact (pq e).elim
  · exact (yp e.symm).elim
  · exact (xq e).elim
  · exact e

private theorem pair_hit_set {p x : Pt} {S : Line} (hp : p ∉ S)
    (hit : (({p, x} : Line) ∩ S).Nonempty) : x ∈ S := by
  obtain ⟨z, hz⟩ := hit
  obtain ⟨hpx, hzS⟩ := mem_inter.mp hz
  simp only [mem_insert, mem_singleton] at hpx
  rcases hpx with rfl | rfl
  · exact (hp hzS).elim
  · exact hzS

/-- Explicit proper high coloring (`9..12`) of `highFamily a b c w v A B U P`, constructed from
`Swap444.high`. -/
theorem paintFamily {a b c w v : Fin 13} {A B U P : Line}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (out : ∀ x ∈ A ∪ B ∪ U ∪ P ∪ ({w, v} : Line), x ≠ a ∧ x ≠ b ∧ x ≠ c)
    (sa : A.card = 4) (sb : B.card = 4) (su : U.card = 2) (sp : P.card = 3)
    (dis : Disjoint U P) (wu : w ∉ U) (wp : w ∉ P) (wv : w ≠ v) :
    ∃ f : Line → Fin 13, Proper (highFamily a b c w v A B U P) f ∧
      ∀ L ∈ highFamily a b c w v A B U P, 9 ≤ (f L).val := by
  classical
  obtain ⟨f, g, h, k, fi, gi, hi, hk9, hku, hkp, hh10, hfa, hgb, hfg⟩ :=
    Swap444.high sa sb su sp dis wu wp wv
  have outA : ∀ x ∈ A, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => out x (by simp [hx])
  have outB : ∀ x ∈ B, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => out x (by simp [hx])
  have outU : ∀ x ∈ U, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => out x (by simp [hx])
  have outP : ∀ x ∈ P, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun x hx => out x (by simp [hx])
  have outW : w ≠ a ∧ w ≠ b ∧ w ≠ c := out w (by simp)
  have outV : v ≠ a ∧ v ≠ b ∧ v ≠ c := out v (by simp)
  have haU : a ∉ insert c U := by
    simp only [mem_insert, not_or]
    exact ⟨ac, fun hu => (outU a hu).1 rfl⟩
  have hbU : b ∉ insert c U := by
    simp only [mem_insert, not_or]
    exact ⟨bc, fun hu => (outU b hu).2.1 rfl⟩
  have hcU : c ∉ U := fun hu => (outU c hu).2.2 rfl
  have haE : a ∉ ({w, v} : Line) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨outW.1.symm, outV.1.symm⟩
  have hbE : b ∉ ({w, v} : Line) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨outW.2.1.symm, outV.2.1.symm⟩
  have hcE : c ∉ ({w, v} : Line) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨outW.2.2.symm, outV.2.2.symm⟩
  have hPU_ne {x : Pt} (hx : x ∈ P) : ({c, x} : Line) ≠ insert c U := by
    intro eq
    have hcard := congrArg Finset.card eq
    rw [card_pair (outP x hx).2.2.symm, card_insert_of_notMem hcU, su] at hcard
    omega
  let colorRow (z : Pt) (S : Line) (fn : Pt → Pt) (L : Line) : Pt :=
    if hex : ∃ x ∈ S, L = ({z, x} : Line) then fn (Classical.choose hex) else 9
  have colorRow_eq {z : Pt} {S : Line} {fn : Pt → Pt}
      (hz : ∀ y ∈ S, y ≠ z) {x : Pt} (hx : x ∈ S) :
      colorRow z S fn {z, x} = fn x := by
    have hex : ∃ y ∈ S, ({z, x} : Line) = {z, y} := ⟨x, hx, rfl⟩
    simp only [colorRow, dite_eq_left hex]
    obtain ⟨hyS, heq⟩ := Classical.choose_spec hex
    set y := Classical.choose hex
    have hxy : y = x := by
      have hmem : y ∈ ({z, x} : Line) := by rw [heq]; simp
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left (hz _ hyS)
    rw [hxy]
  let col (L : Line) : Pt :=
    if a ∈ L then colorRow a A f L
    else if b ∈ L then colorRow b B g L
    else if c ∈ L then (if L = insert c U then 9 else colorRow c P h L)
    else k
  have colA {x : Pt} (hx : x ∈ A) : col {a, x} = f x := by
    have ha' : a ∈ ({a, x} : Line) := by simp
    simp only [col, ha', ↓reduceIte]
    exact colorRow_eq (fun y hy => (outA y hy).1) hx
  have colB {x : Pt} (hx : x ∈ B) : col {b, x} = g x := by
    have ha' : a ∉ ({b, x} : Line) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ab, (outB x hx).1.symm⟩
    have hb' : b ∈ ({b, x} : Line) := by simp
    simp only [col, ha', hb', ↓reduceIte]
    exact colorRow_eq (fun y hy => (outB y hy).2.1) hx
  have colP {x : Pt} (hx : x ∈ P) : col {c, x} = h x := by
    have ha' : a ∉ ({c, x} : Line) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ac, (outP x hx).1.symm⟩
    have hb' : b ∉ ({c, x} : Line) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨bc, (outP x hx).2.1.symm⟩
    have hc' : c ∈ ({c, x} : Line) := by simp
    have hne : ({c, x} : Line) ≠ insert c U := hPU_ne hx
    simp only [col, ha', hb', hc', hne, ↓reduceIte]
    exact colorRow_eq (fun y hy => (outP y hy).2.2) hx
  have colU : col (insert c U) = 9 := by
    have hc' : c ∈ insert c U := mem_insert_self c U
    simp only [col, haU, hbU, hc', ↓reduceIte]
  have colE : col {w, v} = k := by
    simp only [col, haE, hbE, hcE, ↓reduceIte]
  have cAB {x y : Pt} (hx : x ∈ A) (hy : y ∈ B)
      (hit : (({a, x} : Line) ∩ {b, y}).Nonempty) : col {a, x} ≠ col {b, y} := by
    have hxy := pair_hit ab (outA x hx).2.1 (outB y hy).1 hit
    subst y
    rw [colA hx, colB hy]
    exact hfg x hx hy
  have cAP {x y : Pt} (hx : x ∈ A) (hy : y ∈ P)
      (hit : (({a, x} : Line) ∩ {c, y}).Nonempty) : col {a, x} ≠ col {c, y} := by
    have hxy := pair_hit ac (outA x hx).2.2 (outP y hy).1 hit
    subst y
    rw [colA hx, colP hy]
    exact (hfa x hx).2.2.1 hy
  have cAU {x : Pt} (hx : x ∈ A)
      (hit : (({a, x} : Line) ∩ insert c U).Nonempty) : col {a, x} ≠ col (insert c U) := by
    have hxU : x ∈ U := (mem_insert.mp (pair_hit_set haU hit)).resolve_left (outA x hx).2.2
    rw [colA hx, colU]
    exact (hfa x hx).2.1 hxU
  have cAE {x : Pt} (hx : x ∈ A)
      (hit : (({a, x} : Line) ∩ {w, v}).Nonempty) : col {a, x} ≠ col {w, v} := by
    have hxE : x = w ∨ x = v := by simpa only [mem_insert, mem_singleton] using pair_hit_set haE hit
    rw [colA hx, colE]
    exact (hfa x hx).2.2.2 hxE
  have cBP {x y : Pt} (hx : x ∈ B) (hy : y ∈ P)
      (hit : (({b, x} : Line) ∩ {c, y}).Nonempty) : col {b, x} ≠ col {c, y} := by
    have hxy := pair_hit bc (outB x hx).2.2 (outP y hy).2.1 hit
    subst y
    rw [colB hx, colP hy]
    exact (hgb x hx).2.2.1 hy
  have cBU {x : Pt} (hx : x ∈ B)
      (hit : (({b, x} : Line) ∩ insert c U).Nonempty) : col {b, x} ≠ col (insert c U) := by
    have hxU : x ∈ U := (mem_insert.mp (pair_hit_set hbU hit)).resolve_left (outB x hx).2.2
    rw [colB hx, colU]
    exact (hgb x hx).2.1 hxU
  have cBE {x : Pt} (hx : x ∈ B)
      (hit : (({b, x} : Line) ∩ {w, v}).Nonempty) : col {b, x} ≠ col {w, v} := by
    have hxE : x = w ∨ x = v := by simpa only [mem_insert, mem_singleton] using pair_hit_set hbE hit
    rw [colB hx, colE]
    exact (hgb x hx).2.2.2 hxE
  have cPU {x : Pt} (hx : x ∈ P) : col {c, x} ≠ col (insert c U) := by
    rw [colP hx, colU]
    intro e
    have h10 := hh10 x hx
    rw [e] at h10
    exact (by decide : ¬ 10 ≤ (9 : Pt).val) h10
  have cPE {x : Pt} (hx : x ∈ P)
      (hit : (({c, x} : Line) ∩ {w, v}).Nonempty) : col {c, x} ≠ col {w, v} := by
    have hxE : x = w ∨ x = v := by simpa only [mem_insert, mem_singleton] using pair_hit_set hcE hit
    have hxv : x = v := hxE.resolve_left (fun e => wp (e ▸ hx))
    subst x
    rw [colP hx, colE]
    exact (hkp hx).symm
  have cUE (hit : ((insert c U) ∩ {w, v}).Nonempty) : col (insert c U) ≠ col {w, v} := by
    obtain ⟨z, hz⟩ := hit
    obtain ⟨hzU, hzE⟩ := mem_inter.mp hz
    have hzc : z ≠ c := fun e => hcE (e ▸ hzE)
    have hzU' : z ∈ U := (mem_insert.mp hzU).resolve_left hzc
    simp only [mem_insert, mem_singleton] at hzE
    have hzv : z = v := hzE.resolve_left (fun e => wu (e ▸ hzU'))
    subst z
    rw [colU, colE]
    exact (hku hzU').symm
  refine ⟨col, ?_, ?_⟩
  · intro L hL M hM hne hhit
    simp only [highFamily, mem_union, mem_image, mem_singleton] at hL hM
    rcases hL with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl) | rfl <;>
    rcases hM with (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | rfl) | rfl
    · rw [colA hx, colA hy]; exact fun e => hne (by rw [fi hx hy e])
    · exact cAB hx hy hhit
    · exact cAP hx hy hhit
    · exact cAU hx hhit
    · exact cAE hx hhit
    · exact (cAB hy hx (by rwa [inter_comm])).symm
    · rw [colB hx, colB hy]; exact fun e => hne (by rw [gi hx hy e])
    · exact cBP hx hy hhit
    · exact cBU hx hhit
    · exact cBE hx hhit
    · exact (cAP hy hx (by rwa [inter_comm])).symm
    · exact (cBP hy hx (by rwa [inter_comm])).symm
    · rw [colP hx, colP hy]; exact fun e => hne (by rw [hi hx hy e])
    · exact cPU hx
    · exact cPE hx hhit
    · exact (cAU hy (by rwa [inter_comm])).symm
    · exact (cBU hy (by rwa [inter_comm])).symm
    · exact (cPU hy).symm
    · exact (hne rfl).elim
    · exact cUE hhit
    · exact (cAE hy (by rwa [inter_comm])).symm
    · exact (cBE hy (by rwa [inter_comm])).symm
    · exact (cPE hy (by rwa [inter_comm])).symm
    · exact (cUE (by rwa [inter_comm])).symm
    · exact (hne rfl).elim
  · intro L hL
    simp only [highFamily, mem_union, mem_image, mem_singleton] at hL
    rcases hL with (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl) | rfl
    · rw [colA hx]; exact (hfa x hx).1
    · rw [colB hx]; exact (hgb x hx).1
    · rw [colP hx]; have := hh10 x hx; omega
    · rw [colU]; decide
    · rw [colE]; exact hk9

end EFL13M33Three.NineSplit.Swap444
