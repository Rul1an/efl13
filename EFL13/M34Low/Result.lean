module
public import EFL13.M34Low.Transport
public import EFL13.TriplePalette
public import EFL13.M26One.Result
public import EFL13.BKWKernel
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

private def pairs (Q : Family) : Family := Q.filter (·.card = 2)
private def triples (Q : Family) : Family := Q.filter (·.card = 3)

private theorem local_sum {Q : Family} (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (x : Fin 13) :
    deg (pairs Q) x + 2 * deg (triples Q) x = 12 := by
  have raw := EFLLeeg15.graadL g x
  change (∑ L ∈ incident Q x, (L.card - 1)) = 12 at raw
  have oneline (L : Line) (l : L ∈ incident Q x) :
      L.card - 1 = (if L.card = 2 then 1 else 0) + (if L.card = 3 then 2 else 0) := by
    have low := g.size L (mem_filter.mp l).1
    have hi := rk L (mem_filter.mp l).1
    by_cases h : L.card = 2
    · simp [h]
    · have h3 : L.card = 3 := by omega
      simp [h3]
  rw [sum_congr rfl oneline,sum_add_distrib,← sum_filter,← sum_filter] at raw
  have eq (k : ℕ) : (incident Q x).filter (·.card = k) = incident (Q.filter (·.card = k)) x := by
    simp [incident,filter_filter,and_comm]
  rw [eq,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,mul_one,Nat.mul_comm] at raw
  exact raw

private theorem neighbors_pair {H : Family} {x y : Fin 13}
    (line : ({x,y} : Line) ∈ H) :
    (EFLCritical.neighbors H {x,y}).card + 2 ≤ deg H x + deg H y := by
  have inc : EFLCritical.neighbors H {x,y} ⊆
      (incident H x).erase {x,y} ∪ (incident H y).erase {x,y} := by
    intro L hL
    obtain ⟨er,z,hz⟩ := mem_filter.mp hL
    obtain ⟨zxy,zL⟩ := mem_inter.mp hz
    obtain ⟨ne,hH⟩ := mem_erase.mp er
    rcases mem_insert.mp zxy with rfl | hz
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
    · obtain rfl := mem_singleton.mp hz
      exact mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hH,zL⟩⟩)
  have h := (card_le_card inc).trans (card_union_le _ _)
  have xh : {x,y} ∈ incident H x := mem_filter.mpr ⟨line,by simp⟩
  have yh : {x,y} ∈ incident H y := mem_filter.mpr ⟨line,by simp⟩
  rw [card_erase_of_mem xh,card_erase_of_mem yh] at h
  have xd : 0 < deg H x := card_pos.mpr ⟨_,xh⟩
  have yd : 0 < deg H y := card_pos.mpr ⟨_,yh⟩
  change _ ≤ deg H x - 1 + (deg H y - 1) at h
  omega

private def adjacent (L M : Line) : Prop := L ≠ M ∧ (L ∩ M).Nonempty

private instance (L M : Line) : Decidable (adjacent L M) :=
  inferInstanceAs (Decidable (L ≠ M ∧ (L ∩ M).Nonempty))

private theorem adjacent_symm {L M : Line} (h : adjacent L M) : adjacent M L :=
  ⟨h.1.symm,by simpa [inter_comm] using h.2⟩

private theorem kernels (S : Family) : ∃ K, BKW.IsKernel adjacent S K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp [BKW.IsKernel]⟩
  | @insert a S ha ih =>
    obtain ⟨K,ks,kind,kabs⟩ := ih
    by_cases has : ∃ y ∈ K, adjacent a y
    · refine ⟨K,ks.trans (subset_insert _ _),kind,?_⟩
      intro L l absent
      rcases mem_insert.mp l with rfl | l
      · exact has
      · exact kabs L l absent
    · refine ⟨insert a K,insert_subset_insert a ks,?_,?_⟩
      · intro L l M m h
        rcases mem_insert.mp l with eL | lK <;> rcases mem_insert.mp m with eM | mK
        · exact h.1 (eL.trans eM.symm)
        · rw [eL] at h
          exact has ⟨M,mK,h⟩
        · rw [eM] at h
          exact has ⟨L,lK,adjacent_symm h⟩
        · exact kind L lK M mK h
      · intro L l absent
        have notA : L ≠ a := fun e => absent (e ▸ mem_insert_self _ _)
        have notK : L ∉ K := fun h => absent (mem_insert_of_mem h)
        obtain ⟨M,m,h⟩ := kabs L ((mem_insert.mp l).resolve_left notA) notK
        exact ⟨M,mem_insert_of_mem m,h⟩

private theorem low_remaining_coloring (G : Family) (gp : PairGraph G)
    (degree : ∀ x : Fin 13, deg G x ≤ 2)
    (Λ : Line → Finset (Fin 11)) (plenty : ∀ L ∈ G, 3 ≤ (Λ L).card) :
    ∃ c : Line → Fin 11, (∀ L ∈ G, c L ∈ Λ L) ∧
      ∀ L ∈ G, ∀ M ∈ G, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M := by
  classical
  have large (L : Line) (l : L ∈ G) : (G.filter (adjacent L)).card < (Λ L).card := by
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L l)
    have eq : G.filter (adjacent {x,y}) = EFLCritical.neighbors G {x,y} := by
      ext M
      simp [adjacent,EFLCritical.neighbors,mem_erase,and_assoc,and_comm,ne_comm]
    have b := neighbors_pair (H := G) l
    have d1 := degree x
    have d2 := degree y
    have rest := plenty {x,y} l
    rw [eq]
    omega
  obtain ⟨c,mc,proper⟩ := BKW.kernel_colouring adjacent G (fun S _ => kernels S) G subset_rfl Λ large
  exact ⟨c,mc,fun L l M m ne hit => proper L l M m ⟨ne,hit⟩⟩

/-- At the six-hub boundary a reserve matching supplies each of the two unused
colors, and the rest of the pairs have local lists of size at least three. -/
theorem color_six_hubs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (p12 : count Q 2 = 12) (t22 : count Q 3 ≤ 22)
    (b6 : (hubs (Q.filter (·.card = 2))).card = 6) : EFL13Completion.Colorable Q := by
  classical
  let P := pairs Q
  let T := triples Q
  have gp : PairGraph P := fun _ h => (mem_filter.mp h).2
  obtain ⟨c,properT,_⟩ := EFL13TriplePalette.triples_paired 11 (by decide) T
    (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne) (fun _ l => (mem_filter.mp l).2)
    (by change count Q 3 ≤ 22; exact t22)
  obtain ⟨R,S,rP,sP,rs,limits⟩ := six_hubs_reserve gp p12 b6
  let D := P \ (R ∪ S)
  let cT (L : Line) : Fin 11 := if h : L ∈ T then c ⟨L,h⟩ else 0
  let used (L : Line) := (L.biUnion (incident T)).image cT
  let Λ (L : Line) : Finset (Fin 11) := univ \ used L
  have  hub (x : Fin 13) (positive : 0 < deg P x) : deg T x = 4 := by
    have hx : x ∈ hubs P := by
      by_contra no
      have := six_hubs_no_other_pairs gp p12 b6 no
      omega
    have d := mem_hubs.mp hx
    have balance := local_sum g rk x
    change deg P x + 2 * deg T x = 12 at balance
    omega
  have three (L : Line) (l : L ∈ D) : 3 ≤ (Λ L).card := by
    have p := (mem_sdiff.mp l).1
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L p)
    have xPos : 0 < deg P x := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨p,by simp⟩⟩
    have yPos : 0 < deg P y := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨p,by simp⟩⟩
    have hX := hub x xPos
    have hY := hub y yPos
    have count := card_biUnion_le (s := ({x,y} : Line)) (t := incident T)
    rw [sum_insert (by simpa using ne),sum_singleton] at count
    have a : (used {x,y}).card ≤ deg T x + deg T y := card_image_le.trans count
    have b := le_card_sdiff (used {x,y}) (univ : Finset (Fin 11))
    rw [card_univ,Fintype.card_fin] at b
    change 11 - (used {x,y}).card ≤ (Λ {x,y}).card at b
    omega
  obtain ⟨d,dAllowed,dGood⟩ := low_remaining_coloring D (fun L l => gp L (mem_sdiff.mp l).1)
    (fun x => (limits x).2.2) Λ three
  have matching (A : Family) (lim : ∀ x : Fin 13, deg A x ≤ 1) (L M : Line)
      (l : L ∈ A) (m : M ∈ A) (ne : L ≠ M) (hit : (L ∩ M).Nonempty) : False := by
    obtain ⟨x,hx⟩ := hit
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    have l' : L ∈ incident A x := mem_filter.mpr ⟨l,xl⟩
    have m' : M ∈ incident A x := mem_filter.mpr ⟨m,xm⟩
    exact ne (card_le_one.mp (lim x) L l' M m')
  have cross (L M : Line) (l : L ∈ D) (m : M ∈ T) (hit : (L ∩ M).Nonempty) : d L ≠ cT M := by
    intro eq
    obtain ⟨x,hx⟩ := hit
    obtain ⟨xl,xm⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp (dAllowed L l)).2 (mem_image.mpr
      ⟨M,mem_biUnion.mpr ⟨x,xl,mem_filter.mpr ⟨m,xm⟩⟩,eq.symm⟩)
  let cv (L : Line) : ℕ := if L ∈ R then 11 else if L ∈ S then 12 else
    if L ∈ D then (d L).val else (cT L).val
  have rVal {L : Line} (l : L ∈ R) : cv L = 11 := by simp [cv,l]
  have sVal {L : Line} (l : L ∈ S) : cv L = 12 := by
    have nr : L ∉ R := fun h => disjoint_left.mp rs h l
    simp [cv,nr,l]
  have dVal {L : Line} (l : L ∈ D) : cv L = (d L).val := by
    have hd := (mem_sdiff.mp l).2
    have nr : L ∉ R := fun h => hd (mem_union_left _ h)
    have ns : L ∉ S := fun h => hd (mem_union_right _ h)
    simp [cv,nr,ns,l]
  have tVal {L : Line} (l : L ∈ T) : cv L = (cT L).val := by
    have notp : L ∉ P := by
      intro p
      have p2 := gp L p
      have t3 := (mem_filter.mp l).2
      omega
    have nr : L ∉ R := fun h => notp (rP h)
    have ns : L ∉ S := fun h => notp (sP h)
    have nd : L ∉ D := fun h => notp (mem_sdiff.mp h).1
    simp [cv,nr,ns,nd]
  have cases_of (L : Line) (l : L ∈ Q) : L ∈ R ∨ L ∈ S ∨ L ∈ D ∨ L ∈ T := by
    by_cases p : L ∈ P
    · by_cases rr : L ∈ R
      · exact Or.inl rr
      · by_cases ss : L ∈ S
        · exact Or.inr (Or.inl ss)
        · exact Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨p,fun h => (mem_union.mp h).elim rr ss⟩)))
    · have lo := g.size L l
      have hi := rk L l
      have ne : L.card ≠ 2 := fun eq => p (mem_filter.mpr ⟨l,eq⟩)
      exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨l,by omega⟩)))
  apply EFLM26OneQuad.to_completion
  refine ⟨cv,?_,?_⟩
  · intro L l
    rcases cases_of L l with r | s | dd | t
    · rw [rVal r]; decide
    · rw [sVal s]; decide
    · rw [dVal dd]; exact (d L).isLt.trans (by decide)
    · rw [tVal t]; exact (cT L).isLt.trans (by decide)
  · intro L l M m ne hit eq
    have bd (p : Fin 11) := p.isLt
    rcases cases_of L l with r | s | dd | t <;> rcases cases_of M m with rm | sm | dm | tm
    all_goals first
      | rw [rVal r,sVal sm] at eq; omega
      | rw [sVal s,rVal rm] at eq; omega
      | exact matching R (fun x => (limits x).1) L M r rm ne hit
      | exact matching S (fun x => (limits x).2.1) L M s sm ne hit
      | rw [rVal r,dVal dm] at eq; have := bd (d M); omega
      | rw [rVal r,tVal tm] at eq; have := bd (cT M); omega
      | rw [sVal s,dVal dm] at eq; have := bd (d M); omega
      | rw [sVal s,tVal tm] at eq; have := bd (cT M); omega
      | rw [dVal dd,rVal rm] at eq; have := bd (d L); omega
      | rw [dVal dd,sVal sm] at eq; have := bd (d L); omega
      | rw [tVal t,rVal rm] at eq; have := bd (cT L); omega
      | rw [tVal t,sVal sm] at eq; have := bd (cT L); omega
      | rw [dVal dd,dVal dm] at eq; exact dGood L dd M dm ne hit (Fin.ext eq)
      | rw [dVal dd,tVal tm] at eq; exact cross L M dd tm hit (Fin.ext eq)
      | rw [tVal t,dVal dm] at eq; exact cross M L dm t (by simpa [inter_comm] using hit) (Fin.ext eq.symm)
      | rw [tVal t,tVal tm] at eq
        have h := (properT ⟨L,t⟩ ⟨M,tm⟩ (fun e => ne (congrArg Subtype.val e))
          (by simpa [cT,t,tm] using (Fin.ext eq : cT L = cT M))).2
        exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp h)

theorem m34_p12_t22_q0_f0_six_hubs_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p12 : count Q 2 = 12) (t22 : count Q 3 = 22)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0)
    (b6 : (hubs (Q.filter (·.card = 2))).card = 6) : EFL13Completion.Colorable Q := by
  apply color_six_hubs Q ⟨size,lin,cover⟩ ?_ p12 t22.le b6
  intro L l
  have top := cap L l
  have absent (k : ℕ) (empty : count Q k = 0) : L.card ≠ k := by
    intro e
    have pos : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,e⟩⟩
    omega
  have n4 := absent 4 q0
  have n5 := absent 5 f0
  omega

end EFLM34Low
