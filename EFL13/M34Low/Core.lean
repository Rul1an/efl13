module
public import EFL13.M34Low.TailDegree
public import EFL13.M34Low.Result
public import EFL13.M34Low.Bipartite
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

/-- Color the covered pair subfamily from the two reserved matchings, using
a bipartite residual or residual lists of size at least three. -/
theorem color_reserved_core (Q : Family) (g : EFLLeeg15.Lineair Q)
    (rk : ∀ L ∈ Q, L.card ≤ 3) (t22 : count Q 3 ≤ 22)
    (P0 R S : Family) (Psub : P0 ⊆ Q.filter (·.card = 2))
    (rP : R ⊆ Q.filter (·.card = 2)) (sP : S ⊆ Q.filter (·.card = 2)) (rs : Disjoint R S)
    (limits : ∀ x : Fin 13, deg R x ≤ 1 ∧ deg S x ≤ 1 ∧ deg (P0 \ (R ∪ S)) x ≤ 2)
    (hubMeet : ∀ L ∈ P0, (L ∩ hubs (Q.filter (·.card = 2))).Nonempty)
    (restShape :
      (∀ L ∈ P0 \ (R ∪ S), L ⊆ hubs (Q.filter (·.card = 2))) ∨
      ∃ X : Line, ∀ L ∈ P0 \ (R ∪ S), (L ∩ X).card = 1) :
    EFLCritical.Colorable (P0 ∪ Q.filter (·.card = 3)) 13 := by
  classical
  let P := pairs Q
  let T := triples Q
  have gp : PairGraph P := fun _ h => (mem_filter.mp h).2
  obtain ⟨c,properT,_⟩ := EFL13TriplePalette.triples_paired 11 (by decide) T
    (fun L l M m ne => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1 ne) (fun _ l => (mem_filter.mp l).2)
    (by change count Q 3 ≤ 22; exact t22)
  let D := P0 \ (R ∪ S)
  let cT (L : Line) : Fin 11 := if h : L ∈ T then c ⟨L,h⟩ else 0
  let used (L : Line) := (L.biUnion (incident T)).image cT
  let Λ (L : Line) : Finset (Fin 11) := univ \ used L
  have hub (x : Fin 13) (hx : x ∈ hubs P) : deg T x = 4 := by
    have d := mem_hubs.mp hx
    have balance := local_sum g rk x
    change deg P x + 2 * deg T x = 12 at balance
    omega
  have atMost5 (x : Fin 13) (hx : 0 < deg P x) : deg T x ≤ 5 := by
    have balance := local_sum g rk x
    change deg P x + 2 * deg T x = 12 at balance
    omega
  have enough (L : Line) (l : L ∈ D) (amount : ℕ)
      (condition : amount = 2 ∨ (amount = 3 ∧ L ⊆ hubs P)) : amount ≤ (Λ L).card := by
    have p0 := (mem_sdiff.mp l).1
    have p := Psub p0
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L p)
    have xPos : 0 < deg P x := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨p,by simp⟩⟩
    have yPos : 0 < deg P y := card_pos.mpr ⟨{x,y},mem_filter.mpr ⟨p,by simp⟩⟩
    have hX := atMost5 x xPos
    have hY := atMost5 y yPos
    have count := card_biUnion_le (s := ({x,y} : Line)) (t := incident T)
    rw [sum_insert (by simpa using ne),sum_singleton] at count
    have a : (used {x,y}).card ≤ deg T x + deg T y := card_image_le.trans count
    have b := le_card_sdiff (used {x,y}) (univ : Finset (Fin 11))
    rw [card_univ,Fintype.card_fin] at b
    change 11 - (used {x,y}).card ≤ (Λ {x,y}).card at b
    rcases condition with e | ⟨e,inside⟩
    · obtain ⟨z,hz⟩ := hubMeet {x,y} p0
      obtain ⟨hzl,hzb⟩ := mem_inter.mp hz
      have hz := hub z hzb
      rcases mem_insert.mp hzl with h | hz'
      · rw [h] at hz
        omega
      · rw [mem_singleton.mp hz'] at hz
        omega
    · have h1 := hub x (inside (by simp))
      have h2 := hub y (inside (by simp))
      omega
  have dGp : PairGraph D := fun L l => gp L (Psub (mem_sdiff.mp l).1)
  have pick : ∃ d : Line → Fin 11, (∀ L ∈ D, d L ∈ Λ L) ∧
      ∀ L ∈ D, ∀ M ∈ D, L ≠ M → (L ∩ M).Nonempty → d L ≠ d M := by
    rcases restShape with allHub | ⟨X,x⟩
    · exact low_remaining_coloring D dGp (fun z => (limits z).2.2) Λ
        (fun L l => enough L l 3 (Or.inr ⟨rfl,allHub L l⟩))
    · exact color_bipartite_degree_two D dGp (fun z => (limits z).2.2) X x Λ
        (fun L l => enough L l 2 (Or.inl rfl))
  obtain ⟨d,dAllowed,dGood⟩ := pick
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
    have nd : L ∉ D := fun h => notp (Psub (mem_sdiff.mp h).1)
    simp [cv,nr,ns,nd]
  have cases_of (L : Line) (l : L ∈ P0 ∪ T) : L ∈ R ∨ L ∈ S ∨ L ∈ D ∨ L ∈ T := by
    rcases mem_union.mp l with p | t
    · by_cases rr : L ∈ R
      · exact Or.inl rr
      · by_cases ss : L ∈ S
        · exact Or.inr (Or.inl ss)
        · exact Or.inr (Or.inr (Or.inl (mem_sdiff.mpr ⟨p,fun h => (mem_union.mp h).elim rr ss⟩)))
    · exact Or.inr (Or.inr (Or.inr t))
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


end EFLM34Low
