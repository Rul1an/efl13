module
public import EFL13.M33Three.QuadCrossBound
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def layer (Q : Family) (O : Line) (j : Nat) : Family :=
  (tri Q).filter (fun T => (O ∩ T).card = j)

def hits (F : Family) (x : Fin 13) := (F.filter (x ∈ ·)).card

theorem incidence_for (F : Family) (O : Line) :
    ∑ x ∈ O, hits F x = ∑ T ∈ F, (O ∩ T).card := by
  unfold hits
  simp only [← filter_mem_eq_inter, card_filter]
  exact sum_comm

theorem layer_sum (Q : Family) (O : Line) (j : Nat) :
    ∑ x ∈ O, hits (layer Q O j) x = (layer Q O j).card * j := by
  rw [incidence_for,sum_congr rfl (fun T (ht : T ∈ layer Q O j) => (mem_filter.mp ht).2),
    sum_const,smul_eq_mul]

theorem layer_facts {Q : Family} (lin : EFL13Geometry.Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) :
    let O := (A ∪ B)ᶜ
    (∀ T ∈ tri Q, 1 ≤ (O ∩ T).card) ∧ (layer Q O 1).card ≤ 9 ∧
    (tri Q).card * 2 + (layer Q O 3).card =
      ∑ x ∈ O, degree Q x + (layer Q O 1).card ∧ O.card = 6 := by
  classical
  let U := A ∪ B
  let O := Uᶜ
  have split (T : Line) (ht : T ∈ tri Q) : (O ∩ T).card + (U ∩ T).card = 3 := by
    have eq : O ∩ T = T \ U := by ext x; simp [O,and_comm]
    rw [eq,inter_comm U T,card_sdiff_add_card_inter,(mem_filter.mp ht).2]
  have positive (T : Line) (ht : T ∈ tri Q) : 1 ≤ (O ∩ T).card := by
    have hq := (mem_filter.mp ht).1
    have ht3 := (mem_filter.mp ht).2
    have la := lin A ha T hq (by intro eq; rw [eq,ht3] at a; contradiction)
    have lb := lin B hb T hq (by intro eq; rw [eq,ht3] at b; contradiction)
    have eq : U ∩ T = (A ∩ T) ∪ (B ∩ T) := by ext x; simp [U,or_and_right]
    have bound := card_union_le (A ∩ T) (B ∩ T)
    have total := split T ht
    rw [eq] at total
    omega
  have cap : (layer Q O 1).card ≤ 9 := by
    apply (card_le_card _).trans (inside_pair_bound lin ha hb a b meet)
    intro T ht
    obtain ⟨hq,h1⟩ := mem_filter.mp ht
    have := split T hq
    exact mem_filter.mpr ⟨hq,by change 2 ≤ (U ∩ T).card; omega⟩
  have each (T : Line) (ht : T ∈ tri Q) :
      2 + (if (O ∩ T).card = 3 then 1 else 0) =
      (O ∩ T).card + (if (O ∩ T).card = 1 then 1 else 0) := by
    have := split T ht
    have := positive T ht
    split_ifs <;> omega
  have identity := sum_congr rfl each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← Finset.card_filter] at identity
  change (tri Q).card * 2 + (layer Q O 3).card =
      ∑ T ∈ tri Q, (O ∩ T).card + (layer Q O 1).card at identity
  rw [← incidence] at identity
  have osize : O.card = 6 := by
    have := card_union_add_card_inter A B
    rw [Finset.card_compl]
    change 13 - (A ∪ B).card = 6
    omega
  exact ⟨positive,cap,identity,osize⟩

/-- At fifteen triples, a centre has degree five or more, or degree four
with at least as many single-exterior triples as wholly exterior triples. -/
theorem weighted_centre {Q : Family} (lin : Linear Q) {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q)
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1) (many : 15 ≤ count Q 3) :
    ∃ p ∈ (A ∪ B)ᶜ, 5 ≤ degree Q p ∨ (4 ≤ degree Q p ∧
      hits (layer Q (A ∪ B)ᶜ 3) p ≤ hits (layer Q (A ∪ B)ᶜ 1) p) := by
  classical
  let U := A ∪ B
  let O := Uᶜ
  obtain ⟨_,cap,identity,osize⟩ := layer_facts lin ha hb a b meet
  change (tri Q).card * 2 + (layer Q O 3).card = ∑ x ∈ O, degree Q x + (layer Q O 1).card at identity
  change O.card = 6 at osize
  change (layer Q O 1).card ≤ 9 at cap
  have ab (x) : hits (layer Q O 1) x ≤ degree Q x :=
    card_le_card (fun L hl => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2⟩)
  obtain ⟨v,hv,hv4⟩ := exterior_above lin ha hb a b meet 3 (by omega)
  have hvO : v ∈ O := mem_compl.mpr hv
  by_contra! h
  have bounds (x) (hx : x ∈ O) : degree Q x ≤ 4 ∧
      (4 ≤ degree Q x → hits (layer Q O 1) x < hits (layer Q O 3) x) := by
    have hh := h x hx
    exact ⟨by omega, fun hx4 => by simpa [O,U] using hh.2 hx4⟩
  have localLe (x) (hx : x ∈ O) : 3 * degree Q x + hits (layer Q O 1) x ≤
      12 + hits (layer Q O 3) x := by
    have := bounds x hx
    have := ab x
    omega
  have strict : 3 * degree Q v + hits (layer Q O 1) v < 12 + hits (layer Q O 3) v := by
    have := bounds v hvO
    omega
  have pressure := sum_lt_sum localLe ⟨v,hvO,strict⟩
  simp only [sum_add_distrib,← mul_sum,layer_sum,sum_const,smul_eq_mul,osize] at pressure
  change 15 ≤ (tri Q).card at many
  omega

end EFL13M33Three.Outside
