module
public import EFL13.M33Three.ReciprocalTwoBatchCoreStep
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion Walk8 Fork7 Mono39
open EFL13M33Three.Vacancy (outer deg)
open EFL13Geometry (Family count)
set_option maxHeartbeats 4200000

def DirectBank (d : ℕ) (source : Layer) : Prop :=
  ∀ t ∈ source, ∀ T, Stripe3.Listed T t → (∀ M ∈ T, M.card = 3) →
  ∀ R : Rows4, ValidRows T R → Antitone (fun i => (R i).card) → mass R = d →
  Nonempty (OddTwo.Plan firstNine T R)

theorem Quad.viaDirect {F : Family} {L : Line}
    (S : Quad F L) {s t0 : ℕ} {source : Layer}
    (total : count F 3 = t0) (n : (outer F L).card = s)
    (stage : Stage F L s source) (bank : DirectBank (t0-s) source) : Colorable F := by
  obtain ⟨t,g,σ,y,lab⟩ := stage _ (Subset.rfl : outer F L ⊆ outer F L) n
  have ls : Stripe3.Listed (send σ (outer F L)) t := by
    simpa only [Stripe3.Listed,reprOf,send,image_image,Function.comp_def] using lab
  obtain ⟨P⟩ := S.order
  let R (i : Fin 4) := send σ (P.R i)
  have rows (i : Fin 4) : Row firstNine (R i) := y ▸ (P.edge S i).sendTo σ
  have sub (i : Fin 4) : R i ⊆ net firstNine (send σ (outer F L)) := by
    intro e h
    obtain ⟨M,m,rfl⟩ := mem_image.mp h
    rw [← y]
    exact inNet_send σ (S.onRows P i m)
  have dis (i j : Fin 4) (ne : i ≠ j) := send_apart σ (P.apart S ne)
  have size (i : Fin 4) : (R i).card = r F L (P.anchor i).val := by
    unfold R
    rw [send_size,P.size S]
  have cnt : mass R = (Anc F L).card := by
    have eq : (∑ i, (R i).card) = ∑ x ∈ L, r F L x := by
      refine sum_bij (fun i _ => (P.anchor i).val) (fun i _ => (P.anchor i).property)
        (fun i _ j _ e => P.anchor.injective (Subtype.ext e)) ?_ (fun i _ => size i)
      exact fun x hx => ⟨P.index x,mem_univ _,P.back x hx⟩
    have tally : (∑ x ∈ L, r F L x) = (Anc F L).card := by
      simpa only [one_mul,deg,r] using Vacancy.doubleCount (Anc F L) L 1
        (fun _ hm => (S.anc hm).2.1)
    exact eq.trans tally
  have tr : ∀ M ∈ send σ (outer F L), M.card = 3 := by
    intro M m
    obtain ⟨N,h,rfl⟩ := mem_image.mp m
    rw [card_map]
    exact (mem_filter.mp h).2
  have tally := S.tally
  have sorted : Antitone (fun i => (R i).card) := by
    intro i j ij
    simp only [size]
    exact P.sorted ij
  have lift : Nonempty (OddTwo.Plan ((outside L).map σ) (send σ (outer F L)) R) := by
    rw [y]
    exact bank t g _ ls tr R ⟨rows,sub,dis⟩ sorted (by omega)
  obtain ⟨D⟩ := lift
  obtain ⟨D'⟩ := OddTwo.Plan.pull (A := P.R) (σ := σ) D
  exact D'.finish S

def MixedBank (t s : ℕ) (source : Layer) : Prop :=
  DirectBank (t-s) source ∨ MaxBank s source

theorem Quad.viaMixed {F : Family} {L : Line}
    (S : Quad F L) {s t : ℕ} {source : Layer}
    (lim : t ≤ 17) (total : count F 3 = t) (n : (outer F L).card = s)
    (stage : Stage F L s source) (bank : MixedBank t s source) : Colorable F := by
  rcases bank with direct|large
  · exact S.viaDirect total n stage direct
  exact S.viaOddMax (by omega) n stage large

theorem junctionBounds : ∀ v ∈ junctions, 2 ≤ v.2 ∧ v.2 ≤ 6 ∧
    (v.2 = 2 → v.1 ≤ 13) ∧ (v.2 = 3 → v.1 ≤ 16) := by
  decide +kernel

theorem mixedOdd {t : ℕ} (ht : t ≤ 17)
    (two : t ≤ 13 → OddTwo.Cover (t-2)) (three : t ≤ 16 → MixedBank t 3 c3)
    (four : MixedBank t 4 lev4) (five : MixedBank t 5 lev5) (six : MixedBank t 6 lev6)
    {F : Family} {L : Line} (S : Quad F L) (total : count F 3 = t) : Colorable F := by
  by_contra fail
  obtain ⟨meet,mem⟩ := reduced_cross S (by omega) fail
  obtain ⟨lo,hi,h2,h3⟩ := junctionBounds _ mem
  change 2 ≤ (outer F L).card at lo
  change (outer F L).card ≤ 6 at hi
  have cases : (outer F L).card = 2 ∨ (outer F L).card = 3 ∨ (outer F L).card = 4 ∨
      (outer F L).card = 5 ∨ (outer F L).card = 6 := by omega
  have lower := S.many
  apply fail
  rcases cases with n|n|n|n|n
  · exact OddTwo.close (n := t-2) S n (colliding meet) (by omega) (two (total ▸ h2 n))
  · exact S.viaMixed ht total n (retainCross (stage3 S) n (colliding meet)) (three (total ▸ h3 n))
  · exact S.viaMixed ht total n (stage4 S) four
  · exact S.viaMixed ht total n (stage5 S) five
  exact S.viaMixed ht total n (stage6 S) six

end EFL13M33Three.QuadNine
