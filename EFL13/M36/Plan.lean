module
public import EFL13.M36.OverlapPlans
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap

structure Plan where
  edges : List Edge
  tags : List Edge
  stars : List (Fin 13)

def wellPlaced (P : Family) (a : Edge) (i : Nat) : Bool :=
  decide (a.1 ≠ a.2 ∧ line a ∈ P ∧ i+1 ≤ tdeg P a.1 ∧ i+4 ≤ tdeg P a.2)

def Plan.ok (p : Plan) : Bool :=
  let P := family p.edges
  match p.tags with
  | [] => rowsOK P (fun _ _ => 0) ∅ p.stars
  | [a] => wellPlaced P a 0 && rowsOK P (gainAt [a]) ∅ p.stars
  | [a,b] => wellPlaced P a 0 && wellPlaced P b 1 && rowsOK P (gainAt [a,b]) ∅ p.stars
  | _ => false

theorem Plan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 21) (p : Plan) (eq : P Q = family p.edges) (ok : p.ok = true) :
    EFL13Completion.Colorable Q := by
  obtain ⟨es,tags,xs⟩ := p
  have td (x : Fin 13) : tdeg (P Q) x = (thru (T Q) x).card := by
    have d := split_degree g rk x
    change (thru (P Q) x).card + 2*(thru (T Q) x).card = 12 at d
    unfold tdeg
    omega
  have test (a : Edge) (i : Nat) (h : wellPlaced (family es) a i = true) :
      a.1 ≠ a.2 ∧ line a ∈ P Q ∧ i+1 ≤ (thru (T Q) a.1).card ∧ i+4 ≤ (thru (T Q) a.2).card := by
    change P Q = family es at eq
    rw [← eq] at h
    simpa only [td] using (of_decide_eq_true h :
      a.1 ≠ a.2 ∧ line a ∈ P Q ∧ i+1 ≤ tdeg (P Q) a.1 ∧ i+4 ≤ tdeg (P Q) a.2)
  cases tags with
  | nil =>
    apply plain_plan g rk (by omega) xs
    rw [eq]
    exact ok
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨ha,rr⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ne,e,l,h⟩ := test a 0 ha
      exact one_plan g rk few a ne e l h _ (eq ▸ rr)
    | cons b tail =>
      cases tail with
      | nil =>
        obtain ⟨sel,rr⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp sel
        obtain ⟨ne,e,l,h⟩ := test a 0 sa
        obtain ⟨nf,f,m,j⟩ := test b 1 sb
        exact two_plan g rk (by omega) a b ne nf e f l h m j _ (eq ▸ rr)
      | cons z zs => contradiction

end EFLM36Star
