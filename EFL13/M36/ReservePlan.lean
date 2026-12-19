module
public import EFL13.M36.ReserveRows
@[expose] public section

namespace EFLM36Star
open Finset EFL13Geometry EFL13M32Pairs EFLThreeFivesM25 LL EFLM34Overlap TutteLean EFL13TriplePalette

private theorem seed_plain {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (few : (T Q).card ≤ 22) :
    ∃ c, Valid (T Q) c ∧ PairFib (T Q) c ∧ (∀ L ∈ T Q, c L < 11) := by
  classical
  have tri (L) (l : L ∈ T Q) : L.card = 3 := le_antisymm (rk _ (mem_filter.mp l).1) (mem_filter.mp l).2
  obtain ⟨p,proper,fib⟩ := triples_paired 11 (by decide) (T Q) (fun L l M m => g.linear L (mem_filter.mp l).1 M (mem_filter.mp m).1) tri few
  let c (L : EFL13Geometry.Line) := if l : L ∈ T Q then (p ⟨L,l⟩).val else 0
  have tagged (L) (l : L ∈ T Q) : c L = (p ⟨L,l⟩).val := dite_eq_left l
  have v : Valid (T Q) c := by
    refine ⟨fun L l => (tagged L l) ▸ (p ⟨L,l⟩).isLt.trans (by decide),?_⟩
    intro L l M m ne hit eq
    have gg := proper ⟨L,l⟩ ⟨M,m⟩ (fun e => ne (congrArg Subtype.val e))
      (Fin.ext ((tagged L l).symm.trans (eq.trans (tagged M m))))
    exact hit.ne_empty (disjoint_iff_inter_eq_empty.mp gg.2)
  refine ⟨c,v,?_,fun L l => (tagged L l) ▸ (p ⟨L,l⟩).isLt⟩
  intro L l M m Z z eq ez
  rcases fib ⟨L,l⟩ ⟨M,m⟩ ⟨Z,z⟩ (Fin.ext ((tagged L l).symm.trans (eq.trans (tagged M m))))
    (Fin.ext ((tagged L l).symm.trans (ez.trans (tagged Z z)))) with h | h | h <;>
    first | exact Or.inl (congrArg Subtype.val h) | exact Or.inr (Or.inl (congrArg Subtype.val h)) | exact Or.inr (Or.inr (congrArg Subtype.val h))

structure ReservePlan extends Plan where
  left : List Edge
  right : List Edge

attribute [local instance 2500] Finset.decidableDforallFinset

def matching (A : Family) : Bool :=
  decide (∀ L ∈ A, ∀ M ∈ A, L ≠ M → Disjoint L M)

private theorem matching_sound {A : Family} (h : matching A = true) :
    ∀ L ∈ A, ∀ M ∈ A, L ≠ M → Disjoint L M := by
  exact of_decide_eq_true h

def ReservePlan.ok (p : ReservePlan) : Bool :=
  let P := family p.edges
  let A := family p.left
  let B := family p.right
  let pre := decide (A ∪ B ⊆ P ∧ Disjoint A B) && matching A && matching B
  let tag := match p.tags with
    | [] => true
    | [a] => wellPlaced P a 0
    | _ => false
  (pre && tag) && rowsOK P (reservedGain A B p.tags) (A ∪ B) p.stars

theorem ReservePlan.sound {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3)
    (few : (T Q).card ≤ 21) (p : ReservePlan) (eq : P Q = family p.edges) (ok : p.ok = true) :
    EFL13Completion.Colorable Q := by
  let A := family p.left
  let B := family p.right
  obtain ⟨h,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,tag⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pr,mb⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨structural,ma⟩ := Bool.and_eq_true_iff.mp pr
  obtain ⟨sub,ab⟩ := (of_decide_eq_true structural : A ∪ B ⊆ family p.edges ∧ Disjoint A B)
  rw [← eq] at sub
  have dt : Disjoint (T Q) (A ∪ B) := by
    apply disjoint_left.mpr
    intro L t z
    have a := (mem_filter.mp t).2
    have b := (mem_filter.mp (sub z)).2
    omega
  suffices seed : ∃ c, Valid (T Q) c ∧ PairFib (T Q) c ∧ (∀ L ∈ T Q, c L < 11) ∧
      ∀ e ∈ p.tags, Shared (T Q) c e.1 e.2 by
    obtain ⟨c,v,f,sh,t⟩ := seed
    obtain ⟨d,vv,ff,gain⟩ := reserve_start v sh (matching_sound ma) (matching_sound mb)
      (dt.mono_right subset_union_left) (dt.mono_right subset_union_right) ab f _ t
    exact rows_sound g rk _ _ sub vv ff gain (eq ▸ rows)
  cases te : p.tags with
  | nil =>
    obtain ⟨c,v,f,s⟩ := seed_plain g rk (by omega)
    exact ⟨c,v,f,s,by simp⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rw [te] at tag
      obtain ⟨ne,e,lo,hi⟩ := (of_decide_eq_true tag : a.1 ≠ a.2 ∧ line a ∈ family p.edges ∧
        0+1 ≤ tdeg (family p.edges) a.1 ∧ 0+4 ≤ tdeg (family p.edges) a.2)
      rw [← eq] at e lo hi
      have td (x : Fin 13) : tdeg (P Q) x = (thru (T Q) x).card := by
        have h := split_degree g rk x
        change (thru (P Q) x).card + 2*(thru (T Q) x).card = 12 at h
        unfold tdeg
        omega
      rw [td] at lo hi
      obtain ⟨c,v,f,s,m⟩ := one_seed g rk few ne e lo hi
      exact ⟨c,v,f,s,by simpa using m⟩
    | cons b tail => rw [te] at tag; contradiction
end EFLM36Star
