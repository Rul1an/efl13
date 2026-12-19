module
public import EFL13.M33Three.ShortWalkStep
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {H R : Family} {x y : P}

theorem shift (edge : ({x,y} : Line) ∈ R) (fresh : ({x,y} : Line) ∉ H) (room : Room H R) :
    Room (insert {x,y} H) (R.erase {x,y}) := by
  intro p
  have eq := dec edge p
  rw [inc fresh]
  obtain ⟨le,two,three⟩ := room p
  split at eq <;> rename_i cond
  · rw [ite_eq_left cond]; omega
  rw [ite_eq_right cond]; omega

theorem paint (c : Line → Fin 6) (ok : Valid H c)
    (fresh : ({x,y} : Line) ∉ H) (room : d H x + d H y < 6) :
    ∃ b : Line → Fin 6, Valid (insert {x,y} H) b ∧ ∀ T ∈ H, b T = c T := by
  let L : Line := {x,y}
  obtain ⟨z,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show ((atPt H x ∪ atPt H y).image c).card < (univ : Finset (Fin 6)).card by
      rw [card_univ,Fintype.card_fin]; exact (card_image_le.trans (card_union_le _ _)).trans_lt room)
  let b := fun T => if T = L then z else c T
  have keep (T) (ht : T ∈ H) : b T = c T :=
    ite_eq_right (fun e : T = L => fresh (show L ∈ H from e ▸ ht))
  have apart (p : P) (pl : p ∈ L) (T) (ht : T ∈ H) (pt : p ∈ T) : b L ≠ b T := by
    rw [keep _ ht,show b L = z from ite_eq_left rfl]
    intro e
    apply miss
    refine mem_image.mpr ⟨T,mem_union.mpr ?_,e.symm⟩
    simp only [L,mem_insert,mem_singleton] at pl
    rcases pl with rfl|rfl
    · exact .inl (mem_filter.mpr ⟨ht,pt⟩)
    · exact .inr (mem_filter.mpr ⟨ht,pt⟩)
  refine ⟨b,?_,keep⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_insert.mp mt with rfl|a <;> rcases mem_insert.mp mu with rfl|j
  · rfl
  · exact (apart p pt U j pu eq).elim
  · exact (apart p pu T a pt eq.symm).elim
  rw [keep T a,keep U j] at eq
  exact ok p (mem_filter.mpr ⟨a,pt⟩) (mem_filter.mpr ⟨j,pu⟩) eq

theorem last (pair : Pairs R) (small : ∀ p, d R p ≤ 7) (thin : Thin R)
    (c : Line → Fin 6) (ok : Valid H c) :
    ∃ f : Line → Fin 13, Valid (H ∪ R) f ∧ ∀ T ∈ H, (f T).val = (c T).val := by
  have parent (p : P) : ∃ q : P, ∀ r : P, ({p,r} : Line) ∈ R → d R p = 7 → d R r = 7 → r = q := by
    by_cases h : ∃ q : P, ({p,q} : Line) ∈ R ∧ d R q = 7
    · obtain ⟨q,pq,dq⟩ := h
      exact ⟨q,fun r pr dp dr => thin p r q dp dr dq pr pq⟩
    exact ⟨p,fun r pr _ dr => (h ⟨r,pr,dr⟩).elim⟩
  choose v hv using parent
  obtain ⟨b,hb⟩ := forest (C:=Fin 7) R pair (fun p => by rw [Fintype.card_fin]; exact small p)
    (fun _ => 0) v (by
      intro p q e dp dq _
      rw [Fintype.card_fin] at dp dq
      exact hv p q e dp dq)
  let a := fun T => (⟨(c T).val,by have := (c T).isLt; omega⟩ : Fin 13)
  let w := fun T => (⟨6+(b T).val,by have := (b T).isLt; omega⟩ : Fin 13)
  refine ⟨fun T => if T ∈ H then a T else w T,?_,fun T ht => by simp [ht,a]⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  have he := congrArg Fin.val eq
  dsimp only at he
  split at he <;> split at he <;> simp only [a,w] at he
  · rename_i h j
    exact ok p (mem_filter.mpr ⟨h,pt⟩) (mem_filter.mpr ⟨j,pu⟩) (Fin.ext he)
  · have := (c T).isLt; omega
  · have := (c U).isLt; omega
  rename_i h j
  exact hb p (mem_filter.mpr ⟨(mem_union.mp mt).resolve_left h,pt⟩)
    (mem_filter.mpr ⟨(mem_union.mp mu).resolve_left j,pu⟩) (Fin.ext (Nat.add_left_cancel he))

theorem walk (pair : Pairs R) (dis : Disjoint H R) (room : Room H R) (f : Framed R)
    (many : 5 ≤ (ready H).card) (c : Line → Fin 6) (ok : Valid H c) :
    ∃ b : Line → Fin 13, Valid (H ∪ R) b ∧ ∀ T ∈ H, (b T).val = (c T).val := by
  induction R using Finset.strongInductionOn generalizing H c with
  | _ R ih =>
    by_cases more : ∃ p, d R p = 8
    · obtain ⟨x,y,e,dx,hy,fr⟩ := step pair room f many more
      have fresh : ({x,y} : Line) ∉ H := fun h => disjoint_left.mp dis h e
      have hx := (room x).2.1 dx
      obtain ⟨u,hu,keep⟩ := paint c ok fresh (by omega)
      have apart : Disjoint (insert {x,y} H) (R.erase {x,y}) := by
        apply disjoint_left.mpr
        intro T mt mr
        obtain ⟨ne,r⟩ := mem_erase.mp mr
        exact disjoint_left.mp dis ((mem_insert.mp mt).resolve_left ne) r
      obtain ⟨b,hb,k⟩ := ih _ (erase_ssubset e) (fun _ h => pair _ (mem_erase.mp h).2)
        apart (shift e fresh room) fr (many.trans (ready_inc fresh hx)) u hu
      have eq : insert {x,y} H ∪ R.erase {x,y} = H ∪ R := by
        rw [insert_union,← union_insert,insert_erase e]
      rw [eq] at hb
      exact ⟨b,hb,fun T h => (k _ (mem_insert_of_mem h)).trans (congrArg Fin.val (keep T h))⟩
    push Not at more
    exact last pair (fun p => by have := (room p).1; have := more p; omega) (f.thin pair) c ok
end EFL13M33Three.Outside.Regular.Walk
