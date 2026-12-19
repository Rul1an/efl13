module
public import EFL13.M33Three.FiveExtend13
@[expose] public section

namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset

/-- Add one pair, avoiding all colours of previous pairs and the original
    colours at either endpoint. The original colouring stays fixed. -/
private theorem addPairNine {H P : Family} {c : Line → Fin 9} {x y : Fin 13}
    (prev : ∃ f : Line → Fin 9, Valid (H ∪ P) f ∧ ∀ T ∈ H, f T = c T)
    (fresh : ({x,y} : Line) ∉ H ∪ P)
    (small : (used H c x ∪ used H c y).card + P.card < 9) :
    ∃ f : Line → Fin 9, Valid (H ∪ insert {x,y} P) f ∧ ∀ T ∈ H, f T = c T := by
  obtain ⟨f,ok,keep⟩ := prev
  let L : Line := {x,y}
  let U := (used H c x ∪ used H c y) ∪ P.image f
  have lt : U.card < (univ : Finset (Fin 9)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) small
  obtain ⟨i,_,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  let g (M : Line) := if M = L then i else f M
  have old (M) (m : M ∈ H ∪ P) : g M = f M :=
    ite_eq_right (fun e : M = L => fresh (e ▸ m : L ∈ H ∪ P))
  have ne (z) (l : z ∈ L) (M) (m : M ∈ H ∪ P) (zm : z ∈ M) : g L ≠ g M := by
    rw [old M m,show g L = i from ite_eq_left rfl]
    intro eq
    apply miss
    rcases mem_union.mp m with h|p
    · have u : i ∈ used H c z := mem_image.mpr
        ⟨M,mem_filter.mpr ⟨h,zm⟩,(keep M h).symm.trans eq.symm⟩
      apply mem_union_left
      simp only [L,mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · exact mem_union_left _ u
      exact mem_union_right _ u
    exact mem_union_right _ (mem_image.mpr ⟨M,p,eq.symm⟩)
  refine ⟨g,?_,fun T t => (old T (mem_union_left _ t)).trans (keep T t)⟩
  rw [union_insert]
  intro z A a B b eq
  obtain ⟨ha,za⟩ := mem_filter.mp a
  obtain ⟨hb,zb⟩ := mem_filter.mp b
  rcases mem_insert.mp ha with e|u <;> rcases mem_insert.mp hb with d|v
  · exact e.trans d.symm
  · subst A; exact (ne z za B v zb eq).elim
  · subst B; exact (ne z zb A u za eq.symm).elim
  rw [old A u,old B v] at eq
  exact ok z (mem_filter.mpr ⟨u,za⟩) (mem_filter.mpr ⟨v,zb⟩) eq

theorem threePairs {Q : Family} (x y : Fin 13) (dx : degree Q x = 3)
    (reg : ∀ z, z ≠ x → degree Q z = 4) (many : 3 ≤ (atPt (pairs Q) x).card)
    (xy : {x,y} ∈ pairs Q) (X Y : Line) (hX : X ∈ tri Q) (hY : Y ∈ tri Q)
    (px : x ∈ X) (py : y ∈ Y) (c : Line → Fin 9) (ok : Valid (tri Q) c)
    (same : c X = c Y) :
    ∃ P : Family, P ⊆ atPt (pairs Q) x ∧ P.card = 3 ∧
      ∃ f : Line → Fin 9, Valid (tri Q ∪ P) f := by
  let E := atPt (pairs Q) x
  let L : Line := {x,y}
  have l : L ∈ E := mem_filter.mpr ⟨xy,by simp [L]⟩
  have other : 1 < (E.erase L).card := by
    rw [card_erase_of_mem l]
    change 3 ≤ E.card at many
    omega
  obtain ⟨M,m,N,n,d⟩ := one_lt_card.mp other
  obtain ⟨ml,em⟩ := mem_erase.mp m
  obtain ⟨nl,en⟩ := mem_erase.mp n
  have size (K) (k : K ∈ E) := (mem_filter.mp (mem_filter.mp k).1).2
  have outside (K) (k : K ∈ E) : K ∉ tri Q := by
    intro h
    have := (mem_filter.mp h).2
    have := size K k
    omega
  have endsAt (K) (k : K ∈ E) : ∃ z, K = ({x,z} : Line) := by
    have hx := (mem_filter.mp k).2
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (size K k)
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨b,rfl⟩
    exact ⟨a,pair_comm _ _⟩
  have bound (z) : (used (tri Q) c z).card ≤ degree Q z := card_image_le
  have four (z) : (used (tri Q) c z).card ≤ 4 := by
    apply (bound z).trans
    by_cases h : z = x
    · rw [h,dx];decide
    exact (reg z h).le
  have seven (z) : (used (tri Q) c x ∪ used (tri Q) c z).card ≤ 7 :=
    (card_union_le _ _).trans (Nat.add_le_add ((bound x).trans dx.le) (four z))
  have six : (used (tri Q) c x ∪ used (tri Q) c y).card ≤ 6 := by
    have pos : 0 < (used (tri Q) c x ∩ used (tri Q) c y).card :=
      card_pos.mpr ⟨c Y,mem_inter.mpr
        ⟨mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,px⟩,same⟩,
         mem_image.mpr ⟨Y,mem_filter.mpr ⟨hY,py⟩,rfl⟩⟩⟩
    have := card_union_add_card_inter (used (tri Q) c x) (used (tri Q) c y)
    have := bound x
    have := four y
    omega
  obtain ⟨u,rfl⟩ := endsAt M em
  obtain ⟨v,rfl⟩ := endsAt N en
  have start : ∃ f : Line → Fin 9, Valid (tri Q ∪ (∅ : Family)) f ∧
      ∀ T ∈ tri Q, f T = c T := ⟨c,by simpa using ok,fun _ _ => rfl⟩
  have first := addPairNine (x := x) (y := u) start
    (by simpa using outside _ em) (by rw [card_empty]; have := seven u; omega)
  have second := addPairNine (x := x) (y := v) first
    (by simp [outside _ en,Ne.symm d]) (by rw [card_insert_of_notMem (by simp),card_empty]; have := seven v; omega)
  let P : Family := {{x,v},{x,u}}
  have count : P.card = 2 := by simp [P,Ne.symm d]
  have no : L ∉ P := by simp [P,Ne.symm ml,Ne.symm nl]
  have final := addPairNine (x := x) (y := y) (P := P) second
    (fun h => (mem_union.mp h).elim (outside _ l) no) (by omega)
  obtain ⟨f,valid,_⟩ := final
  refine ⟨insert L P,?_,by rw [card_insert_of_notMem no,count],f,valid⟩
  exact insert_subset l (insert_subset en (singleton_subset_iff.mpr em))

end EFL13M33Three.Outside.Regular
