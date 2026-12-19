module
public import EFL13.M33Three.ShortSpareTrace
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Walk
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q H R : Family} {c : Line → C} {x y : P}
theorem fixedColour (c : Line → Fin 6) (ok : Valid H c)
    (fresh : ({x,y} : Line) ∉ H) {z : Fin 6} (miss : z ∉ (atPt H x ∪ atPt H y).image c) :
    ∃ b : Line → Fin 6, Valid (insert {x,y} H) b ∧ b {x,y} = z ∧ ∀ T ∈ H, b T = c T := by
  let L : Line := {x,y}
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
  refine ⟨b,?_,ite_eq_left rfl,keep⟩
  intro p T ht U hu eq
  obtain ⟨mt,pt⟩ := mem_filter.mp ht
  obtain ⟨mu,pu⟩ := mem_filter.mp hu
  rcases mem_insert.mp mt with rfl|a <;> rcases mem_insert.mp mu with rfl|j
  · rfl
  · exact (apart p pt U j pu eq).elim
  · exact (apart p pu T a pt eq.symm).elim
  rw [keep T a,keep U j] at eq
  exact ok p (mem_filter.mpr ⟨a,pt⟩) (mem_filter.mpr ⟨j,pu⟩) eq


theorem spend (pair : Pairs R) (dis : Disjoint H R) (ok : Valid H c)
    {i : C} (s : Spare H R c y i) (full : 8 ≤ d R y) :
    ∃ (T : Line) (u : Line → C), T ∈ R ∧ d (R.erase T) y + 1 = d R y ∧
      Valid (insert T H) u ∧ ∀ j, i ≠ j → Spare H R c y j → Spare (insert T H) (R.erase T) u y j := by
  obtain ⟨unused,B,size,restricted⟩ := s
  obtain ⟨p,e,free⟩ : ∃ p : P, ({y,p} : Line) ∈ R ∧ i ∉ used H c p := by
    by_contra! no
    let W := atPt R y
    have other (k : W) : ∃ p : P, k.val = {y,p} := by
      obtain ⟨r,t⟩ := mem_filter.mp k.property
      have n : (k.val.erase y).card = 1 := by rw [card_erase_of_mem t,pair _ r]
      obtain ⟨p,hp⟩ := card_eq_one.mp n
      exact ⟨p,by rw [← hp,insert_erase t]⟩
    choose v hv using other
    have inj : Function.Injective v := fun a b eq => Subtype.ext (by rw [hv a,hv b,eq])
    have sub : univ.image v ⊆ B := by
      intro p hp
      obtain ⟨k,_,rfl⟩ := mem_image.mp hp
      have edge : ({y,v k} : Line) ∈ R := (hv k) ▸ (mem_filter.mp k.property).1
      exact restricted _ edge (no _ edge)
    have le := card_le_card sub
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at le
    change d R y ≤ B.card at le
    omega
  have fresh : ({y,p} : Line) ∉ H := fun m => disjoint_left.mp dis m e
  have miss : i ∉ (atPt H y ∪ atPt H p).image c := by
    intro m
    obtain ⟨T,ht,t⟩ := mem_image.mp m
    rcases mem_union.mp ht with h|h
    · exact unused (mem_image.mpr ⟨T,h,t⟩)
    exact free (mem_image.mpr ⟨T,h,t⟩)
  obtain ⟨u,hu,eq,old⟩ := fixedColour c ok fresh miss
  refine ⟨{y,p},u,e,by simpa using dec e y,hu,?_⟩
  intro j ne sj
  have prior (r) (m : j ∈ used (insert {y,p} H) u r) : j ∈ used H c r := by
    obtain ⟨T,ht,t⟩ := mem_image.mp m
    obtain ⟨inH,rt⟩ := mem_filter.mp ht
    rcases mem_insert.mp inH with rfl|a
    · exact (ne (eq.symm.trans t)).elim
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨a,rt⟩,(old _ a).symm.trans t⟩
  obtain ⟨jfree,D,ds,jh⟩ := sj
  exact ⟨fun m => jfree (prior _ m), D,ds,fun r edge m => jh _ (mem_erase.mp edge).2 (prior r m)⟩

theorem spendTwo (pair : Pairs R) (dis : Disjoint H R) (ok : Valid H c)
    {i j : C} (ij : i ≠ j) (si : Spare H R c y i) (sj : Spare H R c y j) (bound : d R y ≤ 9) :
    ∃ (F S : Family) (u : Line → C), S ⊆ R ∧ F ∪ S = H ∪ R ∧ Valid F u ∧ d S y ≤ 7 := by
  by_cases high : 8 ≤ d R y
  · obtain ⟨T,b,t,lt,hb,next⟩ := spend pair dis ok si high
    have eq : insert T H ∪ R.erase T = H ∪ R := by rw [insert_union,← union_insert,insert_erase t]
    by_cases more : 8 ≤ d (R.erase T) y
    · have apart : Disjoint (insert T H) (R.erase T) := by
        apply disjoint_left.mpr
        intro L m h
        exact disjoint_left.mp dis ((mem_insert.mp m).resolve_left (mem_erase.mp h).1) (mem_erase.mp h).2
      obtain ⟨U,u,l,le,hu,_⟩ := spend (fun _ h => pair _ (mem_erase.mp h).2) apart hb (next j ij sj) more
      exact ⟨insert U (insert T H),(R.erase T).erase U,u,(erase_subset _ _).trans (erase_subset _ _),
        by rw [insert_union,← union_insert,insert_erase l,eq],hu,by omega⟩
    exact ⟨_,_,_,erase_subset _ _,eq,hb,by omega⟩
  exact ⟨H,R,c,Subset.refl _,rfl,ok,by omega⟩
end EFL13M33Three.Outside.Regular.Walk
