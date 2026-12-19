module
public import EFL13.M33Three.Cost127Choose
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

variable {v w : Fin 13}

theorem last_low (d : Data Q) (px : Pure Q x) (py : Pure Q y) (xy : x ≠ y)
    (lv : v ∈ low Q 2) (lw : w ∈ low Q 2) (vw : v ≠ w)
    (m : A ∈ mixed Q) (n : B ∈ mixed Q) (va : v ∈ A) (wb : w ∈ B) :
    ∃ z, [x,y,v,w,z].toFinset = low Q 2 := by
  have xv : x ≠ v := by rintro rfl; exact miss_pure d m px va
  have xw : x ≠ w := by rintro rfl; exact miss_pure d n px wb
  have yv : y ≠ v := by rintro rfl; exact miss_pure d m py va
  have yw : y ≠ w := by rintro rfl; exact miss_pure d n py wb
  let S : Line := {x,y,v,w}
  have sub : S ⊆ low Q 2 := insert_subset px.1 (insert_subset py.1 (insert_subset lv
    (singleton_subset_iff.mpr lw)))
  have four : S.card = 4 := by
    unfold S
    rw [card_insert_of_notMem (by simp [xy,xv,xw]),card_insert_of_notMem (by simp [yv,yw]),card_pair vw]
  obtain ⟨z,eq⟩ := card_eq_one.mp (show (low Q 2 \ S).card = 1 by rw [card_sdiff_of_subset sub,d.sizes.1,four])
  refine ⟨z,?_⟩
  have g : low Q 2 = insert z S := by rw [← singleton_union,← eq,sdiff_union_of_subset sub]
  ext; simp [g,S]; tauto

theorem label (d : Data Q) (ns hs ls : List (Fin 13)) (nn : ns.length = 3)
    (nh : hs.length = 5) (nl : ls.length = 5)
    (n : ns.toFinset = normal Q) (h : hs.toFinset = low Q 4) (l : ls.toFinset = low Q 2) :
    ∃ σ : Equiv.Perm (Fin 13), ns.map σ = [0,1,2] ∧ hs.map σ = [3,4,5,6,7] ∧
        ls.map σ = [8,9,10,11,12] := by
  let xs := ns ++ (hs ++ ls)
  have size : xs.length = 13 := by simp [xs,nn,nh,nl]
  have all : xs.toFinset = univ := by
    have histo := d.histogram
    simp only [hist,Prod.mk.injEq] at histo
    apply eq_univ_of_forall
    intro p
    have := d.top p
    have notLow (k) (e : (low Q k).card = 0) : degree Q p ≠ k := by
      intro eq
      have := card_pos.mpr (show (low Q k).Nonempty from ⟨p,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
      omega
    have := notLow _ histo.1
    have := notLow _ histo.2.1
    simp only [xs,List.toFinset_append,n,h,l,mem_union,normal,low,mem_filter,mem_univ,true_and]
    omega
  have nd : xs.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m:=(xs : Multiset (Fin 13)))).mp
    (by change xs.toFinset.card = xs.length; rw [all,size,card_univ,Fintype.card_fin])
  obtain ⟨σ,eq⟩ := Zero.name_list _ [0,1,2,3,4,5,6,7,8,9,10,11,12] nd (by decide) size
  simp only [xs,List.map_append] at eq
  have ln : (ns.map σ).length = 3 := by simp [nn]
  have lh : (hs.map σ).length = 5 := by simp [nh]
  have a := congrArg (List.take 3) eq
  have b := congrArg (List.drop 3) eq
  rw [← ln,List.take_left,ln] at a
  rw [← ln,List.drop_left,ln] at b
  have c := congrArg (List.take 5) b
  have e := congrArg (List.drop 5) b
  rw [← lh,List.take_left,lh] at c
  rw [← lh,List.drop_left,lh] at e
  exact ⟨σ,a,c,e⟩
end EFL13M33Three.Outside.Regular.Cost127
