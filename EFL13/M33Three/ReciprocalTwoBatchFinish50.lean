module
public import EFL13.M33Three.ReciprocalTwoBatchColour50
@[expose] public section

namespace EFL13M33Three.Outside.Rest50
open EFL13Geometry EFL13Completion Finset
open EFL13M33Stars (decoded)
open EFL13RankSixCatalogue (line mem_line permFamily)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {Q : Family} {H F : Line}

private def token (Q : Family) (H : Line) (σ : Fin 13 ↪ Fin 13) (x : Fin 13) :=
  (matching Q H x).image (fun E => mask (E.map σ))

private theorem chooseLow (p : Profile Q H F) (lin : Linear Q) (no : Missing Q)
    {r : Code} (hr : r ∈ reps) {σ : Fin 13 ↪ Fin 13} (six : H.map σ = fixed6)
    (eq : represent (parts Q H) σ = familyCode r) :
    ∃ τ : Equiv.Perm (Fin 13), (∀ x ∈ H, τ x = σ x) ∧
      ∀ x ∈ Hᶜ, τ x ∈ fixed6ᶜ ∧ rowCode (rowAt r (τ x)) = token Q H σ x := by
  classical
  have listed : Hᶜ.image (token Q H σ) = familyCode r := by
    unfold represent parts at eq
    rw [image_image] at eq
    exact eq
  have has (x) (hx : x ∈ Hᶜ) : ∃ z, z ∈ fixed6ᶜ ∧ rowCode (rowAt r z) = token Q H σ x := by
    have hit := mem_image_of_mem (token Q H σ) hx
    rw [listed] at hit
    unfold familyCode at hit
    rw [← rows_correct r hr] at hit
    obtain ⟨w,m,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    exact ⟨z,by rw [← lowset]; exact List.mem_toFinset.mpr k,e⟩
  choose! z hz using has
  have inject : Set.InjOn z (↑Hᶜ : Set (Fin 13)) := by
    intro x m y n e
    by_contra v
    obtain ⟨M,k⟩ := card_pos.mp (show 0 < (matching Q H x).card by rw [(lowPair p lin no m).1]; decide)
    have same : token Q H σ x = token Q H σ y := by rw [← (hz x m).2,← (hz y n).2,e]
    have w : mask (M.map σ) ∈ token Q H σ y := by
      rw [← same]
      exact mem_image_of_mem (fun E : Line => mask (E.map σ)) k
    obtain ⟨N,l,e'⟩ := mem_image.mp w
    have mn : N = M := map_injective σ (mask_injective e')
    exact disjoint_left.mp ((partition p lin no).2 x m y n v) k (mn ▸ l)
  let f (x : Fin 13) := if x ∈ H then σ x else z x
  have sep (x) (hx : x ∈ H) : σ x ∈ fixed6 := by rw [← six]; exact mem_map_of_mem σ hx
  have inj : Function.Injective f := by
    intro x y e
    by_cases m : x ∈ H
    · by_cases n : y ∈ H
      · exact σ.injective (by simpa only [f,ite_eq_left m,ite_eq_left n] using e)
      simp only [f,ite_eq_left m,ite_eq_right n] at e
      exact False.elim ((mem_compl.mp (hz y (mem_compl.mpr n)).1) (e ▸ sep x m))
    by_cases n : y ∈ H
    · simp only [f,ite_eq_right m,ite_eq_left n] at e
      exact False.elim ((mem_compl.mp (hz x (mem_compl.mpr m)).1) (e.symm ▸ sep y n))
    exact inject (mem_compl.mpr m) (mem_compl.mpr n) (by simpa only [f,ite_eq_right m,ite_eq_right n] using e)
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_,?_⟩
  · intro x m
    exact ite_eq_left m
  intro x m
  change f x ∈ fixed6ᶜ ∧ rowCode (rowAt r (f x)) = token Q H σ x
  rw [show f x = z x from ite_eq_right (mem_compl.mp m)]
  exact hz x m

private theorem restore (a : Line) (x : Fin 13) :
    line (mask a ||| 2 ^ x.val) = insert x a := by
  ext u
  rw [mem_line,Nat.testBit_or,Bool.or_eq_true,bit_mask,Nat.testBit_two_pow]
  simp [or_comm,eq_comm,Fin.val_inj]

theorem restoreTriples (p : Profile Q H F) (lin : Linear Q) (no : Missing Q) :
    ∃ r ∈ reps, ∃ τ : Equiv.Perm (Fin 13), permFamily τ (tri Q) = decoded (triplesOf r) := by
  obtain ⟨r,hr,σ,six,_,eq⟩ := normalized p lin no
  obtain ⟨τ,heavy,low⟩ := chooseLow p lin no hr six eq
  refine ⟨r,hr,τ,eq_of_subset_of_card_le ?_ ?_⟩
  · intro L l
    obtain ⟨T,t,rfl⟩ := mem_image.mp l
    have sz : (T \ H).card = 1 := by
      have u := card_sdiff_add_card_inter T H
      rw [inter_comm,twoHeavy p lin no T t,(mem_filter.mp t).2] at u
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T \ H).card by omega)
    obtain ⟨xt,xh⟩ := mem_sdiff.mp hx
    let E := H ∩ T
    have rep : insert x E = T := by
      refine eq_of_subset_of_card_le (insert_subset xt inter_subset_right) ?_
      unfold E
      rw [card_insert_of_notMem (fun v => xh (mem_inter.mp v).1),twoHeavy p lin no T t,(mem_filter.mp t).2]
    have maps : E.map τ.toEmbedding = E.map σ := by
      ext y
      simp only [mem_map]
      constructor
      · rintro ⟨u,m,rfl⟩
        exact ⟨u,m,(heavy u (mem_inter.mp m).1).symm⟩
      rintro ⟨u,m,rfl⟩
      exact ⟨u,m,heavy u (mem_inter.mp m).1⟩
    obtain ⟨small,entry⟩ := low x (mem_compl.mpr xh)
    have mem : E ∈ matching Q H x :=
      mem_image.mpr ⟨T,mem_filter.mpr ⟨t,xt⟩,rfl⟩
    have hit : mask (E.map σ) ∈ rowCode (rowAt r (τ x)) := by
      rw [entry]
      exact mem_image_of_mem (fun e : Line => mask (e.map σ)) mem
    rw [← lowset] at small
    refine mem_image.mpr ⟨mask (E.map σ) ||| 2 ^ (τ x).val,
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨τ x,List.mem_toFinset.mp small,?_⟩),?_⟩
    · simp only [rowCode,mem_insert,mem_singleton] at hit
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases hit with e | e
      · exact Or.inl (by rw [e])
      exact Or.inr (by rw [e])
    rw [restore,← maps]
    change insert (τ.toEmbedding x) (E.map τ.toEmbedding) = _
    rw [← map_insert,rep]
  have size : (tri Q).card = 14 := p.size
  unfold permFamily
  rw [card_image_of_injective _ (map_injective _),size]
  unfold decoded
  exact card_image_le.trans ((List.toFinset_card_le _).trans_eq (fourteen r hr))

theorem colorable (p : Profile Q H F) (lin : Linear Q) (no : Missing Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) : Colorable Q := by
  obtain ⟨r,hr,τ,normal⟩ := restoreTriples p lin no
  obtain ⟨c,bound,proper⟩ := MaskCompletion.transfer (K := tri Q) τ (triplesOf r) lin sz
    (filter_subset _ _) (fun L m ge => mem_filter.mpr ⟨m,le_antisymm (cap _ m) ge⟩)
    normal (painted hr)
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩,?_⟩
  rintro L M ne ⟨x,xl,xm⟩ e
  exact proper _ L.property _ M.property (fun h => ne (Subtype.ext h))
    ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (congrArg Fin.val e)

end EFL13M33Three.Outside.Rest50
