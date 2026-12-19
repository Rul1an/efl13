module
public import EFL13.M33Three.FiveMoreTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex.More
open EFLOuter8 EFLMask Finset LL EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block} {f : Block → Shade}
    {T : Fin 2 → Finset Entry}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem distribute (H : SparseFrame F L j) (K : Slots (projected j F) u f T)
    (duo : ∀ i, Twin (projected j F) f (T i))
    (sz : (light F L).card = 4) (four : (singleA F L).card = 4) :
    ∃ R, Plan8 F L j u f R := by
  classical
  have eq : singleA F L = light F L := eq_of_subset_of_card_le
    (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩) (by omega)
  let A := singleA F L
  let e : (Fin 2 × Bool) ≃ ↥A := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,show A = singleA F L from rfl,four]
    decide)
  have pick (i : Fin 2) : ∃ W : Bool → Entry, Function.Injective W ∧
      ∀ b, W b ∈ T i ∧ permit F L j f (e (i,b)).val (W b) := by
    have ne : (e (i,false)).val ≠ (e (i,true)).val :=
      fun h => Bool.false_ne_true (Prod.mk.inj (e.injective (Subtype.ext h))).2
    obtain ⟨x,hx,y,hy,d,px,py⟩ := splitTwin (k:=1) (T:=fun _ => T i)
      H (duo i) (e (i,false)).property (e (i,true)).property ne
    refine ⟨fun b => if b then y else x,?_,?_⟩
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact (d h).elim
      · exact (d h.symm).elim
      · rfl
    intro b
    cases b
    · exact ⟨hx,px⟩
    exact ⟨hy,py⟩
  choose W inj good using pick
  let V (t : Fin 2 × Bool) := W t.1 t.2
  have un : Function.Injective V := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change W i a = W j b at h
    have eij := K.sep i j _ (good i a).1 (h.symm ▸ (good j b).1)
    subst j
    rw [inj i h]
  let R (a : Point) : Finset Entry := if h : a ∈ A then {V (e.symm ⟨a,h⟩)} else ∅
  have find (a z) (m : z ∈ R a) : ∃ t, z = V t ∧ (e t).val = a := by
    unfold R at m
    split at m
    · next h => exact ⟨e.symm ⟨a,h⟩,mem_singleton.mp m,by rw [e.apply_symm_apply]⟩
    simp at m
  have unique (a z w) (m : z ∈ R a) (n : w ∈ R a) : z = w := by
    obtain ⟨p,rfl,t⟩ := find a z m
    obtain ⟨q,rfl,s⟩ := find a w n
    exact congrArg V (e.injective (Subtype.ext (t.trans s.symm)))
  refine ⟨R,?_,fun a _ z m w n _ => unique a z w m n,fun a _ z m w n _ => unique a z w m n,?_,?_⟩
  · intro a _ z m
    obtain ⟨⟨i,b⟩,rfl,rfl⟩ := find a z m
    exact ⟨K.free i _ (good i b).1,(good i b).2⟩
  · intro a _ b _ z m n
    obtain ⟨p,t,rfl⟩ := find a z m
    obtain ⟨q,s,rfl⟩ := find b z n
    rw [un (t.symm.trans s)]
  · intro a h
    by_cases ha : a ∈ A
    · have r1 : r F L a = 1 := (mem_filter.mp ha).2
      simp [R,ha,r1]
    have big : ¬r F L a ≤ 1 := fun q => ha (by change a ∈ singleA F L; rw [eq]; exact mem_filter.mpr ⟨h,q⟩)
    omega

theorem fourSingles (H : SparseFrame F L j)
    (table : ∀ R, ValidRow (projected j F) R → Duplex (projected j F) 1 R)
    (sz : (light F L).card = 4) (four : (singleA F L).card = 4) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card = 1 := by rw [card_sdiff_of_subset sub,H.five]; omega
  obtain ⟨a,ha⟩ := card_eq_one.mp small
  have la : a ∈ L := sdiff_subset (show a ∈ L \ light F L by rw [ha];simp)
  obtain ⟨u,f,K,⟨T,slots,duo⟩,rain⟩ := table _ (legitimate H a la)
  obtain ⟨R,plan⟩ := distribute H slots duo sz four
  apply plan.colourable H (L.equivFinOfCardEq H.five).symm
  apply bankOfHeavy _ K
  intro b h
  rw [ha,mem_singleton] at h
  rw [h]
  exact rain

end EFL13M33Three.Vacancy.Flex.More
