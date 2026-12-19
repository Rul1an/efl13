module
public import EFL13.M33Three.FiveFlexEither
public import EFL13.M33Three.FiveFlexAny

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block}
    {f : Block → Shade} {k : ℕ} {T : Fin (k+1) → Finset Entry}

theorem bothCells (H : SparseFrame F L j)
    (D : EitherSlot (projected j F) f T) {x y : Point}
    (hx : x ∈ singleA F L) (hy : y ∈ singleA F L) (ne : x ≠ y) :
    ∃ i, ∃ z ∈ T i, ∃ d ∈ T i, z ≠ d ∧ permit F L j f x z ∧ permit F L j f y d := by
  obtain ⟨lx,rx⟩ := mem_filter.mp hx
  obtain ⟨ly,ry⟩ := mem_filter.mp hy
  obtain ⟨M,p⟩ := card_eq_one.mp rx
  obtain ⟨N,q⟩ := card_eq_one.mp ry
  obtain ⟨m,xm⟩ := mem_thru.mp (show M ∈ thru (Anc F L) x by rw [p];simp)
  obtain ⟨n,yn⟩ := mem_thru.mp (show N ∈ thru (Anc F L) y by rw [q];simp)
  have diff : cut j M ≠ cut j N := by
    intro eq
    have e := H.inj (mem_union_left _ m) (mem_union_left _ n) eq
    apply ne
    subst N
    exact card_le_one.mp (H.anc m).2.1.le _ (mem_inter.mpr ⟨xm,lx⟩) _ (mem_inter.mpr ⟨yn,ly⟩)
  obtain ⟨i,z,hz,d,hd,zd,a,b,c,g⟩ := D _ (H.member (mem_union_left _ m))
    ((H.size M).trans (H.anc m).2.2) _ (H.member (mem_union_left _ n))
    ((H.size N).trans (H.anc n).2.2) diff
  refine ⟨i,z,hz,d,hd,zd,?_,?_⟩
  · intro W h
    rw [p,mem_singleton] at h
    subst W
    exact ⟨a,b⟩
  · intro W h
    rw [q,mem_singleton] at h
    subst W
    exact ⟨c,g⟩

theorem Slots.shareEither (H : SparseFrame F L j) (K : Slots (projected j F) u f T)
    (D : EitherSlot (projected j F) f T)
    (room : (light F L).card ≤ k+2) (two : 2 ≤ (singleA F L).card) :
    ∃ R, Plan8 F L j u f R := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  obtain ⟨i,ok⟩ := bothCells H D hx hy ne
  let p := Equiv.swap 0 i
  have K' : Slots (projected j F) u f (fun t => T (p t)) :=
    ⟨fun a => K.free (p a),fun a => K.size (p a),fun a => K.pts (p a),
    fun a => K.sh (p a),fun a b z h d => p.injective (K.sep _ _ z h d),fun a => K.serves (p a)⟩
  apply K'.assignedPlan H hx hy ne _ room
  simpa [p] using ok

theorem EitherAtlas.repairOne (H : SparseFrame F L j) (table : EitherAtlas (projected j F) 2)
    (lo : 3 ≤ (light F L).card) (hi : (light F L).card ≤ 3) (two : 2 ≤ (singleA F L).card) : Colorable F := by
  have sub : light F L ⊆ L := filter_subset _ _
  have small : (L \ light F L).card ≤ 2 := by rw [card_sdiff_of_subset sub,H.five];omega
  obtain ⟨x,hx,y,hy,cover⟩ := coverTwo _ small H.five sdiff_subset
  obtain ⟨u,f,K,⟨T,slots,bonus⟩,rx,ry⟩ := table _ _ (legitimate H x hx) (legitimate H y hy)
  have every (b) (h : b ∈ L \ light F L) : Rain f (part j F L b) := by
    rcases cover _ h with rfl|rfl
    · exact rx
    exact ry
  obtain ⟨_,plan⟩ := slots.shareEither H bonus hi two
  let a := (L.equivFinOfCardEq H.five).symm
  exact plan.colourable H a (bankOfHeavy a K every)

end EFL13M33Three.Vacancy.Flex
