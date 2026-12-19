module
public import EFL13.M33Three.FiveFlexBonus
public import EFL13.M33Three.FiveFlexHeavy
public import EFL13.M33Three.FiveFlexTwin

@[expose] public section
namespace EFL13M33Three.Vacancy.Flex
open Finset LL EFLOuter8 EFL13Completion
variable {F : Finset Line} {L : Line} {j : Pt ↪ Point} {u : Block}
    {f : Block → Shade} {k : ℕ} {T : Fin (k+1) → Finset Entry}

theorem doubleCell (H : SparseFrame F L j)
    (K : Slots (projected j F) u f T) (D : Bonus (projected j F) f T) {x y : Point}
    (hx : x ∈ singleA F L) (hy : y ∈ singleA F L) :
    ∃ i, ∃ z ∈ T i, ∃ d ∈ T i, z ≠ d ∧ permit F L j f x z ∧ permit F L j f y d := by
  obtain ⟨lx,rx⟩ := mem_filter.mp hx
  obtain ⟨ly,ry⟩ := mem_filter.mp hy
  obtain ⟨M,p⟩ := card_eq_one.mp rx
  obtain ⟨N,q⟩ := card_eq_one.mp ry
  obtain ⟨m,xm⟩ := mem_thru.mp (show M ∈ thru (Anc F L) x by rw [p];simp)
  obtain ⟨n,yn⟩ := mem_thru.mp (show N ∈ thru (Anc F L) y by rw [q];simp)
  obtain ⟨i,z,hz,w,hw,d,a,b,e,g⟩ := D _ (H.member (mem_union_left _ m))
    ((H.size M).trans (H.anc m).2.2)
  obtain ⟨v,hv,o,c⟩ := K.serves i _ (H.member (mem_union_left _ n))
    ((H.size N).trans (H.anc n).2.2)
  have yes : permit F L j f y v := by
    intro W h
    rw [q,mem_singleton] at h
    subst W
    exact ⟨o,c⟩
  by_cases same : z=v
  · refine ⟨i,w,hw,v,hv,fun h => d (same.trans h.symm),?_,yes⟩
    intro W h
    rw [p,mem_singleton] at h
    subst W
    exact ⟨e,g⟩
  refine ⟨i,z,hz,v,hv,same,?_,yes⟩
  intro W h
  rw [p,mem_singleton] at h
  subst W
  exact ⟨a,b⟩

theorem Slots.assignedPlan (H : SparseFrame F L j) (K : Slots (projected j F) u f T)
    {x y : Point} (hx : x ∈ singleA F L) (hy : y ∈ singleA F L) (ne : x ≠ y)
    (pick2 : ∃ z ∈ T 0, ∃ d ∈ T 0, z ≠ d ∧ permit F L j f x z ∧ permit F L j f y d)
    (room : (light F L).card ≤ k+2) :
    ∃ R, Plan8 F L j u f R := by
  classical
  obtain ⟨zx,tx,zy,ty,neq,px,py⟩ := pick2
  let I := light F L
  let A := I \ {x,y}
  have ax : r F L x = 1 := (mem_filter.mp hx).2
  have ay : r F L y = 1 := (mem_filter.mp hy).2
  have sub : ({x,y} : Line) ⊆ I := insert_subset_iff.mpr ⟨mem_filter.mpr
    ⟨(mem_filter.mp hx).1,ax.le⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hy).1,ay.le⟩)⟩
  have le : Fintype.card ↥A ≤ k := by
    rw [Fintype.card_coe,show A = I \ {x,y} from rfl,card_sdiff_of_subset sub,card_pair ne]
    change I.card ≤ k+2 at room
    omega
  let ix (a : ↥I) : Fin (k+1) := if h : a.val ∈ A then
    (Fin.castLE le (Fintype.equivFin ↥A ⟨a.val,h⟩)).succ else 0
  have eq0 (a : ↥I) (h : a.val ∉ A) : ix a = 0 := by simp [ix,h]
  have alt (a : ↥I) (h : a.val ∉ A) : a.val = x ∨ a.val = y := by
    by_cases e : a.val = x
    · exact Or.inl e
    exact Or.inr (by by_contra v; exact h (mem_sdiff.mpr ⟨a.property,by simp [e,v]⟩))
  have pick (a : ↥I) : ∃ W ⊆ T (ix a),
      (∀ z ∈ W, permit F L j f a.val z) ∧ 3 ≤ 2*r F L a.val + W.card ∧
        (∀ z ∈ W, (a.val = x → z = zx) ∧ (a.val = y → z = zy)) := by
    by_cases h : a.val ∈ A
    case neg =>
      rw [eq0 a h]
      rcases alt a h with e|e
      · rw [e]
        refine ⟨{zx},singleton_subset_iff.mpr tx,?_,?_,?_⟩
        · simpa using px
        · rw [ax,card_singleton]
        · simp [ne]
      · rw [e]
        refine ⟨{zy},singleton_subset_iff.mpr ty,?_,?_,?_⟩
        · simpa using py
        · rw [ay,card_singleton]
        · simp [Ne.symm ne]
    have nx : a.val ≠ x := fun e => (mem_sdiff.mp h).2 (by simp [e])
    have ny : a.val ≠ y := fun e => (mem_sdiff.mp h).2 (by simp [e])
    have le : r F L a.val ≤ 1 := (mem_filter.mp a.property).2
    by_cases zero : r F L a.val=0
    · refine ⟨_,subset_rfl,?_,by rw [K.size];omega,by simp [nx,ny]⟩
      intro z _ M hm
      exact ((card_pos.mpr ⟨M,hm⟩ : 0 < (thru (Anc F L) a.val).card).ne' zero).elim
    have one : (thru (Anc F L) a.val).card = 1 := (show r F L a.val = 1 by omega)
    obtain ⟨M,e⟩ := card_eq_one.mp one
    have anc : M ∈ Anc F L := (mem_thru.mp
      (show M ∈ thru (Anc F L) a.val by rw [e];simp)).1
    obtain ⟨z,hz,off,diff⟩ := K.serves (ix a) _ (H.member (mem_union_left _ anc))
      ((H.size M).trans (H.anc anc).2.2)
    refine ⟨{z},singleton_subset_iff.mpr hz,?_,by rw [card_singleton];omega,by simp [nx,ny]⟩
    intro w hw N hn
    rw [e,mem_singleton] at hn
    rw [mem_singleton] at hw
    subst w N
    exact ⟨off,diff⟩
  choose W subW ok size pin using pick
  let R (a : Point) := if h : a ∈ I then W ⟨a,h⟩ else ∅
  have find (a z) (m : z ∈ R a) :
      ∃ h : a ∈ I, z ∈ T (ix ⟨a,h⟩) ∧ permit F L j f a z := by
    unfold R at m
    split at m
    · next h => exact ⟨h,subW _ m,ok _ _ m⟩
    simp at m
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro a _ z m
    obtain ⟨_,q,s⟩ := find a z m
    exact ⟨K.free _ _ q,s⟩
  · intro a _ z m w d h
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨_,p,_⟩ := find a w d
    exact K.pts (ix ⟨a,ha⟩) _ q _ p h
  · intro a _ z m w d h
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨_,p,_⟩ := find a w d
    exact K.sh (ix ⟨a,ha⟩) _ q _ p h
  · intro a _ b _ z m d
    obtain ⟨ha,q,_⟩ := find a z m
    obtain ⟨hb,p,_⟩ := find b z d
    have e := K.sep (ix ⟨a,ha⟩) (ix ⟨b,hb⟩) _ q p
    by_cases ca : a ∈ A
    · by_cases cb : b ∈ A
      · simp only [ix,ca,cb,↓reduceDIte,Fin.succ_inj] at e
        have eq : (⟨a,ca⟩ : ↥A) = ⟨b,cb⟩ :=
          (Fintype.equivFin ↥A).injective (Fin.ext (congrArg (fun t : Fin k => t.val) e))
        exact congrArg Subtype.val eq
      simp [ix,ca,cb] at e
    by_cases cb : b ∈ A
    · have h := e.symm
      simp [ix,ca,cb] at h
    have sx := pin ⟨a,ha⟩ z (by simpa only [R,ha,↓reduceDIte] using m)
    have sy := pin ⟨b,hb⟩ z (by simpa only [R,hb,↓reduceDIte] using d)
    change (a=x → z=zx) ∧ (a=y → z=zy) at sx
    change (b=x → z=zx) ∧ (b=y → z=zy) at sy
    have da : a=x ∨ a=y := alt ⟨a,ha⟩ ca
    have db : b=x ∨ b=y := alt ⟨b,hb⟩ cb
    rcases da with e|e <;> rcases db with v|v
    · exact e.trans v.symm
    · exact (neq ((sx.1 e).symm.trans (sy.2 v))).elim
    · exact (neq ((sy.1 v).symm.trans (sx.2 e))).elim
    · exact e.trans v.symm
  · intro a ha
    by_cases h : a ∈ I
    · simpa only [R,h,↓reduceDIte] using size ⟨a,h⟩
    have : ¬r F L a ≤ 1 := fun q => h (mem_filter.mpr ⟨ha,q⟩)
    omega

theorem Slots.shareAny (H : SparseFrame F L j) (K : Slots (projected j F) u f T)
    (D : Bonus (projected j F) f T)
    (room : (light F L).card ≤ k+2) (two : 2 ≤ (singleA F L).card) :
    ∃ R, Plan8 F L j u f R := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  obtain ⟨i,ok⟩ := doubleCell H K D hx hy
  let p := Equiv.swap 0 i
  have K' : Slots (projected j F) u f (fun t => T (p t)) :=
    ⟨fun a => K.free (p a),fun a => K.size (p a),fun a => K.pts (p a),
    fun a => K.sh (p a),fun a b z h d => p.injective (K.sep _ _ z h d),fun a => K.serves (p a)⟩
  apply K'.assignedPlan H hx hy ne _ room
  simpa [p] using ok

end EFL13M33Three.Vacancy.Flex
