module
public import EFL13.M33Three.ReciprocalTwoBatchList50
@[expose] public section
namespace EFL13M33Three.Outside.Rest50
open EFL13Geometry Finset
open EFLOuter (mask img emb img_mask mask_injective)
set_option maxHeartbeats 4800000
abbrev Pairing := Finset Family

def rowCode (u : ℕ × ℕ) : Finset ℕ := {u.1,u.2}
def familyCode (r : Code) := (r.map rowCode).toFinset
def represent (P : Pairing) (σ : Fin 13 ↪ Fin 13) :=
  P.image (fun B => B.image (fun E => mask (E.map σ)))

private theorem splitCode (E G : Line) (dis : Disjoint E G) : mask E &&& mask G = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,EFLOuter.testBit_mask,EFLOuter.testBit_mask]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨a,b⟩
  obtain ⟨x,hx,rfl⟩ := mem_map.mp a
  exact disjoint_left.mp dis hx ((mem_map' Fin.valEmbedding).mp b)

variable {P : Pairing}

structure PairsOf (P : Pairing) : Prop where
  two : ∀ B ∈ P, B.card = 2
  sep : ∀ B ∈ P, ∀ E ∈ B, ∀ G ∈ B, E ≠ G → Disjoint E G
  diff : ∀ B ∈ P, ∀ D ∈ P, B ≠ D → Disjoint B D

private theorem coversAll {k : ℕ} {ls : List ℕ}
    (ok : PairsOf P) (size : P.card ≤ k) (listed : (P.biUnion id).image mask = ls.toFinset) :
    ∃ r ∈ generate k ls, P.image (fun B => B.image mask) = familyCode r := by
  induction k generalizing P ls with
  | zero =>
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    subst P
    cases ls with
    | nil => exact ⟨[],by simp [generate],by simp [familyCode]⟩
    | cons i tail =>
      have h : i ∈ ((∅ : Pairing).biUnion id).image mask := by rw [listed]; simp
      simp at h
  | succ k ih =>
    cases ls with
    | nil =>
      have empty : P = ∅ := by
        by_contra v
        obtain ⟨B,h⟩ := nonempty_iff_ne_empty.mpr v
        obtain ⟨E,e⟩ := card_pos.mp (show 0 < B.card by rw [ok.two B h];decide)
        have u : mask E ∈ (P.biUnion id).image mask :=
          mem_image_of_mem _ (mem_biUnion.mpr ⟨B,h,e⟩)
        rw [listed] at u
        simp at u
      subst P
      exact ⟨[],by simp [generate],by simp [familyCode]⟩
    | cons i tail =>
      have head : i ∈ (P.biUnion id).image mask := by rw [listed];simp
      obtain ⟨E,u,rfl⟩ := mem_image.mp head
      obtain ⟨B,b,e⟩ := mem_biUnion.mp u
      change E ∈ B at e
      obtain ⟨G,eq⟩ := card_eq_one.mp
        (show (B.erase E).card = 1 by rw [card_erase_of_mem e,ok.two _ b])
      have bg : G ∈ B.erase E := by rw [eq];simp
      obtain ⟨ge,g⟩ := mem_erase.mp bg
      have be : B = {E,G} := by rw [← eq,insert_erase e]
      have ne : mask G ≠ mask E := fun v => ge (mask_injective v)
      have gj : mask G ∈ tail := by
        have h : mask G ∈ (P.biUnion id).image mask :=
          mem_image_of_mem _ (mem_biUnion.mpr ⟨B,b,g⟩)
        rw [listed] at h
        exact (List.mem_cons.mp (List.mem_toFinset.mp h)).resolve_left ne
      have small : PairsOf (P.erase B) :=
        ⟨fun D d => ok.two D (mem_of_mem_erase d),
          fun D d => ok.sep D (mem_of_mem_erase d),
          fun D d L l => ok.diff D (mem_of_mem_erase d) L (mem_of_mem_erase l)⟩
      have old : ((P.erase B).biUnion id).image mask =
          (tail.filter (fun x => x != mask G && x != mask E)).toFinset := by
        ext n
        simp only [List.mem_toFinset,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
        constructor
        · intro h
          obtain ⟨M,m,rfl⟩ := mem_image.mp h
          obtain ⟨D,d,md⟩ := mem_biUnion.mp m
          obtain ⟨db,dp⟩ := mem_erase.mp d
          have out := disjoint_left.mp (ok.diff D dp B b db) md
          have nE : mask M ≠ mask E := fun h => out ((mask_injective h).symm ▸ e)
          have nG : mask M ≠ mask G := fun h => out ((mask_injective h).symm ▸ g)
          have prior : mask M ∈ (P.biUnion id).image mask :=
            mem_image_of_mem _ (mem_biUnion.mpr ⟨D,dp,md⟩)
          rw [listed] at prior
          exact ⟨(List.mem_cons.mp (List.mem_toFinset.mp prior)).resolve_left nE,nG,nE⟩
        rintro ⟨nt,ng,nn⟩
        have prior : n ∈ (P.biUnion id).image mask := by
          rw [listed]
          exact List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr nt))
        obtain ⟨M,m,rfl⟩ := mem_image.mp prior
        obtain ⟨D,d,md⟩ := mem_biUnion.mp m
        refine mem_image_of_mem _ (mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨?_,d⟩,md⟩)
        intro r
        subst D
        change M ∈ B at md
        rw [be] at md
        rcases mem_insert.mp md with h | h
        · exact nn (congrArg mask h)
        exact ng (congrArg mask (mem_singleton.mp h))
      obtain ⟨r,m,hr⟩ := ih small (by rw [card_erase_of_mem b];omega) old
      refine ⟨(mask E,mask G)::r,?_,?_⟩
      · rw [generate]
        exact List.mem_flatMap.mpr ⟨mask G,List.mem_filter.mpr
          ⟨gj,beq_iff_eq.mpr (splitCode E G (ok.sep _ b _ e _ g ge.symm))⟩,
          List.mem_map.mpr ⟨r,m,rfl⟩⟩
      have row : B.image mask = rowCode (mask E,mask G) := by simp [be,rowCode]
      conv_lhs => rw [← insert_erase b]
      rw [image_insert,row,hr]
      simp [familyCode]

private theorem partSub {r s : Code} (h : part r s = true) : familyCode r ⊆ familyCode s := by
  intro B b
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp b)
  obtain ⟨q,n,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p m)
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨q,n,?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq] at e
  rcases e with rfl|e
  · rfl
  rw [e]
  simp [rowCode,pair_comm]

private theorem translate (r : Code) (σ : Fin 13 ↪ Fin 13) (s : ℕ)
    (label : ∀ i, σ i = EFLOuter.pf s i)
    (eq : P.image (fun B => B.image mask) = familyCode r) :
    represent P σ = familyCode (r.map (imageRow s)) := by
  have move : (familyCode r).image (fun B => B.image (img s)) =
      familyCode (r.map (imageRow s)) := by
    ext B
    simp only [familyCode,mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨Z,⟨u,h,rfl⟩,rfl⟩
      exact ⟨_,⟨u,h,rfl⟩,by simp [rowCode,imageRow]⟩
    rintro ⟨_,⟨u,h,rfl⟩,rfl⟩
    exact ⟨_,⟨u,h,rfl⟩,by simp [rowCode,imageRow]⟩
  rw [← move,← eq,image_image]
  unfold represent
  simp only [Function.comp_def,image_image,img_mask s σ label]

private theorem atLink {rs : List Code} {links' : List (ℕ × ℕ)} {r : Code}
    (h : covers reps rs links' = true) (m : r ∈ rs) : ∃ l, allowed reps r l = true := by
  induction rs generalizing links' with
  | nil => simp at m
  | cons a t ih =>
    cases links' with
    | nil => simp [covers] at h
    | cons l q =>
      simp only [covers,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨l,h.1⟩
      exact ih h.2 m

theorem classify (ok : PairsOf P) (all : P.biUnion id = edges fixed6 fixed4)
    (size : P.card = 7) :
    ∃ r ∈ reps, ∃ σ : Fin 13 ↪ Fin 13, fixed6.map σ = fixed6 ∧ fixed4.map σ = fixed4 ∧
      represent P σ = familyCode r := by
  obtain ⟨r,m,eq⟩ := coversAll ok size.le (all ▸ maskEdges : (P.biUnion id).image mask = fixedMasks.toFinset)
  obtain ⟨⟨idx,s⟩,test⟩ := atLink dataOK m
  simp only [allowed,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨full,six⟩,four⟩,fwd⟩,back⟩ := test
  let σ := emb s full
  have label : ∀ i, σ i = EFLOuter.pf s i := fun _ => rfl
  have six' : fixed6.map σ = fixed6 := by
    apply mask_injective
    rw [← img_mask s σ label,show mask fixed6 = 63 by decide +kernel]
    exact six
  have four' : fixed4.map σ = fixed4 := by
    apply mask_injective
    rw [← img_mask s σ label,show mask fixed4 = 15 by decide +kernel]
    exact four
  have hit := (translate r σ s label eq).trans (Subset.antisymm (partSub fwd) (partSub back))
  cases hidx : reps[idx]? with
  | none =>
    rw [hidx] at hit
    obtain ⟨B,hB⟩ := card_pos.mp (show 0 < P.card by omega)
    have z := mem_image_of_mem (fun B : Family => B.image (fun E => mask (E.map σ))) hB
    change _ ∈ represent P σ at z
    simp [hit,familyCode] at z
  | some v =>
    exact ⟨v,List.mem_of_getElem? hidx,σ,six',four',by simpa only [hidx,Option.getD_some] using hit⟩

end EFL13M33Three.Outside.Rest50
