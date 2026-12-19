module
public import EFL13.M33Three.NineMatchOptions
public import EFL13.M33Three.NineMatchMate
@[expose] public section

namespace EFL13M33Three.NineMatch
open EFL13M33Stars EFL13Geometry EFL13RankSixCatalogue Outside Finset

private def outsideEquiv : Fin 6 ≃ ↥exterior where
  toFun i := ⟨SixAB.outsidePt i,(by decide +kernel : ∀ i : Fin 6, SixAB.outsidePt i ∈ exterior) i⟩
  invFun x := ⟨x.val.val-7,by omega⟩
  left_inv i := by apply Fin.ext; simp [SixAB.outsidePt]
  right_inv x := by
    have low := (by decide +kernel : ∀ p : Fin 13, p ∈ exterior → 7 ≤ p.val) x.val x.property
    apply Subtype.ext
    apply Fin.ext
    change 7 + (x.val.val-7) = x.val.val
    omega

private theorem choices_map (j : Nat) (p : Pairing) (f : Nat × Nat → Nat)
    (ok : ∀ b ∈ p, f b ∈ options j b) : p.map f ∈ choices j p := by
  induction p with
  | nil => simp [choices]
  | cons b tail ih =>
    exact List.mem_flatMap.mpr ⟨f b,ok _ List.mem_cons_self,
      List.mem_map.mpr ⟨tail.map f,ih (fun c h => ok c (List.mem_cons_of_mem _ h)),rfl⟩⟩

/-- After normalization of the two quads and six AB triples, all the other triples
are encoded by one admissible choice, and every mask encodes a real line. -/
theorem matching_cover {Q M : Family} (lin : Linear Q) {j : Nat} (rep : j ∈ SixAB.reps)
    (base : decoded (SixAB.anchors j) ⊆ Q) (sub : M ⊆ Q)
    (three : ∀ T ∈ M, T.card = 3) (two : ∀ T ∈ M, (exterior ∩ T).card = 2)
    (one : ∀ p ∈ exterior, hits M p = 1) :
    ∃ p ∈ pairings (List.range 6), ∃ add ∈ choices j p, decoded add = M := by
  classical
  obtain ⟨mate,inv,free,edge⟩ := physical_mates M exterior two one
  let v := outsideEquiv
  let g (i : Fin 6) := v.symm (mate (v i))
  have ginv (i : Fin 6) : g (g i) = i := by simp [g,inv]
  have gfree (i : Fin 6) : g i ≠ i := by
    intro eq
    have m := congrArg v eq
    exact free (v i) (by simpa [g] using m)
  let gn (x : Nat) := if h : x < 6 then (g ⟨x,h⟩).val else x
  have act (i : Fin 6) : gn i.val = (g i).val := by simp [gn,i.isLt]
  obtain ⟨p,hp,legal,cover⟩ := pairings_complete (List.range 6) gn List.nodup_range
    (fun x hx => by
      let i : Fin 6 := ⟨x,List.mem_range.mp hx⟩
      exact List.mem_range.mpr ((act i) ▸ (g i).isLt))
    (fun x hx => by
      let i : Fin 6 := ⟨x,List.mem_range.mp hx⟩
      change gn (gn i.val) = i.val
      rw [act,act,ginv])
    (fun x hx eq => by
      let i : Fin 6 := ⟨x,List.mem_range.mp hx⟩
      exact gfree i (Fin.ext ((act i).symm.trans eq)))
  have chooseMask (b : Nat × Nat) (hb : b ∈ p) :
      ∃ n ∈ options j b, line n ∈ M ∧
        ∀ x : Fin 6, b.1 = x.val ∨ b.2 = x.val → SixAB.outsidePt x ∈ line n := by
    obtain ⟨hx,hy⟩ := legal b hb
    let x : Fin 6 := ⟨b.1,List.mem_range.mp hx⟩
    let y := g x
    have valY : b.2 = y.val := hy.trans (act x)
    have opposite : mate (v x) = v y := (v.apply_symm_apply _).symm
    obtain ⟨T,ht,points⟩ := edge (v x)
    rw [opposite] at points
    change exterior ∩ T = {SixAB.outsidePt x,SixAB.outsidePt y} at points
    obtain ⟨n,opt,eq⟩ := option_of_line lin rep base (sub ht) (three _ ht) (Ne.symm (gfree x)) points
    have pair : b = (x.val,y.val) := Prod.ext rfl valY
    refine ⟨n,pair ▸ opt,eq ▸ ht,?_⟩
    intro i hi
    rw [eq]
    have inside : SixAB.outsidePt i ∈ exterior ∩ T := by
      rw [points]
      rcases hi with h | h
      · have e : x = i := Fin.ext h
        simp [e]
      · have e : y = i := Fin.ext (valY.symm.trans h)
        simp [e]
    exact (mem_inter.mp inside).2
  let select (b : Nat × Nat) := if h : b ∈ p then (chooseMask b h).choose else 0
  have selected (b) (h : b ∈ p) : select b ∈ options j b ∧ line (select b) ∈ M ∧
      ∀ x : Fin 6, b.1 = x.val ∨ b.2 = x.val → SixAB.outsidePt x ∈ line (select b) := by
    simpa [select,h] using (chooseMask b h).choose_spec
  refine ⟨p,hp,p.map select,choices_map _ _ _ (fun b h => (selected b h).1),?_⟩
  ext T
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    exact (selected b hb).2.1
  · intro hT
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (exterior ∩ T).card by rw [two T hT]; decide)
    let i := v.symm ⟨z,(mem_inter.mp hz).1⟩
    have point : SixAB.outsidePt i = z := congrArg Subtype.val (v.apply_symm_apply _)
    obtain ⟨b,hb,hit⟩ := cover i.val (List.mem_range.mpr i.isLt)
    have on := (selected b hb).2.2 i hit
    rw [point] at on
    obtain ⟨K,hK⟩ := card_eq_one.mp (one z (mem_inter.mp hz).1)
    have only {S} (h : S ∈ M) (member : z ∈ S) : S = K := by
      have m : S ∈ M.filter (z ∈ ·) := mem_filter.mpr ⟨h,member⟩
      exact mem_singleton.mp (hK ▸ m)
    exact mem_image.mpr ⟨select b,List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩),
      (only (selected b hb).2.1 on).trans (only hT (mem_inter.mp hz).2).symm⟩

end EFL13M33Three.NineMatch
