module
public import EFL13.M33Three.LeafCrossSolved
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLMask
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame} {a b base edges : List Nat}


/-- All lines using colour 12 lie in D. -/
def Reserved (Q D : Family) : Prop :=
  ∃ k : ↥Q → Fin 13, (∀ L M, L ≠ M → (∃ p, p ∈ L.val ∧ p ∈ M.val) → k L ≠ k M) ∧
    ∀ L, k L = 12 → L.val ∈ D

theorem Reserved.colour {D : Family} (r : Reserved Q D) : Colorable Q := by
  obtain ⟨k,p,_⟩ := r
  exact ⟨k,p⟩

theorem Reserved.add {D : Family} (r : Reserved (Q.erase L) D)
    (sep : ∀ M ∈ D, ∀ p ∈ L, p ∉ M) : Reserved Q (insert L D) := by
  obtain ⟨k,ok,only⟩ := r
  let old (U : ↥Q) (h : U.val ≠ L) : ↥(Q.erase L) := ⟨U.val,mem_erase.mpr ⟨h,U.property⟩⟩
  let col (U : ↥Q) : Fin 13 := if h : U.val = L then 12 else k (old U h)
  refine ⟨col,?_,?_⟩
  · rintro U V ne ⟨p,hp,kp⟩ eq
    unfold col at eq
    split at eq <;> rename_i u <;> split at eq <;> rename_i v
    · exact ne (Subtype.ext (u.trans v.symm))
    · exact sep _ (only _ eq.symm) p (u ▸ hp) kp
    · exact sep _ (only _ eq) p (v ▸ kp) hp
    · exact ok _ _ (fun h => ne (Subtype.ext (congrArg (fun M : ↥(Q.erase L) => M.val) h))) ⟨p,hp,kp⟩ eq
  · intro U e
    unfold col at e
    split at e
    · exact mem_insert.mpr (.inl (by assumption))
    · exact mem_insert.mpr (.inr (only _ e))

theorem Space.reserve (s : Space g Q) (v : Realized base a b) (bas : HasBase g Q base)
    (lists : Lists g Q a b) : Reserved Q {g.pivot} := by
  have each (U : ↥Q) : ∃ t, Label g U.val t := s.classify U.property
  choose slot lab using each
  obtain ⟨k,zero,ok⟩ := v
  have allow (U : ↥Q) := s.allow U.property lists bas (lab U)
  refine ⟨fun U => k (slot U),?_,?_⟩
  · rintro U V ne ⟨p,hp,kp⟩ e
    have eq := ok _ _ (allow U) (allow V) (s.touch U.property V.property lists (lab U) (lab V) hp kp) e
    exact ne (Subtype.ext (s.unique U.property V.property (lab U) (eq.symm ▸ lab V)))
  · intro U eq
    have touch : Touch a b (slot U) none := by cases slot U <;> trivial
    have r := ok _ none (allow U) trivial touch (eq.trans zero.symm)
    have h := lab U
    rw [r] at h
    exact mem_singleton.mpr (s.unique U.property s.center h Label.central)

variable {ts : List Nat}

theorem Space.byBaseReserved (s : Space g Q) (v : Valid base edges) (distinct : edges.Nodup)
    (valid : HasEdges g Q edges) (bas : HasBase g Q base)
    (cnt : ∀ h, (g.limbs Q h).card = 3) : Reserved Q {g.pivot} := by
  obtain ⟨l,ml,al⟩ := s.fits distinct valid (cnt false)
  obtain ⟨r,mr,ar⟩ := s.fits distinct valid (cnt true)
  apply s.reserve (v.realize ml mr) bas
  intro h
  cases h
  · exact al
  · exact ar

theorem Space.fromModelReserved (s : Space g Q) (modl : Models g Q ts) (cert : Certified ts)
    (cnt : ∀ h, (g.limbs Q h).card = 3) : Reserved Q {g.pivot} := by
  obtain ⟨bs,es,valid,hc⟩ := cert
  obtain ⟨nd,full⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  apply s.byBaseReserved valid (of_decide_eq_true nd) _ _ cnt
  · intro h L m
    obtain ⟨l,ne,t,k⟩ := limbMem.mp m
    have d := s.deleteOne l ne k
    apply (s.pair modl hc l (by omega)).2
    intro z
    exact ne (same s.lin l s.center (notHub z h) (g.outside.mp z).1 k (by simp [pivot]) (g.hubIn h))
  · intro L m ne size
    by_cases two : (g.out L).card = 2
    · exact (s.pair modl hc m two).1
    have hi := s.hi L m
    have skip (h : Bool) : g.hub h ∉ L := by
      intro j
      have := s.deleteOne m ne j
      omega
    have x : g.x ∉ L := skip false
    have y : g.y ∉ L := skip true
    rw [out,erase_eq_of_notMem x,erase_eq_of_notMem y] at size two
    have t := (modl (g.code L)).mpr ⟨L,m,by omega,x,y,rfl⟩
    simpa using List.all_eq_true.mp full (g.code L) t


end EFL13M33Three.Cross.Grid.Frame
