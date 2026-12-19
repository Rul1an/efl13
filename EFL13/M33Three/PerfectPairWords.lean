module
public import EFL13.M33Three.NineMatchPairings
@[expose] public section
namespace EFL13M33Three.PairWords
open EFL13M33Three.NineMatch Finset
def edge (v : Nat × Nat) : Finset Nat := {v.1,v.2}

/-- A physical partition into pairs has a word in the exact enumeration on its support. -/
theorem complete (xs : List Nat) (F : Finset (Finset Nat)) (nd : xs.Nodup)
    (two : ∀ L ∈ F, L.card=2) (apart : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → Disjoint L M)
    (fill : F.biUnion id = xs.toFinset) :
    ∃ p ∈ pairings xs, (p.map edge).toFinset=F := by
  classical
  cases xs with
  | nil =>
    have zero : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L hl
      obtain ⟨x,hx⟩ := card_pos.mp (by rw [two L hl]; decide : 0 < L.card)
      have found : x ∈ F.biUnion id := mem_biUnion.mpr ⟨L,hl,hx⟩
      rw [fill] at found
      simp at found
    exact ⟨[],by simp [pairings],by simp [zero]⟩
  | cons x tail =>
    have inside : x ∈ F.biUnion id := fill ▸ (by simp)
    obtain ⟨L,hl,hx⟩ := mem_biUnion.mp inside
    change x ∈ L at hx
    obtain ⟨y,e⟩ := card_eq_one.mp (show (L.erase x).card=1 by rw [card_erase_of_mem hx,two L hl])
    have ym : y ∈ L.erase x := e ▸ mem_singleton_self _
    obtain ⟨yx,yl⟩ := mem_erase.mp ym
    have Lxy : L={x,y} := by rw [← e,insert_erase hx]
    have yt : y ∈ tail := by
      have u : y ∈ F.biUnion id := mem_biUnion.mpr ⟨L,hl,yl⟩
      rw [fill,List.mem_toFinset,List.mem_cons] at u
      exact u.resolve_left yx
    have nt := (List.nodup_cons.mp nd).2
    have rest : (F.erase L).biUnion id = (tail.erase y).toFinset := by
      ext z
      simp only [mem_biUnion,id_eq,List.mem_toFinset,nt.mem_erase_iff]
      constructor
      · rintro ⟨M,hm,zm⟩
        obtain ⟨diff,m⟩ := mem_erase.mp hm
        have dis := apart M m L hl diff
        have nx : z ≠ x := fun v => disjoint_left.mp dis zm (v ▸ hx)
        have ny : z ≠ y := fun v => disjoint_left.mp dis zm (v ▸ yl)
        have all : z ∈ F.biUnion id := mem_biUnion.mpr ⟨M,m,zm⟩
        rw [fill,List.mem_toFinset,List.mem_cons] at all
        exact ⟨ny,all.resolve_left nx⟩
      · rintro ⟨ny,zt⟩
        have nx : z ≠ x := fun v => (List.nodup_cons.mp nd).1 (v ▸ zt)
        have all : z ∈ F.biUnion id := fill ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ zt)
        obtain ⟨M,hm,zm⟩ := mem_biUnion.mp all
        have diff : M ≠ L := by
          intro v
          have zL : z ∈ L := v ▸ zm
          rw [Lxy] at zL
          exact ny (mem_singleton.mp ((mem_insert.mp zL).resolve_left nx))
        exact ⟨M,mem_erase.mpr ⟨diff,hm⟩,zm⟩
    obtain ⟨p,hp,all⟩ := complete (tail.erase y) (F.erase L) (nt.erase _) 
      (fun M m => two M (mem_of_mem_erase m))
      (fun M m N n => apart M (mem_of_mem_erase m) N (mem_of_mem_erase n)) rest
    refine ⟨(x,y)::p,?_,?_⟩
    · rw [pairings]
      exact List.mem_flatMap.mpr ⟨y,yt,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
    · simp [edge,List.map_cons,List.toFinset_cons,all,← Lxy,insert_erase hl]
termination_by xs.length
decreasing_by
  have : (tail.erase y).length ≤ tail.length := List.length_erase_le
  simp_all
end EFL13M33Three.PairWords
