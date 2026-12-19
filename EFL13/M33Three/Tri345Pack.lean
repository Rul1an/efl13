module
public import EFL13.M33Three.Tri345Norm
@[expose] public section
namespace EFL13M33Three.Tri345
open NineSplit
open EFL13Geometry EFL13Completion Finset BKW
open EFL13RankSixCatalogue EFL13M33Stars Outside Seven

variable {Q : Family} {T : Line} {a b c : Fin 13} {σ : Equiv.Perm (Fin 13)}
    {s : List Nat} {d : Deck}


theorem tail7 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (fill : fillOK s (d.drop 1) = true) {L : Line} (hl : L ∈ core Q T) (no : L ∉ fixed9 Q T a) :
    Tail d (project σ b c L) := by
  obtain ⟨r,hr,ex,bd⟩ := tail_covered lin sz cap eq ht fix move fill hl no
  rw [List.drop_drop] at hr
  exact ⟨r,List.mem_of_mem_drop (show r ∈ (d.drop 6).drop 1 by rw [List.drop_drop]; exact hr),ex,bd⟩

theorem rep7 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (first : (d.take 7).map Prod.fst = s) (fill : fillOK s (d.drop 1) = true) :
    ∀ L ∈ core Q T, Rep d (project σ b c L) := by
  intro L hl
  by_cases h : L ∈ fixed9 Q T a
  · have avoid := (fixed_info lin eq ht h).2
    have same : cutPair b c L = L := by
      apply Subset.antisymm sdiff_subset
      intro x hx
      refine mem_sdiff.mpr ⟨hx,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact avoid _ (by simp [eq]) ab.symm hx
      exact avoid _ (by simp [eq]) ac.symm hx
    have present : L.map σ.toEmbedding ∈ decoded s := by
      rw [← move]; exact mem_image_of_mem _ h
    obtain ⟨m,hm,ex⟩ := mem_image.mp present
    have hs := List.mem_toFinset.mp hm
    rw [← first] at hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨r,List.mem_of_mem_take hr,by rw [project,same]; exact ex⟩
  obtain ⟨r,hr,ex,_⟩ := tail7 lin sz cap eq ht fix move fill hl h
  exact ⟨r,List.mem_of_mem_drop hr,ex⟩


structure Pack (H : Family) (X : Line → Line) (d : Deck) : Prop where
  cov : ∀ L ∈ H, pickCol d (X L) ∈ d.drop 7 ∧ line (pickCol d (X L)).1 = X L ∧
    (pickCol d (X L)).1 < 8192 ∧ (X L).Nonempty
  dis : ∀ L ∈ H, ∀ M ∈ H, L ≠ M → Disjoint (X L) (X M)

theorem pack7 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (ab : a ≠ b) (ac : a ≠ c)
    (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (fix : Fix σ a b c) (move : permFamily σ (fixed9 Q T a) = decoded s)
    (fill : fillOK s (d.drop 1) = true)
    (pin : ((d.drop 6).take 1).all (fun r => r.1.testBit 10) = true) (x : Fin 13) (side : x ∈ ({b,c} : Line)) :
    (through (core Q T) x).card + 1 = degree Q x ∧
    Pack (through (core Q T) x) (project σ b c) d := by
  have xt : x ∈ T := by rw [eq]; exact mem_insert_of_mem side
  have xa : x ≠ a := by
    simp only [mem_insert,mem_singleton] at side
    grind
  have same : through (core Q T) x = (fan Q x).erase T := by
    ext L
    constructor
    · intro h
      obtain ⟨l,xl⟩ := mem_filter.mp h
      obtain ⟨mem,how⟩ := mem_filter.mp l
      obtain ⟨ne,lq⟩ := mem_erase.mp mem
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr
        ⟨lq,how.resolve_right (fun dis => disjoint_left.mp dis xl xt)⟩,xl⟩⟩
    intro h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨l,xl⟩ := mem_filter.mp m
    obtain ⟨lq,card⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne,lq⟩,Or.inl card⟩,xl⟩

  refine ⟨?_,⟨?_,?_⟩⟩
  · have mem : T ∈ fan Q x := mem_filter.mpr ⟨ht,xt⟩
    rw [same,card_erase_of_mem mem]
    have := card_pos.mpr (show (fan Q x).Nonempty from ⟨_,mem⟩)
    change (fan Q x).card - 1 + 1 = (fan Q x).card
    omega
  · intro L hl
    obtain ⟨l,xl⟩ := mem_filter.mp hl
    have no : L ∉ fixed9 Q T a := fun h => (fixed_info lin eq ht h).2 x xt xa xl
    have e := tail_spec (tail7 lin sz cap eq ht fix move fill l no)
    refine ⟨?_,e.2.1,e.2.2,card_pos.mp ?_⟩
    · have h := e.1
      rw [← List.take_append_drop 1 (d.drop 6)] at h
      rcases List.mem_append.mp h with bad|ok
      · have bit := List.all_eq_true.mp pin _ bad
        have ha : σ a ∈ line (pickCol d (project σ b c L)).1 := mem_line.mpr (by rw [fix.1];exact bit)
        rw [e.2.1] at ha
        exact False.elim (disjoint_left.mp (remainder_pair lin sz cap eq ht l no).2
          ((mem_map' σ.toEmbedding).mp ha) (by simp [eq]))
      rw [List.drop_drop] at ok
      exact ok
    rw [project,card_map,(remainder_pair lin sz cap eq ht l no).1]
    decide
  intro L l M m ne
  obtain ⟨lc,xl⟩ := mem_filter.mp l
  obtain ⟨mc,xm⟩ := mem_filter.mp m
  have dis := punctured_disjoint lin x (mem_erase.mp (mem_filter.mp lc).1).2
    (mem_erase.mp (mem_filter.mp mc).1).2 xl xm ne
  have sub (K : Line) : cutPair b c K ⊆ K.erase x := by
    intro y hy
    obtain ⟨yk,ny⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => ny (e.symm ▸ side),yk⟩
  exact (disjoint_map σ.toEmbedding).mpr (dis.mono (sub L) (sub M))
end EFL13M33Three.Tri345
