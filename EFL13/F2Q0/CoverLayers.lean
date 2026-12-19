module
public import EFL13.F2Q0.CoverPerm
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section

namespace EFLF2Q0
open Finset

abbrev Cell := Coord × Coord

scoped instance (priority := low) cellFintype : Fintype Cell where
  elems := univ.biUnion fun i : Coord => univ.image fun j : Coord => (i,j)
  complete p := mem_biUnion.mpr ⟨p.1, mem_univ _, mem_image.mpr ⟨p.2, mem_univ _, rfl⟩⟩

def layer (T : Finset Ticket) (s : Coord) : Finset Cell :=
  univ.filter (fun p => (p.1,p.2,s) ∈ T)

def cellCode : Cell ≃ Fin 16 := finProdFinEquiv

def layerMask (T : Finset Ticket) (s : Coord) : Nat :=
  EFLMask.mask ((layer T s).map cellCode.toEmbedding)

theorem layerMask_spec (T : Finset Ticket) (i j k : Coord) :
    (layerMask T k).testBit (4*i.val+j.val) = true ↔ (i,j,k) ∈ T := by
  have eq : (cellCode (i,j)).val = 4*i.val+j.val := by
    change j.val + 4*i.val = _
    omega
  rw [← eq,layerMask,EFLMask.testBit_mask]
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := mem_map.mp h
    have e' : x = cellCode (i,j) := Fin.ext e
    have h' : (i,j) ∈ layer T k := (mem_map' cellCode.toEmbedding).mp (e' ▸ hx)
    exact (mem_filter.mp h').2
  · intro h
    exact mem_map.mpr ⟨cellCode (i,j),
      mem_map.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩

theorem layerMask_bound (T : Finset Ticket) (s : Coord) : layerMask T s < 65536 :=
  EFLMask.mask_lt _

def Matching (S : Finset Cell) : Prop :=
  (↑S : Set Cell).InjOn Prod.fst ∧ (↑S : Set Cell).InjOn Prod.snd

theorem layer_matching {T : Finset Ticket} (lat : Latin T) (s : Coord) : Matching (layer T s) := by
  have compatible (p q : Cell) (hp : p ∈ layer T s) (hq : q ∈ layer T s) (ne : p ≠ q) :
      (p.1 = q.1 → p.2 ≠ q.2 ∧ s ≠ s) ∧ (p.2 = q.2 → s ≠ s) := by
    exact lat _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
      (fun e => ne (Prod.ext (congrArg (fun x : Ticket => x.1) e) (congrArg (fun x : Ticket => x.2.1) e)))
  constructor
  · intro p hp q hq eq
    by_contra ne
    exact ((compatible p q hp hq ne).1 eq).2 rfl
  · intro p hp q hq eq
    by_contra ne
    exact (compatible p q hp hq ne).2 eq rfl

theorem matching_card {S : Finset Cell} (m : Matching S) : S.card ≤ 4 := by
  have a := card_image_of_injOn m.1
  have b := card_le_univ (S.image Prod.fst)
  rw [a,Fintype.card_fin] at b
  exact b

def diag (n : Nat) : Finset Cell :=
  ((univ : Finset Coord).filter (fun i => i.val < n)).image (fun i => (i,i))

/-- Independent row and column permutations move an arbitrary matching to
the initial diagonal matching of the same size. -/
theorem matching_to_diag {S : Finset Cell} (m : Matching S) :
    ∃ r c : Equiv.Perm Coord, S.image (fun p => (r p.1,c p.2)) = diag S.card := by
  let k := S.card
  have b : k ≤ 4 := matching_card m
  let q : Fin k ≃ ↥S := (Finset.equivFinOfCardEq rfl).symm
  let target (j : Fin k) : Coord := ⟨j.val,j.isLt.trans_le b⟩
  have ti : Function.Injective target := fun _ _ h => Fin.ext (congrArg (fun i : Coord => i.val) h)
  let a (j : Fin k) := (q j).val.1
  let d (j : Fin k) := (q j).val.2
  have ai : Function.Injective a := fun x y h =>
    q.injective (Subtype.ext (m.1 (q x).property (q y).property h))
  have di : Function.Injective d := fun x y h =>
    q.injective (Subtype.ext (m.2 (q x).property (q y).property h))
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair a target ai ti
  obtain ⟨c,hc⟩ := Equiv.Perm.exists_extending_pair d target di ti
  refine ⟨r,c,?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    let j := q.symm ⟨x,hx⟩
    have e : (q j).val = x := congrArg Subtype.val (q.apply_symm_apply ⟨x,hx⟩)
    have er : r x.1 = target j := by rw [← e]; exact hr j
    have ec : c x.2 = target j := by rw [← e]; exact hc j
    exact mem_image.mpr ⟨target j,mem_filter.mpr ⟨mem_univ _,j.isLt⟩,by rw [er,ec]⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    let j : Fin k := ⟨i.val,(mem_filter.mp hi).2⟩
    exact mem_image.mpr ⟨(q j).val,(q j).property,Prod.ext (hr j) (hc j)⟩

def ticketEquiv (r c s : Equiv.Perm Coord) : Equiv.Perm Ticket := r.prodCongr (c.prodCongr s)

theorem latin_image {T : Finset Ticket} (lat : Latin T) (r c s : Equiv.Perm Coord) :
    Latin (T.image (ticketEquiv r c s)) := by
  intro p hp q hq neq
  obtain ⟨a,atT,rfl⟩ := mem_image.mp hp
  obtain ⟨b,btT,rfl⟩ := mem_image.mp hq
  have ab := lat a atT b btT (fun h => neq (congrArg (ticketEquiv r c s) h))
  change (r a.1 = r b.1 → c a.2.1 ≠ c b.2.1 ∧ s a.2.2 ≠ s b.2.2) ∧
    (c a.2.1 = c b.2.1 → s a.2.2 ≠ s b.2.2)
  exact ⟨fun h => ⟨fun e => (ab.1 (r.injective h)).1 (c.injective e),
      fun e => (ab.1 (r.injective h)).2 (s.injective e)⟩,
    fun h e => ab.2 (c.injective h) (s.injective e)⟩

theorem maximal_image {T : Finset Ticket} (mt : MaximalLatin T) (r c s : Equiv.Perm Coord) :
    MaximalLatin (T.image (ticketEquiv r c s)) := by
  refine ⟨latin_image mt.1 _ _ _,?_⟩
  intro p no h
  let e := ticketEquiv r c s
  have np : e.symm p ∉ T := fun h => no (mem_image.mpr ⟨e.symm p,h,e.apply_symm_apply p⟩)
  have old := latin_image h r.symm c.symm s.symm
  have eq : (T.image e).image (ticketEquiv r.symm c.symm s.symm) = T := by
    rw [image_image]
    have same : (ticketEquiv r.symm c.symm s.symm) ∘ e = id := by
      funext a
      rcases a with ⟨i,j,k⟩
      simp [ticketEquiv,e]
    rw [same,image_id]
  have rev : (T.image e |> insert p).image (ticketEquiv r.symm c.symm s.symm) = insert (e.symm p) T := by
    rw [image_insert,eq]
    rfl
  exact mt.2 _ np (rev ▸ old)

theorem layer_image (T : Finset Ticket) (r c s : Equiv.Perm Coord) (k : Coord) :
    layer (T.image (ticketEquiv r c s)) (s k) =
      (layer T k).image (fun p => (r p.1,c p.2)) := by
  ext p
  constructor
  · intro h
    obtain ⟨x,xt,eq⟩ := mem_image.mp (mem_filter.mp h).2
    have z : x.2.2 = k := s.injective (congrArg (fun t : Ticket => t.2.2) eq)
    have a : r x.1 = p.1 := congrArg Prod.fst eq
    have b : c x.2.1 = p.2 := congrArg (fun t : Ticket => t.2.1) eq
    exact mem_image.mpr ⟨(x.1,x.2.1),mem_filter.mpr ⟨mem_univ _,by rw [← z]; exact xt⟩,Prod.ext a b⟩
  · intro h
    obtain ⟨x,xt,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨(x.1,x.2,k),(mem_filter.mp xt).2,rfl⟩⟩

theorem maximal_normalize_first {T : Finset Ticket} (h : MaximalLatin T) :
    ∃ r c s : Equiv.Perm Coord,
      let U := T.image (ticketEquiv r c s)
      MaximalLatin U ∧ layer U 0 = diag (layer U 0).card ∧
        ∀ j, (layer U j).card ≤ (layer U 0).card := by
  obtain ⟨k,_,largest⟩ := exists_max_image (univ : Finset Coord) (fun k => (layer T k).card) univ_nonempty
  obtain ⟨r,c,form⟩ := matching_to_diag (layer_matching h.1 k)
  let s := Equiv.swap k 0
  let U := T.image (ticketEquiv r c s)
  have s0 : s k = 0 := Equiv.swap_apply_left k 0
  have size (j : Coord) : (layer U (s j)).card = (layer T j).card := by
    rw [show U = T.image (ticketEquiv r c s) from rfl,layer_image]
    exact card_image_of_injective _ (fun x y e => Prod.ext
      (r.injective (congrArg Prod.fst e)) (c.injective (congrArg Prod.snd e)))
  have size0 : (layer U 0).card = (layer T k).card := s0 ▸ size k
  refine ⟨r,c,s,maximal_image h _ _ _,?_,?_⟩
  · change layer U 0 = diag (layer U 0).card
    rw [size0,← s0]
    exact (layer_image T r c s k).trans form
  · intro j
    change (layer U j).card ≤ (layer U 0).card
    rw [← s.apply_symm_apply j,size,size0]
    exact largest _ (mem_univ _)

end EFLF2Q0
