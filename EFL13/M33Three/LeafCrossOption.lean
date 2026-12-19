module
public import EFL13.M33Three.LeafCrossSeed
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family} {g : Frame} {t : List Nat} {a b : Nat}

def compatible (a b : Nat) : Bool :=
  decide (EFLTree.overlap 13 a b ≤ 1) && (a.testBit 10 || b.testBit 10 || a &&& b != 0)

def pool := (List.range 2048).filter (fun a => EFLTree.overlap 13 a a == 3)
def options (ts : List Nat) := pool.filter fun a => ts.all (compatible a)
def capped (ts : List Nat) := (List.range 11).all fun p =>
  decide ((ts.filter (fun a => a.testBit p)).length ≤ 4)

theorem triplePool (m : g.Models Q t) (u : a ∈ t) : a ∈ pool := by
  obtain ⟨L,_,h,x,y,rfl⟩ := (m a).mp u
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (g.bound L),beq_iff_eq.mpr ?_⟩
  rw [Frame.code,EFLMask.overlap_mask,inter_self,card_map,Frame.out,erase_eq_of_notMem x,
    erase_eq_of_notMem y,h]

theorem codeJoin (lin : Linear Q) (no : ¬ Companions Q g.x g.y g.z)
    (m : g.Models Q t) (u : a ∈ t) (v : b ∈ t) (ne : a ≠ b) : compatible a b := by
  obtain ⟨L,l,h,x,y,rfl⟩ := (m a).mp u
  obtain ⟨M,k,j,w,z,rfl⟩ := (m b).mp v
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    rw [Frame.code,Frame.code,EFLMask.overlap_mask,← map_inter,card_map,Frame.out,Frame.out,
      erase_eq_of_notMem x,erase_eq_of_notMem y,erase_eq_of_notMem w,erase_eq_of_notMem z]
    exact lin L l M k (fun e => ne (congrArg g.code e))
  have atZ (A : Line) (i : g.x ∉ A) (j : g.y ∉ A) (e : g.z ∈ A) :
      (g.code A).testBit 10 = true := by
    have := g.bit.mpr (g.outside.mpr ⟨e,fun f => i (f ▸ e),fun f => j (f ▸ e)⟩)
    simpa [g.lz] using this
  by_cases p : g.z ∈ L
  · simp [atZ L x y p]
  by_cases q : g.z ∈ M
  · simp [atZ M w z q]
  have hbit := meetBit (g:=g) x y w z (fun d => no
    ⟨L,memRest.mpr ⟨l,h,x,y⟩,M,memRest.mpr ⟨k,j,w,z⟩,p,q,d⟩)
  simp [hbit]

theorem capCodes (top : ∀ p, degree Q p ≤ 4) (m : g.Models Q t) (nd : t.Nodup) : capped t := by
  apply List.all_eq_true.mpr
  intro i hi
  have sm := List.mem_range.mp hi
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective g.lab.injective (⟨i,by omega⟩ : P)
  let pick := t.filter (fun a => a.testBit i)
  have sub : pick.toFinset ⊆ (atPt (tri Q) p).image g.code := by
    intro v hv
    obtain ⟨e,b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
    obtain ⟨L,l,h,_,_,rfl⟩ := (m v).mp e
    have hit := (g.outside.mp ((g.bit (L:=L) (p:=p)).mp (by rw [hp];exact b))).1
    exact mem_image.mpr ⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨l,h⟩,hit⟩,rfl⟩
  apply decide_eq_true
  change pick.length ≤ 4
  have uni : pick.Nodup := nd.filter _
  rw [← List.toFinset_card_of_nodup uni]
  exact (card_le_card sub).trans (card_image_le.trans (top p))

def Listed (t : List Nat) (a b : Nat) :=
  a ∈ options t ∧ b ∈ options t ∧ a < b ∧ compatible a b ∧ capped (a::b::t)

theorem sortCodes (lin : Linear Q) (no : ¬ Companions Q g.x g.y g.z)
    (top : ∀ p, degree Q p ≤ 4) (s : t ∈ seeds)
    (m : g.Models Q (a::b::t)) (x : a ∉ t) (y : b ∉ t) (lt : a < b) : Listed t a b := by
  have nd : t.Nodup := by
    have c : seeds.all (fun r => decide r.Nodup) := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp c t s)
  have na : a ∈ a::b::t := by simp
  have nb : b ∈ a::b::t := by simp
  refine ⟨List.mem_filter.mpr ⟨triplePool m na,?_⟩,List.mem_filter.mpr ⟨triplePool m nb,?_⟩,
    lt,codeJoin lin no m na nb lt.ne,capCodes top m (by simp [lt.ne,x,y,nd])⟩
  · exact List.all_eq_true.mpr fun v h => codeJoin lin no m na (by simp [h]) (fun e => x (e.symm ▸ h))
  · exact List.all_eq_true.mpr fun v h => codeJoin lin no m nb (by simp [h]) (fun e => y (e.symm ▸ h))

def Transfer := ∀ (Q : Family) (g : Frame) (t : List Nat) (a b : Nat),
  t ∈ seeds → Listed t a b → g.Models Q (a::b::t) →
  ∃ k : Frame, k.x = g.x ∧ k.y = g.y ∧ k.z = g.z ∧ ∃ c ∈ cores, k.Models Q c

theorem coreReduction (go : Transfer) : CoreNF := by
  intro Q x y z lin xy xz yz pivot cnt top cap no
  obtain ⟨g,rfl,rfl,rfl,t,s,A,B,u,v,ne,x,y,m⟩ := startSix lin xy xz yz pivot cnt cap no
  obtain ⟨l,h,i,j⟩ := memRest.mp u
  have size : 2 ≤ (g.out A).card := by
    rw [Frame.out,erase_eq_of_notMem i,erase_eq_of_notMem j,h];decide
  have d : g.code A ≠ g.code B := fun eq => ne (g.bigEq lin l (memRest.mp v).1 size eq)
  rcases Nat.lt_or_gt_of_ne d with lt|lt
  · exact go Q g t _ _ s (sortCodes lin no top s m x y lt) m
  have rev : g.Models Q (g.code B::g.code A::t) := by
    intro u
    rw [← m]
    simp only [List.mem_cons]
    exact or_left_comm
  exact go Q g t _ _ s (sortCodes lin no top s rev y x lt) rev

end EFL13M33Three.Cross.Norm
