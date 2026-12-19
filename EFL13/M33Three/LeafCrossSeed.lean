module
public import EFL13.M33Three.LeafCrossFork
@[expose] public section
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
variable {Q : Family} {x y z : P} {g : Frame} {t : List Nat}

def kernelFour (ts : List Nat) : Bool :=
  ts.all fun a => !(a.testBit 10) && ts.all fun b => (a &&& b != 0)

def seeds : List (List Nat) := [[11,21,38,56],[7,25,42,76],[7,25,97,385]]

theorem threeSeeds (m : t ∈ Frame.catalog) (h : kernelFour t) : t ∈ seeds := by
  have check : Frame.catalog.all (fun a => !kernelFour a || seeds.contains a) := by decide +kernel
  have := List.all_eq_true.mp check _ m
  simpa [h] using this

theorem meetBit {A B : Line} (na : g.x ∉ A) (ma : g.y ∉ A)
    (nb : g.x ∉ B) (mb : g.y ∉ B) (h : ¬ Disjoint A B) : g.code A &&& g.code B ≠ 0 := by
  obtain ⟨p,hp,kp⟩ := not_disjoint_iff.mp h
  have ha := g.bit.mpr (g.outside.mpr ⟨hp,fun e => na (e ▸ hp),fun e => ma (e ▸ hp)⟩)
  have hb := g.bit.mpr (g.outside.mpr ⟨kp,fun e => nb (e ▸ kp),fun e => mb (e ▸ kp)⟩)
  intro eq
  have b := congrArg (fun u : Nat => u.testBit (g.lab p).val) eq
  simp [Nat.testBit_and,ha,hb] at b

theorem fourAway (pivot : ({x,y,z} : Line) ∈ tri Q)
    (cnt : (rest Q x y).card = 6) (cap : degree Q z ≤ 3) :
    ∃ S : Family, S ⊆ rest Q x y ∧ S.card = 4 ∧ ∀ L ∈ S, z ∉ L := by
  let R := rest Q x y
  let Z := atPt R z
  have sub : Z ⊆ (atPt (tri Q) z).erase {x,y,z} := by
    intro U m
    obtain ⟨u,i⟩ := mem_filter.mp m
    obtain ⟨q,t,j,_⟩ := memRest.mp u
    exact mem_erase.mpr ⟨fun e => j (by rw [e];simp),mem_filter.mpr ⟨mem_filter.mpr ⟨q,t⟩,i⟩⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (show ({x,y,z} : Line) ∈ atPt (tri Q) z from mem_filter.mpr ⟨pivot,by simp⟩)] at le
  change (atPt (tri Q) z).card ≤ 3 at cap
  have many : 4 ≤ (R \ Z).card := by
    rw [card_sdiff_of_subset (show Z ⊆ R from filter_subset _ _)]
    change R.card = 6 at cnt
    omega
  obtain ⟨S,h,sz⟩ := exists_subset_card_eq many
  refine ⟨S,fun L m => (mem_sdiff.mp (h m)).1,sz,?_⟩
  intro L l i
  obtain ⟨m,n⟩ := mem_sdiff.mp (h l)
  exact n (mem_filter.mpr ⟨m,i⟩)

theorem startSix (lin : Linear Q) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pivot : ({x,y,z} : Line) ∈ tri Q) (cnt : (rest Q x y).card = 6)
    (cap : degree Q z ≤ 3) (no : ¬ Companions Q x y z) :
    ∃ g : Frame, g.x = x ∧ g.y = y ∧ g.z = z ∧ ∃ ts ∈ seeds, ∃ A B : Line,
      A ∈ rest Q x y ∧ B ∈ rest Q x y ∧ A ≠ B ∧
      g.code A ∉ ts ∧ g.code B ∉ ts ∧ g.Models Q (g.code A :: g.code B :: ts) := by
  obtain ⟨S,sub,sz,away⟩ := fourAway pivot cnt cap
  have each (L) (m : L ∈ S) := memRest.mp (sub m)
  have small : Linear S := fun A a B b => lin A (each A a).1 B (each B b).1
  have ex (U) : Ext S x y U ↔ U ∈ S := ⟨fun e => e.1,fun e => ⟨e,(each U e).2⟩⟩
  obtain ⟨I,J,K,N,ij,ik,in',jk,jn,kn,tab⟩ := card_eq_four.mp sz
  have iff4 (U) : Ext S x y U ↔ U = I ∨ U = J ∨ U = K ∨ U = N := by
    rw [ex,tab];simp
  have f : Four I J K N := by
    have i : I ∈ S := by rw [tab];simp
    have j : J ∈ S := by rw [tab];simp
    have k : K ∈ S := by rw [tab];simp
    have n : N ∈ S := by rw [tab];simp
    exact ⟨(each _ i).2.1,(each _ j).2.1,(each _ k).2.1,(each _ n).2.1,
      small _ i _ j ij,small _ i _ k ik,small _ j _ k jk,small _ i _ n in',
      small _ j _ n jn,small _ k _ n kn⟩
  have nz : flags I J K N z ≠ full := by
    have i : I ∈ S := by rw [tab];simp
    simp [flags,full,away I i]
  obtain ⟨g,rfl,rfl,rfl,ts,h,modl⟩ := findModel f xy xz yz iff4 nz
  have read (u) : u ∈ ts ↔ ∃ U ∈ S, g.code U = u := by
    rw [modl]
    exact ⟨fun ⟨U,m,_,_,_,e⟩ => ⟨U,m,e⟩,fun ⟨U,m,e⟩ =>
      ⟨U,m,(each U m).2.1,(each U m).2.2.1,(each U m).2.2.2,e⟩⟩
  have good : kernelFour ts := by
    apply List.all_eq_true.mpr
    intro a ma
    obtain ⟨U,m,rfl⟩ := (read a).mp ma
    apply Bool.and_eq_true_iff.mpr
    constructor
    · simp only [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro b
      exact away U m (g.outside.mp (g.bit.mp (by rw [g.lz];exact b))).1
    apply List.all_eq_true.mpr
    intro b mb
    obtain ⟨V,n,rfl⟩ := (read b).mp mb
    exact bne_iff_ne.mpr (meetBit (each U m).2.2.1 (each U m).2.2.2
      (each V n).2.2.1 (each V n).2.2.2 (fun d => no ⟨U,sub m,V,sub n,away U m,away V n,d⟩))
  have two : (rest Q g.x g.y \ S).card = 2 := by rw [card_sdiff_of_subset sub,cnt,sz]
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp two
  have a := mem_sdiff.mp (show A ∈ rest Q g.x g.y \ S by rw [eq];simp)
  have b := mem_sdiff.mp (show B ∈ rest Q g.x g.y \ S by rw [eq];simp)
  have distinct (L) (m : L ∈ rest Q g.x g.y) (n : L ∉ S) : g.code L ∉ ts := by
    intro e
    obtain ⟨U,u,c⟩ := (read _).mp e
    obtain ⟨l,t,i,j⟩ := memRest.mp m
    have many : 2 ≤ (g.out L).card := by
      rw [Frame.out,erase_eq_of_notMem i,erase_eq_of_notMem j,t];decide
    exact n ((g.bigEq lin l (each U u).1 many c.symm) ▸ u)
  refine ⟨g,rfl,rfl,rfl,ts,threeSeeds h good,A,B,a.1,b.1,ne,distinct A a.1 a.2,distinct B b.1 b.2,?_⟩
  intro u
  simp only [List.mem_cons,read]
  have put (L) (m : L ∈ rest Q g.x g.y) (e : g.code L = u) :
      ∃ U ∈ Q, U.card = 3 ∧ g.x ∉ U ∧ g.y ∉ U ∧ g.code U = u := by
    obtain ⟨q,t,i,j⟩ := memRest.mp m
    exact ⟨L,q,t,i,j,e⟩
  constructor
  · rintro (e|e|⟨U,m,e⟩)
    · exact put A a.1 e.symm
    · exact put B b.1 e.symm
    · exact put U (sub m) e
  · rintro ⟨U,q,t,i,j,rfl⟩
    by_cases m : U ∈ S
    · exact .inr (.inr ⟨U,m,rfl⟩)
    have r := mem_sdiff.mpr ⟨memRest.mpr (show Ext Q g.x g.y U from ⟨q,t,i,j⟩),m⟩
    rw [eq,mem_insert,mem_singleton] at r
    exact r.imp (congrArg g.code) (fun v => .inl (congrArg g.code v))

end EFL13M33Three.Cross.Norm
