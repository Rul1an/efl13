module
public import EFL13.M33Three.LeafCrossExtra
public import EFL13.M33Three.LeafCrossTwelve
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLFan
variable {Q : Family} {g : Frame} {a b base edges : List Nat} {nl nr : Nat}
theorem Space.rectReserveBase (s : Space g Q) (v : Cleared nl nr base edges) (distinct : edges.Nodup)
    (valid : HasEdges g Q edges) (bas : HasBase g Q base)
    (cnt : ∀ h : Bool, (g.limbs Q h).card = if h then nr else nl) : Reserved Q {g.pivot} := by
  obtain ⟨l,ml,al⟩ := s.fitsAny (n:=nl) distinct valid (cnt false)
  obtain ⟨r,mr,ar⟩ := s.fitsAny (n:=nr) distinct valid (cnt true)
  apply s.reserve (v.realize ml mr) bas
  intro h
  cases h
  · exact al
  · exact ar

theorem Space.rectReserveModel {ts : List Nat} (s : Space g Q) (modl : Models g Q ts) (cert : Cert nl nr ts)
    (cnt : ∀ h : Bool, (g.limbs Q h).card = if h then nr else nl) : Reserved Q {g.pivot} := by
  obtain ⟨bs,es,valid,hc⟩ := cert
  obtain ⟨nd,full⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  apply s.rectReserveBase valid (of_decide_eq_true nd) _ _ cnt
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
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
open Outside.Regular.Leaf
variable {Q : Family} {x y z : P}

def DoubleTables := ∀ t ∈ Frame.catalog, Frame.Cert 4 2 t ∧ Frame.Cert 3 2 t

theorem toReserve {l r : Nat} (tabs : ∀ t ∈ Frame.catalog, Frame.Cert l r t) :
    ReserveFour (l+1) (r+1) := by
  intro Q g sp pivot dx dy ts h modl
  apply sp.rectReserveModel modl (tabs ts h)
  intro k
  apply limbN pivot
  cases k
  · exact dx
  · exact dy

theorem fiveThree (tables : DoubleTables) (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (ne : x ≠ y) (pivot : ∃ T ∈ tri Q, x ∈ T ∧ y ∈ T)
    (dx : degree Q x = 5) (dy : degree Q y = 3)
    (top : ∀ v, degree Q v ≤ degree Q x)
    (best : ∀ u v, OrderedHubs Q u v → degree Q u = degree Q x → degree Q v ≤ degree Q y)
    (five : (rest Q x y).card = 5) : Colorable Q := by
  obtain ⟨T,t,i,j⟩ := pivot
  obtain ⟨z,xz,yz,rfl⟩ := third (mem_filter.mp t).2 i j ne
  have cap : degree Q z ≤ 4 := by
    by_contra! h
    have hub : OrderedHubs Q x z := ⟨xz,⟨_,t,by simp,by simp⟩,by omega,top z⟩
    have := best x z hub rfl
    omega
  have books := toReserve (l:=4) (r:=2) (fun u m => (tables u m).1)
  exact dropOne books lin lo hi ne xz yz t dx dy cap five

theorem dropNamed {l r : Nat} (books : ReserveFour l r)
    (lin : Linear Q) (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (pivot : ({x,y,z} : Line) ∈ tri Q)
    (dx : degree Q x = l) (dy : degree Q y = r) (cap : degree Q z ≤ 4)
    (five : (rest Q x y).card = 5) {U : Line} (u : U ∈ rest Q x y) (miss : z ∉ U) :
    Frame.Reserved Q (insert U {{x,y,z}}) := by
  obtain ⟨_,_,a,b⟩ := memRest.mp u
  have cut : Linear (Q.erase U) :=
    fun A m B n => lin A (mem_erase.mp m).2 B (mem_erase.mp n).2
  have t : ({x,y,z} : Line) ∈ tri (Q.erase U) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => a (by rw [← e];simp),(mem_filter.mp pivot).1⟩,
      (mem_filter.mp pivot).2⟩
  have four : (rest (Q.erase U) x y).card = 4 := by
    rw [restErase,card_erase_of_mem u,five]
  obtain ⟨g,gx,gy,gz,ts,h,modl⟩ := place cut xy xz yz t four ((degreeAway miss).trans_le cap)
  have pe : g.pivot = {x,y,z} := by rw [Frame.pivot,gx,gy,gz]
  have sp : g.Space (Q.erase U) :=
    ⟨cut,fun A m => lo A (mem_erase.mp m).2,fun A m => hi A (mem_erase.mp m).2,
     pe.symm ▸ (mem_filter.mp t).1⟩
  have res := books _ g sp (pe.symm ▸ t) (by rw [gx,degreeAway a,dx])
    (by rw [gy,degreeAway b,dy]) ts h modl
  rw [← pe]
  apply res.add
  intro M m p hp j
  rw [mem_singleton.mp m,pe] at j
  simp only [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl|rfl
  · exact a hp
  · exact b hp
  · exact miss hp


def Companions (Q : Family) (x y z : P) :=
  ∃ A ∈ rest Q x y, ∃ B ∈ rest Q x y, z ∉ A ∧ z ∉ B ∧ Disjoint A B

theorem twoExtra (tables : DoubleTables) (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (pivot : ({x,y,z} : Line) ∈ tri Q)
    (dx : degree Q x = 4) (dy : degree Q y = 3) (cap : degree Q z ≤ 3)
    (six : (rest Q x y).card = 6) (both : Companions Q x y z) : Colorable Q := by
  obtain ⟨U,u,V,v,miss,skip,dis⟩ := both
  obtain ⟨_,_,a,b⟩ := memRest.mp u
  have cut : Linear (Q.erase U) :=
    fun A m B n => lin A (mem_erase.mp m).2 B (mem_erase.mp n).2
  have t : ({x,y,z} : Line) ∈ tri (Q.erase U) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => a (by rw [← e];simp),(mem_filter.mp pivot).1⟩,
      (mem_filter.mp pivot).2⟩
  have five : (rest (Q.erase U) x y).card = 5 := by
    rw [restErase,card_erase_of_mem u,six]
  have keep : V ∈ rest (Q.erase U) x y := by
    rw [restErase]
    refine mem_erase.mpr ⟨?_,v⟩
    intro eq
    obtain ⟨p,h⟩ := card_pos.mp (show 0 < V.card by rw [(memRest.mp v).2.1];decide)
    exact disjoint_left.mp dis (eq ▸ h) h
  have books := toReserve (l:=3) (r:=2) (fun t m => (tables t m).2)
  have res := dropNamed books cut (fun A m => lo A (mem_erase.mp m).2)
    (fun A m => hi A (mem_erase.mp m).2) xy xz yz t ((degreeAway a).trans dx)
    ((degreeAway b).trans dy) ((degreeAway miss).trans_le (by omega)) five keep skip
  apply Frame.Reserved.colour (D:=insert U (insert V {{x,y,z}}))
  apply res.add
  intro M m p hp j
  rcases mem_insert.mp m with rfl|e
  · exact disjoint_left.mp dis hp j
  rw [mem_singleton.mp e] at j
  simp only [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl|rfl
  · exact a hp
  · exact b hp
  · exact miss hp

end EFL13M33Three.Cross.Norm
