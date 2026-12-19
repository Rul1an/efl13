module
public import EFL13.M33Three.LeafCrossSolved
public import EFL13.M33Three.LeafCrossRect
@[expose] public section
namespace EFL13M33Three.Cross.Grid
open Finset EFL13Geometry EFL13Completion EFLFan
variable {base edges a b : List Nat} {u v : Piece} {f : Bool} {c : Nat → Nat} {nl nr : Nat}

def Fit (n : Nat) (edges es : List Nat) :=
  es.Sublist edges ∧ es.length = n ∧ es.Pairwise (fun a b => a &&& b = 0)

theorem Fit.mem {n : Nat} {es edges : List Nat} (h : Fit n edges es) :
    es ∈ select n 0 edges := by
  rw [← h.2.1]
  exact covered h.1 h.2.2 (by simp)

theorem Cleared.paint {base edges a b : List Nat} (v : Cleared nl nr base edges)
    (ma : Fit nl edges a) (mb : Fit nr edges b) :
    ∃ (f : Bool) (c : Nat → Nat), Paint base a b f c := by
  obtain ⟨n,k,h⟩ := v
  obtain ⟨i,_,f,l,r,ext⟩ := h (side k a) (List.mem_map.mpr ⟨a,ma.mem,rfl⟩)
    (side k b) (List.mem_map.mpr ⟨b,mb.mem,rfl⟩)
  have atPt (p) (hp : p < 11) : PointGood i ((pile base p).map k) :=
    ext _ (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)
  refine ⟨f,fun t => Tint.read i (k t),?_,?_,atArm l,atArm r⟩
  · intro p hp
    apply unique
    simpa only [List.map_map,Function.comp_def] using (atPt p hp).1
  · intro p hp t mem
    exact (atPt p hp).2 (k t) (List.mem_map.mpr ⟨t,mem,rfl⟩)

theorem Cleared.realize (v : Cleared nl nr base edges) (ma : Fit nl edges a) (mb : Fit nr edges b) :
    Realized base a b := by
  obtain ⟨g,k,col⟩ := v.paint ma mb
  refine ⟨paint13 k g,rfl,?_⟩
  intro x y hx hy meet eq
  have e := congrArg Fin.val eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some t =>
      obtain ⟨r,lt⟩ := col.read (u:=t) hy
      rw [r] at e
      exact False.elim (Nat.ne_of_lt lt e.symm)
  | some t =>
    obtain ⟨r,lt⟩ := col.read (u:=t) hx
    rw [r] at e
    cases y with
    | none => exact False.elim (Nat.ne_of_lt lt e)
    | some s =>
      rw [(col.read (u:=s) hy).1] at e
      exact congrArg some (col.proper hx hy meet e)

theorem Cleared.transport {I : Type} {meets : I → I → Prop}
    (v : Cleared nl nr base edges) (ma : Fit nl edges a) (mb : Fit nr edges b)
    (slot : I → Option Piece) (allow : ∀ i, Use base a b (slot i))
    (inj : ∀ i j, slot i = slot j → i = j)
    (inc : ∀ i j, meets i j → Touch a b (slot i) (slot j)) :
    ∃ c : I → Fin 13, ∀ i j, i ≠ j → meets i j → c i ≠ c j := by
  obtain ⟨k,_,ok⟩ := v.realize ma mb
  exact ⟨fun i => k (slot i),fun i j ne m e => ne (inj i j (ok _ _ (allow i) (allow j) (inc i j m) e))⟩


namespace Frame
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame}

def Cert (nl nr : Nat) (ts : List Nat) :=
  ∃ base edges, Cleared nl nr base edges ∧ covers ts base edges

theorem Space.rectColour (s : Space g Q) (v : Cleared nl nr base edges) (bas : HasBase g Q base)
    (ma : Fit nl edges a) (mb : Fit nr edges b) (lists : Lists g Q a b) :
    EFL13Completion.Colorable Q := by
  have each (U : ↥Q) : ∃ t, Label g U.val t := s.classify U.property
  choose slot lab using each
  apply v.transport ma mb slot
  · intro U
    exact s.allow U.property lists bas (lab U)
  · intro U V eq
    exact Subtype.ext (s.unique U.property V.property (lab U) (eq.symm ▸ lab V))
  · rintro U V ⟨p,hp,kp⟩
    exact s.touch U.property V.property lists (lab U) (lab V) hp kp

theorem Space.fitsAny {n : Nat} (s : Space g Q) (distinct : edges.Nodup) (valid : HasEdges g Q edges)
    (count : (g.limbs Q h).card = n) :
    ∃ es, Fit n edges es ∧ ∀ e, e ∈ es ↔ ∃ L ∈ Q, g.limb L h ∧ g.code L = e := by
  let tags := (g.limbs Q h).image g.code
  let es := edges.filter (fun e => decide (e ∈ tags))
  have mem (e) : e ∈ es ↔ ∃ L ∈ g.limbs Q h, g.code L = e := by
    rw [← mem_image]
    change e ∈ es ↔ e ∈ tags
    simp only [es,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro he
    obtain ⟨L,l,rfl⟩ := mem_image.mp he
    exact valid h L l
  have sub : es.Sublist edges := List.filter_sublist
  have uni : es.Nodup := distinct.sublist sub
  have eq : es.toFinset = tags := by
    ext e
    rw [List.mem_toFinset,mem,← mem_image]
  have size : es.length = n := by
    rw [← List.toFinset_card_of_nodup uni,eq]
    refine (card_image_of_injOn ?_).trans count
    intro L m M n e
    obtain ⟨l,ne,t,i⟩ := limbMem.mp m
    have d := s.deleteOne l ne i
    exact g.bigEq s.lin l (limbMem.mp n).1 (by omega) e
  refine ⟨es,⟨sub,size,?_⟩,?_⟩
  · apply (List.nodup_iff_pairwise_ne.mp uni).imp_of_mem
    intro a b ha hb ne
    obtain ⟨L,l,rfl⟩ := (mem a).mp ha
    obtain ⟨M,m,rfl⟩ := (mem b).mp hb
    exact s.disjoint l m ne
  · intro e
    simp only [mem,limbMem,and_assoc]

theorem Space.rectBase (s : Space g Q) (v : Cleared nl nr base edges) (distinct : edges.Nodup)
    (valid : HasEdges g Q edges) (bas : HasBase g Q base)
    (cnt : ∀ h : Bool, (g.limbs Q h).card = if h then nr else nl) : Colorable Q := by
  obtain ⟨l,ml,al⟩ := s.fitsAny (n:=nl) distinct valid (cnt false)
  obtain ⟨r,mr,ar⟩ := s.fitsAny (n:=nr) distinct valid (cnt true)
  apply s.rectColour v bas ml mr
  intro h
  cases h
  · exact al
  · exact ar

theorem Space.rectModel {ts : List Nat} (s : Space g Q) (modl : Models g Q ts) (cert : Cert nl nr ts)
    (cnt : ∀ h : Bool, (g.limbs Q h).card = if h then nr else nl) : Colorable Q := by
  obtain ⟨bs,es,valid,hc⟩ := cert
  obtain ⟨nd,full⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  apply s.rectBase valid (of_decide_eq_true nd) _ _ cnt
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


end Frame
end EFL13M33Three.Cross.Grid
namespace EFL13M33Three.Cross.Norm
open Finset EFL13Geometry EFL13Completion EFLFan Grid Outside
open Outside.Regular.Leaf
variable {Q : Family} {x y z : P}
theorem limbN {n : Nat} {g : Frame} (pivot : g.pivot ∈ tri Q)
    (h : Bool) (d : degree Q (g.hub h) = n + 1) : (g.limbs Q h).card = n := by
  have eq : g.limbs Q h = (atPt (tri Q) (g.hub h)).erase g.pivot := by
    ext L
    simp only [Frame.limbs,atPt,tri,mem_filter,mem_erase]
    constructor
    · exact fun ⟨m,n,t,i⟩ => ⟨n,⟨m,t⟩,i⟩
    · exact fun ⟨n,⟨m,t⟩,i⟩ => ⟨m,n,t,i⟩
  have hit : g.pivot ∈ atPt (tri Q) (g.hub h) := mem_filter.mpr ⟨pivot,g.hubIn h⟩
  change (atPt (tri Q) (g.hub h)).card = n + 1 at d
  rw [eq,card_erase_of_mem hit,d,Nat.add_sub_cancel]


def RectCatalog := ∀ t ∈ Frame.catalog, Frame.Cert 4 3 t

theorem fiveFour (tables : RectCatalog) (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (ne : x ≠ y) (pivot : ∃ T ∈ tri Q, x ∈ T ∧ y ∈ T)
    (dx : degree Q x = 5) (dy : degree Q y = 4)
    (top : ∀ v, degree Q v ≤ degree Q x)
    (best : ∀ u v, OrderedHubs Q u v → degree Q u = degree Q x → degree Q v ≤ degree Q y)
    (four : (rest Q x y).card = 4) : Colorable Q := by
  obtain ⟨T,t,i,j⟩ := pivot
  obtain ⟨z,xz,yz,rfl⟩ := third (mem_filter.mp t).2 i j ne
  have cap : degree Q z ≤ 4 := by
    by_contra! h
    have hub : OrderedHubs Q x z := ⟨xz,⟨_,t,by simp,by simp⟩,by omega,top z⟩
    have := best x z hub rfl
    omega
  obtain ⟨g,rfl,rfl,rfl,ts,h,modl⟩ := place lin ne xz yz t four cap
  have sp : g.Space Q := ⟨lin,lo,hi,(mem_filter.mp t).1⟩
  apply sp.rectModel modl (tables ts h)
  intro k
  apply limbN t
  cases k
  · exact dx
  · exact dy

theorem twelve (tables : RectCatalog) (lin : Linear Q)
    (lo : ∀ L ∈ Q, 2 ≤ L.card) (hi : ∀ L ∈ Q, L.card ≤ 3)
    (t : count Q 3 = 12) (no : ¬ Colorable Q) :
    ∃ x y, OrderedHubs Q x y ∧
      (degree Q x,degree Q y) ∈ ([(5,3),(4,4),(4,3)] : List (Nat × Nat)) ∧
      (∀ v, degree Q v ≤ degree Q x) ∧
      (∀ u v, OrderedHubs Q u v → degree Q u = degree Q x → degree Q v ≤ degree Q y) ∧
      (rest Q x y).card + degree Q x + degree Q y = 13 := by
  obtain ⟨_,x,y,hub,ls,top,best,n⟩ := Table.remainder lin lo hi (by omega) (by omega) no
  change (rest Q x y).card + degree Q x + degree Q y = count Q 3 + 1 at n
  rw [t] at n
  rw [Table.lastHubs,t] at ls
  rcases List.mem_cons.mp ls with eq | tail
  · obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact (no (fiveFour tables lin lo hi hub.1 hub.2.1 a b top best (by omega))).elim
  exact ⟨x,y,hub,tail,top,best,n⟩

end EFL13M33Three.Cross.Norm
