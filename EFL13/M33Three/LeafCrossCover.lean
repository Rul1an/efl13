module
public import EFL13.M33Three.LeafCrossMatch
@[expose] public section
namespace EFL13M33Three.Cross.Grid.Frame
open Finset EFL13Geometry EFL13Completion EFLMask
variable {Q : Family} {L M : Line} {p q : Pt} {h : Bool} {g : Frame} {a b base edges : List Nat}

def gap (ts : List Nat) (i j : Nat) :=
  ts.all fun t => !(t.testBit i && t.testBit j)

def covers (ts base edges : List Nat) :=
  decide edges.Nodup && (ts.all fun t => base.contains t) &&
  (List.range 11).all fun i => (List.range 11).all fun j =>
    i == j || !(gap ts i j) ||
    (base.contains (2^i+2^j) && (i == 10 || j == 10 || edges.contains (2^i+2^j)))

def Certified (ts : List Nat) := ∃ base edges, Valid base edges ∧ covers ts base edges

def Models (g : Frame) (Q : Family) (ts : List Nat) :=
  ∀ t, t ∈ ts ↔ ∃ U ∈ Q, U.card = 3 ∧ g.x ∉ U ∧ g.y ∉ U ∧ g.code U = t

variable {ts : List Nat}

theorem freePair {i j : Nat} (hc : covers ts base edges)
    (hi : i < 11) (hj : j < 11) (ne : i ≠ j) (free : gap ts i j) :
    2^i+2^j ∈ base ∧ (i ≠ 10 → j ≠ 10 → 2^i+2^j ∈ edges) := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp [ne,free] at t
  exact ⟨t.1,fun x y => by simpa [x,y] using t.2⟩

theorem Space.gap (s : Space g Q) (modl : Models g Q ts) (m : L ∈ Q)
    (eq : g.out L = {p,q}) (ne : p ≠ q) :
    gap ts (g.lab p).val (g.lab q).val := by
  have inL (r) (k : r ∈ g.out L) := (g.outside.mp k).1
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨U,u,c,x,y,rfl⟩ := (modl t).mp ht
  suffices ¬ ((g.code U).testBit (g.lab p).val && (g.code U).testBit (g.lab q).val) = true by simp [Bool.eq_false_iff.mpr this]
  intro bad
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp bad
  have sameL := same s.lin m u ne (inL p (by simp [eq])) (inL q (by simp [eq]))
    (g.outside.mp (g.bit.mp l)).1 (g.outside.mp (g.bit.mp r)).1
  subst U
  rw [out,erase_eq_of_notMem x,erase_eq_of_notMem y] at eq
  rw [eq,card_pair ne] at c
  contradiction

theorem Space.pair (s : Space g Q) (modl : Models g Q ts) (hc : covers ts base edges)
    (m : L ∈ Q) (size : (g.out L).card = 2) :
    g.code L ∈ base ∧ (g.z ∉ g.out L → g.code L ∈ edges) := by
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp size
  have di := g.outside.mp (show u ∈ g.out L by simp [eq])
  have dj := g.outside.mp (show v ∈ g.out L by simp [eq])
  have ni : (g.lab u).val ≠ (g.lab v).val := fun e => ne (g.lab.injective (Fin.ext e))
  have found := freePair hc (g.small di.2.1 di.2.2) (g.small dj.2.1 dj.2.2) ni (s.gap modl m eq ne)
  have sum : g.code L = 2^(g.lab u).val + 2^(g.lab v).val := by
    simp [code,eq,mask,ne]
  rw [sum]
  refine ⟨found.1,?_⟩
  intro miss
  apply found.2
  · intro a
    have e : u = g.z := g.lab.injective (by rw [g.lz];exact Fin.ext a)
    exact miss (e ▸ (by simp [eq] : u ∈ g.out L))
  · intro a
    have e : v = g.z := g.lab.injective (by rw [g.lz];exact Fin.ext a)
    exact miss (e ▸ (by simp [eq] : v ∈ g.out L))

theorem Space.fromModel (s : Space g Q) (modl : Models g Q ts) (cert : Certified ts)
    (cnt : ∀ h, (g.limbs Q h).card = 3) : Colorable Q := by
  obtain ⟨bs,es,valid,hc⟩ := cert
  obtain ⟨nd,full⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  apply s.byBase valid (of_decide_eq_true nd) _ _ cnt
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
