module
public import EFL13.M33Three.QuadNineMarkTable
@[expose] public section
namespace EFL13M33Three.QuadNine.ThreeShort.Mark
open Finset LL EFL13Completion Stripe3
open EFL13Geometry (Family)
open EFLOuter (mask bit_mask mask_injective)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Short (A : Family) : Prop where
  row : Row firstNine A
  size : A.card = 3
  zero : (0 : Point) ∉ support A
  one : (1 : Point) ∉ support A
  off : Disjoint A fullRow

variable {A B C : Family} {a b c : Item}
def Rep (A : Family) (v : Item) := A.image mask = v.1.toFinset

theorem Short.get (h : Short A) : ∃ v ∈ items, Rep A v := by
  obtain ⟨r,m,eq⟩ := targetOK h.row h.size h.zero h.one h.off
  rw [← exactItems] at m
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
  exact ⟨v,n,eq⟩

theorem Rep.bit (h : Rep A a) (i : ℕ) :
    (ticket a).1.testBit i = true ↔ i ∈ A.image mask := by
  rw [h, List.mem_toFinset]
  exact marks_bit _ _

theorem Rep.apart (p : Rep A a) (q : Rep B b) (d : Disjoint A B) :
    (ticket a).1 &&& (ticket b).1 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,p.bit,q.bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
  rintro ⟨m,n⟩
  obtain ⟨M,h,rfl⟩ := mem_image.mp m
  obtain ⟨N,j,eq⟩ := mem_image.mp n
  exact disjoint_left.mp d h (mask_injective eq ▸ j)

theorem Rep.distinct (p : Rep A a) (q : Rep B b) (d : Disjoint A B) (s : Short A) :
    ticket a ≠ ticket b := by
  intro he
  obtain ⟨M,m⟩ := card_pos.mp (show 0 < A.card by rw [s.size];decide)
  have y := (p.bit _).mpr (mem_image_of_mem mask m)
  rw [he,q.bit] at y
  obtain ⟨N,n,eq⟩ := mem_image.mp y
  exact disjoint_left.mp d m (mask_injective eq ▸ n)

theorem compatible (sa : Short A) (sb : Short B)
    (pa : Rep A a) (pb : Rep B b) (pc : Rep C c)
    (d : Disjoint A B) (e : Disjoint A C) (f : Disjoint B C)
    (ma : a ∈ items) (mb : b ∈ items) (mc : c ∈ items) :
    ∃ k < keys.length, a.2.testBit k = true ∧ b.2.testBit k = true ∧ c.2.testBit k = true := by
  let U : Finset Stripe3.Ticket := {ticket a,ticket b,ticket c}
  have ab := pa.distinct pb d sa
  have ac := pa.distinct pc e sa
  have bc := pb.distinct pc f sb
  have n : U.card = 3 := by simp [U,ab,ac,bc]
  have sep : Apart U := by
    intro x h y k ne
    simp only [U,mem_insert,mem_singleton] at h k
    rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl
    · contradiction
    · exact pa.apart pb d
    · exact pa.apart pc e
    · exact pb.apart pa d.symm
    · contradiction
    · exact pb.apart pc f
    · exact pc.apart pa e.symm
    · exact pc.apart pb f.symm
    · contradiction
  have sub : ∀ v ∈ U, v ∈ items.map ticket := by
    intro v h
    simp only [U,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact List.mem_map_of_mem ma
    · exact List.mem_map_of_mem mb
    · exact List.mem_map_of_mem mc
  obtain ⟨k,g,l⟩ := walk_ok 3 covered n sep sub
  exact ⟨k,List.mem_range.mp ((marks_bit _ _).mp g),
    l (ticket a) (by simp [U]),l (ticket b) (by simp [U]),l (ticket c) (by simp [U])⟩

theorem Rep.rain (p : Rep A a) (ma : a ∈ items) {k} (m : k < keys.length)
    (bit : a.2.testBit k = true) : Rainbow (label keys[k]!) (shade keys[k]!) A := by
  have h := List.all_eq_true.mp checked _ ma
  have z := List.all_eq_true.mp (show (List.range keys.length).all _ = true from h)
    k (List.mem_range.mpr m)
  exact rootRain p (by simpa only [bit,Bool.not_true,Bool.false_or] using z)

theorem bank (sa : Short A) (sb : Short B) (sc : Short C)
    (d : Disjoint A B) (e : Disjoint A C) (f : Disjoint B C) :
    ∃ p : Lab, ∃ u : Shade, Set.InjOn p (↑firstNine : Set Point) ∧ u = middle p {0,3} ∧
      u ≠ p 0 ∧ Rainbow p (p 0) fullRow ∧ Rainbow p u fullRow ∧
      Rainbow p u A ∧ Rainbow p u B ∧ Rainbow p u C := by
  obtain ⟨a,ma,pa⟩ := sa.get
  obtain ⟨b,mb,pb⟩ := sb.get
  obtain ⟨c,mc,pc⟩ := sc.get
  obtain ⟨k,m,ha,hb,hc⟩ := compatible sa sb pa pb pc d e f ma mb mc
  have mem : keys[k]! ∈ keys := by rw [getElem!_pos keys k m];exact List.getElem_mem m
  have start := List.all_eq_true.mp starts _ mem
  simp only [startOK,Bool.and_eq_true,bne_iff_ne] at start
  obtain ⟨⟨⟨ok,ne⟩,s⟩,t⟩ := start
  exact ⟨_,_,label_ok ok,rfl,ne,rootRain fullEq t,rootRain fullEq s,
    pa.rain ma m ha,pb.rain mb m hb,pc.rain mc m hc⟩

end EFL13M33Three.QuadNine.ThreeShort.Mark
