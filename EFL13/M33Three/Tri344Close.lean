module
public import EFL13.M33Three.Tri344Pick
public import EFL13.M33Three.Tri344Finish
public import EFL13.M33Three.Tri344Core
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside Tri345 NineSplit.Rise344
theorem blank8 {H : Family} {T : Line} {a b c : Fin 13}
    (eq : T = {a,b,c}) (g : Line → Fin 13)
    (sa : (through H a).card = 3) (sb : (through H b).card = 3) (sc : (through H c).card = 2) :
    ∃ k : Fin 13, k.val < 9 ∧ ∀ M ∈ H, (M ∩ T).Nonempty → g M ≠ k := by
  let S := (univ : Line).filter (fun x => x.val < 9)
  let F := through H a ∪ through H b ∪ through H c
  have large : S.card = 9 := by decide +kernel
  have small : F.card ≤ 8 := by
    have := card_union_le (through H a) (through H b)
    have := card_union_le (through H a ∪ through H b) (through H c)
    unfold F
    omega
  obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card
    (show (F.image g).card < S.card from card_image_le.trans_lt (by omega))
  obtain ⟨m,n⟩ := mem_sdiff.mp hk
  refine ⟨k,(mem_filter.mp m).2,?_⟩
  rintro M hM ⟨x,hx⟩ same
  obtain ⟨xm,xt⟩ := mem_inter.mp hx
  apply n
  refine mem_image.mpr ⟨M,?_,same⟩
  simp only [eq,mem_insert,mem_singleton] at xt
  simp only [F,through,mem_union,mem_filter]
  grind

theorem close344 (cat : ∀ s ∈ layer7, Tri344.Catalogue7 s)
    {Q : Family} (lin : Linear Q) (t : count Q 3 = 13) (cov : Covers Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    {a b c : Fin 13} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {T : Line} (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (da : degree Q a = 4) (db : degree Q b = 4) (dc : degree Q c = 3) :
    Colorable Q := by
  obtain ⟨g,low,ok⟩ := core344 cat lin t sz cap ab ac bc eq ht da db dc
  have ct : c ∈ T := by simp [eq]
  have rc := rowCount ht ct
  obtain ⟨k,lk,freeK⟩ := blank8 eq g (row_size ht (by simp [eq]) da)
    (row_size ht (by simp [eq]) db) (by omega)
  have nA : (adj Q a).card = 4 := by have := adj_size lin cov cap a;omega
  have nB : (adj Q b).card = 4 := by have := adj_size lin cov cap b;omega
  have nC : (adj Q c).card = 6 := by have := adj_size lin cov cap c;omega
  have away4 : (away Q T).card = 4 := by
    have := hits_exact lin ht
    have sum : ∑ p ∈ T, degree Q p = 11 := by simp [eq,ab,ac,bc,da,db,dc]
    omega
  obtain ⟨x,hx,z,hz,i,hi,j,hj,ij,d⟩ := pick lin eq ht away4 dc nC g k
  exact closeRows lin sz cap ab ac bc eq ht nA nB nC hx hz
    (avoids Q T g i (excluded lin hx ht ct)) (avoids Q T g j (excluded lin hz ht ct)) d
    (transfer345 ok sz cap low lk freeK hi hj ij)
end EFL13M33Three.Tri344
