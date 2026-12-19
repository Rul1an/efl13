module
public import EFL13.M33Three.QuadNineCliqueShape
public import EFL13.M33Three.QuadNineTwoBases
public import EFL13.M33Three.QuadNineMove
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {F : Family} {L : Line}
namespace Clique
open EFLOuter (mask mask_injective)
def large (b : Bool) : Family :=
  if b then {{0,4},{1,5},{2,6},{7,8}} else {{0,4},{1,5},{2,6},{3,7}}
def square : Line := {0,1,2,3}

theorem readRows {A : Family} {σ : Point ↪ Point} {r : Rep}
    (h : reprOf A σ r) : send σ A = base r := by
  ext e
  constructor
  · intro m
    obtain ⟨f,k,rfl⟩ := mem_image.mp m
    have i : mask (f.map σ) ∈ r.toFinset := h ▸ mem_image_of_mem (fun f : Line => mask (f.map σ)) k
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp i,by
      ext x
      simp [EFLMask.decode,EFLOuter.bit_mask]⟩)
  · intro m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    have i : x ∈ r.toFinset := List.mem_toFinset.mpr hx
    rw [← h] at i
    obtain ⟨f,k,rfl⟩ := mem_image.mp i
    exact mem_image.mpr ⟨f,k,by ext y; simp [EFLMask.decode,EFLOuter.bit_mask]⟩

theorem supp (B : Family) (σ : Point ↪ Point) :
    (support B).map σ = support (send σ B) := by
  ext x
  constructor
  · intro m
    obtain ⟨y,h,rfl⟩ := mem_map.mp m
    exact (support_send σ B y).mpr h
  · intro m
    obtain ⟨e,h,i⟩ := mem_biUnion.mp m
    obtain ⟨f,k,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp i
    exact mem_map.mpr ⟨y,mem_biUnion.mpr ⟨f,k,hy⟩,rfl⟩

theorem compose (A : Family) (τ σ : Point ↪ Point) :
    send (τ.trans σ) A = send σ (send τ A) := by
  simp [send,image_image,Function.comp_def,map_map]

def embed (f : Point → Point) (h : ∀ i j, f i = f j → i = j) : Point ↪ Point := ⟨f,fun {i j} => h i j⟩
def permA := embed ![4,0,5,1,2,6,3,7,8,9,10,11,12] (by decide +kernel)
def permC := embed ![0,4,1,5,6,2,7,8,3,9,10,11,12] (by decide +kernel)

def Thin (A : Family) (V : Line) := ∀ e ∈ A, (e ∩ V).card ≤ 1

theorem lastStep (t : PairState) (m : t ∈ TwoBases.ends) (h : Thin (base t.1) (support (base t.2))) :
    ∃ (σ : Point ↪ Point) (b : Bool), firstNine.map σ = firstNine ∧
      (support (base t.2)).map σ = square ∧ send σ (base t.1) = large b := by
  simp only [TwoBases.ends,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exfalso;revert h;unfold Thin;decide +kernel
  · exfalso;revert h;unfold Thin;decide +kernel
  · exact ⟨permA,false,by decide +kernel⟩
  · exfalso;revert h;unfold Thin;decide +kernel
  · exact ⟨permC,true,by decide +kernel⟩
theorem longRow (T : Order4 F L) (S : Quad F L)
    (form : T.form = (4,2,2,2))
    (eq12 : support (T.R 1) = support (T.R 2))
    (eq13 : support (T.R 1) = support (T.R 3)) :
    ∃ (σ : Point ↪ Point) (b : Bool), (outside L).map σ = firstNine ∧
      (support (T.R 1)).map σ = square ∧ send σ (T.R 0) = large b := by
  have sizes := form
  simp only [Order4.form,Prod.mk.injEq] at sizes
  obtain ⟨t,m,τ,h,a,d⟩ := TwoBases.reducePair S.nine (T.edge S 0)
    (T.edge S 1) sizes.1 sizes.2.1 (T.apart S (by decide))
  have thin : Thin (base t.1) (support (base t.2)) := by
    rw [← readRows a,← readRows d,← supp]
    intro e he
    obtain ⟨f,k,rfl⟩ := mem_image.mp he
    rw [← map_inter,card_map]
    exact T.cliqueLong S form eq12 eq13 f k
  obtain ⟨σ,b,lab,v,l⟩ := lastStep t m thin
  refine ⟨τ.trans σ,b,?_,?_,?_⟩
  · rw [← map_map,h,lab]
  · rw [← map_map,supp,readRows d,v]
  · rw [compose,readRows a,l]
end Clique
end EFL13M33Three.QuadNine
