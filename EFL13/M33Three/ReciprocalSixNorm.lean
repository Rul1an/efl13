module
public import EFL13.M33Three.ReciprocalSixNames
public import EFL13.M33Three.ReciprocalSixSpec
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
open EFL13Geometry EFL13Completion EFLMask Finset
variable {Q : Family}
set_option maxHeartbeats 6400000

def mapped (σ : Equiv.Perm Pt) (T : Line) := mask (T.map σ.toEmbedding)
theorem threeFixed (r : Special Q) (i j k : Fin 3) (nd : [i,j,k].Nodup) :
    single Q = {insert (r.h i) (r.e i),insert (r.h j) (r.e j),insert (r.h k) (r.e k)} := by
  apply Subset.antisymm
  · intro T m
    obtain ⟨v,rfl⟩ := r.covers _ m
    have key : ∀ i j k v : Fin 3, [i,j,k].Nodup → v = i ∨ v = j ∨ v = k := by decide +kernel
    rcases key i j k v nd with rfl|rfl|rfl <;> simp
  exact insert_subset (r.member i) (insert_subset (r.member j) (singleton_subset_iff.mpr (r.member k)))

theorem normalize (r : Special Q) (size : (upper18 Q).card = 6) :
    ∃ σ : Equiv.Perm Pt, ∃ p ∈ plans, Aligned Q σ ∧
      (single Q).image (mapped σ) = p.1.toFinset := by
  obtain ⟨i,j,k,nd,s⟩ := fiveShapes r
  have eq := threeFixed r i j k nd
  have A := r.low i
  have B := r.low j
  have C := r.low k
  rcases s with s|s|s|s|s
  · obtain ⟨x,y,z,nx,ea,eb,ec⟩ := s
    rw [ea] at A
    rw [eb] at B
    rw [ec] at C
    have low : ∀ vv ∈ [x,y,z], vv ∈ (upper18 Q)ᶜ := by
      simp only [insert_subset_iff,singleton_subset_iff] at A B C
      simp only [List.forall_mem_cons]
      tauto
    obtain ⟨σ,al,hi,hj,hk,im⟩ := assignNames r size i j k nd [x,y,z] [6,7,8] nx low (by decide) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at im
    obtain ⟨ex,ey,ez⟩ := im
    refine ⟨σ,([193,386,324],[6,5,4,3,2,1,0]),by decide,al,?_⟩
    rw [eq,ea,eb,ec]
    simp only [image_insert,image_singleton,mapped,map_insert,map_singleton,Equiv.coe_toEmbedding,
      hi,hj,hk,ex,ey,ez]
    decide +kernel
  · obtain ⟨x,y,z,t,nx,ea,eb,ec⟩ := s
    rw [ea] at A
    rw [eb] at B
    rw [ec] at C
    have low : ∀ vv ∈ [x,y,z,t], vv ∈ (upper18 Q)ᶜ := by
      simp only [insert_subset_iff,singleton_subset_iff] at A B C
      simp only [List.forall_mem_cons]
      tauto
    obtain ⟨σ,al,hi,hj,hk,im⟩ := assignNames r size i j k nd [x,y,z,t] [6,7,8,9] nx low (by decide) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at im
    obtain ⟨ex,ey,ez,et⟩ := im
    refine ⟨σ,([193,386,772],[6,5,4,3,2,0,1]),by decide,al,?_⟩
    rw [eq,ea,eb,ec]
    simp only [image_insert,image_singleton,mapped,map_insert,map_singleton,Equiv.coe_toEmbedding,
      hi,hj,hk,ex,ey,ez,et]
    decide +kernel
  · obtain ⟨x,y,z,t,nx,ea,eb,ec⟩ := s
    rw [ea] at A
    rw [eb] at B
    rw [ec] at C
    have low : ∀ vv ∈ [x,y,z,t], vv ∈ (upper18 Q)ᶜ := by
      simp only [insert_subset_iff,singleton_subset_iff] at A B C
      simp only [List.forall_mem_cons]
      tauto
    obtain ⟨σ,al,hi,hj,hk,im⟩ := assignNames r size i j k nd [x,y,z,t] [6,7,8,9] nx low (by decide) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at im
    obtain ⟨ex,ey,ez,et⟩ := im
    refine ⟨σ,([193,322,580],[6,5,4,3,2,1,0]),by decide,al,?_⟩
    rw [eq,ea,eb,ec]
    simp only [image_insert,image_singleton,mapped,map_insert,map_singleton,Equiv.coe_toEmbedding,
      hi,hj,hk,ex,ey,ez,et]
    decide +kernel
  · obtain ⟨x,y,z,t,u,nx,ea,eb,ec⟩ := s
    rw [ea] at A
    rw [eb] at B
    rw [ec] at C
    have low : ∀ vv ∈ [x,y,z,t,u], vv ∈ (upper18 Q)ᶜ := by
      simp only [insert_subset_iff,singleton_subset_iff] at A B C
      simp only [List.forall_mem_cons]
      tauto
    obtain ⟨σ,al,hi,hj,hk,im⟩ := assignNames r size i j k nd [x,y,z,t,u] [6,7,8,9,10] nx low (by decide) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at im
    obtain ⟨ex,ey,ez,et,eu⟩ := im
    refine ⟨σ,([193,386,1540],[6,5,4,3,2,0,1]),by decide,al,?_⟩
    rw [eq,ea,eb,ec]
    simp only [image_insert,image_singleton,mapped,map_insert,map_singleton,Equiv.coe_toEmbedding,
      hi,hj,hk,ex,ey,ez,et,eu]
    decide +kernel
  · obtain ⟨x,y,z,t,u,v,nx,ea,eb,ec⟩ := s
    rw [ea] at A
    rw [eb] at B
    rw [ec] at C
    have low : ∀ vv ∈ [x,y,z,t,u,v], vv ∈ (upper18 Q)ᶜ := by
      simp only [insert_subset_iff,singleton_subset_iff] at A B C
      simp only [List.forall_mem_cons]
      tauto
    obtain ⟨σ,al,hi,hj,hk,im⟩ := assignNames r size i j k nd [x,y,z,t,u,v] [6,7,8,9,10,11] nx low (by decide) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at im
    obtain ⟨ex,ey,ez,et,eu,ev⟩ := im
    refine ⟨σ,([193,770,3076],[6,5,4,3,2,1,0]),by decide,al,?_⟩
    rw [eq,ea,eb,ec]
    simp only [image_insert,image_singleton,mapped,map_insert,map_singleton,Equiv.coe_toEmbedding,
      hi,hj,hk,ex,ey,ez,et,eu,ev]
    decide +kernel
end EFL13M33Three.Outside.SmallBook.Six
