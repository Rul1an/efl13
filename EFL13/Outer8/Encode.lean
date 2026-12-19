module
public import EFL13.Outer8.Family
@[expose] public section
namespace EFLOuter8
open Finset EFLMask EFLRestColours EFL13RankSixCatalogue

private def coreCode (m : Nat) (c : Fin 6) := (m <<< 5) ||| (if c.val = 0 then 0 else 1 <<< (c.val-1))
private def crossCode (a x : Nat) := (1 <<< a) ||| (1 <<< (5+x))
private def freeN (space : List Nat) (key : Nat → Fin 6) (a x : Nat) :=
  !space.any (fun m => (key m).val == a+1 && m.testBit x)
private theorem rawList (space : List Nat) (key : Nat → Fin 6) :
    lineMasks space (pack space key) =
    31 :: ((space.map (fun m => coreCode m (key m))) ++
      (List.range 5).flatMap (fun a => ((List.range 8).filter (freeN space key a)).map (crossCode a))) := by
  simp [lineMasks,attach_pack,coreCode,List.map_map,Function.comp_def]
  rfl

theorem raw_cases (space : List Nat) (bound : ∀ m ∈ space, m < 256) (key : Nat → Fin 6) (M : LL.Line) :
    M ∈ rawFamily (lineMasks space (pack space key)) ↔ M = base ∨
      (∃ m ∈ space, M = lifted m (key m)) ∨ ∃ a x, available space key a x = true ∧ M = cross a x := by
  rw [rawFamily,rawList,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨m,mem,eq⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact .inl eq.symm
    rcases List.mem_append.mp rest with big | small
    · obtain ⟨l,h,rfl⟩ := List.mem_map.mp big
      exact .inr (.inl ⟨l,h,eq.symm.trans (decode_lift ⟨l,bound l h⟩ _)⟩)
    · obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp small
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp rest
      obtain ⟨xb,ok⟩ := List.mem_filter.mp hx
      let i : Fin 5 := ⟨a,List.mem_range.mp ha⟩
      let j : Pt := ⟨x,List.mem_range.mp xb⟩
      exact .inr (.inr ⟨i,j,ok,eq.symm.trans (cross_decode i j)⟩)
  · rintro (rfl | ⟨m,h,rfl⟩ | ⟨a,x,ok,rfl⟩)
    · exact ⟨31,List.mem_cons_self ..,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,h,rfl⟩)),
        decode_lift ⟨m,bound m h⟩ _⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a.val,List.mem_range.mpr a.isLt,
        List.mem_map.mpr ⟨x.val,List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,ok⟩,rfl⟩⟩)),cross_decode a x⟩

theorem encoded {F : Finset LL.Line} (g : LL.Space F) (bf : base ∈ F) {space : List Nat}
    (proj : projected outPoint F = sys space) (bound : ∀ m ∈ space, m < 256) :
    ∃ key : Nat → Fin 6, Owner F space key ∧ F = rawFamily (lineMasks space (pack space key)) := by
  obtain ⟨key,owner⟩ := exists_owner g bf proj
  refine ⟨key,owner,?_⟩
  ext M
  rw [raw_cases space bound]
  constructor
  · intro mf
    rcases line_cases g bf proj owner mf with b | large | ⟨a,x,rfl⟩
    · exact .inl b
    · exact .inr (.inl large)
    · exact .inr (.inr ⟨a,x,(cross_iff g bf proj owner a x).mp mf,rfl⟩)
  · rintro (rfl | ⟨m,hm,rfl⟩ | ⟨a,x,ok,rfl⟩)
    · exact bf
    · exact (owner m hm).1
    · exact (cross_iff g bf proj owner a x).mpr ok

theorem bounded : ∀ n ∈ lowSpaces, ∀ m ∈ n.2, m < 256 := by decide +kernel

theorem geometric_code {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (lf : L ∈ F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) (lo : (EFL13Rank5.H67 F L).card ≤ 1) :
    ∃ (p : Equiv.Perm LL.P), ∃ n ∈ lowSpaces, ∃ key : Nat → Fin 6,
      Owner (permFamily p.symm F) n.2 key ∧
      permFamily p.symm F = rawFamily (lineMasks n.2 (pack n.2 key)) := by
  obtain ⟨p,image,n,mem,proj⟩ := normal_labels g five cap lo
  have bf : base ∈ permFamily p.symm F := mem_image.mpr ⟨L,lf,by rw [← image];simp [map_map]⟩
  obtain ⟨key,owner,eq⟩ := encoded (EFL13R6Brug.space_perm p.symm g) bf proj (bounded n mem)
  exact ⟨p,n,mem,key,owner,eq⟩
end EFLOuter8
