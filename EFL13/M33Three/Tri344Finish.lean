module
public import EFL13.M33Three.Tri344Bands
public import EFL13.M33Three.Tri345Transfer
@[expose] public section
namespace EFL13M33Three.Tri344
open EFL13Geometry EFL13Completion Finset BKW NineSplit
open FourRepair Outside Tri345
variable {Q : Family} {T : Line} {x y z w a b c : Fin 13}

theorem closeRows (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : T = {a,b,c}) (ht : T ∈ tri Q)
    (sa : (adj Q a).card = 4) (sb : (adj Q b).card = 4) (six : (adj Q c).card = 6)
    (hx : x ∈ adj Q c) (hz : z ∈ adj Q c)
    (dx : Disjoint ({x,y} : Line) T) (dz : Disjoint ({z,w} : Line) T)
    (d : Disjoint ({x,y} : Line) ({z,w} : Line))
    (nine : Nine (insert ({c,z} : Line) (insert ({c,x} : Line)
      (insert T (core Q T \ {({x,y} : Line),({z,w} : Line)}))))) : Colorable Q := by
  let C := (adj Q c).erase x |>.erase z
  have xz : x ≠ z := fun e => disjoint_left.mp d (mem_insert_self _ _) (by simp [e])
  have three := (mem_filter.mp ht).2
  have sc : C.card = 4 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨xz.symm,hz⟩),card_erase_of_mem hx,six]
  have xc : x ∉ C := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have zc : z ∉ C := notMem_erase _ _
  have sub : C ⊆ adj Q c := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  obtain ⟨u,ux,_,nu,sx⟩ := pad (x := x) three
    (disjoint_left.mp dx (by simp : y ∈ ({x,y} : Line)))
    (show ({z,w} : Line).card ≤ 2 from (card_insert_le _ _).trans (by simp))
    (disjoint_left.mp d (by simp))
  have uz : u ≠ z := fun e => nu (by simp [e])
  have uw : u ≠ w := fun e => nu (by simp [e])
  have xw : x ≠ w := fun e => disjoint_left.mp d (mem_insert_self _ _) (by simp [e])
  obtain ⟨v,vz,_,nv,sz'⟩ := pad (x := z) three
    (disjoint_left.mp dz (by simp : w ∈ ({z,w} : Line)))
    (show ({x,u} : Line).card ≤ 2 from (card_insert_le _ _).trans (by simp))
    (by simp [xw.symm,uw.symm])
  have xv : x ≠ v := fun e => nv (by simp [← e])
  have uv : u ≠ v := fun e => nv (by simp [← e])
  have pl := place sa sb sc xc zc ux.symm xz xv uz uv vz.symm
  obtain ⟨R,sep,h0,h1,ra,rb,rc⟩ := bands sa sb sc ab ac bc eq dx dz sx sz'
    (fun _ h => excluded lin h ht (by simp [eq]))
    (fun _ h => excluded lin h ht (by simp [eq]))
    (fun _ h => excluded lin (sub h) ht (by simp [eq])) pl
  apply join4 nine R sep
  intro L l no
  simp only [mem_insert,mem_sdiff,mem_singleton,not_or] at no
  obtain ⟨nz,nx,nt,ng⟩ := no
  by_cases m : L ∈ core Q T
  · have alt : L = {x,y} ∨ L = {z,w} := by tauto
    rcases alt with e|e
    · exact ⟨0,e.symm ▸ h0⟩
    exact ⟨1,e.symm ▸ h1⟩
  have missing : ¬ (L.card = 3 ∨ Disjoint L T) :=
    fun h => m (mem_filter.mpr ⟨mem_erase.mpr ⟨nt,l⟩,h⟩)
  obtain ⟨r,rl,rt⟩ := not_disjoint_iff.mp (not_or.mp missing).2
  have two : L.card = 2 := by have := sz _ l;have := cap _ l;have := (not_or.mp missing).1;omega
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (L.erase r).card = 1 by rw [card_erase_of_mem rl,two])
  have pr := (mem_erase.mp (show p ∈ L.erase r by rw [hp];simp)).1
  have id : ({r,p} : Line) = L := by rw [← hp,insert_erase rl]
  have pp : p ∈ adj Q r := adj_iff.mpr ⟨pr.symm,by rwa [id]⟩
  rw [← id]
  simp only [eq,mem_insert,mem_singleton] at rt
  rcases rt with e|e|e
  · subst r; exact ra p pp
  · subst r; exact rb p pp
  subst r
  exact rc p (mem_erase.mpr ⟨fun h => nz (by rw [← id,h]),
    mem_erase.mpr ⟨fun h => nx (by rw [← id,h]),pp⟩⟩)
end EFL13M33Three.Tri344
