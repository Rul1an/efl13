module
public import EFL13.M33Three.FiveVacancyChoose
public import EFL13.M33Three.FiveVacancySpokes

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset LL EFL13Completion
variable {F : Finset Line} {L : Line} {C : Line → Fin 13} {U : Line} {G : Board} {s : ℕ}

def emptyA (F : Finset Line) (L : Line) := L.filter fun a => r F L a = 0
def singleA (F : Finset Line) (L : Line) := L.filter fun a => r F L a = 1

def usable (F : Finset Line) (L : Line) (C : Line → Fin 13) (a : Point) (z : Cell) :=
  (a,z.1) ∈ E F L ∧ low z.2 ∉ cols F L C a ∪ cols F L C z.1

def boxes (v : ↥U → Shade) : Board := univ.image fun x : ↥U => (x.val,v x)

theorem boxes_size (v : ↥U → Shade) : (boxes v).card = U.card := by
  have inj : Function.Injective (fun x : ↥U => (x.val,v x)) :=
    fun _ _ h => Subtype.ext (Prod.mk.inj h).1
  unfold boxes
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]

theorem patching {M : ↥(singleA F L) → Line} {c : ↥(singleA F L) → Shade}
    (plan : Plan ↥(emptyA F L) G U M c) (three : U.card = 3)
    (ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z)
    (sz : ∀ j : ↥(singleA F L), ∀ z ∈ allowed G (M j) (c j), usable F L C j.val z) :
    ∃ R, Patch F L C R := by
  classical
  obtain ⟨f,h,safe,inj,diff,hi,ok⟩ := plan
  let R (a : Point) : Board := if t : a ∈ emptyA F L then boxes (f ⟨a,t⟩)
    else if t : a ∈ singleA F L then {h ⟨a,t⟩} else ∅
  have casesR (a) (z) (m : z ∈ R a) :
      (∃ i : ↥(emptyA F L), a=i.val ∧ ∃ x : ↥U, (x.val,f i x)=z) ∨
      (∃ j : ↥(singleA F L), a=j.val ∧ h j=z) := by
    unfold R at m
    split at m
    · next t => exact .inl ⟨⟨a,t⟩,rfl,by simpa [boxes] using m⟩
    split at m
    · next t => exact .inr ⟨⟨a,t⟩,rfl,(mem_singleton.mp m).symm⟩
    simp at m
  have off (i) (x : ↥U) (j) : (x.val,f i x) ≠ h j := by
    intro eq
    exact (mem_sdiff.mp (mem_filter.mp (ok j)).1).2 (mem_image.mpr ⟨(i,x),mem_univ _,eq⟩)
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro a _ z m
    rcases casesR a z m with ⟨i,rfl,x,rfl⟩|⟨j,rfl,rfl⟩
    · exact ez _ i.property _ (safe i x)
    · obtain ⟨q,r⟩ := mem_filter.mp (ok j)
      exact sz _ _ (mem_filter.mpr ⟨(mem_sdiff.mp q).1,r⟩)
  · intro a _ z m w n eq
    change z ∈ R a at m
    change w ∈ R a at n
    unfold R at m n
    split at m <;> rename_i t
    · simp only [t,↓reduceDIte] at n
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      obtain ⟨y,_,rfl⟩ := mem_image.mp n
      have e : x = y := Subtype.ext eq
      rw [e]
    simp only [t,↓reduceDIte] at n
    split at m <;> rename_i u <;> simp [u] at m n
    exact m.trans n.symm
  · intro a _ z m w n eq
    change z ∈ R a at m
    change w ∈ R a at n
    unfold R at m n
    split at m <;> rename_i t
    · simp only [t,↓reduceDIte] at n
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      obtain ⟨y,_,rfl⟩ := mem_image.mp n
      have e : x = y := inj ⟨a,t⟩ eq
      rw [e]
    simp only [t,↓reduceDIte] at n
    split at m <;> rename_i u <;> simp [u] at m n
    exact m.trans n.symm
  · intro a _ b _ z m n
    rcases casesR a z m with ⟨i,rfl,x,rfl⟩|⟨j,rfl,rfl⟩
    · rcases casesR b _ n with ⟨k,rfl,y,e⟩|⟨k,_,e⟩
      · have xy : y=x := Subtype.ext (Prod.mk.inj e).1
        subst y
        exact congrArg Subtype.val (diff x (Prod.mk.inj e).2.symm)
      · exact (off i x k e.symm).elim
    · rcases casesR b _ n with ⟨k,_,y,e⟩|⟨k,rfl,e⟩
      · exact (off k y j e).elim
      · exact congrArg Subtype.val (hi e.symm)
  · intro a ha
    by_cases q : r F L a = 0
    · have h0 : a ∈ emptyA F L := mem_filter.mpr ⟨ha,q⟩
      simp [R,h0,boxes_size,three,q]
    by_cases t : r F L a = 1
    · have h0 : a ∉ emptyA F L := fun m => q (mem_filter.mp m).2
      have h1 : a ∈ singleA F L := mem_filter.mpr ⟨ha,t⟩
      simp [R,h0,h1,t]
    omega

theorem solve {M : ↥(singleA F L) → Line} {c : ↥(singleA F L) → Shade}
    (g : Space F) (hl : L ∈ F) (five : L.card=5) (paint : Paint F L C)
    (pool : Pool G U s M c) (two : 2 ≤ s)
    (cap : 4*(emptyA F L).card+3*(singleA F L).card ≤ 6+s) (few : (emptyA F L).card ≤ 2)
    (ez : ∀ a ∈ emptyA F L, ∀ z ∈ G, usable F L C a z)
    (sz : ∀ j : ↥(singleA F L), ∀ z ∈ allowed G (M j) (c j), usable F L C j.val z) :
    Colorable F := by
  have plan : Plan ↥(emptyA F L) G U M c := pool.choose two
    (by simpa only [Fintype.card_coe] using cap) (by simpa only [Fintype.card_coe] using few)
  obtain ⟨R,patch⟩ := patching plan pool.three ez sz
  exact patch.complete g hl five paint

end EFL13M33Three.Vacancy
