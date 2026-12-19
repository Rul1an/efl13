module
public import EFL13.M33Three.ReciprocalTwoBatchLongJoint5
public import EFL13.M33Three.ReciprocalTwoBatchLongFive
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint
open Finset LL Mono39 Walk8 Fork7 EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 2400000
set_option autoImplicit false
variable {T A B X Y : Family} {e : Line}

def FreeEdge (T A : Family) (e : Line) : Prop :=
  e ∈ net firstNine T ∧ e ⊆ firstNine ∧ e.card = 2 ∧ ∀ d ∈ A, Disjoint e d

def Stops (T A B : Family) : Prop := ∀ e, FreeEdge T A e → e ∈ B

def ForcedIn (T A : Family) (e : Line) : Prop :=
  ∀ d, FreeEdge T (A.erase e) d → d = e

def NeededPair (T A B : Family) : Prop :=
  ∀ e ∈ A, e ∈ B → ForcedIn T A e ∨ ForcedIn T B e

theorem edgeStep (a : Row firstNine A) (f : FreeEdge T A e) :
    Row firstNine (insert e A) ∧ (insert e A).card = A.card + 1 := by
  obtain ⟨_,inside,two,fresh⟩ := f
  have ne : e ∉ A := by
    intro h
    have := disjoint_self.mp (fresh e h)
    simp [this] at two
  refine ⟨⟨?_,?_,?_⟩,card_insert_of_notMem ne⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|h
    · exact inside
    exact a.inside _ h
  · intro d hd
    rcases mem_insert.mp hd with rfl|h
    · exact two
    exact a.size _ h
  intro d hd g hg ng
  rcases mem_insert.mp hd with rfl|h <;> rcases mem_insert.mp hg with rfl|n
  · exact (ng rfl).elim
  · exact fresh _ n
  · exact (fresh _ h).symm
  exact a.apart _ h _ n ng

theorem rowBound4 (a : Row firstNine A) : A.card ≤ 4 := by
  have sub : support A ⊆ firstNine := by
    intro x h
    obtain ⟨d,m,t⟩ := mem_biUnion.mp h
    exact a.inside d m t
  have h := card_le_card sub
  rw [a.card, show firstNine.card = 9 by decide +kernel] at h
  omega

theorem saturate {A B : Family} (a : Row firstNine A) (s : A ⊆ net firstNine T)
    (b : Row firstNine B) (t : B ⊆ net firstNine T) (off : Disjoint A B) :
    ∃ U V, A ⊆ U ∧ B ⊆ V ∧ Row firstNine U ∧ U ⊆ net firstNine T ∧
      Row firstNine V ∧ V ⊆ net firstNine T ∧ Disjoint U V ∧ Stops T U V ∧ Stops T V U := by
  by_cases left : Stops T A B
  · by_cases right : Stops T B A
    · exact ⟨A,B,Subset.rfl,Subset.rfl,a,s,b,t,off,left,right⟩
    unfold Stops at right
    push Not at right
    obtain ⟨e,f,n⟩ := right
    obtain ⟨b',sz⟩ := edgeStep b f
    obtain ⟨U,V,i,j,h⟩ := saturate a s b' (insert_subset f.1 t) (disjoint_insert_right.mpr ⟨n,off⟩)
    exact ⟨U,V,i,(subset_insert _ _).trans j,h⟩
  unfold Stops at left
  push Not at left
  obtain ⟨e,f,n⟩ := left
  obtain ⟨a',sz⟩ := edgeStep a f
  obtain ⟨U,V,i,j,h⟩ := saturate a' (insert_subset f.1 s) b t (disjoint_insert_left.mpr ⟨n,off⟩)
  exact ⟨U,V,(subset_insert _ _).trans i,j,h⟩
termination_by 8 - (A.card + B.card)
decreasing_by all_goals have := rowBound4 a; have := rowBound4 b; first | have := rowBound4 a'; omega | have := rowBound4 b'; omega

theorem forcedSide (stop : Stops T A B) (b : Row firstNine B)
    (i : A ⊆ X) (x : Need T 4 X) (ex : e ∈ X) (ne : e ∉ A) : ForcedIn T X e := by
  have into : A ⊆ X.erase e := by
    intro d m
    exact mem_erase.mpr ⟨fun h => ne (h ▸ m),i m⟩
  have eb := stop e ⟨x.2.1 ex,x.1.inside _ ex,x.1.size _ ex,
    fun d m => x.1.apart e ex d (i m) (fun h => ne (h.symm ▸ m))⟩
  intro d f
  by_contra diff
  obtain ⟨dn,di,ds,df⟩ := f
  have db := stop d ⟨dn,di,ds,fun z m => df z (into m)⟩
  have add : FreeEdge T X d := by
    refine ⟨dn,di,ds,?_⟩
    intro z m
    by_cases h : z = e
    · subst z
      exact b.apart d db e eb diff
    exact df z (mem_erase.mpr ⟨h,m⟩)
  rcases x.2.2 with four|⟨_,no⟩
  · obtain ⟨r,c⟩ := edgeStep x.1 add
    have := rowBound4 r
    omega
  exact no ⟨d,add⟩

theorem reachNeeded (tri : ∀ M ∈ T, M.card = 3) (few : T.card ≤ 5)
    (lin : EFL13Geometry.Linear T) (a : Row firstNine A) (s : A ⊆ net firstNine T)
    (b : Row firstNine B) (t : B ⊆ net firstNine T) (off : Disjoint A B) :
    ∃ X Y, A ⊆ X ∧ B ⊆ Y ∧ Need T 4 X ∧ Need T 4 Y ∧ NeededPair T X Y := by
  obtain ⟨U,V,au,bv,u,us,v,vs,dis,l,r⟩ := saturate a s b t off
  obtain ⟨X,i,x,xs,xd⟩ := reachFive tri few lin u us (le_refl 4) (rowBound4 u)
  obtain ⟨Y,j,y,ys,yd⟩ := reachFive tri few lin v vs (le_refl 4) (rowBound4 v)
  refine ⟨X,Y,au.trans i,bv.trans j,⟨x,xs,xd⟩,⟨y,ys,yd⟩,?_⟩
  intro e ex ey
  by_cases h : e ∈ U
  · exact Or.inr (forcedSide r u j ⟨y,ys,yd⟩ ey (disjoint_left.mp dis h))
  exact Or.inl (forcedSide l v i ⟨x,xs,xd⟩ ex h)

end EFL13M33Three.QuadNine.OddThree.LongRows.Joint
