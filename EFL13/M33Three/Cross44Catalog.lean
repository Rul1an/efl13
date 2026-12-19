module
public import EFL13.M33Three.Cross44Set0
public import EFL13.M33Three.Cross44Set1
public import EFL13.M33Three.Cross44Set2
public import EFL13.M33Three.Cross44Set3
public import EFL13.M33Three.Cross44Set4
public import EFL13.M33Three.Cross44Set5
@[expose] public section

namespace EFL13M33Three.Cross.Grid.Frame
def catalog : List (List Nat) := [catalog0,catalog1,catalog2,catalog3,catalog4,catalog5].flatten
theorem allSixty : ∀ t ∈ catalog, Certified t := by
  intro t h
  obtain ⟨b,h,k⟩ := List.mem_flatten.mp h
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch0 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch1 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch2 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch3 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch4 _ k
  rcases List.mem_cons.mp h with e|h
  · subst b; exact batch5 _ k
  simp at h
theorem sixty (g : Frame) (Q : EFL13Geometry.Family) (s : Space g Q)
    (cnt : ∀ h, (g.limbs Q h).card = 3)
    (form : ∃ t ∈ catalog, Models g Q t) : EFL13Completion.Colorable Q := by
  obtain ⟨t,m,modl⟩ := form
  exact s.fromModel modl (allSixty t m) cnt

end EFL13M33Three.Cross.Grid.Frame
