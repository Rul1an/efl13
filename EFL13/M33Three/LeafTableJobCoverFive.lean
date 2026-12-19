module
public import EFL13.M33Three.LeafTableJobFive0
public import EFL13.M33Three.LeafTableJobFive1
public import EFL13.M33Three.LeafTableJobFive2
public import EFL13.M33Three.LeafTableJobFive3
public import EFL13.M33Three.LeafTableJobFive4
public import EFL13.M33Three.LeafTableJobFive5
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Table
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {ι : Type} [Fintype ι] {v : ι → P}
variable {B : ι → ι → Option C} {W F : ι → Finset C} {T : Finset C}
variable {G : ι → ι → Prop} {p q : P} {U V : Line} {a b : ι}
namespace Job
variable {n k : ℕ} {S : Scheme n k} {D : Fin n → ℕ} {A : Fin n → Finset C} {E : Fin n → Fin n → Prop}

set_option maxHeartbeats 6000000 in
theorem permit01222 : Permits (quint 0 1 2 2 2) := by
  intro G F h sz
  by_cases h01 : G 0 1
  · by_cases h02 : G 0 2
    · by_cases h03 : G 0 3
      · by_cases h04 : G 0 4
        · by_cases h12 : G 1 2
          · by_cases h13 : G 1 3
            · by_cases h14 : G 1 4
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m1023ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m511ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3} {0,1,2,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m767ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3} {0,1,2} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m255ok
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,4} {0,1,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m895ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,4} {0,1} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m383ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1} {0,1,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m639ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1} {0,1} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m127ok
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2,4} {0,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m959ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2} {0,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m447ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2,4} {0,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m703ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m191ok
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,4} {0,1,4} {0,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m831ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,4} {0,1} {0,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m319ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1} {0,1,4} {0,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m575ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1} {0,1} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m63ok
            · by_cases h14 : G 1 4
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m991ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m479ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3} {0,2,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m735ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3} {0,2} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m223ok
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,4} {0,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m863ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,4} {0} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m351ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1} {0,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m607ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1} {0} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m95ok
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,3,4} {0,2} {0,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m415ok
                  · by_cases h34 : G 3 4
                    · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,3} {0,2} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m159ok
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,4} {0} {0,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m287ok
                  · by_cases h34 : G 3 4
                    · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1} {0} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m31ok
          · by_cases h13 : G 1 3
            · by_cases h14 : G 1 4
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m1007ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m495ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3} {0,1,2,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m751ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3} {0,1,2} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m239ok
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,4} {0,1,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m879ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,4} {0,1} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m367ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0} {0,1,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m623ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0} {0,1} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m111ok
              · by_cases h23 : G 2 3
                · by_cases h24 : G 2 4
                  · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0,3} {0,1,2,4} {0,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m687ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0,3} {0,1,2} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m175ok
                · by_cases h24 : G 2 4
                  · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0} {0,1,4} {0,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m559ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0} {0,1} {0}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m47ok
            · by_cases h14 : G 1 4
              · by_cases h23 : G 2 3
                · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
                · by_cases h24 : G 2 4
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0,4} {0,4} {0,1,2,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m847ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0,4} {0} {0,1,2}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m335ok
                  · by_cases h34 : G 3 4
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0} {0,4} {0,1,3}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m591ok
                    · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0} {0} {0,1}) (by decide) (by decide)
                          (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                      subst G
                      exact slimSound h sz s01222m79ok
              · exact (alone5 h 1 2 3 4 (sz 1) (by decide) (by decide) h12 h13 h14).elim
        · exact (absent5 h (x:=0) (y:=4) (sz 0) (by decide) h04).elim
      · exact (absent5 h (x:=0) (y:=3) (sz 0) (by decide) h03).elim
    · exact (absent5 h (x:=0) (y:=2) (sz 0) (by decide) h02).elim
  · exact (absent5 h (x:=0) (y:=1) (sz 0) (by decide) h01).elim

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table
