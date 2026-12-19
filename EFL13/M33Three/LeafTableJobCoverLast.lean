module
public import EFL13.M33Three.LeafTableJobLast0
public import EFL13.M33Three.LeafTableJobLast1
public import EFL13.M33Three.LeafTableJobLast2
public import EFL13.M33Three.LeafTableJobLast3
public import EFL13.M33Three.LeafTableJobLast4
public import EFL13.M33Three.LeafTableJobLast5
public import EFL13.M33Three.LeafTableJobLast6
public import EFL13.M33Three.LeafTableJobLast7
public import EFL13.M33Three.LeafTableJobLast8
public import EFL13.M33Three.LeafTableJobLast9
public import EFL13.M33Three.LeafTableJobLast10
public import EFL13.M33Three.LeafTableJobLast11
public import EFL13.M33Three.LeafTableJobLast12
public import EFL13.M33Three.LeafTableJobTransport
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

set_option maxHeartbeats 8500000 in
theorem part111 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : G 0 1) (h02 : G 0 2) (h03 : G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1023ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m511ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3} {0,1,2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m767ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,3} {0,1,2} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m255ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,4} {0,1,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m895ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1,4} {0,1} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m383ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3,4} {0,1} {0,1} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m127ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m959ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3,4} {0,1,2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m447ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2,4} {0,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m703ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,3} {0,1,2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m191ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,4} {0,1,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m831ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1,4} {0,1} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m319ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,3} {0,1} {0,1} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m63ok
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m991ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3,4} {0,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m479ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3} {0,2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m735ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,3} {0,2} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m223ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,4} {0,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m863ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1,4} {0} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m351ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2,4} {0,1} {0} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m95ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,3,4} {0,2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m415ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,3} {0,2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m159ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1,4} {0} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m287ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3,4} {0,2} {0,1} {0} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m31ok
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1007ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,3,4} {0,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m495ok
            · exact (h.close 2 1 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h24 h14).elim
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0,3} {0,1,2,4} {0,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m687ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,3} {0,3} {0,1,2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m175ok
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0,4} {0,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m847ok
              · have graphEq := compare5 h (quint {1,2,3,4} {0,4} {0,4} {0} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m335ok
            · exact (alone5 h 2 1 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h24).elim
        · exact (alone5 h 1 2 3 4 (sz 1) (by decide) (by decide) h12 h13 h14).elim
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,3,4} {0,1,2,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1015ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,3,4} {0,1,2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m503ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,3} {0,1,2,4} {1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m759ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,3} {0,1,2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m247ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,4} {0,1,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m887ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1,4} {0,1} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m375ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3,4} {0,1} {0,1} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m119ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,3,4} {0,1,2,4} {2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m951ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,3,4} {0,1,2} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m439ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2,4} {3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand695 h sz)
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,3} {0,1,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m183ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,4} {0,1,4} {2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m823ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1,4} {0,1} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m311ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2,3} {0,1} {0,1} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m55ok
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,3,4} {0,2,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m983ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,3,4} {0,2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m471ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,3} {0,2,4} {1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m727ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,3} {0,2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m215ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,4} {0,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m855ok
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1,4} {0} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m343ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2,4} {0,1} {0} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m87ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2} {0,1,3,4} {0,2} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m407ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2} {0,1,3} {0,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m151ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2} {0,1,4} {0} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m279ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,3} {0,2} {0,1} {0} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m23ok
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,3,4} {0,3,4} {0,1,2,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m999ok
              · have graphEq := compare5 h (quint {1,2,3} {0,3,4} {0,3,4} {0,1,2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m487ok
            · exact (h.close 2 1 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h24 h14).elim
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,3} {0,3} {0,1,2,4} {3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand679 h sz)
              · have graphEq := compare5 h (quint {1,2,3} {0,3} {0,3} {0,1,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m167ok
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,3} {0,4} {0,4} {0,4} {1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m839ok
              · have graphEq := compare5 h (quint {1,2,3} {0,4} {0,4} {0} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m327ok
            · exact (alone5 h 2 1 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h24).elim
        · exact (alone5 h 1 2 3 4 (sz 1) (by decide) (by decide) h12 h13 h14).elim

set_option maxHeartbeats 8500000 in
theorem part110 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : G 0 1) (h02 : G 0 2) (h03 : ¬ G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,3,4} {1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1019ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,3,4} {1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m507ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,3} {1,2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m763ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,3} {1,2} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m251ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,4} {1,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m891ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1,4} {1} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m379ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3,4} {0,1} {1} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m123ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,3,4} {1,2,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m955ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,3,4} {1,2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m443ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,3} {1,2,4} {0,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m699ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,3} {1,2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m187ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,4} {1,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m827ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1,4} {1} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m315ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2,3} {0,1} {1} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m59ok
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,3,4} {2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m987ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,3,4} {2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m475ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,3} {2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m731ok
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,3} {2} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m219ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,4} {4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand859 h sz)
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1,4} {} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m347ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2,4} {0,1} {} {0,1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m91ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2} {0,1,3,4} {2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m411ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2} {0,1,3} {2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m155ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2} {0,1,4} {} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m283ok
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,2,4} {0,2} {0,1} {} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m27ok
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,3,4} {0,3,4} {1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1003ok
              · have graphEq := compare5 h (quint {1,2,4} {0,3,4} {0,3,4} {1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m491ok
            · exact (h.close 2 1 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h24 h14).elim
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,3} {0,3} {1,2,4} {0,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m683ok
              · have graphEq := compare5 h (quint {1,2,4} {0,3} {0,3} {1,2} {0}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m171ok
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,2,4} {0,4} {0,4} {4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand843 h sz)
              · have graphEq := compare5 h (quint {1,2,4} {0,4} {0,4} {} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m331ok
            · exact (alone5 h 2 1 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h24).elim
        · exact (alone5 h 1 2 3 4 (sz 1) (by decide) (by decide) h12 h13 h14).elim
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3,4} {0,1,3,4} {1,2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m499ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3,4} {0,1,3} {1,2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m243ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3,4} {0,1,4} {1} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m371ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3,4} {0,1} {1} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m115ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3} {0,1,3,4} {1,2} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m435ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3} {0,1,3} {1,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m179ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3} {0,1,4} {1} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m307ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,3} {0,1} {1} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m51ok
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,4} {0,1,3,4} {2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m467ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,4} {0,1,3} {2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m211ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,4} {0,1,4} {} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m339ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2,4} {0,1} {} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m83ok
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2} {0,1,3,4} {2} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m403ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2} {0,1,3} {2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m147ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2} {0,1,4} {} {2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m275ok
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,2} {0,1} {} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m19ok
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,3,4} {0,3,4} {1,2} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m483ok
            · exact (h.close 2 1 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h24 h14).elim
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 1 2 4 (sz 1) (by decide) (by decide) h12 h14 h24).elim
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,3} {0,3} {1,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m163ok
          · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 0 3 4 (sz 0) (by decide) (by decide) h03 h04 h34).elim
              · have graphEq := compare5 h (quint {1,2} {0,4} {0,4} {} {1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m323ok
            · exact (alone5 h 2 1 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h24).elim
        · exact (alone5 h 1 2 3 4 (sz 1) (by decide) (by decide) h12 h13 h14).elim

set_option maxHeartbeats 8500000 in
theorem part101 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : G 0 1) (h02 : ¬ G 0 2) (h03 : G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3,4} {0,2,3,4} {1,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1021ok
              · have graphEq := compare5 h (quint {1,3,4} {0,2,3,4} {1,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m509ok
            · exact (h.close 2 0 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h24 h04).elim
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3,4} {0,2,3} {1,3,4} {0,1,2,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m957ok
              · have graphEq := compare5 h (quint {1,3,4} {0,2,3} {1,3,4} {0,1,2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m445ok
            · exact (h.close 2 0 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h24 h04).elim
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3,4} {0,2,4} {1,3,4} {0,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m989ok
              · have graphEq := compare5 h (quint {1,3,4} {0,2,4} {1,3,4} {0,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m477ok
            · exact (h.close 2 0 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h24 h04).elim
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,3,4} {0,2} {1,3,4} {0,2} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m413ok
            · exact (h.close 2 0 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h24 h04).elim
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
    · exact (h.close 2 0 1 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h01).elim
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 0 2 4 (sz 0) (by decide) (by decide) h02 h04 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3} {0,2,3,4} {1,3} {0,1,2,4} {1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m757ok
              · have graphEq := compare5 h (quint {1,3} {0,2,3,4} {1,3} {0,1,2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m245ok
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 0 2 4 (sz 0) (by decide) (by decide) h02 h04 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3} {0,2,3} {1,3} {0,1,2,4} {3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand693 h sz)
              · have graphEq := compare5 h (quint {1,3} {0,2,3} {1,3} {0,1,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m181ok
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 0 2 4 (sz 0) (by decide) (by decide) h02 h04 h24).elim
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,3} {0,2,4} {1,3} {0,2,4} {1,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m725ok
              · have graphEq := compare5 h (quint {1,3} {0,2,4} {1,3} {0,2} {1}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m213ok
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · exact (h.close 0 2 4 (sz 0) (by decide) (by decide) h02 h04 h24).elim
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,3} {0,2} {1,3} {0,2} {}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m149ok
          · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
    · exact (h.close 2 0 1 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h01).elim

set_option maxHeartbeats 8500000 in
theorem part100 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : G 0 1) (h02 : ¬ G 0 2) (h03 : ¬ G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,4} {0,2,3,4} {1,4} {1,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m889ok
              · have graphEq := compare5 h (quint {1,4} {0,2,3,4} {1,4} {1} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m377ok
            · exact (alone5 h 2 0 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h24).elim
        · by_cases h23 : G 2 3
          · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,4} {0,2,3} {1,4} {1,4} {0,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m825ok
              · have graphEq := compare5 h (quint {1,4} {0,2,3} {1,4} {1} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m313ok
            · exact (alone5 h 2 0 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h24).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {1,4} {0,2,4} {1,4} {4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand857 h sz)
              · have graphEq := compare5 h (quint {1,4} {0,2,4} {1,4} {} {0,1,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m345ok
            · exact (alone5 h 2 0 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h24).elim
        · by_cases h23 : G 2 3
          · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · exact (h.close 1 3 4 (sz 1) (by decide) (by decide) h13 h14 h34).elim
              · have graphEq := compare5 h (quint {1,4} {0,2} {1,4} {} {0,2}) (by decide) (by decide)
                    (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m281ok
            · exact (alone5 h 2 0 3 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h24).elim
    · exact (h.close 2 0 1 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h01).elim
  · exact (alone5 h 0 2 3 4 (sz 0) (by decide) (by decide) h02 h03 h04).elim

set_option maxHeartbeats 8500000 in
theorem part011 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : ¬ G 0 1) (h02 : G 0 2) (h03 : G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m1022ok
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m510ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,3} {0,1,2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m766ok
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,3} {0,1,2} {0,1}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m254ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,4} {0,1,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m894ok
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1,4} {0,1} {0,1,2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m382ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {2,3,4} {2,3,4} {0,1} {0,1} {0,1}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m126ok
        · exact (h.close 1 0 4 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h14 h04).elim
      · exact (h.close 1 0 3 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h13 h03).elim
    · exact (h.close 1 0 2 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h02).elim
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · exact (h.close 0 1 4 (sz 0) (by decide) (by decide) h01 h04 h14).elim
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,3,4} {0,1,2,4} {2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m950ok
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,3,4} {0,1,2} {2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m438ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,3} {0,1,2,4} {3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand694 h sz)
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,3} {0,1,2} {}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m182ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,4} {0,1,4} {2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m822ok
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1,4} {0,1} {2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m310ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {2,3} {2,3} {0,1} {0,1} {}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_false h04 (by decide)) (iff_of_false h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m54ok
      · exact (h.close 1 0 3 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h13 h03).elim
    · exact (h.close 1 0 2 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h02).elim

set_option maxHeartbeats 8500000 in
theorem part010 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : ¬ G 0 1) (h02 : G 0 2) (h03 : ¬ G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · by_cases h13 : G 1 3
      · exact (h.close 0 1 3 (sz 0) (by decide) (by decide) h01 h03 h13).elim
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,3,4} {2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m986ok
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,3,4} {2} {0,1,2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m474ok
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,3} {2,4} {0,1,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact slimSound h sz s11122m730ok
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,3} {2} {0,1}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m218ok
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,4} {4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand858 h sz)
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1,4} {} {0,1,2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m346ok
            · by_cases h34 : G 3 4
              · exact (h.close 2 3 4 (sz 2) (by decide) (by decide) h23 h24 h34).elim
              · have graphEq := compare5 h (quint {2,4} {2,4} {0,1} {} {0,1}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_false h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact slimSound h sz s11122m90ok
        · exact (alone5 h 1 0 3 4 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h13 h14).elim
    · exact (h.close 1 0 2 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h02).elim
  · exact (alone5 h 0 1 3 4 (sz 0) (by decide) (by decide) h01 h03 h04).elim

set_option maxHeartbeats 8500000 in
theorem part001 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : ¬ G 0 1) (h02 : ¬ G 0 2) (h03 : G 0 3) : Fits G F pale := by
  by_cases h04 : G 0 4
  · by_cases h12 : G 1 2
    · exact (h.close 0 1 2 (sz 0) (by decide) (by decide) h01 h02 h12).elim
    · by_cases h13 : G 1 3
      · by_cases h14 : G 1 4
        · by_cases h23 : G 2 3
          · by_cases h24 : G 2 4
            · by_cases h34 : G 3 4
              · have graphEq := compare5 h (quint {3,4} {3,4} {3,4} {0,1,2,4} {0,1,2,3}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_true h34 (by decide))
                subst G
                exact toFits (hand1004 h sz)
              · have graphEq := compare5 h (quint {3,4} {3,4} {3,4} {0,1,2} {0,1,2}) (by decide) (by decide)
                    (iff_of_false h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide)) (iff_of_true h04 (by decide)) (iff_of_true h14 (by decide)) (iff_of_true h24 (by decide)) (iff_of_false h34 (by decide))
                subst G
                exact toFits (hand492 h sz)
            · exact (alone5 h 2 0 1 4 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h24).elim
          · exact (alone5 h 2 0 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h23).elim
        · exact (alone5 h 1 0 2 4 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h14).elim
      · exact (alone5 h 1 0 2 3 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h13).elim
  · exact (alone5 h 0 1 2 4 (sz 0) (by decide) (by decide) h01 h02 h04).elim

set_option maxHeartbeats 8500000 in
theorem part000 {G : I5 → I5 → Prop} {F : I5 → Finset C} (h : Local G F)
    (sz : ∀ i, (F i).card = quint 1 1 1 2 2 i) (h01 : ¬ G 0 1) (h02 : ¬ G 0 2) (h03 : ¬ G 0 3) : Fits G F pale := by
  exact (alone5 h 0 1 2 3 (sz 0) (by decide) (by decide) h01 h02 h03).elim

theorem permit11122 : Permits (quint 1 1 1 2 2) := by
  intro G F h sz
  by_cases h01 : G 0 1
  · by_cases h02 : G 0 2
    · by_cases h03 : G 0 3
      · exact part111 h sz h01 h02 h03
      · exact part110 h sz h01 h02 h03
    · by_cases h03 : G 0 3
      · exact part101 h sz h01 h02 h03
      · exact part100 h sz h01 h02 h03
  · by_cases h02 : G 0 2
    · by_cases h03 : G 0 3
      · exact part011 h sz h01 h02 h03
      · exact part010 h sz h01 h02 h03
    · by_cases h03 : G 0 3
      · exact part001 h sz h01 h02 h03
      · exact part000 h sz h01 h02 h03

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table
