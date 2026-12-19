module
public import EFL13.M33Three.LeafTableJobRow
public import EFL13.M33Three.LeafTableJobX0
public import EFL13.M33Three.LeafTableJobX1
public import EFL13.M33Three.LeafTableJobX2
public import EFL13.M33Three.LeafTableJobClaw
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

set_option maxHeartbeats 2600000 in
theorem allow1112 : Allows (quad 1 1 1 2) := by
  intro G F h sz
  by_cases h01 : G 0 1
  · by_cases h02 : G 0 2
    · by_cases h03 : G 0 3
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2,3} {0,2,3} {0,1,3} {0,1,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m63ok
            · have graphEq := compare4 h (quad {1,2,3} {0,2,3} {0,1} {0,1}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m31ok
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2,3} {0,2} {0,1,3} {0,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m47ok
            · have graphEq := compare4 h (quad {1,2,3} {0,2} {0,1} {0}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m15ok
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2,3} {0,3} {0,3} {0,1,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m55ok
            · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
          · by_cases h23 : G 2 3
            · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
            · have graphEq := compare4 h (quad {1,2,3} {0} {0} {0}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m7ok
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2} {0,2,3} {0,1,3} {1,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m59ok
            · have graphEq := compare4 h (quad {1,2} {0,2,3} {0,1} {1}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m27ok
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2} {0,2} {0,1,3} {2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m43ok
            · have graphEq := compare4 h (quad {1,2} {0,2} {0,1} {}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m11ok
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,2} {0,3} {0,3} {1,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m51ok
            · exact (h.close 2 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 1) h12) h23 h13).elim
          · by_cases h23 : G 2 3
            · exact (h.close 1 2 3 (sz 1) (by decide) (by decide) h12 h13 h23).elim
            · have graphEq := compare4 h (quad {1,2} {0} {0} {}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_false h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m3ok
    · by_cases h03 : G 0 3
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,3} {0,2,3} {1,3} {0,1,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m61ok
            · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {1,3} {0,2} {1,3} {0,2}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m45ok
            · exact (h.close 2 0 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) h23 h03).elim
        · exact (h.close 2 0 1 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h01).elim
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
            · have graphEq := compare4 h (quad {1} {0,2,3} {1} {1}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m25ok
          · by_cases h23 : G 2 3
            · exact (h.close 0 2 3 (sz 0) (by decide) (by decide) h02 h03 h23).elim
            · have graphEq := compare4 h (quad {1} {0,2} {1} {}) (by decide) (by decide)
                  (iff_of_true h01 (by decide)) (iff_of_false h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m9ok
        · exact (h.close 2 0 1 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h01).elim
  · by_cases h02 : G 0 2
    · by_cases h03 : G 0 3
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {2,3} {2,3} {0,1,3} {0,1,2}) (by decide) (by decide)
                  (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m62ok
            · have graphEq := compare4 h (quad {2,3} {2,3} {0,1} {0,1}) (by decide) (by decide)
                  (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_true h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_true h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m30ok
          · exact (h.close 1 0 3 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h13 h03).elim
        · exact (h.close 1 0 2 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h02).elim
      · by_cases h12 : G 1 2
        · by_cases h13 : G 1 3
          · exact (h.close 0 1 3 (sz 0) (by decide) (by decide) h01 h03 h13).elim
          · by_cases h23 : G 2 3
            · have graphEq := compare4 h (quad {2} {2} {0,1,3} {2}) (by decide) (by decide)
                  (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_true h23 (by decide))
              subst G
              exact sound h sz s1112m42ok
            · have graphEq := compare4 h (quad {2} {2} {0,1} {}) (by decide) (by decide)
                  (iff_of_false h01 (by decide)) (iff_of_true h02 (by decide)) (iff_of_false h03 (by decide)) (iff_of_true h12 (by decide)) (iff_of_false h13 (by decide)) (iff_of_false h23 (by decide))
              subst G
              exact sound h sz s1112m10ok
        · exact (h.close 1 0 2 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h02).elim
    · by_cases h03 : G 0 3
      · by_cases h12 : G 1 2
        · exact (h.close 0 1 2 (sz 0) (by decide) (by decide) h01 h02 h12).elim
        · by_cases h13 : G 1 3
          · by_cases h23 : G 2 3
            · exact clawTwo h sz h01 h02 h03 h13 h23
            · exact (alone h 2 0 1 3 (sz 2) (by decide) (by decide) (mt (h.rev 2 0) h02) (mt (h.rev 2 1) h12) h23).elim
          · exact (alone h 1 0 2 3 (sz 1) (by decide) (by decide) (mt (h.rev 1 0) h01) h12 h13).elim
      · exact (alone h 0 1 2 3 (sz 0) (by decide) (by decide) h01 h02 h03).elim

end Job
end EFL13M33Three.Outside.Regular.Leaf.Table
