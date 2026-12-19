module
public import EFL13.M33Three.FiveRes65Leader0004

@[expose] public section
namespace EFL13M33Three.Vacancy.R65
open EFLOuter8 Res
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {R : Rows} (h : Case R)
include h
omit h in
private def e1844 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 7 | 6 => 5 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1844 : ∀ x ∈ sys blocks, x.map e1844 ∈ sys blocks :=
  stableOf e1844 (by decide +kernel)
theorem c1844 : Clause (A R) 2305843009213693956 162259276829213363391578010288128 :=
  Best.second h e1844 stable1844 107 2305843009213693956 162259276829213363391578010288128 (by unfold carries; decide +kernel)
omit h in
private def e1845 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 7 | 6 => 5 | _ => 6,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1845 : ∀ x ∈ sys blocks, x.map e1845 ∈ sys blocks :=
  stableOf e1845 (by decide +kernel)
theorem c1845 : Clause (A R) 2305843009213693956 324518553658426726783156020576256 :=
  Best.second h e1845 stable1845 108 2305843009213693956 324518553658426726783156020576256 (by unfold carries; decide +kernel)
omit h in
private def e1846 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7 | 6 => 6 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1846 : ∀ x ∈ sys blocks, x.map e1846 ∈ sys blocks :=
  stableOf e1846 (by decide +kernel)
theorem c1846 : Clause (A R) 2305843009213693956 2596148429267413814265248164610048 :=
  Best.second h e1846 stable1846 111 2305843009213693956 2596148429267413814265248164610048 (by unfold carries; decide +kernel)
omit h in
private def e1847 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 7 | 6 => 6 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1847 : ∀ x ∈ sys blocks, x.map e1847 ∈ sys blocks :=
  stableOf e1847 (by decide +kernel)
theorem c1847 : Clause (A R) 2305843009213693956 5192296858534827628530496329220096 :=
  Best.second h e1847 stable1847 112 2305843009213693956 5192296858534827628530496329220096 (by unfold carries; decide +kernel)
omit h in
private def e1848 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 7 | 6 => 6 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1848 : ∀ x ∈ sys blocks, x.map e1848 ∈ sys blocks :=
  stableOf e1848 (by decide +kernel)
theorem c1848 : Clause (A R) 2305843009213693956 83076749736557242056487941267521536 :=
  Best.second h e1848 stable1848 116 2305843009213693956 83076749736557242056487941267521536 (by unfold carries; decide +kernel)
omit h in
private def e1849 : Pt ↪ Pt :=
  ⟨fun i => match i.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 7 | 6 => 6 | _ => 5,by unfold Function.Injective; decide +kernel⟩
omit h in
private theorem stable1849 : ∀ x ∈ sys blocks, x.map e1849 ∈ sys blocks :=
  stableOf e1849 (by decide +kernel)
theorem c1849 : Clause (A R) 2305843009213693956 166153499473114484112975882535043072 :=
  Best.second h e1849 stable1849 117 2305843009213693956 166153499473114484112975882535043072 (by unfold carries; decide +kernel)
end EFL13M33Three.Vacancy.R65
