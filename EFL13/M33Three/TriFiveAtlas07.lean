module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock056
public import EFL13.M33Three.TriFiveBlock057
public import EFL13.M33Three.TriFiveBlock058
public import EFL13.M33Three.TriFiveBlock059
public import EFL13.M33Three.TriFiveBlock060
public import EFL13.M33Three.TriFiveBlock061
public import EFL13.M33Three.TriFiveBlock062
public import EFL13.M33Three.TriFiveBlock063
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets7 : Layer := [s8_672,s8_673,s8_674,s8_675,s8_676,s8_677,s8_678,s8_679,s8_680,s8_681,s8_682,s8_683,s8_684,s8_685,s8_686,s8_687,s8_688,s8_689,s8_690,s8_691,s8_692,s8_693,s8_694,s8_695,s8_696,s8_697,s8_698,s8_699,s8_700,s8_701,s8_702,s8_703,s8_704,s8_705,s8_706,s8_707,s8_708,s8_709,s8_710,s8_711,s8_712,s8_713,s8_714,s8_715,s8_716,s8_717,s8_718,s8_719,s8_720,s8_721,s8_722,s8_723,s8_724,s8_725,s8_726,s8_727,s8_728,s8_729,s8_730,s8_731,s8_732,s8_733,s8_734,s8_735,s8_736,s8_737,s8_738,s8_739,s8_740,s8_741,s8_742,s8_743,s8_744,s8_745,s8_746,s8_747,s8_748,s8_749,s8_750,s8_751,s8_752,s8_753,s8_754,s8_755,s8_756,s8_757,s8_758,s8_759,s8_760,s8_761,s8_762,s8_763,s8_764,s8_765,s8_766,s8_767]
theorem covers7 : ∀ s ∈ targets7, Catalogue8 s := by
  intro s h
  simp only [targets7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,R672.data,by decide +kernel,by decide +kernel,by decide +kernel,R672.all⟩
  · exact ⟨11,R673.data,by decide +kernel,by decide +kernel,by decide +kernel,R673.all⟩
  · exact ⟨12,R674.data,by decide +kernel,by decide +kernel,by decide +kernel,R674.all⟩
  · exact ⟨10,R675.data,by decide +kernel,by decide +kernel,by decide +kernel,R675.all⟩
  · exact ⟨11,R676.data,by decide +kernel,by decide +kernel,by decide +kernel,R676.all⟩
  · exact ⟨11,R677.data,by decide +kernel,by decide +kernel,by decide +kernel,R677.all⟩
  · exact ⟨10,R678.data,by decide +kernel,by decide +kernel,by decide +kernel,R678.all⟩
  · exact ⟨12,R679.data,by decide +kernel,by decide +kernel,by decide +kernel,R679.all⟩
  · exact ⟨12,R680.data,by decide +kernel,by decide +kernel,by decide +kernel,R680.all⟩
  · exact ⟨12,R681.data,by decide +kernel,by decide +kernel,by decide +kernel,R681.all⟩
  · exact ⟨11,R682.data,by decide +kernel,by decide +kernel,by decide +kernel,R682.all⟩
  · exact ⟨12,R683.data,by decide +kernel,by decide +kernel,by decide +kernel,R683.all⟩
  · exact ⟨11,R684.data,by decide +kernel,by decide +kernel,by decide +kernel,R684.all⟩
  · exact ⟨13,R685.data,by decide +kernel,by decide +kernel,by decide +kernel,R685.all⟩
  · exact ⟨9,R686.data,by decide +kernel,by decide +kernel,by decide +kernel,R686.all⟩
  · exact ⟨13,R687.data,by decide +kernel,by decide +kernel,by decide +kernel,R687.all⟩
  · exact ⟨12,R688.data,by decide +kernel,by decide +kernel,by decide +kernel,R688.all⟩
  · exact ⟨10,R689.data,by decide +kernel,by decide +kernel,by decide +kernel,R689.all⟩
  · exact ⟨12,R690.data,by decide +kernel,by decide +kernel,by decide +kernel,R690.all⟩
  · exact ⟨11,R691.data,by decide +kernel,by decide +kernel,by decide +kernel,R691.all⟩
  · exact ⟨11,R692.data,by decide +kernel,by decide +kernel,by decide +kernel,R692.all⟩
  · exact ⟨10,R693.data,by decide +kernel,by decide +kernel,by decide +kernel,R693.all⟩
  · exact ⟨10,R694.data,by decide +kernel,by decide +kernel,by decide +kernel,R694.all⟩
  · exact ⟨10,R695.data,by decide +kernel,by decide +kernel,by decide +kernel,R695.all⟩
  · exact ⟨11,R696.data,by decide +kernel,by decide +kernel,by decide +kernel,R696.all⟩
  · exact ⟨13,R697.data,by decide +kernel,by decide +kernel,by decide +kernel,R697.all⟩
  · exact ⟨11,R698.data,by decide +kernel,by decide +kernel,by decide +kernel,R698.all⟩
  · exact ⟨14,R699.data,by decide +kernel,by decide +kernel,by decide +kernel,R699.all⟩
  · exact ⟨11,R700.data,by decide +kernel,by decide +kernel,by decide +kernel,R700.all⟩
  · exact ⟨11,R701.data,by decide +kernel,by decide +kernel,by decide +kernel,R701.all⟩
  · exact ⟨18,R702.data,by decide +kernel,by decide +kernel,by decide +kernel,R702.all⟩
  · exact ⟨10,R703.data,by decide +kernel,by decide +kernel,by decide +kernel,R703.all⟩
  · exact ⟨11,R704.data,by decide +kernel,by decide +kernel,by decide +kernel,R704.all⟩
  · exact ⟨9,R705.data,by decide +kernel,by decide +kernel,by decide +kernel,R705.all⟩
  · exact ⟨11,R706.data,by decide +kernel,by decide +kernel,by decide +kernel,R706.all⟩
  · exact ⟨9,R707.data,by decide +kernel,by decide +kernel,by decide +kernel,R707.all⟩
  · exact ⟨11,R708.data,by decide +kernel,by decide +kernel,by decide +kernel,R708.all⟩
  · exact ⟨9,R709.data,by decide +kernel,by decide +kernel,by decide +kernel,R709.all⟩
  · exact ⟨9,R710.data,by decide +kernel,by decide +kernel,by decide +kernel,R710.all⟩
  · exact ⟨9,R711.data,by decide +kernel,by decide +kernel,by decide +kernel,R711.all⟩
  · exact ⟨11,R712.data,by decide +kernel,by decide +kernel,by decide +kernel,R712.all⟩
  · exact ⟨11,R713.data,by decide +kernel,by decide +kernel,by decide +kernel,R713.all⟩
  · exact ⟨16,R714.data,by decide +kernel,by decide +kernel,by decide +kernel,R714.all⟩
  · exact ⟨11,R715.data,by decide +kernel,by decide +kernel,by decide +kernel,R715.all⟩
  · exact ⟨12,R716.data,by decide +kernel,by decide +kernel,by decide +kernel,R716.all⟩
  · exact ⟨9,R717.data,by decide +kernel,by decide +kernel,by decide +kernel,R717.all⟩
  · exact ⟨12,R718.data,by decide +kernel,by decide +kernel,by decide +kernel,R718.all⟩
  · exact ⟨11,R719.data,by decide +kernel,by decide +kernel,by decide +kernel,R719.all⟩
  · exact ⟨17,R720.data,by decide +kernel,by decide +kernel,by decide +kernel,R720.all⟩
  · exact ⟨12,R721.data,by decide +kernel,by decide +kernel,by decide +kernel,R721.all⟩
  · exact ⟨7,R722.data,by decide +kernel,by decide +kernel,by decide +kernel,R722.all⟩
  · exact ⟨9,R723.data,by decide +kernel,by decide +kernel,by decide +kernel,R723.all⟩
  · exact ⟨12,R724.data,by decide +kernel,by decide +kernel,by decide +kernel,R724.all⟩
  · exact ⟨9,R725.data,by decide +kernel,by decide +kernel,by decide +kernel,R725.all⟩
  · exact ⟨11,R726.data,by decide +kernel,by decide +kernel,by decide +kernel,R726.all⟩
  · exact ⟨13,R727.data,by decide +kernel,by decide +kernel,by decide +kernel,R727.all⟩
  · exact ⟨9,R728.data,by decide +kernel,by decide +kernel,by decide +kernel,R728.all⟩
  · exact ⟨10,R729.data,by decide +kernel,by decide +kernel,by decide +kernel,R729.all⟩
  · exact ⟨11,R730.data,by decide +kernel,by decide +kernel,by decide +kernel,R730.all⟩
  · exact ⟨12,R731.data,by decide +kernel,by decide +kernel,by decide +kernel,R731.all⟩
  · exact ⟨12,R732.data,by decide +kernel,by decide +kernel,by decide +kernel,R732.all⟩
  · exact ⟨10,R733.data,by decide +kernel,by decide +kernel,by decide +kernel,R733.all⟩
  · exact ⟨10,R734.data,by decide +kernel,by decide +kernel,by decide +kernel,R734.all⟩
  · exact ⟨9,R735.data,by decide +kernel,by decide +kernel,by decide +kernel,R735.all⟩
  · exact ⟨12,R736.data,by decide +kernel,by decide +kernel,by decide +kernel,R736.all⟩
  · exact ⟨12,R737.data,by decide +kernel,by decide +kernel,by decide +kernel,R737.all⟩
  · exact ⟨10,R738.data,by decide +kernel,by decide +kernel,by decide +kernel,R738.all⟩
  · exact ⟨12,R739.data,by decide +kernel,by decide +kernel,by decide +kernel,R739.all⟩
  · exact ⟨9,R740.data,by decide +kernel,by decide +kernel,by decide +kernel,R740.all⟩
  · exact ⟨9,R741.data,by decide +kernel,by decide +kernel,by decide +kernel,R741.all⟩
  · exact ⟨11,R742.data,by decide +kernel,by decide +kernel,by decide +kernel,R742.all⟩
  · exact ⟨10,R743.data,by decide +kernel,by decide +kernel,by decide +kernel,R743.all⟩
  · exact ⟨11,R744.data,by decide +kernel,by decide +kernel,by decide +kernel,R744.all⟩
  · exact ⟨15,R745.data,by decide +kernel,by decide +kernel,by decide +kernel,R745.all⟩
  · exact ⟨13,R746.data,by decide +kernel,by decide +kernel,by decide +kernel,R746.all⟩
  · exact ⟨11,R747.data,by decide +kernel,by decide +kernel,by decide +kernel,R747.all⟩
  · exact ⟨11,R748.data,by decide +kernel,by decide +kernel,by decide +kernel,R748.all⟩
  · exact ⟨11,R749.data,by decide +kernel,by decide +kernel,by decide +kernel,R749.all⟩
  · exact ⟨12,R750.data,by decide +kernel,by decide +kernel,by decide +kernel,R750.all⟩
  · exact ⟨9,R751.data,by decide +kernel,by decide +kernel,by decide +kernel,R751.all⟩
  · exact ⟨9,R752.data,by decide +kernel,by decide +kernel,by decide +kernel,R752.all⟩
  · exact ⟨10,R753.data,by decide +kernel,by decide +kernel,by decide +kernel,R753.all⟩
  · exact ⟨10,R754.data,by decide +kernel,by decide +kernel,by decide +kernel,R754.all⟩
  · exact ⟨10,R755.data,by decide +kernel,by decide +kernel,by decide +kernel,R755.all⟩
  · exact ⟨9,R756.data,by decide +kernel,by decide +kernel,by decide +kernel,R756.all⟩
  · exact ⟨11,R757.data,by decide +kernel,by decide +kernel,by decide +kernel,R757.all⟩
  · exact ⟨11,R758.data,by decide +kernel,by decide +kernel,by decide +kernel,R758.all⟩
  · exact ⟨9,R759.data,by decide +kernel,by decide +kernel,by decide +kernel,R759.all⟩
  · exact ⟨12,R760.data,by decide +kernel,by decide +kernel,by decide +kernel,R760.all⟩
  · exact ⟨12,R761.data,by decide +kernel,by decide +kernel,by decide +kernel,R761.all⟩
  · exact ⟨10,R762.data,by decide +kernel,by decide +kernel,by decide +kernel,R762.all⟩
  · exact ⟨10,R763.data,by decide +kernel,by decide +kernel,by decide +kernel,R763.all⟩
  · exact ⟨9,R764.data,by decide +kernel,by decide +kernel,by decide +kernel,R764.all⟩
  · exact ⟨9,R765.data,by decide +kernel,by decide +kernel,by decide +kernel,R765.all⟩
  · exact ⟨9,R766.data,by decide +kernel,by decide +kernel,by decide +kernel,R766.all⟩
  · exact ⟨12,R767.data,by decide +kernel,by decide +kernel,by decide +kernel,R767.all⟩

end EFL13M33Three.TriFive
