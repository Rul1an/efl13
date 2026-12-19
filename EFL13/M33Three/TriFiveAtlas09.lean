module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock072
public import EFL13.M33Three.TriFiveBlock073
public import EFL13.M33Three.TriFiveBlock074
public import EFL13.M33Three.TriFiveBlock075
public import EFL13.M33Three.TriFiveBlock076
public import EFL13.M33Three.TriFiveBlock077
public import EFL13.M33Three.TriFiveBlock078
public import EFL13.M33Three.TriFiveBlock079
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets9 : Layer := [s8_864,s8_865,s8_866,s8_867,s8_868,s8_869,s8_870,s8_871,s8_872,s8_873,s8_874,s8_875,s8_876,s8_877,s8_878,s8_879,s8_880,s8_881,s8_882,s8_883,s8_884,s8_885,s8_886,s8_887,s8_888,s8_889,s8_890,s8_891,s8_892,s8_893,s8_894,s8_895,s8_896,s8_897,s8_898,s8_899,s8_900,s8_901,s8_902,s8_903,s8_904,s8_905,s8_906,s8_907,s8_908,s8_909,s8_910,s8_911,s8_912,s8_913,s8_914,s8_915,s8_916,s8_917,s8_918,s8_919,s8_920,s8_921,s8_922,s8_923,s8_924,s8_925,s8_926,s8_927,s8_928,s8_929,s8_930,s8_931,s8_932,s8_933,s8_934,s8_935,s8_936,s8_937,s8_938,s8_939,s8_940,s8_941,s8_942,s8_943,s8_944,s8_945,s8_946,s8_947,s8_948,s8_949,s8_950,s8_951,s8_952,s8_953,s8_954,s8_955,s8_956,s8_957,s8_958,s8_959]
theorem covers9 : ∀ s ∈ targets9, Catalogue8 s := by
  intro s h
  simp only [targets9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,R864.data,by decide +kernel,by decide +kernel,by decide +kernel,R864.all⟩
  · exact ⟨10,R865.data,by decide +kernel,by decide +kernel,by decide +kernel,R865.all⟩
  · exact ⟨11,R866.data,by decide +kernel,by decide +kernel,by decide +kernel,R866.all⟩
  · exact ⟨11,R867.data,by decide +kernel,by decide +kernel,by decide +kernel,R867.all⟩
  · exact ⟨13,R868.data,by decide +kernel,by decide +kernel,by decide +kernel,R868.all⟩
  · exact ⟨9,R869.data,by decide +kernel,by decide +kernel,by decide +kernel,R869.all⟩
  · exact ⟨10,R870.data,by decide +kernel,by decide +kernel,by decide +kernel,R870.all⟩
  · exact ⟨9,R871.data,by decide +kernel,by decide +kernel,by decide +kernel,R871.all⟩
  · exact ⟨10,R872.data,by decide +kernel,by decide +kernel,by decide +kernel,R872.all⟩
  · exact ⟨12,R873.data,by decide +kernel,by decide +kernel,by decide +kernel,R873.all⟩
  · exact ⟨9,R874.data,by decide +kernel,by decide +kernel,by decide +kernel,R874.all⟩
  · exact ⟨11,R875.data,by decide +kernel,by decide +kernel,by decide +kernel,R875.all⟩
  · exact ⟨9,R876.data,by decide +kernel,by decide +kernel,by decide +kernel,R876.all⟩
  · exact ⟨11,R877.data,by decide +kernel,by decide +kernel,by decide +kernel,R877.all⟩
  · exact ⟨11,R878.data,by decide +kernel,by decide +kernel,by decide +kernel,R878.all⟩
  · exact ⟨11,R879.data,by decide +kernel,by decide +kernel,by decide +kernel,R879.all⟩
  · exact ⟨13,R880.data,by decide +kernel,by decide +kernel,by decide +kernel,R880.all⟩
  · exact ⟨11,R881.data,by decide +kernel,by decide +kernel,by decide +kernel,R881.all⟩
  · exact ⟨11,R882.data,by decide +kernel,by decide +kernel,by decide +kernel,R882.all⟩
  · exact ⟨9,R883.data,by decide +kernel,by decide +kernel,by decide +kernel,R883.all⟩
  · exact ⟨11,R884.data,by decide +kernel,by decide +kernel,by decide +kernel,R884.all⟩
  · exact ⟨11,R885.data,by decide +kernel,by decide +kernel,by decide +kernel,R885.all⟩
  · exact ⟨12,R886.data,by decide +kernel,by decide +kernel,by decide +kernel,R886.all⟩
  · exact ⟨9,R887.data,by decide +kernel,by decide +kernel,by decide +kernel,R887.all⟩
  · exact ⟨11,R888.data,by decide +kernel,by decide +kernel,by decide +kernel,R888.all⟩
  · exact ⟨15,R889.data,by decide +kernel,by decide +kernel,by decide +kernel,R889.all⟩
  · exact ⟨12,R890.data,by decide +kernel,by decide +kernel,by decide +kernel,R890.all⟩
  · exact ⟨12,R891.data,by decide +kernel,by decide +kernel,by decide +kernel,R891.all⟩
  · exact ⟨9,R892.data,by decide +kernel,by decide +kernel,by decide +kernel,R892.all⟩
  · exact ⟨11,R893.data,by decide +kernel,by decide +kernel,by decide +kernel,R893.all⟩
  · exact ⟨13,R894.data,by decide +kernel,by decide +kernel,by decide +kernel,R894.all⟩
  · exact ⟨10,R895.data,by decide +kernel,by decide +kernel,by decide +kernel,R895.all⟩
  · exact ⟨13,R896.data,by decide +kernel,by decide +kernel,by decide +kernel,R896.all⟩
  · exact ⟨10,R897.data,by decide +kernel,by decide +kernel,by decide +kernel,R897.all⟩
  · exact ⟨11,R898.data,by decide +kernel,by decide +kernel,by decide +kernel,R898.all⟩
  · exact ⟨11,R899.data,by decide +kernel,by decide +kernel,by decide +kernel,R899.all⟩
  · exact ⟨13,R900.data,by decide +kernel,by decide +kernel,by decide +kernel,R900.all⟩
  · exact ⟨9,R901.data,by decide +kernel,by decide +kernel,by decide +kernel,R901.all⟩
  · exact ⟨9,R902.data,by decide +kernel,by decide +kernel,by decide +kernel,R902.all⟩
  · exact ⟨9,R903.data,by decide +kernel,by decide +kernel,by decide +kernel,R903.all⟩
  · exact ⟨9,R904.data,by decide +kernel,by decide +kernel,by decide +kernel,R904.all⟩
  · exact ⟨10,R905.data,by decide +kernel,by decide +kernel,by decide +kernel,R905.all⟩
  · exact ⟨10,R906.data,by decide +kernel,by decide +kernel,by decide +kernel,R906.all⟩
  · exact ⟨9,R907.data,by decide +kernel,by decide +kernel,by decide +kernel,R907.all⟩
  · exact ⟨12,R908.data,by decide +kernel,by decide +kernel,by decide +kernel,R908.all⟩
  · exact ⟨14,R909.data,by decide +kernel,by decide +kernel,by decide +kernel,R909.all⟩
  · exact ⟨11,R910.data,by decide +kernel,by decide +kernel,by decide +kernel,R910.all⟩
  · exact ⟨11,R911.data,by decide +kernel,by decide +kernel,by decide +kernel,R911.all⟩
  · exact ⟨9,R912.data,by decide +kernel,by decide +kernel,by decide +kernel,R912.all⟩
  · exact ⟨15,R913.data,by decide +kernel,by decide +kernel,by decide +kernel,R913.all⟩
  · exact ⟨11,R914.data,by decide +kernel,by decide +kernel,by decide +kernel,R914.all⟩
  · exact ⟨15,R915.data,by decide +kernel,by decide +kernel,by decide +kernel,R915.all⟩
  · exact ⟨12,R916.data,by decide +kernel,by decide +kernel,by decide +kernel,R916.all⟩
  · exact ⟨11,R917.data,by decide +kernel,by decide +kernel,by decide +kernel,R917.all⟩
  · exact ⟨11,R918.data,by decide +kernel,by decide +kernel,by decide +kernel,R918.all⟩
  · exact ⟨12,R919.data,by decide +kernel,by decide +kernel,by decide +kernel,R919.all⟩
  · exact ⟨11,R920.data,by decide +kernel,by decide +kernel,by decide +kernel,R920.all⟩
  · exact ⟨12,R921.data,by decide +kernel,by decide +kernel,by decide +kernel,R921.all⟩
  · exact ⟨11,R922.data,by decide +kernel,by decide +kernel,by decide +kernel,R922.all⟩
  · exact ⟨12,R923.data,by decide +kernel,by decide +kernel,by decide +kernel,R923.all⟩
  · exact ⟨11,R924.data,by decide +kernel,by decide +kernel,by decide +kernel,R924.all⟩
  · exact ⟨11,R925.data,by decide +kernel,by decide +kernel,by decide +kernel,R925.all⟩
  · exact ⟨12,R926.data,by decide +kernel,by decide +kernel,by decide +kernel,R926.all⟩
  · exact ⟨12,R927.data,by decide +kernel,by decide +kernel,by decide +kernel,R927.all⟩
  · exact ⟨12,R928.data,by decide +kernel,by decide +kernel,by decide +kernel,R928.all⟩
  · exact ⟨11,R929.data,by decide +kernel,by decide +kernel,by decide +kernel,R929.all⟩
  · exact ⟨10,R930.data,by decide +kernel,by decide +kernel,by decide +kernel,R930.all⟩
  · exact ⟨13,R931.data,by decide +kernel,by decide +kernel,by decide +kernel,R931.all⟩
  · exact ⟨11,R932.data,by decide +kernel,by decide +kernel,by decide +kernel,R932.all⟩
  · exact ⟨9,R933.data,by decide +kernel,by decide +kernel,by decide +kernel,R933.all⟩
  · exact ⟨11,R934.data,by decide +kernel,by decide +kernel,by decide +kernel,R934.all⟩
  · exact ⟨12,R935.data,by decide +kernel,by decide +kernel,by decide +kernel,R935.all⟩
  · exact ⟨10,R936.data,by decide +kernel,by decide +kernel,by decide +kernel,R936.all⟩
  · exact ⟨12,R937.data,by decide +kernel,by decide +kernel,by decide +kernel,R937.all⟩
  · exact ⟨9,R938.data,by decide +kernel,by decide +kernel,by decide +kernel,R938.all⟩
  · exact ⟨12,R939.data,by decide +kernel,by decide +kernel,by decide +kernel,R939.all⟩
  · exact ⟨13,R940.data,by decide +kernel,by decide +kernel,by decide +kernel,R940.all⟩
  · exact ⟨11,R941.data,by decide +kernel,by decide +kernel,by decide +kernel,R941.all⟩
  · exact ⟨12,R942.data,by decide +kernel,by decide +kernel,by decide +kernel,R942.all⟩
  · exact ⟨10,R943.data,by decide +kernel,by decide +kernel,by decide +kernel,R943.all⟩
  · exact ⟨11,R944.data,by decide +kernel,by decide +kernel,by decide +kernel,R944.all⟩
  · exact ⟨12,R945.data,by decide +kernel,by decide +kernel,by decide +kernel,R945.all⟩
  · exact ⟨12,R946.data,by decide +kernel,by decide +kernel,by decide +kernel,R946.all⟩
  · exact ⟨15,R947.data,by decide +kernel,by decide +kernel,by decide +kernel,R947.all⟩
  · exact ⟨11,R948.data,by decide +kernel,by decide +kernel,by decide +kernel,R948.all⟩
  · exact ⟨12,R949.data,by decide +kernel,by decide +kernel,by decide +kernel,R949.all⟩
  · exact ⟨13,R950.data,by decide +kernel,by decide +kernel,by decide +kernel,R950.all⟩
  · exact ⟨14,R951.data,by decide +kernel,by decide +kernel,by decide +kernel,R951.all⟩
  · exact ⟨12,R952.data,by decide +kernel,by decide +kernel,by decide +kernel,R952.all⟩
  · exact ⟨11,R953.data,by decide +kernel,by decide +kernel,by decide +kernel,R953.all⟩
  · exact ⟨9,R954.data,by decide +kernel,by decide +kernel,by decide +kernel,R954.all⟩
  · exact ⟨12,R955.data,by decide +kernel,by decide +kernel,by decide +kernel,R955.all⟩
  · exact ⟨14,R956.data,by decide +kernel,by decide +kernel,by decide +kernel,R956.all⟩
  · exact ⟨11,R957.data,by decide +kernel,by decide +kernel,by decide +kernel,R957.all⟩
  · exact ⟨11,R958.data,by decide +kernel,by decide +kernel,by decide +kernel,R958.all⟩
  · exact ⟨15,R959.data,by decide +kernel,by decide +kernel,by decide +kernel,R959.all⟩

end EFL13M33Three.TriFive
