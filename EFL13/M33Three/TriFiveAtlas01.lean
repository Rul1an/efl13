module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock008
public import EFL13.M33Three.TriFiveBlock009
public import EFL13.M33Three.TriFiveBlock010
public import EFL13.M33Three.TriFiveBlock011
public import EFL13.M33Three.TriFiveBlock012
public import EFL13.M33Three.TriFiveBlock013
public import EFL13.M33Three.TriFiveBlock014
public import EFL13.M33Three.TriFiveBlock015
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets1 : Layer := [s8_96,s8_97,s8_98,s8_99,s8_100,s8_101,s8_102,s8_103,s8_104,s8_105,s8_106,s8_107,s8_108,s8_109,s8_110,s8_111,s8_112,s8_113,s8_114,s8_115,s8_116,s8_117,s8_118,s8_119,s8_120,s8_121,s8_122,s8_123,s8_124,s8_125,s8_126,s8_127,s8_128,s8_129,s8_130,s8_131,s8_132,s8_133,s8_134,s8_135,s8_136,s8_137,s8_138,s8_139,s8_140,s8_141,s8_142,s8_143,s8_144,s8_145,s8_146,s8_147,s8_148,s8_149,s8_150,s8_151,s8_152,s8_153,s8_154,s8_155,s8_156,s8_157,s8_158,s8_159,s8_160,s8_161,s8_162,s8_163,s8_164,s8_165,s8_166,s8_167,s8_168,s8_169,s8_170,s8_171,s8_172,s8_173,s8_174,s8_175,s8_176,s8_177,s8_178,s8_179,s8_180,s8_181,s8_182,s8_183,s8_184,s8_185,s8_186,s8_187,s8_188,s8_189,s8_190,s8_191]
theorem covers1 : ∀ s ∈ targets1, Catalogue8 s := by
  intro s h
  simp only [targets1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨13,R96.data,by decide +kernel,by decide +kernel,by decide +kernel,R96.all⟩
  · exact ⟨9,R97.data,by decide +kernel,by decide +kernel,by decide +kernel,R97.all⟩
  · exact ⟨9,R98.data,by decide +kernel,by decide +kernel,by decide +kernel,R98.all⟩
  · exact ⟨10,R99.data,by decide +kernel,by decide +kernel,by decide +kernel,R99.all⟩
  · exact ⟨11,R100.data,by decide +kernel,by decide +kernel,by decide +kernel,R100.all⟩
  · exact ⟨13,R101.data,by decide +kernel,by decide +kernel,by decide +kernel,R101.all⟩
  · exact ⟨12,R102.data,by decide +kernel,by decide +kernel,by decide +kernel,R102.all⟩
  · exact ⟨11,R103.data,by decide +kernel,by decide +kernel,by decide +kernel,R103.all⟩
  · exact ⟨10,R104.data,by decide +kernel,by decide +kernel,by decide +kernel,R104.all⟩
  · exact ⟨7,R105.data,by decide +kernel,by decide +kernel,by decide +kernel,R105.all⟩
  · exact ⟨11,R106.data,by decide +kernel,by decide +kernel,by decide +kernel,R106.all⟩
  · exact ⟨14,R107.data,by decide +kernel,by decide +kernel,by decide +kernel,R107.all⟩
  · exact ⟨10,R108.data,by decide +kernel,by decide +kernel,by decide +kernel,R108.all⟩
  · exact ⟨10,R109.data,by decide +kernel,by decide +kernel,by decide +kernel,R109.all⟩
  · exact ⟨10,R110.data,by decide +kernel,by decide +kernel,by decide +kernel,R110.all⟩
  · exact ⟨9,R111.data,by decide +kernel,by decide +kernel,by decide +kernel,R111.all⟩
  · exact ⟨9,R112.data,by decide +kernel,by decide +kernel,by decide +kernel,R112.all⟩
  · exact ⟨12,R113.data,by decide +kernel,by decide +kernel,by decide +kernel,R113.all⟩
  · exact ⟨12,R114.data,by decide +kernel,by decide +kernel,by decide +kernel,R114.all⟩
  · exact ⟨10,R115.data,by decide +kernel,by decide +kernel,by decide +kernel,R115.all⟩
  · exact ⟨10,R116.data,by decide +kernel,by decide +kernel,by decide +kernel,R116.all⟩
  · exact ⟨13,R117.data,by decide +kernel,by decide +kernel,by decide +kernel,R117.all⟩
  · exact ⟨12,R118.data,by decide +kernel,by decide +kernel,by decide +kernel,R118.all⟩
  · exact ⟨12,R119.data,by decide +kernel,by decide +kernel,by decide +kernel,R119.all⟩
  · exact ⟨12,R120.data,by decide +kernel,by decide +kernel,by decide +kernel,R120.all⟩
  · exact ⟨10,R121.data,by decide +kernel,by decide +kernel,by decide +kernel,R121.all⟩
  · exact ⟨11,R122.data,by decide +kernel,by decide +kernel,by decide +kernel,R122.all⟩
  · exact ⟨11,R123.data,by decide +kernel,by decide +kernel,by decide +kernel,R123.all⟩
  · exact ⟨10,R124.data,by decide +kernel,by decide +kernel,by decide +kernel,R124.all⟩
  · exact ⟨9,R125.data,by decide +kernel,by decide +kernel,by decide +kernel,R125.all⟩
  · exact ⟨10,R126.data,by decide +kernel,by decide +kernel,by decide +kernel,R126.all⟩
  · exact ⟨10,R127.data,by decide +kernel,by decide +kernel,by decide +kernel,R127.all⟩
  · exact ⟨12,R128.data,by decide +kernel,by decide +kernel,by decide +kernel,R128.all⟩
  · exact ⟨11,R129.data,by decide +kernel,by decide +kernel,by decide +kernel,R129.all⟩
  · exact ⟨12,R130.data,by decide +kernel,by decide +kernel,by decide +kernel,R130.all⟩
  · exact ⟨14,R131.data,by decide +kernel,by decide +kernel,by decide +kernel,R131.all⟩
  · exact ⟨13,R132.data,by decide +kernel,by decide +kernel,by decide +kernel,R132.all⟩
  · exact ⟨10,R133.data,by decide +kernel,by decide +kernel,by decide +kernel,R133.all⟩
  · exact ⟨11,R134.data,by decide +kernel,by decide +kernel,by decide +kernel,R134.all⟩
  · exact ⟨14,R135.data,by decide +kernel,by decide +kernel,by decide +kernel,R135.all⟩
  · exact ⟨9,R136.data,by decide +kernel,by decide +kernel,by decide +kernel,R136.all⟩
  · exact ⟨11,R137.data,by decide +kernel,by decide +kernel,by decide +kernel,R137.all⟩
  · exact ⟨12,R138.data,by decide +kernel,by decide +kernel,by decide +kernel,R138.all⟩
  · exact ⟨10,R139.data,by decide +kernel,by decide +kernel,by decide +kernel,R139.all⟩
  · exact ⟨11,R140.data,by decide +kernel,by decide +kernel,by decide +kernel,R140.all⟩
  · exact ⟨10,R141.data,by decide +kernel,by decide +kernel,by decide +kernel,R141.all⟩
  · exact ⟨11,R142.data,by decide +kernel,by decide +kernel,by decide +kernel,R142.all⟩
  · exact ⟨12,R143.data,by decide +kernel,by decide +kernel,by decide +kernel,R143.all⟩
  · exact ⟨11,R144.data,by decide +kernel,by decide +kernel,by decide +kernel,R144.all⟩
  · exact ⟨13,R145.data,by decide +kernel,by decide +kernel,by decide +kernel,R145.all⟩
  · exact ⟨10,R146.data,by decide +kernel,by decide +kernel,by decide +kernel,R146.all⟩
  · exact ⟨9,R147.data,by decide +kernel,by decide +kernel,by decide +kernel,R147.all⟩
  · exact ⟨11,R148.data,by decide +kernel,by decide +kernel,by decide +kernel,R148.all⟩
  · exact ⟨12,R149.data,by decide +kernel,by decide +kernel,by decide +kernel,R149.all⟩
  · exact ⟨12,R150.data,by decide +kernel,by decide +kernel,by decide +kernel,R150.all⟩
  · exact ⟨11,R151.data,by decide +kernel,by decide +kernel,by decide +kernel,R151.all⟩
  · exact ⟨9,R152.data,by decide +kernel,by decide +kernel,by decide +kernel,R152.all⟩
  · exact ⟨11,R153.data,by decide +kernel,by decide +kernel,by decide +kernel,R153.all⟩
  · exact ⟨13,R154.data,by decide +kernel,by decide +kernel,by decide +kernel,R154.all⟩
  · exact ⟨13,R155.data,by decide +kernel,by decide +kernel,by decide +kernel,R155.all⟩
  · exact ⟨13,R156.data,by decide +kernel,by decide +kernel,by decide +kernel,R156.all⟩
  · exact ⟨13,R157.data,by decide +kernel,by decide +kernel,by decide +kernel,R157.all⟩
  · exact ⟨10,R158.data,by decide +kernel,by decide +kernel,by decide +kernel,R158.all⟩
  · exact ⟨11,R159.data,by decide +kernel,by decide +kernel,by decide +kernel,R159.all⟩
  · exact ⟨13,R160.data,by decide +kernel,by decide +kernel,by decide +kernel,R160.all⟩
  · exact ⟨10,R161.data,by decide +kernel,by decide +kernel,by decide +kernel,R161.all⟩
  · exact ⟨12,R162.data,by decide +kernel,by decide +kernel,by decide +kernel,R162.all⟩
  · exact ⟨10,R163.data,by decide +kernel,by decide +kernel,by decide +kernel,R163.all⟩
  · exact ⟨9,R164.data,by decide +kernel,by decide +kernel,by decide +kernel,R164.all⟩
  · exact ⟨9,R165.data,by decide +kernel,by decide +kernel,by decide +kernel,R165.all⟩
  · exact ⟨12,R166.data,by decide +kernel,by decide +kernel,by decide +kernel,R166.all⟩
  · exact ⟨10,R167.data,by decide +kernel,by decide +kernel,by decide +kernel,R167.all⟩
  · exact ⟨9,R168.data,by decide +kernel,by decide +kernel,by decide +kernel,R168.all⟩
  · exact ⟨11,R169.data,by decide +kernel,by decide +kernel,by decide +kernel,R169.all⟩
  · exact ⟨10,R170.data,by decide +kernel,by decide +kernel,by decide +kernel,R170.all⟩
  · exact ⟨11,R171.data,by decide +kernel,by decide +kernel,by decide +kernel,R171.all⟩
  · exact ⟨11,R172.data,by decide +kernel,by decide +kernel,by decide +kernel,R172.all⟩
  · exact ⟨10,R173.data,by decide +kernel,by decide +kernel,by decide +kernel,R173.all⟩
  · exact ⟨15,R174.data,by decide +kernel,by decide +kernel,by decide +kernel,R174.all⟩
  · exact ⟨11,R175.data,by decide +kernel,by decide +kernel,by decide +kernel,R175.all⟩
  · exact ⟨11,R176.data,by decide +kernel,by decide +kernel,by decide +kernel,R176.all⟩
  · exact ⟨9,R177.data,by decide +kernel,by decide +kernel,by decide +kernel,R177.all⟩
  · exact ⟨7,R178.data,by decide +kernel,by decide +kernel,by decide +kernel,R178.all⟩
  · exact ⟨9,R179.data,by decide +kernel,by decide +kernel,by decide +kernel,R179.all⟩
  · exact ⟨11,R180.data,by decide +kernel,by decide +kernel,by decide +kernel,R180.all⟩
  · exact ⟨13,R181.data,by decide +kernel,by decide +kernel,by decide +kernel,R181.all⟩
  · exact ⟨14,R182.data,by decide +kernel,by decide +kernel,by decide +kernel,R182.all⟩
  · exact ⟨13,R183.data,by decide +kernel,by decide +kernel,by decide +kernel,R183.all⟩
  · exact ⟨9,R184.data,by decide +kernel,by decide +kernel,by decide +kernel,R184.all⟩
  · exact ⟨10,R185.data,by decide +kernel,by decide +kernel,by decide +kernel,R185.all⟩
  · exact ⟨9,R186.data,by decide +kernel,by decide +kernel,by decide +kernel,R186.all⟩
  · exact ⟨13,R187.data,by decide +kernel,by decide +kernel,by decide +kernel,R187.all⟩
  · exact ⟨10,R188.data,by decide +kernel,by decide +kernel,by decide +kernel,R188.all⟩
  · exact ⟨10,R189.data,by decide +kernel,by decide +kernel,by decide +kernel,R189.all⟩
  · exact ⟨9,R190.data,by decide +kernel,by decide +kernel,by decide +kernel,R190.all⟩
  · exact ⟨11,R191.data,by decide +kernel,by decide +kernel,by decide +kernel,R191.all⟩

end EFL13M33Three.TriFive
