module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock016
public import EFL13.M33Three.TriFiveBlock017
public import EFL13.M33Three.TriFiveBlock018
public import EFL13.M33Three.TriFiveBlock019
public import EFL13.M33Three.TriFiveBlock020
public import EFL13.M33Three.TriFiveBlock021
public import EFL13.M33Three.TriFiveBlock022
public import EFL13.M33Three.TriFiveBlock023
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets2 : Layer := [s8_192,s8_193,s8_194,s8_195,s8_196,s8_197,s8_198,s8_199,s8_200,s8_201,s8_202,s8_203,s8_204,s8_205,s8_206,s8_207,s8_208,s8_209,s8_210,s8_211,s8_212,s8_213,s8_214,s8_215,s8_216,s8_217,s8_218,s8_219,s8_220,s8_221,s8_222,s8_223,s8_224,s8_225,s8_226,s8_227,s8_228,s8_229,s8_230,s8_231,s8_232,s8_233,s8_234,s8_235,s8_236,s8_237,s8_238,s8_239,s8_240,s8_241,s8_242,s8_243,s8_244,s8_245,s8_246,s8_247,s8_248,s8_249,s8_250,s8_251,s8_252,s8_253,s8_254,s8_255,s8_256,s8_257,s8_258,s8_259,s8_260,s8_261,s8_262,s8_263,s8_264,s8_265,s8_266,s8_267,s8_268,s8_269,s8_270,s8_271,s8_272,s8_273,s8_274,s8_275,s8_276,s8_277,s8_278,s8_279,s8_280,s8_281,s8_282,s8_283,s8_284,s8_285,s8_286,s8_287]
theorem covers2 : ∀ s ∈ targets2, Catalogue8 s := by
  intro s h
  simp only [targets2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,R192.data,by decide +kernel,by decide +kernel,by decide +kernel,R192.all⟩
  · exact ⟨11,R193.data,by decide +kernel,by decide +kernel,by decide +kernel,R193.all⟩
  · exact ⟨13,R194.data,by decide +kernel,by decide +kernel,by decide +kernel,R194.all⟩
  · exact ⟨10,R195.data,by decide +kernel,by decide +kernel,by decide +kernel,R195.all⟩
  · exact ⟨11,R196.data,by decide +kernel,by decide +kernel,by decide +kernel,R196.all⟩
  · exact ⟨12,R197.data,by decide +kernel,by decide +kernel,by decide +kernel,R197.all⟩
  · exact ⟨14,R198.data,by decide +kernel,by decide +kernel,by decide +kernel,R198.all⟩
  · exact ⟨13,R199.data,by decide +kernel,by decide +kernel,by decide +kernel,R199.all⟩
  · exact ⟨10,R200.data,by decide +kernel,by decide +kernel,by decide +kernel,R200.all⟩
  · exact ⟨13,R201.data,by decide +kernel,by decide +kernel,by decide +kernel,R201.all⟩
  · exact ⟨12,R202.data,by decide +kernel,by decide +kernel,by decide +kernel,R202.all⟩
  · exact ⟨13,R203.data,by decide +kernel,by decide +kernel,by decide +kernel,R203.all⟩
  · exact ⟨9,R204.data,by decide +kernel,by decide +kernel,by decide +kernel,R204.all⟩
  · exact ⟨11,R205.data,by decide +kernel,by decide +kernel,by decide +kernel,R205.all⟩
  · exact ⟨12,R206.data,by decide +kernel,by decide +kernel,by decide +kernel,R206.all⟩
  · exact ⟨13,R207.data,by decide +kernel,by decide +kernel,by decide +kernel,R207.all⟩
  · exact ⟨12,R208.data,by decide +kernel,by decide +kernel,by decide +kernel,R208.all⟩
  · exact ⟨11,R209.data,by decide +kernel,by decide +kernel,by decide +kernel,R209.all⟩
  · exact ⟨9,R210.data,by decide +kernel,by decide +kernel,by decide +kernel,R210.all⟩
  · exact ⟨9,R211.data,by decide +kernel,by decide +kernel,by decide +kernel,R211.all⟩
  · exact ⟨12,R212.data,by decide +kernel,by decide +kernel,by decide +kernel,R212.all⟩
  · exact ⟨11,R213.data,by decide +kernel,by decide +kernel,by decide +kernel,R213.all⟩
  · exact ⟨11,R214.data,by decide +kernel,by decide +kernel,by decide +kernel,R214.all⟩
  · exact ⟨13,R215.data,by decide +kernel,by decide +kernel,by decide +kernel,R215.all⟩
  · exact ⟨11,R216.data,by decide +kernel,by decide +kernel,by decide +kernel,R216.all⟩
  · exact ⟨11,R217.data,by decide +kernel,by decide +kernel,by decide +kernel,R217.all⟩
  · exact ⟨11,R218.data,by decide +kernel,by decide +kernel,by decide +kernel,R218.all⟩
  · exact ⟨9,R219.data,by decide +kernel,by decide +kernel,by decide +kernel,R219.all⟩
  · exact ⟨9,R220.data,by decide +kernel,by decide +kernel,by decide +kernel,R220.all⟩
  · exact ⟨11,R221.data,by decide +kernel,by decide +kernel,by decide +kernel,R221.all⟩
  · exact ⟨9,R222.data,by decide +kernel,by decide +kernel,by decide +kernel,R222.all⟩
  · exact ⟨13,R223.data,by decide +kernel,by decide +kernel,by decide +kernel,R223.all⟩
  · exact ⟨9,R224.data,by decide +kernel,by decide +kernel,by decide +kernel,R224.all⟩
  · exact ⟨9,R225.data,by decide +kernel,by decide +kernel,by decide +kernel,R225.all⟩
  · exact ⟨10,R226.data,by decide +kernel,by decide +kernel,by decide +kernel,R226.all⟩
  · exact ⟨12,R227.data,by decide +kernel,by decide +kernel,by decide +kernel,R227.all⟩
  · exact ⟨10,R228.data,by decide +kernel,by decide +kernel,by decide +kernel,R228.all⟩
  · exact ⟨10,R229.data,by decide +kernel,by decide +kernel,by decide +kernel,R229.all⟩
  · exact ⟨11,R230.data,by decide +kernel,by decide +kernel,by decide +kernel,R230.all⟩
  · exact ⟨11,R231.data,by decide +kernel,by decide +kernel,by decide +kernel,R231.all⟩
  · exact ⟨11,R232.data,by decide +kernel,by decide +kernel,by decide +kernel,R232.all⟩
  · exact ⟨12,R233.data,by decide +kernel,by decide +kernel,by decide +kernel,R233.all⟩
  · exact ⟨9,R234.data,by decide +kernel,by decide +kernel,by decide +kernel,R234.all⟩
  · exact ⟨12,R235.data,by decide +kernel,by decide +kernel,by decide +kernel,R235.all⟩
  · exact ⟨12,R236.data,by decide +kernel,by decide +kernel,by decide +kernel,R236.all⟩
  · exact ⟨11,R237.data,by decide +kernel,by decide +kernel,by decide +kernel,R237.all⟩
  · exact ⟨9,R238.data,by decide +kernel,by decide +kernel,by decide +kernel,R238.all⟩
  · exact ⟨10,R239.data,by decide +kernel,by decide +kernel,by decide +kernel,R239.all⟩
  · exact ⟨12,R240.data,by decide +kernel,by decide +kernel,by decide +kernel,R240.all⟩
  · exact ⟨9,R241.data,by decide +kernel,by decide +kernel,by decide +kernel,R241.all⟩
  · exact ⟨11,R242.data,by decide +kernel,by decide +kernel,by decide +kernel,R242.all⟩
  · exact ⟨12,R243.data,by decide +kernel,by decide +kernel,by decide +kernel,R243.all⟩
  · exact ⟨11,R244.data,by decide +kernel,by decide +kernel,by decide +kernel,R244.all⟩
  · exact ⟨15,R245.data,by decide +kernel,by decide +kernel,by decide +kernel,R245.all⟩
  · exact ⟨13,R246.data,by decide +kernel,by decide +kernel,by decide +kernel,R246.all⟩
  · exact ⟨10,R247.data,by decide +kernel,by decide +kernel,by decide +kernel,R247.all⟩
  · exact ⟨9,R248.data,by decide +kernel,by decide +kernel,by decide +kernel,R248.all⟩
  · exact ⟨11,R249.data,by decide +kernel,by decide +kernel,by decide +kernel,R249.all⟩
  · exact ⟨8,R250.data,by decide +kernel,by decide +kernel,by decide +kernel,R250.all⟩
  · exact ⟨11,R251.data,by decide +kernel,by decide +kernel,by decide +kernel,R251.all⟩
  · exact ⟨9,R252.data,by decide +kernel,by decide +kernel,by decide +kernel,R252.all⟩
  · exact ⟨12,R253.data,by decide +kernel,by decide +kernel,by decide +kernel,R253.all⟩
  · exact ⟨10,R254.data,by decide +kernel,by decide +kernel,by decide +kernel,R254.all⟩
  · exact ⟨11,R255.data,by decide +kernel,by decide +kernel,by decide +kernel,R255.all⟩
  · exact ⟨10,R256.data,by decide +kernel,by decide +kernel,by decide +kernel,R256.all⟩
  · exact ⟨9,R257.data,by decide +kernel,by decide +kernel,by decide +kernel,R257.all⟩
  · exact ⟨9,R258.data,by decide +kernel,by decide +kernel,by decide +kernel,R258.all⟩
  · exact ⟨10,R259.data,by decide +kernel,by decide +kernel,by decide +kernel,R259.all⟩
  · exact ⟨11,R260.data,by decide +kernel,by decide +kernel,by decide +kernel,R260.all⟩
  · exact ⟨13,R261.data,by decide +kernel,by decide +kernel,by decide +kernel,R261.all⟩
  · exact ⟨12,R262.data,by decide +kernel,by decide +kernel,by decide +kernel,R262.all⟩
  · exact ⟨12,R263.data,by decide +kernel,by decide +kernel,by decide +kernel,R263.all⟩
  · exact ⟨14,R264.data,by decide +kernel,by decide +kernel,by decide +kernel,R264.all⟩
  · exact ⟨12,R265.data,by decide +kernel,by decide +kernel,by decide +kernel,R265.all⟩
  · exact ⟨11,R266.data,by decide +kernel,by decide +kernel,by decide +kernel,R266.all⟩
  · exact ⟨9,R267.data,by decide +kernel,by decide +kernel,by decide +kernel,R267.all⟩
  · exact ⟨11,R268.data,by decide +kernel,by decide +kernel,by decide +kernel,R268.all⟩
  · exact ⟨11,R269.data,by decide +kernel,by decide +kernel,by decide +kernel,R269.all⟩
  · exact ⟨9,R270.data,by decide +kernel,by decide +kernel,by decide +kernel,R270.all⟩
  · exact ⟨13,R271.data,by decide +kernel,by decide +kernel,by decide +kernel,R271.all⟩
  · exact ⟨10,R272.data,by decide +kernel,by decide +kernel,by decide +kernel,R272.all⟩
  · exact ⟨13,R273.data,by decide +kernel,by decide +kernel,by decide +kernel,R273.all⟩
  · exact ⟨12,R274.data,by decide +kernel,by decide +kernel,by decide +kernel,R274.all⟩
  · exact ⟨10,R275.data,by decide +kernel,by decide +kernel,by decide +kernel,R275.all⟩
  · exact ⟨12,R276.data,by decide +kernel,by decide +kernel,by decide +kernel,R276.all⟩
  · exact ⟨11,R277.data,by decide +kernel,by decide +kernel,by decide +kernel,R277.all⟩
  · exact ⟨13,R278.data,by decide +kernel,by decide +kernel,by decide +kernel,R278.all⟩
  · exact ⟨9,R279.data,by decide +kernel,by decide +kernel,by decide +kernel,R279.all⟩
  · exact ⟨12,R280.data,by decide +kernel,by decide +kernel,by decide +kernel,R280.all⟩
  · exact ⟨7,R281.data,by decide +kernel,by decide +kernel,by decide +kernel,R281.all⟩
  · exact ⟨9,R282.data,by decide +kernel,by decide +kernel,by decide +kernel,R282.all⟩
  · exact ⟨13,R283.data,by decide +kernel,by decide +kernel,by decide +kernel,R283.all⟩
  · exact ⟨10,R284.data,by decide +kernel,by decide +kernel,by decide +kernel,R284.all⟩
  · exact ⟨9,R285.data,by decide +kernel,by decide +kernel,by decide +kernel,R285.all⟩
  · exact ⟨10,R286.data,by decide +kernel,by decide +kernel,by decide +kernel,R286.all⟩
  · exact ⟨10,R287.data,by decide +kernel,by decide +kernel,by decide +kernel,R287.all⟩

end EFL13M33Three.TriFive
