module
public meta import EFL13.M33Three.TenPlanDecoder
public import EFL13.Quick.TenPalette
public import EFL13.Quick.TenBlock
public import EFL13.Quick.TenRow
public import EFL13.M33Three.QuartetRestricted
public import EFL13.M33Three.FastPalette
public import EFL13.M33Three.PackedInk
public import EFL13.M33Three.TrianglePlanes
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace EFL13M33Three.TenCompact00P44
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 44, 97, 385, 1538, 6146]
def xs : Array Nat := #[532, 1044, 2068, 4116, 2564, 4612, 3076, 5124, 536, 1048, 2072, 4120, 2568, 4616, 3080, 5128, 2576, 4624, 3088, 5136, 148, 276, 196, 324, 152, 280, 200, 328, 176, 304, 208, 336, 84, 88]
tenPlans 0xb00540a803402600b00a403202300980a20310228094a083042420a10a043022410a0880c2060830218a023012408a0480a2050828214 0x300540090044021010408104042011004800b00140090044021010408104042011002602280120088042020810208084011800a0048022010808204082010c0850024011008404102040c0050024011008404101840a0048022010806002c01100600280120088028012007 0x549286a13738512a769414a09627827ab035603817a6b39845159642074b83a52 0xcccccc7bccc61cccccbbccccccccc8bbbc 0x1b693207a4832846950a7026a897151a3589740b6a453721589108944372b63b62 0xc0ccacc5c15ccbcccccccccccc4c6ccbcb 0x7956c1482b3c62840395137a6501820472a81c5c8b3a9376b21b509816c74294a0 0x5dcd1dc0ddc24d0caadc59ddddbcbdd34d 0x1ab2537890623547a60980389416751729a5640467a89629b131085a53824b3472 0xcccccccbccbccccc8ccccccc1cabbc4cca 0x32a145897653927b1468167a902845b04a69708241376a9843123596087b53a52 0xcbccccbcccc5bccc8abcccccccccccb1ba 0x7956c318240c9a863b0213418067521a72c8645c72309290b76b54904ac13a9568 0x1ddd74c4ddcdd3dbdb9cd0dd7cbcbddbdc 0x13926a80745254a0793b80786951a4b3421a67035a8969472151257860348b3962 0xccccaccbcc3cccccccbccccccc3bc5cc58 0xa316875249b7a825619312906753462490a850538974a417b5193672084a3b682 0xccccccb3cc5bc1cccccbbcc4cccccc5ccc 0x1479806b23582649703ba0213569a73b5941680841b57235a961a6742087839542 0xccaccc8cc7c71cbcccc8cccccc4bccccc4 0x18a62075349b83429065707146923a293471650a519b4736a85185962084a3b782 0xcc8ccccbccb71c5ccccbbcccccc5cccac7 0xa918624735b47a59236812593684732a5867b04a5b9636791410287b081a39542 0xccccc7bccc8b5cccccacccc1cccbcccccc 0x163289a574ba793524b680b27398151a89265406734854615971023a804a7b6932 0xcccccccca1cbccc4cccccbcccc4acccccc 0x15432a7896b2b86954a730a17963489a56273c042761534589710286a081b39452 0xcbccccbbccccbbcc8dccdbccc15cddccbd 0x7356c1a82b0c04863b5216ba2549871972c84a2c703a9346b70b549810c7329165 0xad05d1cdddcda64ddb99dddadcdc4dddd3 0x7496c1a82b3ca586349206a925078b1572b8c420bc349346b70c549b7081329a61 0x55da76ddc1dad60ddbdcddd11ddddadd33 0x27186549b36583721a94147ab5839329684ab02a967559b14610384708263a752 0xcccbccbccbc5cccccccccccccccca5c15c 0x7956c1a32b0ca489356213b285a1471472b9c85c72309396b1ab4a5018c07894c6 0xdd26d6add0d3d7dcdbd656d0009dda3dac 0x73a6c1942b0904b6385216b1257c8a1572b84c7c82a3934690ab549817c0c39165 0xa5dd6a30dd0d64dad3c8ddd0b8daddcdd 0x7946c1a82b3ca5863b92132a85071619725c680c74389341b76ba59090c632ca45 0xdaad71d5d1cd47005bdddd8d7dbc4adddd 0x1b53894276a4926a5837b09273a156876214a305b6a473a4915102847085b39682 0xcbcc6ccbccc3cbc8ccbcccccccccc9cccb 0x132458a60978a3975420607a925b6498341675068215a2674131054bb3ca893782 0xacccb7ccccccccccccbbccccccccbacccc 0x1843b9625a76859a4723b04273ab59a762931502981763a1864104855086b347a2 0xcbccc5ccccccbcccccccccccc9cc4ccccb 0x3829467a15248ab7536917589064aa605923703415b623817416c952084a3b782 0xcaddccccdd97c8ccccbdbdddd9cc8cc5cc 0x79a6c1382b0c05864b92132a85416bb976c5484c803a9376b102549a10c7329865 0xdd051dcb7dcdad4daddcadda7cdc4283dc 0x7246c198ab0ca4803b9213b185076409627518ac72389346b70b549a10cc349865 0xdd5516d22dc7dddddba955addcdcba3dad 0x794651382bacab86940213812507641972b5c02c7a349346b7ab549018cc329165 0xdd5da6ddacdda70d8d9dd5cd7dbdcad30d 0x7946c1a82b3ca5863b9213b1a507640972c5182c74389346b7ab549010ca329165 0xddd516cdadcd4780db2c5d8d7cd24adddc 0x15a469b273cb438a652970a24963181b72985302589763a45c7106857081a3b4a2 0xcdcdc4bdc1bcd4dcdc7b8cdcccdbd4dd6d 0x7296c1a43b0c03864b9a2341850a67b472c5185c7a289396b72b549010c7389164 0xd5ad162d2dcddd2bddd955dddcbcdadddc 0x325847169a291753b4861706a58490678ab543892a6492451b1023a6053798c72 0xdcccc4d9ddbccccbcaddb91dd3bccccbca 0x231956a78492a7341568163408b75458a6097028795362481a19ab753920b3462 0xc0cc7cccccbbc4acccbbccc1ccccccaccc 0x7946c1a52b3ca4863b5213b6a501821972c05850723c934ab71b849216c7369ac0 0x8d8dd4ddddcdda004b9d00dd7d8dbadd4d 0x389276415a2418395a7b16a850b975907b23602378a45413671a9462086839542 0xcccccccc7cbbc14cbcbccac6cccccccccb 0x12763a5849c6ab29745380897b1354416329cb03291755468a710284a087b356a2 0xcbcca6cbccdddbdc8ddcd5dccdd6dcb41c 0x48369752ba23a86945171ba36095872056b94024186553917418a472087a3b632 0xc8cccccccccccccccc4ccbc47ccc83ccca 0x7456c1983b0c40863b9213b9a502171672a80c2c74589301b7ab54906ac7329165 0xddc541c4ddcd3d8caa2cd9dd0d4cb4dddd 0x75a6c1982b0c04863b5a13208a79141972486c7c50389346b2ab549010ca329165 0xadc5d6cdadc2dddb4bd9d5dd7dbcbd3d74 0x1427069385a9ab2758340027831a65814b5796396a5145a94861023a20767b49b2 0xcc0ccccccccbaccc3cccc3c61cb6cacccc 0x74a651382b0c45869b0a13b685270a0972c5182c743893a7bc0b549a06c13698c5 0xdddd4ad411dd47d2ab9daddd1d4db4d32d
theorem inkColumns (i : Fin 34) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<34)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<34)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 34 at i
  fin_cases i
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨0,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨1,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨2,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨3,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨4,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨5,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨6,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨7,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨8,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨9,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨10,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨11,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨12,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨13,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨14,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨15,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨16,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨17,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨18,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨19,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨20,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨21,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨22,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨23,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨24,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨25,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨26,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨27,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨28,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨29,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨30,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨31,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨32,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨33,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 6 matrix strips i=true := by
  change Fin 34 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨2987061813719568,#[2, 3, 0, 1, 4, 6, 5, 7, 10, 11, 8, 9, 12, 14, 13, 15, 16, 18, 17, 19, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 32, 33]⟩,
⟨3318976886354448,#[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30, 32, 33]⟩,
⟨3581832911401488,#[1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11, 14, 15, 12, 13, 18, 19, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 6 6 matrix strips ops i := by
  change Fin 34 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 6 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 44) (decoded [7, 97, 385, 1538, 6146])) (decoded [84, 88, 148, 152, 176, 196, 200, 208, 276, 280, 304, 324, 328, 336, 532, 536, 1044, 1048, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136]) := by
  rw [← show decoded xs.toList=decoded [84, 88, 148, 152, 176, 196, 200, 208, 276, 280, 304, 324, 328, 336, 532, 536, 1044, 1048, 2068, 2072, 2564, 2568, 2576, 3076, 3080, 3088, 4116, 4120, 4612, 4616, 4624, 5124, 5128, 5136] from decoded_of_quick (by decide +kernel),
      show insert (line 44) (decoded [7, 97, 385, 1538, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact00P44
