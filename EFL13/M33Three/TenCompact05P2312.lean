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
namespace EFL13M33Three.TenCompact05P2312
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 769, 1538, 2312, 3073, 6146]
def xs : Array Nat := #[4108, 4116, 4132, 4164, 4228, 1284, 4356, 2564, 4612, 5124, 4616, 5128, 4368, 2576, 4624, 5136, 4384, 2592, 4640, 5152, 4416, 2624, 4672, 5184, 4480, 2688, 4736, 5248, 5376]
tenPlans 0x1500a404a01501180a204901481140a104881441120a084841421110a0448228092045024410a09084822409202900c 0x300540090044021010408104042011004800b00540090844021010408104021808a0048022010808204082020c0450024011008404102040c0050024011008204081800a0048022010808204081800a00480220108082030014009004402100c00500240110060028012007 0x107346c9b82b025437929a376854c8b1a6b15a769681237027ac54918a5cb33460 0xd4d0ddd8dcd35090ada5d68d4addb 0x9a76b20c184b035876a6413c7859ca84b32b517a430a9876970c52941a5b38c462 0xddd56221d0dd0ad4dd153d8ddddd1 0x147306c9a82b09a73642c106a854c895162b017a487b963123a9c452ba0b38c460 0x3dda5ddd6d73d955dda5dd37dddbd 0x10785ac9b42b06a43752913768c4c8513625b07a60849379b72c14216aca530958 0xd5dadaa8dddd869ddd346d3dddddb 0x47b98a136529c6345113b5786a054632871529603a82412697ab9108c04c75ba3 0xd9cddccdddabaddb2d2ccbba2cddd 0x1a7465cb032b03a9874201379859c8b15a2b167a438b9572a76c14906ac2351468 0x4660dd805cddd9d0d8dd34d59dcbd 0x647052b9a8cb01a9854971306854c85ab66a32b842809376b7c15497cac1733460 0xd1dd53200d1d3dd00addddd5d2d1a 0xbca6417598280c69571241396753c8b9562501a7038b9a72ba7c441c8a023c3460 0xdd4dd31d6d7d0da7ddddd1d44ddd3 0x1a7840b95c2903a48762b13c0844c851a3612579238b9576b7ac54907ac2a31468 0xadd063ddddb5d69dd5dd36d7ddbd5 0x39b7465ca82b05a98642014c3854c195372b61a883069b72a73c54b01a92781406 0x1dad661ddd87db61aadb7dadd0c1 0x9a780b2134cb01548732093c57194816ba2a5b7613ac6b76902c54907a8c035468 0x8dd58d7ddddd5566da34d34d6bdd5 0x2591ab748317b4365a3476085906c2194523a16b82039a1487599a57430b66172 0xcc6dc6acdbbdccdd7cdc8acccdbc6 0xba7341c5082c06a41732913768545cb93620517a980bc676b72584903aca831459 0x94d53a1dddd1c699d0dd6ddb4dddd 0x3a7698b05c28021465b2379c6054c189360b517a638a45b2a73c54901ac2731469 0xdddd9d10dbbdddd51d5adbdd48dd1 0x9a7846103b2b125a0832513c9869c856b4643a710b2a9377b12c549a68c1535460 0x54cd8ddadc50d006dd3dd3b7dddd5 0x5ba713924837986b422ca806b901943a6631278b9053422a057487a651b578361 0xc7c161ccddccd6ccddc46cd7ccccc 0x1a7850c9364b02a4863246907859c8b564b31a767304982621ac54927ac1b3b570 0xdddabddddcbdddd5833dd385dd2db 0x573b4ac908290ab48732013584c4c8a15661327920579a86b90c54b271ca30186b 0xb13b6add1dddd697dd3d668d4ddd1 0x5618497c0b210cb48732483c9759c7ba562b0576056a937621ac84921ab1838460 0xad1dd3d4dd38ddaad0dbd6d44adcd 0x79b806c5a32b03a98642613748c9c84a7524b10a73859642b0ac50961ac2371468 0xd1bddd614d4dd5d65abdb5d0dddd1 0x3a9425167818c6b9a2248967ab0173456b526a73a205c71084a6b708438959b23 0xddddbcc7d5c9dccddddbcddddcc1d 0x1a7062c9384ba254703241306859c8b516318ac79a804b76b7ac549251c132b460 0xdddcddd8dcbdd950da3573dcddd9b 0x796345c2a801cb390562463bc859b814732a5176780591c6b10c2794a33a98c46b 0xddbadd58db10cd641aaddd87ddd2d 0x5a73b0c9182b6219874964378c54c8b25a5b017a230a9875a76c14921abc633460 0x64d1d00dddd6dddd911ddaddb6dd1 0x1a43b6c058203b496752413768c9c8ba7625817a058a9672b1ac449031c253346b 0xdbd33dd867ddd90ad57d45749dddd 0x34b761a298156cb342294a67b5019b8a624a5180893a56235817097451b620743 0x3d7cbcc9ccc3cccd5cc54dccdcccc 0x1a792bc5846b54a98734013269c1c069385632ab4b069375a12c84079ac183ba50 0xd2ad3b0ddd635ddd83dd5ddddd5d 0x19784605a3cb03a48652053c7849c81b5a2a517b13809672970c54967ac2a31468 0xdd4d46646dddddb6dadd3dd4bbb2b 0x1a7845390c2b05a98632461c7859cb1a36230176850b9376270c44927acb53a468 0xa64ddabdd3d8b9dd80dd64d44ddbd 0x3a7846c05b2c07a48b62013b6844ca69b36952cb238097b0718c54921ac1a3a460 0xa1d5dddd9d78dd99d55d75dd9bd15 0x7a5046c93b2b02a9853291367054987ab6b1567a2305c68b47ac52901ac8311469 0xd1dddd800ccdddddda3dd6dd4ddb1 0x5a46b079182b02198641463c0829c82a56a1087323509876b7ca5495bac1733460 0xdd4dd34ddc7dd9dadadaddd7bcdd3 0x1a538609bc2b0539764291360854c8a1762b8a7045ba9672701c549b31c2533468 0xddd3dad86ddadd9dddbcd077ddcdd 0x6a734159b82b017985a2813c6954c891566a20b92b8a9306b04c54701ac2a33467 0xd4cddd7ddcd35d7d0dbddad5d10d8 0x1b7350c9a82c05a972b30162a859c185242ab17646809b75b72c8493a1c6731460 0x4dda36dd3dd0c9dddbad44d7ddc6a 0x59436170a82401a986ba21cb7059b825760b5a784385927623a7549c1ac1934b60 0x36bd6c10bbd0ddddddd8d332ddcd8 0x387659c0124a08b479624c706359a845b323b17a13809676a20b529158c473a46c 0xddad59ddddcdbbdd0178d6d5dddba 0x5c912ba63837b265c926c048970b381a4a127588954637a97b453107602648521 0xd1ddddc6d4c5dad17d6749dddddad 0x91b846c0532b03a58712a7304859c851762476b5b3809612910c7b941ac2a3a468 0x174ad6addcdd7ddd0d7d36ddddcda 0x1a4896c5732b03a4867241069859c351ba2ab015b3804672719c549071ab3cc468 0xddddd06d8cd5bdd60773d7ddd60bd 0x6a1327495814c2a897297b0a3c0683b71a5b6480958b144319671a25608726453 0xddc6dbcdddcd74b9dd95add4bdddd 0x5a7806c9b424016987b201376859c8b15a2b3576458a9b72071c54961ac2a33068 0xa136d36ddcd0391ddbdd4a4001cd4 0x10734695a8c80ca476b2413c9759c861532b507693806b7271ac54b18a3ca29460 0xdd4a20d0b0d0dbbddaaddbd44dddd 0x1ab6435c082b053987624107685958ca732b107a708a9bc621ac54329ab153c460 0xdd4d63d437bddcdad97db6749dddd 0x1978a4c03627054986b2ac30b859185cb32b34767b509386a10c57429a9183ca64 0xdda4d44dbd5ddbd60d76638aadddd 0x1a7860c59b2b03a9864694312054c859b32b016a13079586a47c54a2b9c8731860 0x84dad3dddc75dddd5dda3dd5bdcbd 0x1ca30475682b05a98432913a6854c859362b107a738b469621ac5b029cc13794a0 0x90ddd4d0b77ddd9ddddcb687dddd9 0xa67041593827086915b241308b59c8ab562b7136730a9b86204c54928cca731460 0xdd4ddd1dbdd159bddb7c7dd5ddddd 0x9a7346c0582b0864a53241379059c8b134275a16038a9b72b1ac549618c273b460 0xd1d6d66ddcbadd150d587d1dddcdb 0x13a546c0b82b9364875281a740c4c8b653290176058a9b71b72c52963aca931460 0x53ddd6dd97dddd075ddddd7d4dddb 0x1a7b4609382406a987b2083c6159c1b5832a5173b3051962804c549671c2a3a470 0xbd4a4d6ddcdd5955bdd5d387ddd9d 0x147306c9a82b09a73642c106a854c895162b017a487b963123a9c452ba0b38c460 0xddda5dd85d7ddddddd7ddddddddbd 0x9a734c50b82b01a48635913c7844c8b13682057ab3209676970154927aca83546c 0xdddaddddcddddd1dddddddddddddb 0x954016cba82b035486124639c8a9c865b3ab517673849b0291c054701a02a35c64 0xd11cd3ddddddc7ddddadddd7d6dbd 0x10785ac9b42b06a43752913768c4c8513625b07a60849379b72c14216aca530958 0xddddddd0dddd86dddddddddcddddd 0x1a7340c9b82902a4863261307854c8ba36891c7523059b7657ac1492751b83c460 0xd4dddddd0adbdd9ddadddddd4dddd 0x1a7465cb032b03a9874201379859c8b15a2b167a438b9572a76c14906ac2351468 0xd6dddddd5ddddddddddddddcdddbd 0x647052b9a8cb01a9854971306854c85ab66a32b842809376b7c15497cac1733460 0xd1dc5ddddd1ddddd0dddddd5d2dd3 0x46932b5a1725b1963413765809024973ac146858ab45693057ab17028924a6813 0xdddddddd2bbcd8cddaddddddddbdc 0x1a7840b95c2903a48762b13c0844c851a3612579238b9576b7ac54907ac2a31468 0xdddddddd0dd5dd6ddddddddddddd5 0x2591ab748317b4365a3476085906c2194523a16b82039a1487599a57430b66172 0xdd6dddddddd2dddd7ddcddddddddd 0x9a7146b5c83b02a48c32413c97598561bac05b7a73056b2289bc17041aa2341460 0xdd4ddddd0dd6ddddddddddddddd2d 0x1a7850c9364b02a4863246907859c8b564b31a767304982621ac54927ac1b3b570 0xdddddddd0cddddddddddddd5ddddb 0x573b4ac908290ab48732013584c4c8a15661327920579a86b90c54b271ca30186b 0xdd3dddddddddc6dddddddddddddd1 0x675841c0ba2b07598a4401326859c8b137645b3a738a2b0620bc54901ac9736518 0xdddddddd17dddddddddddddcddd9d 0x143076c9a8b709a486b62c30a854185b7a8b316a26059b39710c52b17a345cc462 0xdddd7dddd4dddddddd2dddddddd8d 0x1a7062c9384ba254703241306859c8b516318ac79a804b76b7ac549251c132b460 0xddddddd40ddddd5dddddddddddddb 0x387659c0124a08b479624c706359a845b323b17a13809676a20b529158c473a46c 0xddddd9ddddcdddd5dddddddddddbd 0x8c71a360b45bc67295a67105398835014909b45384b569ca7cb46873c1ac291037 0xd2dddddd1dd0ddddddddddddddd0d
theorem inkColumns (i : Fin 29) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<29)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<29)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 29 at i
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
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 29 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863417487888,#[0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28]⟩,
⟨3582863420437008,#[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 16, 17, 18, 19, 20, 21, 22, 23, 28]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 5 matrix strips ops i := by
  change Fin 29 at i
  fin_cases i
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact Or.inr (segment_of_quick (by decide +kernel))
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
  · exact Or.inr (segment_of_quick (by decide +kernel))
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 5 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 2312) (decoded [7, 769, 1538, 3073, 6146])) (decoded [1284, 2564, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376]) := by
  rw [← show decoded xs.toList=decoded [1284, 2564, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5128, 5136, 5152, 5184, 5248, 5376] from decoded_of_quick (by decide +kernel),
      show insert (line 2312) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P2312
