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
namespace EFL13M33Three.TenCompact05P1288
open EFL13Geometry EFL13M33Stars Outside ExtraPalette Triangle Triangle.Packed Lanes Least
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def core : List Nat := [7, 769, 1288, 1538, 3073, 6146]
def xs : Array Nat := #[2068, 2084, 2116, 2180, 4116, 4132, 4164, 4228, 2320, 2336, 2368, 2432, 4368, 4384, 4416, 4480, 2576, 2592, 2624, 2688, 4624, 4640, 4672, 4736, 5136, 5152, 5184, 5248, 2060, 4108, 2308, 4356, 2564, 4612, 5124, 2568, 4616]
tenPlans 0x12085045012408a04882241201880ca40510284141094049024412105402901440a108c045022411104c0250124091084241120490144422111048814 0x300540090044021010408104042011004800b00540090044021010408104042010c0450824011008404102020c0450024011008404102040c0050024011008204081800a0048022010808204081800a00480220108082030014009004402100c00500240110060028012007 0x1a5643c908270ca983252850b613c8a17b2a5b79730b9686214cb492715a8c3460 0x7ddbb7cddd3b945d9d90ddddbdddbddcdd4dd 0x9a76b20c184b0c58762a6813c759ca84b32b517a430a9876970c52941a5b38c462 0x12533dd1dd20ad2dd51d46d0dddd1ddddd146 0x94730ac5182b3ca0872428716959c8165a245176638b9542b7c354907ac2a33461 0xd5db4dddd0dcd0db6d016ddbddd51ddbddddd 0x17534609ac290c64852b281ac654c8b1372b671a93058b71203c54925aca836410 0xa3dd7dddd477dd8b96ddddbd9ddd74dd9d3da 0x1a7643c0582b0c54892328907659c8b1342b157a1380b676279c54925aba731460 0x5add66cdd93ddddbd5a0dd3d0dddcb9cdddda 0x147306c9a82b08a7362429106a54c895162b017a487b963123a9c452ba0b38c460 0xad5dd3ddcdddddd75ad3556dd55d6dddb9d3d 0x1a3456c078290ca4865b287364c6c851942b357904b6938291ac5701bac2a334b0 0x7dddbd7d35ddddddda7dddbdd2d3d96d8ddd6 0x197346c5a8240ca9862b28136759c8315621ba76058b9372b74c54917a02933460 0xa5ddbd7a3dddd4dddad0d4db5dddcddcdaddd 0x1a7b05c9382b0c59862398132753c8b15662507aa38b9276b04c14917ac235a460 0x72d6db7da0dca47dd4d0a6dd9d9ddd4cdd4dd 0x374ab65908cb0c4986252593c06968b13a2b6837035ac872a74c14971ac2b31460 0xddddadd111dd7dd51dd012ddd1dddbdd2d57d 0xca730819b42b061987239543c674c5a236ba71c2238a9676b701c49250c5031468 0xbda6dddbd0d1ad81d15add8d9d98dd4d5ddd5 0x1a73465908cb0c69872327130654ac1b562b60a80c839b77a1458492a3c132b460 0xd5d83dabd4dddddd9a98d2b5d5dd5dd2dd4d7 0x1a75b690384b0c69852328134753c851ba206a1b73459082b14c5ca0716239c406 0xddd7addcda6d0c69d69dd2ddddddabdd8d4dd 0x10734659a8cb0ca9862328c36a7498b1362517ba135b0672b7ac049c0ac2381465 0xa5dddbddd4d50dd5dadd026ddd5d64dd2d9dd 0x196357cba82b0ca4762970c32159281a536b521a038b497691ac549b8a375cc460 0xd58638d82ddddddcbd800dddddd5d4dddddd6 0x2591ab748317843652a3b7608906c2194523a16b82039a1487599a57430b66172 0xd9c8acc6cc6dc6abddcddcdc7cdcccdbccdcc 0x90714635ac2b0ca48721281c7654c8b156236a759507b830b1a754921cc8393460 0xa5dd6ddd34d3dd83dadddddddd36d4dd8d4dd 0x547306c9a81b0c39872428137659c8ba362a517646b59a7120bc509234c3481760 0xdddd4dca1ddc9d7bdddda2ddddad18bcdddad 0x543b0276a81b0ca98326a89c275968bc742345a64385b7c6a17b50c91ab1943460 0xd7dd4dcd29cd6d2dc10dd0d7ddd4dd29dd7d1 0x5a1b46c978240ca9862b90637253c8b754245a76730b9810b1ac54921ac1383460 0xd2ddd8733d3cdd6ddadd7ddd9d98dd6cdddd1 0x9a7346b508c10c5a8627b803c959c458a12b076a83ab967107c254927acb133460 0xd2a1dddd3d6d2d6d2d4d62dd55bdd4d2ddadb 0x743b0a195c2b0ca95623931c0254c8ba762087a573549686b1435492ac0183bc60 0x52d6ddddddaddd81dd85dbd89d98cdddcd4d1 0x6a7803195b2b03749c282916c754c8ba63b1526c265a9380b7a9c4327a0183c410 0x5d47dddbd43cdcd19d59add8d715d4ddd7481 0x1a7849c5b30c0a64873b24b30659c8135620517c130a987627cb54927aca981024 0xb5d6b8bddd9d64dddd4dd2ddd2a5ddd2d9dbb 0x7a53b946082906a48b212813c454c8b1362b5c7970549686012c52931a7a83ca6b 0x53dd0d10c1ac6c9d1addd3ddcad5cdd4dd43d 0x3a7106c9b82b0c69852428137659c8ba53250b76438ab57207ac14169ac1739460 0x505d4d7d20dc9d6dd6ddad5ddddddddcddad1 0x9a7146b5c83b06a48c232813c9598561bac05b7a73056b2289bc17041aa2341460 0xcddd3d7c1d6dd4dddd4dcd0dddd56ddd2dddc 0x1a7806c5b32b0ca3862420193c59c85136b2137546859377ba0c14920a7a901468 0xbddd4d7bdd6ddddddad5dd6ddadd69dcd9ddd 0x5ba713924837586b49224a806901943a6631278b9053422a057487a651b578361 0xcad6cddcc71d6cccc1ccc6dd9ddbdccccccac 0x5a370169b8230cb976242017c859c8ba762b813a435a96720ca354901a327b146c 0xdddd47db1dd69c1ddd8dadd6ddd818dddba7d 0x3a7b46c0982b0c648921587306c9c8ba342a5136035a9b82b17c54761ac2735460 0xd2ad1dd551ddd16dd6ddadd51da5dddd817dd 0xca38b765042b06841723931c76514a8c765ba9702c0a93738106549250b1a3c468 0xd24dd4ddd1dddbdd5daddddd964a9bdd19ddd 0x54a806c9b3290ca4862b2a13b054c851366b051923854b79a70c14176ac2739468 0xb3dab31dd16cdddd9ddd1ddddddddddcdad7b 0x1a3749b068260ca48b278b13c754c5217a623915b5809377a10c84960a526334cb 0x6d5dddcd349cdc5bdd5dbddddad3c4ddc94dd 0x1a7046b9382b0c9487262813c054a915b32b51795680c3702a1c84927acba34560 0xdd586dadd4dc9d7d5ad85dd5ddd3dcdd99dd6 0x19a806c5372b079a862c2a376059c85b7423b1654185b6729b0c54930ac2a31468 0x3d944dcddddcda6dbdd56ddcdd377bd779a3d 0x34b761a298157cb34822c4a675019b8a624a5180893a56235817097451b620743 0xda546dddddddd7cccc93dbdd5ddaddcccadd4 0x3478691bac2b0c5486272013c753c8b1564b521a238b9076a70c50927ac4593468 0xad5dad1ad6d4dd9dda4d16d5dddd6d0db9ddd 0xa46527913831297ba852741956068a3b7a351480183b724ba9650283662470541 0xbcac5c4cccccc5cc96cccccdccdccbcccccca 0x3a7846c05b2c01a48b262713b644ca69b36952cb238097b0718c54921ac1a3a460 0x5dd75dd5d1ddddd795d89d9dda95d9bd19d75 0x7a5046c93b2b0ca9852328136754987ab6b1567a2305c68b47ac52901ac8311469 0x3ddd6d3121dcdd8cdd0ddd0ddd1d64ddbdd4d 0x1a534069b82b0c69a723210376c9c6413b285a76185a9b72b7ac50913cc2835460 0xd0c8d7dd5dd79cddddda730ddd85d4d6d64d4 0xa138b9c5042b0c548723254370c9c8ba762b0176036198762a1c54951ac893b460 0x7dd464dd2d97dddd554ddddddd4d1dddd91dd 0x43b80ac9672bac5987262a1c7659c805342051b6438b9a76b73514921aca301048 0x635767c110dd9ddb5dd07dd51d0d70dcd63dd 0x1a7342c908b36c54879a28190659c850b32ab560738a9606b30c54729a2c314567 0xdb5da6dddddc64d5dd4d0ddd52dd7ddddb02a 0x14790635a82b6ca987032813c654b0913c215a7646859372b7ac50b47ac2931460 0xaddc6b3ddddc4bdd5ad8ddd3d2d5dd6dddd42 0x9c734610a8210ca48b3624739659c86ab32b517a1b50968297ac04c0372c731564 0xbd5dd87dddddd451dd4dd365d2d8dddd8dddb 0x1576a2b43831a92b68525a670c0b387964b132853108720819479a4652a547361 0x4ccddddd7ddddcaccccc76ccc4cc6d9dbdd4d 0x3a7401c9b8240c29875b28c3165958b1346a5237438a9176b72c50279aca531460 0xd0566dcd1ddd65dcdd0d161446addddcdbdda 0x9a0b46c5382b10a4862328139059c857b62a617503859672b71c54107a92aca064 0x3ddd3b7dd16cd4dd7a457bdb1ddddd1cdddd3 0x1a4896c5732b0ca4862723106959c351ba2ab015b3804672719c549071ab3cc468 0x7ddd7d7d2d0cdd6ddd356d8b0ddd6d60bd9d6 0x5a7649c0182b0c648723281306c9c81ab62b517a035a987627ac1492bacb935360 0xbddd3d31dd3dd4d7dd41adbddddd14dd89add 0x3476a90cb82b0c5489a12813c659c8b4532b517a73809b46a12c52941a7b53c460 0x5a5d167daa9ddad7d60d06d5124ddaddd62dd 0x1a745c9b362b0c9486232813c459c8ba542ba576730b8a462109570251c183a46c 0x35663d3dadaddd8ddddd6dd4ddda5809b9ddd 0x347906b5a82b0ca9862468137954c85193216b7a438b957207ac540c1ac2731460 0xa2dddd7111dddcdb1ad51d195d1ddd6bdddd6 0x1a7396c0584b0c54832928136759c8b136b15a76026a437a9b2c549371cb821460 0x5ddd6d7dd9dcdd7bd540dbdd0ddda82cbdddd 0x13a546c0b82b9c648725281a74c4c8b653290176058a9b71b72c52963aca931460 0xdddd37dbd367dddd0ddd7d9d5dd0d4dddd4d5 0x1a7856c034290c645a2b25430b14c9b16a2b193a738a9b12510c87968ac26374b5 0x30dd883d7dacb59bd0d5ddbd0dddd9d44dddd 0x5a7b46c908240ca9862b28137b59c86a1321576ab3059670274c54921bc138a460 0x11d3bdcdb16c94ddddddd41ddd1d78dc1ddd1 0x6a4309c5b8291ca4872b7813504ac5b23662017573859246b01ac49217c396a410 0xd3d8d7cdd1daa09ddd58dd9d1d40dd1c5bdd3 0x17534609ac290c64852b281ac654c8b1372b671a93058b71203c54925aca836410 0xddddddddbd7ddddd96ddddd0dddd5ddd9d3dd 0x147306c9a82b08a7362429106a54c895162b017a487b963123a9c452ba0b38c460 0xdd8dddd8cddcdddd5ad3d5bcd55d6dddbdd3d 0x1a7350c9b84b0c798625209357c968b53a841b7a120a43c6a72c54937ac1836410 0xdd8dddd65dddd6dcddd0d5dd2d4d6ddd9d93d 0x47b98a13652986345711cb578a054632871529603a82412697ab9108c04c75ba3 0xdd6ddbd6d9dddccadccdddda2d34ddcddcdbb 0xca730819b42b061987239543c674c5a236ba71c2238a9676b701c49250c5031468 0xd0dddddbdd816dd1ddddd08d9d98dd4d5ddd5 0x1a7046b938290c57862b2813c754c89153215a73038a9b72b94c54067ac2531460 0xdd5dddddddddddddddaddddbdddd6dddddddd 0x3a7b4c09182b0864172c20c9765958ba4623a146b38a9716071a54928ccb533b60 0xddddddd8dddd6dcdddd1ddcddddd7dddd9ddd 0x369240b5a8cb0ca184272013c8a4c87635b6513a23059879b74c5a6012c2931496 0xddddd8dddddd5ddbdddddddddddddddddddd7 0x5a370169b8230cb976242017c859c8ba762b813a435a96720ca354901a327b146c 0xddddd7dd1ddd9ddddddddddddddd6dddddddd 0x38a9b1c07245219a78bc93a4b67bc8375180a257715432053c9b692468ab4c819a 0xdddddddddd1dd6dd0d2ddddcdddd1ddd0dd4d
theorem inkColumns (i : Fin 37) : fastCols[i.val]! = planes plans i := by
  fin_cases i
  · change fastCols[0]! = planes plans 0
    rw [planes_of_ink inkPin (by decide : 0<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[1]! = planes plans 1
    rw [planes_of_ink inkPin (by decide : 1<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[2]! = planes plans 2
    rw [planes_of_ink inkPin (by decide : 2<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[3]! = planes plans 3
    rw [planes_of_ink inkPin (by decide : 3<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[4]! = planes plans 4
    rw [planes_of_ink inkPin (by decide : 4<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[5]! = planes plans 5
    rw [planes_of_ink inkPin (by decide : 5<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[6]! = planes plans 6
    rw [planes_of_ink inkPin (by decide : 6<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[7]! = planes plans 7
    rw [planes_of_ink inkPin (by decide : 7<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[8]! = planes plans 8
    rw [planes_of_ink inkPin (by decide : 8<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[9]! = planes plans 9
    rw [planes_of_ink inkPin (by decide : 9<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[10]! = planes plans 10
    rw [planes_of_ink inkPin (by decide : 10<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[11]! = planes plans 11
    rw [planes_of_ink inkPin (by decide : 11<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[12]! = planes plans 12
    rw [planes_of_ink inkPin (by decide : 12<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[13]! = planes plans 13
    rw [planes_of_ink inkPin (by decide : 13<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[14]! = planes plans 14
    rw [planes_of_ink inkPin (by decide : 14<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[15]! = planes plans 15
    rw [planes_of_ink inkPin (by decide : 15<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[16]! = planes plans 16
    rw [planes_of_ink inkPin (by decide : 16<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[17]! = planes plans 17
    rw [planes_of_ink inkPin (by decide : 17<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[18]! = planes plans 18
    rw [planes_of_ink inkPin (by decide : 18<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[19]! = planes plans 19
    rw [planes_of_ink inkPin (by decide : 19<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[20]! = planes plans 20
    rw [planes_of_ink inkPin (by decide : 20<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[21]! = planes plans 21
    rw [planes_of_ink inkPin (by decide : 21<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[22]! = planes plans 22
    rw [planes_of_ink inkPin (by decide : 22<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[23]! = planes plans 23
    rw [planes_of_ink inkPin (by decide : 23<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[24]! = planes plans 24
    rw [planes_of_ink inkPin (by decide : 24<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[25]! = planes plans 25
    rw [planes_of_ink inkPin (by decide : 25<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[26]! = planes plans 26
    rw [planes_of_ink inkPin (by decide : 26<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[27]! = planes plans 27
    rw [planes_of_ink inkPin (by decide : 27<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[28]! = planes plans 28
    rw [planes_of_ink inkPin (by decide : 28<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[29]! = planes plans 29
    rw [planes_of_ink inkPin (by decide : 29<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[30]! = planes plans 30
    rw [planes_of_ink inkPin (by decide : 30<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[31]! = planes plans 31
    rw [planes_of_ink inkPin (by decide : 31<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[32]! = planes plans 32
    rw [planes_of_ink inkPin (by decide : 32<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[33]! = planes plans 33
    rw [planes_of_ink inkPin (by decide : 33<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[34]! = planes plans 34
    rw [planes_of_ink inkPin (by decide : 34<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[35]! = planes plans 35
    rw [planes_of_ink inkPin (by decide : 35<37)]
    exact inkPlanes_of_quick (by decide +kernel)
  · change fastCols[36]! = planes plans 36
    rw [planes_of_ink inkPin (by decide : 36<37)]
    exact inkPlanes_of_quick (by decide +kernel)
theorem exactRows (i : Fin xs.size) : checkRow xs plans matrix i=true := by
  change Fin 37 at i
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
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨34,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨35,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
  · exact row_of_planes (xs:=xs) (ps:=plans) (cols:=fastCols) (m:=matrix) inkColumns (⟨36,by decide⟩ : Fin xs.size) (fastRow_of_quick (by decide +kernel))
theorem laneRows (i : Fin xs.size) : checkedRow xs.size 7 matrix strips i=true := by
  change Fin 37 at i
  fin_cases i
  all_goals exact checkedRow_of_quick (by decide +kernel)
def ops : List Action := [⟨3582863420437008,#[0, 3, 1, 2, 4, 7, 5, 6, 8, 11, 9, 10, 12, 15, 13, 14, 16, 19, 17, 18, 20, 23, 21, 22, 24, 27, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
⟨3582863702569488,#[1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 17, 16, 18, 19, 21, 20, 22, 23, 25, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩]
theorem ops_ok : ops.all (checked core xs)=true := by decide +kernel
theorem doneAll (i : Fin xs.size) : Done xs.size 7 6 matrix strips ops i := by
  change Fin 37 at i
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
  · exact skipped (by decide +kernel)
  · exact skipped (by decide +kernel)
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
open EFL13RankSixCatalogue TenPivot
theorem colour : Restricted.Colour core xs := Restricted.solve_domain xs plans matrix strips 7 6 ops valid_plans exactRows laneRows ops_ok (by decide) doneAll
theorem physical : Sol 4 (insert (line 1288) (decoded [7, 769, 1538, 3073, 6146])) (decoded [2060, 2068, 2084, 2116, 2180, 2308, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248]) := by
  rw [← show decoded xs.toList=decoded [2060, 2068, 2084, 2116, 2180, 2308, 2320, 2336, 2368, 2432, 2564, 2568, 2576, 2592, 2624, 2688, 4108, 4116, 4132, 4164, 4228, 4356, 4368, 4384, 4416, 4480, 4612, 4616, 4624, 4640, 4672, 4736, 5124, 5136, 5152, 5184, 5248] from decoded_of_quick (by decide +kernel),
      show insert (line 1288) (decoded [7, 769, 1538, 3073, 6146])=decoded core from insert_of_quick (by decide +kernel)]
  exact Restricted.pivot colour
end EFL13M33Three.TenCompact05P1288
