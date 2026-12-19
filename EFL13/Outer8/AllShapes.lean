module
public import EFL13.Outer8.KeyOrbit
@[expose] public section
namespace EFLOuter8
open Finset EFLMask
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def allSpaces : List (Nat × List Nat) := [
(10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]),
(11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]),
(12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48]),
(13,[7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160]),
(14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80]),
(15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192]),
(16,[7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160]),
(17,[7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192]),
(18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136]),
(19,[7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),
(20,[7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160]),
(21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48]),
(22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160]),
(23,[7, 25, 42, 116, 33, 65, 129, 18, 66, 130, 12, 132, 72, 136, 144, 160, 192]),
(24,[7, 25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160]),
(25,[7, 25, 42, 212, 33, 65, 129, 18, 66, 130, 12, 36, 72, 136, 48, 96, 160]),
(26,[7, 25, 97, 170, 129, 18, 66, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192]),
(27,[7, 25, 98, 172, 33, 65, 129, 10, 18, 130, 20, 68, 72, 48, 80, 144, 192]),
(28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192]),
(29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136]),
(30,[7, 25, 106, 33, 65, 129, 18, 130, 12, 20, 36, 68, 132, 136, 48, 80, 144, 160, 192]),
(31,[7, 25, 225, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),
(32,[7, 25, 226, 33, 65, 129, 10, 18, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),
(33,[7, 56, 201, 17, 33, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 80, 144, 96, 160]),
(34,[7, 57, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192]),
(35,[7, 120, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 136, 144, 160, 192]),
(36,[15, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]),
(37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136]),
(38,[7, 25, 42, 52, 76, 82, 97, 129, 130, 132, 136, 144, 160, 192]),
(39,[7, 25, 42, 52, 76, 82, 161, 65, 130, 132, 136, 144, 96, 192]),
(40,[7, 25, 42, 52, 76, 146, 193, 33, 66, 132, 136, 80, 96, 160]),
(41,[7, 25, 42, 76, 112, 146, 164, 33, 65, 129, 66, 20, 136, 192]),
(42,[7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192]),
(43,[7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192]),
(44,[7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160]),
(45,[7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192]),
(46,[7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80]),
(47,[7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96]),
(48,[7, 25, 42, 52, 76, 33, 65, 129, 18, 66, 130, 132, 136, 80, 144, 96, 160, 192]),
(49,[7, 25, 42, 52, 193, 33, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160]),
(50,[7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192]),
(51,[7, 25, 42, 76, 146, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80, 96, 160, 192]),
(52,[7, 25, 42, 76, 176, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 80, 96, 192]),
(53,[7, 25, 42, 84, 164, 33, 65, 129, 18, 66, 130, 12, 72, 136, 48, 144, 96, 192]),
(54,[7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),
(55,[7, 25, 42, 52, 33, 65, 129, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160, 192]),
(56,[7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192]),
(57,[7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192]),
(58,[7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160]),
(59,[7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160]),
(60,[7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192]),
(61,[7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192]),
(62,[7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]),
(63,[7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]),
(64,[7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),
(65,[7, 25, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 96, 160, 192]),
(66,[7, 56, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192]),
(67,[7, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]),
(68,[3, 5, 9, 17, 33, 65, 129, 6, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192])]
theorem all_bound : ∀ n ∈ allSpaces, ∀ m ∈ n.2, m < 256 := by decide +kernel
theorem all_size : ∀ n ∈ allSpaces, ∀ m ∈ n.2, 2 ≤ (decode 8 m).card ∧ (decode 8 m).card ≤ 4 := by decide +kernel
theorem all_count : allSpaces.length=59 ∧ (allSpaces.map Prod.fst).Nodup := by decide +kernel
def represented (r : List Nat) := ∃ n ∈ allSpaces, fill (sys r) = sys n.2
private theorem rep10 : represented [7, 25, 42, 52, 76, 82, 225] := ⟨(10,[7, 25, 42, 52, 76, 82, 225, 130, 132, 136, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep11 : represented [7, 25, 42, 52, 76, 146, 225] := ⟨(11,[7, 25, 42, 52, 76, 146, 225, 66, 132, 136, 80]),by decide +kernel,by decide +kernel⟩
private theorem rep12 : represented [7, 25, 97, 170, 212] := ⟨(12,[7, 25, 97, 170, 212, 129, 18, 66, 12, 36, 72, 48]),by decide +kernel,by decide +kernel⟩
private theorem rep13 : represented [7, 25, 42, 52, 76, 210] := ⟨(13,[7, 25, 42, 52, 76, 210, 33, 65, 129, 132, 136, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep14 : represented [7, 25, 42, 76, 146, 225] := ⟨(14,[7, 25, 42, 76, 146, 225, 66, 20, 36, 132, 136, 48, 80]),by decide +kernel,by decide +kernel⟩
private theorem rep15 : represented [7, 25, 106, 180] := ⟨(15,[7, 25, 106, 180, 33, 65, 129, 18, 130, 12, 68, 136, 80, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep16 : represented [7, 25, 42, 52, 204] := ⟨(16,[7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep17 : represented [7, 25, 42, 76, 180] := ⟨(17,[7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep18 : represented [7, 25, 42, 76, 240] := ⟨(18,[7, 25, 42, 76, 240, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136]),by decide +kernel,by decide +kernel⟩
private theorem rep19 : represented [7, 25, 42, 84, 225] := ⟨(19,[7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep20 : represented [7, 25, 42, 116, 193] := ⟨(20,[7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep21 : represented [7, 25, 98, 168, 212] := ⟨(21,[7, 25, 98, 168, 212, 33, 65, 129, 10, 18, 130, 12, 36, 72, 48]),by decide +kernel,by decide +kernel⟩
private theorem rep22 : represented [7, 57, 202] := ⟨(22,[7, 57, 202, 65, 129, 18, 34, 12, 20, 36, 68, 132, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep23 : represented [7, 25, 42, 116] := ⟨(23,[7, 25, 42, 116, 33, 65, 129, 18, 66, 130, 12, 132, 72, 136, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep24 : represented [7, 25, 42, 204] := ⟨(24,[7, 25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep25 : represented [7, 25, 42, 212] := ⟨(25,[7, 25, 42, 212, 33, 65, 129, 18, 66, 130, 12, 36, 72, 136, 48, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep26 : represented [7, 25, 97, 170] := ⟨(26,[7, 25, 97, 170, 129, 18, 66, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep27 : represented [7, 25, 98, 172] := ⟨(27,[7, 25, 98, 172, 33, 65, 129, 10, 18, 130, 20, 68, 72, 48, 80, 144, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep28 : represented [15, 113] := ⟨(28,[15, 113, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep29 : represented [15, 240] := ⟨(29,[15, 240, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136]),by decide +kernel,by decide +kernel⟩
private theorem rep30 : represented [7, 25, 106] := ⟨(30,[7, 25, 106, 33, 65, 129, 18, 130, 12, 20, 36, 68, 132, 136, 48, 80, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep31 : represented [7, 25, 225] := ⟨(31,[7, 25, 225, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep32 : represented [7, 25, 226] := ⟨(32,[7, 25, 226, 33, 65, 129, 10, 18, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep33 : represented [7, 56, 201] := ⟨(33,[7, 56, 201, 17, 33, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep34 : represented [7, 57] := ⟨(34,[7, 57, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep35 : represented [7, 120] := ⟨(35,[7, 120, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 136, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep36 : represented [15] := ⟨(36,[15, 17, 33, 65, 129, 18, 34, 66, 130, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep37 : represented [7, 25, 42, 76, 112, 146, 164, 193] := ⟨(37,[7, 25, 42, 76, 112, 146, 164, 193, 33, 66, 20, 136]),by decide +kernel,by decide +kernel⟩
private theorem rep38 : represented [7, 25, 42, 52, 76, 82, 97] := ⟨(38,[7, 25, 42, 52, 76, 82, 97, 129, 130, 132, 136, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep39 : represented [7, 25, 42, 52, 76, 82, 161] := ⟨(39,[7, 25, 42, 52, 76, 82, 161, 65, 130, 132, 136, 144, 96, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep40 : represented [7, 25, 42, 52, 76, 146, 193] := ⟨(40,[7, 25, 42, 52, 76, 146, 193, 33, 66, 132, 136, 80, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep41 : represented [7, 25, 42, 76, 112, 146, 164] := ⟨(41,[7, 25, 42, 76, 112, 146, 164, 33, 65, 129, 66, 20, 136, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep42 : represented [7, 25, 42, 52, 76, 82] := ⟨(42,[7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep43 : represented [7, 25, 42, 52, 76, 146] := ⟨(43,[7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep44 : represented [7, 25, 42, 52, 76, 193] := ⟨(44,[7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep45 : represented [7, 25, 42, 76, 112, 146] := ⟨(45,[7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep46 : represented [7, 25, 42, 76, 146, 224] := ⟨(46,[7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80]),by decide +kernel,by decide +kernel⟩
private theorem rep47 : represented [7, 25, 42, 84, 164, 200] := ⟨(47,[7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96]),by decide +kernel,by decide +kernel⟩
private theorem rep48 : represented [7, 25, 42, 52, 76] := ⟨(48,[7, 25, 42, 52, 76, 33, 65, 129, 18, 66, 130, 132, 136, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep49 : represented [7, 25, 42, 52, 193] := ⟨(49,[7, 25, 42, 52, 193, 33, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep50 : represented [7, 25, 42, 76, 112] := ⟨(50,[7, 25, 42, 76, 112, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep51 : represented [7, 25, 42, 76, 146] := ⟨(51,[7, 25, 42, 76, 146, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep52 : represented [7, 25, 42, 76, 176] := ⟨(52,[7, 25, 42, 76, 176, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 80, 96, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep53 : represented [7, 25, 42, 84, 164] := ⟨(53,[7, 25, 42, 84, 164, 33, 65, 129, 18, 66, 130, 12, 72, 136, 48, 144, 96, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep54 : represented [7, 25, 42, 84, 224] := ⟨(54,[7, 25, 42, 84, 224, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep55 : represented [7, 25, 42, 52] := ⟨(55,[7, 25, 42, 52, 33, 65, 129, 18, 66, 130, 12, 68, 132, 72, 136, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep56 : represented [7, 25, 42, 76] := ⟨(56,[7, 25, 42, 76, 33, 65, 129, 18, 66, 130, 20, 36, 132, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep57 : represented [7, 25, 42, 84] := ⟨(57,[7, 25, 42, 84, 33, 65, 129, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep58 : represented [7, 25, 42, 193] := ⟨(58,[7, 25, 42, 193, 33, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep59 : represented [7, 25, 42, 196] := ⟨(59,[7, 25, 42, 196, 33, 65, 129, 18, 66, 130, 12, 20, 36, 72, 136, 48, 80, 144, 96, 160]),by decide +kernel,by decide +kernel⟩
private theorem rep60 : represented [7, 25, 98, 168] := ⟨(60,[7, 25, 98, 168, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep61 : represented [7, 25, 42] := ⟨(61,[7, 25, 42, 33, 65, 129, 18, 66, 130, 12, 20, 36, 68, 132, 72, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep62 : represented [7, 25, 97] := ⟨(62,[7, 25, 97, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep63 : represented [7, 25, 98] := ⟨(63,[7, 25, 98, 33, 65, 129, 10, 18, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep64 : represented [7, 25, 224] := ⟨(64,[7, 25, 224, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144]),by decide +kernel,by decide +kernel⟩
private theorem rep65 : represented [7, 25] := ⟨(65,[7, 25, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 40, 72, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep66 : represented [7, 56] := ⟨(66,[7, 56, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 72, 136, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep67 : represented [7] := ⟨(67,[7, 9, 17, 33, 65, 129, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
private theorem rep68 : represented [] := ⟨(68,[3, 5, 9, 17, 33, 65, 129, 6, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]),by decide +kernel,by decide +kernel⟩
theorem all_named : ∀ r ∈ atlas, represented r := by
  simp only [atlas,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true]
  exact ⟨rep10,rep11,rep12,rep13,rep14,rep15,rep16,rep17,rep18,rep19,rep20,rep21,rep22,rep23,rep24,rep25,rep26,rep27,rep28,rep29,rep30,rep31,rep32,rep33,rep34,rep35,rep36,rep37,rep38,rep39,rep40,rep41,rep42,rep43,rep44,rep45,rep46,rep47,rep48,rep49,rep50,rep51,rep52,rep53,rep54,rep55,rep56,rep57,rep58,rep59,rep60,rep61,rep62,rep63,rep64,rep65,rep66,rep67,rep68,True.intro⟩
theorem all_geometric {F : Finset LL.Line} {L : LL.Line} (g : LL.Space F) (five : L.card = 5)
    (cap : ∀ M ∈ F, M ≠ L → M.card ≤ 4) :
    ∃ (j : Pt ↪ LL.P), (∀ x, j x ∉ L) ∧ ∃ (p : Equiv.Perm Pt), ∃ n ∈ allSpaces,
      move p (projected j F) = sys n.2 := by
  obtain ⟨j,out⟩ := outer_labels five
  let V := projected j F
  have space : Space V := projected_space g cap j out
  obtain ⟨p,r,mem,canon⟩ := atlas_complete (bulk V) (packed space)
  obtain ⟨n,hs,test⟩ := all_named r mem
  refine ⟨j,out,p,n,hs,?_⟩
  calc
    move p V = move p (fill (bulk V)) := congrArg (move p) (recover space)
    _ = fill (sys r) := (fill_move p _).trans (congrArg fill canon)
    _ = sys n.2 := test
end EFLOuter8
