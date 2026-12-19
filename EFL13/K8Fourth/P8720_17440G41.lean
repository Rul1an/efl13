module
public import EFL13.Rank5Local.K8Finish
public import EFL13.K8Addresses.Q115
public import EFL13.K8Addresses.Q117
public import EFL13.K8Addresses.Q118
public import EFL13.K8Addresses.Q119
public import EFL13.Rank5Local.K8FourthQuick
@[expose] public section
namespace EFLK8Fourth.P8720_17440
open EFLK8Address EFLK8Rows EFLK8Rows.Matchings EFLMask
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
namespace N138412290
def shard : Nat → Shard
  | 115 => Q115.shard
  | 117 => Q117.shard
  | 118 => Q118.shard
  | _ => Q119.shard
def find (i : Nat) := (shard (i/512)).code (i%512)
theorem target (i : Nat) : EFL13Completion.Colorable (EFLK8Packing.family (unpack (find i))) := (shard _).valid _
def b0 : List Nat := [896167532369720413451014750599, 1118756579413357405698105561351, 1118756579413357405698109820167, 896167532369720413451922851236, 881072091815224160695656038820, 896167532369720413452153538948, 896167532369720413452792185220, 1118756579413357405698116114692, 1118756579413357405698107757828, 881072091815224160695112974755, 1118756579413357405698111881603, 1118756579413357405698112972035, 1118756579413357405698106712323, 1118756579413357405698104513089, 1118756579413357405698108771905, 1118756579413357405698115031585, 1118756579413357405698110901793, 1118756579413357405698117097985, 1118756579413357405698113984001]
theorem vb0 : b0.all (readsInv 14661 15718 941346 find) = true := EFLK8Fourth.Quick.all_quick (by decide +kernel)
def keys : List Nat := b0.map key
theorem cover : allowed (8720 ||| 17440 ||| 138412290) 4 = keys := by rw [keys, EFLK8Fourth.Quick.key_eq]; exact EFLK8Fourth.Quick.cover_quick (by decide +kernel)
theorem complete : Complete 8720 17440 138412290 := by
  apply closeCodes (r := 8720) (s := 17440) (t := 138412290) (minimum := 4) (keys := keys) (a := 14661) (b := 15718) (c := 941346) (by decide +kernel) cover (by decide +kernel)
  intro n hn ok
  exact blockInv (zs := b0) (a := 14661) (b := 15718) (c := 941346) (find := find) vb0 target n hn ok
end N138412290
end EFLK8Fourth.P8720_17440
