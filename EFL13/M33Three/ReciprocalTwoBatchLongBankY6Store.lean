module
public meta import RecBits
public import EFL13.M33Three.ReciprocalTwoBatchLongBankY6Load
public import EFL13.M33Three.ReciprocalTwoBatchLongDiagonal
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY6.Saved
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option exponentiation.threshold 320000
namespace EflAux0148
def da := (recBits% 16 0x1a4f6a428a35aa28ca1bea0f0a0229f549e869db89cea9c1c9b4e9a8099b298e498169748967a95ac94de94109342927491a690d8900a8f3c8e6e8da08cd28c048b368a68899a88cc87fe87308662859484c683f8832a825c818e80c07ff27f247e567d887cba7bec7b1e7a50798278b477e67718764a757c74ae73e073127244717670a86fda6f0c6e3e6d706ca26bd46b066a38696a689c67ce670066326564649663c862fa622c615e60905fc25ef45e265d585c8a5bbc5aee5a205952588457b656e8561a554c547e53b052e25214514650784faa4edc4e0e4d404c724ba44ad64a08493a486c479e46d0460245344466439842ca41fc412e40603f923ec43df63d283c5a3b8c3abe39f039223854378636b835ea351c344e338032b231e4311630482f7a2eac2dde2d102c422b742aa629d8290a283c276e26a025d2250424362368229a21cc20fe20301f621e941dc61cf81c2a1b5c1a8e19c018f218241756168815ba14ec141e1350128211b410e610180f4a0e7c0dae0ce00c120b440a7609a808da080c073e067005a204d404060338026a019c00ce0000)
def db := (recBits% 16 0x1a5c3a4f4a425a356a287a1b8a0e9a01a9f4b9e7c9dad9cde9c0f9b409a7199a298d3980497359666959794c893f9932a925b918c90bd8fee8f1f8e508d818cb28be38b148a45897688a787d88709863a856b849c83cd82fe822f816080917fc27ef37e247d557c867bb77ae87a19794a787b77ac76dd760e753f747073a172d27203713470656f966ec76df86d296c5a6b8b6abc69ed691e684f678066b165e265136444637562a661d7610860395f6a5e9b5dcc5cfd5c2e5b5f5a9059c158f258235754568555b654e754185349527a51ab50dc500d4f3e4e6f4da04cd14c024b334a64499548c647f747284659458a44bb43ec431d424e417f40b03fe13f123e433d743ca53bd63b073a383969389a37cb36fc362d355e348f33c032f13222315330842fb52ee62e172d482c792baa2adb2a0c293d286e279f26d0260125322463239422c521f6212720581f891eba1deb1d1c1c4d1b7e1aaf19e019111842177316a415d5150614371368129911ca10fb102c0f5d0e8e0dbf0cf00c210b520a8309b408e508160747067805a904da040b033c026d019e00cf0000)
def dc := (recBits% 16 0x1a692)
end EflAux0148
open EflAux0148 (da db dc)
private theorem first : Diagonal.ones 206 206 = da := by decide +kernel
private theorem second : Diagonal.ones 207 206 = db := by decide +kernel
private theorem third : 2^(207*206) = dc := by decide +kernel
def store (k : ℕ) := Diagonal.plane (Rain.bits k) 72 107 206 da db dc
theorem exactPlane (k : ℕ) :
    store k = tail 72 207 (Rain.b k) (Rain.s k) :=
  Diagonal.plane_eq (Rain.bits k) 72 107 206 (by decide) first second third
theorem stored : PairCache.Valid inp store 0 748 := fun k _ _ _ => exactPlane k
theorem correct (k : ℕ) (_h : Rain.live k = true) :
    store k = tail 72 207 (Rain.b k) (Rain.s k) := exactPlane k
end EFL13M33Three.QuadNine.OddThree.LongRows.Joint.BankY6.Saved
