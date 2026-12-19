module
public import EFL13.M33Three.ReciprocalEarly
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.Pool
-- The complete decoded list has to pass the same equality test as a literal list.
def bundle (w v : ℕ) : ℕ → ℕ → ℕ → List Card10
  | 0,_,_ => []
  | k+1,x,y => (x % 2^w,y % 2^v) :: bundle w v k (x >>> w) (y >>> v)
def decode (w v : ℕ) (xs : List (ℕ × ℕ × ℕ)) :=
  xs.flatMap fun a => bundle w v a.1 a.2.1 a.2.2
theorem decode_eq {w v : ℕ} {xs : List (ℕ × ℕ × ℕ)} {ys : List Card10}
    (h : (ys == decode w v xs) = true) : ys = decode w v xs := eq_of_beq h
end EFL13M33Three.QuadNine.Walk10.Pool
