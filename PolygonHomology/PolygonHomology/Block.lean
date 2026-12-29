import Std

/-! Exact finite part of the dodecagon proof. Bits 3*s+i encode label i at
site s. Pure kernel computation; compilation does not rely on native code. -/
namespace Polygon.Block
def triCycles : List (List Nat) :=
  [[0,4,8,1,6,5], [0,4,8,3,2,7], [5,6,1,3,2,7]]

def rhCycles : List (List Nat) :=
  [[0,4,11,6,1,8,9,7,2,3,10,5], [0,5,10,6,11,4,9,8,1,3,2,7]]

def perimeter (rh : Bool) := if rh then 4095 else 511
def site (m s : Nat) := (m >>> (3*s)) &&& 7
def bit (m i : Nat) := (m >>> i) &&& 1
def pop3 (x : Nat) := (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1)
def size (m : Nat) := pop3 (site m 0) + pop3 (site m 1) + pop3 (site m 2) + pop3 (site m 3)
def part (a : Nat) : Nat := if a == 0 || a == 7 then 0 else 1
def splits (m : Nat) :=
  part (site m 0) + part (site m 1) + part (site m 2) + part (site m 3)

/-- The target label must be special iff the source label is not.
p = 1,2,4 is the one-hot encoding of the special label. -/
def send (x p : Nat) :=
  (if (x &&& p) == 0 then 0 else 7-p) ||| (if (x &&& (7-p)) == 0 then 0 else p)

def neighbors (rh : Bool) (m : Nat) :=
  let a := site m 0
  let b := site m 1
  let c := site m 2
  let d := site m 3
  (send b 1 ||| send c 2) + 8 * (send a 1 ||| send c 4 ||| send d 2) +
  64 * (send a 2 ||| send b 4 ||| send d 1) +
  (if rh then 512 * (send b 2 ||| send c 1) else 0)

def along (m first : Nat) : Nat → List Nat → Nat
  | a, [] => bit m a ^^^ bit m first
  | a, b :: rest => (bit m a ^^^ bit m b) + along m first b rest

def cutCycle (m : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => along m a a rest

def cut (rh : Bool) (m : Nat) :=
  if rh then cutCycle m [0,4,11,6,1,8,9,7,2,3,10,5] +
    cutCycle m [0,5,10,6,11,4,9,8,1,3,2,7]
  else cutCycle m [0,4,8,1,6,5] + cutCycle m [0,4,8,3,2,7] +
    cutCycle m [5,6,1,3,2,7]

def ok (rh : Bool) (m : Nat) : Bool :=
  let n := neighbors rh m
  let s := size m
  let w := cut rh m
  let t := splits m
  ((m &&& n) != 0 || ((s ≤ size n) && (s != size n || m == 0 ||
    (rh && m == 3591 && n == 504)))) &&
  (m == 0 || m == perimeter rh ||
  ((4 ≤ w) && w % 2 == 0 && (t != 0 || (12 ≤ w)) &&
    (t != 1 || w != 4 || s == 1 || size (perimeter rh) == s+1)))

def check (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => f a
  | n+1 => check f a n && check f (a+2^n) n

theorem check_sound {f : Nat → Bool} {a n : Nat} (h : check f a n = true)
    (i : Nat) (ha : a ≤ i) (hb : i < a + 2^n) : f i = true := by
  induction n generalizing a with
  | zero =>
    have he : i = a := by simp only [Nat.pow_zero] at hb; omega
    rw [he]; exact h
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hb
    by_cases h' : i < a + 2^n
    · exact ih h.1 ha h'
    · exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem all_tri : check (ok false) 0 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem all_rh : check (ok true) 0 12 = true := by decide +kernel

theorem finite_check (rh : Bool) (m : Nat) (hm : m ≤ perimeter rh) : ok rh m = true := by
  cases rh
  · apply check_sound all_tri m (Nat.zero_le _)
    simp [perimeter] at hm; omega
  · apply check_sound all_rh m (Nat.zero_le _)
    simp [perimeter] at hm; omega

end Polygon.Block
