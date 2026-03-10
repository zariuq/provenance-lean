import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.String.Basic
import Mathlib.Tactic

import Provenance.Util.ValueType

instance : Zero String where
  zero := Nat.repr 0

/-- Parse a decimal digit character, defaulting to `0` outside `'0'`-`'9'`. -/
def digitNat (c : Char) : Nat :=
  if c = '0' then 0 else
  if c = '1' then 1 else
  if c = '2' then 2 else
  if c = '3' then 3 else
  if c = '4' then 4 else
  if c = '5' then 5 else
  if c = '6' then 6 else
  if c = '7' then 7 else
  if c = '8' then 8 else
  if c = '9' then 9 else
  0

/-- Parse a decimal string by left-folding its digit characters. -/
def parseDigits (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + digitNat c) 0

lemma digitNat_digitChar (d : Nat) (h : d < 10) : digitNat (Nat.digitChar d) = d := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [digitNat, Nat.digitChar]

lemma parseDigits_append_singleton (ds : List Char) (d : Nat) :
    parseDigits (ds ++ [Nat.digitChar d]) = parseDigits ds * 10 + digitNat (Nat.digitChar d) := by
  simp [parseDigits, List.foldl_append]

lemma toDigitsCore_append (fuel n : Nat) (ds : List Char) :
    Nat.toDigitsCore 10 fuel n ds = Nat.toDigitsCore 10 fuel n [] ++ ds := by
  induction fuel generalizing n ds with
  | zero =>
      simp [Nat.toDigitsCore]
  | succ fuel ih =>
      simp [Nat.toDigitsCore]
      split
      · simp
      · calc
          Nat.toDigitsCore 10 fuel (n / 10) (Nat.digitChar (n % 10) :: ds)
              = Nat.toDigitsCore 10 fuel (n / 10) [] ++ (Nat.digitChar (n % 10) :: ds) := by
                  exact ih (n / 10) (Nat.digitChar (n % 10) :: ds)
          _ = Nat.toDigitsCore 10 fuel (n / 10) [] ++ [Nat.digitChar (n % 10)] ++ ds := by
                  simp [List.append_assoc]
          _ = Nat.toDigitsCore 10 fuel (n / 10) [Nat.digitChar (n % 10)] ++ ds := by
                  rw [ih (n / 10) [Nat.digitChar (n % 10)]]

lemma parseDigits_toDigitsCore (fuel n : Nat) (hfuel : n < fuel) :
    parseDigits (Nat.toDigitsCore 10 fuel n []) = n := by
  induction fuel generalizing n with
  | zero =>
      omega
  | succ fuel ih =>
      by_cases hlt : n < 10
      · simp [Nat.toDigitsCore, Nat.div_eq_zero_iff_lt (show 0 < 10 by decide), hlt,
          parseDigits, digitNat_digitChar, Nat.mod_eq_of_lt hlt]
      · have hrec : n / 10 < fuel := by
          have hdivlt : n / 10 < n := by
            refine Nat.div_lt_self ?_ (by decide : 1 < 10)
            omega
          omega
        simp [Nat.toDigitsCore, Nat.div_eq_zero_iff_lt (show 0 < 10 by decide), hlt]
        rw [toDigitsCore_append fuel (n / 10) [Nat.digitChar (n % 10)],
          parseDigits_append_singleton, ih _ hrec]
        rw [digitNat_digitChar _ (Nat.mod_lt _ (by decide : 0 < 10))]
        simpa [Nat.mul_comm] using (Nat.div_add_mod n 10)

lemma parseDigits_toDigits (n : Nat) : parseDigits (Nat.toDigits 10 n) = n := by
  simpa [Nat.toDigits] using parseDigits_toDigitsCore (n + 1) n (Nat.lt_succ_self n)

def natStringValue (s : String) : Nat :=
  parseDigits s.toList

lemma natStringValue_repr (n : Nat) : natStringValue (Nat.repr n) = n := by
  simpa [natStringValue, Nat.repr] using parseDigits_toDigits n

def stringNatAdd (s t : String) : String :=
  Nat.repr (natStringValue s + natStringValue t)

def stringNatSub (s t : String) : String :=
  Nat.repr (natStringValue s - natStringValue t)

def stringNatMul (s t : String) : String :=
  Nat.repr (natStringValue s * natStringValue t)

instance: Add String where
  add := stringNatAdd

instance: Sub String where
  sub := stringNatSub

instance: Mul String where
  mul := stringNatMul

instance: ValueType String where
  add_comm := by
    intro a b
    change stringNatAdd a b = stringNatAdd b a
    simp [stringNatAdd, Nat.add_comm]

  add_assoc := by
    intro a b c
    change stringNatAdd (stringNatAdd a b) c = stringNatAdd a (stringNatAdd b c)
    simp [stringNatAdd, natStringValue_repr, Nat.add_assoc]
