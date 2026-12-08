import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential

/- Word enumeration and evaluation adapted from the Apache-2.0 trureturing module
   RefinedBMVWords at 5946c2135a8058501e3e5253290a7f766ae1443c. -/

abbrev RefinedBMV53.Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- Enumerate the words with the given numbers of first and second letters. -/
def RefinedBMV53.words : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, b + 1 => (words 0 b).map (false :: ·)
  | a + 1, 0 => (words a 0).map (true :: ·)
  | a + 1, b + 1 =>
    (words a (b + 1)).map (true :: ·) ++
      (words (a + 1) b).map (false :: ·)

/-- Evaluate the word in its written order, with `true` denoting the first factor. -/
def RefinedBMV53.evalWord (A B : RefinedBMV53.Mat) : List Bool → RefinedBMV53.Mat
  | [] => 1
  | true :: w => A * evalWord A B w
  | false :: w => B * evalWord A B w

/-- The average trace over the words with five first and three second factors. -/
noncomputable def RefinedBMV53.meanTrace (A B : RefinedBMV53.Mat) : ℂ :=
  ((words 5 3).map (fun w ↦ Matrix.trace (evalWord A B w))).sum / 56

/-- Hägele's refined Bessis–Moussa–Villani lower bound for five and three factors in dimension three. -/
def wishpool_target_prop : Prop :=
  ∀ H K : RefinedBMV53.Mat, H.IsHermitian → K.IsHermitian →
    (Matrix.trace (NormedSpace.exp ((5 : ℝ) • H + (3 : ℝ) • K))).re ≤
      (RefinedBMV53.meanTrace (NormedSpace.exp H) (NormedSpace.exp K)).re
