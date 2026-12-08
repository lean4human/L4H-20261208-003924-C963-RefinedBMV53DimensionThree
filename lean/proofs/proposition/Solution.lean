-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.Quantum.Analysis.RefinedBMVDimThree

open RefinedBMV53

private theorem words_eq (a b : ℕ) : words a b = RefinedBMV.balancedWords a b := by
  induction a, b using words.induct with
  | case1 => simp [words, RefinedBMV.balancedWords]
  | case2 b ih => simp [words, RefinedBMV.balancedWords, ih]
  | case3 a ih => simp [words, RefinedBMV.balancedWords, ih]
  | case4 a b ih₁ ih₂ => simp [words, RefinedBMV.balancedWords, ih₁, ih₂]

private theorem evalWord_eq (A B : Mat) (w : List Bool) :
    evalWord A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [evalWord, RefinedBMV.evalWord, ih]

private theorem meanTrace_eq (A B : Mat) :
    meanTrace A B = RefinedBMV.DimThree.mean 5 A B := by
  have count : (RefinedBMV.balancedWords 5 3).length = 56 := by
    simp only [RefinedBMV.balancedWords, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    decide +kernel
  change ((words 5 3).map (fun w ↦ Matrix.trace (evalWord A B w))).sum / 56 =
    ((RefinedBMV.balancedWords 5 3).map (fun w ↦ Matrix.trace (RefinedBMV.evalWord A B w))).sum /
      (RefinedBMV.balancedWords 5 3).length
  simp only [words_eq, evalWord_eq, count, Nat.cast_ofNat]

open scoped ComplexOrder in
theorem wishpool_solution : wishpool_target_prop := by
  intro H K hH hK
  rw [meanTrace_eq]
  have h := RefinedBMV.DimThree.exponential_bound (p := 5) (Or.inl rfl) H K hH hK
  have hre := (Complex.le_def.mp h).1
  simpa only [Nat.cast_ofNat] using hre
