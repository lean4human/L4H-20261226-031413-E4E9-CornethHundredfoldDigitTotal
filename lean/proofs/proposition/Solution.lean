import Target
import Mathlib.Data.Nat.Digits.Lemmas

private lemma digitSum_ten_mul_add (q d : ℕ) (hd : d < 10) :
    (Nat.digits 10 (10 * q + d)).sum = (Nat.digits 10 q).sum + d := by
  by_cases hq : q = 0
  · subst hq
    simp only [Nat.mul_zero, Nat.zero_add, Nat.digits_zero, List.sum_nil]
    by_cases hd0 : d = 0
    · subst hd0
      simp
    · rw [Nat.digits_of_lt 10 d hd0 hd]
      simp
  · have hpos : 0 < 10 * q + d := by omega
    have hmod : (10 * q + d) % 10 = d := by omega
    have hdiv : (10 * q + d) / 10 = q := by omega
    rw [Nat.digits_def' (by omega : 2 ≤ 10) hpos, hmod, hdiv]
    simp [Nat.add_comm]

private lemma precedingDigitTotal_succ (k : ℕ) :
    precedingDigitTotal (k + 1) = precedingDigitTotal k + (Nat.digits 10 k).sum := by
  unfold precedingDigitTotal
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private lemma precedingDigitTotal_ten_mul (k : ℕ) :
    precedingDigitTotal (10 * k) = 10 * precedingDigitTotal k + 45 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h10 : 10 * (k + 1) = 10 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [h10]
    simp only [precedingDigitTotal_succ, ih]
    have d0 : (Nat.digits 10 (10 * k)).sum = (Nat.digits 10 k).sum + 0 := by
      simpa using digitSum_ten_mul_add k 0 (by omega)
    have d1 : (Nat.digits 10 (10 * k + 1)).sum = (Nat.digits 10 k).sum + 1 :=
      digitSum_ten_mul_add k 1 (by omega)
    have d2 : (Nat.digits 10 (10 * k + 1 + 1)).sum = (Nat.digits 10 k).sum + 2 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 2 (by omega)
    have d3 : (Nat.digits 10 (10 * k + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 3 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 3 (by omega)
    have d4 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 4 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 4 (by omega)
    have d5 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 5 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 5 (by omega)
    have d6 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 6 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 6 (by omega)
    have d7 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 7 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 7 (by omega)
    have d8 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 8 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 8 (by omega)
    have d9 : (Nat.digits 10 (10 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)).sum = (Nat.digits 10 k).sum + 9 := by
      simpa [Nat.add_assoc] using digitSum_ten_mul_add k 9 (by omega)
    rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9]
    omega

private lemma precedingDigitTotal_hundred_mul (k : ℕ) :
    precedingDigitTotal (100 * k) = 100 * (precedingDigitTotal k + 9 * k) := by
  have h100 : 100 * k = 10 * (10 * k) := by omega
  rw [h100, precedingDigitTotal_ten_mul, precedingDigitTotal_ten_mul]
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  rcases hk with ⟨hk1, m, hm⟩
  refine ⟨by omega, m + 9, ?_⟩
  rw [precedingDigitTotal_hundred_mul, hm]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
  have h : 100 * (9 * k) = 100 * k * 9 := by
    rw [Nat.mul_assoc, Nat.mul_comm 9 k]
  rw [h]
