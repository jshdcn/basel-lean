import Mathlib

open Polynomial

namespace Basel.Trig

noncomputable def Q2 (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (((-1 : ℝ) ^ j) * (((2 * n + 1).choose (2 * j + 1) : ℕ) : ℝ)) * X ^ (n - j)

lemma I_pow_even (j : ℕ) : (Complex.I : ℂ) ^ (2 * j) = ((↑((-1 : ℝ) ^ j)) : ℂ) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ih, pow_two, Complex.I_mul_I, pow_succ]
    push_cast
    try ring

lemma I_pow_odd (j : ℕ) :
    (Complex.I : ℂ) ^ (2 * j + 1) = ((↑((-1 : ℝ) ^ j)) : ℂ) * Complex.I := by
  rw [pow_succ, I_pow_even]

lemma sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), f k
      = (∑ j ∈ Finset.range N, f (2 * j)) + ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hL : ∑ k ∈ Finset.range (2 * (N + 1)), f k
        = ((∑ k ∈ Finset.range (2 * N), f k) + f (2 * N)) + f (2 * N + 1) := by
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hL, ih, Finset.sum_range_succ (fun j => f (2 * j)),
      Finset.sum_range_succ (fun j => f (2 * j + 1))]
    ring

lemma im_pow_add_I (t : ℝ) (n : ℕ) :
    ((((t : ℂ) + Complex.I) ^ (2 * n + 1))).im
      = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (((2 * n + 1).choose (2 * j + 1) : ℕ) : ℝ) * t ^ (2 * n - 2 * j) := by
  have hbase : ((t : ℂ) + Complex.I) = (Complex.I * (1 : ℂ)) + (t : ℂ) := by ring
  rw [hbase, add_pow, Complex.im_sum]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
  rw [sum_range_two_mul (fun m => ((Complex.I * (1 : ℂ)) ^ m * (t : ℂ) ^ (2 * n + 1 - m) *
    ↑((2 * n + 1).choose m)).im) (n + 1)]
  have heven : (∑ j ∈ Finset.range (n + 1),
      ((Complex.I * (1 : ℂ)) ^ (2 * j) * (t : ℂ) ^ (2 * n + 1 - 2 * j) *
        ↑((2 * n + 1).choose (2 * j))).im) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h1 : (Complex.I * (1 : ℂ)) ^ (2 * j) = ((↑((-1 : ℝ) ^ j)) : ℂ) := by
      rw [mul_one, I_pow_even]
    rw [h1]
    have h2 : ((↑((-1 : ℝ) ^ j)) : ℂ) * (t : ℂ) ^ (2 * n + 1 - 2 * j) *
        ↑((2 * n + 1).choose (2 * j))
        = (↑(((-1 : ℝ) ^ j) * t ^ (2 * n + 1 - 2 * j) *
            ((2 * n + 1).choose (2 * j) : ℝ)) : ℝ) := by
      push_cast
      try ring
    rw [h2]
    simp
  rw [heven, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : (Complex.I * (1 : ℂ)) ^ (2 * j + 1) = ((↑((-1 : ℝ) ^ j)) : ℂ) * Complex.I := by
    rw [mul_one, I_pow_odd]
  rw [h1]
  have hexp : 2 * n + 1 - (2 * j + 1) = 2 * n - 2 * j := by omega
  rw [hexp]
  rw [show ((↑((-1 : ℝ) ^ j)) : ℂ) * Complex.I * (t : ℂ) ^ (2 * n - 2 * j) *
      ↑((2 * n + 1).choose (2 * j + 1))
      = (↑(((-1 : ℝ) ^ j) * t ^ (2 * n - 2 * j) *
          ((2 * n + 1).choose (2 * j + 1) : ℝ))) * Complex.I by
    push_cast
    try ring]
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero]
  try ring

theorem sin_mul_eq (n : ℕ) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Real.sin (((2 * n + 1 : ℕ) : ℝ) * x)
      = Real.sin x ^ (2 * n + 1) * (Q2 n).eval (Real.cot x ^ 2) := by
  set s := Real.sin x with hs_def
  set c := Real.cos x with hc_def
  set t := Real.cot x with ht_def
  have hst : s * t = c := by
    rw [hs_def, ht_def, hc_def, Real.cot_eq_cos_div_sin]
    exact mul_div_cancel₀ (Real.cos x) hx
  have hsp : ((↑(s ^ (2 * n + 1))) : ℂ) = (s : ℂ) ^ (2 * n + 1) := by
    rw [map_pow]
  have hbase : ((c : ℂ) + (s : ℂ) * Complex.I) = (s : ℂ) * ((t : ℂ) + Complex.I) := by
    rw [← hst]
    push_cast
    try ring
  have hpow : ((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)
      = (s : ℂ) ^ (2 * n + 1) * ((t : ℂ) + Complex.I) ^ (2 * n + 1) := by
    rw [hbase, mul_pow]
  have him : (((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)).im
      = s ^ (2 * n + 1) * ((((t : ℂ) + Complex.I) ^ (2 * n + 1)).im) := by
    rw [hpow, ← hsp, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_one, mul_zero, add_zero]
  have hdM : ((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)
      = (Real.cos (((2 * n + 1 : ℕ) : ℝ) * x) : ℂ) +
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) * x) : ℂ) * Complex.I := by
    have h := Complex.cos_add_sin_mul_I_pow (2 * n + 1) (x : ℂ)
    have hc2 : ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) = (((2 * n + 1 : ℕ) : ℝ) * x : ℝ) := by
      push_cast
      try ring
    rw [hc2, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    rw [hc_def, hs_def]
    exact h
  have hsin : (((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)).im
      = Real.sin (((2 * n + 1 : ℕ) : ℝ) * x) := by
    rw [hdM, Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add]
  have hQ : (Q2 n).eval (t ^ 2)
      = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (((2 * n + 1).choose (2 * j + 1) : ℕ) : ℝ) * t ^ (2 * n - 2 * j) := by
    rw [Q2, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← pow_mul]
    have hexp : 2 * (n - j) = 2 * n - 2 * j := by omega
    rw [hexp]
  rw [← hsin, him, im_pow_add_I, hQ]

end Basel.Trig

#print axioms Basel.Trig.sin_mul_eq
