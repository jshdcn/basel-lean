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
    ring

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
        = ((↑(((-1 : ℝ) ^ j) * t ^ (2 * n + 1 - 2 * j) *
            ((2 * n + 1).choose (2 * j) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      try ring
    rw [h2, Complex.ofReal_im]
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
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    add_zero]
  try ring

end Basel.Trig
