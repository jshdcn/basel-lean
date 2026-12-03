import Mathlib

open Real Filter Topology
open Polynomial

namespace Basel

noncomputable def Q (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (((-1 : ℝ) ^ j) * (((2 * n + 1).choose (2 * j + 1) : ℕ) : ℝ)) * X ^ (n - j)

theorem Q_coeff (n k : ℕ) (hk : k ≤ n) :
    (Q n).coeff k
      = (-1 : ℝ) ^ (n - k) * (((2 * n + 1).choose (2 * (n - k) + 1) : ℕ) : ℝ) := by
  have hmem : n - k ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]; omega
  rw [Q, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem (n - k) hmem]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Nat.sub_sub_self hk]
    simp
  · intro j hj hjk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : k ≠ n - j := by omega
    simp [hne]

theorem Q_coeff_self (n : ℕ) : (Q n).coeff n = ((2 * n + 1 : ℕ) : ℝ) := by
  rw [Q_coeff n n le_rfl]
  simp [Nat.choose_one_right]

theorem Q_natDegree (n : ℕ) : (Q n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Q, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : N ≠ n - j := by omega
    simp [hne]
  · rw [Q_coeff_self]
    exact_mod_cast (by omega : 2 * n + 1 ≠ 0)

theorem Q_leadingCoeff (n : ℕ) : (Q n).leadingCoeff = ((2 * n + 1 : ℕ) : ℝ) := by
  change (Q n).coeff (Q n).natDegree = _
  rw [Q_natDegree, Q_coeff_self]

theorem Q_coeff_pred (n : ℕ) (hn : 1 ≤ n) :
    (Q n).coeff (n - 1) = -(((2 * n + 1).choose 3 : ℕ) : ℝ) := by
  rw [Q_coeff n (n - 1) (by omega)]
  have h1 : n - (n - 1) = 1 := by omega
  rw [h1]
  norm_num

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

theorem sin_mul_eq_sin_pow_mul_Q_eval_cot_sq (n : ℕ) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Real.sin (((2 * n + 1 : ℕ) : ℝ) * x)
      = Real.sin x ^ (2 * n + 1) * (Q n).eval (Real.cot x ^ 2) := by
  set s := Real.sin x with hs_def
  set c := Real.cos x with hc_def
  set t := Real.cot x with ht_def
  have hst : s * t = c := by
    rw [hs_def, ht_def, hc_def, Real.cot_eq_cos_div_sin]
    exact mul_div_cancel₀ (Real.cos x) hx
  have hsp : ((↑(s ^ (2 * n + 1))) : ℂ) = (s : ℂ) ^ (2 * n + 1) := by
    push_cast
    try ring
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
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hdM : ((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)
      = (Real.cos (((2 * n + 1 : ℕ) : ℝ) * x) : ℂ) +
        (Real.sin (((2 * n + 1 : ℕ) : ℝ) * x) : ℂ) * Complex.I := by
    have h := Complex.cos_add_sin_mul_I_pow (2 * n + 1) (x : ℂ)
    have hc2 : ((2 * n + 1 : ℕ) : ℂ) * (x : ℂ) = (((2 * n + 1 : ℕ) : ℝ) * x : ℝ) := by
      push_cast
      try ring
    rw [hc2] at h
    rw [hc_def, hs_def]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul] using h
  have hsin : (((c : ℂ) + (s : ℂ) * Complex.I) ^ (2 * n + 1)).im
      = Real.sin (((2 * n + 1 : ℕ) : ℝ) * x) := by
    rw [hdM, Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add]
  have hQ : (Q n).eval (t ^ 2)
      = ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * (((2 * n + 1).choose (2 * j + 1) : ℕ) : ℝ) * t ^ (2 * n - 2 * j) := by
    rw [Q, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← pow_mul]
    have hexp : 2 * (n - j) = 2 * n - 2 * j := by omega
    rw [hexp]
  rw [← hsin, him, im_pow_add_I, hQ]

noncomputable def xk (n k : ℕ) : ℝ := (k : ℝ) * Real.pi / (((2 * n + 1 : ℕ)) : ℝ)

theorem xk_mul (n k : ℕ) : (((2 * n + 1 : ℕ)) : ℝ) * xk n k = (k : ℝ) * Real.pi := by
  rw [xk]
  have h : (((2 * n + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
  field_simp

theorem xk_pos_and_lt (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < xk n k ∧ xk n k < Real.pi / 2 := by
  have hden : (0 : ℝ) < (((2 * n + 1 : ℕ)) : ℝ) := by positivity
  have hcast : (((2 * n + 1 : ℕ)) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  constructor
  · rw [xk]; positivity
  · rw [xk, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    rw [hcast]
    have hknn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]

theorem sin_xk_ne_zero (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Real.sin (xk n k) ≠ 0 := by
  obtain ⟨h0, hlt⟩ := xk_pos_and_lt n k hk1 hkn
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

theorem Q_eval_cot_sq_xk_eq_zero (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Q n).eval (Real.cot (xk n k) ^ 2) = 0 := by
  have hne := sin_xk_ne_zero n k hk1 hkn
  have hid := sin_mul_eq_sin_pow_mul_Q_eval_cot_sq n hne
  have hsin : Real.sin (((2 * n + 1 : ℕ) : ℝ) * xk n k) = 0 := by
    rw [xk_mul, Real.sin_nat_mul_pi]
  rw [hsin] at hid
  have hpow : Real.sin (xk n k) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hne
  exact (mul_eq_zero.mp hid.symm).resolve_left hpow

theorem cot_pos {x : ℝ} (h0 : 0 < x) (hp : x < Real.pi / 2) : 0 < Real.cot x := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

theorem cot_sq_xk_injective (n : ℕ) {a b : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b)
    (hbn : b ≤ n) (h : Real.cot (xk n a) ^ 2 = Real.cot (xk n b) ^ 2) : a = b := by
  have ha := xk_pos_and_lt n a ha1 han
  have hb := xk_pos_and_lt n b hb1 hbn
  have hca := cot_pos ha.1 ha.2
  have hcb := cot_pos hb.1 hb.2
  have hcab : Real.cot (xk n a) = Real.cot (xk n b) := by
    have h1 : (Real.cot (xk n a) - Real.cot (xk n b)) *
        (Real.cot (xk n a) + Real.cot (xk n b)) = 0 := by nlinarith [h]
    have h2 : 0 < Real.cot (xk n a) + Real.cot (xk n b) := by linarith
    have h3 : Real.cot (xk n a) - Real.cot (xk n b) = 0 :=
      (mul_eq_zero.mp h1).resolve_right (ne_of_gt h2)
    linarith
  have hcross : Real.cos (xk n a) * Real.sin (xk n b)
      = Real.cos (xk n b) * Real.sin (xk n a) := by
    have h1 := hcab
    simp only [Real.cot_eq_cos_div_sin] at h1
    have hsa := sin_xk_ne_zero n a ha1 han
    have hsb := sin_xk_ne_zero n b hb1 hbn
    rw [div_eq_div_iff hsa hsb] at h1
    linarith
  have hsub : Real.sin (xk n b - xk n a) = 0 := by
    rw [Real.sin_sub, mul_comm (Real.sin (xk n b)) (Real.cos (xk n a)), hcross, sub_self]
  have hlt : |xk n b - xk n a| < Real.pi / 2 := by
    rw [abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hzero : xk n b - xk n a = 0 := by
    rcases Real.sin_eq_zero_iff.mp hsub with ⟨m, hm⟩
    have habs : |((m : ℝ))| * Real.pi < Real.pi / 2 := by
      have h := hlt
      rw [← hm] at h
      rwa [abs_mul, abs_of_pos Real.pi_pos] at h
    have hm0 : m = 0 := by
      have hlt1 : |m| < 1 := by
        have : ((|m| : ℤ) : ℝ) < 1 := by push_cast; nlinarith [Real.pi_pos]
        exact_mod_cast this
      exact Int.abs_lt_one_iff.mp hlt1
    rw [hm0] at hm
    simpa using hm.symm
  have hxab : xk n a = xk n b := by linarith
  have h1 := xk_mul n a
  have h2 := xk_mul n b
  have hpi : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi := by rw [← h1, hxab, h2]
  have hab : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ (ne_of_gt Real.pi_pos) hpi
  exact_mod_cast hab

lemma choose3_product (m : ℕ) (hm : 3 ≤ m) :
    6 * ↑(m.choose 3) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  have hC1 : m.choose 1 = m := Nat.choose_one_right m
  have hC2 : m.choose 2 * 2 = m.choose 1 * (m - 1) := Nat.choose_succ_right_eq m 1
  have hC3 : m.choose 3 * 3 = m.choose 2 * (m - 2) := Nat.choose_succ_right_eq m 2
  have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
    calc 6 * m.choose 3
        = 2 * (m.choose 3 * 3) := by ring
      _ = 2 * (m.choose 2 * (m - 2)) := by rw [hC3]
      _ = (m.choose 2 * 2) * (m - 2) := by ring
      _ = m.choose 1 * (m - 1) * (m - 2) := by rw [hC2]
      _ = m * (m - 1) * (m - 2) := by rw [hC1]
  have h1 : 1 ≤ m := by omega
  have h2 : 2 ≤ m := by omega
  have hcast : (6 : ℝ) * ↑(m.choose 3) = ↑(m * (m - 1) * (m - 2)) := by
    exact_mod_cast hnat
  rw [hcast]
  push_cast
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  ring
