-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Proof of Target 5: Radical-Free Cancellation Proxy, Nearest-Pole Ratio, and Orthogonal Log-Projection (Lemmas 3.3, 4.1, Proposition 4.2)
-/

namespace StronglyPolyVI

open scoped BigOperators

private lemma dot_cauchy_schwarz {m : Type*} [Fintype m] (x y : m → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : m, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : m, ∑ j : m, (x i * y j - x j * y i) ^ 2 =
      2 * ((x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2) := by
    have h1 : ∀ i j : m, (x i * y j - x j * y i) ^ 2 =
        (x i * x i) * (y j * y j) + (x j * x j) * (y i * y i) - 2 * ((x i * y i) * (x j * y j)) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ i : m, ∑ j : m, (x i * x i) * (y j * y j) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      simp only [dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have s2 : ∑ i : m, ∑ j : m, (x j * x j) * (y i * y i) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      rw [Finset.sum_comm]
      exact s1
    have s3 : ∑ i : m, ∑ j : m, 2 * ((x i * y i) * (x j * y j)) = 2 * (x ⬝ᵥ y) ^ 2 := by
      simp only [dotProduct, sq]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [s1, s2, s3]
    ring
  linarith

private lemma abs_dot_le_sqrt_mul_sqrt {m : Type*} [Fintype m] (x y : m → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hsq : |x ⬝ᵥ y| ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact dot_cauchy_schwarz x y
  have hnn : 0 ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (x ⬝ᵥ y), hnn]

private lemma sqrt_dot_add_le {m : Type*} [Fintype m] (x y : m → ℝ) :
    Real.sqrt ((x + y) ⬝ᵥ (x + y)) ≤ Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hxy : 0 ≤ (x + y) ⬝ᵥ (x + y) := Finset.sum_nonneg fun i _ => mul_self_nonneg ((x + y) i)
  have hcs := abs_dot_le_sqrt_mul_sqrt x y
  have hle : (x + y) ⬝ᵥ (x + y) ≤ (Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
    have hexp : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x]
      ring
    rw [hexp]
    have hsq : (Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y)) ^ 2 =
        x ⬝ᵥ x + 2 * (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) + y ⬝ᵥ y := by
      ring_nf
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
    rw [hsq]
    linarith [le_abs_self (x ⬝ᵥ y)]
  have hnonneg : 0 ≤ Real.sqrt (x ⬝ᵥ x) + Real.sqrt (y ⬝ᵥ y) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hnonneg, hle⟩

private lemma abs_apply_le_sqrt_dot {m : Type*} [Fintype m] (x : m → ℝ) (i : m) :
    |x i| ≤ Real.sqrt (x ⬝ᵥ x) := by
  have hle : (x i) ^ 2 ≤ x ⬝ᵥ x := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

private lemma geom_sum_tail_bound (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ (i + 1) < r / (1 - r) := by
  have h1 : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
  rw [h1, geom_sum_eq hr1.ne]
  have hnum : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have hne : 1 - r ≠ 0 := by linarith
    have hne' : r - 1 ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hnum]
  have hpow : 0 < r ^ N := pow_pos hr N
  have hlt : (1 - r ^ N) / (1 - r) < 1 / (1 - r) :=
    div_lt_div_of_pos_right (by linarith) (by linarith)
  have hmul := mul_lt_mul_of_pos_left hlt hr
  calc r * ((1 - r ^ N) / (1 - r)) < r * (1 / (1 - r)) := hmul
    _ = r / (1 - r) := by ring

public theorem t05_radical_free_proxy_and_orthogonal_log_projection
    {m : Type*} [Fintype m] :
    (∀ (D : ℕ) (a ρ B δ : ℝ),
      1 ≤ D → 0 < a → 0 < ρ → ρ ≠ a → B ≠ 0 → 0 < δ → δ < 1 →
      1 - δ < ρ / a → ρ / a < (1 - δ)⁻¹ →
      let Z := |B| * (|ρ ^ D - a ^ D| / ((D : ℝ) * a ^ (D - 1)))
      0 < Z ∧
      (1 - δ) ^ (D - 1) ≤ Z / (|B| * |ρ - a|) ∧
      Z / (|B| * |ρ - a|) ≤ ((1 - δ) ^ (D - 1))⁻¹ ∧
      |Real.logb 2 Z - Real.logb 2 (|B| * |ρ - a|)| ≤ -(D : ℝ) * Real.logb 2 (1 - δ) ∧
      (∀ p : ℕ, δ = (2 : ℝ) ^ (-(p : ℤ) - 12) / (D : ℝ) →
        |Real.logb 2 Z - Real.logb 2 (|B| * |ρ - a|)| < (2 : ℝ) ^ (-(p : ℤ) - 3))) ∧
    (∀ (t h hi : ℝ), |t - h| ≤ |t - hi| →
      (1 / 2 : ℝ) * max |t - h| |h - hi| ≤ |t - hi| ∧
      |t - hi| ≤ 2 * max |t - h| |h - hi|) ∧
    (∀ (K p : ℕ) (H : ℝ) (ℓ : m → ℝ)
      (a u : Fin K → (m → ℝ)) (c : Fin K → ℝ)
      (isZero : Fin K → Bool) (z : Fin (K + 1) → (m → ℝ)),
      2 ≤ H →
      let τ : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(p : ℤ)) * ((64 * H ^ 2) ^ (j + 1))⁻¹
      z 0 = ℓ →
      (∀ j : Fin K, a j ⬝ᵥ a j ≤ H ^ 2) →
      (∀ j : Fin K, a j ⬝ᵥ u j = u j ⬝ᵥ u j) →
      (∀ i j : Fin K, i < j → isZero i = true → a i ⬝ᵥ u j = 0) →
      (∀ j : Fin K,
        (isZero j = true → u j ≠ 0 →
          1 ≤ H ^ 2 * (u j ⬝ᵥ u j) ∧
          |a j ⬝ᵥ z j.castSucc + c j| ≤ τ j.val ∧
          z j.succ = z j.castSucc - ((a j ⬝ᵥ z j.castSucc + c j) / (u j ⬝ᵥ u j)) • u j) ∧
        (isZero j = true → u j = 0 →
          a j ⬝ᵥ z j.castSucc + c j = 0 ∧ z j.succ = z j.castSucc) ∧
        (isZero j = false → z j.succ = z j.castSucc)) →
      (∀ (i : Fin K) (k : Fin (K + 1)), i.val < k.val → isZero i = true →
        a i ⬝ᵥ z k + c i = 0) ∧
      (∀ k : Fin (K + 1),
        Real.sqrt ((z k - ℓ) ⬝ᵥ (z k - ℓ)) < (2 : ℝ) ^ (-(p : ℤ)) ∧
        ∀ idx : m, |z k idx - ℓ idx| < (2 : ℝ) ^ (-(p : ℤ))) ∧
      (∀ (j : Fin K) (k : Fin (K + 1)), j.val ≤ k.val → isZero j = false →
        τ j.val / 4 ≤ |a j ⬝ᵥ z j.castSucc + c j| →
        |(a j ⬝ᵥ z k + c j) - (a j ⬝ᵥ z j.castSucc + c j)| < τ j.val / 4 ∧
        (0 < a j ⬝ᵥ z j.castSucc + c j → 0 < a j ⬝ᵥ z k + c j) ∧
        (a j ⬝ᵥ z j.castSucc + c j < 0 → a j ⬝ᵥ z k + c j < 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Lemma 3.3 radical-free cancellation proxy
    intro D a ρ B δ hD ha hρ hρa hB hδ0 hδ1 hlo hhi
    dsimp only
    set Z := |B| * (|ρ ^ D - a ^ D| / ((D : ℝ) * a ^ (D - 1)))
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δ_le1 : 1 - δ ≤ 1 := by linarith
    have hB_pos : 0 < |B| := abs_pos.mpr hB
    have hρa_pos : 0 < |ρ - a| := abs_pos.mpr (sub_ne_zero.mpr hρa)
    have hsum_pos : 0 < ∑ i ∈ Finset.range D, (ρ / a) ^ i := by
      refine Finset.sum_pos (fun i _ => pow_pos (div_pos hρ ha) i) ?_
      exact Finset.nonempty_range_iff.mpr (by omega)
    have hratio_eq : Z / (|B| * |ρ - a|) =
        (∑ i ∈ Finset.range D, (ρ / a) ^ i) / (D : ℝ) := by
      have hfac : ρ ^ D - a ^ D = (ρ - a) * ∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i) := by
        rw [mul_comm, geom_sum₂_mul]
      have hsum_div : (∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i)) / a ^ (D - 1) =
          ∑ i ∈ Finset.range D, (ρ / a) ^ i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < D := Finset.mem_range.mp hi
        have hpow_a : a ^ (D - 1) = a ^ i * a ^ (D - 1 - i) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow_a, div_pow]
        have ha1 : a ^ i ≠ 0 := pow_ne_zero _ ha.ne'
        have ha2 : a ^ (D - 1 - i) ≠ 0 := pow_ne_zero _ ha.ne'
        field_simp [ha1, ha2]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hρ.le _) (pow_nonneg ha.le _)
      have habs : |ρ ^ D - a ^ D| = |ρ - a| * ∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i) := by
        rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
      simp only [Z, habs]
      have haD : a ^ (D - 1) ≠ 0 := pow_ne_zero _ ha.ne'
      calc |B| * (|ρ - a| * (∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i)) /
              ((D : ℝ) * a ^ (D - 1))) / (|B| * |ρ - a|)
          = ((∑ i ∈ Finset.range D, ρ ^ i * a ^ (D - 1 - i)) / a ^ (D - 1)) / (D : ℝ) := by
            field_simp [hB_pos.ne', hρa_pos.ne', hD_pos.ne', haD]
        _ = (∑ i ∈ Finset.range D, (ρ / a) ^ i) / (D : ℝ) := by rw [hsum_div]
    have hZ_pos : 0 < Z := by
      have h1 : 0 < Z / (|B| * |ρ - a|) := by
        rw [hratio_eq]
        exact div_pos hsum_pos hD_pos
      have h2 := mul_pos h1 (mul_pos hB_pos hρa_pos)
      rwa [div_mul_cancel₀ _ (mul_pos hB_pos hρa_pos).ne'] at h2
    have hterm_lo : ∀ i ∈ Finset.range D, (1 - δ) ^ (D - 1) ≤ (ρ / a) ^ i := by
      intro i hi
      have hi_le : i ≤ D - 1 := by
        have := Finset.mem_range.mp hi; omega
      calc (1 - δ) ^ (D - 1) ≤ (1 - δ) ^ i := pow_le_pow_of_le_one h1δ_pos.le h1δ_le1 hi_le
        _ ≤ (ρ / a) ^ i := pow_le_pow_left₀ h1δ_pos.le hlo.le i
    have hterm_hi : ∀ i ∈ Finset.range D, (ρ / a) ^ i ≤ ((1 - δ) ^ (D - 1))⁻¹ := by
      intro i hi
      have hi_le : i ≤ D - 1 := by
        have := Finset.mem_range.mp hi; omega
      have hinv_ge : 1 ≤ (1 - δ)⁻¹ := one_le_inv₀ h1δ_pos |>.mpr h1δ_le1
      calc (ρ / a) ^ i ≤ ((1 - δ)⁻¹) ^ i := pow_le_pow_left₀ (div_pos hρ ha).le hhi.le i
        _ ≤ ((1 - δ)⁻¹) ^ (D - 1) := pow_le_pow_right₀ hinv_ge hi_le
        _ = ((1 - δ) ^ (D - 1))⁻¹ := by rw [inv_pow]
    have hrat_lo : (1 - δ) ^ (D - 1) ≤ Z / (|B| * |ρ - a|) := by
      rw [hratio_eq, le_div_iff₀ hD_pos]
      have hsum := Finset.sum_le_sum hterm_lo
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum
    have hrat_hi : Z / (|B| * |ρ - a|) ≤ ((1 - δ) ^ (D - 1))⁻¹ := by
      rw [hratio_eq, div_le_iff₀ hD_pos]
      have hsum := Finset.sum_le_sum hterm_hi
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum
    have hlog_bound : |Real.logb 2 Z - Real.logb 2 (|B| * |ρ - a|)| ≤
        -(D : ℝ) * Real.logb 2 (1 - δ) := by
      have hsub : Real.logb 2 Z - Real.logb 2 (|B| * |ρ - a|) =
          Real.logb 2 (Z / (|B| * |ρ - a|)) :=
        (Real.logb_div hZ_pos.ne' (mul_pos hB_pos hρa_pos).ne').symm
      rw [hsub]
      have h2gt1 : (1 : ℝ) < 2 := by norm_num
      have hpow_pos : 0 < (1 - δ) ^ (D - 1) := pow_pos h1δ_pos _
      have hlo_log : Real.logb 2 ((1 - δ) ^ (D - 1)) ≤ Real.logb 2 (Z / (|B| * |ρ - a|)) :=
        Real.logb_le_logb_of_le h2gt1 hpow_pos hrat_lo
      have hhi_log : Real.logb 2 (Z / (|B| * |ρ - a|)) ≤ Real.logb 2 (((1 - δ) ^ (D - 1))⁻¹) :=
        Real.logb_le_logb_of_le h2gt1 (div_pos hZ_pos (mul_pos hB_pos hρa_pos)) hrat_hi
      rw [Real.logb_pow] at hlo_log
      rw [Real.logb_inv, Real.logb_pow] at hhi_log
      have hlog_neg : Real.logb 2 (1 - δ) ≤ 0 :=
        Real.logb_nonpos h2gt1 h1δ_pos.le h1δ_le1
      have hD1_le : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
      have habs_le : |Real.logb 2 (Z / (|B| * |ρ - a|))| ≤
          -(((D - 1 : ℕ) : ℝ) * Real.logb 2 (1 - δ)) := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hmono : -(((D - 1 : ℕ) : ℝ) * Real.logb 2 (1 - δ)) ≤ -(D : ℝ) * Real.logb 2 (1 - δ) := by
        nlinarith
      exact le_trans habs_le hmono
    refine ⟨hZ_pos, hrat_lo, hrat_hi, hlog_bound, fun p hδ_eq => ?_⟩
    have hp_le : (2 : ℝ) ^ (-(p : ℤ) - 12) ≤ (2 : ℝ) ^ (-12 : ℤ) := by
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      omega
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hδ_half : δ ≤ 1 / 2 := by
      rw [hδ_eq]
      have h1 : (2 : ℝ) ^ (-(p : ℤ) - 12) / (D : ℝ) ≤ (2 : ℝ) ^ (-12 : ℤ) / 1 :=
        div_le_div₀ (by positivity) hp_le zero_lt_one hD1
      norm_num at h1 ⊢
      linarith
    have hneg_log : -Real.log (1 - δ) ≤ 2 * δ := by
      have hinv : -Real.log (1 - δ) = Real.log ((1 - δ)⁻¹) := by rw [Real.log_inv]
      rw [hinv]
      have hle1 : Real.log ((1 - δ)⁻¹) ≤ (1 - δ)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ_pos)
      have hle2 : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
        have h1 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by
          field_simp [h1δ_pos.ne']; ring
        rw [h1, div_le_iff₀ h1δ_pos]
        nlinarith
      linarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogb_bound : -Real.logb 2 (1 - δ) ≤ 3 * δ := by
      rw [Real.logb, ← neg_div, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith
    have hD_mul : -(D : ℝ) * Real.logb 2 (1 - δ) ≤ 3 * (D : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_left hlogb_bound hD_pos.le
      linarith
    have hDδ : (D : ℝ) * δ = (2 : ℝ) ^ (-(p : ℤ) - 12) := by
      rw [hδ_eq, mul_div_cancel₀ _ hD_pos.ne']
    have hstrict : 3 * (2 : ℝ) ^ (-(p : ℤ) - 12) < (2 : ℝ) ^ (-(p : ℤ) - 3) := by
      have hpow : (2 : ℝ) ^ (-(p : ℤ) - 3) = 512 * (2 : ℝ) ^ (-(p : ℤ) - 12) := by
        have hsplit : -(p : ℤ) - 3 = (-(p : ℤ) - 12) + 9 := by omega
        rw [hsplit, zpow_add₀ (by norm_num)]
        norm_num
        ring
      rw [hpow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ) - 12) := by positivity
      linarith
    calc |Real.logb 2 Z - Real.logb 2 (|B| * |ρ - a|)|
        ≤ -(D : ℝ) * Real.logb 2 (1 - δ) := hlog_bound
      _ ≤ 3 * ((D : ℝ) * δ) := by linarith
      _ = 3 * (2 : ℝ) ^ (-(p : ℤ) - 12) := by rw [hDδ]
      _ < (2 : ℝ) ^ (-(p : ℤ) - 3) := hstrict
  · -- Part 2: Lemma 4.1 Step 3 nearest-pole ratio bound
    intro t h hi hnear
    have htri1 : |h - hi| ≤ |t - h| + |t - hi| := by
      have : h - hi = (t - hi) - (t - h) := by ring
      rw [this]
      calc |(t - hi) - (t - h)| ≤ |t - hi| + |t - h| := abs_sub _ _
        _ = |t - h| + |t - hi| := add_comm _ _
    have htri2 : |t - hi| ≤ |t - h| + |h - hi| := by
      have : t - hi = (t - h) + (h - hi) := by ring
      rw [this]
      exact abs_add_le _ _
    constructor
    · have hmax : max |t - h| |h - hi| ≤ 2 * |t - hi| :=
        max_le (by linarith) (by linarith)
      linarith
    · have h1 : |t - h| ≤ max |t - h| |h - hi| := le_max_left _ _
      have h2 : |h - hi| ≤ max |t - h| |h - hi| := le_max_right _ _
      linarith
  · -- Part 3: Proposition 4.2 symbolic orthogonal log-projection
    intro K p H ℓ a u c isZero z hH τ hz0 ha_norm hau horth hstep
    have hH_pos : 0 < H := by linarith
    -- Step-wise displacement bound: `‖z (j+1) - z j‖₂ ≤ H * τ j`
    have hstep_norm : ∀ j : Fin K,
        Real.sqrt ((z j.succ - z j.castSucc) ⬝ᵥ (z j.succ - z j.castSucc)) ≤ H * τ j.val := by
      intro j
      have hτ_nn : 0 ≤ τ j.val := by positivity
      cases hz_flag : isZero j
      · have heq := (hstep j).2.2 hz_flag
        rw [heq, sub_self, dotProduct_zero, Real.sqrt_zero]
        exact mul_nonneg hH_pos.le hτ_nn
      · by_cases hu0 : u j = 0
        · have heq := ((hstep j).2.1 hz_flag hu0).2
          rw [heq, sub_self, dotProduct_zero, Real.sqrt_zero]
          exact mul_nonneg hH_pos.le hτ_nn
        · rcases (hstep j).1 hz_flag hu0 with ⟨hu_lb, hres_ub, hupd⟩
          have hu_pos : 0 < u j ⬝ᵥ u j := by
            have h1 : 1 ≤ H ^ 2 * (u j ⬝ᵥ u j) := hu_lb
            have hH2 : 0 < H ^ 2 := by positivity
            nlinarith
          set α : ℝ := (a j ⬝ᵥ z j.castSucc + c j) / (u j ⬝ᵥ u j)
          have hdiff : z j.succ - z j.castSucc = (-α) • u j := by
            rw [hupd]
            ext idx; simp [α]
          rw [hdiff, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hsq : (-α) * ((-α) * (u j ⬝ᵥ u j)) =
              (a j ⬝ᵥ z j.castSucc + c j) ^ 2 / (u j ⬝ᵥ u j) := by
            simp only [α]
            field_simp [hu_pos.ne']
          rw [hsq]
          have hle_sq : (a j ⬝ᵥ z j.castSucc + c j) ^ 2 / (u j ⬝ᵥ u j) ≤ (H * τ j.val) ^ 2 := by
            have h1 : (a j ⬝ᵥ z j.castSucc + c j) ^ 2 ≤ (τ j.val) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hres_ub 2
            have h2 : (u j ⬝ᵥ u j)⁻¹ ≤ H ^ 2 := by
              rw [inv_le_iff_one_le_mul₀ hu_pos]
              linarith
            rw [div_eq_mul_inv, mul_pow]
            calc (a j ⬝ᵥ z j.castSucc + c j) ^ 2 * (u j ⬝ᵥ u j)⁻¹
                ≤ (τ j.val) ^ 2 * H ^ 2 :=
                  mul_le_mul h1 h2 (inv_nonneg.mpr hu_pos.le) (sq_nonneg _)
              _ = H ^ 2 * (τ j.val) ^ 2 := mul_comm _ _
          exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hH_pos.le hτ_nn, hle_sq⟩
    -- Inductive norm displacement bound from step `j` to step `k` (`j ≤ k`)
    have hdiff_bound : ∀ (j k : ℕ) (hj : j ≤ K) (hk : k ≤ K), j ≤ k →
        Real.sqrt ((z ⟨k, Nat.lt_succ_of_le hk⟩ - z ⟨j, Nat.lt_succ_of_le hj⟩) ⬝ᵥ
          (z ⟨k, Nat.lt_succ_of_le hk⟩ - z ⟨j, Nat.lt_succ_of_le hj⟩)) ≤
        ∑ r ∈ Finset.Ico j k, H * τ r := by
      intro j k hj hk hjk
      induction k with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0
        simp
      | succ k' ih =>
        by_cases hjk' : j ≤ k'
        · have hk' : k' ≤ K := by omega
          have hfin : k' < K := by omega
          have htri := sqrt_dot_add_le
            (z ⟨k', Nat.lt_succ_of_le hk'⟩ - z ⟨j, Nat.lt_succ_of_le hj⟩)
            (z ⟨k' + 1, Nat.lt_succ_of_le hk⟩ - z ⟨k', Nat.lt_succ_of_le hk'⟩)
          have hadd : (z ⟨k', Nat.lt_succ_of_le hk'⟩ - z ⟨j, Nat.lt_succ_of_le hj⟩) +
              (z ⟨k' + 1, Nat.lt_succ_of_le hk⟩ - z ⟨k', Nat.lt_succ_of_le hk'⟩) =
              z ⟨k' + 1, Nat.lt_succ_of_le hk⟩ - z ⟨j, Nat.lt_succ_of_le hj⟩ := by
            ext idx; simp
          rw [hadd] at htri
          have hstep_k' : Real.sqrt ((z ⟨k' + 1, Nat.lt_succ_of_le hk⟩ -
              z ⟨k', Nat.lt_succ_of_le hk'⟩) ⬝ᵥ
              (z ⟨k' + 1, Nat.lt_succ_of_le hk⟩ - z ⟨k', Nat.lt_succ_of_le hk'⟩)) ≤
              H * τ k' := hstep_norm ⟨k', hfin⟩
          have hih := ih hk' hjk'
          rw [Finset.sum_Ico_succ_top hjk']
          linarith
        · have heq : j = k' + 1 := by omega
          subst heq
          simp
    -- 1. Exact preservation of declared zeros
    have hzero_pres : ∀ (i : Fin K) (k : Fin (K + 1)), i.val < k.val → isZero i = true →
        a i ⬝ᵥ z k + c i = 0 := by
      intro i ⟨k, hk⟩ hik hi_zero
      simp only at hik
      induction k with
      | zero => omega
      | succ k' ih =>
        have hfin : k' < K := by omega
        let j : Fin K := ⟨k', hfin⟩
        by_cases hij : i.val = k'
        · have hstep_i := hstep i
          by_cases hu0 : u i = 0
          · rcases hstep_i.2.1 hi_zero hu0 with ⟨hval, hupd⟩
            have hz_eq : z ⟨k' + 1, hk⟩ = z i.succ := by congr 1; apply Fin.ext; simp [hij]
            rw [hz_eq, hupd]
            exact hval
          · rcases hstep_i.1 hi_zero hu0 with ⟨hu_lb, _, hupd⟩
            have hu_pos : 0 < u i ⬝ᵥ u i := by
              have hH2 : 0 < H ^ 2 := by positivity
              nlinarith
            have hz_eq : z ⟨k' + 1, hk⟩ = z i.succ := by congr 1; apply Fin.ext; simp [hij]
            rw [hz_eq, hupd, dotProduct_sub, dotProduct_smul, smul_eq_mul, hau i]
            field_simp [hu_pos.ne']
            ring
        · have hik' : i.val < k' := by omega
          have hprev := ih (Nat.lt_trans (Nat.lt_succ_self k') hk) hik'
          have hij_lt : i < j := hik'
          have horth_ij : a i ⬝ᵥ u j = 0 := horth i j hij_lt hi_zero
          have hz_eq : z ⟨k' + 1, hk⟩ = z j.succ := rfl
          rw [hz_eq]
          cases hzf : isZero j
          · rw [(hstep j).2.2 hzf]; exact hprev
          · by_cases hu0 : u j = 0
            · rw [((hstep j).2.1 hzf hu0).2]; exact hprev
            · rw [((hstep j).1 hzf hu0).2.2, dotProduct_sub, dotProduct_smul, smul_eq_mul,
                horth_ij, mul_zero, sub_zero]
              exact hprev
    -- 2. Cumulative displacement `< 2^{-p}`
    have hcum : ∀ k : Fin (K + 1),
        Real.sqrt ((z k - ℓ) ⬝ᵥ (z k - ℓ)) < (2 : ℝ) ^ (-(p : ℤ)) ∧
        ∀ idx : m, |z k idx - ℓ idx| < (2 : ℝ) ^ (-(p : ℤ)) := by
      intro k
      have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
      have h1 := hdiff_bound 0 k.val (Nat.zero_le K) hk_le (Nat.zero_le k.val)
      have h0 : z ⟨0, Nat.lt_succ_of_le (Nat.zero_le K)⟩ = ℓ := hz0
      have hk_eq : z ⟨k.val, Nat.lt_succ_of_le hk_le⟩ = z k := rfl
      rw [h0, hk_eq] at h1
      have hr_pos : 0 < (64 * H ^ 2)⁻¹ := by positivity
      have hr_lt1 : (64 * H ^ 2)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]
        right; nlinarith
      have hsum_eq : ∑ r ∈ Finset.Ico 0 k.val, H * τ r =
          H * (2 : ℝ) ^ (-(p : ℤ)) * ∑ r ∈ Finset.range k.val, ((64 * H ^ 2)⁻¹) ^ (r + 1) := by
        rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [τ, inv_pow]
        ring
      have htail := geom_sum_tail_bound (64 * H ^ 2)⁻¹ hr_pos hr_lt1 k.val
      have hfrac_lt : H * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹)) < 1 := by
        have hden : 0 < 1 - (64 * H ^ 2)⁻¹ := by linarith
        have hcalc : (64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹) = 1 / (64 * H ^ 2 - 1) := by
          have hne : 64 * H ^ 2 ≠ 0 := by positivity
          have hne2 : 64 * H ^ 2 - 1 ≠ 0 := by nlinarith
          field_simp [hne, hden.ne', hne2]
        rw [hcalc, mul_one_div, div_lt_one (by nlinarith)]
        nlinarith
      have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p : ℤ)) := by positivity
      have hstrict : Real.sqrt ((z k - ℓ) ⬝ᵥ (z k - ℓ)) < (2 : ℝ) ^ (-(p : ℤ)) := by
        calc Real.sqrt ((z k - ℓ) ⬝ᵥ (z k - ℓ))
            ≤ ∑ r ∈ Finset.Ico 0 k.val, H * τ r := h1
          _ = H * (2 : ℝ) ^ (-(p : ℤ)) *
              ∑ r ∈ Finset.range k.val, ((64 * H ^ 2)⁻¹) ^ (r + 1) := hsum_eq
          _ < H * (2 : ℝ) ^ (-(p : ℤ)) * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹)) :=
              mul_lt_mul_of_pos_left htail (mul_pos hH_pos h2p_pos)
          _ = (H * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹))) * (2 : ℝ) ^ (-(p : ℤ)) := by ring
          _ < 1 * (2 : ℝ) ^ (-(p : ℤ)) := mul_lt_mul_of_pos_right hfrac_lt h2p_pos
          _ = (2 : ℝ) ^ (-(p : ℤ)) := one_mul _
      refine ⟨hstrict, fun idx => ?_⟩
      exact lt_of_le_of_lt (abs_apply_le_sqrt_dot (z k - ℓ) idx) hstrict
    -- 3. Strict sign preservation
    have hsign : ∀ (j : Fin K) (k : Fin (K + 1)), j.val ≤ k.val → isZero j = false →
        τ j.val / 4 ≤ |a j ⬝ᵥ z j.castSucc + c j| →
        |(a j ⬝ᵥ z k + c j) - (a j ⬝ᵥ z j.castSucc + c j)| < τ j.val / 4 ∧
        (0 < a j ⬝ᵥ z j.castSucc + c j → 0 < a j ⬝ᵥ z k + c j) ∧
        (a j ⬝ᵥ z j.castSucc + c j < 0 → a j ⬝ᵥ z k + c j < 0) := by
      intro j k hjk hj_false hmargin
      have hdiff_eq : (a j ⬝ᵥ z k + c j) - (a j ⬝ᵥ z j.castSucc + c j) =
          a j ⬝ᵥ (z k - z j.castSucc) := by
        rw [dotProduct_sub]; ring
      have ha_sqrt : Real.sqrt (a j ⬝ᵥ a j) ≤ H :=
        Real.sqrt_le_iff.mpr ⟨hH_pos.le, ha_norm j⟩
      have hshift_lt : |a j ⬝ᵥ (z k - z j.castSucc)| < τ j.val / 4 := by
        by_cases hjk_eq : j.val = k.val
        · have hkeq : k = j.castSucc := Fin.ext hjk_eq.symm
          rw [hkeq, sub_self, dotProduct_zero, abs_zero]
          have hτ_pos : 0 < τ j.val := by positivity
          linarith
        · have hj1_le_k : j.val + 1 ≤ k.val := by omega
          have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
          have hj1_le : j.val + 1 ≤ K := by omega
          have hstep_j : z j.succ = z j.castSucc := (hstep j).2.2 hj_false
          have hbd := hdiff_bound (j.val + 1) k.val hj1_le hk_le hj1_le_k
          have hz_eq1 : z ⟨j.val + 1, Nat.lt_succ_of_le hj1_le⟩ = z j.castSucc := hstep_j
          have hz_eq2 : z ⟨k.val, Nat.lt_succ_of_le hk_le⟩ = z k := rfl
          rw [hz_eq1, hz_eq2] at hbd
          have hr_pos : 0 < (64 * H ^ 2)⁻¹ := by positivity
          have hr_lt1 : (64 * H ^ 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; nlinarith
          have hsum_shift : ∑ r ∈ Finset.Ico (j.val + 1) k.val, H * τ r =
              H * τ j.val * ∑ s ∈ Finset.range (k.val - (j.val + 1)),
                ((64 * H ^ 2)⁻¹) ^ (s + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - (j.val + 1)) ?_ ?_ ?_ ?_
            · intro r hr
              rw [Finset.mem_Ico] at hr
              rw [Finset.mem_range]; omega
            · intro r₁ hr₁ r₂ hr₂ heq
              rw [Finset.mem_Ico] at hr₁ hr₂; omega
            · intro s hs
              rw [Finset.mem_range] at hs
              refine ⟨s + (j.val + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr
              rw [Finset.mem_Ico] at hr
              simp only [τ, inv_pow]
              have hexp : r + 1 = (j.val + 1) + (r - (j.val + 1) + 1) := by omega
              rw [hexp, pow_add]
              ring
          have htail := geom_sum_tail_bound (64 * H ^ 2)⁻¹ hr_pos hr_lt1 (k.val - (j.val + 1))
          have hτ_pos : 0 < τ j.val := by positivity
          have hcs := abs_dot_le_sqrt_mul_sqrt (a j) (z k - z j.castSucc)
          have hfrac : H ^ 2 * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹)) < 1 / 4 := by
            have hden : 0 < 1 - (64 * H ^ 2)⁻¹ := by linarith
            have hcalc : (64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹) = 1 / (64 * H ^ 2 - 1) := by
              have hne : 64 * H ^ 2 ≠ 0 := by positivity
              have hne2 : 64 * H ^ 2 - 1 ≠ 0 := by nlinarith
              field_simp [hne, hden.ne', hne2]
            rw [hcalc, mul_one_div, div_lt_div_iff₀ (by nlinarith) (by norm_num)]
            nlinarith
          calc |a j ⬝ᵥ (z k - z j.castSucc)|
              ≤ Real.sqrt (a j ⬝ᵥ a j) * Real.sqrt ((z k - z j.castSucc) ⬝ᵥ (z k - z j.castSucc)) := hcs
            _ ≤ H * (∑ r ∈ Finset.Ico (j.val + 1) k.val, H * τ r) :=
                mul_le_mul ha_sqrt hbd (Real.sqrt_nonneg _) hH_pos.le
            _ = H ^ 2 * τ j.val *
                ∑ s ∈ Finset.range (k.val - (j.val + 1)), ((64 * H ^ 2)⁻¹) ^ (s + 1) := by
                rw [hsum_shift]; ring
            _ < H ^ 2 * τ j.val * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹)) :=
                mul_lt_mul_of_pos_left htail (mul_pos (by positivity) hτ_pos)
            _ = (H ^ 2 * ((64 * H ^ 2)⁻¹ / (1 - (64 * H ^ 2)⁻¹))) * τ j.val := by ring
            _ < (1 / 4 : ℝ) * τ j.val := mul_lt_mul_of_pos_right hfrac hτ_pos
            _ = τ j.val / 4 := by ring
      rw [hdiff_eq]
      refine ⟨hshift_lt, fun hpos => ?_, fun hneg => ?_⟩
      · have habs : |a j ⬝ᵥ z j.castSucc + c j| = a j ⬝ᵥ z j.castSucc + c j := abs_of_pos hpos
        have hlo := (abs_lt.mp hshift_lt).1
        rw [← hdiff_eq] at hlo
        linarith
      · have habs : |a j ⬝ᵥ z j.castSucc + c j| = -(a j ⬝ᵥ z j.castSucc + c j) := abs_of_neg hneg
        have hhi := (abs_lt.mp hshift_lt).2
        rw [← hdiff_eq] at hhi
        linarith
    exact ⟨hzero_pres, hcum, hsign⟩

end StronglyPolyVI
