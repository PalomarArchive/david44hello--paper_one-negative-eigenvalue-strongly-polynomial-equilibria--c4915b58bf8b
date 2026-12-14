-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Proof of Target 4: Monotone Determinant Inequality, Joint LCP Certificates, and Recession (Theorem 1.3, Theorem 1.1(2))
-/

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma dotProduct_transpose_mulVec' {k : Type*} [Fintype k]
    (A : Matrix k k ℝ) (x : k → ℝ) :
    x ⬝ᵥ Aᵀ.mulVec x = x ⬝ᵥ A.mulVec x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma det_one_sub_smul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (u b : n → ℝ) :
    (1 - a • Matrix.vecMulVec u b).det = 1 - a * (b ⬝ᵥ u) := by
  let B₁₂ : Matrix Unit n ℝ := Matrix.of fun _ j => a * b j
  let B₂₁ : Matrix n Unit ℝ := Matrix.of fun i _ => u i
  let B : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ := Matrix.fromBlocks 1 B₁₂ B₂₁ 1
  have h1 : B.det = (1 - a • Matrix.vecMulVec u b).det := by
    let _ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
    have hb := Matrix.det_fromBlocks₁₁ (1 : Matrix Unit Unit ℝ) B₁₂ B₂₁ (1 : Matrix n n ℝ)
    have hmul : B₂₁ * B₁₂ = a • Matrix.vecMulVec u b := by
      ext i j
      simp [B₁₂, B₂₁, Matrix.mul_apply, Matrix.vecMulVec_apply]
      ring
    rw [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, hmul] at hb
    exact hb
  have h2 : B.det = 1 - a * (b ⬝ᵥ u) := by
    let _ : Invertible (1 : Matrix n n ℝ) := invertibleOne
    have hb := Matrix.det_fromBlocks₂₂ (1 : Matrix Unit Unit ℝ) B₁₂ B₂₁ (1 : Matrix n n ℝ)
    have hmul : B₁₂ * B₂₁ = Matrix.of (fun (_ _ : Unit) => a * (b ⬝ᵥ u)) := by
      ext i j
      simp [B₁₂, B₂₁, Matrix.mul_apply, dotProduct, Finset.mul_sum, mul_assoc]
    rw [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, hmul] at hb
    rw [hb, Matrix.det_unique]
    simp
  linarith

private lemma det_add_pos_smul_one_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsMonotone A) {t : ℝ} (ht : 0 < t) :
    (A + t • (1 : Matrix n n ℝ)).det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨x, hx_ne, hAx⟩
  have hdot : x ⬝ᵥ (A + t • (1 : Matrix n n ℝ)).mulVec x = 0 := by
    rw [hAx, dotProduct_zero]
  have hexp : x ⬝ᵥ (A + t • (1 : Matrix n n ℝ)).mulVec x =
      x ⬝ᵥ A.mulVec x + t * (x ⬝ᵥ x) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hmon : 0 ≤ x ⬝ᵥ A.mulVec x := hA x
  have hx2 : 0 < x ⬝ᵥ x := by
    have hex : ∃ i, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hterm : 0 < x i * x i := mul_self_pos.mpr hi
    have hle : x i * x i ≤ ∑ j : n, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
        (Finset.mem_univ i)
    exact lt_of_lt_of_le hterm hle
  have hpos : 0 < t * (x ⬝ᵥ x) := mul_pos ht hx2
  linarith

private lemma det_add_pos_smul_one_pos {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsMonotone A) {t : ℝ} (ht : 0 < t) :
    0 < (A + t • (1 : Matrix n n ℝ)).det := by
  let f : ℝ → ℝ := fun s => (s • A + (1 : Matrix n n ℝ)).det
  have hf_cont : Continuous f := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hf_ne : ∀ s ∈ Set.Icc (0 : ℝ) t⁻¹, f s ≠ 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · simp [f, hs0]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have heq : s • A + (1 : Matrix n n ℝ) = s • (A + s⁻¹ • (1 : Matrix n n ℝ)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      rw [show f s = (s • A + (1 : Matrix n n ℝ)).det from rfl, heq, Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ hs_pos.ne') ?_
      exact det_add_pos_smul_one_ne_zero A hA (inv_pos.mpr hs_pos)
  have hf_pos : 0 < f t⁻¹ := by
    by_contra hle
    push Not at hle
    have h0 : f 0 = 1 := by simp [f]
    have hmem : (0 : ℝ) ∈ Set.Icc (f t⁻¹) (f 0) := ⟨hle, by linarith⟩
    rcases intermediate_value_Icc' (inv_nonneg.mpr ht.le) hf_cont.continuousOn hmem with ⟨s, hs, hfs⟩
    exact hf_ne s hs hfs
  have heq : t⁻¹ • A + (1 : Matrix n n ℝ) = t⁻¹ • (A + t • (1 : Matrix n n ℝ)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hdet_eq : f t⁻¹ = (t⁻¹) ^ Fintype.card n * (A + t • (1 : Matrix n n ℝ)).det := by
    show (t⁻¹ • A + (1 : Matrix n n ℝ)).det = _
    rw [heq, Matrix.det_smul]
  rw [hdet_eq] at hf_pos
  have hpow : 0 < (t⁻¹) ^ Fintype.card n := pow_pos (inv_pos.mpr ht) _
  exact pos_of_mul_pos_right hf_pos hpow.le

private lemma monotone_det_nonneg_and_rank_one_drop {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsMonotone A) (a : ℝ) (ha : 0 ≤ a) (b : n → ℝ) :
    0 ≤ A.det ∧ (A - a • Matrix.vecMulVec b b).det ≤ A.det := by
  have heps : ∀ ε : ℝ, 0 < ε →
      0 ≤ (A + ε • (1 : Matrix n n ℝ)).det ∧
      (A + ε • (1 : Matrix n n ℝ) - a • Matrix.vecMulVec b b).det ≤
        (A + ε • (1 : Matrix n n ℝ)).det := by
    intro ε hε
    set Aε : Matrix n n ℝ := A + ε • (1 : Matrix n n ℝ)
    have hdet_pos : 0 < Aε.det := det_add_pos_smul_one_pos A hA hε
    have hunit : IsUnit Aε.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    let u : n → ℝ := Aε⁻¹.mulVec b
    have hAu : Aε.mulVec u = b := by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Aε hunit, Matrix.one_mulVec]
    have hbu_nonneg : 0 ≤ b ⬝ᵥ u := by
      have h1 : b ⬝ᵥ u = u ⬝ᵥ Aε.mulVec u := by rw [← hAu, dotProduct_comm]
      rw [h1]
      have h2 : u ⬝ᵥ Aε.mulVec u = u ⬝ᵥ A.mulVec u + ε * (u ⬝ᵥ u) := by
        simp [Aε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      rw [h2]
      have hu2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      exact add_nonneg (hA u) (mul_nonneg hε.le hu2)
    have hfac : Aε - a • Matrix.vecMulVec b b = Aε * (1 - a • Matrix.vecMulVec u b) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      congr 2
      ext i j
      have hcol : (Aε * Matrix.vecMulVec u b) i j = (Aε.mulVec u) i * b j := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
          mul_assoc]
      rw [hcol, hAu, Matrix.vecMulVec_apply]
    refine ⟨hdet_pos.le, ?_⟩
    rw [hfac, Matrix.det_mul, det_one_sub_smul_vecMulVec]
    have hle1 : 1 - a * (b ⬝ᵥ u) ≤ 1 := by
      have := mul_nonneg ha hbu_nonneg
      linarith
    nlinarith
  have hcont1 : Continuous (fun ε : ℝ => (A + ε • (1 : Matrix n n ℝ)).det) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hcont2 : Continuous (fun ε : ℝ =>
      (A + ε • (1 : Matrix n n ℝ) - a • Matrix.vecMulVec b b).det) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hlim1 : Filter.Tendsto (fun ε : ℝ => (A + ε • (1 : Matrix n n ℝ)).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A.det) := by
    have h := (hcont1.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using h
  have hlim2 : Filter.Tendsto (fun ε : ℝ =>
      (A + ε • (1 : Matrix n n ℝ) - a • Matrix.vecMulVec b b).det)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A - a • Matrix.vecMulVec b b).det) := by
    have h := (hcont2.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa using h
  have h1 : 0 ≤ A.det :=
    ge_of_tendsto hlim1 (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (heps ε hε).1)
  have h2 : (A - a • Matrix.vecMulVec b b).det ≤ A.det :=
    le_of_tendsto_of_tendsto hlim2 hlim1
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (heps ε hε).2)
  exact ⟨h1, h2⟩

private lemma isMonotone_submatrix {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) (hN : IsMonotone N) (S : Finset n) :
    IsMonotone (N.submatrix (fun i : S => i.1) (fun j : S => j.1)) := by
  intro x
  let xext : n → ℝ := fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0
  have heq : xext ⬝ᵥ N.mulVec xext =
      x ⬝ᵥ (N.submatrix (fun i : S => i.1) (fun j : S => j.1)).mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    have houter : ∑ i : n, xext i * ∑ j : n, N i j * xext j =
        ∑ i ∈ S, xext i * ∑ j : n, N i j * xext j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp [xext, hi]
    rw [houter, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∑ j : n, N i.1 j * xext j = ∑ j : S, N i.1 j.1 * x j := by
      have hsub : ∑ j : n, N i.1 j * xext j = ∑ j ∈ S, N i.1 j * xext j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
        simp [xext, hj]
      rw [hsub, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => by simp [xext, j.2]
    rw [hinner]
    simp [xext, i.2]
  rw [← heq]
  exact hN xext

private lemma dot_vecMulVec_self {n : Type*} [Fintype n] (v y : n → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec v v).mulVec y = (v ⬝ᵥ y) ^ 2 := by
  have h1 : y ⬝ᵥ (Matrix.vecMulVec v v).mulVec y = (y ⬝ᵥ v) * (v ⬝ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, dotProduct_comm y v, sq]

public theorem t04_monotone_det_joint_lcp_and_recession
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    (∀ (A : Matrix n n ℝ) (a : ℝ) (b : n → ℝ),
      IsMonotone A → 0 ≤ a →
      0 ≤ A.det ∧ (A - a • Matrix.vecMulVec b b).det ≤ A.det) ∧
    (∀ (N : Matrix n n ℝ) (a : ℝ) (v y : n → ℝ),
      IsMonotone N → 0 ≤ a →
      (∀ i, 0 ≤ y i) → y ≠ 0 →
      (∀ i, 0 ≤ (N.mulVec y) i) → (N + Nᵀ).mulVec y = 0 →
      let G := N - a • Matrix.vecMulVec v v
      letI := Classical.decPred (fun i : n => y i ≠ 0)
      let S := Finset.univ.filter (fun i : n => y i ≠ 0)
      S.Nonempty ∧ y ⬝ᵥ G.mulVec y ≤ 0 ∧
        (G.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≤ 0) ∧
    (∀ (N : Matrix n n ℝ) (a : ℝ) (q v : n → ℝ),
      IsMonotone N →
      (¬ ∃ y : n → ℝ, (∀ i, 0 ≤ y i) ∧ y ≠ 0 ∧
        (∀ i, 0 ≤ (N.mulVec y) i) ∧ (N + Nᵀ).mulVec y = 0) →
      ∀ (t : ℝ) (u : n → ℝ),
        (∀ i, 0 ≤ u i) → (∀ i, (Nᵀ.mulVec u) i ≤ 0) →
        0 ≤ (q - (a * t) • v) ⬝ᵥ u) ∧
    (∀ (N : Matrix n n ℝ) (a σ τ_min : ℝ) (q v z₀ yσ : n → ℝ),
      IsMonotone N → 0 < a → σ ^ 2 = 1 →
      (∀ τ : ℝ, τ_min ≤ τ → SolvesLCP N (q - (σ * a * τ) • v) (z₀ + τ • yσ)) →
      (∀ i, 0 ≤ yσ i) ∧
      (1 ≤ σ * (v ⬝ᵥ yσ) →
        let G := N - a • Matrix.vecMulVec v v
        letI := Classical.decPred (fun i : n => yσ i ≠ 0)
        let S := Finset.univ.filter (fun i : n => yσ i ≠ 0)
        yσ ≠ 0 ∧ S.Nonempty ∧ yσ ⬝ᵥ G.mulVec yσ ≤ 0 ∧
          (G.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≤ 0)) ∧
    (∀ (A : Matrix m n ℝ) (b : m → ℝ) (M : Matrix n n ℝ) (a : ℝ) (q v : n → ℝ),
      IsMonotone M → 0 ≤ a → (polyhedron A b).Nonempty →
      let G := M - a • Matrix.vecMulVec v v
      (∀ (t₀ : ℝ) (lam : m → ℝ) (dir : n → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, (A.mulVec dir) j ≤ 0) →
        Aᵀ.mulVec lam = Mᵀ.mulVec dir →
        b ⬝ᵥ lam + (q - (a * t₀) • v) ⬝ᵥ dir < 0 →
        dir ≠ 0 ∧ (∀ j, (A.mulVec dir) j ≤ 0) ∧ dir ⬝ᵥ G.mulVec dir ≤ 0) ∧
      (∀ (σ : ℝ) (dir : n → ℝ) (lam : m → ℝ),
        0 < a → σ ^ 2 = 1 →
        (∀ j, (A.mulVec dir) j ≤ 0) → (∀ j, 0 ≤ lam j) →
        lam ⬝ᵥ A.mulVec dir = 0 →
        M.mulVec dir + Aᵀ.mulVec lam = (σ * a) • v →
        1 ≤ σ * (v ⬝ᵥ dir) →
        dir ≠ 0 ∧ (∀ j, (A.mulVec dir) j ≤ 0) ∧ dir ⬝ᵥ G.mulVec dir ≤ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Eq. (6.1)
    intro A a b hA ha
    exact monotone_det_nonneg_and_rank_one_drop A hA a ha b
  · -- Part 2: Theorem 1.3 Step 1 (degenerate monotone ray)
    intro N a v y hN ha hy0 hy_ne hNy0 hsym0
    dsimp only
    let _ := Classical.decPred (fun i : n => y i ≠ 0)
    set G := N - a • Matrix.vecMulVec v v
    set S := Finset.univ.filter (fun i : n => y i ≠ 0)
    have hS_ne : S.Nonempty := by
      have hex : ∃ i, y i ≠ 0 := by
        by_contra h
        push Not at h
        exact hy_ne (funext h)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hyNy : y ⬝ᵥ N.mulVec y = 0 := by
      have h0 : y ⬝ᵥ (N + Nᵀ).mulVec y = 0 := by rw [hsym0, dotProduct_zero]
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec'] at h0
      linarith
    have hyGy : y ⬝ᵥ G.mulVec y ≤ 0 := by
      have hexp : y ⬝ᵥ G.mulVec y = y ⬝ᵥ N.mulVec y - a * (v ⬝ᵥ y) ^ 2 := by
        simp [G, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          dot_vecMulVec_self]
      rw [hexp, hyNy]
      have hsq : 0 ≤ a * (v ⬝ᵥ y) ^ 2 := mul_nonneg ha (sq_nonneg _)
      linarith
    have hNSS_det : (N.submatrix (fun i : S => i.1) (fun j : S => j.1)).det = 0 := by
      have hNyS : ∀ i ∈ S, (N.mulVec y) i = 0 := by
        intro i hi
        have hsum0 : ∑ j : n, y j * (N.mulVec y) j = 0 := hyNy
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ y j * (N.mulVec y) j := fun j _ =>
          mul_nonneg (hy0 j) (hNy0 j)
        have hterm0 : y i * (N.mulVec y) i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
        have hyi_ne : y i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact (mul_eq_zero.mp hterm0).resolve_left hyi_ne
      let yS : S → ℝ := fun i => y i.1
      have hyS_ne : yS ≠ 0 := by
        rcases hS_ne with ⟨i, hi⟩
        intro h0
        have := congr_fun h0 ⟨i, hi⟩
        exact (Finset.mem_filter.mp hi).2 this
      have hmul0 : (N.submatrix (fun i : S => i.1) (fun j : S => j.1)).mulVec yS = 0 := by
        ext i
        have hsum : ∑ j : S, N i.1 j.1 * y j.1 = ∑ j : n, N i.1 j * y j := by
          rw [Finset.sum_coe_sort S (fun j => N i.1 j * y j)]
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have hyj : y j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hyj]
        show ∑ j : S, N i.1 j.1 * y j.1 = 0
        rw [hsum]
        exact hNyS i.1 i.2
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨yS, hyS_ne, hmul0⟩
    have hGSS_eq : G.submatrix (fun i : S => i.1) (fun j : S => j.1) =
        N.submatrix (fun i : S => i.1) (fun j : S => j.1) -
        a • Matrix.vecMulVec (fun i : S => v i.1) (fun j : S => v j.1) := by
      ext i j
      simp [G, Matrix.submatrix_apply, Matrix.vecMulVec_apply]
    have hGSS_det : (G.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≤ 0 := by
      rw [hGSS_eq]
      have hdrop := (monotone_det_nonneg_and_rank_one_drop
        (N.submatrix (fun i : S => i.1) (fun j : S => j.1))
        (isMonotone_submatrix N hN S) a ha (fun i : S => v i.1)).2
      linarith
    exact ⟨hS_ne, hyGy, hGSS_det⟩
  · -- Part 3: Theorem 1.3 Step 2 (exclusion of dual infeasibility obstruction)
    intro N a q v hN hno t u hu0 hNTu
    by_contra hlt
    push Not at hlt
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hlt; linarith
    have huNu_le : u ⬝ᵥ Nᵀ.mulVec u ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu0 i) (hNTu i)
    have huNu_ge : 0 ≤ u ⬝ᵥ Nᵀ.mulVec u := by
      rw [dotProduct_transpose_mulVec']; exact hN u
    have hquad0 : u ⬝ᵥ (N + Nᵀ).mulVec u = 0 := by
      rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec']
      have h0 : u ⬝ᵥ N.mulVec u = 0 := by rw [← dotProduct_transpose_mulVec']; linarith
      linarith
    have hsym0 : (N + Nᵀ).mulVec u = 0 := by
      ext i
      by_contra hne
      let w : n → ℝ := (N + Nᵀ).mulVec u
      have hw_ne : w i ≠ 0 := hne
      have hmono2 : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (N + Nᵀ).mulVec x := by
        intro x
        rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec']
        linarith [hN x]
      have hsym_mat : (N + Nᵀ)ᵀ = N + Nᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
      have hsym_dot : ∀ x y : n → ℝ, x ⬝ᵥ (N + Nᵀ).mulVec y = y ⬝ᵥ (N + Nᵀ).mulVec x := by
        intro x y
        calc x ⬝ᵥ (N + Nᵀ).mulVec y = ((N + Nᵀ)ᵀ.mulVec x) ⬝ᵥ y := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              ring
          _ = y ⬝ᵥ (N + Nᵀ).mulVec x := by rw [hsym_mat, dotProduct_comm]
      -- Standard PSD kernel trick: `0 ≤ (u + s • e_i)ᵀ (N + Nᵀ) (u + s • e_i) = 2 s w_i + s² c`
      let ei : n → ℝ := Pi.single i 1
      let c : ℝ := ei ⬝ᵥ (N + Nᵀ).mulVec ei
      have hpoly : ∀ s : ℝ, 0 ≤ 2 * s * w i + s ^ 2 * c := by
        intro s
        have h := hmono2 (u + s • ei)
        have hexp : (u + s • ei) ⬝ᵥ (N + Nᵀ).mulVec (u + s • ei) =
            u ⬝ᵥ (N + Nᵀ).mulVec u + 2 * s * (ei ⬝ᵥ w) + s ^ 2 * c := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, w, c]
          rw [hsym_dot u ei]
          ring
        have hei_w : ei ⬝ᵥ w = w i := by
          simp [ei, dotProduct, Pi.single_apply]
        rw [hexp, hquad0, hei_w, zero_add] at h
        exact h
      have hc0 : 0 ≤ c := hmono2 ei
      by_cases hc_zero : c = 0
      · have h1 := hpoly (-(w i))
        rw [hc_zero, mul_zero, add_zero] at h1
        have : 0 < (w i) ^ 2 := sq_pos_of_ne_zero hw_ne
        nlinarith
      · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
        have h1 := hpoly (-(w i) / c)
        have hcalc : 2 * (-(w i) / c) * w i + (-(w i) / c) ^ 2 * c = -(w i) ^ 2 / c := by
          field_simp [hc_pos.ne']
          ring
        rw [hcalc] at h1
        have hneg : -(w i) ^ 2 / c < 0 := div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hw_ne]) hc_pos
        linarith
    have hNu0 : ∀ i, 0 ≤ (N.mulVec u) i := by
      intro i
      have hi : (N.mulVec u) i + (Nᵀ.mulVec u) i = 0 := by
        have := congr_fun hsym0 i
        simpa [Matrix.add_mulVec] using this
      linarith [hNTu i]
    exact hno ⟨u, hu0, hu_ne, hNu0, hsym0⟩
  · -- Part 4: Theorem 1.3 Step 3 (infinity germ)
    intro N a σ τ_min q v z₀ yσ hN ha hσ2 hlcp
    have hy0 : ∀ i, 0 ≤ yσ i := by
      intro i
      by_contra hlt
      push Not at hlt
      let τ : ℝ := max τ_min ((|z₀ i| + 1) / (-yσ i))
      have hτ_min : τ_min ≤ τ := le_max_left _ _
      have hτ_big : (|z₀ i| + 1) / (-yσ i) ≤ τ := le_max_right _ _
      have hmul : |z₀ i| + 1 ≤ (-yσ i) * τ := by
        have := mul_le_mul_of_nonneg_left hτ_big (by linarith : (0 : ℝ) ≤ -yσ i)
        rwa [mul_div_cancel₀ _ (by linarith)] at this
      have hnonneg : 0 ≤ (z₀ + τ • yσ) i := (hlcp τ hτ_min).1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnonneg
      have hz_le : z₀ i ≤ |z₀ i| := le_abs_self _
      linarith
    refine ⟨hy0, fun hv1 => ?_⟩
    dsimp only
    let _ := Classical.decPred (fun i : n => yσ i ≠ 0)
    set G := N - a • Matrix.vecMulVec v v
    set S := Finset.univ.filter (fun i : n => yσ i ≠ 0)
    have hy_ne : yσ ≠ 0 := by
      intro h0
      rw [h0, dotProduct_zero, mul_zero] at hv1
      linarith
    have hS_ne : S.Nonempty := by
      have hex : ∃ i, yσ i ≠ 0 := by
        by_contra h; push Not at h; exact hy_ne (funext h)
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    -- Leading-term complementarity on `S`: `(N *ᵥ yσ) i = σ * a * v i` for all `i ∈ S`
    have hNy_eq : ∀ i ∈ S, (N.mulVec yσ) i = σ * a * v i := by
      intro i hi
      have hyi_pos : 0 < yσ i := lt_of_le_of_ne (hy0 i) (Ne.symm (Finset.mem_filter.mp hi).2)
      let τ₁ : ℝ := max τ_min ((|z₀ i| + 1) / yσ i)
      have hcomp : ∀ τ : ℝ, τ₁ ≤ τ →
          (N.mulVec (z₀ + τ • yσ) + (q - (σ * a * τ) • v)) i = 0 := by
        intro τ hτ
        have hsol := hlcp τ (le_trans (le_max_left _ _) hτ)
        have hτ_big : (|z₀ i| + 1) / yσ i ≤ τ := le_trans (le_max_right _ _) hτ
        have hmul : |z₀ i| + 1 ≤ yσ i * τ := by
          have := mul_le_mul_of_nonneg_left hτ_big hyi_pos.le
          rwa [mul_div_cancel₀ _ hyi_pos.ne'] at this
        have hz_pos : 0 < (z₀ + τ • yσ) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : -|z₀ i| ≤ z₀ i := neg_abs_le _
          linarith
        have hnonneg : ∀ j ∈ Finset.univ,
            0 ≤ (z₀ + τ • yσ) j * (N.mulVec (z₀ + τ • yσ) + (q - (σ * a * τ) • v)) j :=
          fun j _ => mul_nonneg (hsol.1 j) (hsol.2.1 j)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsol.2.2 i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hterm).resolve_left hz_pos.ne'
      have h0 := hcomp τ₁ le_rfl
      have h1 := hcomp (τ₁ + 1) (by linarith)
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h0 h1
      linarith
    have hyNy : yσ ⬝ᵥ N.mulVec yσ = σ * a * (v ⬝ᵥ yσ) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : yσ i = 0
      · simp [hi]
      · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hNy_eq i hmem]
        ring
    have hyGy : yσ ⬝ᵥ G.mulVec yσ ≤ 0 := by
      have hexp : yσ ⬝ᵥ G.mulVec yσ = yσ ⬝ᵥ N.mulVec yσ - a * (v ⬝ᵥ yσ) ^ 2 := by
        simp [G, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          dot_vecMulVec_self]
      rw [hexp, hyNy]
      have hfac : σ * a * (v ⬝ᵥ yσ) - a * (v ⬝ᵥ yσ) ^ 2 =
          a * (σ * (v ⬝ᵥ yσ)) * (1 - σ * (v ⬝ᵥ yσ)) := by
        have hsq : (σ * (v ⬝ᵥ yσ)) ^ 2 = (v ⬝ᵥ yσ) ^ 2 := by
          rw [mul_pow, hσ2, one_mul]
        nlinarith
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (by linarith)) (by linarith)
    have hGSS_det : (G.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≤ 0 := by
      let NSS := N.submatrix (fun i : S => i.1) (fun j : S => j.1)
      let yS : S → ℝ := fun i => yσ i.1
      let vS : S → ℝ := fun i => v i.1
      have hNSS_yS : NSS.mulVec yS = (σ * a) • vS := by
        ext i
        have hsum : ∑ j : S, N i.1 j.1 * yσ j.1 = ∑ j : n, N i.1 j * yσ j := by
          rw [Finset.sum_coe_sort S (fun j => N i.1 j * yσ j)]
          refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
          have hyj : yσ j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hyj]
        show ∑ j : S, N i.1 j.1 * yσ j.1 = σ * a * v i.1
        rw [hsum]
        exact hNy_eq i.1 i.2
      have hfac : G.submatrix (fun i : S => i.1) (fun j : S => j.1) =
          NSS * (1 - σ • Matrix.vecMulVec yS vS) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
        ext i j
        have hmul : (NSS * Matrix.vecMulVec yS vS) i j = (NSS.mulVec yS) i * vS j := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Finset.sum_mul, mul_assoc]
        simp only [G, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, hmul, hNSS_yS, Pi.smul_apply, NSS, vS]
        have h1 : σ * (σ * a * v i.1 * v j.1) = σ ^ 2 * (a * (v i.1 * v j.1)) := by ring
        rw [h1, hσ2, one_mul]
      have hvSyS : vS ⬝ᵥ yS = v ⬝ᵥ yσ := by
        simp only [dotProduct, vS, yS]
        rw [Finset.sum_coe_sort S (fun i => v i * yσ i)]
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        have hyi : yσ i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [hyi]
      rw [hfac, Matrix.det_mul, det_one_sub_smul_vecMulVec, hvSyS]
      have hdet_nonneg : 0 ≤ NSS.det :=
        (monotone_det_nonneg_and_rank_one_drop NSS (isMonotone_submatrix N hN S) 0 le_rfl 0).1
      exact mul_nonpos_of_nonneg_of_nonpos hdet_nonneg (by linarith)
    exact ⟨hy_ne, hS_ne, hyGy, hGSS_det⟩
  · -- Part 5: Theorem 1.1(2) Recession Alternative (Case 1 & Case 2)
    intro A b M a q v hM ha hPne
    dsimp only
    set G := M - a • Matrix.vecMulVec v v
    constructor
    · -- Case 1: Farkas infeasibility witness
      intro t₀ lam dir hlam0 hAdir hATlam hlt
      have hdir_ne : dir ≠ 0 := by
        intro h0
        rw [h0, Matrix.mulVec_zero] at hATlam
        rw [h0, dotProduct_zero, add_zero] at hlt
        rcases hPne with ⟨x₀, hx₀⟩
        have h1 : (A.mulVec x₀) ⬝ᵥ lam ≤ b ⬝ᵥ lam :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx₀ j) (hlam0 j)
        have h2 : (A.mulVec x₀) ⬝ᵥ lam = x₀ ⬝ᵥ (Aᵀ.mulVec lam) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [h2, hATlam, dotProduct_zero] at h1
        linarith
      have hdirM : dir ⬝ᵥ M.mulVec dir = 0 := by
        have hge : 0 ≤ dir ⬝ᵥ M.mulVec dir := hM dir
        have hle : dir ⬝ᵥ M.mulVec dir ≤ 0 := by
          rw [← dotProduct_transpose_mulVec', ← hATlam]
          have hswap : dir ⬝ᵥ Aᵀ.mulVec lam = lam ⬝ᵥ A.mulVec dir := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hswap]
          exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam0 j) (hAdir j)
        linarith
      have hdirG : dir ⬝ᵥ G.mulVec dir ≤ 0 := by
        have hexp : dir ⬝ᵥ G.mulVec dir = dir ⬝ᵥ M.mulVec dir - a * (v ⬝ᵥ dir) ^ 2 := by
          simp [G, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
            dot_vecMulVec_self]
        rw [hexp, hdirM]
        have hsq : 0 ≤ a * (v ⬝ᵥ dir) ^ 2 := mul_nonneg ha (sq_nonneg _)
        linarith
      exact ⟨hdir_ne, hAdir, hdirG⟩
    · -- Case 2: Infinity-germ recession ray
      intro σ dir lam ha_pos hσ2 hAdir hlam0 hcomp hstat hv1
      have hdir_ne : dir ≠ 0 := by
        intro h0
        rw [h0, dotProduct_zero, mul_zero] at hv1
        linarith
      have hdirM : dir ⬝ᵥ M.mulVec dir = σ * a * (v ⬝ᵥ dir) := by
        have hdot := congr_arg (fun w => dir ⬝ᵥ w) hstat
        have hswap : dir ⬝ᵥ Aᵀ.mulVec lam = lam ⬝ᵥ A.mulVec dir := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [dotProduct_add, hswap, hcomp, add_zero, dotProduct_smul, smul_eq_mul,
          dotProduct_comm dir v] at hdot
        exact hdot
      have hdirG : dir ⬝ᵥ G.mulVec dir ≤ 0 := by
        have hexp : dir ⬝ᵥ G.mulVec dir = dir ⬝ᵥ M.mulVec dir - a * (v ⬝ᵥ dir) ^ 2 := by
          simp [G, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
            dot_vecMulVec_self]
        rw [hexp, hdirM]
        have hfac : σ * a * (v ⬝ᵥ dir) - a * (v ⬝ᵥ dir) ^ 2 =
            a * (σ * (v ⬝ᵥ dir)) * (1 - σ * (v ⬝ᵥ dir)) := by
          have hsq : (σ * (v ⬝ᵥ dir)) ^ 2 = (v ⬝ᵥ dir) ^ 2 := by
            rw [mul_pow, hσ2, one_mul]
          nlinarith
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha_pos.le (by linarith)) (by linarith)
      exact ⟨hdir_ne, hAdir, hdirG⟩

end StronglyPolyVI
