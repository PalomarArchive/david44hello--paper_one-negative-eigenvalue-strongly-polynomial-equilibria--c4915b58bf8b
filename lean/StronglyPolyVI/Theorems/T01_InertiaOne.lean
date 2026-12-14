-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 1: Inertia-One Characterization and Decomposition (Proposition 2.1)
-/

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma dotProduct_transpose_mulVec {k : Type*} [Fintype k]
    (G : Matrix k k ℝ) (y : k → ℝ) :
    y ⬝ᵥ Gᵀ.mulVec y = y ⬝ᵥ G.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma dotProduct_symPart_mulVec {k : Type*} [Fintype k]
    (G : Matrix k k ℝ) (y : k → ℝ) :
    y ⬝ᵥ (symPart G).mulVec y = y ⬝ᵥ G.mulVec y := by
  have h1 : (symPart G).mulVec y = (1 / 2 : ℝ) • (G.mulVec y + Gᵀ.mulVec y) := by
    simp [symPart, Matrix.smul_mulVec, Matrix.add_mulVec]
  rw [h1, dotProduct_smul, dotProduct_add, dotProduct_transpose_mulVec]
  simp only [smul_eq_mul]
  ring

private lemma dotProduct_vecMulVec_mulVec {k : Type*} [Fintype k]
    (u w y : k → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec u w).mulVec y = (y ⬝ᵥ u) * (w ⬝ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma euclidean_inner_eq_dot {k : Type*} [Fintype k]
    (x y : EuclideanSpace ℝ k) :
    @inner ℝ _ _ x y = (x : k → ℝ) ⬝ᵥ (y : k → ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma hermitian_quad_eq_sum_eigenvalues {k : Type*} [Fintype k] [DecidableEq k]
    (S : Matrix k k ℝ) (hS : S.IsHermitian) (y : k → ℝ) :
    let b := hS.eigenvectorBasis
    let ey : EuclideanSpace ℝ k := (WithLp.equiv 2 (k → ℝ)).symm y
    y ⬝ᵥ S.mulVec y = ∑ i : k, hS.eigenvalues i * (b.repr ey i) ^ 2 := by
  intro b ey
  have hey : ey = ∑ i : k, (b.repr ey i) • b i := (b.sum_repr ey).symm
  have hy_eq : y = ∑ i : k, (b.repr ey i) • (b i : k → ℝ) := by
    funext r
    have h := congr_arg (fun z : EuclideanSpace ℝ k => z r) hey
    simpa [ey, Finset.sum_apply, Pi.smul_apply] using h
  have hSy : S.mulVec y = ∑ i : k, (b.repr ey i * hS.eigenvalues i) • (b i : k → ℝ) := by
    rw [hy_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hSy, hy_eq, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  have hterm : ∀ j : k,
      ((b.repr ey i) • (b i : k → ℝ)) ⬝ᵥ ((b.repr ey j * hS.eigenvalues j) • (b j : k → ℝ)) =
      if i = j then hS.eigenvalues i * (b.repr ey i) ^ 2 else 0 := by
    intro j
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have horth : (b i : k → ℝ) ⬝ᵥ (b j : k → ℝ) = if i = j then 1 else 0 := by
      rw [← euclidean_inner_eq_dot]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    rw [horth]
    split_ifs with hij
    · subst hij; ring
    · ring
  simp [hterm]

private lemma hermitian_eigenvector_quad_comb {k : Type*} [Fintype k] [DecidableEq k]
    (S : Matrix k k ℝ) (hS : S.IsHermitian) {i j : k} (hij : i ≠ j) (α β : ℝ) :
    let b := hS.eigenvectorBasis
    let y : k → ℝ := α • (b i : k → ℝ) + β • (b j : k → ℝ)
    y ⬝ᵥ S.mulVec y = α ^ 2 * hS.eigenvalues i + β ^ 2 * hS.eigenvalues j := by
  intro b y
  have hSy : S.mulVec y =
      (α * hS.eigenvalues i) • (b i : k → ℝ) + (β * hS.eigenvalues j) • (b j : k → ℝ) := by
    simp only [y, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hS.mulVec_eigenvectorBasis i, hS.mulVec_eigenvectorBasis j, smul_smul, smul_smul]
  have hii : (b i : k → ℝ) ⬝ᵥ (b i : k → ℝ) = 1 := by
    rw [← euclidean_inner_eq_dot]
    simp
  have hjj : (b j : k → ℝ) ⬝ᵥ (b j : k → ℝ) = 1 := by
    rw [← euclidean_inner_eq_dot]
    simp
  have hij0 : (b i : k → ℝ) ⬝ᵥ (b j : k → ℝ) = 0 := by
    rw [← euclidean_inner_eq_dot]
    simp [orthonormal_iff_ite.mp b.orthonormal i j, hij]
  have hji0 : (b j : k → ℝ) ⬝ᵥ (b i : k → ℝ) = 0 := by
    rw [dotProduct_comm, hij0]
  rw [hSy]
  simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hii, hjj, hij0, hji0]
  ring

private lemma negInertia_le_one_imp_rank_one_sub {k : Type*} [Fintype k] [DecidableEq k]
    (G : Matrix k k ℝ) (hneg : symNegInertia G ≤ 1) :
    ∃ (M' : Matrix k k ℝ) (v : k → ℝ) (a : ℝ),
      IsMonotone M' ∧ 0 ≤ a ∧ G = M' - a • Matrix.vecMulVec v v := by
  classical
  let S := symPart G
  have hS : S.IsHermitian := symPart_isHermitian G
  let negSet : Finset k := Finset.univ.filter (fun i => hS.eigenvalues i < 0)
  have hcard : negSet.card ≤ 1 := by
    simpa [symNegInertia, negInertia, S, negSet] using hneg
  rcases Finset.card_le_one.mp hcard with hle
  by_cases hne : negSet.Nonempty
  · rcases hne with ⟨i₀, hi₀⟩
    have hi₀_lt : hS.eigenvalues i₀ < 0 := (Finset.mem_filter.mp hi₀).2
    have hother : ∀ i : k, i ≠ i₀ → 0 ≤ hS.eigenvalues i := by
      intro i hi
      by_contra hlt
      push Not at hlt
      have hmem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      exact hi (hle i hmem i₀ hi₀)
    let a : ℝ := -hS.eigenvalues i₀
    let v : k → ℝ := (hS.eigenvectorBasis i₀ : k → ℝ)
    let M' : Matrix k k ℝ := G + a • Matrix.vecMulVec v v
    refine ⟨M', v, a, ?_, by linarith, ?_⟩
    · intro y
      have hMy : y ⬝ᵥ M'.mulVec y =
          y ⬝ᵥ S.mulVec y + a * (v ⬝ᵥ y) ^ 2 := by
        simp only [M', Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, dotProduct_vecMulVec_mulVec, dotProduct_symPart_mulVec, S]
        rw [dotProduct_comm y v]
        ring
      rw [hMy, hermitian_quad_eq_sum_eigenvalues S hS y]
      let ey : EuclideanSpace ℝ k := (WithLp.equiv 2 (k → ℝ)).symm y
      have hrepr : hS.eigenvectorBasis.repr ey i₀ = v ⬝ᵥ y := by
        rw [OrthonormalBasis.repr_apply_apply, euclidean_inner_eq_dot]
        rfl
      rw [← hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hcancel : hS.eigenvalues i₀ * (hS.eigenvectorBasis.repr ey i₀) ^ 2 +
          a * (hS.eigenvectorBasis.repr ey i₀) ^ 2 = 0 := by
        simp only [a]; ring
      have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase i₀,
          hS.eigenvalues x * (hS.eigenvectorBasis.repr ey x) ^ 2 := by
        refine Finset.sum_nonneg fun i hi => ?_
        exact mul_nonneg (hother i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
      linarith
    · ext r c
      simp [M']
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨G, 0, 0, ?_, le_rfl, ?_⟩
    · intro y
      rw [← dotProduct_symPart_mulVec, hermitian_quad_eq_sum_eigenvalues S hS y]
      refine Finset.sum_nonneg fun i _ => ?_
      have hge : 0 ≤ hS.eigenvalues i := by
        by_contra hlt
        push Not at hlt
        have hmem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hne] at hmem
        exact Finset.notMem_empty i hmem
      exact mul_nonneg hge (sq_nonneg _)
    · simp

private lemma hyperplane_psd_imp_negInertia_le_one {k : Type*} [Fintype k] [DecidableEq k]
    (G : Matrix k k ℝ) (w : k → ℝ)
    (hpsd : ∀ y : k → ℝ, w ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ G.mulVec y) :
    symNegInertia G ≤ 1 := by
  classical
  let S := symPart G
  have hS : S.IsHermitian := symPart_isHermitian G
  by_contra hgt
  push Not at hgt
  have hcard : 1 < (Finset.univ.filter (fun i : k => hS.eigenvalues i < 0)).card := by
    simpa [symNegInertia, negInertia, S] using hgt
  rcases Finset.one_lt_card.mp hcard with ⟨i, hi, j, hj, hij⟩
  have hi_lt : hS.eigenvalues i < 0 := (Finset.mem_filter.mp hi).2
  have hj_lt : hS.eigenvalues j < 0 := (Finset.mem_filter.mp hj).2
  let b := hS.eigenvectorBasis
  let α : ℝ := w ⬝ᵥ (b j : k → ℝ)
  let β : ℝ := -(w ⬝ᵥ (b i : k → ℝ))
  by_cases hαβ : α = 0 ∧ β = 0
  · have hwi : w ⬝ᵥ (b i : k → ℝ) = 0 := by linarith [hαβ.2]
    have hge := hpsd (b i : k → ℝ) hwi
    rw [← dotProduct_symPart_mulVec] at hge
    have hval : (b i : k → ℝ) ⬝ᵥ S.mulVec (b i : k → ℝ) = hS.eigenvalues i := by
      have h := hermitian_eigenvector_quad_comb S hS hij 1 0
      simpa [b] using h
    linarith
  · let y : k → ℝ := α • (b i : k → ℝ) + β • (b j : k → ℝ)
    have hwy : w ⬝ᵥ y = 0 := by
      simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, α, β]
      ring
    have hge := hpsd y hwy
    rw [← dotProduct_symPart_mulVec] at hge
    have hval := hermitian_eigenvector_quad_comb S hS hij α β
    have hpos : 0 < α ^ 2 ∨ 0 < β ^ 2 := by
      by_cases hα : α = 0
      · right
        have hβ : β ≠ 0 := fun h => hαβ ⟨hα, h⟩
        exact sq_pos_of_ne_zero hβ
      · left
        exact sq_pos_of_ne_zero hα
    have hneg_val : α ^ 2 * hS.eigenvalues i + β ^ 2 * hS.eigenvalues j < 0 := by
      rcases hpos with hα2 | hβ2
      · have h1 : α ^ 2 * hS.eigenvalues i < 0 := mul_neg_of_pos_of_neg hα2 hi_lt
        have h2 : β ^ 2 * hS.eigenvalues j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) hj_lt.le
        linarith
      · have h1 : α ^ 2 * hS.eigenvalues i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hi_lt.le
        have h2 : β ^ 2 * hS.eigenvalues j < 0 := mul_neg_of_pos_of_neg hβ2 hj_lt
        linarith
    linarith

public theorem t01_inertia_one_characterization
    {k : Type*} [Fintype k] [DecidableEq k]
    (G : Matrix k k ℝ) :
    (symNegInertia G ≤ 1 ↔
      ∃ (M : Matrix k k ℝ) (u w : k → ℝ),
        IsMonotone M ∧ G = M + Matrix.vecMulVec u w) ∧
    (symNegInertia G ≤ 1 ↔
      ∃ (M' : Matrix k k ℝ) (v : k → ℝ) (a : ℝ),
        IsMonotone M' ∧ 0 ≤ a ∧ G = M' - a • Matrix.vecMulVec v v) ∧
    (symNegInertia G ≤ 1 ↔
      ∃ w : k → ℝ, ∀ y : k → ℝ, w ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ G.mulVec y) := by
  have h13 : symNegInertia G ≤ 1 →
      ∃ (M' : Matrix k k ℝ) (v : k → ℝ) (a : ℝ),
        IsMonotone M' ∧ 0 ≤ a ∧ G = M' - a • Matrix.vecMulVec v v :=
    negInertia_le_one_imp_rank_one_sub G
  have h32 : (∃ (M' : Matrix k k ℝ) (v : k → ℝ) (a : ℝ),
        IsMonotone M' ∧ 0 ≤ a ∧ G = M' - a • Matrix.vecMulVec v v) →
      ∃ (M : Matrix k k ℝ) (u w : k → ℝ),
        IsMonotone M ∧ G = M + Matrix.vecMulVec u w := by
    rintro ⟨M', v, a, hM', _, hG⟩
    refine ⟨M', (-a) • v, v, hM', ?_⟩
    rw [hG]
    ext r c
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  have h24 : (∃ (M : Matrix k k ℝ) (u w : k → ℝ),
        IsMonotone M ∧ G = M + Matrix.vecMulVec u w) →
      ∃ w : k → ℝ, ∀ y : k → ℝ, w ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ G.mulVec y := by
    rintro ⟨M, u, w, hM, hG⟩
    refine ⟨w, fun y hwy => ?_⟩
    rw [hG, Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_mulVec, hwy, mul_zero, add_zero]
    exact hM y
  have h41 : (∃ w : k → ℝ, ∀ y : k → ℝ, w ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ G.mulVec y) →
      symNegInertia G ≤ 1 := by
    rintro ⟨w, hw⟩
    exact hyperplane_psd_imp_negInertia_le_one G w hw
  exact ⟨⟨fun h => h32 (h13 h), fun h => h41 (h24 h)⟩,
    ⟨h13, fun h => h41 (h24 (h32 h))⟩,
    ⟨fun h => h24 (h32 (h13 h)), h41⟩⟩

end StronglyPolyVI
