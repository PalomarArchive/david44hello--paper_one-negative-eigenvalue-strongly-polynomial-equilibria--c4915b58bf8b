-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Proof of Target 3: Frozen Envelope, Local Optimality Radius, and Unboundedness Rays (Theorem 1.2)
-/

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma frozenQuadObj_eq_quadObj_add {d : Type*} [Fintype d]
    (N : Matrix d d ℝ) (q v : d → ℝ) (a t : ℝ) (x : d → ℝ) :
    frozenQuadObj N q v a t x =
      quadObj (N - a • Matrix.vecMulVec v v) q x + (a / 2) * (v ⬝ᵥ x - t) ^ 2 := by
  have hsub : x ⬝ᵥ (N - a • Matrix.vecMulVec v v).mulVec x =
      x ⬝ᵥ N.mulVec x - a * (v ⬝ᵥ x) ^ 2 := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hvv : x ⬝ᵥ (Matrix.vecMulVec v v).mulVec x = (v ⬝ᵥ x) ^ 2 := by
      have hmv : x ⬝ᵥ (Matrix.vecMulVec v v).mulVec x = (x ⬝ᵥ v) * (v ⬝ᵥ x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hmv, dotProduct_comm x v, sq]
    rw [hvv]
  simp only [frozenQuadObj, quadObj, hsub]
  ring

private lemma symmetric_dot_mulVec_comm {d : Type*} [Fintype d]
    (N : Matrix d d ℝ) (hN_sym : N.IsHermitian) (x y : d → ℝ) :
    x ⬝ᵥ N.mulVec y = y ⬝ᵥ N.mulVec x := by
  have hNT : Nᵀ = N := by
    ext i j
    have h := congr_fun (congr_fun hN_sym i) j
    simpa [Matrix.conjTranspose_apply] using h
  calc x ⬝ᵥ N.mulVec y = (Nᵀ.mulVec x) ⬝ᵥ y := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = y ⬝ᵥ N.mulVec x := by rw [hNT, dotProduct_comm]

private lemma frozenQuadObj_affine_expand {d : Type*} [Fintype d]
    (N : Matrix d d ℝ) (hN_sym : N.IsHermitian) (q v x₀ x₁ : d → ℝ) (a t : ℝ) :
    frozenQuadObj N q v a t (x₀ + t • x₁) =
      ((1 / 2 : ℝ) * (x₁ ⬝ᵥ N.mulVec x₁) - a * (v ⬝ᵥ x₁) + a / 2) * t ^ 2 +
      (x₀ ⬝ᵥ N.mulVec x₁ + q ⬝ᵥ x₁ - a * (v ⬝ᵥ x₀)) * t +
      ((1 / 2 : ℝ) * (x₀ ⬝ᵥ N.mulVec x₀) + q ⬝ᵥ x₀) := by
  have hquad : (x₀ + t • x₁) ⬝ᵥ N.mulVec (x₀ + t • x₁) =
      x₀ ⬝ᵥ N.mulVec x₀ + 2 * t * (x₀ ⬝ᵥ N.mulVec x₁) + t ^ 2 * (x₁ ⬝ᵥ N.mulVec x₁) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [symmetric_dot_mulVec_comm N hN_sym x₁ x₀]
    ring
  simp only [frozenQuadObj, hquad, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private lemma hasDerivAt_frozenQuadObj_affine {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (N : Matrix d d ℝ) (hN_sym : N.IsHermitian)
    (q v x₀ x₁ : d → ℝ) (a c e : ℝ)
    (hmin : ∀ t ∈ Set.Icc c e,
      x₀ + t • x₁ ∈ P ∧
      ∀ y ∈ P, frozenQuadObj N q v a t (x₀ + t • x₁) ≤ frozenQuadObj N q v a t y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo c e) :
    HasDerivAt (fun t => frozenQuadObj N q v a t (x₀ + t • x₁))
      (-a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀)) t₀ := by
  let α : ℝ := (1 / 2 : ℝ) * (x₁ ⬝ᵥ N.mulVec x₁) - a * (v ⬝ᵥ x₁) + a / 2
  let β : ℝ := x₀ ⬝ᵥ N.mulVec x₁ + q ⬝ᵥ x₁ - a * (v ⬝ᵥ x₀)
  let γ : ℝ := (1 / 2 : ℝ) * (x₀ ⬝ᵥ N.mulVec x₀) + q ⬝ᵥ x₀
  let g : ℝ → ℝ := fun t => frozenQuadObj N q v a t (x₀ + t • x₁)
  let φ : ℝ → ℝ := fun t => frozenQuadObj N q v a t (x₀ + t₀ • x₁)
  have hg_eq : g = fun t => α * t ^ 2 + β * t + γ := by
    funext t
    exact frozenQuadObj_affine_expand N hN_sym q v x₀ x₁ a t
  have hg_deriv : HasDerivAt g (2 * α * t₀ + β) t₀ := by
    rw [hg_eq]
    have h1 : HasDerivAt (fun t : ℝ => α * t ^ 2) (α * (2 * t₀ ^ 1)) t₀ :=
      (hasDerivAt_pow 2 t₀).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => β * t) (β * 1) t₀ :=
      (hasDerivAt_id t₀).const_mul β
    have h3 : HasDerivAt (fun _ : ℝ => γ) 0 t₀ := hasDerivAt_const t₀ γ
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    ring
  have hφ_deriv : HasDerivAt φ (-a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀)) t₀ := by
    let c₀ : ℝ := (1 / 2 : ℝ) * ((x₀ + t₀ • x₁) ⬝ᵥ N.mulVec (x₀ + t₀ • x₁)) +
      q ⬝ᵥ (x₀ + t₀ • x₁)
    let c₁ : ℝ := -a * (v ⬝ᵥ (x₀ + t₀ • x₁))
    have hφ_eq : φ = fun t => c₀ + c₁ * t + (a / 2) * t ^ 2 := by
      funext t
      simp only [φ, frozenQuadObj, c₀, c₁]
      ring
    rw [hφ_eq]
    have h0 : HasDerivAt (fun _ : ℝ => c₀) 0 t₀ := hasDerivAt_const t₀ c₀
    have h1 : HasDerivAt (fun t : ℝ => c₁ * t) (c₁ * 1) t₀ := (hasDerivAt_id t₀).const_mul c₁
    have h2 : HasDerivAt (fun t : ℝ => (a / 2) * t ^ 2) ((a / 2) * (2 * t₀ ^ 1)) t₀ :=
      (hasDerivAt_pow 2 t₀).const_mul (a / 2)
    have hsum : HasDerivAt (fun t : ℝ => c₀ + c₁ * t + (a / 2) * t ^ 2)
        (0 + c₁ * 1 + (a / 2) * (2 * t₀ ^ 1)) t₀ := (h0.add h1).add h2
    convert hsum using 1
    simp only [c₁]
    ring
  have hloc : _root_.IsLocalMin (fun t : ℝ => φ t - g t) t₀ := by
    have hmem : Set.Icc c e ∈ nhds t₀ := Icc_mem_nhds ht₀.1 ht₀.2
    refine Filter.mem_of_superset hmem fun t ht => ?_
    have hmin_t := hmin t ht
    have hx₀_mem : x₀ + t₀ • x₁ ∈ P := (hmin t₀ ⟨ht₀.1.le, ht₀.2.le⟩).1
    have hle : g t ≤ φ t := hmin_t.2 (x₀ + t₀ • x₁) hx₀_mem
    show φ t₀ - g t₀ ≤ φ t - g t
    have h0 : φ t₀ - g t₀ = 0 := sub_self _
    linarith
  have hdiff_deriv := hφ_deriv.sub hg_deriv
  have hzero : -a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀) - (2 * α * t₀ + β) = 0 :=
    hloc.hasDerivAt_eq_zero hdiff_deriv
  have heq : 2 * α * t₀ + β = -a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀) := by linarith
  rwa [← heq]

public theorem t03_envelope_local_optimality_and_unboundedness_rays
    {m d : Type*} [Fintype d]
    (A : Matrix m d ℝ) (b : m → ℝ)
    (N : Matrix d d ℝ) (hN_sym : N.IsHermitian) (hN_mon : IsMonotone N)
    (q v : d → ℝ) (a : ℝ) (ha : 0 < a) :
    let P := polyhedron A b
    let G := N - a • Matrix.vecMulVec v v
    (∀ y : d → ℝ, frozenQuadObj N q v a (v ⬝ᵥ y) y = quadObj G q y) ∧
    (∀ (t : ℝ) (x : d → ℝ), quadObj G q x ≤ frozenQuadObj N q v a t x) ∧
    (∀ (x₀ x₁ : d → ℝ) (c e : ℝ), c < e →
      (∀ t ∈ Set.Icc c e,
        x₀ + t • x₁ ∈ P ∧
        ∀ y ∈ P, frozenQuadObj N q v a t (x₀ + t • x₁) ≤ frozenQuadObj N q v a t y) →
      ∀ t₀ ∈ Set.Ioo c e,
        HasDerivAt (fun t => frozenQuadObj N q v a t (x₀ + t • x₁))
          (-a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀)) t₀) ∧
    (∀ (tStar w : ℝ) (xStar xL₀ xL₁ xR₀ xR₁ : d → ℝ),
      0 < w →
      xStar ∈ P → v ⬝ᵥ xStar = tStar →
      (∀ y ∈ P, frozenQuadObj N q v a tStar xStar ≤ frozenQuadObj N q v a tStar y) →
      (∀ t ∈ Set.Icc (tStar - w) tStar,
        xL₀ + t • xL₁ ∈ P ∧
        ∀ y ∈ P, frozenQuadObj N q v a t (xL₀ + t • xL₁) ≤ frozenQuadObj N q v a t y) →
      (∀ t ∈ Set.Ioo (tStar - w) tStar, 0 ≤ v ⬝ᵥ (xL₀ + t • xL₁) - t) →
      (∀ t ∈ Set.Icc tStar (tStar + w),
        xR₀ + t • xR₁ ∈ P ∧
        ∀ y ∈ P, frozenQuadObj N q v a t (xR₀ + t • xR₁) ≤ frozenQuadObj N q v a t y) →
      (∀ t ∈ Set.Ioo tStar (tStar + w), v ⬝ᵥ (xR₀ + t • xR₁) - t ≤ 0) →
      IsCertifiedLocalMin P (quadObj G q) xStar (w / (1 + ∑ i : d, |v i|))) ∧
    (∀ (x₀ dir : d → ℝ), x₀ ∈ P →
      (∀ i, (A.mulVec dir) i ≤ 0) → N.mulVec dir = 0 →
      (v ⬝ᵥ dir ≠ 0 ∨ q ⬝ᵥ dir < 0) →
      (∀ τ : ℝ, 0 ≤ τ → x₀ + τ • dir ∈ P) ∧
      Filter.Tendsto (fun τ : ℝ => quadObj G q (x₀ + τ • dir)) Filter.atTop Filter.atBot) ∧
    (∀ (σ τ₀ : ℝ) (xRay : ℝ → (d → ℝ)),
      (∀ τ : ℝ, τ₀ ≤ τ → xRay τ ∈ P) →
      Filter.Tendsto (fun τ : ℝ => frozenQuadObj N q v a (σ * τ) (xRay τ))
        Filter.atTop Filter.atBot →
      Filter.Tendsto (fun τ : ℝ => quadObj G q (xRay τ)) Filter.atTop Filter.atBot) := by
  dsimp only
  have _ := hN_mon
  set P := polyhedron A b
  set G := N - a • Matrix.vecMulVec v v
  have hpart1 : ∀ y : d → ℝ, frozenQuadObj N q v a (v ⬝ᵥ y) y = quadObj G q y := by
    intro y
    rw [frozenQuadObj_eq_quadObj_add]
    simp [G]
  have hpart2 : ∀ (t : ℝ) (x : d → ℝ), quadObj G q x ≤ frozenQuadObj N q v a t x := by
    intro t x
    rw [frozenQuadObj_eq_quadObj_add]
    have hsq : 0 ≤ (a / 2) * (v ⬝ᵥ x - t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hpart3 : ∀ (x₀ x₁ : d → ℝ) (c e : ℝ), c < e →
      (∀ t ∈ Set.Icc c e,
        x₀ + t • x₁ ∈ P ∧
        ∀ y ∈ P, frozenQuadObj N q v a t (x₀ + t • x₁) ≤ frozenQuadObj N q v a t y) →
      ∀ t₀ ∈ Set.Ioo c e,
        HasDerivAt (fun t => frozenQuadObj N q v a t (x₀ + t • x₁))
          (-a * (v ⬝ᵥ (x₀ + t₀ • x₁) - t₀)) t₀ := by
    intro x₀ x₁ c e _ hmin t₀ ht₀
    exact hasDerivAt_frozenQuadObj_affine P N hN_sym q v x₀ x₁ a c e hmin ht₀
  refine ⟨hpart1, hpart2, hpart3, ?_, ?_, ?_⟩
  · -- Part 4: Certified local optimality slab and explicit `ℓ_∞` radius
    intro tStar w xStar xL₀ xL₁ xR₀ xR₁ hw hxStarP hvtStar hxStarMin hLmin hLd hRmin hRd
    have hv1_pos : 0 < 1 + ∑ i : d, |v i| := by
      have hsum : 0 ≤ ∑ i : d, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hρ_pos : 0 < w / (1 + ∑ i : d, |v i|) := div_pos hw hv1_pos
    refine ⟨hxStarP, hρ_pos, fun y hyP hyball => ?_⟩
    -- Left piece monotonicity (antitone on `[tStar - w, tStar]` via exact midpoint slope of quadratic)
    let gL : ℝ → ℝ := fun t => frozenQuadObj N q v a t (xL₀ + t • xL₁)
    let αL : ℝ := (1 / 2 : ℝ) * (xL₁ ⬝ᵥ N.mulVec xL₁) - a * (v ⬝ᵥ xL₁) + a / 2
    let βL : ℝ := xL₀ ⬝ᵥ N.mulVec xL₁ + q ⬝ᵥ xL₁ - a * (v ⬝ᵥ xL₀)
    let γL : ℝ := (1 / 2 : ℝ) * (xL₀ ⬝ᵥ N.mulVec xL₀) + q ⬝ᵥ xL₀
    have hgL_quad : ∀ t : ℝ, gL t = αL * t ^ 2 + βL * t + γL := fun t =>
      frozenQuadObj_affine_expand N hN_sym q v xL₀ xL₁ a t
    have hgL_anti : AntitoneOn gL (Set.Icc (tStar - w) tStar) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · let mid : ℝ := (x + y) / 2
        have hmid : mid ∈ Set.Ioo (tStar - w) tStar :=
          ⟨by dsimp only [mid]; linarith [hx.1], by dsimp only [mid]; linarith [hy.2]⟩
        have hderiv_quad : HasDerivAt gL (2 * αL * mid + βL) mid := by
          have heq : gL = fun t => αL * t ^ 2 + βL * t + γL := funext hgL_quad
          rw [heq]
          have h1 : HasDerivAt (fun t : ℝ => αL * t ^ 2) (αL * (2 * mid ^ 1)) mid :=
            (hasDerivAt_pow 2 mid).const_mul αL
          have h2 : HasDerivAt (fun t : ℝ => βL * t) (βL * 1) mid :=
            (hasDerivAt_id mid).const_mul βL
          have h3 : HasDerivAt (fun _ : ℝ => γL) 0 mid := hasDerivAt_const mid γL
          convert (h1.add h2).add h3 using 1; ring
        have hderiv_env := hpart3 xL₀ xL₁ (tStar - w) tStar (by linarith) hLmin mid hmid
        have hslope_eq : 2 * αL * mid + βL = -a * (v ⬝ᵥ (xL₀ + mid • xL₁) - mid) :=
          hderiv_quad.unique hderiv_env
        have hdiff_eq : gL y - gL x = (y - x) * (2 * αL * mid + βL) := by
          rw [hgL_quad y, hgL_quad x]; simp only [mid]; ring
        have hd : 0 ≤ v ⬝ᵥ (xL₀ + mid • xL₁) - mid := hLd mid hmid
        rw [hslope_eq] at hdiff_eq
        have hprod : (y - x) * (-a * (v ⬝ᵥ (xL₀ + mid • xL₁) - mid)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
        linarith
    -- Right piece monotonicity (monotone on `[tStar, tStar + w]` via exact midpoint slope of quadratic)
    let gR : ℝ → ℝ := fun t => frozenQuadObj N q v a t (xR₀ + t • xR₁)
    let αR : ℝ := (1 / 2 : ℝ) * (xR₁ ⬝ᵥ N.mulVec xR₁) - a * (v ⬝ᵥ xR₁) + a / 2
    let βR : ℝ := xR₀ ⬝ᵥ N.mulVec xR₁ + q ⬝ᵥ xR₁ - a * (v ⬝ᵥ xR₀)
    let γR : ℝ := (1 / 2 : ℝ) * (xR₀ ⬝ᵥ N.mulVec xR₀) + q ⬝ᵥ xR₀
    have hgR_quad : ∀ t : ℝ, gR t = αR * t ^ 2 + βR * t + γR := fun t =>
      frozenQuadObj_affine_expand N hN_sym q v xR₀ xR₁ a t
    have hgR_mono : MonotoneOn gR (Set.Icc tStar (tStar + w)) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · let mid : ℝ := (x + y) / 2
        have hmid : mid ∈ Set.Ioo tStar (tStar + w) :=
          ⟨by dsimp only [mid]; linarith [hx.1], by dsimp only [mid]; linarith [hy.2]⟩
        have hderiv_quad : HasDerivAt gR (2 * αR * mid + βR) mid := by
          have heq : gR = fun t => αR * t ^ 2 + βR * t + γR := funext hgR_quad
          rw [heq]
          have h1 : HasDerivAt (fun t : ℝ => αR * t ^ 2) (αR * (2 * mid ^ 1)) mid :=
            (hasDerivAt_pow 2 mid).const_mul αR
          have h2 : HasDerivAt (fun t : ℝ => βR * t) (βR * 1) mid :=
            (hasDerivAt_id mid).const_mul βR
          have h3 : HasDerivAt (fun _ : ℝ => γR) 0 mid := hasDerivAt_const mid γR
          convert (h1.add h2).add h3 using 1; ring
        have hderiv_env := hpart3 xR₀ xR₁ tStar (tStar + w) (by linarith) hRmin mid hmid
        have hslope_eq : 2 * αR * mid + βR = -a * (v ⬝ᵥ (xR₀ + mid • xR₁) - mid) :=
          hderiv_quad.unique hderiv_env
        have hdiff_eq : gR y - gR x = (y - x) * (2 * αR * mid + βR) := by
          rw [hgR_quad y, hgR_quad x]; simp only [mid]; ring
        have hd : v ⬝ᵥ (xR₀ + mid • xR₁) - mid ≤ 0 := hRd mid hmid
        rw [hslope_eq] at hdiff_eq
        have hprod : 0 ≤ (y - x) * (-a * (v ⬝ᵥ (xR₀ + mid • xR₁) - mid)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
    -- Agreement at `tStar`
    have hgL_star : gL tStar = quadObj G q xStar := by
      have h1 : gL tStar ≤ frozenQuadObj N q v a tStar xStar :=
        (hLmin tStar ⟨by linarith, le_rfl⟩).2 xStar hxStarP
      have h2 : frozenQuadObj N q v a tStar xStar ≤ gL tStar :=
        hxStarMin (xL₀ + tStar • xL₁) (hLmin tStar ⟨by linarith, le_rfl⟩).1
      have h3 : frozenQuadObj N q v a tStar xStar = quadObj G q xStar := by
        rw [← hvtStar]; exact hpart1 xStar
      linarith
    have hgR_star : gR tStar = quadObj G q xStar := by
      have h1 : gR tStar ≤ frozenQuadObj N q v a tStar xStar :=
        (hRmin tStar ⟨le_rfl, by linarith⟩).2 xStar hxStarP
      have h2 : frozenQuadObj N q v a tStar xStar ≤ gR tStar :=
        hxStarMin (xR₀ + tStar • xR₁) (hRmin tStar ⟨le_rfl, by linarith⟩).1
      have h3 : frozenQuadObj N q v a tStar xStar = quadObj G q xStar := by
        rw [← hvtStar]; exact hpart1 xStar
      linarith
    -- Slab membership `|v ⬝ᵥ y - tStar| ≤ w`
    have hslab : |v ⬝ᵥ y - tStar| ≤ w := by
      have hdiff : v ⬝ᵥ y - tStar = ∑ i : d, v i * (y i - xStar i) := by
        rw [← hvtStar]
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hdiff]
      calc |∑ i : d, v i * (y i - xStar i)|
          ≤ ∑ i : d, |v i * (y i - xStar i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : d, |v i| * |y i - xStar i| := by simp [abs_mul]
        _ ≤ ∑ i : d, |v i| * (w / (1 + ∑ j : d, |v j|)) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyball i) (abs_nonneg _)
        _ = (∑ i : d, |v i|) * (w / (1 + ∑ j : d, |v j|)) := by rw [← Finset.sum_mul]
        _ ≤ (1 + ∑ i : d, |v i|) * (w / (1 + ∑ j : d, |v j|)) := by
            refine mul_le_mul_of_nonneg_right ?_ hρ_pos.le
            linarith
        _ = w := mul_div_cancel₀ w hv1_pos.ne'
    have hbounds := abs_le.mp hslab
    rcases le_total (v ⬝ᵥ y) tStar with hle | hge
    · have hmem : v ⬝ᵥ y ∈ Set.Icc (tStar - w) tStar := ⟨by linarith, hle⟩
      calc quadObj G q xStar = gL tStar := hgL_star.symm
        _ ≤ gL (v ⬝ᵥ y) := hgL_anti hmem ⟨by linarith, le_rfl⟩ hle
        _ ≤ frozenQuadObj N q v a (v ⬝ᵥ y) y := (hLmin (v ⬝ᵥ y) hmem).2 y hyP
        _ = quadObj G q y := hpart1 y
    · have hmem : v ⬝ᵥ y ∈ Set.Icc tStar (tStar + w) := ⟨hge, by linarith⟩
      calc quadObj G q xStar = gR tStar := hgR_star.symm
        _ ≤ gR (v ⬝ᵥ y) := hgR_mono ⟨le_rfl, by linarith⟩ hmem hge
        _ ≤ frozenQuadObj N q v a (v ⬝ᵥ y) y := (hRmin (v ⬝ᵥ y) hmem).2 y hyP
        _ = quadObj G q y := hpart1 y
  · -- Part 5: Step 1 unboundedness ray
    intro x₀ dir hx₀ hAdir hNdir hcond
    refine ⟨?_, ?_⟩
    · intro τ hτ i
      have hlin : (A.mulVec (x₀ + τ • dir)) i = (A.mulVec x₀) i + τ * (A.mulVec dir) i := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hlin]
      have h1 : (A.mulVec x₀) i ≤ b i := hx₀ i
      have h2 : τ * (A.mulVec dir) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ (hAdir i)
      linarith
    · have hexp : ∀ τ : ℝ, quadObj G q (x₀ + τ • dir) =
          (-(a / 2) * (v ⬝ᵥ dir) ^ 2) * τ ^ 2 +
          (q ⬝ᵥ dir - a * (v ⬝ᵥ x₀) * (v ⬝ᵥ dir)) * τ +
          quadObj G q x₀ := by
        intro τ
        have hN0 : x₀ ⬝ᵥ N.mulVec dir = 0 := by rw [hNdir, dotProduct_zero]
        have hN1 : dir ⬝ᵥ N.mulVec x₀ = 0 := by
          rw [symmetric_dot_mulVec_comm N hN_sym dir x₀, hN0]
        have hN2 : dir ⬝ᵥ N.mulVec dir = 0 := by rw [hNdir, dotProduct_zero]
        have hG : (x₀ + τ • dir) ⬝ᵥ G.mulVec (x₀ + τ • dir) =
            x₀ ⬝ᵥ N.mulVec x₀ - a * (v ⬝ᵥ x₀ + τ * (v ⬝ᵥ dir)) ^ 2 := by
          have hmv : ∀ z : d → ℝ, z ⬝ᵥ G.mulVec z = z ⬝ᵥ N.mulVec z - a * (v ⬝ᵥ z) ^ 2 := by
            intro z
            have h := frozenQuadObj_eq_quadObj_add N q v a (v ⬝ᵥ z) z
            simp only [frozenQuadObj, quadObj, sub_self, zero_pow two_ne_zero, mul_zero,
              add_zero] at h
            linarith
          rw [hmv (x₀ + τ • dir)]
          have hNz : (x₀ + τ • dir) ⬝ᵥ N.mulVec (x₀ + τ • dir) = x₀ ⬝ᵥ N.mulVec x₀ := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, hN0, hN1, hN2]
            ring
          have hvz : v ⬝ᵥ (x₀ + τ • dir) = v ⬝ᵥ x₀ + τ * (v ⬝ᵥ dir) := by
            simp [dotProduct_add, dotProduct_smul]
          rw [hNz, hvz]
        have hG0 : x₀ ⬝ᵥ G.mulVec x₀ = x₀ ⬝ᵥ N.mulVec x₀ - a * (v ⬝ᵥ x₀) ^ 2 := by
          have h := frozenQuadObj_eq_quadObj_add N q v a (v ⬝ᵥ x₀) x₀
          simp only [frozenQuadObj, quadObj, sub_self, zero_pow two_ne_zero, mul_zero,
            add_zero] at h
          linarith
        simp only [quadObj, hG, hG0, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      simp_rw [hexp]
      rw [Filter.tendsto_atBot]
      intro M
      rcases hcond with hvd | hqd
      · set c₂ : ℝ := (a / 2) * (v ⬝ᵥ dir) ^ 2
        set c₁ : ℝ := q ⬝ᵥ dir - a * (v ⬝ᵥ x₀) * (v ⬝ᵥ dir)
        set c₀ : ℝ := quadObj G q x₀
        have hc₂ : 0 < c₂ := mul_pos (by linarith) (sq_pos_of_ne_zero hvd)
        refine Filter.eventually_atTop.mpr ⟨max 1 ((|c₁| + |c₀| + |M| + 1) / c₂), fun τ hτ => ?_⟩
        have hτ1 : 1 ≤ τ := le_trans (le_max_left _ _) hτ
        have hτ2 : (|c₁| + |c₀| + |M| + 1) / c₂ ≤ τ := le_trans (le_max_right _ _) hτ
        have hmul : |c₁| + |c₀| + |M| + 1 ≤ c₂ * τ := by
          have := mul_le_mul_of_nonneg_left hτ2 hc₂.le
          rwa [mul_div_cancel₀ _ hc₂.ne'] at this
        have hτ2_ge : τ ≤ τ ^ 2 := by nlinarith
        have hc1_le : c₁ * τ ≤ |c₁| * τ := by
          nlinarith [le_abs_self c₁]
        have hc0_le : c₀ ≤ |c₀| := le_abs_self c₀
        have hM_le : -M ≤ |M| := neg_le_abs M
        have hbound : c₂ * τ ^ 2 ≥ (|c₁| + |c₀| + |M| + 1) * τ := by
          nlinarith
        have hfinal : -c₂ * τ ^ 2 + c₁ * τ + c₀ ≤ M := by
          have h1 : (|c₀| + |M| + 1) * τ ≥ |c₀| + |M| + 1 := by
            have hpos : 0 ≤ |c₀| + |M| + 1 := by positivity
            nlinarith
          nlinarith
        simpa [c₂, c₁, c₀, neg_mul] using hfinal
      · by_cases hvd : v ⬝ᵥ dir = 0
        · simp only [hvd, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, zero_add]
          set c₁ : ℝ := q ⬝ᵥ dir
          set c₀ : ℝ := quadObj G q x₀
          have hc₁ : 0 < -c₁ := by linarith
          refine Filter.eventually_atTop.mpr ⟨max 0 ((c₀ - M) / (-c₁)), fun τ hτ => ?_⟩
          have hτ2 : (c₀ - M) / (-c₁) ≤ τ := le_trans (le_max_right _ _) hτ
          have hmul : c₀ - M ≤ (-c₁) * τ := by
            have := mul_le_mul_of_nonneg_left hτ2 hc₁.le
            rwa [mul_div_cancel₀ _ hc₁.ne'] at this
          linarith
        · set c₂ : ℝ := (a / 2) * (v ⬝ᵥ dir) ^ 2
          set c₁ : ℝ := q ⬝ᵥ dir - a * (v ⬝ᵥ x₀) * (v ⬝ᵥ dir)
          set c₀ : ℝ := quadObj G q x₀
          have hc₂ : 0 < c₂ := mul_pos (by linarith) (sq_pos_of_ne_zero hvd)
          refine Filter.eventually_atTop.mpr ⟨max 1 ((|c₁| + |c₀| + |M| + 1) / c₂), fun τ hτ => ?_⟩
          have hτ1 : 1 ≤ τ := le_trans (le_max_left _ _) hτ
          have hτ2 : (|c₁| + |c₀| + |M| + 1) / c₂ ≤ τ := le_trans (le_max_right _ _) hτ
          have hmul : |c₁| + |c₀| + |M| + 1 ≤ c₂ * τ := by
            have := mul_le_mul_of_nonneg_left hτ2 hc₂.le
            rwa [mul_div_cancel₀ _ hc₂.ne'] at this
          have hτ2_ge : τ ≤ τ ^ 2 := by nlinarith
          have hc1_le : c₁ * τ ≤ |c₁| * τ := by nlinarith [le_abs_self c₁]
          have hc0_le : c₀ ≤ |c₀| := le_abs_self c₀
          have hM_le : -M ≤ |M| := neg_le_abs M
          have hbound : c₂ * τ ^ 2 ≥ (|c₁| + |c₀| + |M| + 1) * τ := by nlinarith
          have hfinal : -c₂ * τ ^ 2 + c₁ * τ + c₀ ≤ M := by
            have h1 : (|c₀| + |M| + 1) * τ ≥ |c₀| + |M| + 1 := by
              have hpos : 0 ≤ |c₀| + |M| + 1 := by positivity
              nlinarith
            nlinarith
          simpa [c₂, c₁, c₀, neg_mul] using hfinal
  · -- Part 6: Step 2 unboundedness tail ray
    intro σ τ₀ xRay _ htend
    exact Filter.tendsto_atBot_mono (fun τ => hpart2 (σ * τ) (xRay τ)) htend

end StronglyPolyVI
