-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.Tactic

/-!
# Proof of Target 2: Frozen Monotone Solution Set and Outside-Sign Collapse (Lemma 2.2, Section 5.1)
-/

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma minty_iff {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (hP_conv : Convex ℝ P)
    (M : Matrix d d ℝ) (hM : IsMonotone M) (q' : d → ℝ) (x : d → ℝ) :
    SolvesAVI P M q' x ↔ x ∈ P ∧ ∀ y ∈ P, 0 ≤ (M.mulVec y + q') ⬝ᵥ (y - x) := by
  constructor
  · rintro ⟨hxP, havi⟩
    refine ⟨hxP, fun y hyP => ?_⟩
    have hdiff : (M.mulVec y + q') ⬝ᵥ (y - x) =
        (M.mulVec x + q') ⬝ᵥ (y - x) + (y - x) ⬝ᵥ M.mulVec (y - x) := by
      have h1 : M.mulVec y + q' = (M.mulVec x + q') + M.mulVec (y - x) := by
        rw [Matrix.mulVec_sub]
        abel
      rw [h1, add_dotProduct, dotProduct_comm (M.mulVec (y - x)) (y - x)]
    rw [hdiff]
    exact add_nonneg (havi y hyP) (hM (y - x))
  · rintro ⟨hxP, hminty⟩
    refine ⟨hxP, fun y hyP => ?_⟩
    by_contra hneg
    push Not at hneg
    let c : ℝ := (M.mulVec x + q') ⬝ᵥ (y - x)
    let b : ℝ := (y - x) ⬝ᵥ M.mulVec (y - x)
    have hc : c < 0 := hneg
    have hnonneg : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ c + θ * b := by
      intro θ hθ0 hθ1
      let yθ : d → ℝ := (1 - θ) • x + θ • y
      have hyθP : yθ ∈ P := hP_conv hxP hyP (by linarith) hθ0.le (by ring)
      have hsub : yθ - x = θ • (y - x) := by
        ext i; simp [yθ]; ring
      have hM_yθ : M.mulVec yθ + q' = (M.mulVec x + q') + θ • M.mulVec (y - x) := by
        have hyθ_eq : yθ = x + θ • (y - x) := by
          ext i; simp [yθ]; ring
        rw [hyθ_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      have h0 : 0 ≤ (M.mulVec yθ + q') ⬝ᵥ (yθ - x) := hminty yθ hyθP
      rw [hM_yθ, hsub, dotProduct_smul, add_dotProduct, smul_dotProduct,
        dotProduct_comm (M.mulVec (y - x)) (y - x)] at h0
      simp only [smul_eq_mul] at h0
      have hfac : θ * (c + θ * b) ≥ 0 := by
        simpa [c, b] using h0
      exact nonneg_of_mul_nonneg_right hfac hθ0
    by_cases hb : b ≤ 0
    · have h1 := hnonneg 1 zero_lt_one le_rfl
      linarith
    · push Not at hb
      let θ : ℝ := min 1 ((-c) / (2 * b))
      have hθ0 : 0 < θ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have hθ1 : θ ≤ 1 := min_le_left _ _
      have hθ2 : θ ≤ (-c) / (2 * b) := min_le_right _ _
      have hθb : θ * b ≤ -c / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hθ2 hb.le
        have hcalc : (-c) / (2 * b) * b = -c / 2 := by field_simp
        linarith
      have h1 := hnonneg θ hθ0 hθ1
      linarith

private lemma avi_fixed_point {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (M : Matrix d d ℝ) (q v : d → ℝ) (a t : ℝ) (x : d → ℝ)
    (hx : x ∈ frozenSolSet P M q v a t) (hres : v ⬝ᵥ x = t) :
    SolvesAVI P (M - a • Matrix.vecMulVec v v) q x := by
  rcases hx with ⟨hxP, havi⟩
  refine ⟨hxP, fun y hyP => ?_⟩
  have heq : (M - a • Matrix.vecMulVec v v).mulVec x + q = M.mulVec x + (q - (a * t) • v) := by
    ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hmv : (Matrix.vecMulVec v v).mulVec x i = v i * (v ⬝ᵥ x) := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
    rw [hmv, hres]
    ring
  rw [heq]
  exact havi y hyP

public theorem t02_frozen_solution_set_and_outside_sign_collapse
    {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (hP_conv : Convex ℝ P) (hP_closed : IsClosed P)
    (M : Matrix d d ℝ) (hM : IsMonotone M)
    (q v : d → ℝ) (a : ℝ) :
    (∀ t : ℝ, Convex ℝ (frozenSolSet P M q v a t)) ∧
    (∀ t : ℝ, IsClosed (frozenSolSet P M q v a t)) ∧
    IsClosed {p : ℝ × (d → ℝ) | p.2 ∈ frozenSolSet P M q v a p.1} ∧
    (∀ (t : ℝ) (x : d → ℝ),
      x ∈ frozenSolSet P M q v a t → v ⬝ᵥ x = t →
      SolvesAVI P (M - a • Matrix.vecMulVec v v) q x) ∧
    (∀ (p : ℝ) (xL xR : d → ℝ),
      xL ∈ frozenSolSet P M q v a p → 0 ≤ v ⬝ᵥ xL - p →
      xR ∈ frozenSolSet P M q v a p → v ⬝ᵥ xR - p ≤ 0 →
      ∃ xStar ∈ frozenSolSet P M q v a p,
        v ⬝ᵥ xStar = p ∧ SolvesAVI P (M - a • Matrix.vecMulVec v v) q xStar) := by
  have hconv : ∀ t : ℝ, Convex ℝ (frozenSolSet P M q v a t) := by
    intro t x hx y hy α β hα hβ hαβ
    rw [frozenSolSet, Set.mem_ofPred_eq, minty_iff P hP_conv M hM] at hx hy ⊢
    refine ⟨hP_conv hx.1 hy.1 hα hβ hαβ, fun z hzP => ?_⟩
    have hsub : z - (α • x + β • y) = α • (z - x) + β • (z - y) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc z i - (α * x i + β * y i) = (α + β) * z i - (α * x i + β * y i) := by rw [hαβ, one_mul]
        _ = α * (z i - x i) + β * (z i - y i) := by ring
    rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hx.2 z hzP)) (mul_nonneg hβ (hy.2 z hzP))
  have hgraph_closed : IsClosed {p : ℝ × (d → ℝ) | p.2 ∈ frozenSolSet P M q v a p.1} := by
    have hset : {p : ℝ × (d → ℝ) | p.2 ∈ frozenSolSet P M q v a p.1} =
        {p : ℝ × (d → ℝ) | p.2 ∈ P} ∩
        ⋂ y ∈ P, {p : ℝ × (d → ℝ) | 0 ≤ (M.mulVec p.2 + (q - (a * p.1) • v)) ⬝ᵥ (y - p.2)} := by
      ext ⟨t, x⟩
      simp [frozenSolSet, SolvesAVI]
    rw [hset]
    refine (hP_closed.preimage continuous_snd).inter ?_
    refine isClosed_biInter fun y _ => ?_
    have hcont : Continuous (fun p : ℝ × (d → ℝ) =>
        (M.mulVec p.2 + (q - (a * p.1) • v)) ⬝ᵥ (y - p.2)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine continuous_finsetSum _ fun i _ => ?_
      refine Continuous.mul ?_ (continuous_const.sub ((continuous_apply i).comp continuous_snd))
      refine Continuous.add ?_ (continuous_const.sub
        ((continuous_const.mul continuous_fst).mul continuous_const))
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd)
    exact isClosed_le continuous_const hcont
  have hclosed : ∀ t : ℝ, IsClosed (frozenSolSet P M q v a t) := by
    intro t
    have heq : frozenSolSet P M q v a t =
        (fun x : d → ℝ => (t, x)) ⁻¹' {p : ℝ × (d → ℝ) | p.2 ∈ frozenSolSet P M q v a p.1} := rfl
    rw [heq]
    exact hgraph_closed.preimage (continuous_const.prodMk continuous_id)
  refine ⟨hconv, hclosed, hgraph_closed, ?_, ?_⟩
  · intro t x hx hres
    exact avi_fixed_point P M q v a t x hx hres
  · intro p xL xR hxL hdL hxR hdR
    set dL : ℝ := v ⬝ᵥ xL - p
    set dR : ℝ := v ⬝ᵥ xR - p
    by_cases hL0 : dL = 0
    · have hres : v ⬝ᵥ xL = p := by linarith
      exact ⟨xL, hxL, hres, avi_fixed_point P M q v a p xL hxL hres⟩
    · by_cases hR0 : dR = 0
      · have hres : v ⬝ᵥ xR = p := by linarith
        exact ⟨xR, hxR, hres, avi_fixed_point P M q v a p xR hxR hres⟩
      · have hLpos : 0 < dL := lt_of_le_of_ne hdL (Ne.symm hL0)
        have hRneg : dR < 0 := lt_of_le_of_ne hdR hR0
        have hden : 0 < dL - dR := by linarith
        let lam : ℝ := dL / (dL - dR)
        have hlam0 : 0 ≤ lam := div_nonneg hLpos.le hden.le
        have hlam1 : 0 ≤ 1 - lam := by
          have : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
          linarith
        let xStar : d → ℝ := (1 - lam) • xL + lam • xR
        have hxStar : xStar ∈ frozenSolSet P M q v a p :=
          hconv p hxL hxR hlam1 hlam0 (by ring)
        have hres : v ⬝ᵥ xStar = p := by
          have hcalc : v ⬝ᵥ xStar - p = (1 - lam) * dL + lam * dR := by
            simp only [xStar, dotProduct_add, dotProduct_smul, smul_eq_mul, dL, dR]
            ring
          have hzero : (1 - lam) * dL + lam * dR = 0 := by
            simp only [lam]
            have hne : dL - dR ≠ 0 := hden.ne'
            field_simp [hne]
            ring
          linarith
        exact ⟨xStar, hxStar, hres, avi_fixed_point P M q v a p xStar hxStar hres⟩

end StronglyPolyVI
