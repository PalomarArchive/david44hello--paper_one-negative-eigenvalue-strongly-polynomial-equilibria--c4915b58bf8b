-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T11 — Integer-Matrix Perturbation, Exact Inertia Preservation, and Cramer Face-Stationarity Bound
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

section SpectralShiftHelpers

private lemma t11_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) (v : n → ℝ) :
    v ⬝ᵥ S.mulVec v = ∑ i : n, hS.eigenvalues i * ((hS.eigenvectorUnitary.1)ᵀ.mulVec v i) ^ 2 := by
  set U : Matrix n n ℝ := hS.eigenvectorUnitary.1
  have hspec : S = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
    have h := hS.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  conv_lhs => rw [hspec]
  have h1 : v ⬝ᵥ (U * Matrix.diagonal hS.eigenvalues * Uᵀ).mulVec v =
      (Uᵀ.mulVec v) ⬝ᵥ (Matrix.diagonal hS.eigenvalues).mulVec (Uᵀ.mulVec v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]; ring

private def t11_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t11_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t11_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t11_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
    { toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      invFun := fun f => ⟨fun i => if hi : P i then f ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        by_cases hi : P i
        · simp [hi]
        · simp [hi]; exact (c.2 i hi).symm
      right_inv := fun f => by funext ⟨i, hi⟩; simp [hi] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]

private lemma t11_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t11_negInertia_eq_of_shift {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hB : B.IsHermitian) (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ i : n, hB.eigenvalues i < 0 → hB.eigenvalues i + ε < 0)
    (C : Matrix n n ℝ) (hC : C.IsHermitian)
    (hquad : ∀ v : n → ℝ, v ⬝ᵥ C.mulVec v = v ⬝ᵥ B.mulVec v + ε * (v ⬝ᵥ v)) :
    negInertia C hC = negInertia B hB := by
  classical
  set Ub : Matrix n n ℝ := hB.eigenvectorUnitary.1
  obtain ⟨hUb1, hUb2⟩ := t11_unitary_mulVec_equiv B hB
  let eUb : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := Ub.mulVec, map_add' := Matrix.mulVec_add Ub,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Ubᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUb2, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUb1, Matrix.one_mulVec] }
  set Uc : Matrix n n ℝ := hC.eigenvectorUnitary.1
  obtain ⟨hUc1, hUc2⟩ := t11_unitary_mulVec_equiv C hC
  let eUc : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := Uc.mulVec, map_add' := Matrix.mulVec_add Uc,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Ucᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUc2, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUc1, Matrix.one_mulVec] }
  have hnorm_eUb : ∀ c : n → ℝ, eUb c ⬝ᵥ eUb c = ∑ i : n, (c i) ^ 2 := by
    intro c
    change (Ub.mulVec c) ⬝ᵥ (Ub.mulVec c) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUb2, Matrix.one_mulVec]
    unfold dotProduct; refine Finset.sum_congr rfl fun i _ => (sq _).symm
  apply le_antisymm
  · let VnegC : Submodule ℝ (n → ℝ) :=
      (t11_coordSub (fun i => hC.eigenvalues i < 0)).map eUc.toLinearMap
    let WnnB : Submodule ℝ (n → ℝ) :=
      (t11_coordSub (fun i => ¬ hB.eigenvalues i < 0)).map eUb.toLinearMap
    have hfinV : Module.finrank ℝ VnegC = negInertia C hC := by
      rw [LinearEquiv.finrank_map_eq eUc, t11_finrank_coordSub]; rfl
    have hfinW : Module.finrank ℝ WnnB = Fintype.card n - negInertia B hB := by
      rw [LinearEquiv.finrank_map_eq eUb, t11_finrank_coordSub]
      unfold negInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hdisj : VnegC ⊓ WnnB = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hlt0 : eUc c ⬝ᵥ C.mulVec (eUc c) < 0 := by
        rw [t11_quadForm_spectral C hC (eUc c)]
        have hUc : hC.eigenvectorUnitary.1ᵀ.mulVec (eUc c) = c := eUc.left_inv c
        rw [hUc]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : hC.eigenvalues i₀ < 0 := by by_contra h; exact hi₀ (hc i₀ h)
        have hpos : 0 < ∑ i : n, -(hC.eigenvalues i * (c i) ^ 2) :=
          Finset.sum_pos' (fun i _ => by
              by_cases hi : hC.eigenvalues i < 0
              · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg (c i)); linarith only [this]
              · rw [hc i hi]; simp)
            ⟨i₀, Finset.mem_univ i₀, by have := mul_neg_of_neg_of_pos hi₀P (sq_pos_of_ne_zero hi₀); linarith only [this]⟩
        rw [Finset.sum_neg_distrib] at hpos; linarith only [hpos]
      rcases hvW with ⟨d, hd, hd_eq⟩
      have hge0 : 0 ≤ eUc c ⬝ᵥ C.mulVec (eUc c) := by
        have hEq : eUc c = eUb d := hd_eq.symm
        rw [hEq, hquad (eUb d), t11_quadForm_spectral B hB (eUb d), hnorm_eUb d]
        have hUb : hB.eigenvectorUnitary.1ᵀ.mulVec (eUb d) = d := eUb.left_inv d
        rw [hUb]
        have h1 : 0 ≤ ∑ i : n, hB.eigenvalues i * (d i) ^ 2 :=
          Finset.sum_nonneg fun i _ => by
            by_cases hi : ¬ hB.eigenvalues i < 0
            · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
            · rw [hd i hi]; simp
        have h2 : 0 ≤ ε * ∑ i : n, (d i) ^ 2 :=
          mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        linarith only [h1, h2]
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq VnegC WnnB
    rw [hdisj, finrank_bot, add_zero, hfinV, hfinW] at hdim
    have hle : Module.finrank ℝ (VnegC ⊔ WnnB : Submodule ℝ (n → ℝ)) ≤ Fintype.card n := by
      have := Submodule.finrank_le (VnegC ⊔ WnnB); rwa [Module.finrank_pi] at this
    have hnb : negInertia B hB ≤ Fintype.card n := by
      unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  · let VnegB : Submodule ℝ (n → ℝ) :=
      (t11_coordSub (fun i => hB.eigenvalues i < 0)).map eUb.toLinearMap
    let WnnC : Submodule ℝ (n → ℝ) :=
      (t11_coordSub (fun i => ¬ hC.eigenvalues i < 0)).map eUc.toLinearMap
    have hfinV : Module.finrank ℝ VnegB = negInertia B hB := by
      rw [LinearEquiv.finrank_map_eq eUb, t11_finrank_coordSub]; rfl
    have hfinW : Module.finrank ℝ WnnC = Fintype.card n - negInertia C hC := by
      rw [LinearEquiv.finrank_map_eq eUc, t11_finrank_coordSub]
      unfold negInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hdisj : VnegB ⊓ WnnC = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hlt0 : eUb c ⬝ᵥ C.mulVec (eUb c) < 0 := by
        rw [hquad (eUb c), t11_quadForm_spectral B hB (eUb c), hnorm_eUb c]
        have hUb : hB.eigenvectorUnitary.1ᵀ.mulVec (eUb c) = c := eUb.left_inv c
        rw [hUb, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hterm : ∀ i : n, hB.eigenvalues i * (c i) ^ 2 + ε * (c i) ^ 2 =
            (hB.eigenvalues i + ε) * (c i) ^ 2 := fun i => by ring
        simp_rw [hterm]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : hB.eigenvalues i₀ < 0 := by by_contra h; exact hi₀ (hc i₀ h)
        have hpos : 0 < ∑ i : n, -((hB.eigenvalues i + ε) * (c i) ^ 2) :=
          Finset.sum_pos' (fun i _ => by
              by_cases hi : hB.eigenvalues i < 0
              · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hgap i hi)) (sq_nonneg (c i)); linarith only [this]
              · rw [hc i hi]; simp)
            ⟨i₀, Finset.mem_univ i₀, by have := mul_neg_of_neg_of_pos (hgap i₀ hi₀P) (sq_pos_of_ne_zero hi₀); linarith only [this]⟩
        rw [Finset.sum_neg_distrib] at hpos; linarith only [hpos]
      rcases hvW with ⟨d, hd, hd_eq⟩
      have hge0 : 0 ≤ eUb c ⬝ᵥ C.mulVec (eUb c) := by
        have hEq : eUb c = eUc d := hd_eq.symm
        rw [hEq, t11_quadForm_spectral C hC (eUc d)]
        have hUc : hC.eigenvectorUnitary.1ᵀ.mulVec (eUc d) = d := eUc.left_inv d
        rw [hUc]
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : ¬ hC.eigenvalues i < 0
        · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
        · rw [hd i hi]; simp
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq VnegB WnnC
    rw [hdisj, finrank_bot, add_zero, hfinV, hfinW] at hdim
    have hle : Module.finrank ℝ (VnegB ⊔ WnnC : Submodule ℝ (n → ℝ)) ≤ Fintype.card n := by
      have := Submodule.finrank_le (VnegB ⊔ WnnC); rwa [Module.finrank_pi] at this
    have hnc : negInertia C hC ≤ Fintype.card n := by
      unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega

end SpectralShiftHelpers

private lemma t11_det_le_factorial_pow {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℤ) (W : ℕ) (hM : ∀ i j, Int.natAbs (M i j) ≤ W) :
    Int.natAbs M.det ≤ (Fintype.card m).factorial * W ^ (Fintype.card m) := by
  have hreal : (Int.natAbs M.det : ℤ) ≤ ((Fintype.card m).factorial : ℤ) * (W : ℤ) ^ (Fintype.card m) := by
    rw [← Int.abs_eq_natAbs, Matrix.det_apply]
    calc |∑ σ : Equiv.Perm m, (Equiv.Perm.sign σ : ℤ) • ∏ i : m, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ : ℤ) • ∏ i : m, M (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm m, (W : ℤ) ^ (Fintype.card m) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have habs : |(Equiv.Perm.sign σ : ℤ) • ∏ i : m, M (σ i) i| = ∏ i : m, |M (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
              rw [h] <;>
              simp only [Units.val_one, Units.val_neg, one_zsmul, neg_zsmul, abs_neg, Finset.abs_prod]
          rw [habs]
          have hgen : ∀ (S : Finset m), ∏ i ∈ S, |M (σ i) i| ≤ (W : ℤ) ^ S.card := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
              have ha_le : |M (σ a) a| ≤ (W : ℤ) := by
                rw [Int.abs_eq_natAbs]; exact_mod_cast hM (σ a) a
              exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          simpa using hgen Finset.univ
      _ = ((Fintype.card m).factorial : ℤ) * (W : ℤ) ^ (Fintype.card m) := by
          simp [Fintype.card_perm]
  exact_mod_cast hreal

private lemma t11_exists_functional_sep {V : Type*} [AddCommGroup V] [Module ℚ V]
    (W : Submodule ℚ V) (y : V) (hy : y ∉ W) :
    ∃ f : V →ₗ[ℚ] ℚ, (∀ w ∈ W, f w = 0) ∧ f y = 1 := by
  rcases Submodule.exists_isCompl W with ⟨K, hK⟩
  have hmem_top : y ∈ W ⊔ K := by rw [hK.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem_top with ⟨r1, hr1, r2, hr2, hr12⟩
  have hr2_ne : r2 ≠ 0 := by
    intro h0; rw [h0, add_zero] at hr12; exact hy (hr12 ▸ hr1)
  rcases Submodule.exists_isCompl (Submodule.span ℚ ({r2} : Set V)) with ⟨K2, hK2⟩
  let e1 : (W × K) ≃ₗ[ℚ] V := Submodule.prodEquivOfIsCompl W K hK
  let e2 : (Submodule.span ℚ ({r2} : Set V) × K2) ≃ₗ[ℚ] V :=
    Submodule.prodEquivOfIsCompl (Submodule.span ℚ ({r2} : Set V)) K2 hK2
  let projK : V →ₗ[ℚ] K := (LinearMap.snd ℚ W K).comp e1.symm.toLinearMap
  let projS : V →ₗ[ℚ] Submodule.span ℚ ({r2} : Set V) :=
    (LinearMap.fst ℚ (Submodule.span ℚ ({r2} : Set V)) K2).comp e2.symm.toLinearMap
  let φ_span : Submodule.span ℚ ({r2} : Set V) →ₗ[ℚ] ℚ :=
    (LinearEquiv.toSpanNonzeroSingleton ℚ V r2 hr2_ne).symm.toLinearMap
  let f : V →ₗ[ℚ] ℚ := φ_span.comp (projS.comp (K.subtype.comp projK))
  have hprojK_W : ∀ w ∈ W, projK w = 0 := by
    intro w hw
    have heq : e1 (⟨w, hw⟩, 0) = w := by simp [e1]
    have hsym : e1.symm w = (⟨w, hw⟩, 0) := e1.symm_apply_eq.mpr heq.symm
    simp [projK, hsym]
  have hprojK_r2 : projK r2 = ⟨r2, hr2⟩ := by
    have heq : e1 (0, ⟨r2, hr2⟩) = r2 := by simp [e1]
    have hsym : e1.symm r2 = (0, ⟨r2, hr2⟩) := e1.symm_apply_eq.mpr heq.symm
    simp [projK, hsym]
  have hr2_span : r2 ∈ Submodule.span ℚ ({r2} : Set V) := Submodule.subset_span rfl
  have hprojS_r2 : projS r2 = ⟨r2, hr2_span⟩ := by
    have heq : e2 (⟨r2, hr2_span⟩, 0) = r2 := by simp [e2]
    have hsym : e2.symm r2 = (⟨r2, hr2_span⟩, 0) := e2.symm_apply_eq.mpr heq.symm
    simp [projS, hsym]
  refine ⟨f, fun w hw => by simp [f, hprojK_W w hw], ?_⟩
  rw [← hr12, map_add]
  have hf1 : f r1 = 0 := by simp [f, hprojK_W r1 hr1]
  have hf2 : f r2 = 1 := by
    simp only [f, LinearMap.comp_apply, hprojK_r2, Submodule.coe_subtype, hprojS_r2]
    change (LinearEquiv.toSpanNonzeroSingleton ℚ V r2 hr2_ne).symm ⟨r2, hr2_span⟩ = 1
    apply (LinearEquiv.toSpanNonzeroSingleton ℚ V r2 hr2_ne).injective
    ext
    simp
  rw [hf1, hf2, zero_add]

private lemma t11_rat_solution_exists {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k]
    (M : Matrix m k ℚ) (rhs : m → ℚ)
    (hreal : ∃ v : k → ℝ, (M.map (Rat.cast : ℚ → ℝ)).mulVec v = fun i => (rhs i : ℝ)) :
    ∃ z : k → ℚ, M.mulVec z = rhs := by
  by_contra hno
  have hnotmem : rhs ∉ LinearMap.range M.mulVecLin := fun ⟨z, hz⟩ => hno ⟨z, hz⟩
  rcases t11_exists_functional_sep (LinearMap.range M.mulVecLin) rhs hnotmem with ⟨f, hfW, hf_rhs⟩
  let w : m → ℚ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ u : m → ℚ, f u = w ⬝ᵥ u := by
    intro u
    have hu : u = ∑ i : m, u i • Pi.single i (1 : ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hwM : Mᵀ.mulVec w = 0 := by
    funext j
    have h1 : f (M.mulVec (Pi.single j 1)) = 0 := hfW _ ⟨Pi.single j 1, rfl⟩
    rw [hf_eq] at h1
    have h2 : w ⬝ᵥ M.mulVec (Pi.single j 1) = (Mᵀ.mulVec w) j := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      unfold dotProduct
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← h2]; exact h1
  have hwrhs : w ⬝ᵥ rhs = 1 := by rw [← hf_eq rhs, hf_rhs]
  rcases hreal with ⟨v, hv⟩
  let wR : m → ℝ := fun i => (w i : ℝ)
  have hwR_rhs : wR ⬝ᵥ (fun i => (rhs i : ℝ)) = 1 := by
    have : wR ⬝ᵥ (fun i => (rhs i : ℝ)) = ((w ⬝ᵥ rhs : ℚ) : ℝ) := by
      unfold dotProduct; push_cast; rfl
    rw [this, hwrhs]; norm_num
  have hwR_M : (M.map (Rat.cast : ℚ → ℝ))ᵀ.mulVec wR = 0 := by
    funext j
    have h0 := congrFun hwM j
    have : ((M.map (Rat.cast : ℚ → ℝ))ᵀ.mulVec wR) j = (((Mᵀ.mulVec w) j : ℚ) : ℝ) := by
      unfold Matrix.mulVec dotProduct; push_cast; rfl
    rw [this, h0]; simp
  have hzero : wR ⬝ᵥ (fun i => (rhs i : ℝ)) = 0 := by
    rw [← hv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hwR_M, zero_dotProduct]
  linarith only [hwR_rhs, hzero]

private lemma t11_cramer_rat_denom {m : Type*} [Fintype m] [DecidableEq m]
    (Mint : Matrix m m ℤ) (rhsInt : m → ℤ) (W : ℕ)
    (hM : ∀ i j, Int.natAbs (Mint i j) ≤ W)
    (hreal : ∃ v : m → ℝ, (Mint.map (Int.cast : ℤ → ℝ)).mulVec v = fun i => (rhsInt i : ℝ))
    (j₀ : m)
    (hunique : ∀ z : m → ℚ, (Mint.map (Int.cast : ℤ → ℚ)).mulVec z = (fun i => (rhsInt i : ℚ)) →
      (z j₀ : ℝ) = Classical.choose hreal j₀)
    (hne0 : Classical.choose hreal j₀ ≠ 0) :
    1 / (((Fintype.card m).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card m))) ≤
      |Classical.choose hreal j₀| := by
  classical
  let MQ : Matrix m m ℚ := Mint.map (Int.cast : ℤ → ℚ)
  let rhsQ : m → ℚ := fun i => (rhsInt i : ℚ)
  have hMQ_real : MQ.map (Rat.cast : ℚ → ℝ) = Mint.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [MQ]
  have hrat_ex : ∃ z : m → ℚ, MQ.mulVec z = rhsQ :=
    t11_rat_solution_exists MQ rhsQ (by
      rcases hreal with ⟨v, hv⟩
      exact ⟨v, by rw [hMQ_real]; simpa [rhsQ] using hv⟩)
  -- Pick minimal-support rational solution via well-founded minimization on support card
  let P : ℕ → Prop := fun s => ∃ z : m → ℚ, MQ.mulVec z = rhsQ ∧ (Finset.univ.filter (fun j => z j ≠ 0)).card = s
  have hP_ex : ∃ s, P s := by
    rcases hrat_ex with ⟨z, hz⟩
    exact ⟨_, z, hz, rfl⟩
  let sMin := Nat.find hP_ex
  rcases Nat.find_spec hP_ex with ⟨z, hz_sol, hz_card⟩
  let K : Finset m := Finset.univ.filter (fun j => z j ≠ 0)
  have hlinind : LinearIndependent ℚ (fun j : K => fun i : m => MQ i j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot0
    push Not at hnot0
    rcases hnot0 with ⟨j₁, hj₁⟩
    let t : ℚ := z j₁.1 / c j₁
    let z' : m → ℚ := fun j => if hj : j ∈ K then z j - t * c ⟨j, hj⟩ else 0
    have hz'_sol : MQ.mulVec z' = rhsQ := by
      funext i
      have hlin : ∑ j : K, c j * MQ i j.1 = 0 := by
        have := congrFun hc i
        simpa [Finset.sum_apply, smul_eq_mul] using this
      have hMQz : (MQ.mulVec z) i = ∑ j : K, MQ i j.1 * z j.1 := by
        unfold Matrix.mulVec dotProduct
        rw [Finset.sum_coe_sort K (fun j => MQ i j * z j)]
        symm
        refine Finset.sum_subset (Finset.subset_univ K) fun j _ hj => ?_
        have hj0 : z j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hj0]
      have hMQz' : (MQ.mulVec z') i = ∑ j : K, MQ i j.1 * (z j.1 - t * c j) := by
        unfold Matrix.mulVec dotProduct
        have hsub : ∑ j : m, MQ i j * z' j = ∑ j ∈ K, MQ i j * z' j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ K) fun j _ hj => ?_
          simp [z', hj]
        rw [hsub, ← Finset.sum_coe_sort K (fun j => MQ i j * z' j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [z', j.2]
      rw [hMQz']
      have hdiff : ∑ j : K, MQ i j.1 * (z j.1 - t * c j) =
          (∑ j : K, MQ i j.1 * z j.1) - t * (∑ j : K, c j * MQ i j.1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff, hlin, mul_zero, sub_zero, ← hMQz, hz_sol]
    have hK'_sub : Finset.univ.filter (fun j => z' j ≠ 0) ⊂ K := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₁.1, j₁.2, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, z', j₁.2, ↓reduceDIte, t]
        field_simp [hj₁]
        ring
      · intro j hj
        by_contra hjK
        have := (Finset.mem_filter.mp hj).2
        simp [z', hjK] at this
    have hlt : (Finset.univ.filter (fun j => z' j ≠ 0)).card < Nat.find hP_ex := by
      rw [← hz_card]; exact Finset.card_lt_card hK'_sub
    exact Nat.find_min hP_ex hlt ⟨z', hz'_sol, rfl⟩
  have hj₀_mem : j₀ ∈ K := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j₀, ?_⟩
    intro h0
    have heq := hunique z hz_sol
    rw [h0, Rat.cast_zero] at heq
    exact hne0 heq.symm
  -- Find a |K|-element row subset R with invertible M_{R, K}
  have hrow_span : Submodule.span ℚ (Set.range (fun i : m => fun j : K => MQ i j.1)) = ⊤ := by
    by_contra hne_top
    have hex_not : ∃ u : K → ℚ, u ∉ Submodule.span ℚ (Set.range (fun i : m => fun j : K => MQ i j.1)) := by
      by_contra hall; push Not at hall
      apply hne_top; rw [eq_top_iff]; intro u _; exact hall u
    rcases hex_not with ⟨u, hu⟩
    rcases t11_exists_functional_sep _ u hu with ⟨g, hgW, hgu⟩
    let c : K → ℚ := fun j => g (Pi.single j 1)
    have hg_eq : ∀ v : K → ℚ, g v = c ⬝ᵥ v := by
      intro v
      have hv : v = ∑ j : K, v j • Pi.single j (1 : ℚ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [hg_eq, h0, zero_dotProduct] at hgu
      norm_num at hgu
    have hcomb0 : ∑ j : K, c j • (fun i : m => MQ i j.1) = 0 := by
      funext i
      have hgi : g (fun j : K => MQ i j.1) = 0 := hgW _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hg_eq] at hgi
      simpa [Finset.sum_apply, smul_eq_mul, dotProduct] using hgi
    exact hc_ne (funext fun j => Fintype.linearIndependent_iff.mp hlinind c hcomb0 j)
  obtain ⟨Rset, hRsub, hRspan, hRlin⟩ :=
    exists_linearIndependent ℚ (Set.range (fun i : m => fun j : K => MQ i j.1))
  -- Map each element of Rset back to an index in m
  let pickRow : Rset → m := fun r => Classical.choose (hRsub r.2)
  have hpick_spec : ∀ r : Rset, (fun j : K => MQ (pickRow r) j.1) = r.1 :=
    fun r => Classical.choose_spec (hRsub r.2)
  have hpick_inj : Function.Injective pickRow := by
    intro r₁ r₂ heq
    apply Subtype.ext
    rw [← hpick_spec r₁, ← hpick_spec r₂, heq]
  have hR_fin : Rset.Finite := (Set.finite_range _).subset hRsub
  let _ : Fintype Rset := hR_fin.fintype
  have hR_card : Fintype.card Rset = Fintype.card K := by
    have hbasis : Module.Basis Rset ℚ (K → ℚ) :=
      Module.Basis.mk hRlin (by rw [Subtype.range_coe, hRspan, hrow_span])
    have := Module.finrank_eq_card_basis hbasis
    simpa [Module.finrank_pi] using this.symm
  let eRK : Rset ≃ K := Fintype.equivOfCardEq hR_card
  let subInt : Matrix K K ℤ := Matrix.of fun a b => Mint (pickRow (eRK.symm a)) b.1
  let subQ : Matrix K K ℚ := subInt.map (Int.cast : ℤ → ℚ)
  have hsubQ_rows : LinearIndependent ℚ (fun a : K => subQ a) := by
    have hlin' : LinearIndependent ℚ (fun r : Rset => r.1) := hRlin
    have hcomp := hlin'.comp eRK.symm eRK.symm.injective
    convert hcomp using 1
    funext a j
    simp only [subQ, subInt, Matrix.map_apply, Matrix.of_apply, Function.comp_apply]
    exact congrFun (hpick_spec (eRK.symm a)) j
  have hdetQ_ne : subQ.det ≠ 0 := by
    have hdet_t : subQᵀ.det ≠ 0 := by
      intro h0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv0, hMv⟩
      have hcomb : ∑ a : K, v a • subQ a = 0 := by
        funext j
        have := congrFun hMv j
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using this
      exact hv0 (funext fun a => Fintype.linearIndependent_iff.mp hsubQ_rows v hcomb a)
    rw [Matrix.det_transpose] at hdet_t
    exact hdet_t
  have hdetInt_ne : subInt.det ≠ 0 := by
    intro h0
    apply hdetQ_ne
    have : subQ.det = (subInt.det : ℚ) := by
      dsimp only [subQ]
      exact (RingHom.map_det (Int.castRingHom ℚ) subInt).symm
    rw [this, h0]; simp
  let zK : K → ℚ := fun j => z j.1
  let rhsK : K → ℚ := fun a => rhsQ (pickRow (eRK.symm a))
  have hsub_sol : subQ.mulVec zK = rhsK := by
    funext a
    have hrow := congrFun hz_sol (pickRow (eRK.symm a))
    dsimp only [rhsK]
    rw [← hrow]
    unfold Matrix.mulVec dotProduct
    have heq_sum : ∑ j : K, subQ a j * zK j = ∑ j : K, MQ (pickRow (eRK.symm a)) j.1 * z j.1 := by
      refine Finset.sum_congr rfl fun j _ => by simp [subQ, subInt, zK, MQ]
    rw [heq_sum, Finset.sum_coe_sort K (fun j => MQ (pickRow (eRK.symm a)) j * z j)]
    refine Finset.sum_subset (Finset.subset_univ K) fun j _ hj => ?_
    have hj0 : z j = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    simp [hj0]
  have hcramer_vec : subQ.cramer rhsK = subQ.det • zK := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hsub_sol, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcramer := congrFun hcramer_vec ⟨j₀, hj₀_mem⟩
  rw [Pi.smul_apply, smul_eq_mul] at hcramer
  -- hcramer : subQ.cramer rhsK ⟨j₀, hj₀_mem⟩ = subQ.det * z j₀
  let rhsIntK : K → ℤ := fun a => rhsInt (pickRow (eRK.symm a))
  have hnum_int : subQ.cramer rhsK ⟨j₀, hj₀_mem⟩ = ((subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ : ℤ) : ℚ) := by
    simp only [Matrix.cramer_apply, subQ, rhsK, rhsQ, rhsIntK]
    have hupd : (subInt.map (Int.cast : ℤ → ℚ)).updateCol ⟨j₀, hj₀_mem⟩ (fun a => (rhsInt (pickRow (eRK.symm a)) : ℚ)) =
        (subInt.updateCol ⟨j₀, hj₀_mem⟩ (fun a => rhsInt (pickRow (eRK.symm a)))).map (Int.cast : ℤ → ℚ) := by
      ext a b; by_cases hb : b = ⟨j₀, hj₀_mem⟩ <;> simp [hb]
    rw [hupd]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  have hden_int : subQ.det = (subInt.det : ℚ) := by
    dsimp only [subQ]; exact (RingHom.map_det (Int.castRingHom ℚ) subInt).symm
  have hprod_int : (subInt.det : ℚ) * z j₀ = (subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ : ℚ) := by
    rw [← hden_int, ← hcramer, hnum_int]
  have hnum_ne0 : subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hprod_int
    rcases mul_eq_zero.mp hprod_int with hd | hz0
    · exact hdetInt_ne (Int.cast_eq_zero.mp hd)
    · have := hunique z hz_sol
      rw [hz0, Rat.cast_zero] at this
      exact hne0 this.symm
  have hnum_ge1 : (1 : ℝ) ≤ |(subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ : ℝ)| := by
    have : (1 : ℤ) ≤ |subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩| := Int.one_le_abs hnum_ne0
    exact_mod_cast this
  have hdet_bnd : |(subInt.det : ℝ)| ≤ ((Fintype.card m).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card m)) := by
    have h1 := t11_det_le_factorial_pow subInt W (fun a b => hM (pickRow (eRK.symm a)) b.1)
    have hK_le : Fintype.card K ≤ Fintype.card m := by
      simpa [Fintype.card_coe] using Finset.card_le_univ K
    have hW_ge1 : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      subst hW0
      apply hdetInt_ne
      have hzero : subInt = 0 := by
        ext a b
        have := hM (pickRow (eRK.symm a)) b.1
        simp only [subInt, Matrix.of_apply, Matrix.zero_apply]
        omega
      have _ : Nonempty K := ⟨⟨j₀, hj₀_mem⟩⟩
      rw [hzero, Matrix.det_zero]
    have h2 : (Fintype.card K).factorial * W ^ (Fintype.card K) ≤
        (Fintype.card m).factorial * W ^ (Fintype.card m) :=
      Nat.mul_le_mul (Nat.factorial_le hK_le) (Nat.pow_le_pow_right hW_ge1 hK_le)
    have h3 : (Int.natAbs subInt.det : ℝ) ≤
        ((Fintype.card m).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card m)) := by
      exact_mod_cast le_trans h1 h2
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact h3
  have hprod_real : |(subInt.det : ℝ)| * |Classical.choose hreal j₀| =
      |(subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ : ℝ)| := by
    rw [← hunique z hz_sol, ← abs_mul]
    have heq : (subInt.det : ℝ) * (z j₀ : ℝ) = (subInt.cramer rhsIntK ⟨j₀, hj₀_mem⟩ : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hprod_int
      simpa using this
    rw [heq]
  have hdet_pos : 0 < |(subInt.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdetInt_ne)
  have hden_pos : 0 < ((Fintype.card m).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card m)) :=
    lt_of_lt_of_le hdet_pos hdet_bnd
  rw [div_le_iff₀ hden_pos]
  nlinarith only [hnum_ge1, hdet_bnd, hprod_real, abs_nonneg (Classical.choose hreal j₀)]

theorem t11_integer_perturbation_and_cramer_face_stationarity
    {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 1 ≤ Fintype.card n)
    (Bint : Matrix n n ℤ) (hBsym : Bintᵀ = Bint)
    (W : ℕ) (hW : 1 ≤ W) (hBbound : ∀ i j, Int.natAbs (Bint i j) ≤ W) :
    let N : ℕ := Fintype.card n
    let B : Matrix n n ℝ := Bint.map (Int.cast : ℤ → ℝ)
    let D₀ : ℝ := ((N + 1).factorial : ℝ) * (((N * W : ℕ) : ℝ) ^ (N + 1))
    let ε : ℝ := 1 / (2 * D₀)
    let C : Matrix n n ℝ := B + ε • (1 : Matrix n n ℝ)
    (∀ S : Finset n, S.Nonempty →
      (C.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0) ∧
    symNegInertia C = symNegInertia B ∧
    (IsStrictlyCopositive B → IsStrictlyCopositive C) ∧
    (∀ p : n → ℝ, p ∈ stdSimplex n →
      (∀ x ∈ stdSimplex n, p ⬝ᵥ B.mulVec p ≤ x ⬝ᵥ B.mulVec x) →
      let lam : ℝ := p ⬝ᵥ B.mulVec p
      (∀ i, p i ≠ 0 → (B.mulVec p) i = lam) ∧
      (lam ≠ 0 → 1 / (((N + 1).factorial : ℝ) * ((W : ℝ) ^ (N + 1))) ≤ |lam|) ∧
      (lam < 0 → p ⬝ᵥ C.mulVec p ≤ -(1 / (2 * D₀)))) := by
  dsimp only
  set N : ℕ := Fintype.card n
  set B : Matrix n n ℝ := Bint.map (Int.cast : ℤ → ℝ)
  set D₀nat : ℕ := (N + 1).factorial * (N * W) ^ (N + 1)
  set D₀ : ℝ := ((N + 1).factorial : ℝ) * (((N * W : ℕ) : ℝ) ^ (N + 1))
  set ε : ℝ := 1 / (2 * D₀)
  set C : Matrix n n ℝ := B + ε • (1 : Matrix n n ℝ)
  have hD₀_eq : D₀ = (D₀nat : ℝ) := by dsimp only [D₀, D₀nat]; push_cast; rfl
  have hD₀nat_ge2 : 2 ≤ D₀nat := by
    have hfac : 2 ≤ (N + 1).factorial := by
      have h2 : 2 ≤ N + 1 := by omega
      exact le_trans (by norm_num : 2 ≤ Nat.factorial 2) (Nat.factorial_le h2)
    have hpow : 1 ≤ (N * W) ^ (N + 1) := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    dsimp only [D₀nat]; nlinarith
  have hD₀_pos : 0 < D₀ := by rw [hD₀_eq]; exact_mod_cast (by omega : 0 < D₀nat)
  have hε_pos : 0 < ε := div_pos (by norm_num) (by linarith only [hD₀_pos])
  have hB_herm : B.IsHermitian := by
    ext i j
    simp only [B, Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply]
    have := congrFun (congrFun hBsym i) j
    simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) this
  have hC_herm : C.IsHermitian := by
    ext i j
    simp only [C, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hBij : B j i = B i j := by
      have := congrFun (congrFun hB_herm i) j
      simpa [Matrix.conjTranspose_apply] using this
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, hBij]
  have hsymB : symPart B = B := by
    ext i j
    have hBij : B j i = B i j := by
      have := congrFun (congrFun hB_herm i) j
      simpa [Matrix.conjTranspose_apply] using this
    simp [symPart, hBij]; ring
  have hsymC : symPart C = C := by
    ext i j
    have hCij : C j i = C i j := by
      have := congrFun (congrFun hC_herm i) j
      simpa [Matrix.conjTranspose_apply] using this
    simp [symPart, hCij]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: every nonempty principal submatrix of C is nonsingular
    intro S hSne hdet0
    let BS_int : Matrix S S ℤ := Bint.submatrix (fun i : S => i.1) (fun j : S => j.1)
    let BS_R : Matrix S S ℝ := B.submatrix (fun i : S => i.1) (fun j : S => j.1)
    let CS_R : Matrix S S ℝ := C.submatrix (fun i : S => i.1) (fun j : S => j.1)
    have hCS_eq : CS_R = -(((-ε) • (1 : Matrix S S ℝ)) - BS_R) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [CS_R, BS_R, C, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply_eq, Matrix.add_apply, smul_eq_mul]
        ring
      · have hne : i.1 ≠ j.1 := fun heq => h (Subtype.ext heq)
        simp [CS_R, BS_R, C, h, hne]
    have hdet_char : (BS_int.charpoly.map (Int.castRingHom ℝ)).eval (-ε) = 0 := by
      have hmap : BS_int.charpoly.map (Int.castRingHom ℝ) = BS_R.charpoly :=
        (Matrix.charpoly_map BS_int (Int.castRingHom ℝ)).symm
      rw [hmap]
      have heval : BS_R.charpoly.eval (-ε) = (((-ε) • (1 : Matrix S S ℝ)) - BS_R).det := by
        rw [Matrix.charpoly]
        change (Polynomial.evalRingHom (-ε)) BS_R.charmatrix.det = _
        rw [RingHom.map_det]
        congr 1; ext i j
        by_cases h : i = j <;> simp [Matrix.charmatrix, h]
      rw [heval]
      have hdet_neg : CS_R.det = (-1 : ℝ) ^ Fintype.card S * (((-ε) • (1 : Matrix S S ℝ)) - BS_R).det := by
        rw [hCS_eq, Matrix.det_neg]
      rw [hdet0] at hdet_neg
      have hpow_ne : ((-1 : ℝ) ^ Fintype.card S) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp hdet_neg.symm).resolve_left hpow_ne
    let q : ℚ := -(1 / (2 * (D₀nat : ℚ)))
    have hq_cast : (q : ℝ) = -ε := by
      dsimp only [q, ε]; rw [hD₀_eq]; push_cast; ring
    have hq_aeval : Polynomial.aeval q BS_int.charpoly = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      apply (Rat.cast_injective (α := ℝ))
      rw [Rat.cast_zero, ← hdet_char, ← hq_cast]
      have hcomp : BS_int.charpoly.map (Int.castRingHom ℝ) =
          (BS_int.charpoly.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) := by
        rw [Polynomial.map_map]; congr 1
      rw [hcomp]
      exact (Polynomial.eval_map_apply (Rat.castHom ℝ) q).symm
    have hmonic : BS_int.charpoly.Monic := Matrix.charpoly_monic BS_int
    have hq_isInt : IsLocalization.IsInteger ℤ q :=
      isInteger_of_is_root_of_monic hmonic hq_aeval
    rcases hq_isInt with ⟨k, hk⟩
    have hq_eq_k : q = (k : ℚ) := hk.symm
    have hq_lt0 : q < 0 := by
      dsimp only [q]
      have : (0 : ℚ) < 2 * (D₀nat : ℚ) := by exact_mod_cast (by omega : 0 < 2 * D₀nat)
      linarith [div_pos (by norm_num : (0 : ℚ) < 1) this]
    have hq_gt_m1 : -1 < q := by
      dsimp only [q]
      have h4 : (4 : ℚ) ≤ 2 * (D₀nat : ℚ) := by exact_mod_cast (by omega : 4 ≤ 2 * D₀nat)
      have : (1 : ℚ) / (2 * (D₀nat : ℚ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      linarith only [this]
    have hk_lt0 : k < 0 := by exact_mod_cast (hq_eq_k ▸ hq_lt0)
    have hk_gt : -1 < k := by exact_mod_cast (hq_eq_k ▸ hq_gt_m1)
    omega
  · -- Part 2: symNegInertia C = symNegInertia B
    have hgap : ∀ i : n, hB_herm.eigenvalues i < 0 → hB_herm.eigenvalues i + ε < 0 := by
      intro i₀ hi₀_neg
      have hi₀_ne : hB_herm.eigenvalues i₀ ≠ 0 := ne_of_lt hi₀_neg
      -- Every eigenvalue satisfies |μ| ≤ N * W
      have heig_le : ∀ i : n, |hB_herm.eigenvalues i| ≤ (N : ℝ) * (W : ℝ) := by
        intro i
        let u : n → ℝ := fun j => (hB_herm.eigenvectorBasis i) j
        have hu_norm : ∑ j : n, (u j) ^ 2 = 1 := by
          have h1 := hB_herm.eigenvectorBasis.orthonormal.1 i
          rw [EuclideanSpace.norm_eq] at h1
          have hsq : (Real.sqrt (∑ j : n, ‖(hB_herm.eigenvectorBasis i) j‖ ^ 2)) ^ 2 = 1 ^ 2 :=
            congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), one_pow] at hsq
          simpa [u, Real.norm_eq_abs, sq_abs] using hsq
        have hu_ne : ∃ j : n, u j ≠ 0 := by
          by_contra hall; push Not at hall
          simp only [hall, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero] at hu_norm
          norm_num at hu_norm
        have hne_univ : (Finset.univ : Finset n).Nonempty := by
          rcases hu_ne with ⟨j, _⟩; exact ⟨j, Finset.mem_univ j⟩
        rcases Finset.exists_max_image Finset.univ (fun j => |u j|) hne_univ with ⟨j₀, _, hj₀_max⟩
        have huj₀_pos : 0 < |u j₀| := by
          rcases hu_ne with ⟨j, hj⟩
          exact lt_of_lt_of_le (abs_pos.mpr hj) (hj₀_max j (Finset.mem_univ j))
        have hmul := congrFun (hB_herm.mulVec_eigenvectorBasis i) j₀
        have hmul' : (B.mulVec u) j₀ = hB_herm.eigenvalues i * u j₀ := by
          simpa [u, Pi.smul_apply, smul_eq_mul] using hmul
        have htri : |hB_herm.eigenvalues i| * |u j₀| ≤ (N : ℝ) * (W : ℝ) * |u j₀| := by
          rw [← abs_mul, ← hmul']
          unfold Matrix.mulVec dotProduct
          calc |∑ j : n, B j₀ j * u j|
              ≤ ∑ j : n, |B j₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : n, (W : ℝ) * |u j₀| := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have hBj : |B j₀ j| ≤ (W : ℝ) := by
                  simp only [B, Matrix.map_apply]
                  rw [← Int.cast_abs, Int.abs_eq_natAbs]
                  exact_mod_cast hBbound j₀ j
                exact mul_le_mul hBj (hj₀_max j (Finset.mem_univ j)) (abs_nonneg _) (by positivity)
            _ = (N : ℝ) * (W : ℝ) * |u j₀| := by simp [N, mul_assoc]
        nlinarith only [htri, huj₀_pos]
      -- Product of nonzero eigenvalues has magnitude ≥ 1
      let Z : Finset n := Finset.univ.filter (fun i => hB_herm.eigenvalues i = 0)
      let NZ : Finset n := Finset.univ.filter (fun i => hB_herm.eigenvalues i ≠ 0)
      have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ NZ, |hB_herm.eigenvalues i| := by
        have hchar : B.charpoly =
            Polynomial.X ^ Z.card * ∏ i ∈ NZ, (Polynomial.X - Polynomial.C (hB_herm.eigenvalues i)) := by
          rw [hB_herm.charpoly_eq]
          have hdisj : Disjoint Z NZ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion : Z ∪ NZ = Finset.univ := by
            ext i; simp only [Z, NZ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h : hB_herm.eigenvalues i = 0 <;> simp [h]
          rw [← hunion, Finset.prod_union hdisj]
          congr 1
          calc ∏ i ∈ Z, (Polynomial.X - Polynomial.C (hB_herm.eigenvalues i))
              = ∏ _i ∈ Z, Polynomial.X := by
                refine Finset.prod_congr rfl fun i hi => ?_
                simp [(Finset.mem_filter.mp hi).2]
            _ = Polynomial.X ^ Z.card := by simp
        have hcoeff_eq : B.charpoly.coeff Z.card = ∏ i ∈ NZ, (-hB_herm.eigenvalues i) := by
          rw [hchar, Polynomial.coeff_X_pow_mul']
          simp only [le_refl, ↓reduceIte, Nat.sub_self]
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun i _ => by simp
        have hmap : B.charpoly = Bint.charpoly.map (Int.castRingHom ℝ) :=
          Matrix.charpoly_map Bint (Int.castRingHom ℝ)
        have hint_eq : ((Bint.charpoly.coeff Z.card : ℤ) : ℝ) = ∏ i ∈ NZ, (-hB_herm.eigenvalues i) := by
          rw [← hcoeff_eq, hmap, Polynomial.coeff_map]; simp
        have hint_ne : Bint.charpoly.coeff Z.card ≠ 0 := by
          intro h0
          rw [h0, Int.cast_zero] at hint_eq
          have hprod0 := Finset.prod_eq_zero_iff.mp hint_eq.symm
          rcases hprod0 with ⟨i, hi, hi0⟩
          exact (Finset.mem_filter.mp hi).2 (neg_eq_zero.mp hi0)
        have h1 : (1 : ℝ) ≤ |(Bint.charpoly.coeff Z.card : ℝ)| := by
          have : (1 : ℤ) ≤ |Bint.charpoly.coeff Z.card| := Int.one_le_abs hint_ne
          exact_mod_cast this
        rw [hint_eq, Finset.abs_prod] at h1
        simpa [abs_neg] using h1
      have hi₀_NZ : i₀ ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_ne⟩
      have hprod_split : ∏ i ∈ NZ, |hB_herm.eigenvalues i| =
          |hB_herm.eigenvalues i₀| * ∏ i ∈ NZ.erase i₀, |hB_herm.eigenvalues i| :=
        (Finset.mul_prod_erase NZ (fun i => |hB_herm.eigenvalues i|) hi₀_NZ).symm
      have herase_le : ∏ i ∈ NZ.erase i₀, |hB_herm.eigenvalues i| ≤ ((N : ℝ) * (W : ℝ)) ^ (N - 1) := by
        have h1 : ∀ (S : Finset n), ∏ i ∈ S, |hB_herm.eigenvalues i| ≤ ((N : ℝ) * (W : ℝ)) ^ S.card := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (heig_le a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        have hNW_ge1 : (1 : ℝ) ≤ (N : ℝ) * (W : ℝ) := by
          have : 1 ≤ N * W := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        have hcard_er : (NZ.erase i₀).card ≤ N - 1 := by
          have hNZ_le : NZ.card ≤ N := by simpa [N] using Finset.card_le_univ NZ
          have hcard_sub : (NZ.erase i₀).card = NZ.card - 1 := Finset.card_erase_of_mem hi₀_NZ
          omega
        exact le_trans (h1 (NZ.erase i₀)) (pow_le_pow_right₀ hNW_ge1 hcard_er)
      have hNW_pos : (0 : ℝ) < (N : ℝ) * (W : ℝ) := by
        have : 0 < N * W := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
      have habs_lb : 1 ≤ |hB_herm.eigenvalues i₀| * ((N : ℝ) * (W : ℝ)) ^ (N - 1) := by
        rw [hprod_split] at hprod_ge1
        have hmul := mul_le_mul_of_nonneg_left herase_le (abs_nonneg (hB_herm.eigenvalues i₀))
        linarith only [hprod_ge1, hmul]
      have hD₀_gt : ((N : ℝ) * (W : ℝ)) ^ (N - 1) < 2 * D₀ := by
        have hNW_ge1 : (1 : ℝ) ≤ (N : ℝ) * (W : ℝ) := by
          have : 1 ≤ N * W := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
        have hpow_le : ((N : ℝ) * (W : ℝ)) ^ (N - 1) ≤ (((N * W : ℕ) : ℝ)) ^ (N + 1) := by
          push_cast
          exact pow_le_pow_right₀ hNW_ge1 (by omega)
        have hfac_ge2 : (2 : ℝ) ≤ ((N + 1).factorial : ℝ) := by
          have h2 : 2 ≤ (N + 1).factorial :=
            le_trans (by norm_num : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
          exact_mod_cast h2
        have hpow_pos : (0 : ℝ) < (((N * W : ℕ) : ℝ)) ^ (N + 1) := by
          push_cast; exact pow_pos hNW_pos _
        dsimp only [D₀]
        nlinarith only [hpow_le, hfac_ge2, hpow_pos]
      have hε_lt : ε < |hB_herm.eigenvalues i₀| := by
        dsimp only [ε]
        have hpow_pos : 0 < ((N : ℝ) * (W : ℝ)) ^ (N - 1) := pow_pos hNW_pos _
        have h1 : 1 / (2 * D₀) < 1 / ((N : ℝ) * (W : ℝ)) ^ (N - 1) :=
          one_div_lt_one_div_of_lt hpow_pos hD₀_gt
        have h2 : 1 / ((N : ℝ) * (W : ℝ)) ^ (N - 1) ≤ |hB_herm.eigenvalues i₀| := by
          rw [div_le_iff₀ hpow_pos]; linarith only [habs_lb]
        linarith only [h1, h2]
      rw [abs_of_neg hi₀_neg] at hε_lt
      linarith only [hε_lt]
    have hquadC : ∀ v : n → ℝ, v ⬝ᵥ C.mulVec v = v ⬝ᵥ B.mulVec v + ε * (v ⬝ᵥ v) := by
      intro v
      dsimp only [C]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have heq := t11_negInertia_eq_of_shift B hB_herm ε hε_pos hgap C hC_herm hquadC
    unfold symNegInertia
    have h1 : negInertia (symPart C) (symPart_isHermitian C) = negInertia C hC_herm := by
      congr 1
    have h2 : negInertia (symPart B) (symPart_isHermitian B) = negInertia B hB_herm := by
      congr 1
    rw [h1, h2]; exact heq
  · -- Part 3: strict copositivity preserved
    intro hscop y hy0 hyne
    have h1 : 0 < y ⬝ᵥ B.mulVec y := hscop y hy0 hyne
    have h2 : 0 ≤ ε * (y ⬝ᵥ y) := by
      refine mul_nonneg (le_of_lt hε_pos) ?_
      unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hC : y ⬝ᵥ C.mulVec y = y ⬝ᵥ B.mulVec y + ε * (y ⬝ᵥ y) := by
      dsimp only [C]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    linarith only [h1, h2, hC]
  · -- Part 4: face stationarity, Cramer bound, and negative persistence
    intro p hp_simp hp_min
    set lam : ℝ := p ⬝ᵥ B.mulVec p
    have hBt : Bᵀ = B := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB_herm
    have hge_lam : ∀ j : n, lam ≤ (B.mulVec p) j := by
      intro j
      by_contra hlt
      push Not at hlt
      let d : n → ℝ := Pi.single j 1 - p
      have hquad_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
          0 ≤ 2 * t * ((B.mulVec p) j - lam) + t ^ 2 * (d ⬝ᵥ B.mulVec d) := by
        intro t ht0 ht1
        let x : n → ℝ := p + t • d
        have hx_simp : x ∈ stdSimplex n := by
          refine ⟨fun i => ?_, ?_⟩
          · by_cases hi : i = j
            · subst hi; simp only [x, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                Pi.single_eq_same, smul_eq_mul]
              nlinarith only [hp_simp.1 i, ht0, ht1]
            · simp only [x, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
                Pi.single_eq_of_ne hi, smul_eq_mul, zero_sub]
              nlinarith only [hp_simp.1 i, ht0, ht1]
          · have hsum_single : ∑ i : n, (Pi.single j (1 : ℝ) i) = 1 := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hi; simp [Pi.single_eq_of_ne hi]
              · intro h; exact absurd (Finset.mem_univ j) h
            simp only [x, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              hp_simp.2, hsum_single]
            ring
        have hle := hp_min x hx_simp
        have hexp : x ⬝ᵥ B.mulVec x = lam + 2 * t * (d ⬝ᵥ B.mulVec p) + t ^ 2 * (d ⬝ᵥ B.mulVec d) := by
          have hcross : p ⬝ᵥ B.mulVec d = d ⬝ᵥ B.mulVec p := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, dotProduct_comm]
          dsimp only [x, lam]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hcross]
          simp only [smul_eq_mul]; ring
        have hd_dot : d ⬝ᵥ B.mulVec p = (B.mulVec p) j - lam := by
          dsimp only [d, lam]; rw [sub_dotProduct]
          have : (Pi.single j (1 : ℝ)) ⬝ᵥ B.mulVec p = (B.mulVec p) j := by
            unfold dotProduct
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [this]
        rw [hexp, hd_dot] at hle
        linarith only [hle]
      set M : ℝ := |d ⬝ᵥ B.mulVec d| + 1
      have hM_pos : 0 < M := by positivity
      set t : ℝ := min 1 ((lam - (B.mulVec p) j) / M)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) hM_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_M : t * M ≤ lam - (B.mulVec p) j := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have h1 := hquad_t t ht_pos ht_le1
      have hdd : d ⬝ᵥ B.mulVec d ≤ M := le_trans (le_abs_self _) (by dsimp only [M]; linarith)
      have hsq : t ^ 2 * (d ⬝ᵥ B.mulVec d) ≤ t * (lam - (B.mulVec p) j) := by
        have htm : t * (d ⬝ᵥ B.mulVec d) ≤ t * M := mul_le_mul_of_nonneg_left hdd (le_of_lt ht_pos)
        have h2 : t * (t * (d ⬝ᵥ B.mulVec d)) ≤ t * (lam - (B.mulVec p) j) :=
          mul_le_mul_of_nonneg_left (le_trans htm ht_M) (le_of_lt ht_pos)
        linarith only [h2]
      have ht_diff : 0 < t * (lam - (B.mulVec p) j) := mul_pos ht_pos (sub_pos.mpr hlt)
      linarith only [h1, hsq, ht_diff]
    have hstat : ∀ i, p i ≠ 0 → (B.mulVec p) i = lam := by
      intro i hi
      have hsum0 : ∑ j : n, p j * ((B.mulVec p) j - lam) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_simp.2, one_mul]
        change p ⬝ᵥ B.mulVec p - lam = 0
        linarith
      have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ p j * ((B.mulVec p) j - lam) :=
        fun j _ => mul_nonneg (hp_simp.1 j) (sub_nonneg.mpr (hge_lam j))
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
      have hdiff0 := (mul_eq_zero.mp hi0).resolve_left hi
      linarith only [hdiff0]
    have hcramer_lb : lam ≠ 0 → 1 / (((N + 1).factorial : ℝ) * ((W : ℝ) ^ (N + 1))) ≤ |lam| := by
      intro hlam_ne
      let S : Finset n := Finset.univ.filter (fun i => p i ≠ 0)
      let Mint : Matrix (Option S) (Option S) ℤ := Matrix.of fun o₁ o₂ =>
        match o₁, o₂ with
        | some i, some j => Bint i.1 j.1
        | some _, none => -1
        | none, some _ => 1
        | none, none => 0
      let rhsInt : Option S → ℤ := fun o => match o with | none => 1 | some _ => 0
      have hMint_bnd : ∀ o₁ o₂, Int.natAbs (Mint o₁ o₂) ≤ W := by
        intro o₁ o₂
        cases o₁ with
        | none => cases o₂ <;> simp [Mint]; omega
        | some i =>
          cases o₂ with
          | none => simp [Mint]; omega
          | some j => exact hBbound i.1 j.1
      let vReal : Option S → ℝ := fun o => match o with | none => lam | some i => p i.1
      have hv_sol : (Mint.map (Int.cast : ℤ → ℝ)).mulVec vReal = fun o => (rhsInt o : ℝ) := by
        funext o
        cases o with
        | none =>
          unfold Matrix.mulVec dotProduct
          rw [Fintype.sum_option]
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_zero, zero_mul, zero_add,
            Int.cast_one, one_mul, vReal, rhsInt]
          rw [Finset.sum_coe_sort S p]
          rw [Finset.sum_subset (Finset.subset_univ S)]
          · exact hp_simp.2
          · intro j _ hj
            by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        | some i =>
          unfold Matrix.mulVec dotProduct
          rw [Fintype.sum_option]
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_neg, Int.cast_one,
            vReal, rhsInt, Int.cast_zero, neg_mul, one_mul]
          have hsum : ∑ j : S, (Bint i.1 j.1 : ℝ) * p j.1 = (B.mulVec p) i.1 := by
            unfold Matrix.mulVec dotProduct
            simp only [B, Matrix.map_apply]
            rw [Finset.sum_coe_sort S (fun j => (Bint i.1 j : ℝ) * p j)]
            refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
            have hj0 : p j = 0 := by
              by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            simp [hj0]
          rw [hsum, hstat i.1 (Finset.mem_filter.mp i.2).2]
          ring
      have hreal_ex : ∃ v : Option S → ℝ,
          (Mint.map (Int.cast : ℤ → ℝ)).mulVec v = fun o => (rhsInt o : ℝ) := ⟨vReal, hv_sol⟩
      have hunique : ∀ z : Option S → ℚ,
          (Mint.map (Int.cast : ℤ → ℚ)).mulVec z = (fun o => (rhsInt o : ℚ)) →
          (z none : ℝ) = lam := by
        intro z hz
        have hz_row_none : ∑ j : S, (z (some j) : ℝ) = 1 := by
          have h0 := congrFun hz none
          unfold Matrix.mulVec dotProduct at h0
          rw [Fintype.sum_option] at h0
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_zero, zero_mul, zero_add,
            Int.cast_one, one_mul, rhsInt] at h0
          exact_mod_cast h0
        have hz_row_some : ∀ i : S, ∑ j : S, (Bint i.1 j.1 : ℝ) * (z (some j) : ℝ) = (z none : ℝ) := by
          intro i
          have h0 := congrFun hz (some i)
          unfold Matrix.mulVec dotProduct at h0
          rw [Fintype.sum_option] at h0
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_neg, Int.cast_one,
            neg_mul, one_mul, rhsInt, Int.cast_zero] at h0
          have h0r : -(z none : ℝ) + ∑ j : S, (Bint i.1 j.1 : ℝ) * (z (some j) : ℝ) = 0 := by
            exact_mod_cast h0
          linarith only [h0r]
        have hp_sum : ∑ i : S, p i.1 = 1 := by
          rw [Finset.sum_coe_sort S p, Finset.sum_subset (Finset.subset_univ S)]
          · exact hp_simp.2
          · intro j _ hj; by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hstat_S : ∀ j : S, ∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1 = lam := by
          intro j
          have hsum : ∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1 = (B.mulVec p) j.1 := by
            unfold Matrix.mulVec dotProduct
            simp only [B, Matrix.map_apply]
            rw [Finset.sum_coe_sort S (fun i => (Bint j.1 i : ℝ) * p i)]
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
            have hi0 : p i = 0 := by
              by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [hi0]
          rw [hsum, hstat j.1 (Finset.mem_filter.mp j.2).2]
        calc (z none : ℝ) = (∑ i : S, p i.1) * (z none : ℝ) := by rw [hp_sum, one_mul]
          _ = ∑ i : S, p i.1 * (z none : ℝ) := Finset.sum_mul _ _ _
          _ = ∑ i : S, p i.1 * (∑ j : S, (Bint i.1 j.1 : ℝ) * (z (some j) : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hz_row_some i]
          _ = ∑ j : S, (z (some j) : ℝ) * (∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hsym : Bint i.1 j.1 = Bint j.1 i.1 := by
                have := congrFun (congrFun hBsym j.1) i.1
                simpa [Matrix.transpose_apply] using this
              rw [hsym]; ring
          _ = ∑ j : S, (z (some j) : ℝ) * lam := by
              refine Finset.sum_congr rfl fun j _ => by rw [hstat_S j]
          _ = (∑ j : S, (z (some j) : ℝ)) * lam := (Finset.sum_mul _ _ _).symm
          _ = lam := by rw [hz_row_none, one_mul]
      have hchoose_eq : Classical.choose hreal_ex none = lam := by
        have hch_sol := Classical.choose_spec hreal_ex
        -- Same symmetry argument on the chosen real solution
        have hch_none : ∑ j : S, Classical.choose hreal_ex (some j) = 1 := by
          have h0 := congrFun hch_sol none
          unfold Matrix.mulVec dotProduct at h0
          rw [Fintype.sum_option] at h0
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_zero, zero_mul, zero_add,
            Int.cast_one, one_mul, rhsInt] at h0
          exact h0
        have hch_some : ∀ i : S, ∑ j : S, (Bint i.1 j.1 : ℝ) * Classical.choose hreal_ex (some j) =
            Classical.choose hreal_ex none := by
          intro i
          have h0 := congrFun hch_sol (some i)
          unfold Matrix.mulVec dotProduct at h0
          rw [Fintype.sum_option] at h0
          simp only [Matrix.map_apply, Mint, Matrix.of_apply, Int.cast_neg, Int.cast_one,
            neg_mul, one_mul, rhsInt, Int.cast_zero] at h0
          exact (neg_add_eq_zero.mp h0).symm
        have hp_sum : ∑ i : S, p i.1 = 1 := by
          rw [Finset.sum_coe_sort S p, Finset.sum_subset (Finset.subset_univ S)]
          · exact hp_simp.2
          · intro j _ hj; by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hstat_S : ∀ j : S, ∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1 = lam := by
          intro j
          have hsum : ∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1 = (B.mulVec p) j.1 := by
            unfold Matrix.mulVec dotProduct
            simp only [B, Matrix.map_apply]
            rw [Finset.sum_coe_sort S (fun i => (Bint j.1 i : ℝ) * p i)]
            refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
            have hi0 : p i = 0 := by
              by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [hi0]
          rw [hsum, hstat j.1 (Finset.mem_filter.mp j.2).2]
        calc Classical.choose hreal_ex none
            = (∑ i : S, p i.1) * Classical.choose hreal_ex none := by rw [hp_sum, one_mul]
          _ = ∑ i : S, p i.1 * Classical.choose hreal_ex none := Finset.sum_mul _ _ _
          _ = ∑ i : S, p i.1 * (∑ j : S, (Bint i.1 j.1 : ℝ) * Classical.choose hreal_ex (some j)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hch_some i]
          _ = ∑ j : S, Classical.choose hreal_ex (some j) * (∑ i : S, (Bint j.1 i.1 : ℝ) * p i.1) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hsym : Bint i.1 j.1 = Bint j.1 i.1 := by
                have := congrFun (congrFun hBsym j.1) i.1
                simpa [Matrix.transpose_apply] using this
              rw [hsym]; ring
          _ = ∑ j : S, Classical.choose hreal_ex (some j) * lam := by
              refine Finset.sum_congr rfl fun j _ => by rw [hstat_S j]
          _ = (∑ j : S, Classical.choose hreal_ex (some j)) * lam := (Finset.sum_mul _ _ _).symm
          _ = lam := by rw [hch_none, one_mul]
      have hcr := t11_cramer_rat_denom Mint rhsInt W hMint_bnd hreal_ex none
        (fun z hz => by rw [hchoose_eq]; exact hunique z hz)
        (by rw [hchoose_eq]; exact hlam_ne)
      rw [hchoose_eq] at hcr
      have hcard_le : Fintype.card (Option S) ≤ N + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
        exact Nat.add_le_add_right (Finset.card_le_univ S) 1
      have hden_le : ((Fintype.card (Option S)).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card (Option S))) ≤
          ((N + 1).factorial : ℝ) * ((W : ℝ) ^ (N + 1)) := by
        have h1 : (Fintype.card (Option S)).factorial * W ^ (Fintype.card (Option S)) ≤
            (N + 1).factorial * W ^ (N + 1) :=
          Nat.mul_le_mul (Nat.factorial_le hcard_le) (Nat.pow_le_pow_right hW hcard_le)
        exact_mod_cast h1
      have hden_pos : 0 < ((Fintype.card (Option S)).factorial : ℝ) * ((W : ℝ) ^ (Fintype.card (Option S))) := by
        positivity
      exact le_trans (one_div_le_one_div_of_le hden_pos hden_le) hcr
    refine ⟨hstat, hcramer_lb, ?_⟩
    intro hlam_neg
    have hlb := hcramer_lb (ne_of_lt hlam_neg)
    rw [abs_of_neg hlam_neg] at hlb
    have hD_le : ((N + 1).factorial : ℝ) * ((W : ℝ) ^ (N + 1)) ≤ D₀ := by
      dsimp only [D₀]
      have hW_le : (W : ℝ) ≤ ((N * W : ℕ) : ℝ) := by
        have : W ≤ N * W := Nat.le_mul_of_pos_left W (by omega)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW_le _) (by positivity)
    have hinv_le : 1 / D₀ ≤ 1 / (((N + 1).factorial : ℝ) * ((W : ℝ) ^ (N + 1))) :=
      one_div_le_one_div_of_le (by positivity) hD_le
    have hlam_le : lam ≤ -(1 / D₀) := by linarith only [hlb, hinv_le]
    have hp2_le1 : p ⬝ᵥ p ≤ 1 := by
      unfold dotProduct
      have hp_le1 : ∀ i, p i ≤ 1 := fun i =>
        le_trans (Finset.single_le_sum (fun j _ => hp_simp.1 j) (Finset.mem_univ i)) (le_of_eq hp_simp.2)
      calc ∑ i : n, p i * p i
          ≤ ∑ i : n, p i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp_le1 i) (hp_simp.1 i)
        _ = 1 := by simp [hp_simp.2]
    have hCval : p ⬝ᵥ C.mulVec p = lam + ε * (p ⬝ᵥ p) := by
      dsimp only [C, lam]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hCval]
    have hεp : ε * (p ⬝ᵥ p) ≤ ε := by nlinarith only [hε_pos, hp2_le1]
    have hε_half : 1 / (2 * D₀) = (1 / 2) * (1 / D₀) := by ring
    dsimp only [ε] at hεp ⊢
    linarith only [hlam_le, hεp, hε_half]

end StronglyPolyVI
