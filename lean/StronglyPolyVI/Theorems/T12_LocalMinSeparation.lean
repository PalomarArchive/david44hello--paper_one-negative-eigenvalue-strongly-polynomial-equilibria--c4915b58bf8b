-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T12 — Radial-Contraction Local-Min Separation and Non-Isolation on Pullback Simplices
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

section SpectralPullback

private lemma t12_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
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
  rw [Matrix.mulVec_diagonal]
  ring

private def t12_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t12_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t12_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t12_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
    { toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if hi : P i then f ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun c => by
        apply Subtype.ext; funext i
        by_cases hi : P i
        · simp [hi]
        · simp [hi]; exact (c.2 i hi).symm
      right_inv := fun f => by funext ⟨i, hi⟩; simp [hi] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]

private lemma t12_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t12_negInertia_pullback {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian)
    (L : Matrix n m ℝ) (R : Matrix m n ℝ) (hLR : L * R = 1)
    (T : Matrix m m ℝ) (hT : T.IsHermitian)
    (hquad : ∀ w : m → ℝ, w ⬝ᵥ T.mulVec w = (L.mulVec w) ⬝ᵥ S.mulVec (L.mulVec w)) :
    negInertia T hT = negInertia S hS := by
  classical
  set Us : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUs1, hUs2⟩ := t12_unitary_mulVec_equiv S hS
  let eUs : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := Us.mulVec, map_add' := Matrix.mulVec_add Us,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Usᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUs2, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec] }
  set Ut : Matrix m m ℝ := hT.eigenvectorUnitary.1
  obtain ⟨hUt1, hUt2⟩ := t12_unitary_mulVec_equiv T hT
  let eUt : (m → ℝ) ≃ₗ[ℝ] (m → ℝ) :=
    { toFun := Ut.mulVec, map_add' := Matrix.mulVec_add Ut,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Utᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUt2, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUt1, Matrix.one_mulVec] }
  have hR_inj : Function.Injective R.mulVecLin := by
    intro u₁ u₂ h
    have := congrArg L.mulVec h
    simpa [Matrix.mulVec_mulVec, hLR] using this
  have hL_surj : Function.Surjective L.mulVecLin := fun y =>
    ⟨R.mulVec y, by change L.mulVec (R.mulVec y) = y; rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]⟩
  apply le_antisymm
  · let VnegT : Submodule ℝ (m → ℝ) :=
      (t12_coordSub (fun i => hT.eigenvalues i < 0)).map eUt.toLinearMap
    let WnnS : Submodule ℝ (n → ℝ) :=
      (t12_coordSub (fun i => ¬ hS.eigenvalues i < 0)).map eUs.toLinearMap
    let Wpull : Submodule ℝ (m → ℝ) := WnnS.comap L.mulVecLin
    have hfinV : Module.finrank ℝ VnegT = negInertia T hT := by
      rw [LinearEquiv.finrank_map_eq eUt, t12_finrank_coordSub]; rfl
    have hfinWnnS : Module.finrank ℝ WnnS = Fintype.card n - negInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eUs, t12_finrank_coordSub]
      unfold negInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hfinWpull : Fintype.card m - negInertia S hS ≤ Module.finrank ℝ Wpull := by
      let φ : Wpull →ₗ[ℝ] WnnS :=
        L.mulVecLin.restrict (p := Wpull) (q := WnnS) (fun _ hx => hx)
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨y, hy⟩
        rcases hL_surj y with ⟨x, hx⟩
        exact ⟨⟨x, by change L.mulVecLin x ∈ WnnS; rwa [hx]⟩, Subtype.ext hx⟩
      have hker_card : Module.finrank ℝ (LinearMap.ker φ) =
          Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
        let eK : LinearMap.ker φ ≃ₗ[ℝ] LinearMap.ker L.mulVecLin :=
          { toFun := fun x => ⟨x.1.1, by exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
            invFun := fun x =>
              ⟨⟨x.1, by change L.mulVecLin x.1 ∈ WnnS; rw [LinearMap.mem_ker.mp x.2]; exact WnnS.zero_mem⟩,
               Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq eK
      have hrn1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hker_card] at hrn1
      have hrn2 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
      rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrn2
      have hneg_le : negInertia S hS ≤ Fintype.card n := by
        unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    have hdisj : VnegT ⊓ Wpull = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwV, hwW⟩
      rw [Submodule.mem_bot]
      by_contra hw0
      rcases hwV with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hw0 (by simp [h])
      have hlt0 : eUt c ⬝ᵥ T.mulVec (eUt c) < 0 := by
        rw [t12_quadForm_spectral T hT (eUt c)]
        have hUt : hT.eigenvectorUnitary.1ᵀ.mulVec (eUt c) = c := eUt.left_inv c
        rw [hUt]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : hT.eigenvalues i₀ < 0 := by by_contra h; exact hi₀ (hc i₀ h)
        have hpos : 0 < ∑ i : m, -(hT.eigenvalues i * (c i) ^ 2) :=
          Finset.sum_pos' (fun i _ => by
              by_cases hi : hT.eigenvalues i < 0
              · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg (c i)); linarith only [this]
              · rw [hc i hi]; simp)
            ⟨i₀, Finset.mem_univ i₀, by have := mul_neg_of_neg_of_pos hi₀P (sq_pos_of_ne_zero hi₀); linarith only [this]⟩
        rw [Finset.sum_neg_distrib] at hpos; linarith only [hpos]
      rcases hwW with ⟨d, hd, hd_eq⟩
      have hge0 : 0 ≤ eUt c ⬝ᵥ T.mulVec (eUt c) := by
        rw [hquad (eUt c)]
        have hLw : L.mulVec (eUt c) = eUs d := hd_eq.symm
        rw [hLw, t12_quadForm_spectral S hS (eUs d)]
        have hUs : hS.eigenvectorUnitary.1ᵀ.mulVec (eUs d) = d := eUs.left_inv d
        rw [hUs]
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : ¬ hS.eigenvalues i < 0
        · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
        · rw [hd i hi]; simp
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq VnegT Wpull
    rw [hdisj, finrank_bot, add_zero, hfinV] at hdim
    have hle : Module.finrank ℝ (VnegT ⊔ Wpull : Submodule ℝ (m → ℝ)) ≤ Module.finrank ℝ (m → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi] at hle
    have hneg_le : negInertia S hS ≤ Fintype.card m := by
      have hcard_le : Fintype.card n ≤ Fintype.card m := by
        have := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
        rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_pi, Module.finrank_pi] at this
        omega
      have hn_le : negInertia S hS ≤ Fintype.card n := by
        unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
      omega
    omega
  · let VnegS : Submodule ℝ (n → ℝ) :=
      (t12_coordSub (fun i => hS.eigenvalues i < 0)).map eUs.toLinearMap
    let Vpush : Submodule ℝ (m → ℝ) := VnegS.map R.mulVecLin
    let WnnT : Submodule ℝ (m → ℝ) :=
      (t12_coordSub (fun i => ¬ hT.eigenvalues i < 0)).map eUt.toLinearMap
    have hfinVpush : Module.finrank ℝ Vpush = negInertia S hS := by
      have hlin_eq : Module.finrank ℝ Vpush = Module.finrank ℝ VnegS := by
        let eV : VnegS ≃ₗ[ℝ] Vpush :=
          LinearEquiv.ofBijective
            (R.mulVecLin.restrict (p := VnegS) (q := Vpush) (fun x hx => ⟨x, hx, rfl⟩))
            ⟨fun a b h => Subtype.ext (hR_inj (congrArg Subtype.val h)),
             fun ⟨y, ⟨x, hx, hy⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
        exact (LinearEquiv.finrank_eq eV).symm
      rw [hlin_eq, LinearEquiv.finrank_map_eq eUs, t12_finrank_coordSub]; rfl
    have hfinWnnT : Module.finrank ℝ WnnT = Fintype.card m - negInertia T hT := by
      rw [LinearEquiv.finrank_map_eq eUt, t12_finrank_coordSub]
      unfold negInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hdisj : Vpush ⊓ WnnT = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwV, hwW⟩
      rw [Submodule.mem_bot]
      by_contra hw0
      rcases hwV with ⟨v, ⟨c, hc, rfl⟩, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hw0 (by simp [h])
      have hlt0 : R.mulVecLin (eUs c) ⬝ᵥ T.mulVec (R.mulVecLin (eUs c)) < 0 := by
        rw [hquad]
        have hLR_c : L.mulVec (R.mulVecLin (eUs c)) = eUs c := by
          change L.mulVec (R.mulVec (eUs c)) = eUs c
          rw [Matrix.mulVec_mulVec, hLR, Matrix.one_mulVec]
        rw [hLR_c, t12_quadForm_spectral S hS (eUs c)]
        have hUs : hS.eigenvectorUnitary.1ᵀ.mulVec (eUs c) = c := eUs.left_inv c
        rw [hUs]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : hS.eigenvalues i₀ < 0 := by by_contra h; exact hi₀ (hc i₀ h)
        have hpos : 0 < ∑ i : n, -(hS.eigenvalues i * (c i) ^ 2) :=
          Finset.sum_pos' (fun i _ => by
              by_cases hi : hS.eigenvalues i < 0
              · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg (c i)); linarith only [this]
              · rw [hc i hi]; simp)
            ⟨i₀, Finset.mem_univ i₀, by have := mul_neg_of_neg_of_pos hi₀P (sq_pos_of_ne_zero hi₀); linarith only [this]⟩
        rw [Finset.sum_neg_distrib] at hpos; linarith only [hpos]
      rcases hwW with ⟨d, hd, hd_eq⟩
      have hge0 : 0 ≤ R.mulVecLin (eUs c) ⬝ᵥ T.mulVec (R.mulVecLin (eUs c)) := by
        have hRw : R.mulVecLin (eUs c) = eUt d := hd_eq.symm
        rw [hRw, t12_quadForm_spectral T hT (eUt d)]
        have hUt : hT.eigenvectorUnitary.1ᵀ.mulVec (eUt d) = d := eUt.left_inv d
        rw [hUt]
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : ¬ hT.eigenvalues i < 0
        · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
        · rw [hd i hi]; simp
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vpush WnnT
    rw [hdisj, finrank_bot, add_zero, hfinVpush, hfinWnnT] at hdim
    have hle : Module.finrank ℝ (Vpush ⊔ WnnT : Submodule ℝ (m → ℝ)) ≤ Module.finrank ℝ (m → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi] at hle
    have hneg_le : negInertia T hT ≤ Fintype.card m := by
      unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega

end SpectralPullback

private lemma t12_quadForm_symPart {n : Type*} [Fintype n] (G : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (symPart G).mulVec v = v ⬝ᵥ G.mulVec v := by
  unfold symPart
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have htr : v ⬝ᵥ Gᵀ.mulVec v = v ⬝ᵥ G.mulVec v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, smul_eq_mul]
  ring

private lemma t12_quad_add_smul {n : Type*} [Fintype n] (C : Matrix n n ℝ) (hCsym : C.IsHermitian)
    (x d : n → ℝ) (η : ℝ) :
    (x + η • d) ⬝ᵥ C.mulVec (x + η • d) =
      x ⬝ᵥ C.mulVec x + 2 * η * (d ⬝ᵥ C.mulVec x) + η ^ 2 * (d ⬝ᵥ C.mulVec d) := by
  have hCt : Cᵀ = C := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCsym
  have hcross : x ⬝ᵥ C.mulVec d = d ⬝ᵥ C.mulVec x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCt, dotProduct_comm]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hcross]
  simp only [smul_eq_mul]
  ring

private lemma t12_quad_smul {n : Type*} [Fintype n] (C : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) :
    (t • x) ⬝ᵥ C.mulVec (t • x) = t ^ 2 * (x ⬝ᵥ C.mulVec x) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]; ring

private lemma t12_fSim_eq {n : Type*} [Fintype n] (C : Matrix n n ℝ) (z : Option n → ℝ) :
    z ⬝ᵥ (simplexPadZero C).mulVec z = (fun i => z (some i)) ⬝ᵥ C.mulVec (fun i => z (some i)) := by
  have hmul_none : (simplexPadZero C).mulVec z none = 0 := by
    unfold Matrix.mulVec dotProduct simplexPadZero
    refine Finset.sum_eq_zero fun y _ => by simp
  have hmul_some : ∀ i : n, (simplexPadZero C).mulVec z (some i) =
      (C.mulVec (fun j => z (some j))) i := by
    intro i
    unfold Matrix.mulVec dotProduct simplexPadZero
    rw [Fintype.sum_option]
    simp
  unfold dotProduct
  rw [Fintype.sum_option, hmul_none, mul_zero, zero_add]
  simp only [hmul_some]

private lemma t12_fPull_eq {n : Type*} [Fintype n] (C : Matrix n n ℝ)
    (w : Option (Sum n n) → ℝ) :
    w ⬝ᵥ (simplexPullbackDouble C).mulVec w =
      (fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))) ⬝ᵥ
        C.mulVec (fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))) := by
  set u : n → ℝ := fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))
  have hmul_none : (simplexPullbackDouble C).mulVec w none = 0 := by
    unfold Matrix.mulVec dotProduct simplexPullbackDouble
    refine Finset.sum_eq_zero fun y _ => by simp
  have hmul_inl : ∀ i : n, (simplexPullbackDouble C).mulVec w (some (Sum.inl i)) = (C.mulVec u) i := by
    intro i
    unfold Matrix.mulVec dotProduct simplexPullbackDouble
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, zero_mul, zero_add, ← Finset.sum_add_distrib, ← mul_add, u]
  have hmul_inr : ∀ i : n, (simplexPullbackDouble C).mulVec w (some (Sum.inr i)) = (C.mulVec u) i := by
    intro i
    unfold Matrix.mulVec dotProduct simplexPullbackDouble
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, zero_mul, zero_add, ← Finset.sum_add_distrib, ← mul_add, u]
  unfold dotProduct
  rw [Fintype.sum_option, Fintype.sum_sum_type, hmul_none, mul_zero, zero_add]
  simp only [hmul_inl, hmul_inr, ← Finset.sum_add_distrib, ← add_mul, u]

private lemma t12_support_submatrix_zero {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ)
    (hP1 : ∀ S : Finset n, S.Nonempty →
      (C.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0)
    (x : n → ℝ) (hxne : x ≠ 0)
    (hzero : ∀ i, x i ≠ 0 → (C.mulVec x) i = 0) : False := by
  let S : Finset n := Finset.univ.filter (fun i => x i ≠ 0)
  have hSne : S.Nonempty := by
    rcases Function.ne_iff.mp hxne with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let xS : S → ℝ := fun i => x i.1
  have hxS_ne : xS ≠ 0 := by
    rcases hSne with ⟨i₀, hi₀⟩
    intro h0
    have := congrFun h0 ⟨i₀, hi₀⟩
    exact (Finset.mem_filter.mp hi₀).2 this
  have hmul0 : (C.submatrix (fun i : S => i.1) (fun j : S => j.1)).mulVec xS = 0 := by
    funext ⟨i, hi⟩
    have hi_ne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hsum : ∑ j : S, C i j.1 * x j.1 = (C.mulVec x) i := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_coe_sort S (fun j => C i j * x j)]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hj
      have hj0 : x j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hj0]
    change ∑ j : S, C i j.1 * x j.1 = 0
    rw [hsum, hzero i hi_ne]
  have hdet0 : (C.submatrix (fun i : S => i.1) (fun j : S => j.1)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨xS, hxS_ne, hmul0⟩
  exact hP1 S hSne hdet0

theorem t12_two_direction_local_min_separation_and_non_isolation
    {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (hCsym : C.IsHermitian)
    (hP1 : ∀ S : Finset n, S.Nonempty →
      (C.submatrix (fun i : S => i.1) (fun j : S => j.1)).det ≠ 0)
    (hN2 : symNegInertia C = 2) :
    let fCube : (n → ℝ) → ℝ := fun x => x ⬝ᵥ C.mulVec x
    let Qsim := simplexPadZero C
    let fSim : (Option n → ℝ) → ℝ := fun z => z ⬝ᵥ Qsim.mulVec z
    let Qpull := simplexPullbackDouble C
    let fPull : (Option (Sum n n) → ℝ) → ℝ := fun w => w ⬝ᵥ Qpull.mulVec w
    -- Part (a): Unit cube `[0, 1]^n`
    (IsStrictlyCopositive C →
      IsStrictLocalMin (unitCube n) fCube 0 ∧
      (∀ x, IsLocalMin (unitCube n) fCube x → x = 0) ∧
      (∀ (δ : ℝ) (y : n → ℝ), 0 ≤ δ → δ < 1 / 2 →
        (∃ x, IsLocalMin (unitCube n) fCube x ∧ ∀ i, |y i - x i| ≤ δ) →
        ∀ i, y i ≤ δ)) ∧
    ((∃ p ∈ stdSimplex n, p ⬝ᵥ C.mulVec p < 0) →
      ¬ IsLocalMin (unitCube n) fCube 0 ∧
      (∀ x, IsLocalMin (unitCube n) fCube x → ∃ i, x i = 1) ∧
      (∀ (δ : ℝ) (y : n → ℝ), 0 ≤ δ → δ < 1 / 2 →
        (∃ x, IsLocalMin (unitCube n) fCube x ∧ ∀ i, |y i - x i| ≤ δ) →
        ∃ i, 1 - δ ≤ y i)) ∧
    -- Part (b): Standard simplex `Δ_{n+1}`
    symNegInertia Qsim = 2 ∧
    symNegInertia ((simplexTangentOption n)ᵀ * Qsim * simplexTangentOption n) = 2 ∧
    (IsStrictlyCopositive C →
      IsStrictLocalMin (stdSimplex (Option n)) fSim (slackVertex n) ∧
      (∀ z, IsLocalMin (stdSimplex (Option n)) fSim z → z = slackVertex n) ∧
      (∀ (δ : ℝ) (y : Option n → ℝ), 0 ≤ δ → δ < 1 / 2 →
        (∃ z, IsLocalMin (stdSimplex (Option n)) fSim z ∧ ∀ i, |y i - z i| ≤ δ) →
        1 - δ ≤ y none)) ∧
    ((∃ p ∈ stdSimplex n, p ⬝ᵥ C.mulVec p < 0) →
      ¬ IsLocalMin (stdSimplex (Option n)) fSim (slackVertex n) ∧
      (∀ z, IsLocalMin (stdSimplex (Option n)) fSim z → z none = 0) ∧
      (∀ (δ : ℝ) (y : Option n → ℝ), 0 ≤ δ → δ < 1 / 2 →
        (∃ z, IsLocalMin (stdSimplex (Option n)) fSim z ∧ ∀ i, |y i - z i| ≤ δ) →
        y none ≤ δ)) ∧
    -- Part (c): Pullback simplex `Δ_{2n+1}` (unique strict vs no isolated local minimizer)
    symNegInertia Qpull = 2 ∧
    symNegInertia ((simplexTangentOption (Sum n n))ᵀ * Qpull *
      simplexTangentOption (Sum n n)) = 2 ∧
    (IsStrictlyCopositive C →
      IsStrictLocalMin (stdSimplex (Option (Sum n n))) fPull (slackVertex (Sum n n)) ∧
      ∀ w, IsLocalMin (stdSimplex (Option (Sum n n))) fPull w → w = slackVertex (Sum n n)) ∧
    ((∃ p ∈ stdSimplex n, p ⬝ᵥ C.mulVec p < 0) →
      ∀ w, ¬ IsIsolatedLocalMin (stdSimplex (Option (Sum n n))) fPull w) := by
  dsimp only
  set fCube : (n → ℝ) → ℝ := fun x => x ⬝ᵥ C.mulVec x
  set Qsim := simplexPadZero C
  set fSim : (Option n → ℝ) → ℝ := fun z => z ⬝ᵥ Qsim.mulVec z
  set Qpull := simplexPullbackDouble C
  set fPull : (Option (Sum n n) → ℝ) → ℝ := fun w => w ⬝ᵥ Qpull.mulVec w
  have hQsim_neg2 : symNegInertia Qsim = 2 := by
    let L : Matrix n (Option n) ℝ := Matrix.of fun i o =>
      match o with | none => 0 | some j => if i = j then 1 else 0
    let R : Matrix (Option n) n ℝ := Matrix.of fun o j =>
      match o with | none => 0 | some i => if i = j then 1 else 0
    have hLR : L * R = 1 := by
      ext i j
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply, Matrix.one_apply, Fintype.sum_option,
        mul_zero, zero_add]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero]
        · simp [hij]
        · intro k _
          by_cases hik : i = k
          · subst hik; simp [hij]
          · simp [hik]
    have hquad : ∀ w : Option n → ℝ,
        w ⬝ᵥ (symPart Qsim).mulVec w = (L.mulVec w) ⬝ᵥ (symPart C).mulVec (L.mulVec w) := by
      intro w
      rw [t12_quadForm_symPart Qsim w, t12_quadForm_symPart C (L.mulVec w), t12_fSim_eq]
      have hLw : L.mulVec w = fun i => w (some i) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Fintype.sum_option, zero_mul, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hLw]
    rw [← hN2]
    exact t12_negInertia_pullback (symPart C) (symPart_isHermitian C) L R hLR
      (symPart Qsim) (symPart_isHermitian Qsim) hquad
  have hQsim_tan_eq : (simplexTangentOption n)ᵀ * Qsim * simplexTangentOption n = C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, simplexTangentOption, Qsim, simplexPadZero,
      Matrix.of_apply, Fintype.sum_option]
    simp only [mul_zero, zero_mul, zero_add, Finset.sum_const_zero]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQsim_tan_neg2 : symNegInertia ((simplexTangentOption n)ᵀ * Qsim * simplexTangentOption n) = 2 := by
    rw [hQsim_tan_eq]; exact hN2
  have hQpull_neg2 : symNegInertia Qpull = 2 := by
    let L : Matrix n (Option (Sum n n)) ℝ := Matrix.of fun i o =>
      match o with
      | none => 0
      | some (Sum.inl j) => if i = j then 1 else 0
      | some (Sum.inr j) => if i = j then 1 else 0
    let R : Matrix (Option (Sum n n)) n ℝ := Matrix.of fun o j =>
      match o with
      | some (Sum.inl i) => if i = j then 1 else 0
      | _ => 0
    have hLR : L * R = 1 := by
      ext i j
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply, Matrix.one_apply, Fintype.sum_option,
        Fintype.sum_sum_type, mul_zero, zero_add, Finset.sum_const_zero, add_zero]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero]
        · simp [hij]
        · intro k _
          by_cases hik : i = k
          · subst hik; simp [hij]
          · simp [hik]
    have hquad : ∀ w : Option (Sum n n) → ℝ,
        w ⬝ᵥ (symPart Qpull).mulVec w = (L.mulVec w) ⬝ᵥ (symPart C).mulVec (L.mulVec w) := by
      intro w
      rw [t12_quadForm_symPart Qpull w, t12_quadForm_symPart C (L.mulVec w), t12_fPull_eq]
      have hLw : L.mulVec w = fun i => w (some (Sum.inl i)) + w (some (Sum.inr i)) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Fintype.sum_option,
          Fintype.sum_sum_type, zero_mul, zero_add]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
      rw [hLw]
    rw [← hN2]
    exact t12_negInertia_pullback (symPart C) (symPart_isHermitian C) L R hLR
      (symPart Qpull) (symPart_isHermitian Qpull) hquad
  have hQpull_tan_neg2 :
      symNegInertia ((simplexTangentOption (Sum n n))ᵀ * Qpull * simplexTangentOption (Sum n n)) = 2 := by
    let L : Matrix n (Sum n n) ℝ := Matrix.of fun i s =>
      match s with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr j => if i = j then 1 else 0
    let R : Matrix (Sum n n) n ℝ := Matrix.of fun s j =>
      match s with
      | Sum.inl i => if i = j then 1 else 0
      | Sum.inr _ => 0
    have hLR : L * R = 1 := by
      ext i j
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply, Matrix.one_apply, Fintype.sum_sum_type,
        mul_zero, Finset.sum_const_zero, add_zero]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_zero]
        · simp [hij]
        · intro k _
          by_cases hik : i = k
          · subst hik; simp [hij]
          · simp [hik]
    have hquad : ∀ u : Sum n n → ℝ,
        u ⬝ᵥ (symPart ((simplexTangentOption (Sum n n))ᵀ * Qpull * simplexTangentOption (Sum n n))).mulVec u =
          (L.mulVec u) ⬝ᵥ (symPart C).mulVec (L.mulVec u) := by
      intro u
      rw [t12_quadForm_symPart, t12_quadForm_symPart]
      set T := simplexTangentOption (Sum n n)
      have h1 : u ⬝ᵥ (Tᵀ * Qpull * T).mulVec u = (T.mulVec u) ⬝ᵥ Qpull.mulVec (T.mulVec u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [h1, t12_fPull_eq]
      have hTsome : ∀ s : Sum n n, T.mulVec u (some s) = u s := by
        intro s; simp [T, Matrix.mulVec, dotProduct, simplexTangentOption]
      have hLu : L.mulVec u = fun i => u (Sum.inl i) + u (Sum.inr i) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Fintype.sum_sum_type]
        congr 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
      simp only [hTsome, hLu]
    rw [← hN2]
    exact t12_negInertia_pullback (symPart C) (symPart_isHermitian C) L R hLR
      (symPart ((simplexTangentOption (Sum n n))ᵀ * Qpull * simplexTangentOption (Sum n n)))
      (symPart_isHermitian _) hquad
  refine ⟨?_, ?_, hQsim_neg2, hQsim_tan_neg2, ?_, ?_, hQpull_neg2, hQpull_tan_neg2, ?_, ?_⟩
  · -- Part (a) NO: IsStrictlyCopositive C on [0,1]^n
    intro hscop
    have h0_strict : IsStrictLocalMin (unitCube n) fCube 0 := by
      refine ⟨fun i => ⟨le_rfl, by norm_num⟩, 1, by norm_num, fun y hy hyne _ => ?_⟩
      change 0 ⬝ᵥ C.mulVec 0 < y ⬝ᵥ C.mulVec y
      simp only [Matrix.mulVec_zero, dotProduct_zero]
      exact hscop y (fun i => (hy i).1) hyne
    have huniq : ∀ x, IsLocalMin (unitCube n) fCube x → x = 0 := by
      intro x ⟨hx_mem, ρ, hρ, hmin⟩
      by_contra hxne
      have hfx_pos : 0 < x ⬝ᵥ C.mulVec x := hscop x (fun i => (hx_mem i).1) hxne
      set t : ℝ := max (1 / 2) (1 - ρ / 2)
      have ht0 : 0 ≤ t := le_trans (by norm_num) (le_max_left _ _)
      have ht1 : t < 1 := max_lt (by norm_num) (by linarith only [hρ])
      have h1mt : 1 - t ≤ ρ / 2 := by
        have : 1 - ρ / 2 ≤ t := le_max_right _ _
        linarith only [this]
      have htx_mem : t • x ∈ unitCube n := fun i =>
        ⟨mul_nonneg ht0 (hx_mem i).1, by
          simp only [Pi.smul_apply, smul_eq_mul]
          nlinarith only [ht0, ht1, (hx_mem i).1, (hx_mem i).2]⟩
      have hclose : ∀ i, |(t • x) i - x i| ≤ ρ := by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : |t * x i - x i| = (1 - t) * x i := by
          rw [show t * x i - x i = -((1 - t) * x i) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (by linarith only [ht1]) (hx_mem i).1)]
        rw [h1]
        nlinarith only [h1mt, (hx_mem i).1, (hx_mem i).2, hρ]
      have hle := hmin (t • x) htx_mem hclose
      change x ⬝ᵥ C.mulVec x ≤ (t • x) ⬝ᵥ C.mulVec (t • x) at hle
      rw [t12_quad_smul] at hle
      have ht2 : t ^ 2 < 1 := by nlinarith only [ht0, ht1]
      nlinarith only [hle, hfx_pos, ht2]
    refine ⟨h0_strict, huniq, ?_⟩
    intro δ y _ _ ⟨x, hx, hclose⟩ i
    rw [huniq x hx] at hclose
    have hi := (abs_le.mp (hclose i)).2
    simp only [Pi.zero_apply, sub_zero] at hi
    exact hi
  · -- Part (a) YES: ∃ p ∈ Δ_n, pᵀ C p < 0 on [0,1]^n
    rintro ⟨p, hp_simp, hp_neg⟩
    have h0_not : ¬ IsLocalMin (unitCube n) fCube 0 := by
      rintro ⟨_, ρ, hρ, hmin⟩
      set t : ℝ := min 1 ρ
      have ht_pos : 0 < t := lt_min (by norm_num) hρ
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_leρ : t ≤ ρ := min_le_right _ _
      have hp_le1 : ∀ i, p i ≤ 1 := fun i =>
        le_trans (Finset.single_le_sum (fun j _ => hp_simp.1 j) (Finset.mem_univ i)) (le_of_eq hp_simp.2)
      have htp_mem : t • p ∈ unitCube n := fun i =>
        ⟨mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i), by
          simp only [Pi.smul_apply, smul_eq_mul]
          nlinarith only [ht_pos, ht_le1, hp_simp.1 i, hp_le1 i]⟩
      have hclose : ∀ i, |(t • p) i - 0| ≤ ρ := by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, sub_zero,
          abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i))]
        nlinarith only [ht_pos, ht_leρ, hp_simp.1 i, hp_le1 i]
      have hle := hmin (t • p) htp_mem hclose
      change 0 ⬝ᵥ C.mulVec 0 ≤ (t • p) ⬝ᵥ C.mulVec (t • p) at hle
      rw [Matrix.mulVec_zero, dotProduct_zero, t12_quad_smul] at hle
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      nlinarith only [hle, ht2, hp_neg]
    have hbdry : ∀ x, IsLocalMin (unitCube n) fCube x → ∃ i, x i = 1 := by
      intro x hx
      by_contra hno1
      push Not at hno1
      have hxne : x ≠ 0 := fun h0 => h0_not (h0 ▸ hx)
      rcases hx with ⟨hx_mem, ρ, hρ, hmin⟩
      apply t12_support_submatrix_zero C hP1 x hxne
      intro i hi_ne
      have hxi_pos : 0 < x i := lt_of_le_of_ne (hx_mem i).1 (Ne.symm hi_ne)
      have hxi_lt1 : x i < 1 := lt_of_le_of_ne (hx_mem i).2 (hno1 i)
      set η₀ : ℝ := min (min (x i) (1 - x i)) ρ
      have hη₀ : 0 < η₀ := lt_min (lt_min hxi_pos (sub_pos.mpr hxi_lt1)) hρ
      have hpert : ∀ η : ℝ, |η| ≤ η₀ →
          0 ≤ 2 * η * (C.mulVec x i) + η ^ 2 * C i i := by
        intro η hη
        let y : n → ℝ := x + η • Pi.single i 1
        have hy_mem : y ∈ unitCube n := by
          intro j
          by_cases hj : j = i
          · subst hj
            have h1 : |η| ≤ x j := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
            have h2 : |η| ≤ 1 - x j := le_trans hη (le_trans (min_le_left _ _) (min_le_right _ _))
            simp only [y, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            constructor <;> linarith only [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2]
          · simp [y, hj, hx_mem j]
        have hclose : ∀ j, |y j - x j| ≤ ρ := by
          intro j
          by_cases hj : j = i
          · subst hj
            simp only [y, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
              add_sub_cancel_left]
            exact le_trans hη (min_le_right _ _)
          · simp [y, hj, le_of_lt hρ]
        have hle := hmin y hy_mem hclose
        change x ⬝ᵥ C.mulVec x ≤ (x + η • Pi.single i 1) ⬝ᵥ C.mulVec (x + η • Pi.single i 1) at hle
        rw [t12_quad_add_smul C hCsym] at hle
        have hd1 : (Pi.single i (1 : ℝ)) ⬝ᵥ C.mulVec x = C.mulVec x i := by
          unfold dotProduct
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hd2 : (Pi.single i (1 : ℝ)) ⬝ᵥ C.mulVec (Pi.single i (1 : ℝ)) = C i i := by
          have hCi : C.mulVec (Pi.single i (1 : ℝ)) = fun j => C j i := by
            funext j; unfold Matrix.mulVec dotProduct
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hCi]; unfold dotProduct
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hd1, hd2] at hle
        linarith only [hle]
      by_contra hCx_ne
      set M : ℝ := |C i i| + 1
      have hM_pos : 0 < M := by positivity
      set s : ℝ := min η₀ (|C.mulVec x i| / M)
      have hs_pos : 0 < s := lt_min hη₀ (div_pos (abs_pos.mpr hCx_ne) hM_pos)
      have hs_le : s ≤ η₀ := min_le_left _ _
      have hs_M : s * M ≤ |C.mulVec x i| := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hCii : C i i ≤ M := le_trans (le_abs_self _) (by dsimp only [M]; linarith)
      have hsqM : s ^ 2 * C i i ≤ s * |C.mulVec x i| := by
        calc s ^ 2 * C i i ≤ s ^ 2 * M := mul_le_mul_of_nonneg_left hCii (sq_nonneg s)
          _ = s * (s * M) := by ring
          _ ≤ s * |C.mulVec x i| := mul_le_mul_of_nonneg_left hs_M (le_of_lt hs_pos)
      have hCx_pos_abs : 0 < |C.mulVec x i| := abs_pos.mpr hCx_ne
      rcases lt_or_gt_of_ne hCx_ne with hneg | hpos
      · have h1 := hpert s (by rwa [abs_of_pos hs_pos])
        have hCx_abs : |C.mulVec x i| = -(C.mulVec x i) := abs_of_neg hneg
        nlinarith only [h1, hsqM, hCx_abs, hs_pos, hCx_pos_abs]
      · have h1 := hpert (-s) (by rwa [abs_neg, abs_of_pos hs_pos])
        have hCx_abs : |C.mulVec x i| = C.mulVec x i := abs_of_pos hpos
        nlinarith only [h1, hsqM, hCx_abs, hs_pos, hCx_pos_abs]
    refine ⟨h0_not, hbdry, ?_⟩
    intro δ y _ _ ⟨x, hx, hclose⟩
    rcases hbdry x hx with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h1 := (abs_le.mp (hclose i)).1
    linarith only [h1, hi]
  · -- Part (b) NO: IsStrictlyCopositive C on Δ_{n+1}
    intro hscop
    have hslack_mem : slackVertex n ∈ stdSimplex (Option n) := by
      refine ⟨fun o => by cases o <;> simp [slackVertex], ?_⟩
      rw [Fintype.sum_option]; simp [slackVertex]
    have hslack_val : fSim (slackVertex n) = 0 := by
      change (slackVertex n) ⬝ᵥ Qsim.mulVec (slackVertex n) = 0
      rw [t12_fSim_eq]
      simp [slackVertex]
    have hfSim_pos : ∀ z ∈ stdSimplex (Option n), z ≠ slackVertex n → 0 < fSim z := by
      intro z hz hne
      change 0 < z ⬝ᵥ Qsim.mulVec z
      rw [t12_fSim_eq]
      refine hscop (fun i => z (some i)) (fun i => hz.1 (some i)) ?_
      intro h0
      apply hne
      have hsum : z none = 1 := by
        have hs := hz.2
        rw [Fintype.sum_option] at hs
        have hz0 : ∀ i, z (some i) = 0 := fun i => congrFun h0 i
        simp only [hz0, Finset.sum_const_zero, add_zero] at hs
        exact hs
      funext o; cases o with
      | none => exact hsum
      | some i => exact congrFun h0 i
    have hstrict : IsStrictLocalMin (stdSimplex (Option n)) fSim (slackVertex n) :=
      ⟨hslack_mem, 1, by norm_num, fun y hy hyne _ => hslack_val ▸ hfSim_pos y hy hyne⟩
    have huniq : ∀ z, IsLocalMin (stdSimplex (Option n)) fSim z → z = slackVertex n := by
      intro z ⟨hz_mem, ρ, hρ, hmin⟩
      by_contra hzne
      have hfz_pos : 0 < fSim z := hfSim_pos z hz_mem hzne
      set t : ℝ := min (1 / 2) (ρ / 2)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith only [hρ])
      have ht_le12 : t ≤ 1 / 2 := min_le_left _ _
      have ht_leρ : t ≤ ρ / 2 := min_le_right _ _
      let y : Option n → ℝ := (1 - t) • z + t • slackVertex n
      have hy_mem : y ∈ stdSimplex (Option n) := by
        refine ⟨fun o => add_nonneg (mul_nonneg (by linarith only [ht_le12]) (hz_mem.1 o))
            (mul_nonneg (le_of_lt ht_pos) (hslack_mem.1 o)), ?_⟩
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hz_mem.2, hslack_mem.2]
        ring
      have hclose : ∀ o, |y o - z o| ≤ ρ := by
        intro o
        have hdiff : y o - z o = t * (slackVertex n o - z o) := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hzo_le1 : z o ≤ 1 :=
          le_trans (Finset.single_le_sum (fun j _ => hz_mem.1 j) (Finset.mem_univ o)) (le_of_eq hz_mem.2)
        have hso_le1 : slackVertex n o ≤ 1 := by cases o <;> simp [slackVertex]
        have habs : |slackVertex n o - z o| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith only [hz_mem.1 o, hzo_le1, hslack_mem.1 o, hso_le1]
        rw [hdiff, abs_mul, abs_of_pos ht_pos]
        nlinarith only [habs, ht_leρ, ht_pos, hρ]
      have hle := hmin y hy_mem hclose
      have hfy : fSim y = (1 - t) ^ 2 * fSim z := by
        change y ⬝ᵥ Qsim.mulVec y = (1 - t) ^ 2 * (z ⬝ᵥ Qsim.mulVec z)
        rw [t12_fSim_eq, t12_fSim_eq]
        have hys : (fun i => y (some i)) = (1 - t) • (fun i => z (some i)) := by
          funext i; simp [y, slackVertex]
        rw [hys, t12_quad_smul]
      rw [hfy] at hle
      have ht2 : (1 - t) ^ 2 < 1 := by nlinarith only [ht_pos, ht_le12]
      nlinarith only [hle, hfz_pos, ht2]
    refine ⟨hstrict, huniq, ?_⟩
    intro δ y _ _ ⟨z, hz, hclose⟩
    rw [huniq z hz] at hclose
    have h1 := (abs_le.mp (hclose none)).1
    simp only [slackVertex] at h1
    linarith only [h1]
  · -- Part (b) YES: ∃ p ∈ Δ_n, pᵀ C p < 0 on Δ_{n+1}
    rintro ⟨p, hp_simp, hp_neg⟩
    have hslack_val : fSim (slackVertex n) = 0 := by
      change (slackVertex n) ⬝ᵥ Qsim.mulVec (slackVertex n) = 0
      rw [t12_fSim_eq]; simp [slackVertex]
    have hslack_not : ¬ IsLocalMin (stdSimplex (Option n)) fSim (slackVertex n) := by
      rintro ⟨_, ρ, hρ, hmin⟩
      set t : ℝ := min (1 / 2) ρ
      have ht_pos : 0 < t := lt_min (by norm_num) hρ
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_leρ : t ≤ ρ := min_le_right _ _
      let y : Option n → ℝ := fun o => match o with | none => 1 - t | some i => t * p i
      have hy_mem : y ∈ stdSimplex (Option n) := by
        refine ⟨fun o => by cases o with
          | none => simp [y]; linarith only [ht_le1]
          | some i => exact mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i), ?_⟩
        rw [Fintype.sum_option]
        simp only [y, ← Finset.mul_sum, hp_simp.2]; ring
      have hclose : ∀ o, |y o - slackVertex n o| ≤ ρ := by
        intro o; cases o with
        | none =>
          simp only [y, slackVertex]
          rw [show (1 - t) - 1 = -t by ring, abs_neg, abs_of_pos ht_pos]
          exact ht_leρ
        | some i =>
          have hpi_le1 : p i ≤ 1 :=
            le_trans (Finset.single_le_sum (fun j _ => hp_simp.1 j) (Finset.mem_univ i)) (le_of_eq hp_simp.2)
          simp only [y, slackVertex, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i))]
          nlinarith only [ht_pos, ht_leρ, hp_simp.1 i, hpi_le1]
      have hle := hmin y hy_mem hclose
      have hfy : fSim y = t ^ 2 * (p ⬝ᵥ C.mulVec p) := by
        change y ⬝ᵥ Qsim.mulVec y = _
        rw [t12_fSim_eq]
        have : (fun i => y (some i)) = t • p := rfl
        rw [this, t12_quad_smul]
      rw [hslack_val, hfy] at hle
      nlinarith only [hle, sq_pos_of_pos ht_pos, hp_neg]
    have hnone0 : ∀ z, IsLocalMin (stdSimplex (Option n)) fSim z → z none = 0 := by
      intro z hz
      by_contra hne0
      have hz_ne_slack : z ≠ slackVertex n := fun h => hslack_not (h ▸ hz)
      rcases hz with ⟨hz_mem, ρ, hρ, hmin⟩
      have hzn_pos : 0 < z none := lt_of_le_of_ne (hz_mem.1 none) (Ne.symm hne0)
      set x : n → ℝ := fun i => z (some i)
      have hx_ne : x ≠ 0 := by
        intro h0
        apply hz_ne_slack
        have hzn1 : z none = 1 := by
          have hs := hz_mem.2
          rw [Fintype.sum_option] at hs
          have hz0 : ∀ i, z (some i) = 0 := fun i => congrFun h0 i
          simp only [hz0, Finset.sum_const_zero, add_zero] at hs
          exact hs
        funext o; cases o with
        | none => exact hzn1
        | some i => exact congrFun h0 i
      apply t12_support_submatrix_zero C hP1 x hx_ne
      intro i hi_ne
      have hxi_pos : 0 < x i := lt_of_le_of_ne (hz_mem.1 (some i)) (Ne.symm hi_ne)
      set η₀ : ℝ := min (min (x i) (z none)) ρ
      have hη₀ : 0 < η₀ := lt_min (lt_min hxi_pos hzn_pos) hρ
      have hpert : ∀ η : ℝ, |η| ≤ η₀ →
          0 ≤ 2 * η * (C.mulVec x i) + η ^ 2 * C i i := by
        intro η hη
        let y : Option n → ℝ := fun o =>
          match o with
          | none => z none - η
          | some j => if j = i then z (some j) + η else z (some j)
        have h1 : |η| ≤ x i := le_trans hη (le_trans (min_le_left _ _) (min_le_left _ _))
        have h2 : |η| ≤ z none := le_trans hη (le_trans (min_le_left _ _) (min_le_right _ _))
        have hy_mem : y ∈ stdSimplex (Option n) := by
          refine ⟨fun o => by cases o with
            | none => simp only [y]; linarith only [(abs_le.mp h2).2]
            | some j =>
              by_cases hj : j = i
              · subst hj; simp only [y, ↓reduceIte]; linarith only [(abs_le.mp h1).1]
              · simp only [y, hj, ↓reduceIte]; exact hz_mem.1 (some j), ?_⟩
          rw [Fintype.sum_option]
          have hsum_s : ∑ j : n, y (some j) = (∑ j : n, z (some j)) + η := by
            have heq : ∀ j : n, y (some j) = z (some j) + (if j = i then η else 0) := by
              intro j; by_cases hj : j = i <;> simp [y, hj]
            simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum_s]
          have hs := hz_mem.2
          rw [Fintype.sum_option] at hs
          simp only [y]
          linarith only [hs]
        have hclose : ∀ o, |y o - z o| ≤ ρ := by
          intro o; cases o with
          | none =>
            simp only [y, sub_sub_cancel_left, abs_neg]
            exact le_trans hη (min_le_right _ _)
          | some j =>
            by_cases hj : j = i
            · subst hj; simp only [y, ↓reduceIte, add_sub_cancel_left]
              exact le_trans hη (min_le_right _ _)
            · simp [y, hj, le_of_lt hρ]
        have hle := hmin y hy_mem hclose
        change z ⬝ᵥ Qsim.mulVec z ≤ y ⬝ᵥ Qsim.mulVec y at hle
        rw [t12_fSim_eq, t12_fSim_eq] at hle
        have hyx : (fun j => y (some j)) = x + η • Pi.single i 1 := by
          funext j; by_cases hj : j = i <;> simp [y, x, hj]
        rw [hyx, t12_quad_add_smul C hCsym] at hle
        have hd1 : (Pi.single i (1 : ℝ)) ⬝ᵥ C.mulVec x = C.mulVec x i := by
          unfold dotProduct
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hd2 : (Pi.single i (1 : ℝ)) ⬝ᵥ C.mulVec (Pi.single i (1 : ℝ)) = C i i := by
          have hCi : C.mulVec (Pi.single i (1 : ℝ)) = fun j => C j i := by
            funext j; unfold Matrix.mulVec dotProduct
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Pi.single_eq_of_ne hk]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hCi]; unfold dotProduct
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hd1, hd2] at hle
        linarith only [hle]
      by_contra hCx_ne
      set M : ℝ := |C i i| + 1
      have hM_pos : 0 < M := by positivity
      set s : ℝ := min η₀ (|C.mulVec x i| / M)
      have hs_pos : 0 < s := lt_min hη₀ (div_pos (abs_pos.mpr hCx_ne) hM_pos)
      have hs_M : s * M ≤ |C.mulVec x i| := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
      have hCii : C i i ≤ M := le_trans (le_abs_self _) (by dsimp only [M]; linarith)
      have hsqM : s ^ 2 * C i i ≤ s * |C.mulVec x i| := by
        calc s ^ 2 * C i i ≤ s ^ 2 * M := mul_le_mul_of_nonneg_left hCii (sq_nonneg s)
          _ = s * (s * M) := by ring
          _ ≤ s * |C.mulVec x i| := mul_le_mul_of_nonneg_left hs_M (le_of_lt hs_pos)
      have hCx_pos_abs : 0 < |C.mulVec x i| := abs_pos.mpr hCx_ne
      rcases lt_or_gt_of_ne hCx_ne with hneg | hpos
      · have h1 := hpert s (by rw [abs_of_pos hs_pos]; exact min_le_left _ _)
        have hCx_abs : |C.mulVec x i| = -(C.mulVec x i) := abs_of_neg hneg
        nlinarith only [h1, hsqM, hCx_abs, hs_pos, hCx_pos_abs]
      · have h1 := hpert (-s) (by rw [abs_neg, abs_of_pos hs_pos]; exact min_le_left _ _)
        have hCx_abs : |C.mulVec x i| = C.mulVec x i := abs_of_pos hpos
        nlinarith only [h1, hsqM, hCx_abs, hs_pos, hCx_pos_abs]
    refine ⟨hslack_not, hnone0, ?_⟩
    intro δ y _ _ ⟨z, hz, hclose⟩
    have h1 := (abs_le.mp (hclose none)).2
    rw [hnone0 z hz, sub_zero] at h1
    exact h1
  · -- Part (c) NO: IsStrictlyCopositive C on Δ_{2n+1}
    intro hscop
    have hslack_mem : slackVertex (Sum n n) ∈ stdSimplex (Option (Sum n n)) := by
      refine ⟨fun o => by cases o <;> simp [slackVertex], ?_⟩
      rw [Fintype.sum_option]; simp [slackVertex]
    have hslack_val : fPull (slackVertex (Sum n n)) = 0 := by
      change (slackVertex (Sum n n)) ⬝ᵥ Qpull.mulVec (slackVertex (Sum n n)) = 0
      rw [t12_fPull_eq]; simp [slackVertex]
    have hfPull_pos : ∀ w ∈ stdSimplex (Option (Sum n n)), w ≠ slackVertex (Sum n n) → 0 < fPull w := by
      intro w hw hne
      change 0 < w ⬝ᵥ Qpull.mulVec w
      rw [t12_fPull_eq]
      refine hscop _ (fun i => add_nonneg (hw.1 _) (hw.1 _)) ?_
      intro h0
      apply hne
      have hboth0 : ∀ i : n, w (some (Sum.inl i)) = 0 ∧ w (some (Sum.inr i)) = 0 := by
        intro i
        have hi : w (some (Sum.inl i)) + w (some (Sum.inr i)) = 0 := congrFun h0 i
        have h1 := hw.1 (some (Sum.inl i))
        have h2 := hw.1 (some (Sum.inr i))
        constructor <;> linarith only [hi, h1, h2]
      have hwn : w none = 1 := by
        have hs := hw.2
        rw [Fintype.sum_option, Fintype.sum_sum_type] at hs
        simp only [fun i => (hboth0 i).1, fun i => (hboth0 i).2, Finset.sum_const_zero, add_zero] at hs
        exact hs
      funext o; cases o with
      | none => exact hwn
      | some s => cases s with
        | inl i => exact (hboth0 i).1
        | inr i => exact (hboth0 i).2
    refine ⟨⟨hslack_mem, 1, by norm_num, fun y hy hyne _ => hslack_val ▸ hfPull_pos y hy hyne⟩, ?_⟩
    intro w ⟨hw_mem, ρ, hρ, hmin⟩
    by_contra hwne
    have hfw_pos : 0 < fPull w := hfPull_pos w hw_mem hwne
    set t : ℝ := min (1 / 2) (ρ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith only [hρ])
    have ht_le12 : t ≤ 1 / 2 := min_le_left _ _
    have ht_leρ : t ≤ ρ / 2 := min_le_right _ _
    let y : Option (Sum n n) → ℝ := (1 - t) • w + t • slackVertex (Sum n n)
    have hy_mem : y ∈ stdSimplex (Option (Sum n n)) := by
      refine ⟨fun o => add_nonneg (mul_nonneg (by linarith only [ht_le12]) (hw_mem.1 o))
          (mul_nonneg (le_of_lt ht_pos) (hslack_mem.1 o)), ?_⟩
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw_mem.2, hslack_mem.2]; ring
    have hclose : ∀ o, |y o - w o| ≤ ρ := by
      intro o
      have hdiff : y o - w o = t * (slackVertex (Sum n n) o - w o) := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hwo_le1 : w o ≤ 1 :=
        le_trans (Finset.single_le_sum (fun j _ => hw_mem.1 j) (Finset.mem_univ o)) (le_of_eq hw_mem.2)
      have hso_le1 : slackVertex (Sum n n) o ≤ 1 := by cases o <;> simp [slackVertex]
      have habs : |slackVertex (Sum n n) o - w o| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hw_mem.1 o, hwo_le1, hslack_mem.1 o, hso_le1]
      rw [hdiff, abs_mul, abs_of_pos ht_pos]
      nlinarith only [habs, ht_leρ, ht_pos, hρ]
    have hle := hmin y hy_mem hclose
    have hfy : fPull y = (1 - t) ^ 2 * fPull w := by
      change y ⬝ᵥ Qpull.mulVec y = (1 - t) ^ 2 * (w ⬝ᵥ Qpull.mulVec w)
      rw [t12_fPull_eq, t12_fPull_eq]
      have hys : (fun i => y (some (Sum.inl i)) + y (some (Sum.inr i))) =
          (1 - t) • (fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))) := by
        funext i; simp only [y, Pi.add_apply, Pi.smul_apply, slackVertex, smul_eq_mul]; ring
      rw [hys, t12_quad_smul]
    rw [hfy] at hle
    have ht2 : (1 - t) ^ 2 < 1 := by nlinarith only [ht_pos, ht_le12]
    nlinarith only [hle, hfw_pos, ht2]
  · -- Part (c) YES: no isolated local minimizer on Δ_{2n+1}
    rintro ⟨p, hp_simp, hp_neg⟩ w ⟨⟨hw_mem, ρ_min, hρ_min, hmin⟩, ρ_iso, hρ_iso, hiso⟩
    have hslack_val : fPull (slackVertex (Sum n n)) = 0 := by
      change (slackVertex (Sum n n)) ⬝ᵥ Qpull.mulVec (slackVertex (Sum n n)) = 0
      rw [t12_fPull_eq]; simp [slackVertex]
    have hw_ne_slack : w ≠ slackVertex (Sum n n) := by
      intro hEq
      subst hEq
      set t : ℝ := min (1 / 2) ρ_min
      have ht_pos : 0 < t := lt_min (by norm_num) hρ_min
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_leρ : t ≤ ρ_min := min_le_right _ _
      let y : Option (Sum n n) → ℝ := fun o =>
        match o with
        | none => 1 - t
        | some (Sum.inl i) => t * p i
        | some (Sum.inr _) => 0
      have hy_mem : y ∈ stdSimplex (Option (Sum n n)) := by
        refine ⟨fun o => by cases o with
          | none => simp [y]; linarith only [ht_le1]
          | some s => cases s with
            | inl i => exact mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i)
            | inr _ => exact le_rfl, ?_⟩
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        simp only [y, Finset.sum_const_zero, add_zero, ← Finset.mul_sum, hp_simp.2]; ring
      have hclose : ∀ o, |y o - slackVertex (Sum n n) o| ≤ ρ_min := by
        intro o; cases o with
        | none =>
          simp only [y, slackVertex]
          rw [show (1 - t) - 1 = -t by ring, abs_neg, abs_of_pos ht_pos]; exact ht_leρ
        | some s => cases s with
          | inl i =>
            have hpi_le1 : p i ≤ 1 :=
              le_trans (Finset.single_le_sum (fun j _ => hp_simp.1 j) (Finset.mem_univ i)) (le_of_eq hp_simp.2)
            simp only [y, slackVertex, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt ht_pos) (hp_simp.1 i))]
            nlinarith only [ht_pos, ht_leρ, hp_simp.1 i, hpi_le1]
          | inr _ => simp [y, slackVertex, le_of_lt hρ_min]
      have hle := hmin y hy_mem hclose
      have hfy : fPull y = t ^ 2 * (p ⬝ᵥ C.mulVec p) := by
        change y ⬝ᵥ Qpull.mulVec y = _
        rw [t12_fPull_eq]
        have : (fun i => y (some (Sum.inl i)) + y (some (Sum.inr i))) = t • p := by
          funext i; simp [y]
        rw [this, t12_quad_smul]
      rw [hslack_val, hfy] at hle
      nlinarith only [hle, sq_pos_of_pos ht_pos, hp_neg]
    have hex_pos : ∃ i : n, 0 < w (some (Sum.inl i)) ∨ 0 < w (some (Sum.inr i)) := by
      by_contra hnone
      push Not at hnone
      apply hw_ne_slack
      have hboth0 : ∀ i : n, w (some (Sum.inl i)) = 0 ∧ w (some (Sum.inr i)) = 0 := fun i =>
        ⟨le_antisymm (hnone i).1 (hw_mem.1 _), le_antisymm (hnone i).2 (hw_mem.1 _)⟩
      have hwn : w none = 1 := by
        have hs := hw_mem.2
        rw [Fintype.sum_option, Fintype.sum_sum_type] at hs
        simp only [fun i => (hboth0 i).1, fun i => (hboth0 i).2, Finset.sum_const_zero, add_zero] at hs
        exact hs
      funext o; cases o with
      | none => exact hwn
      | some s => cases s with
        | inl i => exact (hboth0 i).1
        | inr i => exact (hboth0 i).2
    rcases hex_pos with ⟨i₀, hi₀_l | hi₀_r⟩
    · set η : ℝ := min (w (some (Sum.inl i₀))) (min (ρ_iso / 2) (ρ_min / 2))
      have hη_pos : 0 < η := lt_min hi₀_l (lt_min (by linarith only [hρ_iso]) (by linarith only [hρ_min]))
      have hη_w : η ≤ w (some (Sum.inl i₀)) := min_le_left _ _
      have hη_iso : η ≤ ρ_iso / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_min : η ≤ ρ_min / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let w' : Option (Sum n n) → ℝ := fun o =>
        match o with
        | some (Sum.inl i) => if i = i₀ then w (some (Sum.inl i)) - η else w (some (Sum.inl i))
        | some (Sum.inr i) => if i = i₀ then w (some (Sum.inr i)) + η else w (some (Sum.inr i))
        | none => w none
      have hw'_mem : w' ∈ stdSimplex (Option (Sum n n)) := by
        refine ⟨fun o => by cases o with
          | none => exact hw_mem.1 none
          | some s => cases s with
            | inl i =>
              by_cases hi : i = i₀
              · subst hi; simp only [w', ↓reduceIte]; linarith only [hη_w]
              · simp only [w', hi, ↓reduceIte]; exact hw_mem.1 _
            | inr i =>
              by_cases hi : i = i₀
              · subst hi; simp only [w', ↓reduceIte]; linarith only [hw_mem.1 (some (Sum.inr i)), hη_pos]
              · simp only [w', hi, ↓reduceIte]; exact hw_mem.1 _, ?_⟩
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have hl : ∑ i : n, w' (some (Sum.inl i)) = (∑ i : n, w (some (Sum.inl i))) - η := by
          have heq : ∀ i : n, w' (some (Sum.inl i)) = w (some (Sum.inl i)) - (if i = i₀ then η else 0) := by
            intro i; by_cases hi : i = i₀ <;> simp [w', hi]
          simp only [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hr : ∑ i : n, w' (some (Sum.inr i)) = (∑ i : n, w (some (Sum.inr i))) + η := by
          have heq : ∀ i : n, w' (some (Sum.inr i)) = w (some (Sum.inr i)) + (if i = i₀ then η else 0) := by
            intro i; by_cases hi : i = i₀ <;> simp [w', hi]
          simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hl, hr]
        have hs := hw_mem.2
        rw [Fintype.sum_option, Fintype.sum_sum_type] at hs
        simp only [w']; linarith only [hs]
      have hw'_ne : w' ≠ w := by
        intro hEq
        have h := congrFun hEq (some (Sum.inl i₀))
        simp only [w', ↓reduceIte] at h
        linarith only [h, hη_pos]
      have hdist : ∀ o, |w' o - w o| ≤ η := by
        intro o; cases o with
        | none => simp [w', le_of_lt hη_pos]
        | some s => cases s with
          | inl i =>
            by_cases hi : i = i₀
            · subst hi; simp [w', abs_of_pos hη_pos]
            · simp [w', hi, le_of_lt hη_pos]
          | inr i =>
            by_cases hi : i = i₀
            · subst hi; simp [w', abs_of_pos hη_pos]
            · simp [w', hi, le_of_lt hη_pos]
      have hf_eq : fPull w' = fPull w := by
        change w' ⬝ᵥ Qpull.mulVec w' = w ⬝ᵥ Qpull.mulVec w
        rw [t12_fPull_eq, t12_fPull_eq]
        have hsum_eq : (fun i => w' (some (Sum.inl i)) + w' (some (Sum.inr i))) =
            (fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))) := by
          funext i; by_cases hi : i = i₀ <;> simp [w', hi]
        rw [hsum_eq]
      have hw'_loc : IsLocalMin (stdSimplex (Option (Sum n n))) fPull w' := by
        refine ⟨hw'_mem, ρ_min / 2, by linarith only [hρ_min], fun y hy hclose => ?_⟩
        rw [hf_eq]
        refine hmin y hy fun o => ?_
        calc |y o - w o| = |(y o - w' o) + (w' o - w o)| := by ring_nf
          _ ≤ |y o - w' o| + |w' o - w o| := abs_add_le _ _
          _ ≤ ρ_min / 2 + η := add_le_add (hclose o) (hdist o)
          _ ≤ ρ_min := by linarith only [hη_min]
      exact hiso w' hw'_mem hw'_ne (fun o => le_trans (hdist o) (by linarith only [hη_iso, hρ_iso])) hw'_loc
    · set η : ℝ := min (w (some (Sum.inr i₀))) (min (ρ_iso / 2) (ρ_min / 2))
      have hη_pos : 0 < η := lt_min hi₀_r (lt_min (by linarith only [hρ_iso]) (by linarith only [hρ_min]))
      have hη_w : η ≤ w (some (Sum.inr i₀)) := min_le_left _ _
      have hη_iso : η ≤ ρ_iso / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_min : η ≤ ρ_min / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let w' : Option (Sum n n) → ℝ := fun o =>
        match o with
        | some (Sum.inl i) => if i = i₀ then w (some (Sum.inl i)) + η else w (some (Sum.inl i))
        | some (Sum.inr i) => if i = i₀ then w (some (Sum.inr i)) - η else w (some (Sum.inr i))
        | none => w none
      have hw'_mem : w' ∈ stdSimplex (Option (Sum n n)) := by
        refine ⟨fun o => by cases o with
          | none => exact hw_mem.1 none
          | some s => cases s with
            | inl i =>
              by_cases hi : i = i₀
              · subst hi; simp only [w', ↓reduceIte]; linarith only [hw_mem.1 (some (Sum.inl i)), hη_pos]
              · simp only [w', hi, ↓reduceIte]; exact hw_mem.1 _
            | inr i =>
              by_cases hi : i = i₀
              · subst hi; simp only [w', ↓reduceIte]; linarith only [hη_w]
              · simp only [w', hi, ↓reduceIte]; exact hw_mem.1 _, ?_⟩
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have hl : ∑ i : n, w' (some (Sum.inl i)) = (∑ i : n, w (some (Sum.inl i))) + η := by
          have heq : ∀ i : n, w' (some (Sum.inl i)) = w (some (Sum.inl i)) + (if i = i₀ then η else 0) := by
            intro i; by_cases hi : i = i₀ <;> simp [w', hi]
          simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hr : ∑ i : n, w' (some (Sum.inr i)) = (∑ i : n, w (some (Sum.inr i))) - η := by
          have heq : ∀ i : n, w' (some (Sum.inr i)) = w (some (Sum.inr i)) - (if i = i₀ then η else 0) := by
            intro i; by_cases hi : i = i₀ <;> simp [w', hi]
          simp only [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hl, hr]
        have hs := hw_mem.2
        rw [Fintype.sum_option, Fintype.sum_sum_type] at hs
        simp only [w']; linarith only [hs]
      have hw'_ne : w' ≠ w := by
        intro hEq
        have h := congrFun hEq (some (Sum.inr i₀))
        simp only [w', ↓reduceIte] at h
        linarith only [h, hη_pos]
      have hdist : ∀ o, |w' o - w o| ≤ η := by
        intro o; cases o with
        | none => simp [w', le_of_lt hη_pos]
        | some s => cases s with
          | inl i =>
            by_cases hi : i = i₀
            · subst hi; simp [w', abs_of_pos hη_pos]
            · simp [w', hi, le_of_lt hη_pos]
          | inr i =>
            by_cases hi : i = i₀
            · subst hi; simp [w', abs_of_pos hη_pos]
            · simp [w', hi, le_of_lt hη_pos]
      have hf_eq : fPull w' = fPull w := by
        change w' ⬝ᵥ Qpull.mulVec w' = w ⬝ᵥ Qpull.mulVec w
        rw [t12_fPull_eq, t12_fPull_eq]
        have hsum_eq : (fun i => w' (some (Sum.inl i)) + w' (some (Sum.inr i))) =
            (fun i => w (some (Sum.inl i)) + w (some (Sum.inr i))) := by
          funext i; by_cases hi : i = i₀ <;> simp [w', hi]
        rw [hsum_eq]
      have hw'_loc : IsLocalMin (stdSimplex (Option (Sum n n))) fPull w' := by
        refine ⟨hw'_mem, ρ_min / 2, by linarith only [hρ_min], fun y hy hclose => ?_⟩
        rw [hf_eq]
        refine hmin y hy fun o => ?_
        calc |y o - w o| = |(y o - w' o) + (w' o - w o)| := by ring_nf
          _ ≤ |y o - w' o| + |w' o - w o| := abs_add_le _ _
          _ ≤ ρ_min / 2 + η := add_le_add (hclose o) (hdist o)
          _ ≤ ρ_min := by linarith only [hη_min]
      exact hiso w' hw'_mem hw'_ne (fun o => le_trans (hdist o) (by linarith only [hη_iso, hρ_iso])) hw'_loc

end StronglyPolyVI
