-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T09 — Entrywise-Positive LCP Reduction and Strict-Copositive Box Equivalence
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

section SpectralHelpers

private lemma t09_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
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

private def t09_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t09_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t09_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t09_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
    { toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if hi : P i then f ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext i
        by_cases hi : P i
        · simp [hi]
        · simp [hi]; exact (c.2 i hi).symm
      right_inv := fun f => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]

private lemma t09_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t09_negInertia_le_of_psd_subspace {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) (W : Submodule ℝ (n → ℝ))
    (hW : ∀ v ∈ W, 0 ≤ v ⬝ᵥ S.mulVec v) :
    negInertia S hS + Module.finrank ℝ W ≤ Fintype.card n := by
  classical
  set U : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t09_unitary_mulVec_equiv S hS
  let eU : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r x => by simp [Matrix.mulVec_smul]
      invFun := Uᵀ.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  let P : n → Prop := fun i => hS.eigenvalues i < 0
  let Vneg : Submodule ℝ (n → ℝ) := (t09_coordSub P).map eU.toLinearMap
  have hfinV : Module.finrank ℝ Vneg = negInertia S hS := by
    rw [LinearEquiv.finrank_map_eq eU, t09_finrank_coordSub P]
    unfold negInertia
    congr 1
  have hdisj : Vneg ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvV, hvW⟩
    rw [Submodule.mem_bot]
    by_contra hv0
    rcases hvV with ⟨c, hc, rfl⟩
    have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
    have hUt : Uᵀ.mulVec (eU c) = c := eU.left_inv c
    have hq : eU c ⬝ᵥ S.mulVec (eU c) = ∑ i : n, hS.eigenvalues i * (c i) ^ 2 := by
      rw [t09_quadForm_spectral S hS (eU c), hUt]
    have hlt0 : eU c ⬝ᵥ S.mulVec (eU c) < 0 := by
      rw [hq]
      have hex : ∃ i : n, c i ≠ 0 := Function.ne_iff.mp hc_ne
      rcases hex with ⟨i₀, hi₀⟩
      have hi₀P : hS.eigenvalues i₀ < 0 := by
        by_contra hnot
        exact hi₀ (hc i₀ hnot)
      have hterm_lt : hS.eigenvalues i₀ * (c i₀) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hi₀P (sq_pos_of_ne_zero hi₀)
      have hterm_le : ∀ i : n, hS.eigenvalues i * (c i) ^ 2 ≤ 0 := by
        intro i
        by_cases hi : P i
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg _)
        · rw [hc i hi]; simp
      have hpos_neg : 0 < ∑ i : n, -(hS.eigenvalues i * (c i) ^ 2) :=
        Finset.sum_pos' (fun i _ => by linarith only [hterm_le i])
          ⟨i₀, Finset.mem_univ i₀, by linarith only [hterm_lt]⟩
      rw [Finset.sum_neg_distrib] at hpos_neg
      linarith only [hpos_neg]
    have hge0 : 0 ≤ eU c ⬝ᵥ S.mulVec (eU c) := hW (eU c) hvW
    linarith only [hlt0, hge0]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vneg W
  rw [hdisj, finrank_bot, add_zero, hfinV] at hdim
  have hle : Module.finrank ℝ (Vneg ⊔ W : Submodule ℝ (n → ℝ)) ≤ Module.finrank ℝ (n → ℝ) :=
    Submodule.finrank_le _
  rw [Module.finrank_pi] at hle
  omega

private lemma t09_le_negInertia_of_neg_subspace {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) (V : Submodule ℝ (n → ℝ))
    (hV : ∀ v ∈ V, v ≠ 0 → v ⬝ᵥ S.mulVec v < 0) :
    Module.finrank ℝ V ≤ negInertia S hS := by
  classical
  set U : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t09_unitary_mulVec_equiv S hS
  let eU : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r x => by simp [Matrix.mulVec_smul]
      invFun := Uᵀ.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  let Q : n → Prop := fun i => ¬ hS.eigenvalues i < 0
  let Wnn : Submodule ℝ (n → ℝ) := (t09_coordSub Q).map eU.toLinearMap
  have hfinW : Module.finrank ℝ Wnn = Fintype.card n - negInertia S hS := by
    rw [LinearEquiv.finrank_map_eq eU, t09_finrank_coordSub Q]
    unfold negInertia
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hdisj : V ⊓ Wnn = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvV, hvW⟩
    rw [Submodule.mem_bot]
    by_contra hv0
    have hlt0 : v ⬝ᵥ S.mulVec v < 0 := hV v hvV hv0
    rcases hvW with ⟨c, hc, rfl⟩
    have hlt0' : eU c ⬝ᵥ S.mulVec (eU c) < 0 := hlt0
    have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU c) = c := eU.left_inv c
    have hge0 : 0 ≤ eU c ⬝ᵥ S.mulVec (eU c) := by
      rw [t09_quadForm_spectral S hS (eU c), hUt]
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : Q i
      · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
      · rw [hc i hi]; simp
    linarith only [hlt0', hge0]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V Wnn
  rw [hdisj, finrank_bot, add_zero, hfinW] at hdim
  have hle : Module.finrank ℝ (V ⊔ Wnn : Submodule ℝ (n → ℝ)) ≤ Module.finrank ℝ (n → ℝ) :=
    Submodule.finrank_le _
  rw [Module.finrank_pi] at hle
  have hneg_le : negInertia S hS ≤ Fintype.card n := by
    unfold negInertia
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  omega

private lemma t09_exists_nonpos_subspace_of_posInertia {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    ∃ W : Submodule ℝ (n → ℝ),
      Module.finrank ℝ W = Fintype.card n - posInertia S hS ∧
      ∀ v ∈ W, v ⬝ᵥ S.mulVec v ≤ 0 := by
  classical
  set U : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t09_unitary_mulVec_equiv S hS
  let eU : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r x => by simp [Matrix.mulVec_smul]
      invFun := Uᵀ.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  let Q : n → Prop := fun i => ¬ (0 < hS.eigenvalues i)
  refine ⟨(t09_coordSub Q).map eU.toLinearMap, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq eU, t09_finrank_coordSub Q]
    unfold posInertia
    rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  · rintro _ ⟨c, hc, rfl⟩
    change eU c ⬝ᵥ S.mulVec (eU c) ≤ 0
    rw [t09_quadForm_spectral S hS (eU c)]
    have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU c) = c := eU.left_inv c
    rw [hUt]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : Q i
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)
    · rw [hc i hi]; simp

private lemma t09_exists_pos_subspace_of_posInertia {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    ∃ V : Submodule ℝ (n → ℝ),
      Module.finrank ℝ V = posInertia S hS ∧
      ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v := by
  classical
  set U : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t09_unitary_mulVec_equiv S hS
  let eU : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := U.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r x => by simp [Matrix.mulVec_smul]
      invFun := Uᵀ.mulVec
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  let P : n → Prop := fun i => 0 < hS.eigenvalues i
  refine ⟨(t09_coordSub P).map eU.toLinearMap, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq eU, t09_finrank_coordSub P]
    unfold posInertia
    congr 1
  · rintro _ ⟨c, hc, rfl⟩ hne
    have hc_ne : c ≠ 0 := fun h => hne (by simp [h])
    change 0 < eU c ⬝ᵥ S.mulVec (eU c)
    rw [t09_quadForm_spectral S hS (eU c)]
    have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU c) = c := eU.left_inv c
    rw [hUt]
    rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
    have hi₀P : 0 < hS.eigenvalues i₀ := by
      by_contra hnot; exact hi₀ (hc i₀ hnot)
    have hpos : 0 < hS.eigenvalues i₀ * (c i₀) ^ 2 := mul_pos hi₀P (sq_pos_of_ne_zero hi₀)
    have hnn : ∀ i : n, 0 ≤ hS.eigenvalues i * (c i) ^ 2 := by
      intro i
      by_cases hi : P i
      · exact mul_nonneg (le_of_lt hi) (sq_nonneg _)
      · rw [hc i hi]; simp
    exact Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

end SpectralHelpers

private lemma t09_maxAbs_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ maxAbs A := by
  classical
  unfold maxAbs
  have : ∀ (s : Finset (m × n)), 0 ≤ s.fold max (0 : ℝ) (fun p => |A p.1 p.2|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_max_of_le_right ih
  exact this Finset.univ

private lemma t09_abs_le_maxAbs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (i : m) (j : n) : |A i j| ≤ maxAbs A := by
  classical
  unfold maxAbs
  have hmem : (i, j) ∈ (Finset.univ : Finset (m × n)) := Finset.mem_univ _
  have hgen : ∀ (s : Finset (m × n)), (i, j) ∈ s →
      |A i j| ≤ s.fold max (0 : ℝ) (fun p => |A p.1 p.2|) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs (Finset.notMem_empty _)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hms
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hms)
  exact hgen Finset.univ hmem

private lemma t09_const_mulVec {α : Type*} [Fintype α] (β : ℝ) (v : α → ℝ) :
    (Matrix.of (fun _ _ : α => β)).mulVec v = fun _ => β * ∑ j, v j := by
  funext i; unfold Matrix.mulVec dotProduct; simp [← Finset.mul_sum]

private lemma t09_quadForm_symPart {n : Type*} [Fintype n] (G : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (symPart G).mulVec v = v ⬝ᵥ G.mulVec v := by
  unfold symPart
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have htr : v ⬝ᵥ Gᵀ.mulVec v = v ⬝ᵥ G.mulVec v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, smul_eq_mul]
  ring

private lemma t09_simplexTangentOption_inj {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (simplexTangentOption n).mulVec := by
  intro u₁ u₂ heq
  funext i
  have h := congrFun heq (some i)
  simp only [Matrix.mulVec, dotProduct, simplexTangentOption, Matrix.of_apply] at h
  simpa using h

private lemma t09_simplexTangentOption_sum_zero {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) : ∑ i : Option n, (simplexTangentOption n).mulVec u i = 0 := by
  rw [Fintype.sum_option]
  have hnone : (simplexTangentOption n).mulVec u none = -(∑ j : n, u j) := by
    simp [Matrix.mulVec, dotProduct, simplexTangentOption, Finset.sum_neg_distrib]
  have hsome : ∀ i : n, (simplexTangentOption n).mulVec u (some i) = u i := by
    intro i; simp [Matrix.mulVec, dotProduct, simplexTangentOption]
  simp only [hnone, hsome]
  ring

private lemma t09_box_avi_to_lcp {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (q : n → ℝ) (Rbox : ℝ) (hR : 0 < Rbox)
    (z : n → ℝ)
    (havi : SolvesAVI (boxSet (fun _ => (0 : ℝ)) (fun _ => Rbox)) G q z)
    (hstrict : ∀ i, z i < Rbox) :
    SolvesLCP G q z := by
  have hz0 : ∀ i, 0 ≤ z i := fun i => (havi.1 i).1
  have hGzq_nn : ∀ i, 0 ≤ (G.mulVec z + q) i := by
    intro i
    let y : n → ℝ := Function.update z i Rbox
    have hy_mem : y ∈ boxSet (fun _ => (0 : ℝ)) (fun _ => Rbox) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, le_of_lt hR]
      · simp [y, hj, havi.1 j]
    have hdot := havi.2 y hy_mem
    have hsum : (G.mulVec z + q) ⬝ᵥ (y - z) = (G.mulVec z + q) i * (Rbox - z i) := by
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum] at hdot
    have hpos : 0 < Rbox - z i := sub_pos.mpr (hstrict i)
    exact nonneg_of_mul_nonneg_left hdot hpos
  have hcomp : z ⬝ᵥ (G.mulVec z + q) = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hzi_pos : 0 < z i := lt_of_le_of_ne (hz0 i) (Ne.symm hzi)
      let y : n → ℝ := Function.update z i 0
      have hy_mem : y ∈ boxSet (fun _ => (0 : ℝ)) (fun _ => Rbox) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [y, le_of_lt hR]
        · simp [y, hj, havi.1 j]
      have hdot := havi.2 y hy_mem
      have hsum : (G.mulVec z + q) ⬝ᵥ (y - z) = -((G.mulVec z + q) i * z i) := by
        unfold dotProduct
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hj; simp [y, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hdot
      have hle0 : (G.mulVec z + q) i ≤ 0 := by nlinarith only [hdot, hzi_pos]
      have heq0 : (G.mulVec z + q) i = 0 := le_antisymm hle0 (hGzq_nn i)
      simp [heq0]
  exact ⟨hz0, hGzq_nn, hcomp⟩

private lemma t09_lcp_to_box_avi {n : Type*} [Fintype n]
    (G : Matrix n n ℝ) (q : n → ℝ) (Rbox : ℝ) (z : n → ℝ)
    (hlcp : SolvesLCP G q z) (hle : ∀ i, z i ≤ Rbox) :
    SolvesAVI (boxSet (fun _ => (0 : ℝ)) (fun _ => Rbox)) G q z := by
  refine ⟨fun i => ⟨hlcp.1 i, hle i⟩, fun y hy => ?_⟩
  rw [dotProduct_sub]
  have h1 : 0 ≤ (G.mulVec z + q) ⬝ᵥ y := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlcp.2.1 i) (hy i).1
  have h2 : (G.mulVec z + q) ⬝ᵥ z = 0 := by rw [dotProduct_comm]; exact hlcp.2.2
  linarith only [h1, h2]

theorem t09_entrywise_positive_lcp_and_strict_copositive_box
    {n : Type*} [Fintype n] [DecidableEq n] :
    (∀ (C : Matrix (Option n) (Option n) ℝ),
      symPosInertia C = 2 →
      symPosInertia ((simplexTangentOption n)ᵀ * C * simplexTangentOption n) = 2 →
      let β : ℝ := 1 + maxAbs C
      let G : Matrix (Option n) (Option n) ℝ := Matrix.of (fun _ _ => β) - C
      (∀ i j, 1 ≤ G i j) ∧
      IsStrictlyCopositive G ∧
      symNegInertia G = 2 ∧
      (∀ z : Option n → ℝ, SolvesLCP G (fun _ => -1) z →
        z ≠ 0 ∧ 0 < ∑ i, z i ∧
        IsSymmetricNash C (fun i => z i / ∑ j, z j)) ∧
      (∀ x : Option n → ℝ, IsSymmetricNash C x →
        ∃ m : ℝ, 1 ≤ m ∧
          (∀ i, m ≤ (G.mulVec x) i) ∧ (∃ i, (G.mulVec x) i = m) ∧
          SolvesLCP G (fun _ => -1) (fun i => x i / m))) ∧
    (∀ (G : Matrix n n ℝ), (∀ i j, 1 ≤ G i j) →
      ∀ z : n → ℝ,
        SolvesAVI (boxSet (fun _ => (0 : ℝ)) (fun _ => (2 : ℝ))) G (fun _ => -1) z ↔
        SolvesLCP G (fun _ => -1) z) ∧
    (∀ (G : Matrix n n ℝ) (q : n → ℝ) (mG Rbox : ℝ),
      0 < mG → 0 < Rbox →
      (∀ y : n → ℝ, (∀ i, 0 ≤ y i) → mG * (∑ i, y i) ^ 2 ≤ y ⬝ᵥ G.mulVec y) →
      (∀ i, |q i| < mG * Rbox) →
      ∀ z : n → ℝ,
        SolvesAVI (boxSet (fun _ => (0 : ℝ)) (fun _ => Rbox)) G q z ↔
        SolvesLCP G q z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hposC hposT
    dsimp only
    set β : ℝ := 1 + maxAbs C
    set G : Matrix (Option n) (Option n) ℝ := Matrix.of (fun _ _ => β) - C
    have hβ_ge1 : 1 ≤ β := by linarith only [t09_maxAbs_nonneg C]
    have hG_ge1 : ∀ i j, 1 ≤ G i j := by
      intro i j
      have hC := (abs_le.mp (t09_abs_le_maxAbs C i j)).2
      simp only [G, Matrix.sub_apply, Matrix.of_apply]
      linarith only [hC]
    have hG_scop : IsStrictlyCopositive G := by
      intro y hy0 hyne
      have hsum_pos : 0 < ∑ i, y i := by
        rcases Function.ne_iff.mp hyne with ⟨i₀, hi₀⟩
        have hpos : 0 < y i₀ := lt_of_le_of_ne (hy0 i₀) (Ne.symm hi₀)
        exact Finset.sum_pos' (fun i _ => hy0 i) ⟨i₀, Finset.mem_univ i₀, hpos⟩
      have hlb : (∑ i, y i) ^ 2 ≤ y ⬝ᵥ G.mulVec y := by
        unfold dotProduct Matrix.mulVec
        have heq : (∑ i, y i) ^ 2 = ∑ i, y i * ∑ j, 1 * y j := by
          simp only [one_mul, ← Finset.sum_mul, sq]
        rw [heq]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hy0 i)
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hG_ge1 i j) (hy0 j)
      have hsq_pos : 0 < (∑ i, y i) ^ 2 := sq_pos_of_pos hsum_pos
      linarith only [hlb, hsq_pos]
    have hG_quad : ∀ v : Option n → ℝ,
        v ⬝ᵥ (symPart G).mulVec v = β * (∑ i, v i) ^ 2 - v ⬝ᵥ (symPart C).mulVec v := by
      intro v
      rw [t09_quadForm_symPart G v, t09_quadForm_symPart C v]
      have hsub : G.mulVec v = (Matrix.of (fun _ _ => β)).mulVec v - C.mulVec v := by
        dsimp only [G]; exact Matrix.sub_mulVec _ _ _
      rw [hsub, dotProduct_sub, t09_const_mulVec]
      congr 1
      unfold dotProduct
      rw [← Finset.sum_mul]; ring
    have hG_neg2 : symNegInertia G = 2 := by
      unfold symNegInertia
      apply le_antisymm
      · rcases t09_exists_nonpos_subspace_of_posInertia (symPart C) (symPart_isHermitian C) with
          ⟨W, hWdim, hWnonpos⟩
        have hW_psd : ∀ v ∈ W, 0 ≤ v ⬝ᵥ (symPart G).mulVec v := by
          intro v hv
          rw [hG_quad v]
          have h1 : 0 ≤ β * (∑ i, v i) ^ 2 := mul_nonneg (by linarith only [hβ_ge1]) (sq_nonneg _)
          have h2 : v ⬝ᵥ (symPart C).mulVec v ≤ 0 := hWnonpos v hv
          linarith only [h1, h2]
        have hle := t09_negInertia_le_of_psd_subspace (symPart G) (symPart_isHermitian G) W hW_psd
        have hposC' : posInertia (symPart C) (symPart_isHermitian C) = 2 := hposC
        have hpos_le : 2 ≤ Fintype.card (Option n) := by
          rw [← hposC']; unfold posInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
        omega
      · set T : Matrix (Option n) n ℝ := simplexTangentOption n
        set CT : Matrix n n ℝ := Tᵀ * C * T
        rcases t09_exists_pos_subspace_of_posInertia (symPart CT) (symPart_isHermitian CT) with
          ⟨V, hVdim, hVpos⟩
        let Vimg : Submodule ℝ (Option n → ℝ) := V.map T.mulVecLin
        have hfin : Module.finrank ℝ Vimg = 2 := by
          have hlin_eq : Module.finrank ℝ Vimg = Module.finrank ℝ V := by
            let eV : V ≃ₗ[ℝ] Vimg :=
              LinearEquiv.ofBijective
                (T.mulVecLin.restrict (p := V) (q := Vimg) (fun x hx => ⟨x, hx, rfl⟩))
                ⟨fun a b h => Subtype.ext (t09_simplexTangentOption_inj (congrArg Subtype.val h)),
                 fun ⟨y, ⟨x, hx, hy⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
            exact (LinearEquiv.finrank_eq eV).symm
          rw [hlin_eq, hVdim]
          exact hposT
        have hneg : ∀ v ∈ Vimg, v ≠ 0 → v ⬝ᵥ (symPart G).mulVec v < 0 := by
          rintro _ ⟨u, huV, rfl⟩ hne
          have hu_ne : u ≠ 0 := fun h => hne (by simp [h])
          change T.mulVec u ⬝ᵥ (symPart G).mulVec (T.mulVec u) < 0
          rw [hG_quad (T.mulVec u), t09_simplexTangentOption_sum_zero u]
          have hpull : T.mulVec u ⬝ᵥ (symPart C).mulVec (T.mulVec u) =
              u ⬝ᵥ (symPart CT).mulVec u := by
            rw [t09_quadForm_symPart C, t09_quadForm_symPart CT]
            symm
            dsimp only [CT]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [hpull]
          have hpos_u := hVpos u huV hu_ne
          linarith only [hpos_u]
        have hge := t09_le_negInertia_of_neg_subspace (symPart G) (symPart_isHermitian G) Vimg hneg
        omega
    refine ⟨hG_ge1, hG_scop, hG_neg2, ?_, ?_⟩
    · intro z hlcp
      have hz_ne : z ≠ 0 := by
        intro h0
        have h := hlcp.2.1 none
        simp [h0] at h
        linarith only [h]
      have hsum_pos : 0 < ∑ i, z i := by
        rcases Function.ne_iff.mp hz_ne with ⟨i₀, hi₀⟩
        exact Finset.sum_pos' (fun i _ => hlcp.1 i)
          ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hlcp.1 i₀) (Ne.symm hi₀)⟩
      refine ⟨hz_ne, hsum_pos, ?_⟩
      set s : ℝ := ∑ j, z j
      set x : Option n → ℝ := fun i => z i / s
      have hx_simp : x ∈ stdSimplex (Option n) := by
        refine ⟨fun i => div_nonneg (hlcp.1 i) (le_of_lt hsum_pos), ?_⟩
        simp only [x, ← Finset.sum_div]
        exact div_self (ne_of_gt hsum_pos)
      refine ⟨hx_simp, ?_⟩
      intro x' hx'
      have hGmul : ∀ w : Option n → ℝ, w ∈ stdSimplex (Option n) →
          w ⬝ᵥ G.mulVec z = β * s - w ⬝ᵥ C.mulVec z := by
        intro w hw
        have h1 : G.mulVec z = (Matrix.of (fun _ _ => β)).mulVec z - C.mulVec z := by
          dsimp only [G]; exact Matrix.sub_mulVec _ _ _
        rw [h1, dotProduct_sub, t09_const_mulVec]
        congr 1
        unfold dotProduct
        rw [← Finset.sum_mul, hw.2, one_mul]
      have hGx'_ge1 : 1 ≤ x' ⬝ᵥ G.mulVec z := by
        have h0 : 0 ≤ x' ⬝ᵥ (G.mulVec z + fun _ => -1) := by
          unfold dotProduct
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hx'.1 i) (hlcp.2.1 i)
        have h1 : x' ⬝ᵥ (G.mulVec z + fun _ => -1) = x' ⬝ᵥ G.mulVec z - 1 := by
          rw [dotProduct_add]
          have : x' ⬝ᵥ (fun _ : Option n => (-1 : ℝ)) = -1 := by
            unfold dotProduct; simp [hx'.2]
          linarith only [this]
        linarith only [h0, h1]
      have hGx_eq1 : x ⬝ᵥ G.mulVec z = 1 := by
        have h0 : z ⬝ᵥ (G.mulVec z + fun _ => -1) = 0 := hlcp.2.2
        have h1 : z ⬝ᵥ (G.mulVec z + fun _ => -1) = z ⬝ᵥ G.mulVec z - s := by
          rw [dotProduct_add]
          have : z ⬝ᵥ (fun _ : Option n => (-1 : ℝ)) = -s := by
            unfold dotProduct; simp [s]
          linarith only [this]
        have hzG : z ⬝ᵥ G.mulVec z = s := by linarith only [h0, h1]
        have hdiv : x ⬝ᵥ G.mulVec z = (z ⬝ᵥ G.mulVec z) / s := by
          unfold dotProduct; simp only [x, div_mul_eq_mul_div, ← Finset.sum_div]
        rw [hdiv, hzG, div_self (ne_of_gt hsum_pos)]
      have hCx_le : x' ⬝ᵥ C.mulVec z ≤ x ⬝ᵥ C.mulVec z := by
        rw [hGmul x' hx'] at hGx'_ge1
        rw [hGmul x hx_simp] at hGx_eq1
        linarith only [hGx'_ge1, hGx_eq1]
      have hscale : ∀ w : Option n → ℝ, w ⬝ᵥ C.mulVec x = (w ⬝ᵥ C.mulVec z) / s := by
        intro w
        have hx_smul : x = s⁻¹ • z := by funext i; simp [x, div_eq_inv_mul]
        rw [hx_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
      rw [hscale x', hscale x]
      exact div_le_div_of_nonneg_right hCx_le (le_of_lt hsum_pos)
    · intro x hNash
      have hGx_ge1 : ∀ i, 1 ≤ (G.mulVec x) i := by
        intro i
        unfold Matrix.mulVec dotProduct
        calc (1 : ℝ) = ∑ j : Option n, 1 * x j := by simp [hNash.1.2]
          _ ≤ ∑ j : Option n, G i j * x j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hG_ge1 i j) (hNash.1.1 j)
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => (G.mulVec x) i)
      have hm_le : ∀ i, m ≤ (G.mulVec x) i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
      have hm_att : ∃ i, (G.mulVec x) i = m := by
        rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (G.mulVec x) i) with
          ⟨i₀, _, hi₀⟩
        exact ⟨i₀, hi₀.symm⟩
      rcases hm_att with ⟨i₀, hi₀⟩
      have hm_ge1 : 1 ≤ m := hi₀ ▸ hGx_ge1 i₀
      have hm_pos : 0 < m := by linarith only [hm_ge1]
      refine ⟨m, hm_ge1, hm_le, ⟨i₀, hi₀⟩, ?_⟩
      set z : Option n → ℝ := fun i => x i / m
      have hz0 : ∀ i, 0 ≤ z i := fun i => div_nonneg (hNash.1.1 i) (le_of_lt hm_pos)
      have hGz : ∀ i, (G.mulVec z) i = (G.mulVec x) i / m := by
        intro i
        have hz_smul : z = m⁻¹ • x := by funext j; simp [z, div_eq_inv_mul]
        rw [hz_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      have hGz_ge1 : ∀ i, 0 ≤ (G.mulVec z + (fun _ : Option n => (-1 : ℝ))) i := by
        intro i
        change 0 ≤ (G.mulVec z) i + (-1 : ℝ)
        rw [hGz i]
        have : 1 ≤ (G.mulVec x) i / m := (one_le_div hm_pos).mpr (hm_le i)
        linarith only [this]
      have hxG_eq_m : x ⬝ᵥ G.mulVec x = m := by
        have hge : m ≤ x ⬝ᵥ G.mulVec x := by
          unfold dotProduct
          calc m = ∑ i : Option n, x i * m := by rw [← Finset.sum_mul, hNash.1.2, one_mul]
            _ ≤ ∑ i : Option n, x i * (G.mulVec x) i :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm_le i) (hNash.1.1 i)
        have hle : x ⬝ᵥ G.mulVec x ≤ m := by
          let ei : Option n → ℝ := Pi.single i₀ 1
          have hei : ei ∈ stdSimplex (Option n) := by
            refine ⟨fun i => by by_cases h : i = i₀ <;> simp [ei, h], ?_⟩
            simp [ei]
          have hopt := hNash.2 ei hei
          have h1 : x ⬝ᵥ G.mulVec x = β - x ⬝ᵥ C.mulVec x := by
            have hsub : G.mulVec x = (Matrix.of (fun _ _ => β)).mulVec x - C.mulVec x := by
              dsimp only [G]; exact Matrix.sub_mulVec _ _ _
            rw [hsub, dotProduct_sub, t09_const_mulVec]
            congr 1
            unfold dotProduct
            rw [← Finset.sum_mul, hNash.1.2, mul_one, one_mul]
          have h2 : ei ⬝ᵥ G.mulVec x = β - ei ⬝ᵥ C.mulVec x := by
            have hsub : G.mulVec x = (Matrix.of (fun _ _ => β)).mulVec x - C.mulVec x := by
              dsimp only [G]; exact Matrix.sub_mulVec _ _ _
            rw [hsub, dotProduct_sub, t09_const_mulVec]
            congr 1
            unfold dotProduct
            rw [← Finset.sum_mul, hNash.1.2, hei.2, mul_one, one_mul]
          have h3 : ei ⬝ᵥ G.mulVec x = (G.mulVec x) i₀ := by
            unfold dotProduct
            rw [Finset.sum_eq_single i₀]
            · simp [ei]
            · intro j _ hj; simp [ei, Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          linarith only [hopt, h1, h2, h3, hi₀]
        exact le_antisymm hle hge
      have hcomp : z ⬝ᵥ (G.mulVec z + fun _ => -1) = 0 := by
        rw [dotProduct_add]
        have h1 : z ⬝ᵥ G.mulVec z = (x ⬝ᵥ G.mulVec x) / m ^ 2 := by
          have hz_smul : z = m⁻¹ • x := by funext j; simp [z, div_eq_inv_mul]
          rw [hz_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          field_simp [ne_of_gt hm_pos]
        have h2 : z ⬝ᵥ (fun _ : Option n => (-1 : ℝ)) = -(1 / m) := by
          unfold dotProduct
          simp only [z, mul_neg, mul_one, Finset.sum_neg_distrib, ← Finset.sum_div, hNash.1.2]
        rw [h1, h2, hxG_eq_m]
        field_simp [ne_of_gt hm_pos]
        ring
      exact ⟨hz0, hGz_ge1, hcomp⟩
  · intro G hG z
    constructor
    · intro havi
      refine t09_box_avi_to_lcp G (fun _ => -1) 2 (by norm_num) z havi ?_
      intro i
      by_contra hge
      have hzi2 : z i = 2 := le_antisymm (havi.1 i).2 (not_lt.mp hge)
      have hGz_ge2 : 2 ≤ (G.mulVec z) i := by
        unfold Matrix.mulVec dotProduct
        calc (2 : ℝ) = 1 * z i := by linarith only [hzi2]
          _ ≤ G i i * z i := mul_le_mul_of_nonneg_right (hG i i) (havi.1 i).1
          _ ≤ ∑ j : n, G i j * z j :=
              Finset.single_le_sum (fun j _ => mul_nonneg (by linarith only [hG i j]) (havi.1 j).1)
                (Finset.mem_univ i)
      let y : n → ℝ := Function.update z i 0
      have hy : y ∈ boxSet (fun _ => (0 : ℝ)) (fun _ => (2 : ℝ)) := by
        intro j; by_cases hj : j = i
        · subst hj; simp [y]
        · simp [y, hj, havi.1 j]
      have hdot := havi.2 y hy
      have hsum : (G.mulVec z + fun _ => -1) ⬝ᵥ (y - z) = -2 * ((G.mulVec z) i - 1) := by
        unfold dotProduct
        rw [Finset.sum_eq_single i]
        · simp [y, hzi2]; ring
        · intro j _ hj; simp [y, hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum] at hdot
      linarith only [hdot, hGz_ge2]
    · intro hlcp
      refine t09_lcp_to_box_avi G (fun _ => -1) 2 z hlcp ?_
      intro i
      by_cases hzi : z i = 0
      · linarith only [hzi]
      · have hzi_pos : 0 < z i := lt_of_le_of_ne (hlcp.1 i) (Ne.symm hzi)
        have hcomp_i : z i * (G.mulVec z + (fun _ : n => (-1 : ℝ))) i = 0 := by
          have hsum0 := hlcp.2.2
          unfold dotProduct at hsum0
          have hnn : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ z j * (G.mulVec z + (fun _ : n => (-1 : ℝ))) j :=
            fun j _ => mul_nonneg (hlcp.1 j) (hlcp.2.1 j)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
        have hGz_eq1 : (G.mulVec z) i = 1 := by
          have h0 : (G.mulVec z + (fun _ : n => (-1 : ℝ))) i = 0 :=
            (mul_eq_zero.mp hcomp_i).resolve_left (ne_of_gt hzi_pos)
          change (G.mulVec z) i + (-1 : ℝ) = 0 at h0
          linarith only [h0]
        have hzi_le : z i ≤ (G.mulVec z) i := by
          unfold Matrix.mulVec dotProduct
          calc z i = 1 * z i := (one_mul _).symm
            _ ≤ G i i * z i := mul_le_mul_of_nonneg_right (hG i i) (hlcp.1 i)
            _ ≤ ∑ j : n, G i j * z j :=
                Finset.single_le_sum (fun j _ => mul_nonneg (by linarith only [hG i j]) (hlcp.1 j))
                  (Finset.mem_univ i)
        linarith only [hzi_le, hGz_eq1]
  · intro G q mG Rbox hmG hR hcoerc hq z
    constructor
    · intro havi
      refine t09_box_avi_to_lcp G q Rbox hR z havi ?_
      have hdot0 := havi.2 0 (fun j => ⟨le_rfl, le_of_lt hR⟩)
      have hquad : z ⬝ᵥ G.mulVec z ≤ -(q ⬝ᵥ z) := by
        rw [zero_sub, dotProduct_neg, add_dotProduct] at hdot0
        rw [dotProduct_comm z (G.mulVec z)]
        linarith only [hdot0]
      have hsum_lt : ∑ i, z i < Rbox := by
        by_cases hs0 : ∑ i, z i = 0
        · linarith only [hs0, hR]
        · have hs_pos : 0 < ∑ i, z i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (havi.1 i).1) (Ne.symm hs0)
          have hco := hcoerc z (fun i => (havi.1 i).1)
          have hq_lt : -(q ⬝ᵥ z) < mG * Rbox * ∑ i, z i := by
            unfold dotProduct
            rw [← Finset.sum_neg_distrib, Finset.mul_sum]
            rcases Finset.exists_ne_zero_of_sum_ne_zero hs0 with ⟨i₀, _, hi₀⟩
            have hi₀_pos : 0 < z i₀ := lt_of_le_of_ne (havi.1 i₀).1 hi₀.symm
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
            · have h1 : -q i ≤ |q i| := neg_le_abs (q i)
              have h2 : |q i| ≤ mG * Rbox := le_of_lt (hq i)
              nlinarith only [h1, h2, (havi.1 i).1]
            · have h1 : -q i₀ ≤ |q i₀| := neg_le_abs (q i₀)
              have h2 : |q i₀| < mG * Rbox := hq i₀
              nlinarith only [h1, h2, hi₀_pos]
          have hlt_m : mG * ∑ i, z i < mG * Rbox := by
            have hsq : mG * (∑ i, z i) * (∑ i, z i) < mG * Rbox * (∑ i, z i) := by
              nlinarith only [hco, hquad, hq_lt]
            exact lt_of_mul_lt_mul_right hsq (le_of_lt hs_pos)
          exact lt_of_mul_lt_mul_left hlt_m (le_of_lt hmG)
      intro i
      have hle_sum : z i ≤ ∑ j, z j :=
        Finset.single_le_sum (fun j _ => (havi.1 j).1) (Finset.mem_univ i)
      linarith only [hle_sum, hsum_lt]
    · intro hlcp
      refine t09_lcp_to_box_avi G q Rbox z hlcp ?_
      have hquad : z ⬝ᵥ G.mulVec z = -(q ⬝ᵥ z) := by
        have h := hlcp.2.2
        rw [dotProduct_add, dotProduct_comm z q] at h
        linarith only [h]
      have hsum_le : ∑ i, z i ≤ Rbox := by
        by_cases hs0 : ∑ i, z i = 0
        · linarith only [hs0, hR]
        · have hs_pos : 0 < ∑ i, z i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hlcp.1 i) (Ne.symm hs0)
          have hco := hcoerc z hlcp.1
          have hq_le : -(q ⬝ᵥ z) ≤ mG * Rbox * ∑ i, z i := by
            unfold dotProduct
            rw [← Finset.sum_neg_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : -q i ≤ |q i| := neg_le_abs (q i)
            have h2 : |q i| ≤ mG * Rbox := le_of_lt (hq i)
            nlinarith only [h1, h2, hlcp.1 i]
          have hle_m : mG * ∑ i, z i ≤ mG * Rbox := by
            have hsq : mG * (∑ i, z i) * (∑ i, z i) ≤ mG * Rbox * (∑ i, z i) := by
              nlinarith only [hco, hquad, hq_le]
            exact le_of_mul_le_mul_right hsq hs_pos
          exact le_of_mul_le_mul_left hle_m hmG
      intro i
      have hle_sum : z i ≤ ∑ j, z j :=
        Finset.single_le_sum (fun j _ => hlcp.1 j) (Finset.mem_univ i)
      linarith only [hle_sum, hsum_le]

end StronglyPolyVI
