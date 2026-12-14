-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T07 — Sparsity-Two Bimatrix Circuit Reduction and Fixed-Point Decoding
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma t07_evalGate_eq {M : ℕ} (gate : (r : Fin M) → GateKind M r)
    (t : Fin 2 → ℝ) (r : Fin M) :
    evalGate gate t r =
      match gate r with
      | .clipInput a => max 0 (1 - t a)
      | .linear i j _ _ α β γ => α * evalGate gate t i + β * evalGate gate t j + γ
      | .interiorMax i _ => max 0 (evalGate gate t i) := by
  conv_lhs => rw [evalGate]
  rfl

private lemma t07_sum_ite_mul {M : ℕ} (r : Fin M) (a : ℝ) (w : Fin M → ℝ) :
    ∑ s : Fin M, (if s = r then a else 0) * w s = a * w r := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma t07_dot_ite {M : ℕ} (r : Fin M) (a : ℝ) (w : Fin M → ℝ) :
    (fun s => if s = r then a else 0) ⬝ᵥ w = a * w r :=
  t07_sum_ite_mul r a w

private lemma t07_sum_neg_ite_mul {M : ℕ} (r : Fin M) (w : Fin M → ℝ) :
    ∑ s : Fin M, -(if s = r then (1 : ℝ) else 0) * w s = -w r := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma t07_sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  unfold dotProduct; exact Fintype.sum_sum_type _

/-- Supporting non-vacuity witness for `Canonical2DCircuit` (`M = 4`, last two gates constant `0`,
`B₀ = 1`). -/
theorem nv_canonical2DCircuit_nonempty : Nonempty (Canonical2DCircuit 4) := by
  let g : (r : Fin 4) → GateKind 4 r := fun r =>
    if h0 : r.val = 0 then .clipInput 0
    else if h1 : r.val = 1 then .clipInput 1
    else .linear ⟨0, by omega⟩ ⟨0, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) 0 0 0
  have hg2 : evalGate g = fun t r =>
      if r.val = 0 then max 0 (1 - t 0)
      else if r.val = 1 then max 0 (1 - t 1)
      else 0 := by
    funext t r
    rw [t07_evalGate_eq]
    fin_cases r <;> simp [g]
  refine ⟨{
    hM := le_rfl
    out₁ := ⟨2, by omega⟩
    out₂ := ⟨3, by omega⟩
    hout₁ := by decide
    hout₂ := by decide
    hout_ne := by decide
    gate := g
    hgate0 := by simp [g]
    hgate1 := by simp [g]
    hgate_ge2 := fun r hr => by
      have h0 : r.val ≠ 0 := by omega
      have h1 : r.val ≠ 1 := by omega
      simp only [g, h0, h1, ↓reduceDIte]
    B₀ := 1
    hB₀ := le_rfl
    hcoeff_bound := fun r => by
      fin_cases r <;> norm_num [g]
    hout_unit := fun t _ => by
      rw [hg2]
      norm_num
  }⟩

section SpectralTwoPairNeg

private lemma t07_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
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

private def t07_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t07_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t07_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t07_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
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

private lemma t07_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t07_negInertia_two_pair {α : Type*} [Fintype α] [DecidableEq α]
    (S : Matrix α α ℝ) (hS : S.IsHermitian)
    (a₁ b₁ a₂ b₂ : α) (W₀ : ℝ) (hW₀ : 0 < W₀)
    (hab₁ : a₁ ≠ b₁) (ha₁₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂)
    (hb₁a₂ : b₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hab₂ : a₂ ≠ b₂)
    (hquad : ∀ v : α → ℝ, v ⬝ᵥ S.mulVec v = W₀ * (v a₁ * v b₁ + v a₂ * v b₂)) :
    negInertia S hS = 2 := by
  classical
  set U : Matrix α α ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t07_unitary_mulVec_equiv S hS
  let eU : (α → ℝ) ≃ₗ[ℝ] (α → ℝ) :=
    { toFun := U.mulVec, map_add' := Matrix.mulVec_add U,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Uᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  apply le_antisymm
  · let Vneg : Submodule ℝ (α → ℝ) :=
      (t07_coordSub (fun i => hS.eigenvalues i < 0)).map eU.toLinearMap
    let φ : (α → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v k => if k = 0 then v a₁ - v b₁ else v a₂ - v b₂
        map_add' := fun v w => by funext k; by_cases hk : k = 0 <;> simp [hk] <;> ring
        map_smul' := fun r v => by funext k; by_cases hk : k = 0 <;> simp [hk] <;> ring }
    let W : Submodule ℝ (α → ℝ) := LinearMap.ker φ
    have hfinV : Module.finrank ℝ Vneg = negInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eU, t07_finrank_coordSub]; rfl
    have hfinW : Fintype.card α - 2 ≤ Module.finrank ℝ W := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_pi] using this
      rw [Module.finrank_pi] at hrn
      dsimp only [W]; omega
    have hdisj : Vneg ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hlt0 : eU c ⬝ᵥ S.mulVec (eU c) < 0 := by
        rw [t07_quadForm_spectral S hS (eU c)]
        have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU c) = c := eU.left_inv c
        rw [hUt]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : hS.eigenvalues i₀ < 0 := by by_contra h; exact hi₀ (hc i₀ h)
        have hpos : 0 < ∑ i : α, -(hS.eigenvalues i * (c i) ^ 2) :=
          Finset.sum_pos' (fun i _ => by
              by_cases hi : hS.eigenvalues i < 0
              · have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (sq_nonneg (c i)); linarith only [this]
              · rw [hc i hi]; simp)
            ⟨i₀, Finset.mem_univ i₀, by have := mul_neg_of_neg_of_pos hi₀P (sq_pos_of_ne_zero hi₀); linarith only [this]⟩
        rw [Finset.sum_neg_distrib] at hpos; linarith only [hpos]
      have hker0 := congrFun hvW 0
      have hker1 := congrFun hvW 1
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply,
        Fin.one_eq_zero_iff, Nat.succ_ne_self] at hker0 hker1
      have h1 : eU c a₁ = eU c b₁ := sub_eq_zero.mp hker0
      have h2 : eU c a₂ = eU c b₂ := sub_eq_zero.mp hker1
      have hge0 : 0 ≤ eU c ⬝ᵥ S.mulVec (eU c) := by
        rw [hquad (eU c), h1, h2]
        exact mul_nonneg (le_of_lt hW₀) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vneg W
    rw [hdisj, finrank_bot, add_zero, hfinV] at hdim
    have hle : Module.finrank ℝ (Vneg ⊔ W : Submodule ℝ (α → ℝ)) ≤ Fintype.card α := by
      have := Submodule.finrank_le (Vneg ⊔ W); rwa [Module.finrank_pi] at this
    have hcard_ge2 : 2 ≤ Fintype.card α := by
      have hsub : ({a₁, a₂} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_pair ha₁₂] at hsub; exact hsub
    omega
  · let ψ : (Fin 2 → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := fun c x =>
          (if x = a₁ then c 0 else 0) - (if x = b₁ then c 0 else 0) +
          (if x = a₂ then c 1 else 0) - (if x = b₂ then c 1 else 0)
        map_add' := fun c d => by funext x; simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun r c => by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    have hψ_inj : Function.Injective ψ := by
      intro c d heq
      funext k
      fin_cases k
      · change c 0 = d 0
        have h := congrFun heq a₁
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hab₁, ha₁₂, ha₁b₂] at h
        linarith only [h]
      · change c 1 = d 1
        have h := congrFun heq a₂
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, ha₁₂.symm, hb₁a₂.symm, hab₂] at h
        linarith only [h]
    let V : Submodule ℝ (α → ℝ) := LinearMap.range ψ
    have hfinV : Module.finrank ℝ V = 2 := by
      have := LinearMap.finrank_range_of_inj hψ_inj
      simpa [Module.finrank_pi] using this
    let Wnn : Submodule ℝ (α → ℝ) :=
      (t07_coordSub (fun i => ¬ hS.eigenvalues i < 0)).map eU.toLinearMap
    have hfinW : Module.finrank ℝ Wnn = Fintype.card α - negInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eU, t07_finrank_coordSub]
      unfold negInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hdisj : V ⊓ Wnn = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hlt0 : ψ c ⬝ᵥ S.mulVec (ψ c) < 0 := by
        rw [hquad (ψ c)]
        have ha1 : ψ c a₁ = c 0 := by simp [ψ, hab₁, ha₁₂, ha₁b₂]
        have hb1 : ψ c b₁ = -c 0 := by simp [ψ, hab₁.symm, hb₁a₂, hb₁₂]
        have ha2 : ψ c a₂ = c 1 := by simp [ψ, ha₁₂.symm, hb₁a₂.symm, hab₂]
        have hb2 : ψ c b₂ = -c 1 := by simp [ψ, ha₁b₂.symm, hb₁₂.symm, hab₂.symm]
        rw [ha1, hb1, ha2, hb2]
        have hsq : 0 < c 0 ^ 2 + c 1 ^ 2 := by
          rcases Function.ne_iff.mp hc_ne with ⟨k, hk⟩
          fin_cases k
          · have : 0 < c 0 ^ 2 := sq_pos_of_ne_zero hk; nlinarith only [this, sq_nonneg (c 1)]
          · have : 0 < c 1 ^ 2 := sq_pos_of_ne_zero hk; nlinarith only [this, sq_nonneg (c 0)]
        nlinarith only [hW₀, hsq]
      rcases hvW with ⟨d, hd, hd_eq⟩
      have hge0 : 0 ≤ ψ c ⬝ᵥ S.mulVec (ψ c) := by
        rw [← hd_eq]
        change 0 ≤ eU d ⬝ᵥ S.mulVec (eU d)
        rw [t07_quadForm_spectral S hS (eU d)]
        have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU d) = d := eU.left_inv d
        rw [hUt]
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : ¬ hS.eigenvalues i < 0
        · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
        · rw [hd i hi]; simp
      linarith only [hlt0, hge0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V Wnn
    rw [hdisj, finrank_bot, add_zero, hfinV, hfinW] at hdim
    have hle : Module.finrank ℝ (V ⊔ Wnn : Submodule ℝ (α → ℝ)) ≤ Fintype.card α := by
      have := Submodule.finrank_le (V ⊔ Wnn); rwa [Module.finrank_pi] at this
    have hneg_le : negInertia S hS ≤ Fintype.card α := by
      unfold negInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega

end SpectralTwoPairNeg

private lemma t07_eval_bound {M : ℕ} (C : Canonical2DCircuit M) (t : Fin 2 → ℝ) (ht : ∀ a, 0 ≤ t a) :
    ∀ r : Fin M, |evalCircuit C t r| ≤ (2 * C.B₀) ^ (r.val + 1) := by
  have hB₀_pos : 0 < C.B₀ := by linarith only [C.hB₀]
  have h2B : 2 ≤ 2 * C.B₀ := by linarith only [C.hB₀]
  have haux : ∀ k : ℕ, ∀ r : Fin M, r.val = k → |evalGate C.gate t r| ≤ (2 * C.B₀) ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r hr
      subst hr
      rw [t07_evalGate_eq]
      have hcb := C.hcoeff_bound r
      cases hg : C.gate r with
      | clipInput a =>
        dsimp only
        have h0 : 0 ≤ max 0 (1 - t a) := le_max_left _ _
        have h1 : max 0 (1 - t a) ≤ 1 := max_le (by norm_num) (by linarith only [ht a])
        rw [abs_of_nonneg h0]
        exact le_trans h1 (one_le_pow₀ (by linarith only [h2B]))
      | interiorMax i hi =>
        dsimp only
        have hi_bnd := ih i.val hi i rfl
        have hpow_le : (2 * C.B₀) ^ (i.val + 1) ≤ (2 * C.B₀) ^ (r.val + 1) :=
          pow_le_pow_right₀ (by linarith only [h2B]) (by omega)
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by positivity) (le_trans (le_abs_self _) (le_trans hi_bnd hpow_le))
      | linear i j hi hj α β γ =>
        dsimp only
        rw [hg] at hcb
        have hi_bnd := ih i.val hi i rfl
        have hj_bnd := ih j.val hj j rfl
        have hi_le : |evalGate C.gate t i| ≤ (2 * C.B₀) ^ r.val :=
          le_trans hi_bnd (pow_le_pow_right₀ (by linarith only [h2B]) (by omega))
        have hj_le : |evalGate C.gate t j| ≤ (2 * C.B₀) ^ r.val :=
          le_trans hj_bnd (pow_le_pow_right₀ (by linarith only [h2B]) (by omega))
        have h1_le : (1 : ℝ) ≤ (2 * C.B₀) ^ r.val := one_le_pow₀ (by linarith only [h2B])
        calc |α * evalGate C.gate t i + β * evalGate C.gate t j + γ|
            ≤ |α * evalGate C.gate t i + β * evalGate C.gate t j| + |γ| := abs_add_le _ _
          _ ≤ |α * evalGate C.gate t i| + |β * evalGate C.gate t j| + |γ| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |α| * |evalGate C.gate t i| + |β| * |evalGate C.gate t j| + |γ| * 1 := by
              rw [abs_mul, abs_mul, mul_one]
          _ ≤ |α| * (2 * C.B₀) ^ r.val + |β| * (2 * C.B₀) ^ r.val + |γ| * (2 * C.B₀) ^ r.val := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · exact mul_le_mul_of_nonneg_left hi_le (abs_nonneg _)
              · exact mul_le_mul_of_nonneg_left hj_le (abs_nonneg _)
              · exact mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
          _ = (|α| + |β| + |γ|) * (2 * C.B₀) ^ r.val := by ring
          _ ≤ C.B₀ * (2 * C.B₀) ^ r.val :=
              mul_le_mul_of_nonneg_right hcb (by positivity)
          _ ≤ (2 * C.B₀) * (2 * C.B₀) ^ r.val :=
              mul_le_mul_of_nonneg_right (by linarith only [C.hB₀]) (by positivity)
          _ = (2 * C.B₀) ^ (r.val + 1) := (pow_succ' _ _).symm
  exact fun r => haux r.val r rfl

private lemma t07_homogenize_dot {M : ℕ} (C : Canonical2DCircuit M)
    (w : Fin M → ℝ) (const0 : ℝ) (x : Option (Fin M) → ℝ) (hx : ∑ i, x i = 1) :
    homogenizeAffine C w const0 ⬝ᵥ x = w ⬝ᵥ decodeZ C x + const0 := by
  unfold dotProduct homogenizeAffine decodeZ
  rw [Fintype.sum_option]
  have hsum_s : ∑ r : Fin M, ((const0 - ∑ s : Fin M, w s * gateShift C s) + S_dag C * w r) * x (some r) =
      (const0 - ∑ s : Fin M, w s * gateShift C s) * (∑ r : Fin M, x (some r)) +
      ∑ r : Fin M, w r * (S_dag C * x (some r)) := by
    have h1 : ∀ r : Fin M,
        ((const0 - ∑ s : Fin M, w s * gateShift C s) + S_dag C * w r) * x (some r) =
        (const0 - ∑ s : Fin M, w s * gateShift C s) * x (some r) +
        w r * (S_dag C * x (some r)) := fun r => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_s]
  have htot : x none + ∑ r : Fin M, x (some r) = 1 := by rwa [Fintype.sum_option] at hx
  have hcomb : (const0 - ∑ s : Fin M, w s * gateShift C s) * x none +
      (const0 - ∑ s : Fin M, w s * gateShift C s) * (∑ r : Fin M, x (some r)) =
      const0 - ∑ s : Fin M, w s * gateShift C s := by
    calc _ = (const0 - ∑ s : Fin M, w s * gateShift C s) * (x none + ∑ r : Fin M, x (some r)) := by ring
      _ = const0 - ∑ s : Fin M, w s * gateShift C s := by rw [htot, mul_one]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith only [hcomb]

private def t07_hVal {M : ℕ} (C : Canonical2DCircuit M) (j : Fin M × Bool) (w : Fin M → ℝ) : ℝ :=
  constraintW C j ⬝ᵥ w + constraintConst C j

private def t07_bVal {M : ℕ} (C : Canonical2DCircuit M) (t : Fin 2 → ℝ) (j : Fin M × Bool) : ℝ :=
  if j = (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩, true) then t 0
  else if j = (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩, true) then t 1
  else 0

private lemma t07_constraintW_zero_of_lt {M : ℕ} (C : Canonical2DCircuit M)
    (j : Fin M × Bool) (r : Fin M) (hjr : j.1 < r) :
    constraintW C j r = 0 := by
  unfold constraintW
  cases hg : C.gate j.1 with
  | clipInput a =>
    cases j.2 <;> simp [ne_of_gt hjr]
  | interiorMax i hi =>
    cases j.2
    · simp [ne_of_gt hjr]
    · simp [ne_of_gt hjr, ne_of_gt (lt_trans hi hjr)]
  | linear i k hi hk α β γ =>
    cases j.2 <;> simp [ne_of_gt hjr, ne_of_gt (lt_trans hi hjr), ne_of_gt (lt_trans hk hjr)]

private lemma t07_constraintW_abs_le_B0 {M : ℕ} (C : Canonical2DCircuit M)
    (j : Fin M × Bool) (r : Fin M) (hjr : r < j.1) :
    |constraintW C j r| ≤ C.B₀ := by
  have hcb := C.hcoeff_bound j.1
  unfold constraintW
  cases hg : C.gate j.1 with
  | clipInput a =>
    cases j.2 <;> simp [ne_of_lt hjr, le_trans zero_le_one C.hB₀]
  | interiorMax i hi =>
    cases j.2
    · simp [ne_of_lt hjr, le_trans zero_le_one C.hB₀]
    · simp only [ne_of_lt hjr, ↓reduceIte, add_zero]
      by_cases hri : r = i <;> simp [hri, le_trans zero_le_one C.hB₀, C.hB₀]
  | linear i k hi hk α β γ =>
    rw [hg] at hcb
    cases j.2
    · simp only [ne_of_lt hjr, ↓reduceIte, zero_sub]
      have hi_le : |(if r = i then α else 0)| ≤ |α| := by split_ifs <;> simp
      have hk_le : |(if r = k then β else 0)| ≤ |β| := by split_ifs <;> simp
      calc |-(if r = i then α else 0) - (if r = k then β else 0)|
          = |(if r = i then α else 0) + (if r = k then β else 0)| := by
              rw [← abs_neg]; congr 1; ring
        _ ≤ |(if r = i then α else 0)| + |(if r = k then β else 0)| := abs_add_le _ _
        _ ≤ |α| + |β| := add_le_add hi_le hk_le
        _ ≤ C.B₀ := by linarith only [hcb, abs_nonneg γ]
    · simp only [ne_of_lt hjr, ↓reduceIte, neg_zero, zero_add]
      have hi_le : |(if r = i then α else 0)| ≤ |α| := by split_ifs <;> simp
      have hk_le : |(if r = k then β else 0)| ≤ |β| := by split_ifs <;> simp
      calc |(if r = i then α else 0) + (if r = k then β else 0)|
          ≤ |(if r = i then α else 0)| + |(if r = k then β else 0)| := abs_add_le _ _
        _ ≤ |α| + |β| := add_le_add hi_le hk_le
        _ ≤ C.B₀ := by linarith only [hcb, abs_nonneg γ]

private lemma t07_zStar_feasible {M : ℕ} (C : Canonical2DCircuit M) (t : Fin 2 → ℝ) :
    ∀ j : Fin M × Bool, t07_hVal C j (evalCircuit C t) ≤ t07_bVal C t j := by
  intro ⟨r, b⟩
  unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
  have heval_r := t07_evalGate_eq C.gate t r
  have hge2 := C.hgate_ge2 r
  cases hg : C.gate r with
  | clipInput a =>
    have hr01 : r.val = 0 ∨ r.val = 1 := by
      by_contra hnot
      have hr2 : 2 ≤ r.val := by omega
      have hF := hge2 hr2
      rw [hg] at hF
      exact hF
    have ha_eq : (r.val = 0 ∧ a = 0) ∨ (r.val = 1 ∧ a = 1) := by
      rcases hr01 with h0 | h1
      · left
        have hr_eq : r = ⟨0, by have := C.hM; omega⟩ := Fin.ext h0
        rw [hr_eq, C.hgate0] at hg
        cases hg; exact ⟨h0, rfl⟩
      · right
        have hr_eq : r = ⟨1, by have := C.hM; omega⟩ := Fin.ext h1
        rw [hr_eq, C.hgate1] at hg
        cases hg; exact ⟨h1, rfl⟩
    rw [hg] at heval_r; dsimp only at heval_r
    cases b
    · have hdot : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r := by
        rw [t07_dot_ite]; ring
      rw [hdot, heval_r]
      simp only [add_zero, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte]
      linarith only [le_max_left (0 : ℝ) (1 - t a)]
    · have hdot : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r := by
        rw [t07_dot_ite]; ring
      rw [hdot, heval_r]
      rcases ha_eq with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
      · have hr_eq : r = ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := Fin.ext h0
        rw [hr_eq]; simp only [↓reduceIte]
        linarith only [le_max_right (0 : ℝ) (1 - t 0)]
      · have hr_eq : r = ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := Fin.ext h1
        have hr_ne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp only [Prod.mk.injEq, hr_ne0, false_and, ↓reduceIte]
        rw [hr_eq]; simp only [and_self, ↓reduceIte]
        linarith only [le_max_right (0 : ℝ) (1 - t 1)]
  | interiorMax i hi =>
    have hr_ne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
      intro h; subst h; rw [C.hgate0] at hg; cases hg
    have hr_ne1 : r ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
      intro h; subst h; rw [C.hgate1] at hg; cases hg
    rw [hg] at heval_r; dsimp only at heval_r
    cases b
    · have hdot : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r := by
        rw [t07_dot_ite]; ring
      simp only [hdot, add_zero, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, heval_r]
      linarith only [le_max_left (0 : ℝ) (evalGate C.gate t i)]
    · have hdot : (fun s => (if s = i then (1 : ℝ) else 0) + (if s = r then -1 else 0)) ⬝ᵥ evalGate C.gate t =
          evalGate C.gate t i - evalGate C.gate t r := by
        unfold dotProduct
        simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_ite_mul]
        ring
      simp only [hdot, add_zero, Prod.mk.injEq, hr_ne0, hr_ne1, false_and, ↓reduceIte, heval_r]
      linarith only [le_max_right (0 : ℝ) (evalGate C.gate t i)]
  | linear i k hi hk α β γ =>
    have hr_ne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
      intro h; subst h; rw [C.hgate0] at hg; cases hg
    have hr_ne1 : r ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
      intro h; subst h; rw [C.hgate1] at hg; cases hg
    rw [hg] at heval_r; dsimp only at heval_r
    have hdot_f : (fun s => (if s = r then (1 : ℝ) else 0) - (if s = i then α else 0) - (if s = k then β else 0)) ⬝ᵥ
        evalGate C.gate t = evalGate C.gate t r - α * evalGate C.gate t i - β * evalGate C.gate t k := by
      unfold dotProduct
      simp_rw [sub_mul, Finset.sum_sub_distrib, t07_sum_ite_mul]
      ring
    have hdot_t : (fun s => -(if s = r then (1 : ℝ) else 0) + (if s = i then α else 0) + (if s = k then β else 0)) ⬝ᵥ
        evalGate C.gate t = -evalGate C.gate t r + α * evalGate C.gate t i + β * evalGate C.gate t k := by
      unfold dotProduct
      simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_neg_ite_mul, t07_sum_ite_mul]
    cases b
    · simp only [hdot_f, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, heval_r]; linarith
    · simp only [hdot_t, Prod.mk.injEq, hr_ne0, hr_ne1, false_and, ↓reduceIte, heval_r]; linarith

private lemma t07_exists_optimal_dual {M : ℕ} (C : Canonical2DCircuit M) (t : Fin 2 → ℝ) :
    ∃ lam : Fin M × Bool → ℝ,
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * (t07_hVal C j (evalCircuit C t) - t07_bVal C t j) = 0) ∧
      (∀ r : Fin M, gateWeight C r + ∑ j : Fin M × Bool, lam j * constraintW C j r = 0) ∧
      (∑ j : Fin M × Bool, lam j ≤ 3 * (6 * C.B₀) ^ M) ∧
      (∀ r : Fin M, (match C.gate r with | .linear _ _ _ _ _ _ _ => False | _ => True) →
        0 < lam (r, false) + lam (r, true)) := by
  have hB₀_pos : 0 < C.B₀ := by linarith only [C.hB₀]
  -- Construct by backward induction on k = number of gates assigned from the top (r.val ≥ M - k)
  have hbuild : ∀ k : ℕ, k ≤ M →
      ∃ lam : Fin M × Bool → ℝ,
        (∀ j : Fin M × Bool, j.1.val < M - k → lam j = 0) ∧
        (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (t07_hVal C j (evalCircuit C t) - t07_bVal C t j) = 0) ∧
        (∀ r : Fin M, M - k ≤ r.val →
          gateWeight C r + ∑ j : Fin M × Bool, lam j * constraintW C j r = 0) ∧
        (∀ r : Fin M, lam (r, false) + lam (r, true) ≤ 2 * (6 * C.B₀) ^ (M - 1 - r.val)) ∧
        (∀ r : Fin M, M - k ≤ r.val →
          (match C.gate r with | .linear _ _ _ _ _ _ _ => False | _ => True) →
          0 < lam (r, false) + lam (r, true)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ _ => rfl, fun _ => le_rfl, fun _ => by simp,
        fun r hr => by omega, fun r => by rw [add_zero]; positivity, fun r hr _ => by omega⟩
    | succ k ih =>
      intro hkM
      rcases ih (by omega) with ⟨lam, hzero, hnn, hcomp, hgrad, hbound, hmax_pos⟩
      let r₀ : Fin M := ⟨M - (k + 1), by omega⟩
      let μ : ℝ := ∑ j : Fin M × Bool, lam j * constraintW C j r₀
      -- Bound |μ| ≤ (2/5) * (6 B₀)^k < (1/2) * (6 B₀)^k
      have hμ_bnd : |μ| < (1 / 2 : ℝ) * (6 * C.B₀) ^ k := by
        have hμ_split : μ = ∑ s ∈ Finset.univ.filter (fun s : Fin M => r₀ < s),
            (lam (s, false) * constraintW C (s, false) r₀ + lam (s, true) * constraintW C (s, true) r₀) := by
          dsimp only [μ]
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool, add_comm (lam (_, true) * _)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          have hs_le : s.val ≤ M - (k + 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_iff_val_le_val, r₀] at hs
            exact hs
          have hs_lt : s.val < M - k := by omega
          rw [hzero (s, false) hs_lt, hzero (s, true) hs_lt]; ring
        have hgeom : ∑ j ∈ Finset.range k, (6 * C.B₀) ^ j =
            ((6 * C.B₀) ^ k - 1) / (6 * C.B₀ - 1) := by
          have hne : 6 * C.B₀ - 1 ≠ 0 := by linarith only [C.hB₀]
          have h := geom_sum_mul (6 * C.B₀) k
          field_simp [hne]
          linarith only [h]
        have hsum_le : |μ| ≤ 2 * C.B₀ * ∑ j ∈ Finset.range k, (6 * C.B₀) ^ j := by
          rw [hμ_split]
          calc |∑ s ∈ Finset.univ.filter (fun s : Fin M => r₀ < s),
                  (lam (s, false) * constraintW C (s, false) r₀ + lam (s, true) * constraintW C (s, true) r₀)|
              ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin M => r₀ < s),
                  |lam (s, false) * constraintW C (s, false) r₀ + lam (s, true) * constraintW C (s, true) r₀| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin M => r₀ < s),
                  2 * C.B₀ * (6 * C.B₀) ^ (M - 1 - s.val) := by
                refine Finset.sum_le_sum fun s hs => ?_
                have hrs : r₀ < s := (Finset.mem_filter.mp hs).2
                have hf := t07_constraintW_abs_le_B0 C (s, false) r₀ hrs
                have ht' := t07_constraintW_abs_le_B0 C (s, true) r₀ hrs
                calc |lam (s, false) * constraintW C (s, false) r₀ + lam (s, true) * constraintW C (s, true) r₀|
                    ≤ |lam (s, false) * constraintW C (s, false) r₀| + |lam (s, true) * constraintW C (s, true) r₀| :=
                      abs_add_le _ _
                  _ = lam (s, false) * |constraintW C (s, false) r₀| + lam (s, true) * |constraintW C (s, true) r₀| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (hnn _), abs_of_nonneg (hnn _)]
                  _ ≤ lam (s, false) * C.B₀ + lam (s, true) * C.B₀ :=
                      add_le_add (mul_le_mul_of_nonneg_left hf (hnn _)) (mul_le_mul_of_nonneg_left ht' (hnn _))
                  _ = C.B₀ * (lam (s, false) + lam (s, true)) := by ring
                  _ ≤ C.B₀ * (2 * (6 * C.B₀) ^ (M - 1 - s.val)) :=
                      mul_le_mul_of_nonneg_left (hbound s) (by linarith only [C.hB₀])
                  _ = 2 * C.B₀ * (6 * C.B₀) ^ (M - 1 - s.val) := by ring
            _ = 2 * C.B₀ * ∑ s ∈ Finset.univ.filter (fun s : Fin M => r₀ < s), (6 * C.B₀) ^ (M - 1 - s.val) := by
                rw [Finset.mul_sum]
            _ = 2 * C.B₀ * ∑ j ∈ Finset.range k, (6 * C.B₀) ^ j := by
                congr 1
                refine Finset.sum_bij (fun s _ => M - 1 - s.val) ?_ ?_ ?_ ?_
                · intro s hs
                  have hrs : r₀.val < s.val := (Finset.mem_filter.mp hs).2
                  rw [Finset.mem_range]; dsimp only [r₀] at hrs; omega
                · intro s₁ hs₁ s₂ hs₂ heq
                  exact Fin.ext (by omega)
                · intro j hj
                  rw [Finset.mem_range] at hj
                  refine ⟨⟨M - 1 - j, by omega⟩, ?_, by simp only; omega⟩
                  rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  change M - (k + 1) < M - 1 - j; omega
                · intro _ _; rfl
        rw [hgeom] at hsum_le
        have hden_pos : 0 < 6 * C.B₀ - 1 := by linarith only [C.hB₀]
        have hstep : 2 * C.B₀ * (((6 * C.B₀) ^ k - 1) / (6 * C.B₀ - 1)) < (1 / 2 : ℝ) * (6 * C.B₀) ^ k := by
          rw [mul_div_assoc', div_lt_iff₀ hden_pos]
          have hpow_pos : 0 < (6 * C.B₀) ^ k := by positivity
          nlinarith only [C.hB₀, hpow_pos]
        linarith only [hsum_le, hstep]
      -- Choose (lf, lt) for gate r₀
      have hr₀_exp : M - 1 - r₀.val = k := by dsimp only [r₀]; omega
      have hchoose : ∃ lf lt : ℝ,
          0 ≤ lf ∧ 0 ≤ lt ∧
          lf * (t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false)) = 0 ∧
          lt * (t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true)) = 0 ∧
          gateWeight C r₀ + μ + lf * constraintW C (r₀, false) r₀ + lt * constraintW C (r₀, true) r₀ = 0 ∧
          lf + lt ≤ 2 * (6 * C.B₀) ^ k ∧
          ((match C.gate r₀ with | .linear _ _ _ _ _ _ _ => False | _ => True) → 0 < lf + lt) := by
        have heval_r₀ := t07_evalGate_eq C.gate t r₀
        have hpow_pos : 0 < (6 * C.B₀) ^ k := by positivity
        cases hg : C.gate r₀ with
        | clipInput a =>
          have hr01 : r₀.val = 0 ∨ r₀.val = 1 := by
            by_contra hnot
            have hF := C.hgate_ge2 r₀ (by omega)
            rw [hg] at hF; exact hF
          have ha_eq : (r₀.val = 0 ∧ a = 0) ∨ (r₀.val = 1 ∧ a = 1) := by
            rcases hr01 with h0 | h1
            · left; have heq : r₀ = ⟨0, by have := C.hM; omega⟩ := Fin.ext h0
              rw [heq, C.hgate0] at hg; cases hg; exact ⟨h0, rfl⟩
            · right; have heq : r₀ = ⟨1, by have := C.hM; omega⟩ := Fin.ext h1
              rw [heq, C.hgate1] at hg; cases hg; exact ⟨h1, rfl⟩
          rw [hg] at heval_r₀; dsimp only at heval_r₀
          have hgw : gateWeight C r₀ = (6 * C.B₀) ^ k := by simp [gateWeight, hg, hr₀_exp]
          have hwf : constraintW C (r₀, false) r₀ = -1 := by simp [constraintW, hg]
          have hwt : constraintW C (r₀, true) r₀ = -1 := by simp [constraintW, hg]
          have hval_f : t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false) =
              -max 0 (1 - t a) := by
            unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
            have hd : (fun s => if s = r₀ then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r₀ := by
              rw [t07_dot_ite]; ring
            simp [hg, hd, heval_r₀]
          have hval_t : t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true) =
              1 - max 0 (1 - t a) - t a := by
            unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
            have hd : (fun s => if s = r₀ then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r₀ := by
              rw [t07_dot_ite]; ring
            simp only [hg]
            rw [hd, heval_r₀]
            rcases ha_eq with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
            · have heq : r₀ = ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := Fin.ext h0
              rw [heq]; simp only [↓reduceIte]; ring
            · have heq : r₀ = ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := Fin.ext h1
              have hne0 : r₀ ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp only [Prod.mk.injEq, hne0, false_and, ↓reduceIte]
              rw [heq]; simp only [and_self, ↓reduceIte]; ring
          by_cases hpos : 0 < 1 - t a
          · refine ⟨0, (6 * C.B₀) ^ k + μ, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩
            · linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
            · rw [hval_t, max_eq_right (le_of_lt hpos)]; ring
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).2, hpow_pos]
            · intro _; linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
          · refine ⟨(6 * C.B₀) ^ k + μ, 0, ?_, le_rfl, ?_, by simp, ?_, ?_, ?_⟩
            · linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
            · rw [hval_f, max_eq_left (not_lt.mp hpos)]; ring
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).2, hpow_pos]
            · intro _; linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
        | interiorMax i hi =>
          have hne0 : r₀ ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
            intro h; have h0 := C.hgate0; rw [← h, hg] at h0; cases h0
          have hne1 : r₀ ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
            intro h; have h1 := C.hgate1; rw [← h, hg] at h1; cases h1
          rw [hg] at heval_r₀; dsimp only at heval_r₀
          have hgw : gateWeight C r₀ = (6 * C.B₀) ^ k := by simp [gateWeight, hg, hr₀_exp]
          have hwf : constraintW C (r₀, false) r₀ = -1 := by simp [constraintW, hg]
          have hwt : constraintW C (r₀, true) r₀ = -1 := by simp [constraintW, hg, ne_of_gt hi]
          have hval_f : t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false) =
              -max 0 (evalGate C.gate t i) := by
            unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
            have hd : (fun s => if s = r₀ then (-1 : ℝ) else 0) ⬝ᵥ evalGate C.gate t = -evalGate C.gate t r₀ := by
              rw [t07_dot_ite]; ring
            simp [hg, hd, heval_r₀]
          have hval_t : t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true) =
              evalGate C.gate t i - max 0 (evalGate C.gate t i) := by
            unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
            have hd : (fun s => (if s = i then (1 : ℝ) else 0) + (if s = r₀ then -1 else 0)) ⬝ᵥ evalGate C.gate t =
                evalGate C.gate t i - evalGate C.gate t r₀ := by
              unfold dotProduct; simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_ite_mul]; ring
            simp [hg, hd, hne0, hne1, heval_r₀]
          by_cases hpos : 0 < evalGate C.gate t i
          · refine ⟨0, (6 * C.B₀) ^ k + μ, le_rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩
            · linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
            · rw [hval_t, max_eq_right (le_of_lt hpos)]; ring
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).2, hpow_pos]
            · intro _; linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
          · refine ⟨(6 * C.B₀) ^ k + μ, 0, ?_, le_rfl, ?_, by simp, ?_, ?_, ?_⟩
            · linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
            · rw [hval_f, max_eq_left (not_lt.mp hpos)]; ring
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).2, hpow_pos]
            · intro _; linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
        | linear i k' hi hk' α β γ =>
          have hne0 : r₀ ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
            intro h; have h0 := C.hgate0; rw [← h, hg] at h0; cases h0
          have hne1 : r₀ ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
            intro h; have h1 := C.hgate1; rw [← h, hg] at h1; cases h1
          rw [hg] at heval_r₀; dsimp only at heval_r₀
          have hgw : gateWeight C r₀ = 0 := by simp [gateWeight, hg]
          have hwf : constraintW C (r₀, false) r₀ = 1 := by simp [constraintW, hg, ne_of_gt hi, ne_of_gt hk']
          have hwt : constraintW C (r₀, true) r₀ = -1 := by simp [constraintW, hg, ne_of_gt hi, ne_of_gt hk']
          have hval_f : t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false) = 0 := by
            have hle1 := t07_zStar_feasible C t (r₀, false)
            have hle2 := t07_zStar_feasible C t (r₀, true)
            have hsum0 : (t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false)) +
                (t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true)) = 0 := by
              unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
              simp only [hg, Prod.mk.injEq, hne0, hne1, false_and, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
              unfold dotProduct
              have hadd : ∀ s : Fin M,
                  ((if s = r₀ then (1 : ℝ) else 0) - (if s = i then α else 0) - (if s = k' then β else 0)) * evalGate C.gate t s +
                  (-(if s = r₀ then 1 else 0) + (if s = i then α else 0) + (if s = k' then β else 0)) * evalGate C.gate t s = 0 := by
                intro s; ring
              have : (∑ s, ((if s = r₀ then (1 : ℝ) else 0) - (if s = i then α else 0) - (if s = k' then β else 0)) * evalGate C.gate t s) +
                  (∑ s, (-(if s = r₀ then 1 else 0) + (if s = i then α else 0) + (if s = k' then β else 0)) * evalGate C.gate t s) = 0 := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun s _ => hadd s
              linarith only [this]
            linarith only [hle1, hle2, hsum0]
          have hval_t : t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true) = 0 := by
            have hle1 := t07_zStar_feasible C t (r₀, false)
            have hle2 := t07_zStar_feasible C t (r₀, true)
            have hsum0 : (t07_hVal C (r₀, false) (evalCircuit C t) - t07_bVal C t (r₀, false)) +
                (t07_hVal C (r₀, true) (evalCircuit C t) - t07_bVal C t (r₀, true)) = 0 := by
              unfold t07_hVal t07_bVal constraintW constraintConst evalCircuit
              simp only [hg, Prod.mk.injEq, hne0, hne1, false_and, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
              unfold dotProduct
              have : (∑ s, ((if s = r₀ then (1 : ℝ) else 0) - (if s = i then α else 0) - (if s = k' then β else 0)) * evalGate C.gate t s) +
                  (∑ s, (-(if s = r₀ then 1 else 0) + (if s = i then α else 0) + (if s = k' then β else 0)) * evalGate C.gate t s) = 0 := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun s _ => by ring
              linarith only [this]
            linarith only [hle1, hle2, hsum0]
          by_cases hμ0 : 0 ≤ μ
          · refine ⟨0, μ, le_rfl, hμ0, by simp [hval_f], by simp [hval_t], ?_, ?_, fun h => False.elim h⟩
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).2, hpow_pos]
          · refine ⟨-μ, 0, by linarith only [hμ0], le_rfl, by simp [hval_f], by simp [hval_t], ?_, ?_, fun h => False.elim h⟩
            · rw [hgw, hwf, hwt]; ring
            · linarith only [(abs_lt.mp hμ_bnd).1, hpow_pos]
      rcases hchoose with ⟨lf, lt, hlf0, hlt0, hcf, hct, hgr0, hbnd0, hmp0⟩
      let lam' : Fin M × Bool → ℝ := fun j =>
        if j = (r₀, false) then lf else if j = (r₀, true) then lt else lam j
      have hlam'_sum : ∀ r : Fin M,
          ∑ j : Fin M × Bool, lam' j * constraintW C j r =
          (∑ j : Fin M × Bool, lam j * constraintW C j r) +
            lf * constraintW C (r₀, false) r + lt * constraintW C (r₀, true) r := by
        intro r
        have hlam0_f : lam (r₀, false) = 0 := hzero (r₀, false) (by dsimp only [r₀]; omega)
        have hlam0_t : lam (r₀, true) = 0 := hzero (r₀, true) (by dsimp only [r₀]; omega)
        have hdiff : ∀ j : Fin M × Bool,
            lam' j * constraintW C j r = lam j * constraintW C j r +
              (if j = (r₀, false) then lf * constraintW C (r₀, false) r else 0) +
              (if j = (r₀, true) then lt * constraintW C (r₀, true) r else 0) := by
          intro j
          by_cases h1 : j = (r₀, false)
          · subst h1; simp [lam', hlam0_f]
          · by_cases h2 : j = (r₀, true)
            · subst h2; simp [lam', h1, hlam0_t]
            · simp [lam', h1, h2]
        simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine ⟨lam', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hne_r0 : j.1 ≠ r₀ := fun h => by rw [h] at hj; dsimp only [r₀] at hj; omega
        have h1 : j ≠ (r₀, false) := fun h => hne_r0 (congrArg Prod.fst h)
        have h2 : j ≠ (r₀, true) := fun h => hne_r0 (congrArg Prod.fst h)
        simp only [lam', h1, h2, ↓reduceIte]
        exact hzero j (by omega)
      · intro j
        by_cases h1 : j = (r₀, false)
        · simp [lam', h1, hlf0]
        · by_cases h2 : j = (r₀, true)
          · simp [lam', h2, hlt0]
          · simp [lam', h1, h2, hnn j]
      · intro j
        by_cases h1 : j = (r₀, false)
        · subst h1; simp [lam', hcf]
        · by_cases h2 : j = (r₀, true)
          · subst h2; simp [lam', h1, hct]
          · simp [lam', h1, h2, hcomp j]
      · intro r hr
        rw [hlam'_sum r]
        by_cases hrr : r = r₀
        · subst hrr; linarith only [hgr0]
        · have hr_gt : r₀ < r := by
            change r₀.val < r.val
            have : r.val ≠ r₀.val := fun h => hrr (Fin.ext h)
            dsimp only [r₀] at this ⊢; omega
          rw [t07_constraintW_zero_of_lt C (r₀, false) r hr_gt,
            t07_constraintW_zero_of_lt C (r₀, true) r hr_gt]
          simp only [mul_zero, add_zero]
          exact hgrad r (by dsimp only [r₀] at hr_gt; omega)
      · intro r
        by_cases hrr : r = r₀
        · subst hrr; simp only [lam', ↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, and_false, hr₀_exp]
          exact hbnd0
        · simp only [lam', Prod.mk.injEq, hrr, false_and, ↓reduceIte]
          exact hbound r
      · intro r hr hmax
        by_cases hrr : r = r₀
        · subst hrr; simp only [lam', ↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, and_false]
          exact hmp0 hmax
        · simp only [lam', Prod.mk.injEq, hrr, false_and, ↓reduceIte]
          have : r.val ≠ r₀.val := fun h => hrr (Fin.ext h)
          exact hmax_pos r (by dsimp only [r₀] at this; omega) hmax
  rcases hbuild M le_rfl with ⟨lam, _, hnn, hcomp, hgrad, hbound, hmax_pos⟩
  have hsum_le : ∑ j : Fin M × Bool, lam j ≤ 3 * (6 * C.B₀) ^ M := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_comm (lam (_, true))]
    calc ∑ r : Fin M, (lam (r, false) + lam (r, true))
        ≤ ∑ r : Fin M, 2 * (6 * C.B₀) ^ (M - 1 - r.val) :=
          Finset.sum_le_sum fun r _ => hbound r
      _ = 2 * ∑ j ∈ Finset.range M, (6 * C.B₀) ^ j := by
          rw [← Finset.mul_sum]; congr 1
          refine Finset.sum_bij (fun r _ => M - 1 - r.val)
            (fun r _ => Finset.mem_range.mpr (by omega))
            (fun r₁ _ r₂ _ heq => Fin.ext (by omega))
            (fun j hj => ⟨⟨M - 1 - j, by rw [Finset.mem_range] at hj; omega⟩, Finset.mem_univ _, by rw [Finset.mem_range] at hj; simp only; omega⟩)
            (fun _ _ => rfl)
      _ ≤ 3 * (6 * C.B₀) ^ M := by
          have hne : 6 * C.B₀ - 1 ≠ 0 := by linarith only [C.hB₀]
          have hgeom := geom_sum_mul (6 * C.B₀) M
          have hpos : 0 < 6 * C.B₀ - 1 := by linarith only [C.hB₀]
          have hpow : 0 < (6 * C.B₀) ^ M := by positivity
          nlinarith only [hgeom, hpos, hpow, C.hB₀]
  exact ⟨lam, hnn, hcomp, fun r => hgrad r (by omega), hsum_le, fun r hm => hmax_pos r (by omega) hm⟩

theorem t07_sparsity_two_bimatrix_circuit_reduction
    {M : ℕ} (C : Canonical2DCircuit M) :
    (∀ (t : Fin 2 → ℝ), (∀ a, 0 ≤ t a) → ∀ r : Fin M, |evalCircuit C t r| ≤ R_dag C) ∧
    (matrixSupport (bimatrixA C + bimatrixB C) =
      {(some C.out₁, some (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩, true)),
       (some C.out₂, some (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩, true))} ∧
      (matrixSupport (bimatrixA C + bimatrixB C)).card = 2 ∧
      (∀ j, (bimatrixA C + bimatrixB C) none j = 0) ∧
      (∀ i, (bimatrixA C + bimatrixB C) i none = 0)) ∧
    (let G : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
        (Sum (Option (Fin M)) (Option (Fin M × Bool))) ℝ :=
        Matrix.fromBlocks 0 (-bimatrixA C) (-(bimatrixB C)ᵀ) 0
      let R : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
        (Sum (Fin M) (Fin M × Bool)) ℝ :=
        Matrix.fromBlocks (simplexTangentOption (Fin M)) 0 0
          (simplexTangentOption (Fin M × Bool))
      symNegInertia (Rᵀ * G * R) = 2) ∧
    (∀ (x : Option (Fin M) → ℝ) (y : Option (Fin M × Bool) → ℝ),
      IsBimatrixNash (bimatrixA C) (bimatrixB C) x y →
      let t : Fin 2 → ℝ := fun a =>
        if a = 0 then S_dag C * x (some C.out₁) else S_dag C * x (some C.out₂)
      (∀ a, 0 ≤ t a ∧ t a ≤ 1) ∧
      decodeZ C x = evalCircuit C t ∧
      t 0 = evalCircuit C t C.out₁ ∧
      t 1 = evalCircuit C t C.out₂) := by
  have hB₀_pos : 0 < C.B₀ := by linarith only [C.hB₀]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by have := C.hM; omega : 0 < M)
  have h2B : 2 ≤ 2 * C.B₀ := by linarith only [C.hB₀]
  have hR_pos : 0 < R_dag C := by unfold R_dag; positivity
  have hS_pos : 0 < S_dag C := by unfold S_dag; positivity
  have hP0_pos : 0 < P₀ C := by unfold P₀; positivity
  have hPS_pos : 0 < P₀ C * S_dag C := mul_pos hP0_pos hS_pos
  have hAB_eq_E : bimatrixA C + bimatrixB C = bimatrixE C := by
    unfold bimatrixB; simp
  let j0 : Fin M × Bool := (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩, true)
  let j1 : Fin M × Bool := (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩, true)
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg (fun p => p.1.val) h; simp [j0, j1] at this
  have hpart1 : ∀ (t : Fin 2 → ℝ), (∀ a, 0 ≤ t a) → ∀ r : Fin M, |evalCircuit C t r| ≤ R_dag C := by
    intro t ht r
    exact le_trans (t07_eval_bound C t ht r)
      (pow_le_pow_right₀ (by linarith only [h2B]) (Nat.succ_le_of_lt r.isLt))
  have hpart2 : matrixSupport (bimatrixA C + bimatrixB C) = {(some C.out₁, some j0), (some C.out₂, some j1)} ∧
      (matrixSupport (bimatrixA C + bimatrixB C)).card = 2 ∧
      (∀ j, (bimatrixA C + bimatrixB C) none j = 0) ∧
      (∀ i, (bimatrixA C + bimatrixB C) i none = 0) := by
    rw [hAB_eq_E]
    have hsupp : matrixSupport (bimatrixE C) = {(some C.out₁, some j0), (some C.out₂, some j1)} := by
      classical
      ext ⟨i, j⟩
      simp only [matrixSupport, bimatrixE, Matrix.of_apply, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, j0, j1]
      by_cases h : (i = some C.out₁ ∧ j = some (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩, true)) ∨
          (i = some C.out₂ ∧ j = some (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩, true))
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ne_of_gt hPS_pos]
      · simp [h]
    have hne_pair : (some C.out₁, some j0) ≠ (some C.out₂, some j1) := by
      intro h; exact C.hout_ne (Option.some.inj (congrArg Prod.fst h))
    refine ⟨hsupp, ?_, ?_, ?_⟩
    · rw [hsupp, Finset.card_pair hne_pair]
    · intro j; simp [bimatrixE]
    · intro i; simp [bimatrixE]
  have hpart3 :
      let G : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
          (Sum (Option (Fin M)) (Option (Fin M × Bool))) ℝ :=
          Matrix.fromBlocks 0 (-bimatrixA C) (-(bimatrixB C)ᵀ) 0
      let R : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
          (Sum (Fin M) (Fin M × Bool)) ℝ :=
          Matrix.fromBlocks (simplexTangentOption (Fin M)) 0 0
            (simplexTangentOption (Fin M × Bool))
      symNegInertia (Rᵀ * G * R) = 2 := by
    dsimp only
    set G : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
        (Sum (Option (Fin M)) (Option (Fin M × Bool))) ℝ :=
        Matrix.fromBlocks 0 (-bimatrixA C) (-(bimatrixB C)ᵀ) 0
    set R : Matrix (Sum (Option (Fin M)) (Option (Fin M × Bool)))
        (Sum (Fin M) (Fin M × Bool)) ℝ :=
        Matrix.fromBlocks (simplexTangentOption (Fin M)) 0 0
          (simplexTangentOption (Fin M × Bool))
    have hquad : ∀ u : Sum (Fin M) (Fin M × Bool) → ℝ,
        u ⬝ᵥ (symPart (Rᵀ * G * R)).mulVec u =
          (P₀ C * S_dag C) * (u (Sum.inl C.out₁) * u (Sum.inr j0) + u (Sum.inl C.out₂) * u (Sum.inr j1)) := by
      intro u
      have hsym_q : u ⬝ᵥ (symPart (Rᵀ * G * R)).mulVec u = u ⬝ᵥ (Rᵀ * G * R).mulVec u := by
        unfold symPart
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
        have htr : u ⬝ᵥ (Rᵀ * G * R)ᵀ.mulVec u = u ⬝ᵥ (Rᵀ * G * R).mulVec u := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [htr, smul_eq_mul]; ring
      rw [hsym_q]
      have h1 : u ⬝ᵥ (Rᵀ * G * R).mulVec u = (R.mulVec u) ⬝ᵥ G.mulVec (R.mulVec u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h1]
      set v1 : Option (Fin M) → ℝ := (simplexTangentOption (Fin M)).mulVec (u ∘ Sum.inl)
      set v2 : Option (Fin M × Bool) → ℝ := (simplexTangentOption (Fin M × Bool)).mulVec (u ∘ Sum.inr)
      have hRu : R.mulVec u = Sum.elim v1 v2 := by
        have hu_eq : u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) := by funext s; cases s <;> rfl
        rw [hu_eq]; dsimp only [R]; rw [Matrix.fromBlocks_mulVec]
        simp [v1, v2]
      rw [hRu]; dsimp only [G]
      rw [Matrix.fromBlocks_mulVec, t07_sum_elim_dotProduct]
      simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.neg_mulVec, dotProduct_neg,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      have htrB : v2 ⬝ᵥ (bimatrixB C)ᵀ.mulVec v1 = v1 ⬝ᵥ (bimatrixB C).mulVec v2 := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      rw [htrB]
      have hsumAB : -(v1 ⬝ᵥ (bimatrixA C).mulVec v2) + -(v1 ⬝ᵥ (bimatrixB C).mulVec v2) =
          -(v1 ⬝ᵥ (bimatrixE C).mulVec v2) := by
        rw [← hAB_eq_E, Matrix.add_mulVec, dotProduct_add]; ring
      rw [hsumAB]
      have hv1_some : ∀ r : Fin M, v1 (some r) = u (Sum.inl r) := by
        intro r
        dsimp only [v1, Matrix.mulVec, dotProduct, simplexTangentOption]
        simp only [Matrix.of_apply, Function.comp_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hv2_some : ∀ j : Fin M × Bool, v2 (some j) = u (Sum.inr j) := by
        intro j
        dsimp only [v2, Matrix.mulVec, dotProduct, simplexTangentOption]
        simp only [Matrix.of_apply, Function.comp_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ j) h
      change -(∑ i : Option (Fin M), v1 i * ∑ j : Option (Fin M × Bool), bimatrixE C i j * v2 j) = _
      rw [Fintype.sum_option]
      have hnone : v1 none * ∑ j : Option (Fin M × Bool), bimatrixE C none j * v2 j = 0 := by
        simp [bimatrixE]
      rw [hnone, zero_add]
      have hrow : ∀ r : Fin M,
          ∑ j : Option (Fin M × Bool), bimatrixE C (some r) j * v2 j =
          (if r = C.out₁ then -(P₀ C * S_dag C) * u (Sum.inr j0) else 0) +
          (if r = C.out₂ then -(P₀ C * S_dag C) * u (Sum.inr j1) else 0) := by
        intro r
        unfold bimatrixE
        rw [Fintype.sum_option]
        simp only [Matrix.of_apply, reduceCtorEq, and_false, or_self, ↓reduceIte, zero_mul, zero_add,
          Option.some.injEq]
        by_cases h1 : r = C.out₁
        · subst h1
          simp only [true_and, C.hout_ne, false_and, or_false, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_single j0]
          · simp [hv2_some, j0]
          · intro j _ hj; simp [j0, hj]
          · intro h; exact absurd (Finset.mem_univ j0) h
        · by_cases h2 : r = C.out₂
          · subst h2
            simp only [h1, false_and, true_and, false_or, ↓reduceIte, zero_add]
            rw [Finset.sum_eq_single j1]
            · simp [hv2_some, j1]
            · intro j _ hj; simp [j1, hj]
            · intro h; exact absurd (Finset.mem_univ j1) h
          · simp [h1, h2]
      simp_rw [hrow, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ r : Fin M, v1 (some r) * (if r = C.out₁ then -(P₀ C * S_dag C) * u (Sum.inr j0) else 0) =
          -(P₀ C * S_dag C) * (u (Sum.inl C.out₁) * u (Sum.inr j0)) := by
        rw [Finset.sum_eq_single C.out₁]
        · simp [hv1_some]; ring
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ C.out₁) h
      have hs2 : ∑ r : Fin M, v1 (some r) * (if r = C.out₂ then -(P₀ C * S_dag C) * u (Sum.inr j1) else 0) =
          -(P₀ C * S_dag C) * (u (Sum.inl C.out₂) * u (Sum.inr j1)) := by
        rw [Finset.sum_eq_single C.out₂]
        · simp [hv1_some]; ring
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ C.out₂) h
      rw [hs1, hs2]; ring
    exact t07_negInertia_two_pair (symPart (Rᵀ * G * R)) (symPart_isHermitian _)
      (Sum.inl C.out₁) (Sum.inr j0) (Sum.inl C.out₂) (Sum.inr j1) (P₀ C * S_dag C) hPS_pos
      (by simp) (by simp [C.hout_ne]) (by simp) (by simp) (by simp [hj01]) (by simp) hquad
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  -- Part 4: exact fixed-point decoding from every Nash equilibrium (x, y) of (A, B)
  intro x y hNash
  dsimp only
  set z : Fin M → ℝ := decodeZ C x
  set t : Fin 2 → ℝ := fun a => if a = 0 then S_dag C * x (some C.out₁) else S_dag C * x (some C.out₂)
  set lam : Fin M × Bool → ℝ := fun j => P₀ C * y (some j)
  have ht_nn : ∀ a : Fin 2, 0 ≤ t a := by
    intro a; fin_cases a <;> exact mul_nonneg (le_of_lt hS_pos) (hNash.1.1 _)
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j => mul_nonneg (le_of_lt hP0_pos) (hNash.2.1.1 _)
  set zStar : Fin M → ℝ := evalCircuit C t
  -- Construct xStar ∈ Δ_{Option (Fin M)} with decodeZ C xStar = zStar
  have huStar_nn : ∀ r : Fin M, 0 ≤ zStar r + gateShift C r := by
    intro r
    unfold gateShift
    by_cases hu : isUnshifted C r = true
    · simp only [hu, ↓reduceIte, add_zero]
      unfold isUnshifted at hu
      simp only [Bool.or_eq_true, beq_iff_eq] at hu
      rcases hu with ((h0 | h1) | h2) | h3
      · have hr0 : r = ⟨0, by have := C.hM; omega⟩ := Fin.ext h0
        dsimp only [zStar, evalCircuit]; rw [hr0, t07_evalGate_eq, C.hgate0]; exact le_max_left _ _
      · have hr1 : r = ⟨1, by have := C.hM; omega⟩ := Fin.ext h1
        dsimp only [zStar, evalCircuit]; rw [hr1, t07_evalGate_eq, C.hgate1]; exact le_max_left _ _
      · subst h2; exact (C.hout_unit t ht_nn).1
      · subst h3; exact (C.hout_unit t ht_nn).2.2.1
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      have hbnd := (abs_le.mp (hpart1 t ht_nn r)).1
      linarith only [hbnd]
  have huStar_sum_lt : ∑ r : Fin M, (zStar r + gateShift C r) < S_dag C := by
    have hterm : ∀ r : Fin M, zStar r + gateShift C r ≤ 2 * R_dag C := by
      intro r
      have hbnd := (abs_le.mp (hpart1 t ht_nn r)).2
      have hsh : gateShift C r ≤ R_dag C := by
        unfold gateShift; split_ifs <;> linarith only [hR_pos]
      linarith only [hbnd, hsh]
    calc ∑ r : Fin M, (zStar r + gateShift C r)
        ≤ ∑ _r : Fin M, (2 * R_dag C) := Finset.sum_le_sum fun r _ => hterm r
      _ = 2 * (M : ℝ) * R_dag C := by simp; ring
      _ < S_dag C := by unfold S_dag; linarith
  let xStar : Option (Fin M) → ℝ := fun o =>
    match o with
    | some r => (zStar r + gateShift C r) / S_dag C
    | none => 1 - (∑ r : Fin M, (zStar r + gateShift C r)) / S_dag C
  have hxStar_simp : xStar ∈ stdSimplex (Option (Fin M)) := by
    refine ⟨fun o => by cases o with
      | none =>
        simp only [xStar]
        have hlt1 : (∑ r : Fin M, (zStar r + gateShift C r)) / S_dag C < 1 :=
          (div_lt_one hS_pos).mpr huStar_sum_lt
        linarith only [hlt1]
      | some r => exact div_nonneg (huStar_nn r) (le_of_lt hS_pos), ?_⟩
    rw [Fintype.sum_option]
    simp only [xStar, ← Finset.sum_div]; ring
  have hdec_xStar : decodeZ C xStar = zStar := by
    funext r
    unfold decodeZ
    simp only [xStar]
    rw [mul_div_cancel₀ _ (ne_of_gt hS_pos)]
    ring
  -- Row payoff formula: (x')ᵀ A y = -cᵀ z(x') - ∑ j, lam j * hVal j z(x')
  have hrow_pay : ∀ x' ∈ stdSimplex (Option (Fin M)),
      x' ⬝ᵥ (bimatrixA C).mulVec y =
        -(gateWeight C ⬝ᵥ decodeZ C x') - ∑ j : Fin M × Bool, lam j * t07_hVal C j (decodeZ C x') := by
    intro x' hx'
    change ∑ i : Option (Fin M), x' i * ∑ j : Option (Fin M × Bool), bimatrixA C i j * y j = _
    have hrow_i : ∀ i : Option (Fin M),
        ∑ j : Option (Fin M × Bool), bimatrixA C i j * y j =
        -cTilde C i - ∑ col : Fin M × Bool, lam col * Hmat C i col := by
      intro i
      rw [Fintype.sum_option]
      simp only [bimatrixA, Matrix.of_apply]
      have h1 : ∀ col : Fin M × Bool, (-cTilde C i - P₀ C * Hmat C i col) * y (some col) =
          -cTilde C i * y (some col) - lam col * Hmat C i col := fun col => by dsimp only [lam]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hys := hNash.2.1.2
      rw [Fintype.sum_option] at hys
      calc -cTilde C i * y none + (-cTilde C i * ∑ col, y (some col) - ∑ col, lam col * Hmat C i col)
          = -cTilde C i * (y none + ∑ col, y (some col)) - ∑ col, lam col * Hmat C i col := by ring
        _ = -cTilde C i - ∑ col, lam col * Hmat C i col := by rw [hys, mul_one]
    simp_rw [hrow_i, mul_sub, Finset.sum_sub_distrib]
    have hc_eq : ∑ i, x' i * (-cTilde C i) = -(gateWeight C ⬝ᵥ decodeZ C x') := by
      have h1 : ∑ i, x' i * (-cTilde C i) = -(cTilde C ⬝ᵥ x') := by
        unfold dotProduct; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; unfold cTilde; rw [t07_homogenize_dot C _ _ x' hx'.2, add_zero]
    have hH_eq : ∑ i, x' i * ∑ col, lam col * Hmat C i col =
        ∑ col, lam col * t07_hVal C col (decodeZ C x') := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ => ?_
      have h1 : ∑ i, x' i * (lam col * Hmat C i col) =
          lam col * (homogenizeAffine C (constraintW C col) (constraintConst C col) ⬝ᵥ x') := by
        unfold dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Hmat, Matrix.of_apply]; ring
      rw [h1, t07_homogenize_dot C _ _ x' hx'.2]; rfl
    rw [hc_eq, hH_eq]
  -- Eq. (8.2) from row optimality against xStar
  have h82 : gateWeight C ⬝ᵥ z + ∑ j : Fin M × Bool, lam j * (t07_hVal C j z - t07_bVal C t j) ≤
      gateWeight C ⬝ᵥ zStar := by
    have hopt := hNash.2.2.1 xStar hxStar_simp
    simp only [zero_dotProduct, add_zero] at hopt
    rw [hrow_pay xStar hxStar_simp, hrow_pay x hNash.1, hdec_xStar] at hopt
    have hfeas_sum : ∑ j : Fin M × Bool, lam j * (t07_hVal C j zStar - t07_bVal C t j) ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.mpr (t07_zStar_feasible C t j))
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hfeas_sum ⊢
    linarith only [hopt, hfeas_sum]
  -- Column payoff formulas
  have hcol0 : x ⬝ᵥ (bimatrixB C).mulVec (Pi.single none 1) = gateWeight C ⬝ᵥ z := by
    have h1 : (bimatrixB C).mulVec (Pi.single none 1) = cTilde C := by
      funext i; unfold Matrix.mulVec dotProduct bimatrixB bimatrixA bimatrixE
      rw [Finset.sum_eq_single none]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ none) h
    rw [h1, dotProduct_comm]
    unfold cTilde; rw [t07_homogenize_dot C _ _ x hNash.1.2, add_zero]
  have hcol_some : ∀ j : Fin M × Bool,
      x ⬝ᵥ (bimatrixB C).mulVec (Pi.single (some j) 1) =
        gateWeight C ⬝ᵥ z + P₀ C * (t07_hVal C j z - t07_bVal C t j) := by
    intro j
    have h1 : x ⬝ᵥ (bimatrixB C).mulVec (Pi.single (some j) 1) =
        cTilde C ⬝ᵥ x + P₀ C * (homogenizeAffine C (constraintW C j) (constraintConst C j) ⬝ᵥ x) +
        ∑ i : Option (Fin M), x i * bimatrixE C i (some j) := by
      change ∑ i : Option (Fin M), x i * ∑ k : Option (Fin M × Bool),
          bimatrixB C i k * (Pi.single (some j) (1 : ℝ) : Option (Fin M × Bool) → ℝ) k =
          (∑ i : Option (Fin M), cTilde C i * x i) +
          P₀ C * (∑ i : Option (Fin M), homogenizeAffine C (constraintW C j) (constraintConst C j) i * x i) +
          ∑ i : Option (Fin M), x i * bimatrixE C i (some j)
      have hterm : ∀ i : Option (Fin M),
          x i * ∑ k : Option (Fin M × Bool), bimatrixB C i k *
              (Pi.single (some j) (1 : ℝ) : Option (Fin M × Bool) → ℝ) k =
          cTilde C i * x i + P₀ C * (homogenizeAffine C (constraintW C j) (constraintConst C j) i * x i) +
            x i * bimatrixE C i (some j) := by
        intro i
        rw [Finset.sum_eq_single (some j)]
        · simp [bimatrixB, bimatrixA, Hmat]; ring
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ (some j)) h
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE_sum : ∑ i : Option (Fin M), x i * bimatrixE C i (some j) = -(P₀ C * t07_bVal C t j) := by
      unfold bimatrixE t07_bVal
      by_cases h0 : j = j0
      · subst h0
        simp only [j0, ↓reduceIte, Matrix.of_apply, Option.some.injEq]
        rw [Finset.sum_eq_single (some C.out₁)]
        · simp [t]; ring
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h1 : j = j1
        · subst h1
          simp only [j0, j1, h0, ↓reduceIte, Matrix.of_apply, Option.some.injEq]
          rw [Finset.sum_eq_single (some C.out₂)]
          · simp [t]; ring
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [j0, j1, h0, h1, ↓reduceIte, mul_zero, neg_zero, Matrix.of_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hn1 : some j ≠ some (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩, true) :=
            fun h => h0 (Option.some.inj h)
          have hn2 : some j ≠ some (⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩, true) :=
            fun h => h1 (Option.some.inj h)
          simp [hn1, hn2]
    rw [h1, hE_sum]
    unfold cTilde; rw [t07_homogenize_dot C _ _ x hNash.1.2, add_zero,
      t07_homogenize_dot C _ _ x hNash.1.2]
    unfold t07_hVal; ring
  -- Column Nash optimality gives: every column payoff ≤ xᵀ B y
  have hcol_opt : ∀ col : Option (Fin M × Bool),
      x ⬝ᵥ (bimatrixB C).mulVec (Pi.single col 1) ≤ x ⬝ᵥ (bimatrixB C).mulVec y := by
    intro col
    have hmem : (Pi.single col (1 : ℝ) : Option (Fin M × Bool) → ℝ) ∈ stdSimplex _ :=
      ⟨fun k => by by_cases h : k = col <;> simp [h], by simp⟩
    have hopt := hNash.2.2.2 (Pi.single col 1) hmem
    simpa only [zero_dotProduct, add_zero] using hopt
  have hxy_expand : x ⬝ᵥ (bimatrixB C).mulVec y =
      gateWeight C ⬝ᵥ z + ∑ j : Fin M × Bool, lam j * (t07_hVal C j z - t07_bVal C t j) := by
    have hdecomp : x ⬝ᵥ (bimatrixB C).mulVec y =
        ∑ col : Option (Fin M × Bool), y col * (x ⬝ᵥ (bimatrixB C).mulVec (Pi.single col 1)) := by
      have hy_sum : y = ∑ col : Option (Fin M × Bool), y col • Pi.single col (1 : ℝ) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_sum]
      rw [Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hdecomp, Fintype.sum_option, hcol0]
    simp_rw [hcol_some, mul_add, Finset.sum_add_distrib]
    have hys := hNash.2.1.2
    rw [Fintype.sum_option] at hys
    have h1 : y none * (gateWeight C ⬝ᵥ z) + ∑ j : Fin M × Bool, y (some j) * (gateWeight C ⬝ᵥ z) =
        gateWeight C ⬝ᵥ z := by
      rw [← Finset.sum_mul, ← add_mul, hys, one_mul]
    have h2 : ∑ j : Fin M × Bool, y (some j) * (P₀ C * (t07_hVal C j z - t07_bVal C t j)) =
        ∑ j : Fin M × Bool, lam j * (t07_hVal C j z - t07_bVal C t j) := by
      refine Finset.sum_congr rfl fun j _ => by dsimp only [lam]; ring
    linarith only [h1, h2]
  -- Optimal dual lamStar gives Eq. (8.1)
  rcases t07_exists_optimal_dual C t with ⟨lamStar, hls_nn, hls_comp, hls_grad, hls_l1, hls_max_pos⟩
  have h81 : ∀ w : Fin M → ℝ,
      gateWeight C ⬝ᵥ zStar = gateWeight C ⬝ᵥ w + ∑ j : Fin M × Bool, lamStar j * (t07_hVal C j w - t07_bVal C t j) := by
    intro w
    have hgrad_zero : ∀ d : Fin M → ℝ,
        gateWeight C ⬝ᵥ d + ∑ j : Fin M × Bool, lamStar j * (constraintW C j ⬝ᵥ d) = 0 := by
      intro d
      unfold dotProduct
      have hswap : ∑ j : Fin M × Bool, lamStar j * ∑ r : Fin M, constraintW C j r * d r =
          ∑ r : Fin M, (∑ j : Fin M × Bool, lamStar j * constraintW C j r) * d r := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hgr := hls_grad r
      calc gateWeight C r * d r + (∑ j : Fin M × Bool, lamStar j * constraintW C j r) * d r
          = (gateWeight C r + ∑ j : Fin M × Bool, lamStar j * constraintW C j r) * d r := by ring
        _ = 0 := by rw [hgr, zero_mul]
    have hdiff := hgrad_zero (w - zStar)
    have hcs : ∑ j : Fin M × Bool, lamStar j * (t07_hVal C j zStar - t07_bVal C t j) = 0 :=
      Finset.sum_eq_zero fun j _ => hls_comp j
    have hlin : (gateWeight C ⬝ᵥ w + ∑ j : Fin M × Bool, lamStar j * (t07_hVal C j w - t07_bVal C t j)) -
        (gateWeight C ⬝ᵥ zStar + ∑ j : Fin M × Bool, lamStar j * (t07_hVal C j zStar - t07_bVal C t j)) =
        gateWeight C ⬝ᵥ (w - zStar) + ∑ j : Fin M × Bool, lamStar j * (constraintW C j ⬝ᵥ (w - zStar)) := by
      rw [dotProduct_sub]
      have hsub : ∀ j : Fin M × Bool,
          lamStar j * (t07_hVal C j w - t07_bVal C t j) - lamStar j * (t07_hVal C j zStar - t07_bVal C t j) =
          lamStar j * (constraintW C j ⬝ᵥ (w - zStar)) := by
        intro j; unfold t07_hVal; rw [dotProduct_sub]; ring
      rw [show (gateWeight C ⬝ᵥ w + ∑ j, lamStar j * (t07_hVal C j w - t07_bVal C t j)) -
          (gateWeight C ⬝ᵥ zStar + ∑ j, lamStar j * (t07_hVal C j zStar - t07_bVal C t j)) =
          (gateWeight C ⬝ᵥ w - gateWeight C ⬝ᵥ zStar) +
          ∑ j, (lamStar j * (t07_hVal C j w - t07_bVal C t j) - lamStar j * (t07_hVal C j zStar - t07_bVal C t j)) by
        rw [Finset.sum_sub_distrib]; ring]
      simp_rw [hsub]
    linarith only [hdiff, hcs, hlin]
  -- Prove z is feasible for LP_t: ∀ j, hVal j z ≤ bVal j
  have hz_feas : ∀ j : Fin M × Bool, t07_hVal C j z ≤ t07_bVal C t j := by
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ : Finset (Fin M × Bool)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
    rcases Finset.exists_max_image Finset.univ (fun j => t07_hVal C j z - t07_bVal C t j) hne with
      ⟨jMax, _, hjMax⟩
    set v : ℝ := t07_hVal C jMax z - t07_bVal C t jMax
    have hv_pos : 0 < v := by
      rcases hnot with ⟨j', hj'⟩
      exact lt_of_lt_of_le (sub_pos.mpr hj') (hjMax j' (Finset.mem_univ j'))
    have hopt_max := hcol_opt (some jMax)
    rw [hcol_some jMax, hxy_expand] at hopt_max
    have h81_z := h81 z
    have h81_ub : gateWeight C ⬝ᵥ zStar ≤ gateWeight C ⬝ᵥ z + (3 * (6 * C.B₀) ^ M) * v := by
      rw [h81_z]
      have h1 : ∑ j : Fin M × Bool, lamStar j * (t07_hVal C j z - t07_bVal C t j) ≤
          ∑ j : Fin M × Bool, lamStar j * v :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjMax j (Finset.mem_univ j)) (hls_nn j)
      rw [← Finset.sum_mul] at h1
      have h2 : (∑ j : Fin M × Bool, lamStar j) * v ≤ (3 * (6 * C.B₀) ^ M) * v :=
        mul_le_mul_of_nonneg_right hls_l1 (le_of_lt hv_pos)
      linarith only [h1, h2]
    have hpow_pos : 0 < (6 * C.B₀) ^ M := by positivity
    unfold P₀ at hopt_max
    nlinarith only [h82, hopt_max, h81_ub, hv_pos, hpow_pos]
  -- Now z is feasible; show cᵀ z ≤ cᵀ zStar and complementary slackness with lamStar
  have hcz_le : gateWeight C ⬝ᵥ z ≤ gateWeight C ⬝ᵥ zStar := by
    have h0 := hcol_opt none
    rw [hcol0, hxy_expand] at h0
    linarith only [h0, h82]
  have hz_comp_star : ∀ j : Fin M × Bool, lamStar j * (t07_hVal C j z - t07_bVal C t j) = 0 := by
    have h81_z := h81 z
    have hsum0 : ∑ j : Fin M × Bool, lamStar j * (t07_bVal C t j - t07_hVal C j z) = 0 := by
      have hneg : ∑ j : Fin M × Bool, lamStar j * (t07_bVal C t j - t07_hVal C j z) =
          -(∑ j : Fin M × Bool, lamStar j * (t07_hVal C j z - t07_bVal C t j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hnn : 0 ≤ ∑ j : Fin M × Bool, lamStar j * (t07_bVal C t j - t07_hVal C j z) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hls_nn j) (sub_nonneg.mpr (hz_feas j))
      linarith only [h81_z, hcz_le, hneg, hnn]
    intro j
    have hnn : ∀ j' ∈ (Finset.univ : Finset (Fin M × Bool)), 0 ≤ lamStar j' * (t07_bVal C t j' - t07_hVal C j' z) :=
      fun j' _ => mul_nonneg (hls_nn j') (sub_nonneg.mpr (hz_feas j'))
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j (Finset.mem_univ j)
    linarith only [hj0]
  -- Forward induction: z r = zStar r for all r : Fin M
  have hz_eq_zStar : z = zStar := by
    funext r
    have hind : ∀ k : ℕ, ∀ r : Fin M, r.val = k → z r = zStar r := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro r hr
        subst hr
        have heval_r : zStar r =
            match C.gate r with
            | .clipInput a => max 0 (1 - t a)
            | .linear i j _ _ α β γ => α * zStar i + β * zStar j + γ
            | .interiorMax i _ => max 0 (zStar i) :=
          t07_evalGate_eq C.gate t r
        have hf := hz_feas (r, false)
        have ht' := hz_feas (r, true)
        have hcf := hz_comp_star (r, false)
        have hct := hz_comp_star (r, true)
        cases hg : C.gate r with
        | clipInput a =>
          have hr01 : r.val = 0 ∨ r.val = 1 := by
            by_contra hnot; have hF := C.hgate_ge2 r (by omega); rw [hg] at hF; exact hF
          have ha_eq : (r.val = 0 ∧ a = 0) ∨ (r.val = 1 ∧ a = 1) := by
            rcases hr01 with h0 | h1
            · left; have heq : r = ⟨0, by have := C.hM; omega⟩ := Fin.ext h0
              rw [heq, C.hgate0] at hg; cases hg; exact ⟨h0, rfl⟩
            · right; have heq : r = ⟨1, by have := C.hM; omega⟩ := Fin.ext h1
              rw [heq, C.hgate1] at hg; cases hg; exact ⟨h1, rfl⟩
          rw [hg] at heval_r; dsimp only at heval_r
          have hvf : t07_hVal C (r, false) z - t07_bVal C t (r, false) = -z r := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ z = -z r := by
              rw [t07_dot_ite]; ring
            simp [hg, hd]
          have hvt : t07_hVal C (r, true) z - t07_bVal C t (r, true) = 1 - z r - t a := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ z = -z r := by
              rw [t07_dot_ite]; ring
            simp only [hg]
            rw [hd]
            rcases ha_eq with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
            · have heq : r = ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := Fin.ext h0
              rw [heq]; simp only [↓reduceIte]; ring
            · have heq : r = ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := Fin.ext h1
              have hne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp only [Prod.mk.injEq, hne0, false_and, ↓reduceIte]
              rw [heq]; simp only [and_self, ↓reduceIte]; ring
          have hzr0 : 0 ≤ z r := by linarith only [hf, hvf]
          have hzr1 : 1 - t a ≤ z r := by linarith only [ht', hvt]
          have hmp := hls_max_pos r (by simp [hg])
          rw [hvf] at hcf; rw [hvt] at hct
          have hcsf := hls_comp (r, false)
          have hcst := hls_comp (r, true)
          have hvsf : t07_hVal C (r, false) zStar - t07_bVal C t (r, false) = -max 0 (1 - t a) := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ zStar = -zStar r := by
              rw [t07_dot_ite]; ring
            simp [hg, hd, heval_r]
          have hvst : t07_hVal C (r, true) zStar - t07_bVal C t (r, true) = 1 - max 0 (1 - t a) - t a := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ zStar = -zStar r := by
              rw [t07_dot_ite]; ring
            simp only [hg]
            rw [hd, heval_r]
            rcases ha_eq with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
            · have heq : r = ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := Fin.ext h0
              rw [heq]; simp only [↓reduceIte]; ring
            · have heq : r = ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := Fin.ext h1
              have hne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp only [Prod.mk.injEq, hne0, false_and, ↓reduceIte]
              rw [heq]; simp only [and_self, ↓reduceIte]; ring
          rw [hvsf] at hcsf; rw [hvst] at hcst
          rw [heval_r]
          by_cases hpos : 0 < 1 - t a
          · rw [max_eq_right (le_of_lt hpos)] at hcsf ⊢
            have hlf0 : lamStar (r, false) = 0 := by nlinarith only [hcsf, hpos]
            have hlt_pos : 0 < lamStar (r, true) := by linarith only [hmp, hlf0]
            nlinarith only [hct, hlt_pos]
          · rw [max_eq_left (not_lt.mp hpos)] at hcst ⊢
            by_cases hlt0 : 1 - t a < 0
            · have hlt_zero : lamStar (r, true) = 0 := by nlinarith only [hcst, hlt0]
              have hlf_pos : 0 < lamStar (r, false) := by linarith only [hmp, hlt_zero]
              nlinarith only [hcf, hlf_pos]
            · have heq0 : 1 - t a = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hlt0)
              have hor : 0 < lamStar (r, false) ∨ 0 < lamStar (r, true) := by
                by_contra hnone; push Not at hnone; linarith only [hnone.1, hnone.2, hmp]
              rcases hor with hl | hr'
              · nlinarith only [hcf, hl]
              · nlinarith only [hct, hr', heq0]
        | interiorMax i hi =>
          have hne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
            intro h; subst h; rw [C.hgate0] at hg; cases hg
          have hne1 : r ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
            intro h; subst h; rw [C.hgate1] at hg; cases hg
          have hzi : z i = zStar i := ih i.val hi i rfl
          rw [hg] at heval_r; dsimp only at heval_r
          have hvf : t07_hVal C (r, false) z - t07_bVal C t (r, false) = -z r := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ z = -z r := by
              rw [t07_dot_ite]; ring
            simp [hg, hd]
          have hvt : t07_hVal C (r, true) z - t07_bVal C t (r, true) = zStar i - z r := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => (if s = i then (1 : ℝ) else 0) + (if s = r then -1 else 0)) ⬝ᵥ z = z i - z r := by
              unfold dotProduct; simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_ite_mul]; ring
            simp [hg, hd, hne0, hne1, hzi]
          have hmp := hls_max_pos r (by simp [hg])
          rw [hvf] at hcf; rw [hvt] at hct
          have hcsf := hls_comp (r, false)
          have hcst := hls_comp (r, true)
          have hvsf : t07_hVal C (r, false) zStar - t07_bVal C t (r, false) = -max 0 (zStar i) := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => if s = r then (-1 : ℝ) else 0) ⬝ᵥ zStar = -zStar r := by
              rw [t07_dot_ite]; ring
            simp [hg, hd, heval_r]
          have hvst : t07_hVal C (r, true) zStar - t07_bVal C t (r, true) = zStar i - max 0 (zStar i) := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            have hd : (fun s => (if s = i then (1 : ℝ) else 0) + (if s = r then -1 else 0)) ⬝ᵥ zStar =
                zStar i - zStar r := by
              unfold dotProduct; simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_ite_mul]; ring
            simp [hg, hd, hne0, hne1, heval_r]
          rw [hvsf] at hcsf; rw [hvst] at hcst
          rw [heval_r]
          by_cases hpos : 0 < zStar i
          · rw [max_eq_right (le_of_lt hpos)] at hcsf ⊢
            have hlf0 : lamStar (r, false) = 0 := by nlinarith only [hcsf, hpos]
            have hlt_pos : 0 < lamStar (r, true) := by linarith only [hmp, hlf0]
            nlinarith only [hct, hlt_pos]
          · rw [max_eq_left (not_lt.mp hpos)] at hcst ⊢
            by_cases hlt0 : zStar i < 0
            · have hlt_zero : lamStar (r, true) = 0 := by nlinarith only [hcst, hlt0]
              have hlf_pos : 0 < lamStar (r, false) := by linarith only [hmp, hlt_zero]
              nlinarith only [hcf, hlf_pos]
            · have heq0 : zStar i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hlt0)
              have hor : 0 < lamStar (r, false) ∨ 0 < lamStar (r, true) := by
                by_contra hnone; push Not at hnone; linarith only [hnone.1, hnone.2, hmp]
              rcases hor with hl | hr'
              · nlinarith only [hcf, hl]
              · nlinarith only [hct, hr', heq0]
        | linear i k' hi hk' α β γ =>
          have hne0 : r ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) C.hM⟩ := by
            intro h; subst h; rw [C.hgate0] at hg; cases hg
          have hne1 : r ≠ ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) C.hM⟩ := by
            intro h; subst h; rw [C.hgate1] at hg; cases hg
          have hzi : z i = zStar i := ih i.val hi i rfl
          have hzk : z k' = zStar k' := ih k'.val hk' k' rfl
          rw [hg] at heval_r; dsimp only at heval_r
          have hdot_f : t07_hVal C (r, false) z - t07_bVal C t (r, false) =
              z r - α * zStar i - β * zStar k' - γ := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            simp only [hg, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
            unfold dotProduct; simp_rw [sub_mul, Finset.sum_sub_distrib, t07_sum_ite_mul]
            rw [hzi, hzk]; ring
          have hdot_t : t07_hVal C (r, true) z - t07_bVal C t (r, true) =
              -(z r - α * zStar i - β * zStar k' - γ) := by
            unfold t07_hVal t07_bVal constraintW constraintConst
            simp only [hg, Prod.mk.injEq, hne0, hne1, false_and, ↓reduceIte, sub_zero]
            unfold dotProduct; simp_rw [add_mul, Finset.sum_add_distrib, t07_sum_neg_ite_mul, t07_sum_ite_mul]
            rw [hzi, hzk]; ring
          rw [heval_r]; linarith only [hf, ht', hdot_f, hdot_t]
    exact hind r.val r rfl
  have ht0_eq : t 0 = zStar C.out₁ := by
    have h1 : decodeZ C x C.out₁ = S_dag C * x (some C.out₁) := by
      unfold decodeZ gateShift isUnshifted; simp
    have h2 := congrFun hz_eq_zStar C.out₁
    simpa [t, z, h1] using h2
  have ht1_eq : t 1 = zStar C.out₂ := by
    have h1 : decodeZ C x C.out₂ = S_dag C * x (some C.out₂) := by
      unfold decodeZ gateShift isUnshifted; simp
    have h2 := congrFun hz_eq_zStar C.out₂
    simpa [t, z, h1] using h2
  have ht_unit : ∀ a : Fin 2, 0 ≤ t a ∧ t a ≤ 1 := by
    intro a
    have hu := C.hout_unit t ht_nn
    fin_cases a
    · change 0 ≤ t 0 ∧ t 0 ≤ 1; rw [ht0_eq]; exact ⟨hu.1, hu.2.1⟩
    · change 0 ≤ t 1 ∧ t 1 ≤ 1; rw [ht1_eq]; exact ⟨hu.2.2.1, hu.2.2.2⟩
  exact ⟨ht_unit, hz_eq_zStar, ht0_eq, ht1_eq⟩

end StronglyPolyVI
