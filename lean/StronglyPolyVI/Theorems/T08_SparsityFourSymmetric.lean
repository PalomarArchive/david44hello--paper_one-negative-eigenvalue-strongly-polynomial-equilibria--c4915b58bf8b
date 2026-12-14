-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T08 — Sparsity-Four Rock-Paper-Scissors Symmetric Nash Reduction
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

section SpectralTwoPair

private lemma t08_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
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

private def t08_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t08_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t08_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t08_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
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

private lemma t08_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t08_posInertia_two_pair {α : Type*} [Fintype α] [DecidableEq α]
    (S : Matrix α α ℝ) (hS : S.IsHermitian)
    (a₁ b₁ a₂ b₂ : α) (W₀ : ℝ) (hW₀ : 0 < W₀)
    (hab₁ : a₁ ≠ b₁) (ha₁₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂)
    (hb₁a₂ : b₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (hab₂ : a₂ ≠ b₂)
    (hquad : ∀ v : α → ℝ, v ⬝ᵥ S.mulVec v = -W₀ * (v a₁ * v b₁ + v a₂ * v b₂)) :
    posInertia S hS = 2 := by
  classical
  set U : Matrix α α ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUU, hUtU⟩ := t08_unitary_mulVec_equiv S hS
  let eU : (α → ℝ) ≃ₗ[ℝ] (α → ℝ) :=
    { toFun := U.mulVec, map_add' := Matrix.mulVec_add U,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Uᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
  apply le_antisymm
  · let Vpos : Submodule ℝ (α → ℝ) :=
      (t08_coordSub (fun i => 0 < hS.eigenvalues i)).map eU.toLinearMap
    let φ : (α → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v k => if k = 0 then v a₁ - v b₁ else v a₂ - v b₂
        map_add' := fun v w => by funext k; by_cases hk : k = 0 <;> simp [hk] <;> ring
        map_smul' := fun r v => by funext k; by_cases hk : k = 0 <;> simp [hk] <;> ring }
    let W : Submodule ℝ (α → ℝ) := LinearMap.ker φ
    have hfinV : Module.finrank ℝ Vpos = posInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eU, t08_finrank_coordSub]; rfl
    have hfinW : Fintype.card α - 2 ≤ Module.finrank ℝ W := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_pi] using this
      rw [Module.finrank_pi] at hrn
      dsimp only [W]; omega
    have hdisj : Vpos ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, hc, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hgt0 : 0 < eU c ⬝ᵥ S.mulVec (eU c) := by
        rw [t08_quadForm_spectral S hS (eU c)]
        have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU c) = c := eU.left_inv c
        rw [hUt]
        rcases Function.ne_iff.mp hc_ne with ⟨i₀, hi₀⟩
        have hi₀P : 0 < hS.eigenvalues i₀ := by by_contra h; exact hi₀ (hc i₀ h)
        exact Finset.sum_pos' (fun i _ => by
            by_cases hi : 0 < hS.eigenvalues i
            · exact mul_nonneg (le_of_lt hi) (sq_nonneg _)
            · rw [hc i hi]; simp)
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀P (sq_pos_of_ne_zero hi₀)⟩
      have hker0 := congrFun hvW 0
      have hker1 := congrFun hvW 1
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Pi.zero_apply,
        Fin.one_eq_zero_iff, Nat.succ_ne_self] at hker0 hker1
      have h1 : eU c a₁ = eU c b₁ := sub_eq_zero.mp hker0
      have h2 : eU c a₂ = eU c b₂ := sub_eq_zero.mp hker1
      have hle0 : eU c ⬝ᵥ S.mulVec (eU c) ≤ 0 := by
        rw [hquad (eU c), h1, h2]
        have hsq : 0 ≤ eU c b₁ * eU c b₁ + eU c b₂ * eU c b₂ :=
          add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        nlinarith only [hW₀, hsq]
      linarith only [hgt0, hle0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq Vpos W
    rw [hdisj, finrank_bot, add_zero, hfinV] at hdim
    have hle : Module.finrank ℝ (Vpos ⊔ W : Submodule ℝ (α → ℝ)) ≤ Fintype.card α := by
      have := Submodule.finrank_le (Vpos ⊔ W)
      rwa [Module.finrank_pi] at this
    have hcard_ge2 : 2 ≤ Fintype.card α := by
      have hne : a₁ ≠ a₂ := ha₁₂
      have hsub : ({a₁, a₂} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_pair hne] at hsub
      exact hsub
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
    let Wnp : Submodule ℝ (α → ℝ) :=
      (t08_coordSub (fun i => ¬ 0 < hS.eigenvalues i)).map eU.toLinearMap
    have hfinW : Module.finrank ℝ Wnp = Fintype.card α - posInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eU, t08_finrank_coordSub]
      unfold posInertia
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hdisj : V ⊓ Wnp = ⊥ := by
      rw [eq_bot_iff]
      intro v ⟨hvV, hvW⟩
      rw [Submodule.mem_bot]
      by_contra hv0
      rcases hvV with ⟨c, rfl⟩
      have hc_ne : c ≠ 0 := fun h => hv0 (by simp [h])
      have hgt0 : 0 < ψ c ⬝ᵥ S.mulVec (ψ c) := by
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
      have hle0 : ψ c ⬝ᵥ S.mulVec (ψ c) ≤ 0 := by
        rw [← hd_eq]
        change eU d ⬝ᵥ S.mulVec (eU d) ≤ 0
        rw [t08_quadForm_spectral S hS (eU d)]
        have hUt : hS.eigenvectorUnitary.1ᵀ.mulVec (eU d) = d := eU.left_inv d
        rw [hUt]
        refine Finset.sum_nonpos fun i _ => ?_
        by_cases hi : ¬ 0 < hS.eigenvalues i
        · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)
        · rw [hd i hi]; simp
      linarith only [hgt0, hle0]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V Wnp
    rw [hdisj, finrank_bot, add_zero, hfinV, hfinW] at hdim
    have hle : Module.finrank ℝ (V ⊔ Wnp : Submodule ℝ (α → ℝ)) ≤ Fintype.card α := by
      have := Submodule.finrank_le (V ⊔ Wnp)
      rwa [Module.finrank_pi] at this
    have hpos_le : posInertia S hS ≤ Fintype.card α := by
      unfold posInertia; exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega

end SpectralTwoPair

private lemma t08_maxAbs_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ maxAbs A := by
  classical
  unfold maxAbs
  have : ∀ (s : Finset (m × n)), 0 ≤ s.fold max (0 : ℝ) (fun p => |A p.1 p.2|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  exact this Finset.univ

private lemma t08_abs_le_maxAbs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (i : m) (j : n) : |A i j| ≤ maxAbs A := by
  classical
  unfold maxAbs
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
  exact hgen Finset.univ (Finset.mem_univ _)

private lemma t08_quadForm_symPart {n : Type*} [Fintype n] (G : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (symPart G).mulVec v = v ⬝ᵥ G.mulVec v := by
  unfold symPart
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have htr : v ⬝ᵥ Gᵀ.mulVec v = v ⬝ᵥ G.mulVec v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, smul_eq_mul]; ring

theorem t08_sparsity_four_symmetric_nash_reduction
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty m] [Nonempty n]
    (A B : Matrix m n ℝ) (i₁ i₂ : m) (j₁ j₂ : n) (W₀ : ℝ)
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (hW₀ : 0 < W₀)
    (hAB : ∀ i j, (A + B) i j = if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then -W₀ else 0) :
    let C := rpsSymmetricMatrix A B
    (∀ u, (C + Cᵀ) u u = 0) ∧
    (matrixSupport (C + Cᵀ)).card = 4 ∧
    symPosInertia C = 2 ∧
    symPosInertia ((simplexTangentSumUnit m n)ᵀ * C * simplexTangentSumUnit m n) = 2 ∧
    (∀ z : Sum (Sum m n) Unit → ℝ,
      IsSymmetricNash C z →
      let p₁ : ℝ := ∑ i : m, z (Sum.inl (Sum.inl i))
      let p₂ : ℝ := ∑ j : n, z (Sum.inl (Sum.inr j))
      let p₃ : ℝ := z (Sum.inr ())
      0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧
      IsBimatrixNash A B
        (fun i => z (Sum.inl (Sum.inl i)) / p₁)
        (fun j => z (Sum.inl (Sum.inr j)) / p₂)) := by
  dsimp only
  set C := rpsSymmetricMatrix A B
  set U : ℝ := 1 + max (maxAbs A) (maxAbs B)
  set R : ℝ := 10 * U
  have hU_ge1 : 1 ≤ U := by
    have : 0 ≤ max (maxAbs A) (maxAbs B) := le_max_of_le_left (t08_maxAbs_nonneg A)
    linarith only [this]
  have hCCt : ∀ u v : Sum (Sum m n) Unit,
      (C + Cᵀ) u v =
        match u, v with
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => (A + B) i j
        | Sum.inl (Sum.inr j), Sum.inl (Sum.inl i) => (A + B) i j
        | _, _ => 0 := by
    intro u v
    cases u with
    | inr u0 =>
      cases u0; cases v with
      | inr v0 => cases v0; simp [C, rpsSymmetricMatrix]
      | inl s => cases s <;> simp [C, rpsSymmetricMatrix]
    | inl s =>
      cases s with
      | inl i =>
        cases v with
        | inr v0 => cases v0; simp [C, rpsSymmetricMatrix]
        | inl t =>
          cases t with
          | inl i' => simp [C, rpsSymmetricMatrix]
          | inr j => simp [C, rpsSymmetricMatrix]
      | inr j =>
        cases v with
        | inr v0 => cases v0; simp [C, rpsSymmetricMatrix]
        | inl t =>
          cases t with
          | inl i => simp [C, rpsSymmetricMatrix]; ring
          | inr j' => simp [C, rpsSymmetricMatrix]
  have hdiag0 : ∀ u, (C + Cᵀ) u u = 0 := by
    intro u; rw [hCCt]; cases u with
    | inr _ => rfl
    | inl s => cases s <;> rfl
  let a₁ : Sum (Sum m n) Unit := Sum.inl (Sum.inl i₁)
  let b₁ : Sum (Sum m n) Unit := Sum.inl (Sum.inr j₁)
  let a₂ : Sum (Sum m n) Unit := Sum.inl (Sum.inl i₂)
  let b₂ : Sum (Sum m n) Unit := Sum.inl (Sum.inr j₂)
  have hsupp_eq : matrixSupport (C + Cᵀ) = {(a₁, b₁), (b₁, a₁), (a₂, b₂), (b₂, a₂)} := by
    classical
    ext ⟨u, v⟩
    simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [hCCt]
    cases u with
    | inr u0 =>
      cases u0; simp [a₁, b₁, a₂, b₂]
    | inl s =>
      cases s with
      | inl i =>
        cases v with
        | inr v0 => cases v0; simp [a₁, b₁, a₂, b₂]
        | inl t =>
          cases t with
          | inl i' => simp [a₁, b₁, a₂, b₂]
          | inr j =>
            dsimp only
            rw [hAB i j]
            simp only [a₁, b₁, a₂, b₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
              false_or]
            by_cases h : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
            · simp [h, ne_of_gt hW₀]
            · simp [h]
      | inr j =>
        cases v with
        | inr v0 => cases v0; simp [a₁, b₁, a₂, b₂]
        | inl t =>
          cases t with
          | inr j' => simp [a₁, b₁, a₂, b₂]
          | inl i =>
            dsimp only
            rw [hAB i j]
            simp only [a₁, b₁, a₂, b₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
              false_or]
            have hiff : ((i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)) ↔
                ((j = j₁ ∧ i = i₁) ∨ (j = j₂ ∧ i = i₂)) := by tauto
            by_cases h : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
            · simp [h, hiff.mp h, ne_of_gt hW₀]
            · simp [h, mt hiff.mpr h]
  have hsupp_card : (matrixSupport (C + Cᵀ)).card = 4 := by
    rw [hsupp_eq]
    have h1 : (a₁, b₁) ∉ ({(b₁, a₁), (a₂, b₂), (b₂, a₂)} : Finset _) := by
      simp [a₁, b₁, a₂, b₂, hi]
    have h2 : (b₁, a₁) ∉ ({(a₂, b₂), (b₂, a₂)} : Finset _) := by
      simp [a₁, b₁, a₂, b₂, hj]
    have h3 : (a₂, b₂) ∉ ({(b₂, a₂)} : Finset _) := by
      simp [a₂, b₂]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hquadC : ∀ v : Sum (Sum m n) Unit → ℝ,
      v ⬝ᵥ (symPart C).mulVec v = -W₀ * (v a₁ * v b₁ + v a₂ * v b₂) := by
    intro v
    have h1 : v ⬝ᵥ (symPart C).mulVec v = (1 / 2 : ℝ) * ∑ u, ∑ w, v u * (C + Cᵀ) u w * v w := by
      unfold symPart dotProduct Matrix.mulVec
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [h1]
    have hsum : ∑ u : Sum (Sum m n) Unit, ∑ w : Sum (Sum m n) Unit, v u * (C + Cᵀ) u w * v w =
        -2 * W₀ * (v a₁ * v b₁ + v a₂ * v b₂) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hunit : ∑ u : Unit, ∑ w, v (Sum.inr u) * (C + Cᵀ) (Sum.inr u) w * v w = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
        cases u; rw [hCCt]; simp
      rw [hunit, add_zero]
      have hblock1 : ∑ i : m, ∑ w, v (Sum.inl (Sum.inl i)) * (C + Cᵀ) (Sum.inl (Sum.inl i)) w * v w =
          -W₀ * (v a₁ * v b₁ + v a₂ * v b₂) := by
        have hrow : ∀ i : m, ∑ w, v (Sum.inl (Sum.inl i)) * (C + Cᵀ) (Sum.inl (Sum.inl i)) w * v w =
            ∑ j : n, v (Sum.inl (Sum.inl i)) * (A + B) i j * v (Sum.inl (Sum.inr j)) := by
          intro i
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0a : ∑ i' : m, v (Sum.inl (Sum.inl i)) * (C + Cᵀ) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i')) * v (Sum.inl (Sum.inl i')) = 0 := by
            refine Finset.sum_eq_zero fun i' _ => ?_; rw [hCCt]; simp
          have h0b : ∑ u : Unit, v (Sum.inl (Sum.inl i)) * (C + Cᵀ) (Sum.inl (Sum.inl i)) (Sum.inr u) * v (Sum.inr u) = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_; cases u; rw [hCCt]; simp
          rw [h0a, zero_add, h0b, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [hCCt]
        simp_rw [hrow, hAB]
        have hsplit : ∀ (i : m) (j : n),
            v (Sum.inl (Sum.inl i)) *
              (if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then -W₀ else 0) * v (Sum.inl (Sum.inr j)) =
            (if i = i₁ ∧ j = j₁ then -W₀ * (v a₁ * v b₁) else 0) +
            (if i = i₂ ∧ j = j₂ then -W₀ * (v a₂ * v b₂) else 0) := by
          intro i j
          by_cases h1 : i = i₁ ∧ j = j₁
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [true_and, true_or, ↓reduceIte, hi, false_and, add_zero, a₁, b₁]; ring
          · by_cases h2 : i = i₂ ∧ j = j₂
            · rcases h2 with ⟨rfl, rfl⟩
              simp only [h1, true_and, or_true, ↓reduceIte, zero_add, a₂, b₂]; ring
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hs1 : ∑ i : m, ∑ j : n, (if i = i₁ ∧ j = j₁ then -W₀ * (v a₁ * v b₁) else 0) =
            -W₀ * (v a₁ * v b₁) := by
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro i _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ i₁) h
        have hs2 : ∑ i : m, ∑ j : n, (if i = i₂ ∧ j = j₂ then -W₀ * (v a₂ * v b₂) else 0) =
            -W₀ * (v a₂ * v b₂) := by
          rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single j₂]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ j₂) h
          · intro i _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ i₂) h
        rw [hs1, hs2]; ring
      have hblock2 : ∑ j : n, ∑ w, v (Sum.inl (Sum.inr j)) * (C + Cᵀ) (Sum.inl (Sum.inr j)) w * v w =
          -W₀ * (v a₁ * v b₁ + v a₂ * v b₂) := by
        have hrow : ∀ j : n, ∑ w, v (Sum.inl (Sum.inr j)) * (C + Cᵀ) (Sum.inl (Sum.inr j)) w * v w =
            ∑ i : m, v (Sum.inl (Sum.inr j)) * (A + B) i j * v (Sum.inl (Sum.inl i)) := by
          intro j
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have h0a : ∑ j' : n, v (Sum.inl (Sum.inr j)) * (C + Cᵀ) (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inr j')) * v (Sum.inl (Sum.inr j')) = 0 := by
            refine Finset.sum_eq_zero fun j' _ => ?_; rw [hCCt]; simp
          have h0b : ∑ u : Unit, v (Sum.inl (Sum.inr j)) * (C + Cᵀ) (Sum.inl (Sum.inr j)) (Sum.inr u) * v (Sum.inr u) = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_; cases u; rw [hCCt]; simp
          rw [h0a, add_zero, h0b, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_; rw [hCCt]
        simp_rw [hrow, hAB]
        rw [Finset.sum_comm]
        have hsplit : ∀ (i : m) (j : n),
            v (Sum.inl (Sum.inr j)) *
              (if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then -W₀ else 0) * v (Sum.inl (Sum.inl i)) =
            (if i = i₁ ∧ j = j₁ then -W₀ * (v a₁ * v b₁) else 0) +
            (if i = i₂ ∧ j = j₂ then -W₀ * (v a₂ * v b₂) else 0) := by
          intro i j
          by_cases h1 : i = i₁ ∧ j = j₁
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [true_and, true_or, ↓reduceIte, hi, false_and, add_zero, a₁, b₁]; ring
          · by_cases h2 : i = i₂ ∧ j = j₂
            · rcases h2 with ⟨rfl, rfl⟩
              simp only [h1, true_and, or_true, ↓reduceIte, zero_add, a₂, b₂]; ring
            · simp [h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hs1 : ∑ i : m, ∑ j : n, (if i = i₁ ∧ j = j₁ then -W₀ * (v a₁ * v b₁) else 0) =
            -W₀ * (v a₁ * v b₁) := by
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ j₁) h
          · intro i _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ i₁) h
        have hs2 : ∑ i : m, ∑ j : n, (if i = i₂ ∧ j = j₂ then -W₀ * (v a₂ * v b₂) else 0) =
            -W₀ * (v a₂ * v b₂) := by
          rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single j₂]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ j₂) h
          · intro i _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ i₂) h
        rw [hs1, hs2]; ring
      rw [hblock1, hblock2]; ring
    rw [hsum]; ring
  have hposC : symPosInertia C = 2 :=
    t08_posInertia_two_pair (symPart C) (symPart_isHermitian C) a₁ b₁ a₂ b₂ W₀ hW₀
      (by simp [a₁, b₁]) (by simp [a₁, a₂, hi]) (by simp [a₁, b₂])
      (by simp [b₁, a₂]) (by simp [b₁, b₂, hj]) (by simp [a₂, b₂]) hquadC
  have hposT : symPosInertia ((simplexTangentSumUnit m n)ᵀ * C * simplexTangentSumUnit m n) = 2 := by
    set T := simplexTangentSumUnit m n
    have hquadT : ∀ u : Sum m n → ℝ,
        u ⬝ᵥ (symPart (Tᵀ * C * T)).mulVec u =
          -W₀ * (u (Sum.inl i₁) * u (Sum.inr j₁) + u (Sum.inl i₂) * u (Sum.inr j₂)) := by
      intro u
      rw [t08_quadForm_symPart]
      have h1 : u ⬝ᵥ (Tᵀ * C * T).mulVec u = (T.mulVec u) ⬝ᵥ C.mulVec (T.mulVec u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      rw [h1, ← t08_quadForm_symPart C (T.mulVec u), hquadC (T.mulVec u)]
      have hTinl : ∀ s : Sum m n, T.mulVec u (Sum.inl s) = u s := by
        intro s
        simp only [T, Matrix.mulVec, dotProduct, simplexTangentSumUnit, Matrix.of_apply]
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · intro h; exact absurd (Finset.mem_univ s) h
      simp only [a₁, b₁, a₂, b₂, hTinl]
    exact t08_posInertia_two_pair (symPart (Tᵀ * C * T)) (symPart_isHermitian _)
      (Sum.inl i₁) (Sum.inr j₁) (Sum.inl i₂) (Sum.inr j₂) W₀ hW₀
      (by simp) (by simp [hi]) (by simp) (by simp) (by simp [hj]) (by simp) hquadT
  refine ⟨hdiag0, hsupp_card, hposC, hposT, ?_⟩
  intro z hNash
  set p₁ : ℝ := ∑ i : m, z (Sum.inl (Sum.inl i))
  set p₂ : ℝ := ∑ j : n, z (Sum.inl (Sum.inr j))
  set p₃ : ℝ := z (Sum.inr ())
  have hp1_nn : 0 ≤ p₁ := Finset.sum_nonneg fun i _ => hNash.1.1 _
  have hp2_nn : 0 ≤ p₂ := Finset.sum_nonneg fun j _ => hNash.1.1 _
  have hp3_nn : 0 ≤ p₃ := hNash.1.1 _
  have hsum_unit : ∀ f : Unit → ℝ, ∑ u : Unit, f u = f () := fun f => by
    have : (Finset.univ : Finset Unit) = {()} := by ext u; cases u; simp
    rw [this, Finset.sum_singleton]
  have hpsum : p₁ + p₂ + p₃ = 1 := by
    have hs := hNash.1.2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit] at hs
    exact hs
  have hCz1 : ∀ i : m, (C.mulVec z) (Sum.inl (Sum.inl i)) =
      (∑ j : n, A i j * z (Sum.inl (Sum.inr j))) + R * (p₂ - p₃) := by
    intro i
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit]
    simp only [C, rpsSymmetricMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
      add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [p₂, p₃, R, U]; ring
  have hCz2 : ∀ j : n, (C.mulVec z) (Sum.inl (Sum.inr j)) =
      (∑ i : m, B i j * z (Sum.inl (Sum.inl i))) + R * (p₃ - p₁) := by
    intro j
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit]
    simp only [C, rpsSymmetricMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero,
      sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [p₁, p₃, R, U]; ring
  have hCz3 : (C.mulVec z) (Sum.inr ()) = R * (p₁ - p₂) := by
    unfold Matrix.mulVec dotProduct
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit]
    simp only [C, rpsSymmetricMatrix, Matrix.of_apply, zero_mul, neg_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    dsimp only [p₁, p₂, R, U]; ring
  have hA_bnd : ∀ i : m, |∑ j : n, A i j * z (Sum.inl (Sum.inr j))| ≤ U * p₂ := by
    intro i
    calc |∑ j : n, A i j * z (Sum.inl (Sum.inr j))|
        ≤ ∑ j : n, |A i j * z (Sum.inl (Sum.inr j))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A i j| * z (Sum.inl (Sum.inr j)) := by
          refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hNash.1.1 _)]
      _ ≤ ∑ j : n, U * z (Sum.inl (Sum.inr j)) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hNash.1.1 _)
          have h1 : |A i j| ≤ maxAbs A := t08_abs_le_maxAbs A i j
          have h2 : maxAbs A ≤ max (maxAbs A) (maxAbs B) := le_max_left _ _
          dsimp only [U]; linarith only [h1, h2]
      _ = U * p₂ := by rw [← Finset.mul_sum]
  have hB_bnd : ∀ j : n, |∑ i : m, B i j * z (Sum.inl (Sum.inl i))| ≤ U * p₁ := by
    intro j
    calc |∑ i : m, B i j * z (Sum.inl (Sum.inl i))|
        ≤ ∑ i : m, |B i j * z (Sum.inl (Sum.inl i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : m, |B i j| * z (Sum.inl (Sum.inl i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hNash.1.1 _)]
      _ ≤ ∑ i : m, U * z (Sum.inl (Sum.inl i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hNash.1.1 _)
          have h1 : |B i j| ≤ maxAbs B := t08_abs_le_maxAbs B i j
          have h2 : maxAbs B ≤ max (maxAbs A) (maxAbs B) := le_max_right _ _
          dsimp only [U]; linarith only [h1, h2]
      _ = U * p₁ := by rw [← Finset.mul_sum]
  have hNash_coord : ∀ u : Sum (Sum m n) Unit, (C.mulVec z) u ≤ z ⬝ᵥ C.mulVec z := by
    intro u
    let eu : Sum (Sum m n) Unit → ℝ := Pi.single u 1
    have heu : eu ∈ stdSimplex _ :=
      ⟨fun v => by by_cases h : v = u <;> simp [eu, h], by simp [eu]⟩
    have hopt := hNash.2 eu heu
    have heu_dot : eu ⬝ᵥ C.mulVec z = (C.mulVec z) u := by
      unfold dotProduct
      rw [Finset.sum_eq_single u]
      · simp [eu]
      · intro v _ hv; simp [eu, Pi.single_eq_of_ne hv]
      · intro h; exact absurd (Finset.mem_univ u) h
    rwa [heu_dot] at hopt
  have hNash_supp : ∀ u : Sum (Sum m n) Unit, 0 < z u → (C.mulVec z) u = z ⬝ᵥ C.mulVec z := by
    intro u hzu
    by_contra hne
    have hlt : (C.mulVec z) u < z ⬝ᵥ C.mulVec z := lt_of_le_of_ne (hNash_coord u) hne
    have hsum_lt : z ⬝ᵥ C.mulVec z < z ⬝ᵥ C.mulVec z := by
      unfold dotProduct
      calc ∑ v, z v * (C.mulVec z) v
          < ∑ v, z v * (z ⬝ᵥ C.mulVec z) :=
            Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (hNash_coord v) (hNash.1.1 v))
              ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left hlt hzu⟩
        _ = z ⬝ᵥ C.mulVec z := by rw [← Finset.sum_mul, hNash.1.2, one_mul]
    exact lt_irrefl _ hsum_lt
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hp3_pos : 0 < p₃ := by
    by_contra hp3
    have hp3_0 : p₃ = 0 := le_antisymm (not_lt.mp hp3) hp3_nn
    by_cases hp2_0 : p₂ = 0
    · have hp1_1 : p₁ = 1 := by linarith only [hpsum, hp3_0, hp2_0]
      rcases Finset.exists_ne_zero_of_sum_ne_zero (show p₁ ≠ 0 by linarith only [hp1_1]) with ⟨i, _, hi⟩
      have hzi_pos : 0 < z (Sum.inl (Sum.inl i)) := lt_of_le_of_ne (hNash.1.1 _) hi.symm
      have hval := hNash_supp _ hzi_pos
      have hle := hNash_coord (Sum.inr ())
      rw [hCz1 i] at hval; rw [hCz3] at hle
      rw [hp3_0, hp2_0] at hval; rw [hp2_0, hp1_1] at hle
      have hA0 := hA_bnd i
      rw [hp2_0, mul_zero, abs_le] at hA0
      dsimp only [R] at hval hle
      linarith only [hval, hle, hA0.2, hU_ge1]
    · have hp2_pos : 0 < p₂ := lt_of_le_of_ne hp2_nn (Ne.symm hp2_0)
      rcases Finset.exists_ne_zero_of_sum_ne_zero hp2_0 with ⟨j, _, hj⟩
      have hzj_pos : 0 < z (Sum.inl (Sum.inr j)) := lt_of_le_of_ne (hNash.1.1 _) hj.symm
      have hval := hNash_supp _ hzj_pos
      have hle := hNash_coord (Sum.inl (Sum.inl i₀))
      rw [hCz2 j] at hval; rw [hCz1 i₀] at hle
      rw [hp3_0] at hval hle
      have hA := (abs_le.mp (hA_bnd i₀)).1
      have hB := (abs_le.mp (hB_bnd j)).2
      dsimp only [R] at hval hle
      nlinarith only [hval, hle, hA, hB, hp1_nn, hp2_pos, hU_ge1]
  have hp2_pos : 0 < p₂ := by
    by_contra hp2
    have hp2_0 : p₂ = 0 := le_antisymm (not_lt.mp hp2) hp2_nn
    by_cases hp1_0 : p₁ = 0
    · have hp3_1 : p₃ = 1 := by linarith only [hpsum, hp2_0, hp1_0]
      have hval := hNash_supp (Sum.inr ()) hp3_pos
      have hle := hNash_coord (Sum.inl (Sum.inr j₀))
      rw [hCz3] at hval; rw [hCz2 j₀] at hle
      rw [hp2_0, hp1_0] at hval; rw [hp1_0, hp3_1] at hle
      have hB := (abs_le.mp (hB_bnd j₀)).1
      rw [hp1_0, mul_zero] at hB
      dsimp only [R] at hval hle
      linarith only [hval, hle, hB, hU_ge1]
    · have hp1_pos : 0 < p₁ := lt_of_le_of_ne hp1_nn (Ne.symm hp1_0)
      rcases Finset.exists_ne_zero_of_sum_ne_zero hp1_0 with ⟨i, _, hi⟩
      have hzi_pos : 0 < z (Sum.inl (Sum.inl i)) := lt_of_le_of_ne (hNash.1.1 _) hi.symm
      have hval := hNash_supp _ hzi_pos
      have hle := hNash_coord (Sum.inr ())
      rw [hCz1 i] at hval; rw [hCz3] at hle
      rw [hp2_0] at hval hle
      have hA := (abs_le.mp (hA_bnd i)).2
      rw [hp2_0, mul_zero] at hA
      dsimp only [R] at hval hle
      nlinarith only [hval, hle, hA, hp1_pos, hp3_pos, hU_ge1]
  have hp1_pos : 0 < p₁ := by
    by_contra hp1
    have hp1_0 : p₁ = 0 := le_antisymm (not_lt.mp hp1) hp1_nn
    have hval := hNash_supp (Sum.inr ()) hp3_pos
    have hle := hNash_coord (Sum.inl (Sum.inr j₀))
    rw [hCz3] at hval; rw [hCz2 j₀] at hle
    rw [hp1_0] at hval hle
    have hB := (abs_le.mp (hB_bnd j₀)).1
    rw [hp1_0, mul_zero] at hB
    dsimp only [R] at hval hle
    nlinarith only [hval, hle, hB, hp2_pos, hp3_pos, hU_ge1]
  refine ⟨hp1_pos, hp2_pos, hp3_pos, ?_⟩
  set x : m → ℝ := fun i => z (Sum.inl (Sum.inl i)) / p₁
  set y : n → ℝ := fun j => z (Sum.inl (Sum.inr j)) / p₂
  have hx_simp : x ∈ stdSimplex m := by
    refine ⟨fun i => div_nonneg (hNash.1.1 _) (le_of_lt hp1_pos), ?_⟩
    simp only [x, ← Finset.sum_div]; exact div_self (ne_of_gt hp1_pos)
  have hy_simp : y ∈ stdSimplex n := by
    refine ⟨fun j => div_nonneg (hNash.1.1 _) (le_of_lt hp2_pos), ?_⟩
    simp only [y, ← Finset.sum_div]; exact div_self (ne_of_gt hp2_pos)
  refine ⟨hx_simp, hy_simp, ?_, ?_⟩
  · intro x' hx'
    simp only [zero_dotProduct, add_zero]
    let z' : Sum (Sum m n) Unit → ℝ := fun u =>
      match u with
      | Sum.inl (Sum.inl i) => p₁ * x' i
      | Sum.inl (Sum.inr j) => z (Sum.inl (Sum.inr j))
      | Sum.inr () => p₃
    have hz'_simp : z' ∈ stdSimplex _ := by
      refine ⟨fun u => by cases u with
        | inr u0 => cases u0; exact hp3_nn
        | inl s => cases s with
          | inl i => exact mul_nonneg (le_of_lt hp1_pos) (hx'.1 i)
          | inr j => exact hNash.1.1 _, ?_⟩
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit]
      simp only [z', ← Finset.mul_sum, hx'.2, mul_one]; exact hpsum
    have hopt := hNash.2 z' hz'_simp
    unfold dotProduct at hopt
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit,
      Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit] at hopt
    simp only [z'] at hopt
    have hblock1 : ∑ i : m, p₁ * x' i * (C.mulVec z) (Sum.inl (Sum.inl i)) ≤
        ∑ i : m, z (Sum.inl (Sum.inl i)) * (C.mulVec z) (Sum.inl (Sum.inl i)) := by
      linarith only [hopt]
    have hlhs : ∑ i : m, p₁ * x' i * (C.mulVec z) (Sum.inl (Sum.inl i)) =
        p₁ * p₂ * (x' ⬝ᵥ A.mulVec y) + p₁ * R * (p₂ - p₃) := by
      simp_rw [hCz1]
      have h1 : ∀ i : m, (∑ j : n, A i j * z (Sum.inl (Sum.inr j))) = p₂ * (A.mulVec y) i := by
        intro i; unfold Matrix.mulVec dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [y]; field_simp [ne_of_gt hp2_pos]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      have ha : ∑ i : m, p₁ * x' i * (p₂ * (A.mulVec y) i) = p₁ * p₂ * (x' ⬝ᵥ A.mulVec y) := by
        unfold dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hb : ∑ i : m, p₁ * x' i * (R * (p₂ - p₃)) = p₁ * R * (p₂ - p₃) := by
        have : ∀ i : m, p₁ * x' i * (R * (p₂ - p₃)) = x' i * (p₁ * R * (p₂ - p₃)) := fun i => by ring
        simp_rw [this, ← Finset.sum_mul, hx'.2, one_mul]
      rw [ha, hb]
    have hrhs : ∑ i : m, z (Sum.inl (Sum.inl i)) * (C.mulVec z) (Sum.inl (Sum.inl i)) =
        p₁ * p₂ * (x ⬝ᵥ A.mulVec y) + p₁ * R * (p₂ - p₃) := by
      simp_rw [hCz1]
      have h1 : ∀ i : m, (∑ j : n, A i j * z (Sum.inl (Sum.inr j))) = p₂ * (A.mulVec y) i := by
        intro i; unfold Matrix.mulVec dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [y]; field_simp [ne_of_gt hp2_pos]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      have ha : ∑ i : m, z (Sum.inl (Sum.inl i)) * (p₂ * (A.mulVec y) i) = p₁ * p₂ * (x ⬝ᵥ A.mulVec y) := by
        unfold dotProduct; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x]; field_simp [ne_of_gt hp1_pos]
      have hb : ∑ i : m, z (Sum.inl (Sum.inl i)) * (R * (p₂ - p₃)) = p₁ * R * (p₂ - p₃) := by
        rw [← Finset.sum_mul]; ring
      rw [ha, hb]
    rw [hlhs, hrhs] at hblock1
    have hp12 : 0 < p₁ * p₂ := mul_pos hp1_pos hp2_pos
    nlinarith only [hblock1, hp12]
  · intro y' hy'
    simp only [zero_dotProduct, add_zero]
    let z' : Sum (Sum m n) Unit → ℝ := fun u =>
      match u with
      | Sum.inl (Sum.inl i) => z (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => p₂ * y' j
      | Sum.inr () => p₃
    have hz'_simp : z' ∈ stdSimplex _ := by
      refine ⟨fun u => by cases u with
        | inr u0 => cases u0; exact hp3_nn
        | inl s => cases s with
          | inl i => exact hNash.1.1 _
          | inr j => exact mul_nonneg (le_of_lt hp2_pos) (hy'.1 j), ?_⟩
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit]
      simp only [z', ← Finset.mul_sum, hy'.2, mul_one]; exact hpsum
    have hopt := hNash.2 z' hz'_simp
    unfold dotProduct at hopt
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit,
      Fintype.sum_sum_type, Fintype.sum_sum_type, hsum_unit] at hopt
    simp only [z'] at hopt
    have hblock2 : ∑ j : n, p₂ * y' j * (C.mulVec z) (Sum.inl (Sum.inr j)) ≤
        ∑ j : n, z (Sum.inl (Sum.inr j)) * (C.mulVec z) (Sum.inl (Sum.inr j)) := by
      linarith only [hopt]
    have hBy : ∀ (w : n → ℝ), ∑ j : n, w j * (∑ i : m, B i j * x i) = x ⬝ᵥ B.mulVec w := by
      intro w
      unfold dotProduct Matrix.mulVec
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hlhs : ∑ j : n, p₂ * y' j * (C.mulVec z) (Sum.inl (Sum.inr j)) =
        p₁ * p₂ * (x ⬝ᵥ B.mulVec y') + p₂ * R * (p₃ - p₁) := by
      simp_rw [hCz2]
      have h1 : ∀ j : n, (∑ i : m, B i j * z (Sum.inl (Sum.inl i))) = p₁ * (∑ i : m, B i j * x i) := by
        intro j; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x]; field_simp [ne_of_gt hp1_pos]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      have ha : ∑ j : n, p₂ * y' j * (p₁ * ∑ i : m, B i j * x i) = p₁ * p₂ * (x ⬝ᵥ B.mulVec y') := by
        rw [← hBy y', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hb : ∑ j : n, p₂ * y' j * (R * (p₃ - p₁)) = p₂ * R * (p₃ - p₁) := by
        have : ∀ j : n, p₂ * y' j * (R * (p₃ - p₁)) = y' j * (p₂ * R * (p₃ - p₁)) := fun j => by ring
        simp_rw [this, ← Finset.sum_mul, hy'.2, one_mul]
      rw [ha, hb]
    have hrhs : ∑ j : n, z (Sum.inl (Sum.inr j)) * (C.mulVec z) (Sum.inl (Sum.inr j)) =
        p₁ * p₂ * (x ⬝ᵥ B.mulVec y) + p₂ * R * (p₃ - p₁) := by
      simp_rw [hCz2]
      have h1 : ∀ j : n, (∑ i : m, B i j * z (Sum.inl (Sum.inl i))) = p₁ * (∑ i : m, B i j * x i) := by
        intro j; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x]; field_simp [ne_of_gt hp1_pos]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      have ha : ∑ j : n, z (Sum.inl (Sum.inr j)) * (p₁ * ∑ i : m, B i j * x i) = p₁ * p₂ * (x ⬝ᵥ B.mulVec y) := by
        rw [← hBy y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [y]; field_simp [ne_of_gt hp2_pos]
      have hb : ∑ j : n, z (Sum.inl (Sum.inr j)) * (R * (p₃ - p₁)) = p₂ * R * (p₃ - p₁) := by
        rw [← Finset.sum_mul]; ring
      rw [ha, hb]
    rw [hlhs, hrhs] at hblock2
    have hp12 : 0 < p₁ * p₂ := mul_pos hp1_pos hp2_pos
    nlinarith only [hblock2, hp12]

end StronglyPolyVI
