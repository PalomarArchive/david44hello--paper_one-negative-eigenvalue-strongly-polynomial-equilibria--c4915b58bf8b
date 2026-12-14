-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of T10 — Unit-Cube AVI Lifting, Diagonal Inertia Preservation, and Clamping FIXP
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix BigOperators

section SpectralPullback

private lemma t10_quadForm_spectral {n : Type*} [Fintype n] [DecidableEq n]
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

private def t10_coordSub {n : Type*} (P : n → Prop) : Submodule ℝ (n → ℝ) where
  carrier := { c | ∀ i, ¬ P i → c i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' r _ ha i hi := by simp [ha i hi]

private lemma t10_finrank_coordSub {n : Type*} [Fintype n] [DecidableEq n]
    (P : n → Prop) [DecidablePred P] :
    Module.finrank ℝ (t10_coordSub P) = (Finset.univ.filter P).card := by
  let e : (t10_coordSub P) ≃ₗ[ℝ] ({ i : n // P i } → ℝ) :=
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

private lemma t10_unitary_mulVec_equiv {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    let U : Matrix n n ℝ := hS.eigenvectorUnitary
    (U * Uᵀ = 1) ∧ (Uᵀ * U = 1) := by
  intro U
  have h1 : (hS.eigenvectorUnitary : Matrix n n ℝ) * star (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have h2 : star (hS.eigenvectorUnitary : Matrix n n ℝ) * (hS.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_star_mul_self hS.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h1, h2⟩

private lemma t10_negInertia_pullback {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian)
    (L : Matrix n m ℝ) (R : Matrix m n ℝ) (hLR : L * R = 1)
    (T : Matrix m m ℝ) (hT : T.IsHermitian)
    (hquad : ∀ w : m → ℝ, w ⬝ᵥ T.mulVec w = (L.mulVec w) ⬝ᵥ S.mulVec (L.mulVec w)) :
    negInertia T hT = negInertia S hS := by
  classical
  set Us : Matrix n n ℝ := hS.eigenvectorUnitary.1
  obtain ⟨hUs1, hUs2⟩ := t10_unitary_mulVec_equiv S hS
  let eUs : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := Us.mulVec, map_add' := Matrix.mulVec_add Us,
      map_smul' := fun r x => by simp [Matrix.mulVec_smul],
      invFun := Usᵀ.mulVec,
      left_inv := fun x => by rw [Matrix.mulVec_mulVec, hUs2, Matrix.one_mulVec],
      right_inv := fun x => by rw [Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec] }
  set Ut : Matrix m m ℝ := hT.eigenvectorUnitary.1
  obtain ⟨hUt1, hUt2⟩ := t10_unitary_mulVec_equiv T hT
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
      (t10_coordSub (fun i => hT.eigenvalues i < 0)).map eUt.toLinearMap
    let WnnS : Submodule ℝ (n → ℝ) :=
      (t10_coordSub (fun i => ¬ hS.eigenvalues i < 0)).map eUs.toLinearMap
    let Wpull : Submodule ℝ (m → ℝ) := WnnS.comap L.mulVecLin
    have hfinV : Module.finrank ℝ VnegT = negInertia T hT := by
      rw [LinearEquiv.finrank_map_eq eUt, t10_finrank_coordSub]; rfl
    have hfinWnnS : Module.finrank ℝ WnnS = Fintype.card n - negInertia S hS := by
      rw [LinearEquiv.finrank_map_eq eUs, t10_finrank_coordSub]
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
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x =>
              ⟨⟨x.1, by change L.mulVecLin x.1 ∈ WnnS; rw [LinearMap.mem_ker.mp x.2]; exact WnnS.zero_mem⟩,
               Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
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
        rw [t10_quadForm_spectral T hT (eUt c)]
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
        rw [hLw, t10_quadForm_spectral S hS (eUs d)]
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
      (t10_coordSub (fun i => hS.eigenvalues i < 0)).map eUs.toLinearMap
    let Vpush : Submodule ℝ (m → ℝ) := VnegS.map R.mulVecLin
    let WnnT : Submodule ℝ (m → ℝ) :=
      (t10_coordSub (fun i => ¬ hT.eigenvalues i < 0)).map eUt.toLinearMap
    have hfinVpush : Module.finrank ℝ Vpush = negInertia S hS := by
      have hlin_eq : Module.finrank ℝ Vpush = Module.finrank ℝ VnegS := by
        let eV : VnegS ≃ₗ[ℝ] Vpush :=
          LinearEquiv.ofBijective
            (R.mulVecLin.restrict (p := VnegS) (q := Vpush) (fun x hx => ⟨x, hx, rfl⟩))
            ⟨fun a b h => Subtype.ext (hR_inj (congrArg Subtype.val h)),
             fun ⟨y, ⟨x, hx, hy⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
        exact (LinearEquiv.finrank_eq eV).symm
      rw [hlin_eq, LinearEquiv.finrank_map_eq eUs, t10_finrank_coordSub]; rfl
    have hfinWnnT : Module.finrank ℝ WnnT = Fintype.card m - negInertia T hT := by
      rw [LinearEquiv.finrank_map_eq eUt, t10_finrank_coordSub]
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
        rw [hLR_c, t10_quadForm_spectral S hS (eUs c)]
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
        rw [hRw, t10_quadForm_spectral T hT (eUt d)]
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

private lemma t10_sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  unfold dotProduct; exact Fintype.sum_sum_type _

private lemma t10_quadForm_symPart {n : Type*} [Fintype n] (G : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (symPart G).mulVec v = v ⬝ᵥ G.mulVec v := by
  unfold symPart
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
  have htr : v ⬝ᵥ Gᵀ.mulVec v = v ⬝ᵥ G.mulVec v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [htr, smul_eq_mul]
  ring

theorem t10_unit_cube_avi_lifting_and_clamping_fixp
    {m d N : Type*} [Fintype m] [Fintype d] [Fintype N] [DecidableEq m] [DecidableEq d] :
    (∀ (A : Matrix m d ℝ) (b : m → ℝ) (G : Matrix d d ℝ) (q : d → ℝ) (BX BΛ : ℝ),
      0 < BX → 0 ≤ BΛ →
      let P := polyhedron A b
      let X := boxSet (fun _ : d => -BX) (fun _ : d => BX)
      P ⊆ X →
      (∀ x ∈ X, ∃ yStar ∈ P, ∃ lamStar : m → ℝ,
        (∀ j, 0 ≤ lamStar j) ∧
        Aᵀ.mulVec lamStar = -(G.mulVec x + q) ∧
        lamStar ⬝ᵥ (b - A.mulVec yStar) = 0 ∧
        (∀ j, lamStar j ≤ BΛ)) →
      let Mpen : ℝ := 2 * BΛ + 1
      let Bbox := boxSet (Sum.elim (fun _ : d => -BX) (fun _ : m => (0 : ℝ)))
        (Sum.elim (fun _ : d => BX) (fun _ : m => Mpen))
      let Gtilde : Matrix (Sum d m) (Sum d m) ℝ := Matrix.fromBlocks G Aᵀ (-A) 0
      let qtilde : Sum d m → ℝ := Sum.elim q b
      ∀ z : Sum d m → ℝ, SolvesAVI Bbox Gtilde qtilde z → SolvesAVI P G q (z ∘ Sum.inl)) ∧
    (∀ (A : Matrix m d ℝ) (b : m → ℝ) (G : Matrix d d ℝ) (q : d → ℝ)
      (L U : Sum d m → ℝ),
      (∀ i, L i < U i) →
      let Gtilde : Matrix (Sum d m) (Sum d m) ℝ := Matrix.fromBlocks G Aᵀ (-A) 0
      let qtilde : Sum d m → ℝ := Sum.elim q b
      let D : Sum d m → ℝ := fun i => U i - L i
      let Ghat := Matrix.diagonal D * Gtilde * Matrix.diagonal D
      let qhat := (Matrix.diagonal D).mulVec (Gtilde.mulVec L + qtilde)
      (∀ w : Sum d m → ℝ,
        SolvesAVI (unitCube (Sum d m)) Ghat qhat w ↔
        SolvesAVI (boxSet L U) Gtilde qtilde (fun i => L i + D i * w i)) ∧
      symNegInertia Ghat = symNegInertia G ∧
      (matrixSupport (Ghat + Ghatᵀ)).card = (matrixSupport (G + Gᵀ)).card ∧
      ((∀ i, (G + Gᵀ) i i = 0) → ∀ k, (Ghat + Ghatᵀ) k k = 0)) ∧
    (∀ (Ghat : Matrix N N ℝ) (qhat w : N → ℝ),
      SolvesAVI (unitCube N) Ghat qhat w ↔ w = clamp01 (w - (Ghat.mulVec w + qhat))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A b G q BX BΛ hBX hBΛ
    dsimp only
    set P := polyhedron A b
    set X := boxSet (fun _ : d => -BX) (fun _ : d => BX)
    intro hPX hdual
    set Mpen : ℝ := 2 * BΛ + 1
    set Bbox := boxSet (Sum.elim (fun _ : d => -BX) (fun _ : m => (0 : ℝ)))
      (Sum.elim (fun _ : d => BX) (fun _ : m => Mpen))
    set Gtilde : Matrix (Sum d m) (Sum d m) ℝ := Matrix.fromBlocks G Aᵀ (-A) 0
    set qtilde : Sum d m → ℝ := Sum.elim q b
    intro z havi
    set x : d → ℝ := z ∘ Sum.inl
    set lam : m → ℝ := z ∘ Sum.inr
    have hxX : x ∈ X := fun i => havi.1 (Sum.inl i)
    have hlam_box : ∀ j, 0 ≤ lam j ∧ lam j ≤ Mpen := fun j => havi.1 (Sum.inr j)
    have hGtilde_z : Gtilde.mulVec z + qtilde =
        Sum.elim (G.mulVec x + q + Aᵀ.mulVec lam) (b - A.mulVec x) := by
      have hz_eq : z = Sum.elim x lam := by funext s; cases s <;> rfl
      rw [hz_eq]
      dsimp only [Gtilde, qtilde]
      rw [Matrix.fromBlocks_mulVec]
      funext s; cases s with
      | inl i => simp [Pi.add_apply]; ring
      | inr j => simp [Pi.add_apply, Matrix.neg_mulVec]; ring
    have hlam_block : ∀ lam' : m → ℝ, (∀ j, 0 ≤ lam' j ∧ lam' j ≤ Mpen) →
        0 ≤ (b - A.mulVec x) ⬝ᵥ (lam' - lam) := by
      intro lam' hlam'
      have hy_mem : Sum.elim x lam' ∈ Bbox := by
        intro s; cases s with
        | inl i => exact hxX i
        | inr j => exact hlam' j
      have hdot := havi.2 (Sum.elim x lam') hy_mem
      rw [hGtilde_z] at hdot
      have hsub : Sum.elim x lam' - z = Sum.elim (0 : d → ℝ) (lam' - lam) := by
        funext s; cases s with
        | inl i => simp [x]
        | inr j => simp [lam]
      rw [hsub, t10_sum_elim_dotProduct] at hdot
      simpa using hdot
    have hx_block : ∀ x' ∈ X, 0 ≤ (G.mulVec x + q + Aᵀ.mulVec lam) ⬝ᵥ (x' - x) := by
      intro x' hx'
      have hy_mem : Sum.elim x' lam ∈ Bbox := by
        intro s; cases s with
        | inl i => exact hx' i
        | inr j => exact hlam_box j
      have hdot := havi.2 (Sum.elim x' lam) hy_mem
      rw [hGtilde_z] at hdot
      have hsub : Sum.elim x' lam - z = Sum.elim (x' - x) (0 : m → ℝ) := by
        funext s; cases s with
        | inl i => simp [x]
        | inr j => simp [lam]
      rw [hsub, t10_sum_elim_dotProduct] at hdot
      simpa using hdot
    have hlam_comp : lam ⬝ᵥ (A.mulVec x - b) =
        Mpen * ∑ j : m, max 0 ((A.mulVec x - b) j) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hMpen_pos : 0 < Mpen := by dsimp only [Mpen]; linarith only [hBΛ]
      rcases lt_trichotomy ((A.mulVec x - b) j) 0 with hlt | heq | hgt
      · have h0 : lam j = 0 := by
          have hdot := hlam_block (Function.update lam j 0) (fun k => by
            by_cases hk : k = j
            · subst hk; simp [le_of_lt hMpen_pos]
            · simp [hk, hlam_box k])
          have hs : (b - A.mulVec x) ⬝ᵥ (Function.update lam j 0 - lam) =
              -((b j - (A.mulVec x) j) * lam j) := by
            unfold dotProduct
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hs] at hdot
          simp only [Pi.sub_apply] at hlt
          nlinarith only [hdot, hlt, (hlam_box j).1]
        rw [h0, max_eq_left (le_of_lt hlt)]
        ring
      · rw [heq, max_self]; ring
      · have hM : lam j = Mpen := by
          have hdot := hlam_block (Function.update lam j Mpen) (fun k => by
            by_cases hk : k = j
            · subst hk; simp [le_of_lt hMpen_pos]
            · simp [hk, hlam_box k])
          have hs : (b - A.mulVec x) ⬝ᵥ (Function.update lam j Mpen - lam) =
              (b j - (A.mulVec x) j) * (Mpen - lam j) := by
            unfold dotProduct
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hs] at hdot
          simp only [Pi.sub_apply] at hgt
          nlinarith only [hdot, hgt, (hlam_box j).2]
        rw [hM, max_eq_right (le_of_lt hgt)]
    rcases hdual x hxX with ⟨yStar, hyStarP, lamStar, hls0, hlsEq, hlsComp, hlsLe⟩
    have hlow : Mpen * ∑ j : m, max 0 ((A.mulVec x - b) j) ≤
        (G.mulVec x + q) ⬝ᵥ (yStar - x) := by
      have h1 := hx_block yStar (hPX hyStarP)
      rw [add_dotProduct] at h1
      have h2 : (Aᵀ.mulVec lam) ⬝ᵥ (yStar - x) =
          -(lam ⬝ᵥ (b - A.mulVec yStar)) - lam ⬝ᵥ (A.mulVec x - b) := by
        have htr : (Aᵀ.mulVec lam) ⬝ᵥ (yStar - x) = lam ⬝ᵥ A.mulVec (yStar - x) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [htr, Matrix.mulVec_sub]
        have hlin : A.mulVec yStar - A.mulVec x = -(b - A.mulVec yStar) - (A.mulVec x - b) := by
          funext j; simp
        rw [hlin, dotProduct_sub, dotProduct_neg]
      have h3 : 0 ≤ lam ⬝ᵥ (b - A.mulVec yStar) := by
        unfold dotProduct
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (hlam_box j).1 (sub_nonneg.mpr (hyStarP j))
      linarith only [h1, h2, h3, hlam_comp]
    have hhigh : (G.mulVec x + q) ⬝ᵥ (yStar - x) ≤
        BΛ * ∑ j : m, max 0 ((A.mulVec x - b) j) := by
      have h1 : (G.mulVec x + q) ⬝ᵥ (yStar - x) = -(Aᵀ.mulVec lamStar) ⬝ᵥ (yStar - x) := by
        rw [hlsEq, neg_neg]
      have h2 : -(Aᵀ.mulVec lamStar) ⬝ᵥ (yStar - x) = lamStar ⬝ᵥ (A.mulVec x - b) := by
        rw [neg_dotProduct]
        have htr : (Aᵀ.mulVec lamStar) ⬝ᵥ (yStar - x) = lamStar ⬝ᵥ A.mulVec (yStar - x) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        rw [htr, Matrix.mulVec_sub]
        have hlin : A.mulVec yStar - A.mulVec x = -(b - A.mulVec yStar) - (A.mulVec x - b) := by
          funext j; simp
        rw [hlin, dotProduct_sub, dotProduct_neg, hlsComp]
        ring
      rw [h1, h2, Finset.mul_sum]
      unfold dotProduct
      refine Finset.sum_le_sum fun j _ => ?_
      have hle1 : (A.mulVec x - b) j ≤ max 0 ((A.mulVec x - b) j) := le_max_right _ _
      calc lamStar j * (A.mulVec x - b) j
          ≤ lamStar j * max 0 ((A.mulVec x - b) j) := mul_le_mul_of_nonneg_left hle1 (hls0 j)
        _ ≤ BΛ * max 0 ((A.mulVec x - b) j) :=
            mul_le_mul_of_nonneg_right (hlsLe j) (le_max_left _ _)
    have hsum_zero : ∑ j : m, max 0 ((A.mulVec x - b) j) = 0 := by
      have hnn : 0 ≤ ∑ j : m, max 0 ((A.mulVec x - b) j) :=
        Finset.sum_nonneg fun j _ => le_max_left _ _
      have hdiff : Mpen - BΛ = BΛ + 1 := by dsimp only [Mpen]; ring
      nlinarith only [hlow, hhigh, hnn, hdiff, hBΛ]
    have hxP : x ∈ P := by
      intro j
      have h0 : max 0 ((A.mulVec x - b) j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => le_max_left 0 _)).mp hsum_zero j (Finset.mem_univ j)
      have hle0 : (A.mulVec x - b) j ≤ 0 := h0 ▸ le_max_right 0 _
      simp only [Pi.sub_apply] at hle0
      linarith only [hle0]
    have hlam_eq0 : lam ⬝ᵥ (A.mulVec x - b) = 0 := by
      rw [hlam_comp, hsum_zero, mul_zero]
    refine ⟨hxP, fun y hyP => ?_⟩
    have h1 := hx_block y (hPX hyP)
    rw [add_dotProduct] at h1
    have htr : (Aᵀ.mulVec lam) ⬝ᵥ (y - x) = lam ⬝ᵥ A.mulVec (y - x) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h2 : lam ⬝ᵥ A.mulVec (y - x) = -(lam ⬝ᵥ (b - A.mulVec y)) - lam ⬝ᵥ (A.mulVec x - b) := by
      rw [Matrix.mulVec_sub]
      have hlin : A.mulVec y - A.mulVec x = -(b - A.mulVec y) - (A.mulVec x - b) := by
        funext j; simp
      rw [hlin, dotProduct_sub, dotProduct_neg]
    have h3 : 0 ≤ lam ⬝ᵥ (b - A.mulVec y) := by
      unfold dotProduct
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hlam_box j).1 (sub_nonneg.mpr (hyP j))
    linarith only [h1, htr, h2, h3, hlam_eq0]
  · intro A b G q L U hLU
    dsimp only
    set Gtilde : Matrix (Sum d m) (Sum d m) ℝ := Matrix.fromBlocks G Aᵀ (-A) 0
    set qtilde : Sum d m → ℝ := Sum.elim q b
    set D : Sum d m → ℝ := fun i => U i - L i
    set Ghat := Matrix.diagonal D * Gtilde * Matrix.diagonal D
    set qhat := (Matrix.diagonal D).mulVec (Gtilde.mulVec L + qtilde)
    have hD_pos : ∀ i, 0 < D i := fun i => sub_pos.mpr (hLU i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      constructor
      · intro havi
        refine ⟨fun i => ?_, fun y hy => ?_⟩
        · have hw := havi.1 i
          have hDi := hD_pos i
          constructor <;> nlinarith only [hw.1, hw.2, hDi]
        · let w' : Sum d m → ℝ := fun i => (y i - L i) / D i
          have hw' : w' ∈ unitCube (Sum d m) := by
            intro i
            have hDi := hD_pos i
            have hyi := hy i
            constructor
            · exact div_nonneg (by linarith only [hyi.1]) (le_of_lt hDi)
            · exact (div_le_one hDi).mpr (by linarith only [hyi.2])
          have hdot := havi.2 w' hw'
          have hEq : (Ghat.mulVec w + qhat) ⬝ᵥ (w' - w) =
              (Gtilde.mulVec (fun i => L i + D i * w i) + qtilde) ⬝ᵥ
                (y - fun i => L i + D i * w i) := by
            have h1 : Ghat.mulVec w + qhat =
                (Matrix.diagonal D).mulVec (Gtilde.mulVec (fun i => L i + D i * w i) + qtilde) := by
              dsimp only [Ghat, qhat]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
              congr 1
              have hLw : (fun i => L i + D i * w i) = L + (Matrix.diagonal D).mulVec w := by
                funext i; simp [Matrix.mulVec_diagonal]
              rw [hLw, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
              funext i; simp; ring
            rw [h1]
            unfold dotProduct
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mulVec_diagonal]
            simp only [Pi.sub_apply, w']
            field_simp [ne_of_gt (hD_pos i)]
            ring
          linarith only [hdot, hEq]
      · intro havi
        refine ⟨fun i => ?_, fun w' hw' => ?_⟩
        · have hz := havi.1 i
          have hDi := hD_pos i
          constructor <;> nlinarith only [hz.1, hz.2, hDi]
        · let y : Sum d m → ℝ := fun i => L i + D i * w' i
          have hy : y ∈ boxSet L U := by
            intro i
            have hDi := hD_pos i
            have hwi := hw' i
            constructor <;> nlinarith only [hwi.1, hwi.2, hDi]
          have hdot := havi.2 y hy
          have hEq : (Ghat.mulVec w + qhat) ⬝ᵥ (w' - w) =
              (Gtilde.mulVec (fun i => L i + D i * w i) + qtilde) ⬝ᵥ
                (y - fun i => L i + D i * w i) := by
            have h1 : Ghat.mulVec w + qhat =
                (Matrix.diagonal D).mulVec (Gtilde.mulVec (fun i => L i + D i * w i) + qtilde) := by
              dsimp only [Ghat, qhat]
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
              congr 1
              have hLw : (fun i => L i + D i * w i) = L + (Matrix.diagonal D).mulVec w := by
                funext i; simp [Matrix.mulVec_diagonal]
              rw [hLw, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
              funext i; simp; ring
            rw [h1]
            unfold dotProduct
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mulVec_diagonal]
            simp only [Pi.sub_apply, y]
            ring
          linarith only [hdot, hEq]
    · let Lmat : Matrix d (Sum d m) ℝ := Matrix.of fun i s =>
        match s with
        | Sum.inl k => if i = k then D (Sum.inl i) else 0
        | Sum.inr _ => 0
      let Rmat : Matrix (Sum d m) d ℝ := Matrix.of fun s j =>
        match s with
        | Sum.inl k => if k = j then (D (Sum.inl j))⁻¹ else 0
        | Sum.inr _ => 0
      have hLR : Lmat * Rmat = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Lmat, Rmat, Matrix.of_apply, Matrix.one_apply, Fintype.sum_sum_type,
          mul_zero, Finset.sum_const_zero, add_zero]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · simp [mul_inv_cancel₀ (ne_of_gt (hD_pos (Sum.inl i)))]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_zero]
          · simp [hij]
          · intro k _
            by_cases hik : i = k
            · subst hik; simp [hij]
            · simp [hik]
      have hquad : ∀ w : Sum d m → ℝ,
          w ⬝ᵥ (symPart Ghat).mulVec w =
            (Lmat.mulVec w) ⬝ᵥ (symPart G).mulVec (Lmat.mulVec w) := by
        intro w
        rw [t10_quadForm_symPart Ghat w, t10_quadForm_symPart G (Lmat.mulVec w)]
        have hLw : Lmat.mulVec w = fun i => D (Sum.inl i) * w (Sum.inl i) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply, Fintype.sum_sum_type,
            zero_mul, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        set Dw : Sum d m → ℝ := (Matrix.diagonal D).mulVec w
        have hGhat_w : w ⬝ᵥ Ghat.mulVec w = Dw ⬝ᵥ Gtilde.mulVec Dw := by
          dsimp only [Ghat, Dw]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.diagonal_transpose]
        rw [hGhat_w, hLw]
        have hDw_eq : Dw = Sum.elim (fun i => D (Sum.inl i) * w (Sum.inl i))
            (fun j => D (Sum.inr j) * w (Sum.inr j)) := by
          funext s; cases s <;> simp [Dw, Matrix.mulVec_diagonal]
        rw [hDw_eq]
        dsimp only [Gtilde]
        rw [Matrix.fromBlocks_mulVec, t10_sum_elim_dotProduct]
        set u : d → ℝ := fun i => D (Sum.inl i) * w (Sum.inl i)
        set v : m → ℝ := fun j => D (Sum.inr j) * w (Sum.inr j)
        have hskew : u ⬝ᵥ Aᵀ.mulVec v + v ⬝ᵥ (-A).mulVec u = 0 := by
          rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec,
            Matrix.vecMul_transpose, dotProduct_comm (A.mulVec u) v]
          ring
        rw [Matrix.zero_mulVec, add_zero, dotProduct_add]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        linarith only [hskew]
      exact t10_negInertia_pullback (symPart G) (symPart_isHermitian G) Lmat Rmat hLR
        (symPart Ghat) (symPart_isHermitian Ghat) hquad
    · have hsum_entry : ∀ s t : Sum d m,
          (Ghat + Ghatᵀ) s t =
            match s, t with
            | Sum.inl i, Sum.inl j => D (Sum.inl i) * D (Sum.inl j) * (G + Gᵀ) i j
            | _, _ => 0 := by
        intro s t
        have hGt : (Ghat + Ghatᵀ) s t = D s * D t * (Gtilde + Gtildeᵀ) s t := by
          dsimp only [Ghat]
          simp only [Matrix.add_apply, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
          ring
        rw [hGt]
        cases s <;> cases t <;> simp [Gtilde]
      classical
      symm
      refine Finset.card_bij (fun (p : d × d) _ => (Sum.inl p.1, Sum.inl p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hsum_entry (Sum.inl p.1) (Sum.inl p.2)]
        exact mul_ne_zero (mul_ne_zero (ne_of_gt (hD_pos _)) (ne_of_gt (hD_pos _))) hp
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq, Sum.inl.injEq] at heq
        exact Prod.ext heq.1 heq.2
      · rintro ⟨s, t⟩ hst
        simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hst
        cases s with
        | inr _ => rw [hsum_entry] at hst; exact absurd rfl hst
        | inl i =>
          cases t with
          | inr _ => rw [hsum_entry] at hst; exact absurd rfl hst
          | inl j =>
            rw [hsum_entry] at hst
            refine ⟨(i, j), ?_, rfl⟩
            simp only [matrixSupport, Finset.mem_filter, Finset.mem_univ, true_and]
            intro h0; apply hst; simp [h0]
    · intro hdiag k
      have hGt : (Ghat + Ghatᵀ) k k = D k * D k * (Gtilde + Gtildeᵀ) k k := by
        dsimp only [Ghat]
        simp only [Matrix.add_apply, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
        ring
      rw [hGt]
      cases k with
      | inl i =>
        have h : (Gtilde + Gtildeᵀ) (Sum.inl i) (Sum.inl i) = (G + Gᵀ) i i := by simp [Gtilde]
        rw [h, hdiag i, mul_zero]
      | inr j =>
        have h : (Gtilde + Gtildeᵀ) (Sum.inr j) (Sum.inr j) = 0 := by simp [Gtilde]
        rw [h, mul_zero]
  · intro Ghat qhat w
    classical
    set g : N → ℝ := Ghat.mulVec w + qhat
    constructor
    · intro havi
      funext i
      unfold clamp01
      have hwi := havi.1 i
      by_cases h0 : w i = 0
      · have hgi : 0 ≤ g i := by
          have hdot := havi.2 (Function.update w i 1) (fun j => by
            by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj]; exact havi.1 j)
          have hs : g ⬝ᵥ (Function.update w i 1 - w) = g i * (1 - w i) := by
            unfold dotProduct
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Function.update_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hs, h0] at hdot
          linarith only [hdot]
        simp only [Pi.sub_apply]
        rw [h0, show (0 : ℝ) - g i = -g i by ring, min_eq_right (by linarith only [hgi]),
          max_eq_left (by linarith only [hgi])]
      · by_cases h1 : w i = 1
        · have hgi : g i ≤ 0 := by
            have hdot := havi.2 (Function.update w i 0) (fun j => by
              by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact havi.1 j)
            have hs : g ⬝ᵥ (Function.update w i 0 - w) = g i * (0 - w i) := by
              unfold dotProduct
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Function.update_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hs, h1] at hdot
            linarith only [hdot]
          simp only [Pi.sub_apply]
          rw [h1, min_eq_left (by linarith only [hgi]), max_eq_right (by norm_num)]
        · have hgi_ge : 0 ≤ g i := by
            have hdot := havi.2 (Function.update w i 1) (fun j => by
              by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact havi.1 j)
            have hs : g ⬝ᵥ (Function.update w i 1 - w) = g i * (1 - w i) := by
              unfold dotProduct
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Function.update_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hs] at hdot
            have hlt1 : 0 < 1 - w i := sub_pos.mpr (lt_of_le_of_ne hwi.2 h1)
            exact nonneg_of_mul_nonneg_left hdot hlt1
          have hgi_le : g i ≤ 0 := by
            have hdot := havi.2 (Function.update w i 0) (fun j => by
              by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact havi.1 j)
            have hs : g ⬝ᵥ (Function.update w i 0 - w) = -(g i * w i) := by
              unfold dotProduct
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [Function.update_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hs] at hdot
            have hgt0 : 0 < w i := lt_of_le_of_ne hwi.1 (Ne.symm h0)
            nlinarith only [hdot, hgt0]
          have hgi0 : g i = 0 := le_antisymm hgi_le hgi_ge
          simp only [Pi.sub_apply, hgi0, sub_zero]
          rw [min_eq_right hwi.2, max_eq_right hwi.1]
    · intro hfix
      have hw_cube : w ∈ unitCube N := by
        intro i
        have hi := congrFun hfix i
        unfold clamp01 at hi
        rw [hi]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      refine ⟨hw_cube, fun y hy => ?_⟩
      unfold dotProduct
      refine Finset.sum_nonneg fun i _ => ?_
      have hi := congrFun hfix i
      unfold clamp01 at hi
      simp only [Pi.sub_apply] at hi ⊢
      by_cases hle0 : w i - g i ≤ 0
      · have hw0 : w i = 0 := by
          rw [hi, min_eq_right (by linarith only [hle0]), max_eq_left hle0]
        have hgi : 0 ≤ g i := by linarith only [hle0, hw0]
        rw [hw0, sub_zero]
        exact mul_nonneg hgi (hy i).1
      · by_cases hge1 : 1 ≤ w i - g i
        · have hw1 : w i = 1 := by
            rw [hi, min_eq_left hge1, max_eq_right (by norm_num)]
          have hgi : g i ≤ 0 := by linarith only [hge1, hw1]
          rw [hw1]
          exact mul_nonneg_of_nonpos_of_nonpos hgi (by linarith only [(hy i).2])
        · have hgi0 : g i = 0 := by
            have hlt1 : w i - g i < 1 := not_le.mp hge1
            have hgt0 : 0 < w i - g i := not_le.mp hle0
            rw [min_eq_right (le_of_lt hlt1), max_eq_right (le_of_lt hgt0)] at hi
            linarith only [hi]
          change 0 ≤ g i * (y i - w i)
          rw [hgi0, zero_mul]

end StronglyPolyVI
