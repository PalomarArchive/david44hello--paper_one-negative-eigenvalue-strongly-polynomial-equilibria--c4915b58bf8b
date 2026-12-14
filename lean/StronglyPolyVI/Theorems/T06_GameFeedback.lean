-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StronglyPolyVI.Core.Basic
import StronglyPolyVI.Theorems.T01_InertiaOne
import Mathlib.Tactic

/-!
# Proof of Target 6: Game-Theoretic and Scalar-Feedback Reductions (Theorem 1.4 / Corollaries 7.1–7.3)
-/

namespace StronglyPolyVI

open scoped Matrix BigOperators

private lemma negInertia_neg_eq_posInertia {k : Type*} [Fintype k] [DecidableEq k]
    (S : Matrix k k ℝ) (hS : S.IsHermitian) (hneg : (-S).IsHermitian) :
    negInertia (-S) hneg = posInertia S hS := by
  classical
  have hchar_neg : (-S).charpoly = ∏ i : k, (Polynomial.X - Polynomial.C (-hS.eigenvalues i)) := by
    have hspec : S = (hS.eigenvectorUnitary : Matrix k k ℝ) *
        Matrix.diagonal hS.eigenvalues * (star (hS.eigenvectorUnitary : Matrix k k ℝ)) := by
      simpa [Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
    have hneg_spec : -S = (hS.eigenvectorUnitary : Matrix k k ℝ) *
        Matrix.diagonal (fun i => -hS.eigenvalues i) *
        (star (hS.eigenvectorUnitary : Matrix k k ℝ)) := by
      have hdiag : Matrix.diagonal (fun i => -hS.eigenvalues i) =
          -Matrix.diagonal hS.eigenvalues := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_neg, Matrix.neg_mul, ← hspec]
    have hunit : IsUnit (hS.eigenvectorUnitary : Matrix k k ℝ) := Unitary.isUnit_coe
    have hinv : (hS.eigenvectorUnitary : Matrix k k ℝ)⁻¹ =
        star (hS.eigenvectorUnitary : Matrix k k ℝ) := by
      have hmul : (hS.eigenvectorUnitary : Matrix k k ℝ) *
          star (hS.eigenvectorUnitary : Matrix k k ℝ) = 1 :=
        Unitary.coe_mul_star_self hS.eigenvectorUnitary
      exact Matrix.inv_eq_right_inv hmul
    rw [hneg_spec, ← hinv, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mul, Matrix.charpoly_diagonal]
  have hroots : Multiset.map hneg.eigenvalues Finset.univ.val =
      Multiset.map (fun i : k => -hS.eigenvalues i) Finset.univ.val := by
    have hr1 : (-S).charpoly.roots = Multiset.map hneg.eigenvalues Finset.univ.val :=
      hneg.roots_charpoly_eq_eigenvalues
    have hr2 : (∏ i : k, (Polynomial.X - Polynomial.C (-hS.eigenvalues i))).roots =
        Multiset.map (fun i : k => -hS.eigenvalues i) Finset.univ.val := by
      rw [Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    rw [← hr1, hchar_neg, hr2]
  have hfilt := congr_arg (fun s : Multiset ℝ => (s.filter (· < 0)).card) hroots
  simp only [Multiset.filter_map, Multiset.card_map] at hfilt
  have hl : (Multiset.filter (fun i : k => hneg.eigenvalues i < 0) Finset.univ.val).card =
      negInertia (-S) hneg := by
    simp [negInertia, Finset.filter, Finset.card]
  have hr : (Multiset.filter (fun i : k => -hS.eigenvalues i < 0) Finset.univ.val).card =
      posInertia S hS := by
    simp [posInertia, Finset.filter, Finset.card]
  rw [← hl, ← hr]
  exact hfilt

private lemma symPart_neg_eq {k : Type*} (A : Matrix k k ℝ) :
    symPart (-A) = -symPart A := by
  ext i j
  simp [symPart]
  ring

private lemma elim_dotProduct_elim {m n : Type*} [Fintype m] [Fintype n]
    (x₁ x₂ : m → ℝ) (y₁ y₂ : n → ℝ) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma quad_bilinear_rank_one {m n kx ky : Type*}
    [Fintype m] [Fintype n] [Fintype kx] [Fintype ky]
    (A B : Matrix m n ℝ) (RX : Matrix m kx ℝ) (RY : Matrix n ky ℝ)
    (uBar : kx → ℝ) (vBar : ky → ℝ)
    (hrank : RXᵀ * (A + B) * RY = Matrix.vecMulVec uBar vBar)
    (z : Sum kx ky → ℝ) :
    let G : Matrix (Sum m n) (Sum m n) ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
    let R : Matrix (Sum m n) (Sum kx ky) ℝ := Matrix.fromBlocks RX 0 0 RY
    z ⬝ᵥ (Rᵀ * G * R).mulVec z =
      -((z ∘ Sum.inl) ⬝ᵥ uBar) * (vBar ⬝ᵥ (z ∘ Sum.inr)) := by
  intro G R
  have hRGR : Rᵀ * G * R =
      Matrix.fromBlocks 0 (-(RXᵀ * A * RY)) (-(RYᵀ * Bᵀ * RX)) 0 := by
    simp only [R, G, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_zero]
  rw [hRGR]
  set x : kx → ℝ := z ∘ Sum.inl
  set y : ky → ℝ := z ∘ Sum.inr
  have hz : z = Sum.elim x y := by
    funext w; cases w <;> rfl
  rw [hz]
  have hmv : (Matrix.fromBlocks (0 : Matrix kx kx ℝ) (-(RXᵀ * A * RY))
      (-(RYᵀ * Bᵀ * RX)) (0 : Matrix ky ky ℝ)).mulVec (Sum.elim x y) =
      Sum.elim ((-(RXᵀ * A * RY)).mulVec y) ((-(RYᵀ * Bᵀ * RX)).mulVec x) := by
    rw [Matrix.fromBlocks_mulVec]
    simp
  rw [hmv, elim_dotProduct_elim]
  have hterm2 : y ⬝ᵥ (-(RYᵀ * Bᵀ * RX)).mulVec x = -(x ⬝ᵥ (RXᵀ * B * RY).mulVec y) := by
    have htr : (RXᵀ * B * RY)ᵀ = RYᵀ * Bᵀ * RX := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← htr, Matrix.neg_mulVec, dotProduct_neg]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hterm2, Matrix.neg_mulVec, dotProduct_neg]
  have hsum : -(x ⬝ᵥ (RXᵀ * A * RY).mulVec y) + -(x ⬝ᵥ (RXᵀ * B * RY).mulVec y) =
      -(x ⬝ᵥ (RXᵀ * (A + B) * RY).mulVec y) := by
    have hdist : RXᵀ * (A + B) * RY = RXᵀ * A * RY + RXᵀ * B * RY := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hdist, Matrix.add_mulVec, dotProduct_add]
    ring
  rw [hsum, hrank]
  have hvv : x ⬝ᵥ (Matrix.vecMulVec uBar vBar).mulVec y = (x ⬝ᵥ uBar) * (vBar ⬝ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hvv]
  ring

private lemma simplexTangentOption_mulVec_const {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℝ) :
    (simplexTangentOption m)ᵀ.mulVec (fun _ : Option m => c) = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, simplexTangentOption, Matrix.transpose_apply,
    Fintype.sum_option]

private lemma bilinear_rank_one_negInertia
    {m' n' kx' ky' : Type*} [Fintype m'] [Fintype n'] [Fintype kx'] [Fintype ky']
    [DecidableEq m'] [DecidableEq n'] [DecidableEq kx'] [DecidableEq ky']
    (A B : Matrix m' n' ℝ) (RX : Matrix m' kx' ℝ) (RY : Matrix n' ky' ℝ)
    (uBar : kx' → ℝ) (vBar : ky' → ℝ)
    (hrank : RXᵀ * (A + B) * RY = Matrix.vecMulVec uBar vBar) :
    let G : Matrix (Sum m' n') (Sum m' n') ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
    let R : Matrix (Sum m' n') (Sum kx' ky') ℝ := Matrix.fromBlocks RX 0 0 RY
    symNegInertia (Rᵀ * G * R) ≤ 1 := by
  dsimp only
  set G : Matrix (Sum m' n') (Sum m' n') ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
  set R : Matrix (Sum m' n') (Sum kx' ky') ℝ := Matrix.fromBlocks RX 0 0 RY
  rw [(t01_inertia_one_characterization (Rᵀ * G * R)).2.2]
  refine ⟨Sum.elim uBar vBar, fun z hz => ?_⟩
  rw [quad_bilinear_rank_one A B RX RY uBar vBar hrank z]
  have hsum0 : uBar ⬝ᵥ (z ∘ Sum.inl) + vBar ⬝ᵥ (z ∘ Sum.inr) = 0 := by
    have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      funext w; cases w <;> rfl
    rw [hz', elim_dotProduct_elim] at hz
    exact hz
  have hcomm : (z ∘ Sum.inl) ⬝ᵥ uBar = uBar ⬝ᵥ (z ∘ Sum.inl) := dotProduct_comm _ _
  have hneg : vBar ⬝ᵥ (z ∘ Sum.inr) = -(uBar ⬝ᵥ (z ∘ Sum.inl)) := by linarith
  rw [hcomm, hneg]
  nlinarith [sq_nonneg (uBar ⬝ᵥ (z ∘ Sum.inl))]

public theorem t06_game_and_feedback_reductions
    {m n kx ky : Type*} [Fintype m] [Fintype n] [Fintype kx] [Fintype ky]
    [DecidableEq m] [DecidableEq n] [DecidableEq kx] [DecidableEq ky] :
    (∀ (X : Set (m → ℝ)) (Y : Set (n → ℝ))
      (A B : Matrix m n ℝ) (c : m → ℝ) (d : n → ℝ) (x : m → ℝ) (y : n → ℝ),
      let G : Matrix (Sum m n) (Sum m n) ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
      let q : Sum m n → ℝ := Sum.elim (-c) (-d)
      IsBilinearNash X Y A B c d x y ↔
        SolvesAVI {z : Sum m n → ℝ | (z ∘ Sum.inl) ∈ X ∧ (z ∘ Sum.inr) ∈ Y}
          G q (Sum.elim x y)) ∧
    (∀ (A B : Matrix m n ℝ) (RX : Matrix m kx ℝ) (RY : Matrix n ky ℝ)
      (uBar : kx → ℝ) (vBar : ky → ℝ),
      RXᵀ * (A + B) * RY = Matrix.vecMulVec uBar vBar →
      let G : Matrix (Sum m n) (Sum m n) ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
      let R : Matrix (Sum m n) (Sum kx ky) ℝ := Matrix.fromBlocks RX 0 0 RY
      symNegInertia (Rᵀ * G * R) ≤ 1) ∧
    (∀ (A B : Matrix (Option m) (Option n) ℝ)
      (u α : Option m → ℝ) (v β : Option n → ℝ),
      A + B = Matrix.vecMulVec u v + Matrix.of (fun i j => α i + β j) →
      let G : Matrix (Sum (Option m) (Option n)) (Sum (Option m) (Option n)) ℝ :=
        Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
      let R : Matrix (Sum (Option m) (Option n)) (Sum m n) ℝ :=
        Matrix.fromBlocks (simplexTangentOption m) 0 0 (simplexTangentOption n)
      symNegInertia (Rᵀ * G * R) ≤ 1) ∧
    (∀ (C : Matrix m m ℝ) (x : m → ℝ),
      IsSymmetricNash C x ↔ SolvesAVI (stdSimplex m) (-C) 0 x) ∧
    (∀ (C : Matrix m m ℝ) (R : Matrix m kx ℝ),
      symNegInertia (Rᵀ * (-C) * R) = symPosInertia (Rᵀ * C * R)) ∧
    (∀ (C : Matrix m m ℝ) (x : m → ℝ) (ρ : ℝ),
      C.IsHermitian →
      (IsCertifiedLocalMin (stdSimplex m) (quadObj (-C) 0) x ρ ↔
        x ∈ stdSimplex m ∧ 0 < ρ ∧
        ∀ y ∈ stdSimplex m, (∀ i, |y i - x i| ≤ ρ) →
          y ⬝ᵥ C.mulVec y ≤ x ⬝ᵥ C.mulVec x)) ∧
    (∀ (M : Matrix m m ℝ) (R : Matrix m kx ℝ) (u w : m → ℝ),
      IsMonotone (Rᵀ * M * R) →
      symNegInertia (Rᵀ * (M + Matrix.vecMulVec u w) * R) ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Bilinear Nash ↔ AVI
    intro X Y A B c d x y
    dsimp only
    set G : Matrix (Sum m n) (Sum m n) ℝ := Matrix.fromBlocks 0 (-A) (-Bᵀ) 0
    set q : Sum m n → ℝ := Sum.elim (-c) (-d)
    have hGq : G.mulVec (Sum.elim x y) + q =
        Sum.elim (-(A.mulVec y) - c) (-(Bᵀ.mulVec x) - d) := by
      have hmv : G.mulVec (Sum.elim x y) = Sum.elim (-(A.mulVec y)) (-(Bᵀ.mulVec x)) := by
        simp [G, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]
      rw [hmv]
      funext w; cases w <;> simp [q, sub_eq_add_neg]
    have hdot_B : ∀ y' : n → ℝ, Bᵀ.mulVec x ⬝ᵥ y' = x ⬝ᵥ B.mulVec y' := by
      intro y'
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    constructor
    · rintro ⟨hx, hy, hbr1, hbr2⟩
      refine ⟨⟨hx, hy⟩, fun z ⟨hzx, hzy⟩ => ?_⟩
      have hsub : z - Sum.elim x y = Sum.elim ((z ∘ Sum.inl) - x) ((z ∘ Sum.inr) - y) := by
        funext w; cases w <;> rfl
      rw [hGq, hsub, elim_dotProduct_elim]
      have h1 : 0 ≤ (-(A.mulVec y) - c) ⬝ᵥ ((z ∘ Sum.inl) - x) := by
        have hle := hbr1 (z ∘ Sum.inl) hzx
        have hexp : (-(A.mulVec y) - c) ⬝ᵥ ((z ∘ Sum.inl) - x) =
            (x ⬝ᵥ A.mulVec y + c ⬝ᵥ x) - ((z ∘ Sum.inl) ⬝ᵥ A.mulVec y + c ⬝ᵥ (z ∘ Sum.inl)) := by
          simp only [sub_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_comm (A.mulVec y)]
          ring
        linarith
      have h2 : 0 ≤ (-(Bᵀ.mulVec x) - d) ⬝ᵥ ((z ∘ Sum.inr) - y) := by
        have hle := hbr2 (z ∘ Sum.inr) hzy
        have hexp : (-(Bᵀ.mulVec x) - d) ⬝ᵥ ((z ∘ Sum.inr) - y) =
            (x ⬝ᵥ B.mulVec y + d ⬝ᵥ y) - (x ⬝ᵥ B.mulVec (z ∘ Sum.inr) + d ⬝ᵥ (z ∘ Sum.inr)) := by
          simp only [sub_dotProduct, dotProduct_sub, neg_dotProduct, hdot_B]
          ring
        linarith
      linarith
    · rintro ⟨⟨hx, hy⟩, havi⟩
      refine ⟨hx, hy, fun x' hx' => ?_, fun y' hy' => ?_⟩
      · have h := havi (Sum.elim x' y) ⟨hx', hy⟩
        have hsub : Sum.elim x' y - Sum.elim x y = Sum.elim (x' - x) (0 : n → ℝ) := by
          funext w; cases w <;> simp
        rw [hGq, hsub, elim_dotProduct_elim, dotProduct_zero, add_zero] at h
        have hexp : (-(A.mulVec y) - c) ⬝ᵥ (x' - x) =
            (x ⬝ᵥ A.mulVec y + c ⬝ᵥ x) - (x' ⬝ᵥ A.mulVec y + c ⬝ᵥ x') := by
          simp only [sub_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_comm (A.mulVec y)]
          ring
        linarith
      · have h := havi (Sum.elim x y') ⟨hx, hy'⟩
        have hsub : Sum.elim x y' - Sum.elim x y = Sum.elim (0 : m → ℝ) (y' - y) := by
          funext w; cases w <;> simp
        rw [hGq, hsub, elim_dotProduct_elim, dotProduct_zero, zero_add] at h
        have hexp : (-(Bᵀ.mulVec x) - d) ⬝ᵥ (y' - y) =
            (x ⬝ᵥ B.mulVec y + d ⬝ᵥ y) - (x ⬝ᵥ B.mulVec y' + d ⬝ᵥ y') := by
          simp only [sub_dotProduct, dotProduct_sub, neg_dotProduct, hdot_B]
          ring
        linarith
  · -- Part 2: Rank-one bilinear game `ν₋ ≤ 1`
    intro A B RX RY uBar vBar hrank
    exact bilinear_rank_one_negInertia A B RX RY uBar vBar hrank
  · -- Part 3: Rank-one bimatrix game modulo nonstrategic shifts
    intro A B u α v β hAB
    dsimp only
    let RX := simplexTangentOption m
    let RY := simplexTangentOption n
    have hrank : RXᵀ * (A + B) * RY =
        Matrix.vecMulVec (RXᵀ.mulVec u) (RYᵀ.mulVec v) := by
      rw [hAB, Matrix.mul_add, Matrix.add_mul]
      have hshift : RXᵀ * Matrix.of (fun i j => α i + β j) * RY = 0 := by
        ext i j
        have h1 : (Matrix.of (fun i j => α i + β j) * RY) =
            Matrix.of (fun _ j => (RYᵀ.mulVec β) j) := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, RY]
          have hsum_α : ∑ k : Option n, α r * simplexTangentOption n k c = 0 := by
            rw [← Finset.mul_sum]
            have h0 : ∑ k : Option n, simplexTangentOption n k c = 0 := by
              simp [simplexTangentOption, Fintype.sum_option]
            rw [h0, mul_zero]
          have hsplit : ∑ k : Option n, (α r + β k) * simplexTangentOption n k c =
              (∑ k : Option n, α r * simplexTangentOption n k c) +
              (∑ k : Option n, simplexTangentOption n k c * β k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsplit, hsum_α, zero_add]
        rw [Matrix.mul_assoc, h1]
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        have h0 := congr_fun (simplexTangentOption_mulVec_const (m := m) (RYᵀ.mulVec β j)) i
        simpa [Matrix.mulVec, dotProduct, RX] using h0
      rw [hshift, add_zero]
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    exact bilinear_rank_one_negInertia A B RX RY (RXᵀ.mulVec u) (RYᵀ.mulVec v) hrank
  · -- Part 4: Symmetric Nash ↔ AVI(Δ_m, -C, 0)
    intro C x
    simp only [IsSymmetricNash, SolvesAVI, Matrix.neg_mulVec, add_zero, neg_dotProduct,
      dotProduct_sub]
    constructor
    · rintro ⟨hx, hbr⟩
      refine ⟨hx, fun y hy => ?_⟩
      have h := hbr y hy
      rw [dotProduct_comm (C.mulVec x) y, dotProduct_comm (C.mulVec x) x]
      linarith
    · rintro ⟨hx, havi⟩
      refine ⟨hx, fun y hy => ?_⟩
      have h := havi y hy
      rw [dotProduct_comm (C.mulVec x) y, dotProduct_comm (C.mulVec x) x] at h
      linarith
  · -- Part 5: `symNegInertia (Rᵀ * (-C) * R) = symPosInertia (Rᵀ * C * R)`
    intro C R
    have heq : Rᵀ * (-C) * R = -(Rᵀ * C * R) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
    rw [heq]
    have hsp : symPart (-(Rᵀ * C * R)) = -symPart (Rᵀ * C * R) := symPart_neg_eq _
    unfold symNegInertia symPosInertia
    convert negInertia_neg_eq_posInertia (symPart (Rᵀ * C * R))
      (symPart_isHermitian (Rᵀ * C * R)) (by rw [← hsp]; exact symPart_isHermitian _) using 2
  · -- Part 6: Certified local min of `quadObj (-C) 0` ↔ certified local max of `xᵀ C x`
    intro C x ρ _
    simp only [IsCertifiedLocalMin, quadObj, Matrix.neg_mulVec, dotProduct_neg, zero_dotProduct,
      add_zero]
    constructor
    · rintro ⟨hx, hρ, hmin⟩
      refine ⟨hx, hρ, fun y hy hball => ?_⟩
      have h := hmin y hy hball
      linarith
    · rintro ⟨hx, hρ, hmax⟩
      refine ⟨hx, hρ, fun y hy hball => ?_⟩
      have h := hmax y hy hball
      linarith
  · -- Part 7: Monotone AVI + scalar linear feedback `ν₋ ≤ 1`
    intro M R u w hmon
    rw [(t01_inertia_one_characterization (Rᵀ * (M + Matrix.vecMulVec u w) * R)).1]
    refine ⟨Rᵀ * M * R, Rᵀ.mulVec u, Rᵀ.mulVec w, hmon, ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

end StronglyPolyVI
