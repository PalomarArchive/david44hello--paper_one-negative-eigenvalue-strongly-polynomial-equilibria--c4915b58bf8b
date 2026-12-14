-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # Orthant boundedness from local minima of compact quadratics

The mathematical reduction of Theorem 1.6. One explicit diagonal
shift preserves the negative index, makes every nonempty principal
submatrix nonsingular and distinguishes the two cases without a
strict copositivity promise. This comparison treats all negative
indices, including two. Complexity classifications are separate.
-/

@[expose] public section
namespace OrthantReduction
open scoped Matrix

/-- The symmetric part `½ (G + Gᵀ)` of a real square matrix `G`. -/
noncomputable def symPart {n : Type*} (G : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- Spectral negative inertia `ν₋(S)`: the number of strictly negative eigenvalues of a real
symmetric matrix `S`, counted with multiplicity. -/
noncomputable def negInertia {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) : ℕ :=
  letI := Classical.decPred (fun i : n => hS.eigenvalues i < 0)
  (Finset.univ.filter (fun i : n => hS.eigenvalues i < 0)).card

/-- Negative inertia `ν₋(½(G + Gᵀ))` of the symmetric part of `G`. -/
noncomputable def symNegInertia {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : ℕ :=
  negInertia (symPart G)
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_add_transpose_self G).smul (1/2 : ℝ)))

/-- Standard probability simplex `Δ_n = {x ≥ 0 : ∑ i, x i = 1}`. -/
def stdSimplex (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Axis-aligned box `∏ i, [L i, U i]`. -/
def boxSet {n : Type*} (L U : n → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, L i ≤ x i ∧ x i ≤ U i}

/-- Unit cube `[0, 1]^n`. -/
def unitCube (n : Type*) : Set (n → ℝ) :=
  boxSet (fun _ : n => (0 : ℝ)) (fun _ : n => (1 : ℝ))

/-- Relative local minimizer of `f` on `P` in the `ℓ_∞` norm. -/
def IsLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  x ∈ P ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, (∀ i, |y i - x i| ≤ ρ) → f x ≤ f y

/-- Strict relative local minimizer of `f` on `P` in the `ℓ_∞` norm. -/
def IsStrictLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  x ∈ P ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, y ≠ x → (∀ i, |y i - x i| ≤ ρ) → f x < f y

/-- Isolated relative local minimizer of `f` on `P`. -/
def IsIsolatedLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  IsLocalMin P f x ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, y ≠ x → (∀ i, |y i - x i| ≤ ρ) → ¬ IsLocalMin P f y

/-- Full-column-rank basis matrix for the simplex tangent hyperplane
`e⊥ = {ξ ∈ ℝ^(Option α) : ∑ i, ξ i = 0}`, with column `j` equal to `e_{some j} - e_{none}`. -/
def simplexTangentOption (α : Type*) [DecidableEq α] : Matrix (Option α) α ℝ :=
  Matrix.of fun i j =>
    match i with
    | none => -1
    | some k => if k = j then 1 else 0

/-- Slack vertex `e_none` of `Δ_{Option α}` (`1` at `none`, `0` on `some _`). -/
def slackVertex (α : Type*) : Option α → ℝ
  | none => 1
  | some _ => 0

/-- Block-diagonal padding `diag(C, 0)` on `Option n` (with slack index `none`). -/
def simplexPadZero {n : Type*} (C : Matrix n n ℝ) : Matrix (Option n) (Option n) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | some a, some b => C a b
    | _, _ => 0

/-- Quadratic pullback matrix on `Option (n ⊕ n)` realizing `(u, v, s) ↦ (u + v)ᵀ C (u + v)`. -/
def simplexPullbackDouble {n : Type*} (C : Matrix n n ℝ) :
    Matrix (Option (Sum n n)) (Option (Sum n n)) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | some (Sum.inl a), some (Sum.inl b) => C a b
    | some (Sum.inl a), some (Sum.inr b) => C a b
    | some (Sum.inr a), some (Sum.inl b) => C a b
    | some (Sum.inr a), some (Sum.inr b) => C a b
    | _, _ => 0

def form {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ A.mulVec x

def boundedOrthant {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∃ b : ℝ, ∀ x : n → ℝ, (∀ i, 0 ≤ x i) → b ≤ form A x

def soleStrict {n : Type*} (K : Set (n → ℝ)) (f : (n → ℝ) → ℝ) (p : n → ℝ) : Prop :=
  IsStrictLocalMin K f p ∧ ∀ x, IsLocalMin K f x → x = p

def nearMin {n : Type*} (K : Set (n → ℝ)) (f : (n → ℝ) → ℝ)
    (δ : ℝ) (y : n → ℝ) : Prop :=
  ∃ x, IsLocalMin K f x ∧ ∀ i, |y i - x i| ≤ δ

/-- One reduction for every negative index. Boundedness is read off
from any approximation within distance less than one half on the
cube or the padded simplex, and from existence of an isolated local
minimum on the doubled simplex. Approximations need not be feasible. -/
theorem local_min_dichotomy {n : Type} [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) (Z : Matrix n n ℤ) (hz : Zᵀ = Z)
    (W : ℕ) (hw : 1 ≤ W) (hb : ∀ i j, Int.natAbs (Z i j) ≤ W) :
    let N := Fintype.card n
    let B := Z.map (Int.cast : ℤ → ℝ)
    let D := ((N+1).factorial : ℝ) * (((N * W : ℕ) : ℝ) ^ (N+1))
    let ε := 1 / (2 * D)
    let C := B + ε • (1 : Matrix n n ℝ)
    let P := simplexPadZero C
    let Q := simplexPullbackDouble C
    let R := simplexTangentOption n
    let T := simplexTangentOption (Sum n n)
    let U := unitCube n
    let S := stdSimplex (Option n)
    let F := stdSimplex (Option (Sum n n))
    let r := symNegInertia B
    0 < ε ∧
    (∀ I : Finset n, I.Nonempty →
      (C.submatrix (fun i : I => i.val) (fun j : I => j.val)).det ≠ 0) ∧
    symNegInertia C = r ∧ symNegInertia P = r ∧ symNegInertia (Rᵀ * P * R) = r ∧
    symNegInertia Q = r ∧ symNegInertia (Tᵀ * Q * T) = r ∧
    (∃ x, IsLocalMin U (form C) x) ∧ (∃ x, IsLocalMin S (form P) x) ∧
    (∃ x, IsLocalMin F (form Q) x) ∧
    (boundedOrthant B →
      soleStrict U (form C) 0 ∧ soleStrict S (form P) (slackVertex n) ∧
      soleStrict F (form Q) (slackVertex (Sum n n))) ∧
    (¬ boundedOrthant B →
      (∃ p ∈ stdSimplex n, form C p ≤ -ε) ∧
      (∀ x, IsLocalMin U (form C) x → ∃ i, x i = 1) ∧
      (∀ z, IsLocalMin S (form P) z → z none = 0) ∧
      ∀ w, ¬ IsIsolatedLocalMin F (form Q) w) ∧
    (boundedOrthant B ↔ ∃ w, IsIsolatedLocalMin F (form Q) w) ∧
    ∀ δ : ℝ, 0 ≤ δ → δ < 1/2 →
      (∀ y, nearMin U (form C) δ y → (boundedOrthant B ↔ ∀ i, y i ≤ δ)) ∧
      (∀ y, nearMin S (form P) δ y → (boundedOrthant B ↔ 1-δ ≤ y none)) := by
  sorry

end OrthantReduction
