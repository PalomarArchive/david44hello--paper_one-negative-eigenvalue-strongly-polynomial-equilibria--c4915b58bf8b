-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Core Definitions for One-Negative-Eigenvalue Variational Inequalities and Sharp Two-Direction Barriers

This module defines the shared mathematical objects used across the formalization of
*One Negative Eigenvalue Yields Strongly Polynomial Equilibrium Computation, While Two Are
PPAD-Complete*:

- symmetric parts, spectral negative/positive inertia counts (`negInertia`, `posInertia`,
  `symNegInertia`, `symPosInertia`), monotonicity, strict copositivity, and $P$-matrices;
- explicit polyhedra, standard simplices, unit cubes, boxes, affine variational inequalities
  (`SolvesAVI`), linear complementarity problems (`SolvesLCP`), quadratic objectives, frozen
  convex subproblems (`frozenQuadObj`, `frozenSolSet`), and certified local minimizers;
- two-player bilinear/bimatrix and symmetric Nash equilibria, simplex tangent bases, the
  canonical 2D-Linear-FIXP circuit-to-sparsity-two bimatrix reduction, the Rock-Paper-Scissors
  symmetric lift, coordinatewise unit-cube clamping, and the simplex pullback matrices.
-/

@[expose] public section

namespace StronglyPolyVI

open scoped Matrix

section SpectralAndMatrix

/-- The symmetric part `½ (G + Gᵀ)` of a real square matrix `G`. -/
noncomputable def symPart {n : Type*} (G : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- The symmetric part of any real square matrix is Hermitian. -/
lemma symPart_isHermitian {n : Type*} (G : Matrix n n ℝ) :
    (symPart G).IsHermitian := by
  ext i j
  simp [symPart, Matrix.conjTranspose_apply]
  ring

/-- Spectral negative inertia `ν₋(S)`: the number of strictly negative eigenvalues of a real
symmetric matrix `S`, counted with multiplicity. -/
noncomputable def negInertia {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) : ℕ :=
  letI := Classical.decPred (fun i : n => hS.eigenvalues i < 0)
  (Finset.univ.filter (fun i : n => hS.eigenvalues i < 0)).card

/-- Spectral positive inertia `ν₊(S)`: the number of strictly positive eigenvalues of a real
symmetric matrix `S`, counted with multiplicity. -/
noncomputable def posInertia {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) : ℕ :=
  letI := Classical.decPred (fun i : n => 0 < hS.eigenvalues i)
  (Finset.univ.filter (fun i : n => 0 < hS.eigenvalues i)).card

/-- Negative inertia `ν₋(½(G + Gᵀ))` of the symmetric part of `G`. -/
noncomputable def symNegInertia {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : ℕ :=
  negInertia (symPart G) (symPart_isHermitian G)

/-- Positive inertia `ν₊(½(G + Gᵀ))` of the symmetric part of `G`. -/
noncomputable def symPosInertia {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) : ℕ :=
  posInertia (symPart G) (symPart_isHermitian G)

/-- A real square matrix `M` is monotone (`M + Mᵀ ⪰ 0`) if `xᵀ M x ≥ 0` for every vector `x`. -/
def IsMonotone {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ M.mulVec x

/-- A real square matrix `G` is strictly copositive if `yᵀ G y > 0` for every nonzero `y ≥ 0`. -/
def IsStrictlyCopositive {n : Type*} [Fintype n] (G : Matrix n n ℝ) : Prop :=
  ∀ y : n → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 → 0 < y ⬝ᵥ G.mulVec y

/-- A real square matrix `G` is a `P`-matrix if every nonempty principal minor is strictly
positive. -/
def IsPMatrix {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) : Prop :=
  ∀ S : Finset n, S.Nonempty →
    0 < (G.submatrix (fun i : S => i.1) (fun j : S => j.1)).det

/-- The set of nonzero entry coordinates `(i, j)` of a real matrix `A`. -/
noncomputable def matrixSupport {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Finset (m × n) :=
  letI := Classical.decPred (fun p : m × n => A p.1 p.2 ≠ 0)
  Finset.univ.filter (fun p : m × n => A p.1 p.2 ≠ 0)

/-- Maximum entry magnitude of a finite real matrix (or `0` if empty). -/
def maxAbs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun p : m × n => |A p.1 p.2|)

end SpectralAndMatrix

section DomainsAndProblems

/-- Explicit polyhedron `{x ∈ ℝ^d : A x ≤ b}`. -/
def polyhedron {m d : Type*} [Fintype d] (A : Matrix m d ℝ) (b : m → ℝ) : Set (d → ℝ) :=
  {x | ∀ i, (A.mulVec x) i ≤ b i}

/-- Standard probability simplex `Δ_n = {x ≥ 0 : ∑ i, x i = 1}`. -/
def stdSimplex (n : Type*) [Fintype n] : Set (n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Axis-aligned box `∏ i, [L i, U i]`. -/
def boxSet {n : Type*} (L U : n → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, L i ≤ x i ∧ x i ≤ U i}

/-- Unit cube `[0, 1]^n`. -/
def unitCube (n : Type*) : Set (n → ℝ) :=
  boxSet (fun _ : n => (0 : ℝ)) (fun _ : n => (1 : ℝ))

/-- Solution predicate for the affine variational inequality `AVI(P, G, q)`:
`x ∈ P` and `(G x + q)ᵀ (y - x) ≥ 0` for all `y ∈ P`. -/
def SolvesAVI {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (G : Matrix d d ℝ) (q : d → ℝ) (x : d → ℝ) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, 0 ≤ (G.mulVec x + q) ⬝ᵥ (y - x)

/-- Solution predicate for the linear complementarity problem `LCP(G, q)`:
`z ≥ 0`, `G z + q ≥ 0`, and `zᵀ (G z + q) = 0`. -/
def SolvesLCP {n : Type*} [Fintype n]
    (G : Matrix n n ℝ) (q : n → ℝ) (z : n → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (G.mulVec z + q) i) ∧ z ⬝ᵥ (G.mulVec z + q) = 0

/-- Quadratic objective `f(x) = ½ xᵀ G x + qᵀ x`. -/
noncomputable def quadObj {d : Type*} [Fintype d]
    (G : Matrix d d ℝ) (q : d → ℝ) (x : d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ G.mulVec x) + q ⬝ᵥ x

/-- Frozen convex quadratic `f_t(x) = ½ xᵀ N x + qᵀ x - a t (vᵀ x) + (a/2) t²`,
which equals `f(x) + (a/2) (vᵀ x - t)²` for `G = N - a v vᵀ`. -/
noncomputable def frozenQuadObj {d : Type*} [Fintype d]
    (N : Matrix d d ℝ) (q v : d → ℝ) (a t : ℝ) (x : d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ N.mulVec x) + q ⬝ᵥ x - a * t * (v ⬝ᵥ x) + (a / 2) * t ^ 2

/-- Solution set `X(t)` of the frozen monotone AVI `AVI(P, M, q - a t v)`. -/
def frozenSolSet {d : Type*} [Fintype d]
    (P : Set (d → ℝ)) (M : Matrix d d ℝ) (q v : d → ℝ) (a t : ℝ) : Set (d → ℝ) :=
  {x | SolvesAVI P M (q - (a * t) • v) x}

/-- Relative local minimizer of `f` on `P` in the `ℓ_∞` norm. -/
def IsLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  x ∈ P ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, (∀ i, |y i - x i| ≤ ρ) → f x ≤ f y

/-- Strict relative local minimizer of `f` on `P` in the `ℓ_∞` norm. -/
def IsStrictLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  x ∈ P ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, y ≠ x → (∀ i, |y i - x i| ≤ ρ) → f x < f y

/-- Isolated relative local minimizer of `f` on `P`. -/
def IsIsolatedLocalMin {d : Type*} (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) : Prop :=
  IsLocalMin P f x ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ P, y ≠ x → (∀ i, |y i - x i| ≤ ρ) → ¬ IsLocalMin P f y

/-- Relative local minimizer of `f` on `P` with an explicit certified `ℓ_∞` radius `ρ > 0`. -/
def IsCertifiedLocalMin {d : Type*}
    (P : Set (d → ℝ)) (f : (d → ℝ) → ℝ) (x : d → ℝ) (ρ : ℝ) : Prop :=
  x ∈ P ∧ 0 < ρ ∧ ∀ y ∈ P, (∀ i, |y i - x i| ≤ ρ) → f x ≤ f y

/-- Exact Nash equilibrium of a two-player bilinear game on `X × Y` with payoffs
`xᵀ A y + cᵀ x` and `xᵀ B y + dᵀ y`. -/
def IsBilinearNash {m n : Type*} [Fintype m] [Fintype n]
    (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (A B : Matrix m n ℝ) (c : m → ℝ) (d : n → ℝ)
    (x : m → ℝ) (y : n → ℝ) : Prop :=
  x ∈ X ∧ y ∈ Y ∧
    (∀ x' ∈ X, x' ⬝ᵥ A.mulVec y + c ⬝ᵥ x' ≤ x ⬝ᵥ A.mulVec y + c ⬝ᵥ x) ∧
    (∀ y' ∈ Y, x ⬝ᵥ B.mulVec y' + d ⬝ᵥ y' ≤ x ⬝ᵥ B.mulVec y + d ⬝ᵥ y)

/-- Exact Nash equilibrium of a bimatrix game `(A, B)` on `Δ_m × Δ_n`. -/
def IsBimatrixNash {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) : Prop :=
  IsBilinearNash (stdSimplex m) (stdSimplex n) A B 0 0 x y

/-- Exact symmetric Nash equilibrium `(x, x)` of a symmetric game `(C, Cᵀ)` on `Δ_m`. -/
def IsSymmetricNash {m : Type*} [Fintype m] (C : Matrix m m ℝ) (x : m → ℝ) : Prop :=
  x ∈ stdSimplex m ∧ ∀ x' ∈ stdSimplex m, x' ⬝ᵥ C.mulVec x ≤ x ⬝ᵥ C.mulVec x

/-- Coordinatewise clamping map `Π_{[0,1]^N}` onto the unit cube `[0, 1]^N`. -/
def clamp01 {N : Type*} (x : N → ℝ) : N → ℝ :=
  fun i => max 0 (min 1 (x i))

end DomainsAndProblems

section SimplexTangentsAndPullbacks

/-- Full-column-rank basis matrix for the simplex tangent hyperplane
`e⊥ = {ξ ∈ ℝ^(Option α) : ∑ i, ξ i = 0}`, with column `j` equal to `e_{some j} - e_{none}`. -/
def simplexTangentOption (α : Type*) [DecidableEq α] : Matrix (Option α) α ℝ :=
  Matrix.of fun i j =>
    match i with
    | none => -1
    | some k => if k = j then 1 else 0

/-- Full-column-rank basis matrix for the simplex tangent hyperplane of `Δ_{(m ⊕ n) ⊕ Unit}`,
with column `u : m ⊕ n` equal to `e_{inl u} - e_{inr ()}`. -/
def simplexTangentSumUnit (m n : Type*) [DecidableEq m] [DecidableEq n] :
    Matrix (Sum (Sum m n) Unit) (Sum m n) ℝ :=
  Matrix.of fun i j =>
    match i with
    | Sum.inr () => -1
    | Sum.inl u => if u = j then 1 else 0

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

end SimplexTangentsAndPullbacks

section CircuitAndRPSConstructions

/-- Gate specification in a topologically ordered canonical 2D-Linear-FIXP DAG. -/
inductive GateKind (M : ℕ) (r : Fin M) where
  | clipInput (coord : Fin 2) : GateKind M r
  | linear (i j : Fin M) (hi : i < r) (hj : j < r) (α β γ : ℝ) : GateKind M r
  | interiorMax (i : Fin M) (hi : i < r) : GateKind M r

/-- Exact evaluation of a topologically ordered gate specification on `t : Fin 2 → ℝ`. -/
def evalGate {M : ℕ} (gate : (r : Fin M) → GateKind M r) (t : Fin 2 → ℝ) :
    (r : Fin M) → ℝ
  | r =>
    match gate r with
    | .clipInput a => max 0 (1 - t a)
    | .linear i j _ _ α β γ => α * evalGate gate t i + β * evalGate gate t j + γ
    | .interiorMax i _ => max 0 (evalGate gate t i)
termination_by r => r.val

/-- Canonical bounded 2D-Linear-FIXP arithmetic circuit DAG (`M ≥ 4` gates, with gates `0, 1`
computing input clipping `max(0, 1 - t_a)` and distinct output gates `out₁, out₂ ≥ 2` clipped
into `[0, 1]`). -/
structure Canonical2DCircuit (M : ℕ) where
  hM : 4 ≤ M
  out₁ : Fin M
  out₂ : Fin M
  hout₁ : 2 ≤ out₁.val
  hout₂ : 2 ≤ out₂.val
  hout_ne : out₁ ≠ out₂
  gate : (r : Fin M) → GateKind M r
  hgate0 : gate ⟨0, by omega⟩ = .clipInput 0
  hgate1 : gate ⟨1, by omega⟩ = .clipInput 1
  hgate_ge2 : ∀ r : Fin M, 2 ≤ r.val →
    match gate r with
    | .clipInput _ => False
    | _ => True
  B₀ : ℝ
  hB₀ : 1 ≤ B₀
  hcoeff_bound : ∀ r : Fin M,
    match gate r with
    | .linear _ _ _ _ α β γ => |α| + |β| + |γ| ≤ B₀
    | _ => True
  hout_unit : ∀ t : Fin 2 → ℝ, (∀ a, 0 ≤ t a) →
    0 ≤ evalGate gate t out₁ ∧ evalGate gate t out₁ ≤ 1 ∧
    0 ≤ evalGate gate t out₂ ∧ evalGate gate t out₂ ≤ 1

/-- Exact evaluation `z*(t)` of a canonical 2D circuit. -/
def evalCircuit {M : ℕ} (C : Canonical2DCircuit M) (t : Fin 2 → ℝ) : Fin M → ℝ :=
  evalGate C.gate t

/-- Uniform DAG value bound `R_dag = (2 B₀)^M`. -/
def R_dag {M : ℕ} (C : Canonical2DCircuit M) : ℝ :=
  (2 * C.B₀) ^ M

/-- Shifted-simplex scaling constant `S_dag = 2 M R_dag + 5`. -/
def S_dag {M : ℕ} (C : Canonical2DCircuit M) : ℝ :=
  2 * (M : ℝ) * R_dag C + 5

/-- Exact-penalty constant `P₀ = 4 (6 B₀)^M > Λ_max = 3 (6 B₀)^M`. -/
def P₀ {M : ℕ} (C : Canonical2DCircuit M) : ℝ :=
  4 * (6 * C.B₀) ^ M

/-- Indicator of the four unshifted gates `{0, 1, out₁, out₂}`. -/
def isUnshifted {M : ℕ} (C : Canonical2DCircuit M) (r : Fin M) : Bool :=
  r.val == 0 || r.val == 1 || r == C.out₁ || r == C.out₂

/-- Shift subtracted from `u_r = S_dag x_r` to recover `z_r(x)`. -/
def gateShift {M : ℕ} (C : Canonical2DCircuit M) (r : Fin M) : ℝ :=
  if isUnshifted C r then 0 else R_dag C

/-- Decoded circuit state `z(x)` from a simplex vector `x ∈ Δ_{Option (Fin M)}`. -/
def decodeZ {M : ℕ} (C : Canonical2DCircuit M) (x : Option (Fin M) → ℝ) (r : Fin M) : ℝ :=
  S_dag C * x (some r) - gateShift C r

/-- Lexicographic LP objective weights `c_r`: `(6 B₀)^(M - 1 - r)` on max gates and `0` on
linear gates. -/
def gateWeight {M : ℕ} (C : Canonical2DCircuit M) (r : Fin M) : ℝ :=
  match C.gate r with
  | .linear _ _ _ _ _ _ _ => 0
  | _ => (6 * C.B₀) ^ (M - 1 - r.val)

/-- Homogeneous simplex representation of the affine form `wᵀ z(x) + const0` using `∑ x_i = 1`. -/
def homogenizeAffine {M : ℕ} (C : Canonical2DCircuit M)
    (w : Fin M → ℝ) (const0 : ℝ) : Option (Fin M) → ℝ
  | none => const0 - ∑ s : Fin M, w s * gateShift C s
  | some r => (const0 - ∑ s : Fin M, w s * gateShift C s) + S_dag C * w r

/-- Linear coefficients of the `2M` constraints `h_j(z) ≤ b_j(t)` indexed by `Fin M × Bool`. -/
def constraintW {M : ℕ} (C : Canonical2DCircuit M) (j : Fin M × Bool) : Fin M → ℝ :=
  match C.gate j.1, j.2 with
  | .clipInput _, false => fun s => if s = j.1 then -1 else 0
  | .clipInput _, true => fun s => if s = j.1 then -1 else 0
  | .interiorMax _ _, false => fun s => if s = j.1 then -1 else 0
  | .interiorMax i _, true => fun s => (if s = i then 1 else 0) + (if s = j.1 then -1 else 0)
  | .linear i k _ _ α β _, false =>
      fun s => (if s = j.1 then 1 else 0) - (if s = i then α else 0) - (if s = k then β else 0)
  | .linear i k _ _ α β _, true =>
      fun s => -(if s = j.1 then 1 else 0) + (if s = i then α else 0) + (if s = k then β else 0)

/-- Constant offset of constraint `h_j(z)` in `LP_t`. -/
def constraintConst {M : ℕ} (C : Canonical2DCircuit M) (j : Fin M × Bool) : ℝ :=
  match C.gate j.1, j.2 with
  | .clipInput _, false => 0
  | .clipInput _, true => 1
  | .interiorMax _ _, _ => 0
  | .linear _ _ _ _ _ _ γ, false => -γ
  | .linear _ _ _ _ _ _ γ, true => γ

/-- Homogenized objective vector `c̃` satisfying `c̃ᵀ x = ∑ r, c_r z_r(x)` on `Δ_{M+1}`. -/
def cTilde {M : ℕ} (C : Canonical2DCircuit M) : Option (Fin M) → ℝ :=
  homogenizeAffine C (gateWeight C) 0

/-- Homogenized constraint matrix `H` satisfying `∑_i H_{i,j} x_i = h_j(z(x))` on `Δ_{M+1}`. -/
def Hmat {M : ℕ} (C : Canonical2DCircuit M) : Matrix (Option (Fin M)) (Fin M × Bool) ℝ :=
  Matrix.of fun i j => homogenizeAffine C (constraintW C j) (constraintConst C j) i

/-- Row-player payoff matrix `A` of the sparsity-two bimatrix reduction. -/
def bimatrixA {M : ℕ} (C : Canonical2DCircuit M) :
    Matrix (Option (Fin M)) (Option (Fin M × Bool)) ℝ :=
  Matrix.of fun i j =>
    match j with
    | none => -cTilde C i
    | some col => -cTilde C i - P₀ C * Hmat C i col

/-- Two-entry perturbation matrix `E = A + B` with nonzero entries `-P₀ S_dag` at
`(some out₁, some (⟨0, _⟩, true))` and `(some out₂, some (⟨1, _⟩, true))`. -/
def bimatrixE {M : ℕ} (C : Canonical2DCircuit M) :
    Matrix (Option (Fin M)) (Option (Fin M × Bool)) ℝ :=
  Matrix.of fun i j =>
    if (i = some C.out₁ ∧ j = some (⟨0, by have := C.hM; omega⟩, true)) ∨
       (i = some C.out₂ ∧ j = some (⟨1, by have := C.hM; omega⟩, true))
    then -(P₀ C * S_dag C)
    else 0

/-- Column-player payoff matrix `B = -A + E` of the sparsity-two bimatrix reduction. -/
def bimatrixB {M : ℕ} (C : Canonical2DCircuit M) :
    Matrix (Option (Fin M)) (Option (Fin M × Bool)) ℝ :=
  -bimatrixA C + bimatrixE C

/-- Rock-Paper-Scissors symmetric-game lift `C` of a bimatrix game `(A, B)` with
`R_rps = 10 (1 + max(maxAbs A, maxAbs B))`. -/
def rpsSymmetricMatrix {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : Matrix (Sum (Sum m n) Unit) (Sum (Sum m n) Unit) ℝ :=
  let U : ℝ := 1 + max (maxAbs A) (maxAbs B)
  let R : ℝ := 10 * U
  Matrix.of fun u v =>
    match u, v with
    | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => A i j + R
    | Sum.inl (Sum.inl _), Sum.inr () => -R
    | Sum.inl (Sum.inr j), Sum.inl (Sum.inl i) => B i j - R
    | Sum.inl (Sum.inr _), Sum.inl (Sum.inr _) => 0
    | Sum.inl (Sum.inr _), Sum.inr () => R
    | Sum.inr (), Sum.inl (Sum.inl _) => R
    | Sum.inr (), Sum.inl (Sum.inr _) => -R
    | Sum.inr (), Sum.inr () => 0

end CircuitAndRPSConstructions

end StronglyPolyVI
