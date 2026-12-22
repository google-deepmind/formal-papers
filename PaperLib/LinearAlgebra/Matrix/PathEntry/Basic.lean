/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Centered Uniform Linear Array Steering Vectors, Path Entries, and Evidence Maps

This module provides reusable, paper-independent foundational definitions and algebraic API for
centered uniform linear array (ULA) steering vectors, normalized Dirichlet kernels, rank-1 spatial
steering atoms, geometric multipath channel matrices, four-scalar path-entry representations,
two-dimensional spatial direction grids, matched-filter steering dictionaries, Frobenius channel
normalization, matched-filter evidence maps, and one-dimensional matched-filter footprints.

Frobenius norms and trace inner products reuse Mathlib's `Matrix.Norms.Frobenius` and
`Matrix.trace`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.steeringVector`, `PaperLib.Matrix.steeringVectorDeriv`,
  `PaperLib.Matrix.dirichletKernel`: centered ULA steering vectors, spatial coordinate derivatives,
  and the continuously extended normalized Dirichlet kernel.
* `PaperLib.Matrix.pathAtom`, `PaperLib.Matrix.multipathChannel`,
  `PaperLib.Matrix.effectiveAngle`, `PaperLib.Matrix.PathEntry`,
  `PaperLib.Matrix.PathEntry.gain`, `PaperLib.Matrix.PathEntry.rxCoord`,
  `PaperLib.Matrix.PathEntry.txCoord`, `PaperLib.Matrix.PathEntry.ofCoords`,
  `PaperLib.Matrix.reconstructChannel`: rank-1 spatial steering atoms, $K$-path geometric channel
  matrices, effective spatial angles $\psi = \arcsin(u)$, four-scalar path-entry structures, and
  analytical matrix reconstruction.
* `PaperLib.Matrix.DirectionGrid`, `PaperLib.Matrix.uniformGridAxis`,
  `PaperLib.Matrix.uniformDirectionGrid`, `PaperLib.Matrix.dictAtom`,
  `PaperLib.Matrix.dictAtomDerivR`, `PaperLib.Matrix.dictAtomDerivT`: two-dimensional spatial
  direction grids, uniform grids over $[-u_{\max}, u_{\max}]$, matched-filter dictionary atoms,
  and receive/transmit spatial derivative atoms.
* `PaperLib.Matrix.normalizedChannel`, `PaperLib.Matrix.evidenceMap`: Frobenius-normalized
  matrices over any `[RCLike 𝕜]` and complex matched-filter evidence maps.
* `PaperLib.Matrix.receiveFootprint`, `PaperLib.Matrix.transmitFootprint`,
  `PaperLib.Matrix.footprintMatrixR`, `PaperLib.Matrix.footprintMatrixT`: one-dimensional
  matched-filter footprints and $R \times K$ footprint matrices.

## Main results

* `PaperLib.Matrix.dirichletKernel_zero`, `PaperLib.Matrix.dirichletKernel_neg`: value at zero and
  even symmetry of the normalized Dirichlet kernel.
* `PaperLib.Matrix.multipathChannel_zero`, `PaperLib.Matrix.PathEntry.gain_eq_add`,
  `PaperLib.Matrix.PathEntry.ofCoords_gain`: zero-path vanishing and path-entry algebraic
  identities.
* `PaperLib.Matrix.uniformGridAxis_of_le_one`, `PaperLib.Matrix.uniformGridAxis_of_two_le`,
  `PaperLib.Matrix.uniformGridAxis_zero_of_two_le`,
  `PaperLib.Matrix.uniformGridAxis_last_of_two_le`: uniform axis evaluation and endpoint identities.
* `PaperLib.Matrix.normalizedChannel_zero`, `PaperLib.Matrix.frobenius_norm_normalizedChannel`,
  `PaperLib.Matrix.evidenceMap_zero`, `PaperLib.Matrix.evidenceMap_add`,
  `PaperLib.Matrix.evidenceMap_smul`, `PaperLib.Matrix.receiveFootprint_eq_transmitFootprint`:
  unit Frobenius normalization, linearity of the matched-filter evidence map, and footprint
  symmetry.

## References

* H. L. Van Trees, *Optimum Array Processing: Part IV of Detection, Estimation, and Modulation
  Theory*, Wiley-Interscience, 2002, Chapter 2.
* D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, Chapter 7.
* Rafid Umayer Murshed, Shahab Hamidi-Rad, Elahe Soltanaghai, Akshay Malhotra, *GCNO: Gramian
  Chebyshev Neural Operator for Physics-Based Compression of Wireless Channels*,
  arXiv:2608.18522 (2026) (source licensed under CC BY 4.0).

## Tags

steering vector, Dirichlet kernel, uniform linear array, multipath channel, Frobenius norm,
evidence map
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.Matrix

/-! ### 1. Centered ULA Steering Vectors and Normalized Dirichlet Kernel -/

/-- Centered uniform linear array (ULA) steering vector `a_N(u)` evaluated at spatial coordinate
`u ∈ [-1, 1]`, with entries `N⁻¹/² exp(i π (n - (N - 1)/2) u)`. -/
noncomputable def steeringVector (N : ℕ) (u : ℝ) : Fin N → ℂ :=
  fun n ↦
    ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
      Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u)

/-- Entrywise evaluation of `PaperLib.Matrix.steeringVector`. -/
@[grind =]
theorem steeringVector_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    steeringVector N u n =
      ((Real.sqrt N : ℝ)⁻¹ : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * u) := by
  rfl

/-- Spatial derivative `a'_N(u)` of the centered ULA steering vector with respect to the
spatial coordinate `u`. -/
noncomputable def steeringVectorDeriv (N : ℕ) (u : ℝ) : Fin N → ℂ :=
  fun n ↦
    Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * steeringVector N u n

/-- Entrywise evaluation of `PaperLib.Matrix.steeringVectorDeriv`. -/
@[grind =]
theorem steeringVectorDeriv_apply (N : ℕ) (u : ℝ) (n : Fin N) :
    steeringVectorDeriv N u n =
      Complex.I * Real.pi * ((n : ℝ) - ((N : ℝ) - 1) / 2) * steeringVector N u n := by
  rfl

/-- Normalized Dirichlet kernel `κ_N(δ) = sin(N π δ / 2) / (N sin(π δ / 2))`, extended by
continuity to `cos((N - 1) π δ / 2)` at zeros of `sin(π δ / 2)`. -/
noncomputable def dirichletKernel (N : ℕ) (δ : ℝ) : ℝ :=
  if Real.sin (Real.pi * δ / 2) = 0 then
    Real.cos (((N : ℝ) - 1) * Real.pi * δ / 2)
  else
    Real.sin ((N : ℝ) * Real.pi * δ / 2) / ((N : ℝ) * Real.sin (Real.pi * δ / 2))

/-- Evaluation of `PaperLib.Matrix.dirichletKernel` at removable singularities where
`sin(π δ / 2) = 0`. -/
theorem dirichletKernel_of_sin_eq_zero {N : ℕ} {δ : ℝ}
    (h : Real.sin (Real.pi * δ / 2) = 0) :
    dirichletKernel N δ = Real.cos (((N : ℝ) - 1) * Real.pi * δ / 2) := by
  unfold dirichletKernel
  simp [h]

/-- Evaluation of `PaperLib.Matrix.dirichletKernel` away from zeros of `sin(π δ / 2)`. -/
theorem dirichletKernel_of_sin_ne_zero {N : ℕ} {δ : ℝ}
    (h : Real.sin (Real.pi * δ / 2) ≠ 0) :
    dirichletKernel N δ =
      Real.sin ((N : ℝ) * Real.pi * δ / 2) / ((N : ℝ) * Real.sin (Real.pi * δ / 2)) := by
  unfold dirichletKernel
  simp [h]

/-- Evaluation of `PaperLib.Matrix.dirichletKernel` at `δ = 0`. -/
@[simp]
theorem dirichletKernel_zero (N : ℕ) : dirichletKernel N 0 = 1 := by
  rw [dirichletKernel_of_sin_eq_zero (by simp)]
  simp

/-- Even symmetry of `PaperLib.Matrix.dirichletKernel`. -/
theorem dirichletKernel_neg (N : ℕ) (δ : ℝ) :
    dirichletKernel N (-δ) = dirichletKernel N δ := by
  by_cases h : Real.sin (Real.pi * δ / 2) = 0
  · have hneg : Real.sin (Real.pi * (-δ) / 2) = 0 := by
      have : Real.pi * (-δ) / 2 = -(Real.pi * δ / 2) := by ring
      rw [this, Real.sin_neg, h, neg_zero]
    rw [dirichletKernel_of_sin_eq_zero hneg, dirichletKernel_of_sin_eq_zero h]
    have : ((N : ℝ) - 1) * Real.pi * (-δ) / 2 = -(((N : ℝ) - 1) * Real.pi * δ / 2) := by ring
    rw [this, Real.cos_neg]
  · have hneg : Real.sin (Real.pi * (-δ) / 2) ≠ 0 := by
      have : Real.pi * (-δ) / 2 = -(Real.pi * δ / 2) := by ring
      rw [this, Real.sin_neg]
      exact neg_ne_zero.mpr h
    rw [dirichletKernel_of_sin_ne_zero hneg, dirichletKernel_of_sin_ne_zero h]
    have h1 : (N : ℝ) * Real.pi * (-δ) / 2 = -((N : ℝ) * Real.pi * δ / 2) := by ring
    have h2 : Real.pi * (-δ) / 2 = -(Real.pi * δ / 2) := by ring
    rw [h1, h2, Real.sin_neg, Real.sin_neg]
    ring

/-! ### 2. Geometric Multipath Channel and Path-Entry Representation -/

/-- Unit-gain rank-1 spatial steering atom `a_{N_r}(u_r) a_{N_t}(u_t)^H`. -/
noncomputable def pathAtom (N_r N_t : ℕ) (u_r u_t : ℝ) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  _root_.Matrix.vecMulVec (steeringVector N_r u_r) (star (steeringVector N_t u_t))

/-- Entrywise evaluation of `PaperLib.Matrix.pathAtom`. -/
@[grind =]
theorem pathAtom_apply (N_r N_t : ℕ) (u_r u_t : ℝ) (i : Fin N_r) (j : Fin N_t) :
    pathAtom N_r N_t u_r u_t i j =
      steeringVector N_r u_r i * star (steeringVector N_t u_t j) := by
  rfl

/-- Narrowband geometric multipath matrix
`H = ∑ k, g_k a_{N_r}(u_{r,k}) a_{N_t}(u_{t,k})^H`. -/
noncomputable def multipathChannel (N_r N_t K : ℕ) (g : Fin K → ℂ)
    (u_r u_t : Fin K → ℝ) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  ∑ k : Fin K, g k • pathAtom N_r N_t (u_r k) (u_t k)

/-- Entrywise evaluation of `PaperLib.Matrix.multipathChannel`. -/
@[grind =]
theorem multipathChannel_apply (N_r N_t K : ℕ) (g : Fin K → ℂ) (u_r u_t : Fin K → ℝ)
    (i : Fin N_r) (j : Fin N_t) :
    multipathChannel N_r N_t K g u_r u_t i j =
      ∑ k : Fin K,
        g k * steeringVector N_r (u_r k) i * star (steeringVector N_t (u_t k) j) := by
  unfold multipathChannel
  simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul, pathAtom_apply,
    mul_assoc]

/-- A zero-path multipath channel is the zero matrix. -/
@[simp]
theorem multipathChannel_zero (N_r N_t : ℕ) (g : Fin 0 → ℂ) (u_r u_t : Fin 0 → ℝ) :
    multipathChannel N_r N_t 0 g u_r u_t = 0 := by
  unfold multipathChannel
  simp

/-- Effective spatial angle `ψ = arcsin(u)` associated with a spatial coordinate `u`. -/
noncomputable def effectiveAngle (u : ℝ) : ℝ :=
  Real.arcsin u

/-- Evaluation of `PaperLib.Matrix.effectiveAngle` via `Real.arcsin`. -/
@[grind =]
theorem effectiveAngle_eq_arcsin (u : ℝ) : effectiveAngle u = Real.arcsin u := by
  rfl

/-- Four-scalar representation `(Re g, Im g, ψ_r, ψ_t)` of a single propagation path. -/
@[ext]
structure PathEntry where
  /-- Real part of the complex path gain. -/
  gainRe : ℝ
  /-- Imaginary part of the complex path gain. -/
  gainIm : ℝ
  /-- Effective receive spatial angle `ψ_r = arcsin(u_r)`. -/
  rxAngle : ℝ
  /-- Effective transmit spatial angle `ψ_t = arcsin(u_t)`. -/
  txAngle : ℝ

/-- Complex path gain `g = gainRe + i gainIm` recovered from a `PaperLib.Matrix.PathEntry`. -/
def PathEntry.gain (e : PathEntry) : ℂ :=
  ⟨e.gainRe, e.gainIm⟩

/-- Real part of `PaperLib.Matrix.PathEntry.gain`. -/
@[simp, grind =]
theorem PathEntry.gain_re (e : PathEntry) : e.gain.re = e.gainRe := by
  rfl

/-- Imaginary part of `PaperLib.Matrix.PathEntry.gain`. -/
@[simp, grind =]
theorem PathEntry.gain_im (e : PathEntry) : e.gain.im = e.gainIm := by
  rfl

/-- Complex decomposition `e.gain = gainRe + gainIm * i`. -/
theorem PathEntry.gain_eq_add (e : PathEntry) :
    e.gain = (e.gainRe : ℂ) + (e.gainIm : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

/-- Receive spatial coordinate `u_r = sin(ψ_r)` recovered from a `PaperLib.Matrix.PathEntry`. -/
noncomputable def PathEntry.rxCoord (e : PathEntry) : ℝ :=
  Real.sin e.rxAngle

/-- Evaluation of `PaperLib.Matrix.PathEntry.rxCoord` via `Real.sin`. -/
@[grind =]
theorem PathEntry.rxCoord_eq_sin (e : PathEntry) : e.rxCoord = Real.sin e.rxAngle := by
  rfl

/-- Transmit spatial coordinate `u_t = sin(ψ_t)` recovered from a `PaperLib.Matrix.PathEntry`. -/
noncomputable def PathEntry.txCoord (e : PathEntry) : ℝ :=
  Real.sin e.txAngle

/-- Evaluation of `PaperLib.Matrix.PathEntry.txCoord` via `Real.sin`. -/
@[grind =]
theorem PathEntry.txCoord_eq_sin (e : PathEntry) : e.txCoord = Real.sin e.txAngle := by
  rfl

/-- Constructs a `PaperLib.Matrix.PathEntry` from complex gain `g` and spatial coordinates
`u_r, u_t`. -/
noncomputable def PathEntry.ofCoords (g : ℂ) (u_r u_t : ℝ) : PathEntry where
  gainRe := g.re
  gainIm := g.im
  rxAngle := effectiveAngle u_r
  txAngle := effectiveAngle u_t

/-- Real part of the gain in `PaperLib.Matrix.PathEntry.ofCoords`. -/
@[simp, grind =]
theorem PathEntry.ofCoords_gainRe (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gainRe = g.re := by
  rfl

/-- Imaginary part of the gain in `PaperLib.Matrix.PathEntry.ofCoords`. -/
@[simp, grind =]
theorem PathEntry.ofCoords_gainIm (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gainIm = g.im := by
  rfl

/-- Receive angle in `PaperLib.Matrix.PathEntry.ofCoords`. -/
@[simp, grind =]
theorem PathEntry.ofCoords_rxAngle (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).rxAngle = effectiveAngle u_r := by
  rfl

/-- Transmit angle in `PaperLib.Matrix.PathEntry.ofCoords`. -/
@[simp, grind =]
theorem PathEntry.ofCoords_txAngle (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).txAngle = effectiveAngle u_t := by
  rfl

/-- Complex gain recovery for `PaperLib.Matrix.PathEntry.ofCoords`. -/
@[simp]
theorem PathEntry.ofCoords_gain (g : ℂ) (u_r u_t : ℝ) :
    (PathEntry.ofCoords g u_r u_t).gain = g := by
  apply Complex.ext <;> simp

/-- Analytical reconstruction of an `N_r × N_t` channel matrix from `K` path entries. -/
noncomputable def reconstructChannel (N_r N_t K : ℕ)
    (paths : Fin K → PathEntry) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  ∑ k : Fin K, (paths k).gain • pathAtom N_r N_t (paths k).rxCoord (paths k).txCoord

/-- Entrywise evaluation of `PaperLib.Matrix.reconstructChannel`. -/
@[grind =]
theorem reconstructChannel_apply (N_r N_t K : ℕ) (paths : Fin K → PathEntry)
    (i : Fin N_r) (j : Fin N_t) :
    reconstructChannel N_r N_t K paths i j =
      ∑ k : Fin K,
        (paths k).gain *
          steeringVector N_r (paths k).rxCoord i *
          star (steeringVector N_t (paths k).txCoord j) := by
  unfold reconstructChannel
  simp only [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply, smul_eq_mul, pathAtom_apply,
    mul_assoc]

/-! ### 3. Direction Grids and Matched-Filter Steering Dictionaries -/

/-- Two-dimensional spatial direction grid `(rxGrid, txGrid)` of candidate receive and transmit
spatial coordinates. -/
@[ext]
structure DirectionGrid (R_r R_t : ℕ) where
  /-- Receive-side spatial direction grid `{u^r_i}`. -/
  rxGrid : Fin R_r → ℝ
  /-- Transmit-side spatial direction grid `{u^t_j}`. -/
  txGrid : Fin R_t → ℝ

/-- Uniformly spaced 1D spatial coordinate grid of size `R` spanning `[-uMax, uMax]`,
centered at `0` when `R ≤ 1`. -/
noncomputable def uniformGridAxis (R : ℕ) (uMax : ℝ) : Fin R → ℝ :=
  fun i ↦
    if R ≤ 1 then 0 else -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1))

/-- Entrywise evaluation of `PaperLib.Matrix.uniformGridAxis`. -/
@[grind =]
theorem uniformGridAxis_apply (R : ℕ) (uMax : ℝ) (i : Fin R) :
    uniformGridAxis R uMax i =
      if R ≤ 1 then 0 else -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1)) := by
  rfl

/-- Evaluation of `PaperLib.Matrix.uniformGridAxis` when `R ≤ 1`. -/
theorem uniformGridAxis_of_le_one {R : ℕ} (hR : R ≤ 1) (uMax : ℝ) (i : Fin R) :
    uniformGridAxis R uMax i = 0 := by
  rw [uniformGridAxis_apply, ite_eq_left_iff]
  intro h
  exact absurd hR h

/-- Evaluation of `PaperLib.Matrix.uniformGridAxis` when `2 ≤ R`. -/
theorem uniformGridAxis_of_two_le {R : ℕ} (hR : 2 ≤ R) (uMax : ℝ) (i : Fin R) :
    uniformGridAxis R uMax i = -uMax + (i : ℝ) * (2 * uMax / ((R : ℝ) - 1)) := by
  rw [uniformGridAxis_apply]
  split_ifs with hle
  · omega
  · rfl

/-- Left endpoint of `PaperLib.Matrix.uniformGridAxis` when `2 ≤ R`. -/
theorem uniformGridAxis_zero_of_two_le {R : ℕ} (hR : 2 ≤ R) (uMax : ℝ) :
    uniformGridAxis R uMax ⟨0, by omega⟩ = -uMax := by
  rw [uniformGridAxis_of_two_le hR]
  simp

/-- Right endpoint of `PaperLib.Matrix.uniformGridAxis` when `2 ≤ R`. -/
theorem uniformGridAxis_last_of_two_le {R : ℕ} (hR : 2 ≤ R) (uMax : ℝ) :
    uniformGridAxis R uMax ⟨R - 1, by omega⟩ = uMax := by
  rw [uniformGridAxis_of_two_le hR]
  have hne : (R : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  dsimp only
  rw [hcast]
  field_simp [hne]
  ring

/-- Uniform 2D direction grid of size `R_r × R_t` over `[-uMax, uMax] × [-uMax, uMax]`. -/
noncomputable def uniformDirectionGrid (R_r R_t : ℕ) (uMax : ℝ) : DirectionGrid R_r R_t where
  rxGrid := uniformGridAxis R_r uMax
  txGrid := uniformGridAxis R_t uMax

/-- Receive axis of `PaperLib.Matrix.uniformDirectionGrid`. -/
@[simp, grind =]
theorem uniformDirectionGrid_rxGrid (R_r R_t : ℕ) (uMax : ℝ) :
    (uniformDirectionGrid R_r R_t uMax).rxGrid = uniformGridAxis R_r uMax := by
  rfl

/-- Transmit axis of `PaperLib.Matrix.uniformDirectionGrid`. -/
@[simp, grind =]
theorem uniformDirectionGrid_txGrid (R_r R_t : ℕ) (uMax : ℝ) :
    (uniformDirectionGrid R_r R_t uMax).txGrid = uniformGridAxis R_t uMax := by
  rfl

/-- Grid dictionary atom `D_{ij} = a_{N_r}(u^r_i) a_{N_t}(u^t_j)^H`. -/
noncomputable def dictAtom (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  pathAtom N_r N_t (grid.rxGrid i) (grid.txGrid j)

/-- Entrywise evaluation of `PaperLib.Matrix.dictAtom`. -/
@[grind =]
theorem dictAtom_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtom N_r N_t R_r R_t grid i j m n =
      steeringVector N_r (grid.rxGrid i) m * star (steeringVector N_t (grid.txGrid j) n) := by
  rfl

/-- Receive-side first-order derivative dictionary atom
`D^r_{ij} = a'_{N_r}(u^r_i) a_{N_t}(u^t_j)^H`. -/
noncomputable def dictAtomDerivR (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  _root_.Matrix.vecMulVec (steeringVectorDeriv N_r (grid.rxGrid i))
    (star (steeringVector N_t (grid.txGrid j)))

/-- Entrywise evaluation of `PaperLib.Matrix.dictAtomDerivR`. -/
@[grind =]
theorem dictAtomDerivR_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtomDerivR N_r N_t R_r R_t grid i j m n =
      steeringVectorDeriv N_r (grid.rxGrid i) m *
        star (steeringVector N_t (grid.txGrid j) n) := by
  rfl

/-- Transmit-side first-order derivative dictionary atom
`D^t_{ij} = a_{N_r}(u^r_i) a'_{N_t}(u^t_j)^H`. -/
noncomputable def dictAtomDerivT (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) : _root_.Matrix (Fin N_r) (Fin N_t) ℂ :=
  _root_.Matrix.vecMulVec (steeringVector N_r (grid.rxGrid i))
    (star (steeringVectorDeriv N_t (grid.txGrid j)))

/-- Entrywise evaluation of `PaperLib.Matrix.dictAtomDerivT`. -/
@[grind =]
theorem dictAtomDerivT_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (i : Fin R_r) (j : Fin R_t) (m : Fin N_r) (n : Fin N_t) :
    dictAtomDerivT N_r N_t R_r R_t grid i j m n =
      steeringVector N_r (grid.rxGrid i) m *
        star (steeringVectorDeriv N_t (grid.txGrid j) n) := by
  rfl

/-! ### 4. Frobenius Normalization and Matched-Filter Evidence Map -/

/-- Frobenius-normalized matrix `‖H‖_F⁻¹ • H` over an `RCLike` field (equal to `0` when
`H = 0`). -/
noncomputable def normalizedChannel {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (H : _root_.Matrix m n 𝕜) : _root_.Matrix m n 𝕜 :=
  open scoped _root_.Matrix.Norms.Frobenius in
  (RCLike.ofReal ‖H‖⁻¹ : 𝕜) • H

/-- Entrywise evaluation of `PaperLib.Matrix.normalizedChannel`. -/
@[grind =]
theorem normalizedChannel_apply {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (H : _root_.Matrix m n 𝕜) (i : m) (j : n) :
    normalizedChannel H i j =
      (open scoped _root_.Matrix.Norms.Frobenius in (RCLike.ofReal ‖H‖⁻¹ : 𝕜) * H i j) := by
  rfl

/-- Normalizing the zero matrix produces the zero matrix. -/
@[simp]
theorem normalizedChannel_zero {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] :
    normalizedChannel (0 : _root_.Matrix m n 𝕜) = 0 := by
  unfold normalizedChannel
  exact smul_zero _

/-- Any nonzero matrix has unit Frobenius norm after `PaperLib.Matrix.normalizedChannel`. -/
theorem frobenius_norm_normalizedChannel {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    {H : _root_.Matrix m n 𝕜} (hH : H ≠ 0) :
    (open scoped _root_.Matrix.Norms.Frobenius in ‖normalizedChannel H‖) = 1 := by
  open scoped _root_.Matrix.Norms.Frobenius in
  have hpos : 0 < ‖H‖ := norm_pos_iff.mpr hH
  unfold normalizedChannel
  rw [norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Matched-filter evidence map `C_{ij} = tr(D_{ij}^H H)` over a direction grid. -/
noncomputable def evidenceMap (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : _root_.Matrix (Fin N_r) (Fin N_t) ℂ) : _root_.Matrix (Fin R_r) (Fin R_t) ℂ :=
  fun i j ↦ _root_.Matrix.trace ((dictAtom N_r N_t R_r R_t grid i j)ᴴ * H)

/-- Entrywise evaluation of `PaperLib.Matrix.evidenceMap`. -/
@[grind =]
theorem evidenceMap_apply (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H : _root_.Matrix (Fin N_r) (Fin N_t) ℂ) (i : Fin R_r) (j : Fin R_t) :
    evidenceMap N_r N_t R_r R_t grid H i j =
      _root_.Matrix.trace ((dictAtom N_r N_t R_r R_t grid i j)ᴴ * H) := by
  rfl

/-- `PaperLib.Matrix.evidenceMap` maps the zero matrix to zero. -/
@[simp]
theorem evidenceMap_zero (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t) :
    evidenceMap N_r N_t R_r R_t grid 0 = 0 := by
  ext i j
  simp [evidenceMap_apply, _root_.Matrix.mul_zero, _root_.Matrix.trace_zero]

/-- Additivity of `PaperLib.Matrix.evidenceMap` in the channel argument. -/
theorem evidenceMap_add (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (H₁ H₂ : _root_.Matrix (Fin N_r) (Fin N_t) ℂ) :
    evidenceMap N_r N_t R_r R_t grid (H₁ + H₂) =
      evidenceMap N_r N_t R_r R_t grid H₁ + evidenceMap N_r N_t R_r R_t grid H₂ := by
  ext i j
  simp [evidenceMap_apply, _root_.Matrix.mul_add, _root_.Matrix.trace_add]

/-- Complex homogeneity of `PaperLib.Matrix.evidenceMap` in the channel argument. -/
theorem evidenceMap_smul (N_r N_t R_r R_t : ℕ) (grid : DirectionGrid R_r R_t)
    (c : ℂ) (H : _root_.Matrix (Fin N_r) (Fin N_t) ℂ) :
    evidenceMap N_r N_t R_r R_t grid (c • H) = c • evidenceMap N_r N_t R_r R_t grid H := by
  ext i j
  simp [evidenceMap_apply, _root_.Matrix.mul_smul, _root_.Matrix.trace_smul]

/-! ### 5. One-Dimensional Matched-Filter Footprints and Footprint Matrices -/

/-- One-dimensional receive matched-filter footprint `b_r[i] = a_{N_r}(u^r_i)^H a_{N_r}(u_r)`. -/
noncomputable def receiveFootprint (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : ℝ) : Fin R_r → ℂ :=
  fun i ↦
    ∑ n : Fin N_r, star (steeringVector N_r (rxGrid i) n) * steeringVector N_r u_r n

/-- Entrywise evaluation of `PaperLib.Matrix.receiveFootprint`. -/
@[grind =]
theorem receiveFootprint_apply (N_r R_r : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : ℝ) (i : Fin R_r) :
    receiveFootprint N_r R_r rxGrid u_r i =
      ∑ n : Fin N_r, star (steeringVector N_r (rxGrid i) n) * steeringVector N_r u_r n := by
  rfl

/-- One-dimensional transmit matched-filter footprint
`b_t[j] = a_{N_t}(u^t_j)^H a_{N_t}(u_t)`. -/
noncomputable def transmitFootprint (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : ℝ) : Fin R_t → ℂ :=
  fun j ↦
    ∑ n : Fin N_t, star (steeringVector N_t (txGrid j) n) * steeringVector N_t u_t n

/-- Entrywise evaluation of `PaperLib.Matrix.transmitFootprint`. -/
@[grind =]
theorem transmitFootprint_apply (N_t R_t : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : ℝ) (j : Fin R_t) :
    transmitFootprint N_t R_t txGrid u_t j =
      ∑ n : Fin N_t, star (steeringVector N_t (txGrid j) n) * steeringVector N_t u_t n := by
  rfl

/-- Receive and transmit 1D footprints coincide as functions of the same array size, grid, and
spatial coordinate. -/
theorem receiveFootprint_eq_transmitFootprint (N R : ℕ) (axis : Fin R → ℝ) (u : ℝ) :
    receiveFootprint N R axis u = transmitFootprint N R axis u := by
  rfl

/-- Receive footprint matrix `B_r ∈ ℂ^{R_r × K}` whose `k`-th column is
`receiveFootprint N_r R_r rxGrid (u_r k)`. -/
noncomputable def footprintMatrixR (N_r R_r K : ℕ) (rxGrid : Fin R_r → ℝ)
    (u_r : Fin K → ℝ) : _root_.Matrix (Fin R_r) (Fin K) ℂ :=
  fun i k ↦ receiveFootprint N_r R_r rxGrid (u_r k) i

/-- Entrywise evaluation of `PaperLib.Matrix.footprintMatrixR`. -/
@[grind =]
theorem footprintMatrixR_apply (N_r R_r K : ℕ) (rxGrid : Fin R_r → ℝ) (u_r : Fin K → ℝ)
    (i : Fin R_r) (k : Fin K) :
    footprintMatrixR N_r R_r K rxGrid u_r i k =
      receiveFootprint N_r R_r rxGrid (u_r k) i := by
  rfl

/-- Transmit footprint matrix `B_t ∈ ℂ^{R_t × K}` whose `k`-th column is
`transmitFootprint N_t R_t txGrid (u_t k)`. -/
noncomputable def footprintMatrixT (N_t R_t K : ℕ) (txGrid : Fin R_t → ℝ)
    (u_t : Fin K → ℝ) : _root_.Matrix (Fin R_t) (Fin K) ℂ :=
  fun j k ↦ transmitFootprint N_t R_t txGrid (u_t k) j

/-- Entrywise evaluation of `PaperLib.Matrix.footprintMatrixT`. -/
@[grind =]
theorem footprintMatrixT_apply (N_t R_t K : ℕ) (txGrid : Fin R_t → ℝ) (u_t : Fin K → ℝ)
    (j : Fin R_t) (k : Fin K) :
    footprintMatrixT N_t R_t K txGrid u_t j k =
      transmitFootprint N_t R_t txGrid (u_t k) j := by
  rfl

/-! ### 6. Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate witness verifying `PaperLib.Matrix.PathEntry.ofCoords` coordinate recovery and
non-vanishing analytical channel reconstruction on a `2 × 2` array. -/
example :
    ∃ e : PathEntry,
      e.gain = 1 + Complex.I ∧
      e.rxCoord = 0 ∧
      e.txCoord = (1 : ℝ) / 2 ∧
      reconstructChannel 2 2 1 (fun _ ↦ e) =
        multipathChannel 2 2 1 (fun _ ↦ 1 + Complex.I) (fun _ ↦ 0) (fun _ ↦ (1 : ℝ) / 2) ∧
      reconstructChannel 2 2 1 (fun _ ↦ e) ≠ 0 := by
  let e := PathEntry.ofCoords (1 + Complex.I) 0 ((1 : ℝ) / 2)
  have hrx : e.rxCoord = 0 := by
    simp [e, PathEntry.rxCoord_eq_sin, effectiveAngle_eq_arcsin]
  have htx : e.txCoord = (1 : ℝ) / 2 := by
    simp only [e, PathEntry.txCoord_eq_sin, PathEntry.ofCoords_txAngle, effectiveAngle_eq_arcsin]
    exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hrec : reconstructChannel 2 2 1 (fun _ ↦ e) =
      multipathChannel 2 2 1 (fun _ ↦ 1 + Complex.I) (fun _ ↦ 0) (fun _ ↦ (1 : ℝ) / 2) := by
    ext i j
    rw [reconstructChannel_apply, multipathChannel_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrx, htx]
    dsimp only [e]
    rw [PathEntry.ofCoords_gain]
  refine ⟨e, PathEntry.ofCoords_gain _ _ _, hrx, htx, hrec, ?_⟩
  intro hzero
  have h00 : reconstructChannel 2 2 1 (fun _ ↦ e) 0 0 = 0 := by rw [hzero]; rfl
  rw [hrec, multipathChannel_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h00
  have hgain : (1 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hsteer : ∀ u : ℝ, steeringVector 2 u 0 ≠ 0 := by
    intro u h
    rw [steeringVector_apply] at h
    rcases mul_eq_zero.mp h with hsqrt | hexp
    · exact (inv_ne_zero (by positivity) : ((Real.sqrt (2 : ℕ) : ℝ)⁻¹) ≠ 0)
        (by exact_mod_cast hsqrt)
    · exact Complex.exp_ne_zero _ hexp
  exact absurd h00 (mul_ne_zero (mul_ne_zero hgain (hsteer 0)) (star_ne_zero.mpr (hsteer _)))

/-- Non-degenerate witness verifying uniform direction grid endpoints, unit Frobenius
normalization, and a nonzero matched-filter evidence map entry on a `2 × 2` grid. -/
example :
    ∃ (grid : DirectionGrid 2 2) (H : _root_.Matrix (Fin 2) (Fin 2) ℂ),
      grid = uniformDirectionGrid 2 2 ((1 : ℝ) / 2) ∧
      H = dictAtom 2 2 2 2 grid 0 0 ∧
      grid.rxGrid 0 = -((1 : ℝ) / 2) ∧
      grid.rxGrid 1 = (1 : ℝ) / 2 ∧
      (open scoped _root_.Matrix.Norms.Frobenius in ‖normalizedChannel H‖) = 1 ∧
      evidenceMap 2 2 2 2 grid H 0 0 ≠ 0 := by
  let grid := uniformDirectionGrid 2 2 ((1 : ℝ) / 2)
  let H := dictAtom 2 2 2 2 grid 0 0
  have hsteer : ∀ u : ℝ, steeringVector 2 u 0 ≠ 0 := by
    intro u h
    rw [steeringVector_apply] at h
    rcases mul_eq_zero.mp h with hsqrt | hexp
    · exact (inv_ne_zero (by positivity) : ((Real.sqrt (2 : ℕ) : ℝ)⁻¹) ≠ 0)
        (by exact_mod_cast hsqrt)
    · exact Complex.exp_ne_zero _ hexp
  have hH00_ne : H 0 0 ≠ 0 := by
    dsimp only [H]
    rw [dictAtom_apply]
    exact mul_ne_zero (hsteer _) (star_ne_zero.mpr (hsteer _))
  have hH_ne : H ≠ 0 := fun h0 ↦ hH00_ne (by rw [h0]; rfl)
  refine ⟨grid, H, rfl, rfl, ?_, ?_, frobenius_norm_normalizedChannel hH_ne, ?_⟩
  · dsimp only [grid]
    rw [uniformDirectionGrid_rxGrid]
    exact uniformGridAxis_zero_of_two_le (R := 2) (by decide) ((1 : ℝ) / 2)
  · dsimp only [grid]
    rw [uniformDirectionGrid_rxGrid]
    exact uniformGridAxis_last_of_two_le (R := 2) (by decide) ((1 : ℝ) / 2)
  · rw [evidenceMap_apply]
    change _root_.Matrix.trace (Hᴴ * H) ≠ 0
    have htr : _root_.Matrix.trace (Hᴴ * H) =
        ((∑ j : Fin 2, ∑ i : Fin 2, Complex.normSq (H i j) : ℝ) : ℂ) := by
      rw [_root_.Matrix.trace, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [_root_.Matrix.diag_apply, _root_.Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj]
    rw [htr]
    have hpos : 0 < ∑ j : Fin 2, ∑ i : Fin 2, Complex.normSq (H i j) := by
      have h00_pos : 0 < Complex.normSq (H 0 0) := Complex.normSq_pos.mpr hH00_ne
      have h0_le : Complex.normSq (H 0 0) ≤ ∑ i : Fin 2, Complex.normSq (H i 0) :=
        Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (H i 0)) (Finset.mem_univ 0)
      have hsum_le : ∑ i : Fin 2, Complex.normSq (H i 0) ≤
          ∑ j : Fin 2, ∑ i : Fin 2, Complex.normSq (H i j) :=
        Finset.single_le_sum
          (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (H i j))
          (Finset.mem_univ 0)
      linarith
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

end PaperLib.Matrix
