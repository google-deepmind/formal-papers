module

public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Stencil Lagrange and Periodic Trigonometric Cardinal Interpolation

This module develops two general spatial interpolation families for semi-Lagrangian schemes:
1. Arbitrary $q$-point centered/upwind polynomial Lagrange interpolation (`stencilLagrangeInterp`)
   on uniform infinite grids `x_i = i Δx`, unifying symmetric odd-width stencils and upwind-biased
   even-width stencils with Kronecker nodality, translation covariance, partition of unity, and
   exact polynomial reproduction up to degree `q - 1`.
2. Periodic $N$-point trigonometric cardinal and closed-form `Real.sinc` interpolation
   (`trigCardinalKernel`, `trigSincKernel`, `periodicTrigInterp`, `periodicTrigInterpOne`,
   `periodicTrigInterpShift`) on `[0, L]` with exact telescoping identities, sharp `±2π` totalized
   division singularity characterization, discrete Fourier orthogonality, exact trigonometric mode
   reproduction, unconditional discrete $\ell^2_{\Delta x}$ nonexpansiveness for all `N ≥ 1`, exact
   $\ell^2_{\Delta x}$ isometric invariance for odd `N`, and explicit Nyquist half-cell
   annihilation witnessing failure of isometric invariance for even `N = 2 M`.

## Main declarations

- **General stencil Lagrange interpolation**: `evenLagrangeStencilLeft`, `evenLagrangeStencilRight`,
  `centeredLagrangeStencil`, `centeredLagrangeStencil_def`, `card_centeredLagrangeStencil`,
  `mem_centeredLagrangeStencil_self`, `centeredLagrangeStencil_add_int`, `stencilLagrangeBasis`,
  `finsetLagrangeInterp`, `stencilLagrangeWeight`, `stencilLagrangeInterp`,
  `stencilLagrangeBasis_self`, `stencilLagrangeBasis_of_ne`,
  `finsetLagrangeInterp_uniformGridNode`, `stencilLagrangeWeight_zero_self`,
  `stencilLagrangeWeight_zero_of_ne`, `stencilLagrangeInterp_zero`,
  `finsetLagrangeInterp_linearComb`, `stencilLagrangeInterp_linearComb`,
  `sum_stencilLagrangeBasis_eq_one`, `finsetLagrangeInterp_const`,
  `sum_stencilLagrangeWeight_eq_one`, `stencilLagrangeInterp_const`,
  `stencilLagrangeBasis_image_add_int`, `finsetLagrangeInterp_image_add_int`,
  `stencilLagrangeWeight_add_int`, `stencilLagrangeInterp_add_int`,
  `finsetLagrangeInterp_eval_poly_eq`, `stencilLagrangeInterp_eval_poly_eq`.
- **Trigonometric cardinal and sinc kernels & periodic interpolants**: `trigCardinalKernel`,
  `trigCardinalKernel_def`, `trigSincKernel`, `trigSincKernel_def`, `contDiff_trigCardinalKernel`,
  `trigCardinalKernel_neg`, `trigCardinalKernel_add_two_pi`, `trigCardinalKernel_apply_zero`,
  `trigSincKernel_apply_zero`, `mul_sin_half_trigCardinalKernel_of_odd`,
  `mul_sin_half_trigCardinalKernel_of_even`, `sinc_half_pos_of_mem_Ioo`,
  `trigSincKernel_eq_trigCardinalKernel_of_mem_Ioo`, `trigCardinalKernel_two_pi`,
  `trigCardinalKernel_neg_two_pi`, `trigSincKernel_two_pi`, `trigSincKernel_neg_two_pi`,
  `periodicGridNode`, `periodicGridNodeOne`, `periodicTrigInterp`, `periodicTrigInterpOne`,
  `periodicTrigInterpOne_eq_sub_div`, `periodicTrigInterpOne_eq_sum_trigSincKernel`,
  `sum_exp_two_pi_I_mul_div`, `sum_cos_two_pi_mul_div`, `sum_sin_two_pi_mul_div`,
  `trigCardinalKernel_two_pi_sub_div`, `trigSincKernel_two_pi_sub_div`,
  `periodicTrigInterp_periodicGridNode`, `periodicTrigInterpOne_periodicGridNodeOne`,
  `periodicTrigInterp_linearComb`, `periodicTrigInterpOne_linearComb`,
  `periodicTrigInterp_add_period`, `periodicTrigInterpOne_add_period`,
  `periodicTrigInterp_cos_of_odd`, `periodicTrigInterp_sin_of_odd`,
  `periodicTrigInterp_cos_of_even`, `periodicTrigInterp_sin_of_even`,
  `sin_nyquist_periodicGridNode_two_mul`, `periodicTrigInterp_sin_nyquist_two_mul`,
  `periodicTrigInterp_const`, `periodicTrigInterpOne_const`.
- **Constant-shift periodic trigonometric $\ell^2_{\Delta x}$ stability**:
  `periodicTrigInterpShift`, `isPeriodicL2Isometry_periodicTrigInterpShift_of_odd`,
  `isPeriodicL2NonExpansive_periodicTrigInterpShift`,
  `periodicTrigInterpShift_two_mul_half_cell_alternating`,
  `not_isPeriodicL2Isometry_periodicTrigInterpShift_two_mul`.

## References

* Nils Schild, Mario Raeth, Klaus Hallatschek, Katharina Kormann, *Convergence of splitting
  methods on rotating grids for the magnetized Vlasov equation*, arXiv:2406.09941 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace NumericalAnalysis

/-! ### Part 1: General Stencil Lagrange Interpolation -/

section GeneralStencilLagrange

/-- Left-biased `2m`-point integer stencil `{j - m, ..., j + m - 1}` around base node `j`. -/
def evenLagrangeStencilLeft (m : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc (j - (m : ℤ)) (j + (m : ℤ) - 1)

lemma evenLagrangeStencilLeft_apply (m : ℕ) (j : ℤ) :
    evenLagrangeStencilLeft m j = Finset.Icc (j - (m : ℤ)) (j + (m : ℤ) - 1) := rfl

/-- Right-biased `2m`-point integer stencil `{j - m + 1, ..., j + m}` around base node `j`. -/
def evenLagrangeStencilRight (m : ℕ) (j : ℤ) : Finset ℤ :=
  Finset.Icc (j - (m : ℤ) + 1) (j + (m : ℤ))

lemma evenLagrangeStencilRight_apply (m : ℕ) (j : ℤ) :
    evenLagrangeStencilRight m j = Finset.Icc (j - (m : ℤ) + 1) (j + (m : ℤ)) := rfl

/-- Centered/upwind `q`-point Lagrange stencil around grid index `j` for displacement `α`:
empty when `q = 0`, symmetric `{j - ⌊q/2⌋, ..., j + ⌊q/2⌋}` when `q` is odd, and left- or
right-biased according to the sign of `α` when `q` is positive even. -/
def centeredLagrangeStencil (q : ℕ) (j : ℤ) (α : ℝ) : Finset ℤ :=
  if q = 0 then ∅
  else if Odd q then Finset.Icc (j - ((q / 2 : ℕ) : ℤ)) (j + ((q / 2 : ℕ) : ℤ))
  else if α ≤ 0 then evenLagrangeStencilLeft (q / 2) j
  else evenLagrangeStencilRight (q / 2) j

lemma centeredLagrangeStencil_def (q : ℕ) (j : ℤ) (α : ℝ) :
    centeredLagrangeStencil q j α =
      if q = 0 then ∅
      else if Odd q then Finset.Icc (j - ((q / 2 : ℕ) : ℤ)) (j + ((q / 2 : ℕ) : ℤ))
      else if α ≤ 0 then evenLagrangeStencilLeft (q / 2) j
      else evenLagrangeStencilRight (q / 2) j := rfl

@[simp, grind =] lemma centeredLagrangeStencil_zero (j : ℤ) (α : ℝ) :
    centeredLagrangeStencil 0 j α = ∅ := rfl

/-- For every `1 ≤ q`, `centeredLagrangeStencil q j α` has exact cardinality `q`. -/
theorem card_centeredLagrangeStencil {q : ℕ} (hq : 1 ≤ q) (j : ℤ) (α : ℝ) :
    (centeredLagrangeStencil q j α).card = q := by
  have hq0 : q ≠ 0 := by omega
  simp only [centeredLagrangeStencil, hq0, ↓reduceIte, evenLagrangeStencilLeft_apply,
    evenLagrangeStencilRight_apply]
  split_ifs with hodd
  · obtain ⟨m, rfl⟩ := hodd; rw [Int.card_Icc]; omega
  · have heven : q % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact h0
      · exact False.elim (hodd (Nat.odd_iff.mpr h1))
    rw [Int.card_Icc]; omega
  · have heven : q % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact h0
      · exact False.elim (hodd (Nat.odd_iff.mpr h1))
    rw [Int.card_Icc]; omega

/-- For every `1 ≤ q`, the base index `j` belongs to `centeredLagrangeStencil q j α`. -/
theorem mem_centeredLagrangeStencil_self {q : ℕ} (hq : 1 ≤ q) (j : ℤ) (α : ℝ) :
    j ∈ centeredLagrangeStencil q j α := by
  have hq0 : q ≠ 0 := by omega
  simp only [centeredLagrangeStencil, hq0, ↓reduceIte, evenLagrangeStencilLeft_apply,
    evenLagrangeStencilRight_apply]
  split_ifs with hodd <;> rw [Finset.mem_Icc]
  · omega
  · rcases eq_or_ne q 1 with rfl | hne
    · exact False.elim (hodd odd_one)
    · omega
  · rcases eq_or_ne q 1 with rfl | hne
    · exact False.elim (hodd odd_one)
    · omega

private lemma Icc_add_right_image (a b k : ℤ) :
    Finset.Icc (a + k) (b + k) = (Finset.Icc a b).image (· + k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_image]
  exact ⟨fun hx ↦ ⟨x - k, by omega, by omega⟩, fun ⟨y, hy, hxy⟩ ↦ by omega⟩

/-- Integer shift covariance `S_{q, j + k}(α) = S_{q, j}(α) + k` of `centeredLagrangeStencil`. -/
theorem centeredLagrangeStencil_add_int (q : ℕ) (j k : ℤ) (α : ℝ) :
    centeredLagrangeStencil q (j + k) α = (centeredLagrangeStencil q j α).image (· + k) := by
  unfold centeredLagrangeStencil
  split_ifs
  · simp
  · rw [show j + k - ((q / 2 : ℕ) : ℤ) = (j - ((q / 2 : ℕ) : ℤ)) + k by ring,
      show j + k + ((q / 2 : ℕ) : ℤ) = (j + ((q / 2 : ℕ) : ℤ)) + k by ring]
    exact Icc_add_right_image _ _ k
  · simp only [evenLagrangeStencilLeft_apply]
    rw [show j + k - ((q / 2 : ℕ) : ℤ) = (j - ((q / 2 : ℕ) : ℤ)) + k by ring,
      show j + k + ((q / 2 : ℕ) : ℤ) - 1 = (j + ((q / 2 : ℕ) : ℤ) - 1) + k by ring]
    exact Icc_add_right_image _ _ k
  · simp only [evenLagrangeStencilRight_apply]
    rw [show j + k - ((q / 2 : ℕ) : ℤ) + 1 = (j - ((q / 2 : ℕ) : ℤ) + 1) + k by ring,
      show j + k + ((q / 2 : ℕ) : ℤ) = (j + ((q / 2 : ℕ) : ℤ)) + k by ring]
    exact Icc_add_right_image _ _ k

/-- Lagrange cardinal basis polynomial for index `i` on finite integer stencil `S` with uniform
grid spacing `dx`, evaluated at `x : ℝ`. -/
def stencilLagrangeBasis (dx : ℝ) (S : Finset ℤ) (i : ℤ) (x : ℝ) : ℝ :=
  (Lagrange.basis S (uniformGridNode dx) i).eval x

@[simp, grind =] lemma stencilLagrangeBasis_apply (dx : ℝ) (S : Finset ℤ) (i : ℤ) (x : ℝ) :
    stencilLagrangeBasis dx S i x = (Lagrange.basis S (uniformGridNode dx) i).eval x := rfl

/-- Finite-stencil Lagrange interpolant `∑_{i ∈ S} ℓ_{S, i}(x) V_i` on uniform spacing `dx`. -/
def finsetLagrangeInterp (dx : ℝ) (S : Finset ℤ) (V : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ S, stencilLagrangeBasis dx S i x * V i

@[simp, grind =] lemma finsetLagrangeInterp_apply (dx : ℝ) (S : Finset ℤ) (V : ℤ → ℝ) (x : ℝ) :
    finsetLagrangeInterp dx S V x = ∑ i ∈ S, stencilLagrangeBasis dx S i x * V i := rfl

/-- Weight `w_{q, j, i}(α) = ℓ_{S_{q, j}(α), i}(x_j + α)` of the `q`-point centered/upwind
Lagrange interpolator around node `j` at displacement `α`. -/
def stencilLagrangeWeight (dx : ℝ) (q : ℕ) (j i : ℤ) (α : ℝ) : ℝ :=
  stencilLagrangeBasis dx (centeredLagrangeStencil q j α) i (uniformGridNode dx j + α)

@[simp, grind =] lemma stencilLagrangeWeight_apply (dx : ℝ) (q : ℕ) (j i : ℤ) (α : ℝ) :
    stencilLagrangeWeight dx q j i α =
      stencilLagrangeBasis dx (centeredLagrangeStencil q j α) i (uniformGridNode dx j + α) := rfl

/-- General `q`-point centered/upwind stencil Lagrange interpolator evaluating the polynomial
interpolant on `centeredLagrangeStencil q j α` at `x_j + α`. -/
def stencilLagrangeInterp (dx : ℝ) (q : ℕ) (V : ℤ → ℝ) (j : ℤ) (α : ℝ) : ℝ :=
  finsetLagrangeInterp dx (centeredLagrangeStencil q j α) V (uniformGridNode dx j + α)

@[simp, grind =] lemma stencilLagrangeInterp_apply (dx : ℝ) (q : ℕ) (V : ℤ → ℝ) (j : ℤ) (α : ℝ) :
    stencilLagrangeInterp dx q V j α =
      finsetLagrangeInterp dx (centeredLagrangeStencil q j α) V (uniformGridNode dx j + α) := rfl

private lemma finsetLagrangeInterp_eq_eval_interpolate (dx : ℝ) (S : Finset ℤ) (V : ℤ → ℝ)
    (x : ℝ) :
    finsetLagrangeInterp dx S V x = (Lagrange.interpolate S (uniformGridNode dx) V).eval x := by
  rw [finsetLagrangeInterp_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, stencilLagrangeBasis_apply, mul_comm]

/-- Self-node Kronecker property `ℓ_{S, i}(x_i) = 1` for `i ∈ S` when `dx ≠ 0`. -/
theorem stencilLagrangeBasis_self {dx : ℝ} (hdx : dx ≠ 0) {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    stencilLagrangeBasis dx S i (uniformGridNode dx i) = 1 :=
  Lagrange.eval_basis_self (uniformGridNode_injective hdx).injOn hi

/-- Distinct-node Kronecker property `ℓ_{S, i}(x_k) = 0` for `i ≠ k` and `k ∈ S`. -/
theorem stencilLagrangeBasis_of_ne {dx : ℝ} {S : Finset ℤ} {i k : ℤ} (hik : i ≠ k)
    (hk : k ∈ S) :
    stencilLagrangeBasis dx S i (uniformGridNode dx k) = 0 :=
  Lagrange.eval_basis_of_ne hik hk

/-- Nodality of `finsetLagrangeInterp` at every stencil node `i ∈ S` when `dx ≠ 0`. -/
theorem finsetLagrangeInterp_uniformGridNode {dx : ℝ} (hdx : dx ≠ 0) {S : Finset ℤ} (V : ℤ → ℝ)
    {i : ℤ} (hi : i ∈ S) :
    finsetLagrangeInterp dx S V (uniformGridNode dx i) = V i := by
  rw [finsetLagrangeInterp_eq_eval_interpolate]
  exact Lagrange.eval_interpolate_at_node V (uniformGridNode_injective hdx).injOn hi

/-- At zero displacement `α = 0`, the self-weight `w_{q, j, j}(0)` equals `1` (`dx ≠ 0`,
`1 ≤ q`). -/
theorem stencilLagrangeWeight_zero_self {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q) (j : ℤ) :
    stencilLagrangeWeight dx q j j 0 = 1 := by
  rw [stencilLagrangeWeight_apply, add_zero]
  exact stencilLagrangeBasis_self hdx (mem_centeredLagrangeStencil_self hq j 0)

/-- At zero displacement `α = 0`, every off-center weight `w_{q, j, i}(0)` with `i ≠ j` vanishes
(`1 ≤ q`). -/
theorem stencilLagrangeWeight_zero_of_ne {dx : ℝ} {q : ℕ} (hq : 1 ≤ q) {j i : ℤ} (hij : i ≠ j) :
    stencilLagrangeWeight dx q j i 0 = 0 := by
  rw [stencilLagrangeWeight_apply, add_zero]
  exact stencilLagrangeBasis_of_ne hij (mem_centeredLagrangeStencil_self hq j 0)

/-- Nodality `stencilLagrangeInterp dx q V j 0 = V j` at zero displacement (`dx ≠ 0`, `1 ≤ q`). -/
theorem stencilLagrangeInterp_zero {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q) (V : ℤ → ℝ)
    (j : ℤ) :
    stencilLagrangeInterp dx q V j 0 = V j := by
  rw [stencilLagrangeInterp_apply, add_zero]
  exact finsetLagrangeInterp_uniformGridNode hdx V (mem_centeredLagrangeStencil_self hq j 0)

/-- Linearity of `finsetLagrangeInterp` with respect to grid data `a • U + b • V`. -/
theorem finsetLagrangeInterp_linearComb (dx : ℝ) (S : Finset ℤ) (a b : ℝ) (U V : ℤ → ℝ) (x : ℝ) :
    finsetLagrangeInterp dx S (a • U + b • V) x =
      a * finsetLagrangeInterp dx S U x + b * finsetLagrangeInterp dx S V x := by
  simp only [finsetLagrangeInterp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `stencilLagrangeInterp` with respect to grid data `a • U + b • V`. -/
theorem stencilLagrangeInterp_linearComb (dx : ℝ) (q : ℕ) (a b : ℝ) (U V : ℤ → ℝ) (j : ℤ)
    (α : ℝ) :
    stencilLagrangeInterp dx q (a • U + b • V) j α =
      a * stencilLagrangeInterp dx q U j α + b * stencilLagrangeInterp dx q V j α :=
  finsetLagrangeInterp_linearComb dx (centeredLagrangeStencil q j α) a b U V
    (uniformGridNode dx j + α)

/-- Partition of unity `∑_{i ∈ S} ℓ_{S, i}(x) = 1` on any nonempty stencil `S` when `dx ≠ 0`. -/
theorem sum_stencilLagrangeBasis_eq_one {dx : ℝ} (hdx : dx ≠ 0) {S : Finset ℤ} (hS : S.Nonempty)
    (x : ℝ) :
    ∑ i ∈ S, stencilLagrangeBasis dx S i x = 1 := by
  simp_rw [stencilLagrangeBasis_apply, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (uniformGridNode_injective hdx).injOn hS, Polynomial.eval_one]

/-- Constant preservation of `finsetLagrangeInterp` on any nonempty stencil `S` when `dx ≠ 0`. -/
theorem finsetLagrangeInterp_const {dx : ℝ} (hdx : dx ≠ 0) {S : Finset ℤ} (hS : S.Nonempty)
    (c x : ℝ) :
    finsetLagrangeInterp dx S (fun _ ↦ c) x = c := by
  rw [finsetLagrangeInterp_apply, ← Finset.sum_mul, sum_stencilLagrangeBasis_eq_one hdx hS,
    one_mul]

/-- Partition of unity `∑_{i ∈ S_{q, j}(α)} w_{q, j, i}(α) = 1` when `dx ≠ 0` and `1 ≤ q`. -/
theorem sum_stencilLagrangeWeight_eq_one {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q) (j : ℤ)
    (α : ℝ) :
    ∑ i ∈ centeredLagrangeStencil q j α, stencilLagrangeWeight dx q j i α = 1 :=
  sum_stencilLagrangeBasis_eq_one hdx ⟨j, mem_centeredLagrangeStencil_self hq j α⟩ _

/-- Constant preservation of `stencilLagrangeInterp` when `dx ≠ 0` and `1 ≤ q`. -/
theorem stencilLagrangeInterp_const {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q) (c : ℝ) (j : ℤ)
    (α : ℝ) :
    stencilLagrangeInterp dx q (fun _ ↦ c) j α = c :=
  finsetLagrangeInterp_const hdx ⟨j, mem_centeredLagrangeStencil_self hq j α⟩ c _

/-- Translation invariance of `stencilLagrangeBasis` under simultaneous integer shift of stencil,
node index, and evaluation point by `k * dx`. -/
theorem stencilLagrangeBasis_image_add_int (dx : ℝ) (S : Finset ℤ) (i k : ℤ) (x : ℝ) :
    stencilLagrangeBasis dx (S.image (· + k)) (i + k) (x + (k : ℝ) * dx) =
      stencilLagrangeBasis dx S i x := by
  have hinj : Function.Injective (· + k : ℤ → ℤ) := add_left_injective k
  have herase : (S.image (· + k)).erase (i + k) = (S.erase i).image (· + k) := by
    ext m; simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hne, r, hr, hrm⟩ ↦ ⟨r, ⟨fun hri ↦ hne (by omega), hr⟩, hrm⟩,
      fun ⟨r, ⟨hri, hr⟩, hrm⟩ ↦ ⟨fun hmk ↦ hri (by omega), r, hr, hrm⟩⟩
  simp only [stencilLagrangeBasis_apply, Lagrange.basis, Polynomial.eval_prod, herase,
    Finset.prod_image hinj.injOn]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, uniformGridNode_add]
  congr 1 <;> ring

/-- Integer shift covariance of `finsetLagrangeInterp`. -/
theorem finsetLagrangeInterp_image_add_int (dx : ℝ) (S : Finset ℤ) (V : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    finsetLagrangeInterp dx (S.image (· + k)) V (x + (k : ℝ) * dx) =
      finsetLagrangeInterp dx S (fun i ↦ V (i + k)) x := by
  rw [finsetLagrangeInterp_apply, Finset.sum_image (add_left_injective k).injOn,
    finsetLagrangeInterp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [stencilLagrangeBasis_image_add_int]

/-- Integer shift invariance `w_{q, j + k, i + k}(α) = w_{q, j, i}(α)` of
`stencilLagrangeWeight`. -/
theorem stencilLagrangeWeight_add_int (dx : ℝ) (q : ℕ) (j i k : ℤ) (α : ℝ) :
    stencilLagrangeWeight dx q (j + k) (i + k) α = stencilLagrangeWeight dx q j i α := by
  rw [stencilLagrangeWeight_apply, centeredLagrangeStencil_add_int, uniformGridNode_add,
    show uniformGridNode dx j + (k : ℝ) * dx + α = (uniformGridNode dx j + α) + (k : ℝ) * dx by
      ring,
    stencilLagrangeBasis_image_add_int, stencilLagrangeWeight_apply]

/-- Integer shift covariance `ℐ_q[V](j + k, α) = ℐ_q[τ_k V](j, α)` of `stencilLagrangeInterp`. -/
theorem stencilLagrangeInterp_add_int (dx : ℝ) (q : ℕ) (V : ℤ → ℝ) (j k : ℤ) (α : ℝ) :
    stencilLagrangeInterp dx q V (j + k) α =
      stencilLagrangeInterp dx q (fun i ↦ V (i + k)) j α := by
  rw [stencilLagrangeInterp_apply, centeredLagrangeStencil_add_int, uniformGridNode_add,
    show uniformGridNode dx j + (k : ℝ) * dx + α = (uniformGridNode dx j + α) + (k : ℝ) * dx by
      ring,
    finsetLagrangeInterp_image_add_int, stencilLagrangeInterp_apply]

/-- Exact reproduction of any polynomial `P : ℝ[X]` of degree `< S.card` by
`finsetLagrangeInterp dx S` when `dx ≠ 0`. -/
theorem finsetLagrangeInterp_eval_poly_eq {dx : ℝ} (hdx : dx ≠ 0) {S : Finset ℤ} {P : ℝ[X]}
    (hdeg : P.degree < S.card) (x : ℝ) :
    finsetLagrangeInterp dx S (sampleUniformGrid dx (fun y ↦ P.eval y)) x = P.eval x := by
  rw [finsetLagrangeInterp_eq_eval_interpolate]
  have hfun : sampleUniformGrid dx (fun y ↦ P.eval y) = fun i ↦ P.eval (uniformGridNode dx i) := by
    ext i; rw [sampleUniformGrid_apply]
  rw [hfun, ← Lagrange.eq_interpolate (uniformGridNode_injective hdx).injOn hdeg]

/-- Exact polynomial reproduction up to degree `q - 1` by `stencilLagrangeInterp dx q` when
`dx ≠ 0` and `1 ≤ q`. -/
theorem stencilLagrangeInterp_eval_poly_eq {dx : ℝ} (hdx : dx ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    {P : ℝ[X]} (hdeg : P.degree ≤ ((q - 1 : ℕ) : WithBot ℕ)) (j : ℤ) (α : ℝ) :
    stencilLagrangeInterp dx q (sampleUniformGrid dx (fun y ↦ P.eval y)) j α =
      P.eval (uniformGridNode dx j + α) := by
  rw [stencilLagrangeInterp_apply]
  refine finsetLagrangeInterp_eval_poly_eq hdx (hdeg.trans_lt ?_) _
  rw [card_centeredLagrangeStencil hq j α, Nat.cast_withBot]
  exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hq zero_lt_one)

end GeneralStencilLagrange

/-! ### Part 2: Trigonometric Cardinal and Sinc Kernels and Periodic Spectral Interpolation -/

section TrigCardinalAndSinc

/-- Periodic `N`-point trigonometric cardinal kernel `D_N(θ)` (`0` when `N = 0`, normalized
Dirichlet cosine sum when `N` is odd, and symmetric half-weighted Nyquist cosine sum when `N` is
positive even). -/
def trigCardinalKernel (N : ℕ) (θ : ℝ) : ℝ :=
  if N = 0 then 0
  else if Odd N then
    (1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2), Real.cos ((k : ℝ) * θ)) / (N : ℝ)
  else
    (1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2 - 1), Real.cos ((k : ℝ) * θ) +
      Real.cos (((N / 2 : ℕ) : ℝ) * θ)) / (N : ℝ)

lemma trigCardinalKernel_def (N : ℕ) (θ : ℝ) :
    trigCardinalKernel N θ =
      if N = 0 then 0
      else if Odd N then
        (1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2), Real.cos ((k : ℝ) * θ)) / (N : ℝ)
      else
        (1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2 - 1), Real.cos ((k : ℝ) * θ) +
          Real.cos (((N / 2 : ℕ) : ℝ) * θ)) / (N : ℝ) := rfl

@[simp, grind =] lemma trigCardinalKernel_zero (θ : ℝ) : trigCardinalKernel 0 θ = 0 := rfl

/-- Closed-form `Real.sinc` trigonometric kernel `K_N^{\mathrm{sinc}}(θ)` (`0` when `N = 0`,
`sinc(N θ / 2) / sinc(θ / 2)` when `N` is odd, and multiplied by `cos(θ / 2)` when `N` is
positive even). -/
def trigSincKernel (N : ℕ) (θ : ℝ) : ℝ :=
  if N = 0 then 0
  else if Odd N then
    Real.sinc ((N : ℝ) * θ / 2) / Real.sinc (θ / 2)
  else
    (Real.sinc ((N : ℝ) * θ / 2) / Real.sinc (θ / 2)) * Real.cos (θ / 2)

lemma trigSincKernel_def (N : ℕ) (θ : ℝ) :
    trigSincKernel N θ =
      if N = 0 then 0
      else if Odd N then
        Real.sinc ((N : ℝ) * θ / 2) / Real.sinc (θ / 2)
      else
        (Real.sinc ((N : ℝ) * θ / 2) / Real.sinc (θ / 2)) * Real.cos (θ / 2) := rfl

@[simp, grind =] lemma trigSincKernel_zero (θ : ℝ) : trigSincKernel 0 θ = 0 := rfl

/-- Smoothness (`C^n` for arbitrary `n : WithTop ℕ∞`, including `⊤`) of `trigCardinalKernel N`. -/
theorem contDiff_trigCardinalKernel (N : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (trigCardinalKernel N) := by
  unfold trigCardinalKernel
  split_ifs
  · exact contDiff_const
  · refine (contDiff_const.add (contDiff_const.mul (ContDiff.sum fun _ _ ↦ ?_))).div_const _
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · refine ((contDiff_const.add (contDiff_const.mul (ContDiff.sum fun _ _ ↦ ?_))).add
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- Even parity `D_N(-θ) = D_N(θ)` of `trigCardinalKernel`. -/
theorem trigCardinalKernel_neg (N : ℕ) (θ : ℝ) :
    trigCardinalKernel N (-θ) = trigCardinalKernel N θ := by
  unfold trigCardinalKernel; split_ifs <;> simp [mul_neg, Real.cos_neg]

/-- `2π`-periodicity `D_N(θ + 2π) = D_N(θ)` of `trigCardinalKernel`. -/
theorem trigCardinalKernel_add_two_pi (N : ℕ) (θ : ℝ) :
    trigCardinalKernel N (θ + 2 * Real.pi) = trigCardinalKernel N θ := by
  have hcos : ∀ k : ℕ, Real.cos ((k : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((k : ℝ) * θ) := fun k ↦ by
    rw [show (k : ℝ) * (θ + 2 * Real.pi) = (k : ℝ) * θ + (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_add_nat_mul_two_pi ((k : ℝ) * θ) k
  unfold trigCardinalKernel; split_ifs <;> simp [hcos]

/-- Normalization `D_N(0) = 1` for every `1 ≤ N`. -/
theorem trigCardinalKernel_apply_zero {N : ℕ} (hN : 1 ≤ N) : trigCardinalKernel N 0 = 1 := by
  have hN0 : N ≠ 0 := by omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  unfold trigCardinalKernel
  simp only [hN0, ↓reduceIte, mul_zero, Real.cos_zero, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one]
  split_ifs with hodd
  · obtain ⟨m, rfl⟩ := hodd
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, show m + 1 - 1 = m by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    field_simp; ring
  · have heven : N % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
      · exact h0
      · exact False.elim (hodd (Nat.odd_iff.mpr h1))
    have hN2 : 1 ≤ N / 2 := by omega
    have h2mR : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : 2 * (N / 2) = N)
    rw [show N / 2 - 1 + 1 - 1 = N / 2 - 1 by omega, Nat.cast_sub hN2, Nat.cast_one,
      div_eq_one_iff_eq hNR]
    linarith

/-- Normalization `K_N^{\mathrm{sinc}}(0) = 1` for every `1 ≤ N`. -/
theorem trigSincKernel_apply_zero {N : ℕ} (hN : 1 ≤ N) : trigSincKernel N 0 = 1 := by
  have hN0 : N ≠ 0 := by omega
  unfold trigSincKernel; simp [hN0]

private lemma sin_half_mul_one_add_two_sum_cos (m : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * (1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * θ)) =
      Real.sin (((m : ℝ) + 1 / 2) * θ) := by
  induction m with
  | zero =>
    have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    rw [hemp, Finset.sum_empty]; simp only [mul_zero, add_zero, mul_one, Nat.cast_zero, zero_add]
    congr 1; ring
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have htrig : 2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (θ / 2) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((m : ℝ) + 1 / 2) * θ) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ / 2 by push_cast; ring,
        show ((m : ℝ) + 1 / 2) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ / 2 by push_cast; ring,
        Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Exact telescoping identity `N sin(θ / 2) D_N(θ) = sin(N θ / 2)` for odd `N`. -/
theorem mul_sin_half_trigCardinalKernel_of_odd {N : ℕ} (hodd : Odd N) (θ : ℝ) :
    (N : ℝ) * Real.sin (θ / 2) * trigCardinalKernel N θ = Real.sin ((N : ℝ) * θ / 2) := by
  have hN0 : N ≠ 0 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  unfold trigCardinalKernel; simp only [hN0, hodd, ↓reduceIte]
  rw [show (N : ℝ) * Real.sin (θ / 2) *
      ((1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2), Real.cos ((k : ℝ) * θ)) / (N : ℝ)) =
      Real.sin (θ / 2) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (N / 2), Real.cos ((k : ℝ) * θ)) by
    field_simp, sin_half_mul_one_add_two_sum_cos]
  obtain ⟨m, rfl⟩ := hodd
  rw [show (2 * m + 1) / 2 = m by omega]
  congr 1; push_cast; ring

/-- Exact telescoping identity `N sin(θ / 2) D_N(θ) = sin(N θ / 2) cos(θ / 2)` for even `N`. -/
theorem mul_sin_half_trigCardinalKernel_of_even {N : ℕ} (heven : Even N) (θ : ℝ) :
    (N : ℝ) * Real.sin (θ / 2) * trigCardinalKernel N θ =
      Real.sin ((N : ℝ) * θ / 2) * Real.cos (θ / 2) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hodd : ¬ Odd N := Nat.not_odd_iff_even.mpr heven
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hdiv : N / 2 = m := by omega
  have hN2mR : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : N = 2 * m)
  unfold trigCardinalKernel; simp only [hN0, hodd, ↓reduceIte, hdiv]
  rw [show (N : ℝ) * Real.sin (θ / 2) *
      ((1 + 2 * ∑ k ∈ Finset.Icc 1 (m - 1), Real.cos ((k : ℝ) * θ) +
        Real.cos ((m : ℝ) * θ)) / (N : ℝ)) =
      Real.sin (θ / 2) * (1 + 2 * ∑ k ∈ Finset.Icc 1 (m - 1), Real.cos ((k : ℝ) * θ)) +
        Real.sin (θ / 2) * Real.cos ((m : ℝ) * θ) by field_simp,
    sin_half_mul_one_add_two_sum_cos,
    show (((m - 1 : ℕ) : ℝ) + 1 / 2) * θ = (m : ℝ) * θ - θ / 2 by
      rw [Nat.cast_sub hm1, Nat.cast_one]; ring,
    show (N : ℝ) * θ / 2 = (m : ℝ) * θ by rw [hN2mR]; ring, Real.sin_sub]
  ring

/-- Strict positivity `0 < sinc(θ / 2)` for all `θ ∈ (-2π, 2π)`. -/
theorem sinc_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi)) :
    0 < Real.sinc (θ / 2) :=
  Real.sinc_pos (abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)

/-- Exact pointwise agreement `K_N^{\mathrm{sinc}}(θ) = D_N(θ)` across `θ ∈ (-2π, 2π)`. -/
theorem trigSincKernel_eq_trigCardinalKernel_of_mem_Ioo (N : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi)) :
    trigSincKernel N θ = trigCardinalKernel N θ := by
  rcases eq_or_ne N 0 with rfl | hN0
  · rfl
  have hN1 : 1 ≤ N := by omega
  rcases eq_or_ne θ 0 with rfl | hθ0
  · rw [trigSincKernel_apply_zero hN1, trigCardinalKernel_apply_zero hN1]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hhalf0 : θ / 2 ≠ 0 := div_ne_zero hθ0 two_ne_zero
  have hNhalf0 : (N : ℝ) * θ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hNR hθ0) two_ne_zero
  have hsinc_pos : 0 < Real.sinc (θ / 2) := sinc_half_pos_of_mem_Ioo hθ
  have hsin0 : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    have hs0 : Real.sinc (θ / 2) = 0 := by rw [Real.sinc_of_ne_zero hhalf0, h0, zero_div]
    linarith
  have hquot : Real.sinc ((N : ℝ) * θ / 2) / Real.sinc (θ / 2) =
      Real.sin ((N : ℝ) * θ / 2) / ((N : ℝ) * Real.sin (θ / 2)) := by
    rw [Real.sinc_of_ne_zero hNhalf0, Real.sinc_of_ne_zero hhalf0]; field_simp
  by_cases hodd : Odd N
  · unfold trigSincKernel; simp only [hN0, hodd, ↓reduceIte]
    rw [hquot, div_eq_iff (mul_ne_zero hNR hsin0)]
    linear_combination (mul_sin_half_trigCardinalKernel_of_odd hodd θ).symm
  · have heven : Even N := Nat.not_odd_iff_even.mp hodd
    unfold trigSincKernel; simp only [hN0, hodd, ↓reduceIte]
    rw [hquot, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hNR hsin0)]
    linear_combination (mul_sin_half_trigCardinalKernel_of_even heven θ).symm

/-- At `θ = 2π`, the smooth cardinal kernel evaluates to `1` (`1 ≤ N`). -/
theorem trigCardinalKernel_two_pi {N : ℕ} (hN : 1 ≤ N) :
    trigCardinalKernel N (2 * Real.pi) = 1 := by
  rw [← zero_add (2 * Real.pi), trigCardinalKernel_add_two_pi, trigCardinalKernel_apply_zero hN]

/-- At `θ = -2π`, the smooth cardinal kernel evaluates to `1` (`1 ≤ N`). -/
theorem trigCardinalKernel_neg_two_pi {N : ℕ} (hN : 1 ≤ N) :
    trigCardinalKernel N (-2 * Real.pi) = 1 := by
  rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, trigCardinalKernel_neg,
    trigCardinalKernel_two_pi hN]

/-- At `θ = 2π`, `sinc(θ / 2) = sinc(π) = 0`, so totalized real division yields
`trigSincKernel N (2π) = 0` (contrasting with `trigCardinalKernel N (2π) = 1` for `1 ≤ N`). -/
theorem trigSincKernel_two_pi (N : ℕ) : trigSincKernel N (2 * Real.pi) = 0 := by
  have hsinc_pi : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  unfold trigSincKernel
  rw [mul_div_cancel_left₀ Real.pi two_ne_zero, hsinc_pi]
  split_ifs <;> simp

/-- At `θ = -2π`, totalized real division yields `trigSincKernel N (-2π) = 0`. -/
theorem trigSincKernel_neg_two_pi (N : ℕ) : trigSincKernel N (-2 * Real.pi) = 0 := by
  have hsinc_neg_pi : Real.sinc (-2 * Real.pi / 2) = 0 := by
    rw [show -2 * Real.pi / 2 = -Real.pi by ring, Real.sinc_neg,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  unfold trigSincKernel
  rw [hsinc_neg_pi]
  split_ifs <;> simp

/-- Zero-based `N`-point periodic grid node `x_j = j (L / N)` on `[0, L)`. -/
def periodicGridNode (L : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  (j.val : ℝ) * (L / (N : ℝ))

@[simp, grind =] lemma periodicGridNode_apply (L : ℝ) (N : ℕ) (j : Fin N) :
    periodicGridNode L N j = (j.val : ℝ) * (L / (N : ℝ)) := rfl

/-- One-based `N`-point periodic grid node `x̃_j = (j + 1)(L / N)` on `(0, L]`. -/
def periodicGridNodeOne (L : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * (L / (N : ℝ))

@[simp, grind =] lemma periodicGridNodeOne_apply (L : ℝ) (N : ℕ) (j : Fin N) :
    periodicGridNodeOne L N j = ((j.val + 1 : ℕ) : ℝ) * (L / (N : ℝ)) := rfl

/-- Zero-based `L`-periodic trigonometric cardinal interpolant
`∑_{j : Fin N} W_j D_N(2π (x - x_j) / L)`. -/
def periodicTrigInterp (L : ℝ) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, W j * trigCardinalKernel N (2 * Real.pi * (x - periodicGridNode L N j) / L)

@[simp, grind =] lemma periodicTrigInterp_apply (L : ℝ) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterp L W x =
      ∑ j : Fin N, W j * trigCardinalKernel N (2 * Real.pi * (x - periodicGridNode L N j) / L) :=
  rfl

/-- One-based `L`-periodic trigonometric cardinal interpolant
`∑_{j : Fin N} W_j D_N(2π (x - x̃_j) / L)`. -/
def periodicTrigInterpOne (L : ℝ) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, W j * trigCardinalKernel N (2 * Real.pi * (x - periodicGridNodeOne L N j) / L)

@[simp, grind =] lemma periodicTrigInterpOne_apply (L : ℝ) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterpOne L W x =
      ∑ j : Fin N,
        W j * trigCardinalKernel N (2 * Real.pi * (x - periodicGridNodeOne L N j) / L) := rfl

/-- Exact shift relation `periodicTrigInterpOne L W x = periodicTrigInterp L W (x - L / N)`. -/
theorem periodicTrigInterpOne_eq_sub_div (L : ℝ) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterpOne L W x = periodicTrigInterp L W (x - L / (N : ℝ)) := by
  simp only [periodicTrigInterpOne_apply, periodicTrigInterp_apply, periodicGridNodeOne_apply,
    periodicGridNode_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; push_cast; ring

/-- On the open period `(0, L)` (`0 < L`, `1 ≤ N`), every one-based phase argument lies strictly
inside `(-2π, 2π)`, so `periodicTrigInterpOne` coincides with the `trigSincKernel` expansion. -/
theorem periodicTrigInterpOne_eq_sum_trigSincKernel {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (W : Fin N → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    periodicTrigInterpOne L W x =
      ∑ j : Fin N, W j * trigSincKernel N (2 * Real.pi * (x - periodicGridNodeOne L N j) / L) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [periodicTrigInterpOne_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hjN : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
  have hnode_pos : 0 < periodicGridNodeOne L N j := by
    rw [periodicGridNodeOne_apply]; exact mul_pos (by linarith) (div_pos hL hNpos)
  have hnode_le : periodicGridNodeOne L N j ≤ L := by
    rw [periodicGridNodeOne_apply]
    exact (mul_le_mul_of_nonneg_right hjN (div_nonneg hL.le hNpos.le)).trans_eq
      (mul_div_cancel₀ L hNpos.ne')
  have hmem : 2 * Real.pi * (x - periodicGridNodeOne L N j) / L ∈
      Set.Ioo (-2 * Real.pi) (2 * Real.pi) := by
    rw [Set.mem_Ioo, lt_div_iff₀ hL, div_lt_iff₀ hL]
    exact ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
  rw [trigSincKernel_eq_trigCardinalKernel_of_mem_Ioo N hmem]

/-- Discrete complex exponential orthogonality on `Fin N` (`1 ≤ N`):
`∑_{p : Fin N} exp(2π i m p / N)` equals `N` if `N ∣ m` and `0` otherwise. -/
theorem sum_exp_two_pi_I_mul_div {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ p : Fin N,
        Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set z : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := fun r ↦ by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r) N]
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hz1 : z = 1 := by
      simp only [z, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * ↑Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmC : (m : ℂ) = ((N : ℤ) * q : ℤ) := by
        push_cast
        have hmul := (div_eq_iff hNC).mp hq
        exact mul_left_cancel₀ h2pi (by linear_combination hmul)
      exact hdiv ⟨q, Int.cast_injective hmC⟩
    rw [geom_sum_eq hz_ne N]
    have hzN : z ^ N = 1 := by
      rw [← Complex.exp_natCast_mul,
        show (N : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hzN, sub_self, zero_div]

/-- Discrete cosine orthogonality on `Fin N` (`1 ≤ N`). -/
theorem sum_cos_two_pi_mul_div {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ p : Fin N, Real.cos (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ m then (N : ℝ) else 0 := by
  have hexp := congrArg Complex.re (sum_exp_two_pi_I_mul_div hN m)
  rw [Complex.re_sum] at hexp
  have hterm : ∀ p : Fin N,
      (Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ))).re =
        Real.cos (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) := fun p ↦ by
    rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hexp; rw [hexp]; split_ifs <;> simp

/-- Discrete sine orthogonality on `Fin N` (`1 ≤ N`): `∑_{p : Fin N} sin(2π m p / N) = 0`. -/
theorem sum_sin_two_pi_mul_div {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ p : Fin N, Real.sin (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) = 0 := by
  have hexp := congrArg Complex.im (sum_exp_two_pi_I_mul_div hN m)
  rw [Complex.im_sum] at hexp
  have hterm : ∀ p : Fin N,
      (Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ))).im =
        Real.sin (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) := fun p ↦ by
    rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm] at hexp; rw [hexp]; split_ifs <;> simp

/-- Kronecker nodality `D_N(2π (p - j) / N) = δ_{p, j}` for `p, j : Fin N`. -/
theorem trigCardinalKernel_two_pi_sub_div {N : ℕ} (p j : Fin N) :
    trigCardinalKernel N (2 * Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ)) =
      if p = j then 1 else 0 := by
  have hN1 : 1 ≤ N := by have := p.isLt; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  split_ifs with hpj
  · subst hpj; simp [trigCardinalKernel_apply_zero hN1]
  · set θ := 2 * Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ)
    have hsub_ne : (p.val : ℝ) - (j.val : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne fun h ↦ hpj (Fin.ext h))
    have hp : (p.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr p.isLt
    have hj : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
    have hp0 : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hhalf : θ / 2 = Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ) := by simp only [θ]; ring
    have hbd : -Real.pi < θ / 2 ∧ θ / 2 < Real.pi ∧ θ / 2 ≠ 0 := by
      rw [hhalf]
      refine ⟨(lt_div_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos]),
        (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos]),
        div_ne_zero (mul_ne_zero Real.pi_ne_zero hsub_ne) hNpos.ne'⟩
    have hsin_half_ne : Real.sin (θ / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hbd.2.2 with hlt | hgt
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hbd.1])
        rw [Real.sin_neg] at hpos; linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt hbd.2.1).ne'
    have hsin_N : Real.sin ((N : ℝ) * θ / 2) = 0 := by
      rw [show (N : ℝ) * θ / 2 = (((p.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * Real.pi by
        simp only [θ, Int.cast_sub, Int.cast_natCast]; field_simp, Real.sin_int_mul_pi]
    by_cases hodd : Odd N
    · have ht := mul_sin_half_trigCardinalKernel_of_odd hodd θ
      rw [hsin_N] at ht
      exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hNpos.ne' hsin_half_ne)
    · have ht := mul_sin_half_trigCardinalKernel_of_even (Nat.not_odd_iff_even.mp hodd) θ
      rw [hsin_N, zero_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hNpos.ne' hsin_half_ne)

/-- Kronecker nodality `K_N^{\mathrm{sinc}}(2π (p - j) / N) = δ_{p, j}` for `p, j : Fin N`. -/
theorem trigSincKernel_two_pi_sub_div {N : ℕ} (p j : Fin N) :
    trigSincKernel N (2 * Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ)) =
      if p = j then 1 else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := p.isLt; omega)
  have hp : (p.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr p.isLt
  have hj : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
  have hp0 : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hmem : 2 * Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ) ∈
      Set.Ioo (-2 * Real.pi) (2 * Real.pi) := by
    rw [Set.mem_Ioo, lt_div_iff₀ hNpos, div_lt_iff₀ hNpos]
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [trigSincKernel_eq_trigCardinalKernel_of_mem_Ioo N hmem, trigCardinalKernel_two_pi_sub_div]

/-- Nodality of `periodicTrigInterp` at every zero-based node `periodicGridNode L N p` (`L ≠ 0`). -/
theorem periodicTrigInterp_periodicGridNode {L : ℝ} (hL : L ≠ 0) {N : ℕ} (W : Fin N → ℝ)
    (p : Fin N) :
    periodicTrigInterp L W (periodicGridNode L N p) = W p := by
  rw [periodicTrigInterp_apply]
  have harg : ∀ j : Fin N,
      2 * Real.pi * (periodicGridNode L N p - periodicGridNode L N j) / L =
        2 * Real.pi * ((p.val : ℝ) - (j.val : ℝ)) / (N : ℝ) := fun j ↦ by
    simp only [periodicGridNode_apply]; field_simp
  simp_rw [harg, trigCardinalKernel_two_pi_sub_div]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Nodality of `periodicTrigInterpOne` at every one-based node `periodicGridNodeOne L N p`
(`L ≠ 0`). -/
theorem periodicTrigInterpOne_periodicGridNodeOne {L : ℝ} (hL : L ≠ 0) {N : ℕ} (W : Fin N → ℝ)
    (p : Fin N) :
    periodicTrigInterpOne L W (periodicGridNodeOne L N p) = W p := by
  rw [periodicTrigInterpOne_eq_sub_div,
    show periodicGridNodeOne L N p - L / (N : ℝ) = periodicGridNode L N p by
      simp only [periodicGridNodeOne_apply, periodicGridNode_apply]; push_cast; ring]
  exact periodicTrigInterp_periodicGridNode hL W p

/-- Linearity of `periodicTrigInterp` with respect to `W : Fin N → ℝ`. -/
theorem periodicTrigInterp_linearComb (L a b : ℝ) {N : ℕ} (U V : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterp L (a • U + b • V) x =
      a * periodicTrigInterp L U x + b * periodicTrigInterp L V x := by
  simp only [periodicTrigInterp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `periodicTrigInterpOne` with respect to `W : Fin N → ℝ`. -/
theorem periodicTrigInterpOne_linearComb (L a b : ℝ) {N : ℕ} (U V : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterpOne L (a • U + b • V) x =
      a * periodicTrigInterpOne L U x + b * periodicTrigInterpOne L V x := by
  rw [periodicTrigInterpOne_eq_sub_div, periodicTrigInterp_linearComb,
    ← periodicTrigInterpOne_eq_sub_div, ← periodicTrigInterpOne_eq_sub_div]

/-- `L`-periodicity of `periodicTrigInterp L W` when `L ≠ 0`. -/
theorem periodicTrigInterp_add_period {L : ℝ} (hL : L ≠ 0) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterp L W (x + L) = periodicTrigInterp L W x := by
  simp only [periodicTrigInterp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * Real.pi * (x + L - periodicGridNode L N j) / L =
      2 * Real.pi * (x - periodicGridNode L N j) / L + 2 * Real.pi by field_simp; ring,
    trigCardinalKernel_add_two_pi]

/-- `L`-periodicity of `periodicTrigInterpOne L W` when `L ≠ 0`. -/
theorem periodicTrigInterpOne_add_period {L : ℝ} (hL : L ≠ 0) {N : ℕ} (W : Fin N → ℝ) (x : ℝ) :
    periodicTrigInterpOne L W (x + L) = periodicTrigInterpOne L W x := by
  rw [periodicTrigInterpOne_eq_sub_div, show x + L - L / (N : ℝ) = (x - L / (N : ℝ)) + L by ring,
    periodicTrigInterp_add_period hL, ← periodicTrigInterpOne_eq_sub_div]

/-! ### Unified Spectral Representation of `trigCardinalKernel` -/

private def trigFreqSet (N : ℕ) : Finset ℤ :=
  Finset.Ico (1 - (((N + 1) / 2 : ℕ) : ℤ)) (1 - (((N + 1) / 2 : ℕ) : ℤ) + (N : ℤ))

private def trigShiftFactor (N : ℕ) (φ : ℝ) (k : ℤ) : ℂ :=
  if Even N ∧ k = ((N / 2 : ℕ) : ℤ) then (Real.cos ((k : ℝ) * φ) : ℂ)
  else Complex.exp (((k : ℝ) * φ : ℝ) * Complex.I)

private lemma sum_Icc_neg_exp_mul_I (m : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      ((1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIccZ : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm1 : (-((m + 1 : ℕ) : ℤ)) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnm2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hIccN : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIccZ, Finset.sum_insert hnm1, Finset.sum_insert hnm2, ih, hIccN,
      Finset.sum_insert (by simp)]
    have hpair : Complex.exp (((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
        Complex.exp ((((m + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        2 * ((Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
      have hp : (((m + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          ((((m + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hn : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          (((-(((m + 1 : ℕ) : ℝ) * θ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, Complex.ofReal_neg]
      ring
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination hpair

private lemma trigCardinalKernel_two_pi_int_div_add {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (φ : ℝ) :
    (trigCardinalKernel N (2 * Real.pi * (m : ℝ) / (N : ℝ) + φ) : ℂ) =
      (∑ k ∈ trigFreqSet N,
        trigShiftFactor N φ k *
          Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) / (N : ℂ) := by
  have hN0 : N ≠ 0 := by omega
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ) + φ
  by_cases hodd : Odd N
  · have hneven : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
    have hfreq : trigFreqSet N = Finset.Icc (-((N / 2 : ℕ) : ℤ)) ((N / 2 : ℕ) : ℤ) := by
      ext k; simp only [trigFreqSet, Finset.mem_Ico, Finset.mem_Icc]
      obtain ⟨q, rfl⟩ := hodd; omega
    unfold trigCardinalKernel; simp only [hN0, hodd, ↓reduceIte]
    rw [Complex.ofReal_div, ← sum_Icc_neg_exp_mul_I, hfreq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [trigShiftFactor, hneven, false_and, ↓reduceIte]
    rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; field_simp; ring
  · have heven : Even N := Nat.not_odd_iff_even.mp hodd
    set M := N / 2
    have hM1 : 1 ≤ M := by obtain ⟨q, hq⟩ := heven; omega
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNR_eq : (N : ℝ) = 2 * (M : ℝ) := by
      exact_mod_cast (by obtain ⟨q, hq⟩ := heven; omega : N = 2 * M)
    have hNC_eq : (N : ℂ) = 2 * (M : ℂ) := by
      exact_mod_cast (by obtain ⟨q, hq⟩ := heven; omega : N = 2 * M)
    have hfreq : trigFreqSet N =
        insert (M : ℤ) (Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ)) := by
      ext k; simp only [trigFreqSet, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc, M]
      obtain ⟨q, hq⟩ := heven; omega
    have hnotMem : (M : ℤ) ∉ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    unfold trigCardinalKernel; simp only [hN0, hodd, ↓reduceIte]
    rw [Complex.ofReal_div, Complex.ofReal_add, ← sum_Icc_neg_exp_mul_I,
      hfreq, Finset.sum_insert hnotMem, add_comm]
    congr 1
    have hsum_mid :
        (∑ k ∈ Finset.Icc (-((N / 2 - 1 : ℕ) : ℤ)) ((N / 2 - 1 : ℕ) : ℤ),
          Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.Icc (-((M - 1 : ℕ) : ℤ)) ((M - 1 : ℕ) : ℤ),
          trigShiftFactor N φ k *
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hkM : k ≠ ((N / 2 : ℕ) : ℤ) := by omega
      simp only [trigShiftFactor, hkM, and_false, ↓reduceIte]
      rw [← Complex.exp_add]
      congr 1; simp only [θ]; push_cast; field_simp; ring
    have hnyq : (((Real.cos (((N / 2 : ℕ) : ℝ) * θ) : ℝ) : ℂ)) =
        trigShiftFactor N φ (M : ℤ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((M : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) := by
      have hfac : trigShiftFactor N φ (M : ℤ) = (Real.cos ((M : ℝ) * φ) : ℂ) := by
        simp only [trigShiftFactor, heven, true_and, M, ↓reduceIte, Int.cast_natCast]
      have hexpM : Complex.exp (2 * ↑Real.pi * Complex.I * ((M : ℤ) : ℂ) * (m : ℂ) / (N : ℂ)) =
          (Real.cos ((m : ℝ) * Real.pi) : ℂ) := by
        have harg : 2 * ↑Real.pi * Complex.I * ((M : ℤ) : ℂ) * (m : ℂ) / (N : ℂ) =
            (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
          rw [hNC_eq]; push_cast; field_simp
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_int_mul_pi]; simp
      have hMθ : ((N / 2 : ℕ) : ℝ) * θ = (m : ℝ) * Real.pi + (M : ℝ) * φ := by
        change (M : ℝ) * θ = _; simp only [θ, hNR_eq]; field_simp
      rw [hfac, hexpM, hMθ, Real.cos_add, Real.sin_int_mul_pi, zero_mul, sub_zero,
        Complex.ofReal_mul, mul_comm]
    rw [hsum_mid, hnyq]

private lemma periodicTrigInterp_cos_add_sin_mul_I {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} (hk : k ≤ N / 2) (x : ℝ) :
    (periodicTrigInterp L
        (fun j : Fin N ↦ Real.cos (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x : ℂ) +
      Complex.I *
        (periodicTrigInterp L
          (fun j : Fin N ↦ Real.sin (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x : ℂ) =
      trigShiftFactor N (2 * Real.pi * x / L) (k : ℤ) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  set ψ : ℝ := 2 * Real.pi * x / L
  have hlhs :
      (periodicTrigInterp L
          (fun j : Fin N ↦ Real.cos (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x : ℂ) +
        Complex.I *
          (periodicTrigInterp L
            (fun j : Fin N ↦ Real.sin (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x : ℂ) =
      ∑ j : Fin N,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) *
          (trigCardinalKernel N (2 * Real.pi * ((-j.val : ℤ) : ℝ) / (N : ℝ) + ψ) : ℂ) := by
    rw [periodicTrigInterp_apply, periodicTrigInterp_apply, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hθ : 2 * Real.pi * (x - periodicGridNode L N j) / L =
        2 * Real.pi * ((-j.val : ℤ) : ℝ) / (N : ℝ) + ψ := by
      simp only [periodicGridNode_apply, ψ, Int.cast_neg, Int.cast_natCast]; field_simp; ring
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) =
        (Real.cos (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L) : ℂ) +
          Complex.I * (Real.sin (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L) : ℂ) := by
      have harg : 2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ) =
          ((2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L : ℝ) : ℂ) * Complex.I := by
        simp only [periodicGridNode_apply]; push_cast; field_simp
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hθ, hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  rw [hlhs]
  have hker_sum : ∀ j : Fin N,
      (trigCardinalKernel N (2 * Real.pi * ((-j.val : ℤ) : ℝ) / (N : ℝ) + ψ) : ℂ) =
        ∑ r ∈ trigFreqSet N,
          trigShiftFactor N ψ r *
            Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) * ((-j.val : ℤ) : ℂ) / (N : ℂ)) *
            (N : ℂ)⁻¹ := fun j ↦ by
    rw [trigCardinalKernel_two_pi_int_div_add hN _ ψ, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hker_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ trigFreqSet N,
      (∑ j : Fin N,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) *
          (trigShiftFactor N ψ r *
            Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) * ((-j.val : ℤ) : ℂ) / (N : ℂ)) *
            (N : ℂ)⁻¹)) =
      trigShiftFactor N ψ r * ((N : ℂ)⁻¹ *
        if (N : ℤ) ∣ ((k : ℤ) - r) then (N : ℂ) else 0) := by
    intro r _
    rw [← sum_exp_two_pi_I_mul_div hN ((k : ℤ) - r), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_sub :
        Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (r : ℂ) * ((-j.val : ℤ) : ℂ) / (N : ℂ)) =
        Complex.exp
          (2 * ↑Real.pi * Complex.I * (((k : ℤ) - r : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination trigShiftFactor N ψ r * (N : ℂ)⁻¹ * hexp_sub
  rw [Finset.sum_congr rfl hinner]
  have hk_mem : (k : ℤ) ∈ trigFreqSet N := by
    simp only [trigFreqSet, Finset.mem_Ico]; omega
  rw [Finset.sum_eq_single (k : ℤ)]
  · simp [inv_mul_cancel₀ hNC]
  · intro r hr hrk
    simp only [trigFreqSet, Finset.mem_Ico] at hr hk_mem
    have hndiv : ¬ ((N : ℤ) ∣ ((k : ℤ) - r)) := by
      rintro ⟨q, hq⟩
      have hlt : -((N : ℤ)) < (k : ℤ) - r ∧ (k : ℤ) - r < (N : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; omega
    simp [hndiv]
  · intro habs; exact False.elim (habs hk_mem)

/-- Exact reproduction of cosine modes `cos(2π k x / L)` (`k ≤ N / 2`) by `periodicTrigInterp` for
odd `N` (`L ≠ 0`). -/
theorem periodicTrigInterp_cos_of_odd {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hodd : Odd N) {k : ℕ}
    (hk : k ≤ N / 2) (x : ℝ) :
    periodicTrigInterp L
        (fun j : Fin N ↦ Real.cos (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x =
      Real.cos (2 * Real.pi * (k : ℝ) * x / L) := by
  have hN1 : 1 ≤ N := by obtain ⟨m, rfl⟩ := hodd; omega
  have hre := congrArg Complex.re (periodicTrigInterp_cos_add_sin_mul_I hL hN1 hk x)
  have hneven : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
  simp only [trigShiftFactor, hneven, false_and, ↓reduceIte, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
    add_zero, Int.cast_natCast, Complex.exp_ofReal_mul_I_re] at hre
  exact hre.trans (by congr 1; ring)

/-- Exact reproduction of sine modes `sin(2π k x / L)` (`k ≤ N / 2`) by `periodicTrigInterp` for
odd `N` (`L ≠ 0`). -/
theorem periodicTrigInterp_sin_of_odd {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hodd : Odd N) {k : ℕ}
    (hk : k ≤ N / 2) (x : ℝ) :
    periodicTrigInterp L
        (fun j : Fin N ↦ Real.sin (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x =
      Real.sin (2 * Real.pi * (k : ℝ) * x / L) := by
  have hN1 : 1 ≤ N := by obtain ⟨m, rfl⟩ := hodd; omega
  have him := congrArg Complex.im (periodicTrigInterp_cos_add_sin_mul_I hL hN1 hk x)
  have hneven : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
  simp only [trigShiftFactor, hneven, false_and, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
    Int.cast_natCast, Complex.exp_ofReal_mul_I_im] at him
  exact him.trans (by congr 1; ring)

/-- Exact reproduction of cosine modes `cos(2π k x / L)` (`k ≤ N / 2`, including the Nyquist
cosine `k = N / 2`) by `periodicTrigInterp` for positive even `N` (`L ≠ 0`, `1 ≤ N`). -/
theorem periodicTrigInterp_cos_of_even {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (heven : Even N) {k : ℕ} (hk : k ≤ N / 2) (x : ℝ) :
    periodicTrigInterp L
        (fun j : Fin N ↦ Real.cos (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x =
      Real.cos (2 * Real.pi * (k : ℝ) * x / L) := by
  have hre := congrArg Complex.re (periodicTrigInterp_cos_add_sin_mul_I hL hN hk x)
  simp only [trigShiftFactor, heven, true_and, Int.natCast_inj, Int.cast_natCast, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    one_mul, sub_zero, add_zero] at hre
  rw [hre]
  split_ifs <;> simp only [Complex.ofReal_re, Complex.exp_ofReal_mul_I_re] <;>
    exact congrArg Real.cos (by ring)

/-- Exact reproduction of sub-Nyquist sine modes `sin(2π k x / L)` (`k < N / 2`) by
`periodicTrigInterp` for even `N` (`L ≠ 0`). -/
theorem periodicTrigInterp_sin_of_even {L : ℝ} (hL : L ≠ 0) {N : ℕ} (heven : Even N) {k : ℕ}
    (hk : k < N / 2) (x : ℝ) :
    periodicTrigInterp L
        (fun j : Fin N ↦ Real.sin (2 * Real.pi * (k : ℝ) * periodicGridNode L N j / L)) x =
      Real.sin (2 * Real.pi * (k : ℝ) * x / L) := by
  have hN1 : 1 ≤ N := by omega
  have him := congrArg Complex.im (periodicTrigInterp_cos_add_sin_mul_I hL hN1 hk.le x)
  have hk_ne : k ≠ N / 2 := hk.ne
  simp only [trigShiftFactor, heven, true_and, Int.natCast_inj, hk_ne, ↓reduceIte,
    Int.cast_natCast, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
    Complex.exp_ofReal_mul_I_im] at him
  exact him.trans (by congr 1; ring)

/-- Vanishing of the Nyquist sine mode `sin(2π M x_j / L) = sin(π j) = 0` at every node of an
even `2M`-point periodic grid (`L ≠ 0`, `1 ≤ M`). -/
theorem sin_nyquist_periodicGridNode_two_mul {L : ℝ} (hL : L ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (j : Fin (2 * M)) :
    Real.sin (2 * Real.pi * (M : ℝ) * periodicGridNode L (2 * M) j / L) = 0 := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * Real.pi * (M : ℝ) * periodicGridNode L (2 * M) j / L =
      ((j.val : ℤ) : ℝ) * Real.pi by
    simp only [periodicGridNode_apply, Int.cast_natCast]; push_cast; field_simp,
    Real.sin_int_mul_pi]

/-- Consequently, the Nyquist sine mode interpolates identically to `0` on an even `2M`-point
periodic grid (`L ≠ 0`, `1 ≤ M`). -/
theorem periodicTrigInterp_sin_nyquist_two_mul {L : ℝ} (hL : L ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (x : ℝ) :
    periodicTrigInterp L
        (fun j : Fin (2 * M) ↦
          Real.sin (2 * Real.pi * (M : ℝ) * periodicGridNode L (2 * M) j / L)) x = 0 := by
  rw [periodicTrigInterp_apply]
  simp_rw [sin_nyquist_periodicGridNode_two_mul hL hM, zero_mul, Finset.sum_const_zero]

/-- Constant preservation `periodicTrigInterp L (fun _ ↦ c) x = c` (`L ≠ 0`, `1 ≤ N`). -/
theorem periodicTrigInterp_const {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N) (c x : ℝ) :
    periodicTrigInterp L (N := N) (fun _ ↦ c) x = c := by
  have h1 : periodicTrigInterp L (N := N) (fun _ ↦ (1 : ℝ)) x = 1 := by
    by_cases hodd : Odd N
    · simpa using periodicTrigInterp_cos_of_odd hL hodd (Nat.zero_le (N / 2)) x
    · simpa using
        periodicTrigInterp_cos_of_even hL hN (Nat.not_odd_iff_even.mp hodd) (Nat.zero_le _) x
  have hfun : (fun _ : Fin N ↦ c) = c • (fun _ : Fin N ↦ (1 : ℝ)) + (0 : ℝ) • (fun _ ↦ 0) := by
    ext; simp
  rw [hfun, periodicTrigInterp_linearComb, h1]; ring

/-- Constant preservation `periodicTrigInterpOne L (fun _ ↦ c) x = c` (`L ≠ 0`, `1 ≤ N`). -/
theorem periodicTrigInterpOne_const {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N) (c x : ℝ) :
    periodicTrigInterpOne L (N := N) (fun _ ↦ c) x = c := by
  rw [periodicTrigInterpOne_eq_sub_div]
  exact periodicTrigInterp_const hL hN c (x - L / (N : ℝ))

end TrigCardinalAndSinc

/-! ### Part 3: Constant-Shift Periodic Trigonometric $\ell^2_{\Delta x}$ Stability -/

section PeriodicTrigL2Stability

/-- Constant-shift periodic trigonometric interpolation operator on `Fin N → ℝ`, evaluating
`periodicTrigInterp L W` at shifted nodes `periodicGridNode L N p + α`. -/
def periodicTrigInterpShift (L α : ℝ) {N : ℕ} (W : Fin N → ℝ) (p : Fin N) : ℝ :=
  periodicTrigInterp L W (periodicGridNode L N p + α)

@[simp, grind =] lemma periodicTrigInterpShift_apply (L α : ℝ) {N : ℕ} (W : Fin N → ℝ)
    (p : Fin N) :
    periodicTrigInterpShift L α W p = periodicTrigInterp L W (periodicGridNode L N p + α) := rfl

private lemma sum_normSq_fourier_Ico {N : ℕ} (hN : 1 ≤ N) (a : ℤ) (c : ℤ → ℂ) :
    ∑ p : Fin N,
        Complex.normSq
          (∑ k ∈ Finset.Ico a (a + (N : ℤ)),
            c k * Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ))) =
      (N : ℝ) * ∑ k ∈ Finset.Ico a (a + (N : ℤ)), Complex.normSq (c k) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj]
  have hexp_conj : ∀ (l : ℤ) (p : Fin N),
      starRingEnd ℂ (Complex.exp (2 * ↑Real.pi * Complex.I * (l : ℂ) * (p.val : ℂ) / (N : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((-l : ℤ) : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
    intro l p
    rw [← Complex.exp_conj]; congr 1
    rw [show 2 * ↑Real.pi * Complex.I * (l : ℂ) * (p.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (l : ℝ) * (p.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hprod : ∀ p : Fin N,
      (∑ k ∈ Finset.Ico a (a + (N : ℤ)),
          c k * Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ))) *
        starRingEnd ℂ
          (∑ l ∈ Finset.Ico a (a + (N : ℤ)),
            c l * Complex.exp (2 * ↑Real.pi * Complex.I * (l : ℂ) * (p.val : ℂ) / (N : ℂ))) =
      ∑ k ∈ Finset.Ico a (a + (N : ℤ)), ∑ l ∈ Finset.Ico a (a + (N : ℤ)),
        c k * starRingEnd ℂ (c l) *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ((k - l : ℤ) : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
    intro p; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hexp_conj, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hprod]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_two_pi_I_mul_div hN]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm (N : ℂ)]
  · intro l hl hlk
    rw [Finset.mem_Ico] at hk hl
    have hndiv : ¬ ((N : ℤ) ∣ (k - l)) := by
      rintro ⟨q, hq⟩
      have hlt : -((N : ℤ)) < k - l ∧ k - l < (N : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; omega
    simp [hndiv]
  · intro habs; exact False.elim (habs hk)

private lemma periodicTrigInterpShift_ofReal {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) (W : Fin N → ℝ) (p : Fin N) :
    (periodicTrigInterpShift L α W p : ℂ) =
      ∑ k ∈ trigFreqSet N,
        (trigShiftFactor N (2 * Real.pi * α / L) k *
          ((∑ j : Fin N, (W j : ℂ) *
            Complex.exp
              (2 * ↑Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ))) * (N : ℂ)⁻¹)) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
  rw [periodicTrigInterpShift_apply, periodicTrigInterp_apply, Complex.ofReal_sum]
  set φ : ℝ := 2 * Real.pi * α / L
  have hterm : ∀ j : Fin N,
      ((W j * trigCardinalKernel N
          (2 * Real.pi * (periodicGridNode L N p + α - periodicGridNode L N j) / L) : ℝ) : ℂ) =
        ∑ k ∈ trigFreqSet N,
          (trigShiftFactor N φ k *
            (((W j : ℂ) *
              Complex.exp
                (2 * ↑Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ))) * (N : ℂ)⁻¹)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
    intro j
    have hθ : 2 * Real.pi * (periodicGridNode L N p + α - periodicGridNode L N j) / L =
        2 * Real.pi * (((p.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (N : ℝ) + φ := by
      simp only [periodicGridNode_apply, φ, Int.cast_sub, Int.cast_natCast]; field_simp; ring
    rw [Complex.ofReal_mul, hθ, trigCardinalKernel_two_pi_int_div_add hN _ φ, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_split :
        Complex.exp
            (2 * ↑Real.pi * Complex.I * (k : ℂ) * (((p.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
          Complex.exp (2 * ↑Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma sum_sq_periodicTrigInterpShift_eq {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) (W : Fin N → ℝ) :
    ∑ p : Fin N, (periodicTrigInterpShift L α W p) ^ 2 =
      (N : ℝ) * ∑ k ∈ trigFreqSet N,
        Complex.normSq (trigShiftFactor N (2 * Real.pi * α / L) k) *
          Complex.normSq
            ((∑ j : Fin N, (W j : ℂ) *
              Complex.exp
                (2 * ↑Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ))) *
              (N : ℂ)⁻¹) := by
  have hlhs : ∑ p : Fin N, (periodicTrigInterpShift L α W p) ^ 2 =
      ∑ p : Fin N, Complex.normSq
        (∑ k ∈ trigFreqSet N,
          (trigShiftFactor N (2 * Real.pi * α / L) k *
            ((∑ j : Fin N, (W j : ℂ) *
              Complex.exp
                (2 * ↑Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (j.val : ℂ) / (N : ℂ))) * (N : ℂ)⁻¹)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (p.val : ℂ) / (N : ℂ))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← periodicTrigInterpShift_ofReal hL hN α W p, Complex.normSq_ofReal, sq]
  rw [hlhs, trigFreqSet, sum_normSq_fourier_Ico hN]
  simp_rw [Complex.normSq_mul]

/-- Exact periodic $\ell^2_{\Delta x}$ isometric invariance of `periodicTrigInterpShift L α` for
every odd grid size `N` (`0 < L`, `0 ≤ dx`). -/
theorem isPeriodicL2Isometry_periodicTrigInterpShift_of_odd {N : ℕ} (hodd : Odd N) {L dx : ℝ}
    (hL : 0 < L) (hdx : 0 ≤ dx) (α : ℝ) :
    IsPeriodicL2Isometry dx (periodicTrigInterpShift (N := N) L α) := by
  have hN1 : 1 ≤ N := by obtain ⟨m, rfl⟩ := hodd; omega
  have hneven : ¬ Even N := Nat.not_even_iff_odd.mpr hodd
  rw [isPeriodicL2Isometry_iff]
  intro W
  have hfac_eq : ∀ (φ : ℝ) (k : ℤ), Complex.normSq (trigShiftFactor N φ k) = 1 := fun φ k ↦ by
    simp only [trigShiftFactor, hneven, false_and, ↓reduceIte, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hα := sum_sq_periodicTrigInterpShift_eq hL.ne' hN1 α W
  have h0 := sum_sq_periodicTrigInterpShift_eq hL.ne' hN1 0 W
  simp_rw [hfac_eq, periodicTrigInterpShift_apply, add_zero,
    periodicTrigInterp_periodicGridNode hL.ne' W] at h0
  simp_rw [hfac_eq] at hα
  rcases hdx.eq_or_lt with rfl | _
  · simp [periodicGridL2Norm_apply, periodicGridL2NormSq_apply]
  · rw [periodicGridL2Norm_apply, periodicGridL2Norm_apply, periodicGridL2NormSq_apply,
      periodicGridL2NormSq_apply, hα.trans h0.symm]

/-- Unconditional periodic $\ell^2_{\Delta x}$ nonexpansiveness of `periodicTrigInterpShift L α`
for every `1 ≤ N` (`0 < L`, `0 ≤ dx`). -/
theorem isPeriodicL2NonExpansive_periodicTrigInterpShift {N : ℕ} (hN : 1 ≤ N) {L dx : ℝ}
    (hL : 0 < L) (hdx : 0 ≤ dx) (α : ℝ) :
    IsPeriodicL2NonExpansive dx (periodicTrigInterpShift (N := N) L α) := by
  rw [isPeriodicL2NonExpansive_iff]
  intro W
  have hfac_zero : ∀ k : ℤ, Complex.normSq (trigShiftFactor N (2 * Real.pi * 0 / L) k) = 1 := by
    intro k; simp only [trigShiftFactor, mul_zero, zero_div]
    split_ifs <;> simp [Complex.normSq_eq_norm_sq]
  have hfac_le : ∀ k : ℤ, Complex.normSq (trigShiftFactor N (2 * Real.pi * α / L) k) ≤ 1 := by
    intro k; simp only [trigShiftFactor]
    split_ifs
    · rw [Complex.normSq_ofReal, ← sq]; exact Real.cos_sq_le_one _
    · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hα := sum_sq_periodicTrigInterpShift_eq hL.ne' hN α W
  have h0 := sum_sq_periodicTrigInterpShift_eq hL.ne' hN 0 W
  simp_rw [hfac_zero, one_mul, periodicTrigInterpShift_apply, add_zero,
    periodicTrigInterp_periodicGridNode hL.ne' W] at h0
  have hsq_le : ∑ p : Fin N, (periodicTrigInterpShift L α W p) ^ 2 ≤ ∑ p : Fin N, (W p) ^ 2 := by
    rw [hα, h0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg N)
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (hfac_le k)
  rw [periodicGridL2Norm_apply, periodicGridL2Norm_apply, periodicGridL2NormSq_apply,
    periodicGridL2NormSq_apply]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_le hdx)

/-- Exact half-cell annihilation of the alternating Nyquist mode `W_j = (-1)^j` by
`periodicTrigInterpShift` on an even `2M`-point grid (`1 ≤ M`, `0 < L`). -/
theorem periodicTrigInterpShift_two_mul_half_cell_alternating {M : ℕ} (hM : 1 ≤ M) {L : ℝ}
    (hL : 0 < L) :
    periodicTrigInterpShift L (L / (2 * ((2 * M : ℕ) : ℝ)))
      (fun j : Fin (2 * M) ↦ (-1 : ℝ) ^ j.val) = 0 := by
  have hN1 : 1 ≤ 2 * M := by omega
  have heven : Even (2 * M) := even_two_mul M
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have halt : (fun j : Fin (2 * M) ↦ (-1 : ℝ) ^ j.val) =
      fun j : Fin (2 * M) ↦
        Real.cos (2 * Real.pi * (M : ℝ) * periodicGridNode L (2 * M) j / L) := by
    ext j
    have harg : 2 * Real.pi * (M : ℝ) * periodicGridNode L (2 * M) j / L =
        (j.val : ℝ) * Real.pi := by
      simp only [periodicGridNode_apply]; push_cast; field_simp
    rw [harg, Real.cos_nat_mul_pi]
  ext p
  rw [Pi.zero_apply, periodicTrigInterpShift_apply, halt,
    periodicTrigInterp_cos_of_even hL.ne' hN1 heven (by omega)]
  have harg_p : 2 * Real.pi * (M : ℝ) *
      (periodicGridNode L (2 * M) p + L / (2 * ((2 * M : ℕ) : ℝ))) / L =
      ((p.val : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
    simp only [periodicGridNode_apply, Int.cast_natCast]; push_cast; field_simp
  rw [harg_p, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

/-- On an even `2M`-point periodic grid (`1 ≤ M`, `0 < L`, `0 < dx`), `periodicTrigInterpShift`
at the half-cell shift `α = L / (2 * (2M))` is strictly contractive and not an $\ell^2_{\Delta x}$
isometry. -/
theorem not_isPeriodicL2Isometry_periodicTrigInterpShift_two_mul {M : ℕ} (hM : 1 ≤ M) {L dx : ℝ}
    (hL : 0 < L) (hdx : 0 < dx) :
    ¬ IsPeriodicL2Isometry dx
        (periodicTrigInterpShift (N := 2 * M) L (L / (2 * ((2 * M : ℕ) : ℝ)))) := by
  intro hiso
  set W : Fin (2 * M) → ℝ := fun j ↦ (-1 : ℝ) ^ j.val
  have hW := hiso W
  rw [periodicTrigInterpShift_two_mul_half_cell_alternating hM hL] at hW
  have hzero : periodicGridL2Norm dx (0 : Fin (2 * M) → ℝ) = 0 := by
    simp [periodicGridL2Norm_apply, periodicGridL2NormSq_apply]
  have hsqW : ∑ j : Fin (2 * M), (W j) ^ 2 = ((2 * M : ℕ) : ℝ) := by
    have h1 : ∀ j : Fin (2 * M), (W j) ^ 2 = 1 := fun j ↦ by
      dsimp only [W]; rw [← pow_mul, mul_comm j.val 2, pow_mul, neg_one_sq, one_pow]
    simp [h1]
  have hpos : 0 < periodicGridL2Norm dx W := by
    rw [periodicGridL2Norm_apply, periodicGridL2NormSq_apply, hsqW]
    exact Real.sqrt_pos.mpr (mul_pos hdx (Nat.cast_pos.mpr (by omega)))
  linarith

end PeriodicTrigL2Stability

end NumericalAnalysis
