module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.MeasureTheory.Measure.Haar.Hausdorff

import Mathlib.Data.Sym.Card
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.Data.Sym.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polynomial Grid Unisolvence, Lower-Dimensional Nullity, and Grassmannian Obstruction Charts

This module (`PaperLib.Analysis.Normed.ProjectionRigidity.GridUnisolvence`) develops the
algebraic, measure-theoretic, and Grassmannian chart ingredients for degree-`6` projection
rigidity on finite-dimensional Euclidean spaces:

1. **Polynomial unisolvence on integer grids**: homogeneous polynomials of degree `6` vanishing on
   the nonzero grid `PaperLib.NormedSpace.GridNonzero n` vanish identically
   (`PaperLib.MvPolynomial.IsHomogeneous.eq_zero_of_eval_grid_ne_zero_eq_zero`), proved via
   `MvPolynomial.exists_natCast_eval_ne_zero_of_degreeOf_le`.
2. **Measure zero of Lipschitz images from strictly lower dimension**: any set mapped by a
   Lipschitz-on-set map from a strictly lower-dimensional real normed space is null for every
   additive Haar measure (`PaperLib.LipschitzOnWith.addHaar_image_eq_zero_of_finrank_lt_finrank`),
   with compact box and closed ball specializations.
3. **Grassmannian affine charts for complementary pairs**: coordinate-chart parameter spaces
   `PaperLib.NormedSpace.ChartSpace I J`, frame vectors `PaperLib.NormedSpace.chartBasisVec`,
   chart subspaces `PaperLib.NormedSpace.chartRangeSubmodule` and
   `PaperLib.NormedSpace.chartKerSubmodule`, row matrix `PaperLib.NormedSpace.chartRowMatrix`, the
   open complementary locus `PaperLib.NormedSpace.chartOpenDomain`, and existence of charts
   representing any complementary pair `IsCompl M K`
   (`PaperLib.NormedSpace.exists_chart_of_isCompl`).
4. **Linearized obstruction matrix and surjectivity**: monotone multi-index tuples
   `PaperLib.NormedSpace.MonotoneTuple I m` of cardinality `(I.card + m - 1).choose m`, the strict
   dimension gap `finrank ℝ (PaperLib.NormedSpace.ChartSpace I J) <`
   `Fintype.card (PaperLib.NormedSpace.MonotoneTuple I 5 × ↥J)` for `2 ≤ I.card` and `1 ≤ J.card`,
   the linearized obstruction matrix `PaperLib.NormedSpace.obstructionMatrix`, surjectivity on
   `PaperLib.NormedSpace.chartOpenDomain` (`PaperLib.NormedSpace.obstructionMatrix_surjective`),
   invertible `N × N` submatrix extraction
   (`PaperLib.NormedSpace.exists_invertible_submatrix_obstructionMatrix`), and continuity of
   submatrix determinants.

## Main declarations

- `PaperLib.NormedSpace.GridNonzero`, `PaperLib.NormedSpace.card_gridNonzero`,
  `PaperLib.NormedSpace.nonempty_gridNonzero`, `PaperLib.NormedSpace.gridVec`,
  `PaperLib.NormedSpace.gridVec_def`, `PaperLib.NormedSpace.gridVec_apply`,
  `PaperLib.NormedSpace.gridVec_eq_zero_iff`, `PaperLib.NormedSpace.gridVec_ne_zero`,
  `PaperLib.NormedSpace.gridVec_injective`, `PaperLib.NormedSpace.inner_gridVec`: nonzero
  `{0, ..., 6}^n` grid vectors in `EuclideanSpace ℝ (Fin n)`.
- `PaperLib.MvPolynomial.IsHomogeneous.eq_zero_of_eval_grid_ne_zero_eq_zero`: homogeneous
  degree-`6` unisolvence on `PaperLib.NormedSpace.GridNonzero n`.
- `PaperLib.LipschitzOnWith.addHaar_image_eq_zero_of_finrank_lt_finrank`,
  `PaperLib.LipschitzOnWith.volume_image_pi_Icc_eq_zero`,
  `PaperLib.LipschitzOnWith.volume_image_closedBall_eq_zero`: Haar and Lebesgue nullity of Lipschitz
  images from strictly smaller finite dimension.
- `PaperLib.NormedSpace.ChartSpace`, `PaperLib.NormedSpace.finrank_chartSpace`,
  `PaperLib.NormedSpace.finrank_chartSpace_of_add_eq`, `PaperLib.NormedSpace.chartBasisVec`,
  `PaperLib.NormedSpace.chartBasisVec_def`, `PaperLib.NormedSpace.chartBasisVec_apply`,
  `PaperLib.NormedSpace.linearIndependent_chartBasisVec`,
  `PaperLib.NormedSpace.continuous_chartBasisVec`, `PaperLib.NormedSpace.chartRangeSubmodule`,
  `PaperLib.NormedSpace.chartKerSubmodule`, `PaperLib.NormedSpace.chartRowMatrix`,
  `PaperLib.NormedSpace.chartOpenDomain`, `PaperLib.NormedSpace.mem_chartOpenDomain_iff`,
  `PaperLib.NormedSpace.isOpen_chartOpenDomain`,
  `PaperLib.NormedSpace.mem_chartOpenDomain_iff_det_ne_zero`,
  `PaperLib.NormedSpace.isCompl_chartRange_chartKer_of_mem`,
  `PaperLib.NormedSpace.isCompl_chartRange_chartKer_iff`,
  `PaperLib.NormedSpace.zero_mem_chartOpenDomain_of_disjoint`,
  `PaperLib.NormedSpace.exists_chart_of_isCompl`: Grassmannian affine charts.
- `PaperLib.NormedSpace.MonotoneTuple`, `PaperLib.NormedSpace.card_monotoneTuple`,
  `PaperLib.NormedSpace.card_monotoneTuple_five`,
  `PaperLib.NormedSpace.finrank_chartSpace_lt_card_monotoneTuple_prod`,
  `PaperLib.NormedSpace.obstructionMatrix`, `PaperLib.NormedSpace.obstructionMatrix_def`,
  `PaperLib.NormedSpace.obstructionMatrix_apply`,
  `PaperLib.NormedSpace.continuous_obstructionMatrix_entry`,
  `PaperLib.NormedSpace.continuous_obstructionMatrix`,
  `PaperLib.NormedSpace.continuous_obstructionMatrix_submatrix_det`,
  `PaperLib.NormedSpace.linearIndependent_obstructionMatrix_row`,
  `PaperLib.NormedSpace.obstructionMatrix_surjective`,
  `PaperLib.NormedSpace.exists_invertible_submatrix_obstructionMatrix`: linearized obstruction
  matrix, surjectivity, and invertible minor extraction.
- `PaperLib.NormedSpace.exists_grid_unisolvence_witness_and_sharpness`,
  `PaperLib.NormedSpace.volume_image_coordPlane_fin_three_eq_zero`,
  `PaperLib.NormedSpace.chartOpenDomain_obstructionMatrix_witness_fin_three`,
  `PaperLib.NormedSpace.finrank_chartSpace_ge_card_monotoneTuple_prod_dim_one`: concrete non-vacuity
  and sharpness witnesses.

## References

* Tomasz Kobos, *Finite-dimensional normed spaces without small-norm hyperplane projections*,
  arXiv:2610.09113 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open MeasureTheory Module Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### Polynomial Unisolvence on Integer Grids -/

namespace NormedSpace

/-- Nonzero grid points in `{0, 1, ..., 6}^n`. -/
abbrev GridNonzero (n : ℕ) : Type :=
  {q : Fin n → Fin 7 // q ≠ 0}

/-- Exact cardinality `7 ^ n - 1` of `GridNonzero n`. -/
theorem card_gridNonzero (n : ℕ) : Fintype.card (GridNonzero n) = 7 ^ n - 1 := by
  classical
  have heq : (Finset.univ.filter fun q : Fin n → Fin 7 ↦ q ≠ 0) = Finset.univ.erase 0 := by
    ext q; simp [Finset.mem_erase]
  rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For `1 ≤ n`, `GridNonzero n` is nonempty. -/
theorem nonempty_gridNonzero {n : ℕ} (hn : 1 ≤ n) : Nonempty (GridNonzero n) :=
  ⟨⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h ⟨0, hn⟩⟩⟩

/-- Embed a grid tuple `q : Fin n → Fin 7` into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def gridVec {n : ℕ} (q : Fin n → Fin 7) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ((q i : ℕ) : ℝ))

/-- Defining formula for `gridVec`. -/
theorem gridVec_def {n : ℕ} (q : Fin n → Fin 7) :
    gridVec q = WithLp.toLp 2 (fun i ↦ ((q i : ℕ) : ℝ)) :=
  (rfl)

/-- Coordinatewise evaluation of `gridVec`. -/
@[simp, grind =]
theorem gridVec_apply {n : ℕ} (q : Fin n → Fin 7) (i : Fin n) :
    gridVec q i = ((q i : ℕ) : ℝ) :=
  (rfl)

/-- `gridVec q = 0` if and only if `q = 0`. -/
@[simp]
theorem gridVec_eq_zero_iff {n : ℕ} (q : Fin n → Fin 7) : gridVec q = 0 ↔ q = 0 := by
  constructor
  · intro h; ext i
    exact Nat.cast_eq_zero.1
      (by simpa only [gridVec_apply, PiLp.zero_apply] using congrArg (fun v ↦ v i) h)
  · rintro rfl; ext i; simp

/-- Every `q : GridNonzero n` maps to a nonzero Euclidean vector. -/
theorem gridVec_ne_zero {n : ℕ} (q : GridNonzero n) : gridVec q.val ≠ 0 := by
  simp [q.property]

/-- `gridVec` is injective. -/
theorem gridVec_injective {n : ℕ} : Function.Injective (gridVec (n := n)) := by
  intro q₁ q₂ h; ext i
  exact Nat.cast_injective (by simpa only [gridVec_apply] using congrArg (fun v ↦ v i) h)

/-- Inner product of `gridVec q` with a vector `x : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_gridVec {n : ℕ} (q : Fin n → Fin 7) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gridVec q, x⟫_ℝ = ∑ i : Fin n, ((q i : ℕ) : ℝ) * x i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gridVec_apply, mul_comm]

end NormedSpace

namespace MvPolynomial

open _root_.MvPolynomial

/-- A homogeneous polynomial of degree `6` over `ℝ` in `n` variables that vanishes on
`PaperLib.NormedSpace.GridNonzero n` is identically zero. -/
theorem IsHomogeneous.eq_zero_of_eval_grid_ne_zero_eq_zero {n : ℕ}
    {p : _root_.MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 6)
    (heval : ∀ q : NormedSpace.GridNonzero n, eval (fun i ↦ ((q.val i : ℕ) : ℝ)) p = 0) :
    p = 0 := by
  by_contra hne
  obtain ⟨x, hx, hpx⟩ := exists_natCast_eval_ne_zero_of_degreeOf_le hne (B := fun _ ↦ 6)
    fun i ↦ (degreeOf_le_totalDegree p i).trans hp.totalDegree_le
  let q : Fin n → Fin 7 := fun i ↦ ⟨x i, Nat.lt_succ_of_le (hx i)⟩
  by_cases hq : q = 0
  · have hx0 : (fun i : Fin n ↦ ((x i : ℕ) : ℝ)) = 0 := by
      ext i
      have hi : x i = 0 := congrArg (fun f : Fin n → Fin 7 ↦ (f i : ℕ)) hq
      simp [hi]
    have h0 : eval 0 p = 0 := by
      simpa using hp.eval_smul (0 : ℝ) 0
    exact hpx (hx0.symm ▸ h0)
  · exact hpx (heval ⟨q, hq⟩)

end MvPolynomial

/-! ### Measure Zero of Lipschitz Images from Strictly Lower Dimension -/

namespace LipschitzOnWith

/-- If `E` and `F` are real normed spaces with `E` finite-dimensional and
`Module.finrank ℝ E < Module.finrank ℝ F`, then the image of any set under a map Lipschitz on that
set is null for every additive Haar measure on `F`. -/
theorem addHaar_image_eq_zero_of_finrank_lt_finrank
    {E F : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [_root_.NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E < Module.finrank ℝ F)
    {K : ℝ≥0} {f : E → F} {s : Set E} (hf : _root_.LipschitzOnWith K f s) :
    ν (f '' s) = 0 := by
  refine ν.addHaar_eq_zero_of_dimH_lt_finrank ?_
  calc
    dimH (f '' s) ≤ dimH s := hf.dimH_image_le
    _ ≤ dimH (Set.univ : Set E) := dimH_mono (Set.subset_univ s)
    _ = Module.finrank ℝ E := Real.dimH_univ_eq_finrank E
    _ < Module.finrank ℝ F := Nat.cast_lt.mpr hdim

/-- Compact box specialization: if `Fintype.card ι < Fintype.card κ`, then the image of any
compact coordinate box `Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))` under a Lipschitz map
`(ι → ℝ) → (κ → ℝ)` has `volume` zero. -/
theorem volume_image_pi_Icc_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hdim : Fintype.card ι < Fintype.card κ) (a b : ι → ℝ)
    {K : ℝ≥0} {f : (ι → ℝ) → (κ → ℝ)}
    (hf : _root_.LipschitzOnWith K f (Set.univ.pi fun i ↦ Set.Icc (a i) (b i))) :
    volume (f '' Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) = 0 := by
  refine addHaar_image_eq_zero_of_finrank_lt_finrank volume ?_ hf
  simpa only [Module.finrank_fintype_fun_eq_card] using hdim

/-- Closed `ℓ_∞`-ball specialization: if `Fintype.card ι < Fintype.card κ`, then the image of any
closed ball in `ι → ℝ` under a Lipschitz map `(ι → ℝ) → (κ → ℝ)` has `volume` zero. -/
theorem volume_image_closedBall_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hdim : Fintype.card ι < Fintype.card κ) (c : ι → ℝ) (ρ : ℝ)
    {K : ℝ≥0} {f : (ι → ℝ) → (κ → ℝ)}
    (hf : _root_.LipschitzOnWith K f (Metric.closedBall c ρ)) :
    volume (f '' Metric.closedBall c ρ) = 0 := by
  refine addHaar_image_eq_zero_of_finrank_lt_finrank volume ?_ hf
  simpa only [Module.finrank_fintype_fun_eq_card] using hdim

end LipschitzOnWith

/-! ### Grassmannian Affine Charts for Complementary Pairs -/

namespace NormedSpace

/-- Affine chart parameter space `(↥Iᶜ → ↥I → ℝ) × (↥Jᶜ → ↥J → ℝ)` for pairs of subspaces of
dimensions `I.card` and `J.card` in `EuclideanSpace ℝ (Fin n)`. -/
abbrev ChartSpace {n : ℕ} (I J : Finset (Fin n)) : Type :=
  (↥Iᶜ → ↥I → ℝ) × (↥Jᶜ → ↥J → ℝ)

/-- Dimension of `ChartSpace I J`. -/
theorem finrank_chartSpace {n : ℕ} (I J : Finset (Fin n)) :
    Module.finrank ℝ (ChartSpace I J) = I.card * (n - I.card) + J.card * (n - J.card) := by
  rw [Module.finrank_prod]
  simp_rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, Module.finrank_self, mul_one]
  ring

/-- When `I.card + J.card = n`, `Module.finrank ℝ (ChartSpace I J) = 2 * (I.card * J.card)`. -/
theorem finrank_chartSpace_of_add_eq {n : ℕ} {I J : Finset (Fin n)} (h : I.card + J.card = n) :
    Module.finrank ℝ (ChartSpace I J) = 2 * (I.card * J.card) := by
  rw [finrank_chartSpace]
  have hI : n - I.card = J.card := by omega
  have hJ : n - J.card = I.card := by omega
  rw [hI, hJ]
  ring

/-- Canonical `i`-th chart basis vector `u_i(Y)` associated to `I : Finset (Fin n)` and
`Y : ↥Iᶜ → ↥I → ℝ`, equal to `δ_{r, i}` on `I` and `Y_{r, i}` on `Iᶜ`. -/
noncomputable def chartBasisVec {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ)
    (i : ↥I) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r ↦
    if hr : r ∈ I then (if r = i.val then 1 else 0) else Y ⟨r, Finset.mem_compl.2 hr⟩ i

/-- Defining formula for `chartBasisVec`. -/
theorem chartBasisVec_def {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ) (i : ↥I) :
    chartBasisVec I Y i =
      WithLp.toLp 2 fun r ↦
        if hr : r ∈ I then (if r = i.val then 1 else 0) else Y ⟨r, Finset.mem_compl.2 hr⟩ i :=
  (rfl)

/-- Coordinatewise evaluation of `chartBasisVec`. -/
@[simp, grind =]
theorem chartBasisVec_apply {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ)
    (i : ↥I) (r : Fin n) :
    chartBasisVec I Y i r =
      if hr : r ∈ I then (if r = i.val then 1 else 0) else Y ⟨r, Finset.mem_compl.2 hr⟩ i :=
  (rfl)

/-- Coordinate of `chartBasisVec I Y i` at an index `r ∈ I`. -/
theorem chartBasisVec_apply_of_mem {n : ℕ} {I : Finset (Fin n)} (Y : ↥Iᶜ → ↥I → ℝ)
    (i : ↥I) {r : Fin n} (hr : r ∈ I) :
    chartBasisVec I Y i r = if r = i.val then 1 else 0 := by
  simp [hr]

/-- Diagonal coordinate of `chartBasisVec I Y i` is `1`. -/
theorem chartBasisVec_apply_self {n : ℕ} {I : Finset (Fin n)} (Y : ↥Iᶜ → ↥I → ℝ) (i : ↥I) :
    chartBasisVec I Y i i.val = 1 := by
  simp [i.property]

/-- Off-diagonal coordinate of `chartBasisVec I Y i` inside `I` is `0`. -/
theorem chartBasisVec_apply_of_ne {n : ℕ} {I : Finset (Fin n)} (Y : ↥Iᶜ → ↥I → ℝ)
    {i j : ↥I} (hij : j ≠ i) :
    chartBasisVec I Y i j.val = 0 := by
  simp [j.property, Subtype.coe_ne_coe.2 hij]

/-- Coordinate of `chartBasisVec I Y i` outside `I` equals `Y ⟨r, _⟩ i`. -/
theorem chartBasisVec_apply_of_notMem {n : ℕ} {I : Finset (Fin n)} (Y : ↥Iᶜ → ↥I → ℝ)
    (i : ↥I) {r : Fin n} (hr : r ∉ I) :
    chartBasisVec I Y i r = Y ⟨r, Finset.mem_compl.2 hr⟩ i := by
  simp [hr]

/-- The family `chartBasisVec I Y : ↥I → EuclideanSpace ℝ (Fin n)` is linearly independent. -/
theorem linearIndependent_chartBasisVec {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ) :
    LinearIndependent ℝ (chartBasisVec I Y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrArg (EuclideanSpace.proj j.val) hc
  simp only [map_sum, map_smul, EuclideanSpace.coe_proj, smul_eq_mul, map_zero,
    chartBasisVec_apply_of_mem Y _ j.property] at hj
  rw [Finset.sum_eq_single j] at hj
  · simpa using hj
  · intro i _ hi; simp [Subtype.coe_ne_coe.2 hi.symm]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Continuity of `Y ↦ chartBasisVec I Y i`. -/
theorem continuous_chartBasisVec {n : ℕ} (I : Finset (Fin n)) (i : ↥I) :
    Continuous fun Y : ↥Iᶜ → ↥I → ℝ ↦ chartBasisVec I Y i := by
  have heq : (fun Y : ↥Iᶜ → ↥I → ℝ ↦ chartBasisVec I Y i) =
      (WithLp.equiv 2 (Fin n → ℝ)).symm ∘ fun Y r ↦
        if hr : r ∈ I then (if r = i.val then 1 else 0) else Y ⟨r, Finset.mem_compl.2 hr⟩ i := by
    ext Y r; simp [WithLp.equiv_symm_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun r ↦ ?_)
  by_cases hr : r ∈ I
  · simp [hr, continuous_const]
  · simp only [hr, ↓reduceDIte]
    exact (continuous_apply i).comp (continuous_apply (⟨r, Finset.mem_compl.2 hr⟩ : ↥Iᶜ))

/-- Subspace spanned by `chartBasisVec I Y`. -/
noncomputable def chartRangeSubmodule {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (chartBasisVec I Y))

/-- Subspace spanned by `chartBasisVec J Z` (kernel chart). -/
noncomputable def chartKerSubmodule {n : ℕ} (J : Finset (Fin n)) (Z : ↥Jᶜ → ↥J → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (chartBasisVec J Z))

/-- Defining formula for `chartRangeSubmodule`. -/
theorem chartRangeSubmodule_def {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ) :
    chartRangeSubmodule I Y = Submodule.span ℝ (Set.range (chartBasisVec I Y)) :=
  (rfl)

/-- Defining formula for `chartKerSubmodule`. -/
theorem chartKerSubmodule_def {n : ℕ} (J : Finset (Fin n)) (Z : ↥Jᶜ → ↥J → ℝ) :
    chartKerSubmodule J Z = Submodule.span ℝ (Set.range (chartBasisVec J Z)) :=
  (rfl)

/-- Each basis vector `chartBasisVec I Y i` belongs to `chartRangeSubmodule I Y`. -/
@[simp]
theorem chartBasisVec_mem_chartRangeSubmodule {n : ℕ} (I : Finset (Fin n))
    (Y : ↥Iᶜ → ↥I → ℝ) (i : ↥I) :
    chartBasisVec I Y i ∈ chartRangeSubmodule I Y :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Each basis vector `chartBasisVec J Z j` belongs to `chartKerSubmodule J Z`. -/
@[simp]
theorem chartBasisVec_mem_chartKerSubmodule {n : ℕ} (J : Finset (Fin n))
    (Z : ↥Jᶜ → ↥J → ℝ) (j : ↥J) :
    chartBasisVec J Z j ∈ chartKerSubmodule J Z :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Membership characterization for `chartRangeSubmodule I Y`. -/
theorem mem_chartRangeSubmodule_iff {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ chartRangeSubmodule I Y ↔ x = ∑ i : ↥I, x i.val • chartBasisVec I Y i := by
  constructor
  · intro hx
    rw [chartRangeSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (∑ k : ↥I, c k • chartBasisVec I Y k) i.val = c i := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        chartBasisVec_apply_of_mem Y _ i.property]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Subtype.coe_ne_coe.2 hk.symm]
      · intro hi''; exact absurd (Finset.mem_univ i) hi''
    rw [hi]
  · intro hx; rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (chartBasisVec_mem_chartRangeSubmodule I Y i)

/-- Membership characterization for `chartKerSubmodule J Z`. -/
theorem mem_chartKerSubmodule_iff {n : ℕ} (J : Finset (Fin n)) (Z : ↥Jᶜ → ↥J → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ chartKerSubmodule J Z ↔ x = ∑ j : ↥J, x j.val • chartBasisVec J Z j :=
  mem_chartRangeSubmodule_iff J Z x

/-- Dimension of `chartRangeSubmodule I Y`. -/
@[simp]
theorem finrank_chartRangeSubmodule {n : ℕ} (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ) :
    Module.finrank ℝ (chartRangeSubmodule I Y) = I.card := by
  rw [chartRangeSubmodule_def, finrank_span_eq_card (linearIndependent_chartBasisVec I Y),
    Fintype.card_coe]

/-- Dimension of `chartKerSubmodule J Z`. -/
@[simp]
theorem finrank_chartKerSubmodule {n : ℕ} (J : Finset (Fin n)) (Z : ↥Jᶜ → ↥J → ℝ) :
    Module.finrank ℝ (chartKerSubmodule J Z) = J.card :=
  finrank_chartRangeSubmodule J Z

/-- Open chart locus `Ω_{I, J}` where the combined family of range and kernel chart basis
vectors is linearly independent. -/
def chartOpenDomain {n : ℕ} (I J : Finset (Fin n)) : Set (ChartSpace I J) :=
  {yz | LinearIndependent ℝ (Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2))}

/-- Defining formula for `chartOpenDomain`. -/
theorem chartOpenDomain_def {n : ℕ} (I J : Finset (Fin n)) :
    chartOpenDomain I J =
      {yz | LinearIndependent ℝ (Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2))} :=
  (rfl)

/-- Membership characterization for `chartOpenDomain`. -/
@[simp, grind =]
theorem mem_chartOpenDomain_iff {n : ℕ} {I J : Finset (Fin n)} {yz : ChartSpace I J} :
    yz ∈ chartOpenDomain I J ↔
      LinearIndependent ℝ (Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2)) :=
  Iff.rfl

/-- Matrix whose rows are the combined chart basis vectors `chartBasisVec I yz.1` and
`chartBasisVec J yz.2`. -/
noncomputable def chartRowMatrix {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J) :
    Matrix (↥I ⊕ ↥J) (Fin n) ℝ :=
  Matrix.of fun s r ↦ Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2) s r

/-- Defining formula for `chartRowMatrix`. -/
theorem chartRowMatrix_def {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J) :
    chartRowMatrix I J yz =
      Matrix.of fun s r ↦ Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2) s r :=
  (rfl)

/-- Entrywise evaluation of `chartRowMatrix`. -/
@[simp, grind =]
theorem chartRowMatrix_apply {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J)
    (s : ↥I ⊕ ↥J) (r : Fin n) :
    chartRowMatrix I J yz s r = Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2) s r :=
  (rfl)

private theorem continuous_chartRowMatrix {n : ℕ} (I J : Finset (Fin n)) :
    Continuous (chartRowMatrix I J) := by
  refine continuous_matrix fun s r ↦ ?_
  simp only [chartRowMatrix_apply]
  cases s with
  | inl i =>
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
      ((continuous_chartBasisVec I i).comp continuous_fst)
  | inr j =>
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) r).comp
      ((continuous_chartBasisVec J j).comp continuous_snd)

private theorem linearIndependent_chartRowMatrix_iff {n : ℕ} (I J : Finset (Fin n))
    (yz : ChartSpace I J) :
    LinearIndependent ℝ (Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2)) ↔
      LinearIndependent ℝ (chartRowMatrix I J yz).row := by
  let eL : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hrow : (chartRowMatrix I J yz).row =
      eL.toLinearMap ∘ Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2) := by
    ext s r
    simp [eL, chartRowMatrix_apply]
  rw [hrow, eL.toLinearMap.linearIndependent_iff_of_injOn
    (eL.injective.injOn)]

/-- The chart open domain `chartOpenDomain I J` is open in `ChartSpace I J`. -/
theorem isOpen_chartOpenDomain {n : ℕ} (I J : Finset (Fin n)) :
    IsOpen (chartOpenDomain I J) := by
  classical
  have heq : chartOpenDomain I J =
      ⋃ e : (↥I ⊕ ↥J) ↪ Fin n,
        {yz : ChartSpace I J | ((chartRowMatrix I J yz).submatrix id e).det ≠ 0} := by
    ext yz
    rw [mem_chartOpenDomain_iff, Set.mem_iUnion, linearIndependent_chartRowMatrix_iff,
      Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    rfl
  rw [heq]
  refine isOpen_iUnion fun e ↦ ?_
  have hdet : Continuous fun yz : ChartSpace I J ↦
      ((chartRowMatrix I J yz).submatrix id e).det :=
    ((continuous_chartRowMatrix I J).matrix_submatrix id e).matrix_det
  exact isOpen_ne_fun hdet continuous_const

/-- Determinant characterization of `chartOpenDomain I J` when `I.card + J.card = n`. -/
theorem mem_chartOpenDomain_iff_det_ne_zero {n : ℕ} {I J : Finset (Fin n)}
    (hcard : I.card + J.card = n) (e : (↥I ⊕ ↥J) ≃ Fin n) {yz : ChartSpace I J} :
    yz ∈ chartOpenDomain I J ↔ ((chartRowMatrix I J yz).submatrix id e).det ≠ 0 := by
  classical
  rw [mem_chartOpenDomain_iff, linearIndependent_chartRowMatrix_iff,
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  constructor
  · rintro ⟨e', he'⟩
    have hbij : Function.Bijective (e'.toFun) :=
      (Fintype.bijective_iff_injective_and_card e').2 ⟨e'.injective, by simp [hcard]⟩
    let σ : Equiv.Perm (↥I ⊕ ↥J) := (Equiv.ofBijective e' hbij).trans e.symm
    have hsub : (chartRowMatrix I J yz).submatrix id e' =
        ((chartRowMatrix I J yz).submatrix id e).submatrix id σ := by
      ext i j; simp [σ]
    rw [hsub, Matrix.det_permute', mul_ne_zero_iff] at he'
    exact he'.2
  · exact fun h ↦ ⟨e.toEmbedding, h⟩

/-- Any `yz ∈ chartOpenDomain I J` with `I.card + J.card = n` yields complementary chart
subspaces. -/
theorem isCompl_chartRange_chartKer_of_mem {n : ℕ} {I J : Finset (Fin n)}
    (hcard : I.card + J.card = n) {yz : ChartSpace I J} (hyz : yz ∈ chartOpenDomain I J) :
    IsCompl (chartRangeSubmodule I yz.1) (chartKerSubmodule J yz.2) := by
  rw [mem_chartOpenDomain_iff, linearIndependent_sum] at hyz
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr hyz.2.2
  rw [finrank_chartRangeSubmodule, finrank_chartKerSubmodule, finrank_euclideanSpace_fin, hcard]

/-- Equivalence between `yz ∈ chartOpenDomain I J` and complementarity of the chart subspaces
when `I.card + J.card = n`. -/
theorem isCompl_chartRange_chartKer_iff {n : ℕ} {I J : Finset (Fin n)}
    (hcard : I.card + J.card = n) {yz : ChartSpace I J} :
    yz ∈ chartOpenDomain I J ↔ IsCompl (chartRangeSubmodule I yz.1) (chartKerSubmodule J yz.2) := by
  refine ⟨isCompl_chartRange_chartKer_of_mem hcard, fun hcomp ↦ ?_⟩
  rw [mem_chartOpenDomain_iff]
  exact (linearIndependent_chartBasisVec I yz.1).sum_type
    (linearIndependent_chartBasisVec J yz.2) hcomp.disjoint

/-- Whenever `I` and `J` are disjoint, the origin `(0 : ChartSpace I J)` lies in
`chartOpenDomain I J`. -/
theorem zero_mem_chartOpenDomain_of_disjoint {n : ℕ} {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    (0 : ChartSpace I J) ∈ chartOpenDomain I J := by
  rw [mem_chartOpenDomain_iff, Fintype.linearIndependent_iff]
  intro c hc s
  have hsum_single (A B : Finset (Fin n)) (hAB : ∀ r ∈ A, r ∉ B) (i : ↥A)
      (f : ↥A → ℝ) (g : ↥B → ℝ)
      (heq : (∑ a : ↥A, f a • chartBasisVec A 0 a + ∑ b : ↥B, g b • chartBasisVec B 0 b) = 0) :
      f i = 0 := by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i.val) heq
    have hB0 : ∑ b : ↥B, g b * chartBasisVec B 0 b i.val = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [chartBasisVec_apply, hAB i.val i.property]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    rw [hB0, add_zero, Finset.sum_eq_single i] at hcoord
    · simpa [chartBasisVec_apply_self] using hcoord
    · intro k _ hk; simp [i.property, Subtype.coe_ne_coe.2 hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum : (∑ a : ↥I, c (Sum.inl a) • chartBasisVec I 0 a +
      ∑ b : ↥J, c (Sum.inr b) • chartBasisVec J 0 b) = 0 := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Prod.fst_zero, Prod.snd_zero] using hc
  rcases s with i | j
  · exact hsum_single I J (fun r hr ↦ Finset.disjoint_left.1 hIJ hr) i _ _ hsum
  · exact hsum_single J I (fun r hr ↦ Finset.disjoint_right.1 hIJ hr) j _ _
      (by rw [add_comm]; exact hsum)

private theorem exists_chartRangeSubmodule_eq {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ (I : Finset (Fin n)) (Y : ↥Iᶜ → ↥I → ℝ),
      I.card = Module.finrank ℝ W ∧ chartRangeSubmodule I Y = W := by
  classical
  let d : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let B : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun k r ↦ (b k : EuclideanSpace ℝ (Fin n)) r
  have hB_li : LinearIndependent ℝ B.row := by
    have hb_amb : LinearIndependent ℝ fun k : Fin d ↦ (b k : EuclideanSpace ℝ (Fin n)) :=
      b.linearIndependent.map' W.subtype W.ker_subtype
    let eL : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
    have hrow : B.row = eL.toLinearMap ∘ fun k : Fin d ↦ (b k : EuclideanSpace ℝ (Fin n)) := by
      ext k r; simp [B, eL]
    exact hrow ▸ hb_amb.map' eL.toLinearMap (LinearMap.ker_eq_bot.mpr eL.injective)
  obtain ⟨e, he_det⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hB_li
  let I : Finset (Fin n) := Finset.univ.map e
  let toI : Fin d → ↥I := fun k ↦ ⟨e k, Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩⟩
  have htoI_bij : Function.Bijective toI := by
    refine ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 hy
    exact ⟨k, Subtype.ext hk⟩
  let eEquiv : Fin d ≃ ↥I := Equiv.ofBijective toI htoI_bij
  let Bsub : Matrix (Fin d) (Fin d) ℝ := B.submatrix id e
  have hBsub_mul : Bsub⁻¹ * Bsub = 1 :=
    Matrix.nonsing_inv_mul Bsub (isUnit_iff_ne_zero.2 he_det)
  let u : ↥I → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ ∑ k : Fin d, (Bsub⁻¹) (eEquiv.symm i) k • (b k : EuclideanSpace ℝ (Fin n))
  let Y : ↥Iᶜ → ↥I → ℝ := fun r i ↦ u i r.val
  have hu_eq (i : ↥I) : u i = chartBasisVec I Y i := by
    ext r
    by_cases hr : r ∈ I
    · rw [chartBasisVec_apply_of_mem Y i hr]
      let j : ↥I := ⟨r, hr⟩
      have hj_eq : r = e (eEquiv.symm j) :=
        (congrArg Subtype.val (eEquiv.apply_symm_apply j)).symm
      have hu_j : u i r = (Bsub⁻¹ * Bsub) (eEquiv.symm i) (eEquiv.symm j) := by
        dsimp [u, Bsub, B]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hj_eq]
      rw [hu_j, hBsub_mul, Matrix.one_apply]
      by_cases hij : eEquiv.symm i = eEquiv.symm j
      · have hri : r = i.val := by
          simpa [j] using congrArg Subtype.val (eEquiv.symm.injective hij).symm
        simp [hij, hri]
      · have hij' : i ≠ j := fun h ↦ hij (congrArg eEquiv.symm h)
        have hri : r ≠ i.val := fun h ↦ hij' (Subtype.ext (by simpa [j] using h.symm))
        simp [hij, hri]
    · rw [chartBasisVec_apply_of_notMem Y i hr]
  refine ⟨I, Y, by simp [I, d], Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [chartRangeSubmodule_def, Submodule.span_le, Set.range_subset_iff]
    intro i; rw [← hu_eq i]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (b k).property
  · rw [finrank_chartRangeSubmodule]; simp [I, d]

/-- **Grassmannian chart extraction**: every complementary pair `(M, K)` in
`EuclideanSpace ℝ (Fin n)` arises from some chart `(I, J)` and point `yz ∈ chartOpenDomain I J`
with `I.card = finrank ℝ M` and `J.card = finrank ℝ K`. -/
theorem exists_chart_of_isCompl {n : ℕ} {M K : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hMK : IsCompl M K) :
    ∃ (I J : Finset (Fin n)) (yz : ChartSpace I J),
      I.card = Module.finrank ℝ M ∧ J.card = Module.finrank ℝ K ∧
        yz ∈ chartOpenDomain I J ∧ chartRangeSubmodule I yz.1 = M ∧
        chartKerSubmodule J yz.2 = K := by
  obtain ⟨I, Y, hI_card, hM_eq⟩ := exists_chartRangeSubmodule_eq M
  obtain ⟨J, Z, hJ_card, hK_eq⟩ := exists_chartRangeSubmodule_eq K
  refine ⟨I, J, (Y, Z), hI_card, hJ_card, ?_, hM_eq, hK_eq⟩
  rw [mem_chartOpenDomain_iff]
  refine (linearIndependent_chartBasisVec I Y).sum_type (linearIndependent_chartBasisVec J Z) ?_
  rw [← chartRangeSubmodule_def, ← chartRangeSubmodule_def, hM_eq, hK_eq]
  exact hMK.disjoint

/-! ### Monotone Tuples, Obstruction Matrix, and Surjectivity -/

/-- Monotone `m`-tuples of indices in `I : Finset (Fin n)`. -/
abbrev MonotoneTuple {n : ℕ} (I : Finset (Fin n)) (m : ℕ) : Type :=
  {f : Fin m → ↥I // Monotone (fun r ↦ (f r).val)}

/-- Cardinality of `MonotoneTuple I m`: `(I.card + m - 1).choose m`. -/
theorem card_monotoneTuple {n : ℕ} (I : Finset (Fin n)) (m : ℕ) :
    Fintype.card (MonotoneTuple I m) = (I.card + m - 1).choose m := by
  classical
  exact (Fintype.card_congr (Sym.monotoneEquiv (↥I) m)).trans
    (by rw [Sym.card_sym_eq_choose, Fintype.card_coe])

/-- Cardinality of monotone `5`-tuples over `I`: `(I.card + 4).choose 5`. -/
theorem card_monotoneTuple_five {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card (MonotoneTuple I 5) = (I.card + 4).choose 5 := by
  rw [card_monotoneTuple]; simp

/-- Strict dimension gap: when `2 ≤ I.card`, `1 ≤ J.card`, and `I.card + J.card = n`, the
Grassmannian chart parameter dimension is strictly smaller than the number of obstruction
equations `Fintype.card (MonotoneTuple I 5 × ↥J)`. -/
theorem finrank_chartSpace_lt_card_monotoneTuple_prod {n : ℕ} {I J : Finset (Fin n)}
    (hI : 2 ≤ I.card) (hJ : 1 ≤ J.card) (hcard : I.card + J.card = n) :
    Module.finrank ℝ (ChartSpace I J) < Fintype.card (MonotoneTuple I 5 × ↥J) := by
  rw [finrank_chartSpace_of_add_eq hcard, Fintype.card_prod, card_monotoneTuple_five,
    Fintype.card_coe]
  set d := I.card
  set k := J.card
  have hdesc : 120 * (d + 4).choose 5 = (d + 4) * (d + 3) * (d + 2) * (d + 1) * d := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (d + 4) 5
    rw [show Nat.factorial 5 = 120 by decide] at h
    rw [← h, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
      show d + 4 - 0 = d + 4 from rfl, show d + 4 - 1 = d + 3 by omega,
      show d + 4 - 2 = d + 2 by omega, show d + 4 - 3 = d + 1 by omega,
      show d + 4 - 4 = d by omega]
    ring
  have h4 : 360 ≤ (d + 4) * (d + 3) * (d + 2) * (d + 1) := by
    calc 360 = 6 * 5 * 4 * 3 := by norm_num
      _ ≤ (d + 4) * (d + 3) * (d + 2) * (d + 1) := by gcongr <;> omega
  have hchoose : 3 * d ≤ (d + 4).choose 5 := by
    have hmul : 120 * (3 * d) ≤ 120 * (d + 4).choose 5 := by
      rw [hdesc]
      calc 120 * (3 * d) = 360 * d := by ring
        _ ≤ ((d + 4) * (d + 3) * (d + 2) * (d + 1)) * d := Nat.mul_le_mul_right d h4
        _ = (d + 4) * (d + 3) * (d + 2) * (d + 1) * d := by ring
    omega
  have hd_strict : 2 * d < (d + 4).choose 5 := lt_of_lt_of_le (by omega) hchoose
  calc 2 * (d * k) = (2 * d) * k := by ring
    _ < (d + 4).choose 5 * k := Nat.mul_lt_mul_of_pos_right hd_strict (by omega)

/-- Linearized obstruction matrix `L(Y, Z)` indexed by `MonotoneTuple I 5 × ↥J` (rows) and
`GridNonzero n` (columns). -/
noncomputable def obstructionMatrix {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J) :
    Matrix (MonotoneTuple I 5 × ↥J) (GridNonzero n) ℝ :=
  Matrix.of fun (α, j) q ↦
    (∏ r : Fin 5, ⟪gridVec q.val, chartBasisVec I yz.1 (α.val r)⟫_ℝ) *
      ⟪gridVec q.val, chartBasisVec J yz.2 j⟫_ℝ

/-- Defining formula for `obstructionMatrix`. -/
theorem obstructionMatrix_def {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J) :
    obstructionMatrix I J yz =
      Matrix.of fun (α, j) q ↦
        (∏ r : Fin 5, ⟪gridVec q.val, chartBasisVec I yz.1 (α.val r)⟫_ℝ) *
          ⟪gridVec q.val, chartBasisVec J yz.2 j⟫_ℝ :=
  (rfl)

/-- Entrywise evaluation of `obstructionMatrix`. -/
@[simp, grind =]
theorem obstructionMatrix_apply {n : ℕ} (I J : Finset (Fin n)) (yz : ChartSpace I J)
    (α : MonotoneTuple I 5) (j : ↥J) (q : GridNonzero n) :
    obstructionMatrix I J yz (α, j) q =
      (∏ r : Fin 5, ⟪gridVec q.val, chartBasisVec I yz.1 (α.val r)⟫_ℝ) *
        ⟪gridVec q.val, chartBasisVec J yz.2 j⟫_ℝ :=
  (rfl)

/-- Every entry of `obstructionMatrix I J` varies continuously with `yz : ChartSpace I J`. -/
theorem continuous_obstructionMatrix_entry {n : ℕ} (I J : Finset (Fin n))
    (p : MonotoneTuple I 5 × ↥J) (q : GridNonzero n) :
    Continuous fun yz : ChartSpace I J ↦ obstructionMatrix I J yz p q := by
  rcases p with ⟨α, j⟩
  simp only [obstructionMatrix_apply]
  refine Continuous.mul (continuous_finsetProd _ fun r _ ↦ ?_) ?_
  · exact continuous_const.inner ((continuous_chartBasisVec I (α.val r)).comp continuous_fst)
  · exact continuous_const.inner ((continuous_chartBasisVec J j).comp continuous_snd)

/-- `obstructionMatrix I J` varies continuously on `ChartSpace I J`. -/
theorem continuous_obstructionMatrix {n : ℕ} (I J : Finset (Fin n)) :
    Continuous (obstructionMatrix I J) :=
  continuous_matrix fun p q ↦ continuous_obstructionMatrix_entry I J p q

/-- For any column selection `S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n`, the submatrix
determinant `yz ↦ ((obstructionMatrix I J yz).submatrix id S₀).det` is continuous on
`ChartSpace I J`. -/
theorem continuous_obstructionMatrix_submatrix_det {n : ℕ} (I J : Finset (Fin n))
    (S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n) :
    Continuous fun yz : ChartSpace I J ↦ ((obstructionMatrix I J yz).submatrix id S₀).det := by
  classical
  refine Continuous.matrix_det (continuous_matrix fun p₁ p₂ ↦ ?_)
  exact continuous_obstructionMatrix_entry I J p₁ (S₀ p₂)

private noncomputable def linFormPoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℝ :=
  ∑ k : Fin n, MvPolynomial.C (v k) * MvPolynomial.X k

private theorem isHomogeneous_linFormPoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (linFormPoly v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X (v k) k

private theorem eval_linFormPoly_gridVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (q : Fin n → Fin 7) :
    MvPolynomial.eval (fun k ↦ ((q k : ℕ) : ℝ)) (linFormPoly v) = ⟪gridVec q, v⟫_ℝ := by
  simp only [linFormPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    inner_gridVec, mul_comm]

private theorem expMonomial_injective {n : ℕ} (I J : Finset (Fin n)) :
    Function.Injective fun p : MonotoneTuple I 5 × ↥J ↦
      (∑ r : Fin 5, Finsupp.single (Sum.inl (p.1.val r)) 1) + Finsupp.single (Sum.inr p.2) 1 := by
  rintro ⟨α₁, j₁⟩ ⟨α₂, j₂⟩ h
  have hj_eq : j₁ = j₂ := by
    have hr := congrArg (fun f : ↥I ⊕ ↥J →₀ ℕ ↦ f (Sum.inr j₁)) h
    simp only [add_apply, sum_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero, zero_add, Sum.inr.injEq] at hr
    by_contra hne
    rw [ite_eq_right hne] at hr
    exact one_ne_zero hr
  subst hj_eq
  have hsum :
      (∑ r : Fin 5, Finsupp.single (Sum.inl (α₁.val r) : ↥I ⊕ ↥J) 1) =
        ∑ r : Fin 5, Finsupp.single (Sum.inl (α₂.val r) : ↥I ⊕ ↥J) 1 :=
    add_right_cancel h
  have hsym_inl :
      Sym.map (Sum.inl : ↥I → ↥I ⊕ ↥J) (Sym.ofFn α₁.val) =
        Sym.map (Sum.inl : ↥I → ↥I ⊕ ↥J) (Sym.ofFn α₂.val) := by
    rw [Sym.map_ofFn, Sym.map_ofFn]
    exact Sym.sum_single_eq_sum_single_iff.1 hsum
  have hsym : Sym.ofFn α₁.val = Sym.ofFn α₂.val := by
    apply Sym.ext
    have hmap := congrArg (fun s : Sym (↥I ⊕ ↥J) 5 ↦ (s : Multiset (↥I ⊕ ↥J))) hsym_inl
    exact Multiset.map_injective Sum.inl_injective (by simpa only [Sym.coe_map] using hmap)
  exact Prod.ext
    (Subtype.ext (Sym.ofFn_injOn_monotone (α := ↥I) α₁.property α₂.property hsym)) rfl

/-- Rows of `obstructionMatrix I J yz` are linearly independent whenever `yz ∈ chartOpenDomain I J`
and `I.card + J.card = n`. -/
theorem linearIndependent_obstructionMatrix_row {n : ℕ} {I J : Finset (Fin n)}
    (hcard : I.card + J.card = n) {yz : ChartSpace I J} (hyz : yz ∈ chartOpenDomain I J) :
    LinearIndependent ℝ (obstructionMatrix I J yz).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro ξ hξ
  let Pξ : MvPolynomial (Fin n) ℝ :=
    ∑ p : MonotoneTuple I 5 × ↥J, MvPolynomial.C (ξ p) *
      ((∏ r : Fin 5, linFormPoly (chartBasisVec I yz.1 (p.1.val r))) *
        linFormPoly (chartBasisVec J yz.2 p.2))
  have hP_hom : Pξ.IsHomogeneous 6 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ ↦
      (MvPolynomial.IsHomogeneous.mul ?_ (isHomogeneous_linFormPoly _)).C_mul _
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun r ↦ linFormPoly (chartBasisVec I yz.1 (p.1.val r))) (fun _ ↦ 1)
      fun r _ ↦ isHomogeneous_linFormPoly _
  have hP_zero : Pξ = 0 := by
    refine MvPolynomial.IsHomogeneous.eq_zero_of_eval_grid_ne_zero_eq_zero hP_hom fun q ↦ ?_
    simp only [Pξ, map_sum, map_mul, map_prod, MvPolynomial.eval_C, eval_linFormPoly_gridVec,
      ← obstructionMatrix_apply]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      Pi.zero_apply] using congrFun hξ q
  let u := Sum.elim (chartBasisVec I yz.1) (chartBasisVec J yz.2)
  let b : Module.Basis (↥I ⊕ ↥J) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank' u (mem_chartOpenDomain_iff.1 hyz) (by simp [hcard])
  let eStd : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B : Matrix (Fin n) (↥I ⊕ ↥J) ℝ := Matrix.transpose (b.toMatrix eStd)
  have hB_orth (s s' : ↥I ⊕ ↥J) : ∑ k : Fin n, (b s) k * B k s' = if s' = s then 1 else 0 := by
    have hentry := congrArg (fun M : Matrix (↥I ⊕ ↥J) (↥I ⊕ ↥J) ℝ ↦ M s' s)
      (Module.Basis.toMatrix_mul_toMatrix_flip b eStd)
    have heStd (k : Fin n) : eStd.toMatrix b k s = (b s) k := by
      simp [Module.Basis.toMatrix_apply, eStd]
    simpa only [Matrix.mul_apply, Matrix.one_apply, B, Matrix.transpose_apply, heStd,
      mul_comm ((b s) _)] using hentry
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (↥I ⊕ ↥J) ℝ :=
    MvPolynomial.aeval fun k ↦ ∑ s' : ↥I ⊕ ↥J, MvPolynomial.C (B k s') * MvPolynomial.X s'
  have hφ_lin (s : ↥I ⊕ ↥J) : φ (linFormPoly (b s)) = MvPolynomial.X s := by
    simp only [φ, linFormPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ s', ∑ k, MvPolynomial.C ((b s) k) * (MvPolynomial.C (B k s') *
        MvPolynomial.X s')) =
        ∑ s', MvPolynomial.C (∑ k, (b s) k * B k s') * MvPolynomial.X s' :=
      Finset.sum_congr rfl fun s' _ ↦ by
        simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    rw [hswap, Finset.sum_eq_single s]
    · simp [hB_orth s s]
    · intro s' _ hs'; simp [hB_orth s s', hs']
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hb_inl (i : ↥I) : b (Sum.inl i) = chartBasisVec I yz.1 i := by simp [b, u]
  have hb_inr (j : ↥J) : b (Sum.inr j) = chartBasisVec J yz.2 j := by simp [b, u]
  let exp : MonotoneTuple I 5 × ↥J → (↥I ⊕ ↥J →₀ ℕ) := fun (α, j) ↦
    (∑ r : Fin 5, Finsupp.single (Sum.inl (α.val r)) 1) + Finsupp.single (Sum.inr j) 1
  have hR_zero : (∑ p : MonotoneTuple I 5 × ↥J, MvPolynomial.monomial (exp p) (ξ p)) = 0 := by
    have hφP : φ Pξ = 0 := by rw [hP_zero, map_zero]
    have hφC (c : ℝ) : φ (MvPolynomial.C c) = MvPolynomial.C c := by simp [φ]
    rw [← hφP]
    simp only [Pξ, map_sum, map_mul, map_prod, hφC, ← hb_inl, ← hb_inr, hφ_lin]
    refine Finset.sum_congr rfl fun ⟨α, j⟩ _ ↦ ?_
    have hprod_inl :
        (∏ r : Fin 5, (MvPolynomial.X (Sum.inl (α.val r)) : MvPolynomial (↥I ⊕ ↥J) ℝ)) =
        MvPolynomial.monomial (∑ r : Fin 5, Finsupp.single (Sum.inl (α.val r)) 1) 1 := by
      induction (Finset.univ : Finset (Fin 5)) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hprod :
        (∏ r : Fin 5, (MvPolynomial.X (Sum.inl (α.val r)) : MvPolynomial (↥I ⊕ ↥J) ℝ)) *
          MvPolynomial.X (Sum.inr j) = MvPolynomial.monomial (exp (α, j)) 1 := by
      rw [hprod_inl, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  intro p₀
  have hcoeff := congrArg (fun f : MvPolynomial (↥I ⊕ ↥J) ℝ ↦ f.coeff (exp p₀)) hR_zero
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single p₀] at hcoeff
  · simpa using hcoeff
  · intro p _ hp
    rw [MvPolynomial.coeff_monomial, ite_eq_right ((expMonomial_injective I J).ne hp.symm)]
  · intro hp; exact absurd (Finset.mem_univ p₀) hp

/-- For every `yz ∈ chartOpenDomain I J` with `I.card + J.card = n`, the linearized obstruction
operator `(obstructionMatrix I J yz).mulVec` is surjective onto
`MonotoneTuple I 5 × ↥J → ℝ`. -/
theorem obstructionMatrix_surjective {n : ℕ} {I J : Finset (Fin n)} (hcard : I.card + J.card = n)
    {yz : ChartSpace I J} (hyz : yz ∈ chartOpenDomain I J) :
    Function.Surjective (obstructionMatrix I J yz).mulVec := by
  classical
  have hli := linearIndependent_obstructionMatrix_row hcard hyz
  have hrank : (obstructionMatrix I J yz).rank = Fintype.card (MonotoneTuple I 5 × ↥J) :=
    hli.rank_matrix
  have hrange : LinearMap.range (obstructionMatrix I J yz).mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card]
  intro y
  have hy : y ∈ LinearMap.range (obstructionMatrix I J yz).mulVecLin := hrange ▸ Submodule.mem_top
  exact hy

/-- Invertible `N × N` submatrix extraction: for every `yz₀ ∈ chartOpenDomain I J` with
`I.card + J.card = n`, there exists an embedding `S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n`
such that the square submatrix `(obstructionMatrix I J yz₀).submatrix id S₀` has unit
determinant. -/
theorem exists_invertible_submatrix_obstructionMatrix {n : ℕ} {I J : Finset (Fin n)}
    (hcard : I.card + J.card = n) {yz₀ : ChartSpace I J} (hyz₀ : yz₀ ∈ chartOpenDomain I J) :
    ∃ S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero n,
      IsUnit ((obstructionMatrix I J yz₀).submatrix id S₀).det := by
  classical
  obtain ⟨S₀, hdet⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1
    (linearIndependent_obstructionMatrix_row hcard hyz₀)
  exact ⟨S₀, isUnit_iff_ne_zero.2 hdet⟩

/-! ### Concrete Witnesses -/

/-- **Grid unisolvence and degree-sharpness witness on `Fin 3`**: the homogeneous degree-`6`
polynomial `X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2` evaluates to `1 ≠ 0` at `gridVec ![1, 1, 1]`, whereas
`∏ k : Fin 7, (X 0 - C ((k : ℕ) : ℝ))` has partial degree `7` in `X 0` (`> 6`), vanishes on the
entire `{0, ..., 6}^3` grid, yet is nonzero. -/
theorem exists_grid_unisolvence_witness_and_sharpness :
    let p₆ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
      MvPolynomial.X 2 ^ 2
    let p₇ : MvPolynomial (Fin 3) ℝ :=
      ∏ k : Fin 7, (MvPolynomial.X 0 - MvPolynomial.C ((k : ℕ) : ℝ))
    p₆.IsHomogeneous 6 ∧
      (∃ q : GridNonzero 3, MvPolynomial.eval (fun i ↦ ((q.val i : ℕ) : ℝ)) p₆ ≠ 0) ∧
      p₇ ≠ 0 ∧ ∀ q : Fin 3 → Fin 7, MvPolynomial.eval (fun i ↦ ((q i : ℕ) : ℝ)) p₇ = 0 := by
  intro p₆ p₇
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : (MvPolynomial.X (R := ℝ) (0 : Fin 3) ^ 2).IsHomogeneous 2 :=
      MvPolynomial.isHomogeneous_X_pow 0 2
    have h1 : (MvPolynomial.X (R := ℝ) (1 : Fin 3) ^ 2).IsHomogeneous 2 :=
      MvPolynomial.isHomogeneous_X_pow 1 2
    have h2 : (MvPolynomial.X (R := ℝ) (2 : Fin 3) ^ 2).IsHomogeneous 2 :=
      MvPolynomial.isHomogeneous_X_pow 2 2
    simpa [p₆] using (h0.mul h1).mul h2
  · exact ⟨⟨fun _ ↦ 1, fun h ↦ by have h0 := congrFun h 0; simp at h0⟩, by simp [p₆]⟩
  · intro hp7
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 ↦ (7 : ℝ))) hp7
    simp only [p₇, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hev
    obtain ⟨k, hk⟩ := hev
    have heq : (k : ℕ) = 7 := Nat.cast_injective (sub_eq_zero.1 hk).symm
    omega
  · intro q
    simp only [p₇, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    exact ⟨q 0, sub_self _⟩

/-- **Lower-dimensional Lipschitz nullity witness**: the coordinate plane embedding
`x ↦ ![x 0, x 1, 0]` from `Fin 2 → ℝ` into `Fin 3 → ℝ` is `1`-Lipschitz and sends the compact
unit square `[0, 1]²` to a set of `3`-dimensional Lebesgue measure zero. -/
theorem volume_image_coordPlane_fin_three_eq_zero :
    let f : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0, x 1, 0]
    volume (f '' Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) = 0 := by
  intro f
  have hLip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff (by positivity)]
    intro i
    fin_cases i
    · simpa [f] using dist_le_pi_dist x y 0
    · simpa [f] using dist_le_pi_dist x y 1
    · simp [f]
  exact LipschitzOnWith.volume_image_pi_Icc_eq_zero (by decide : Fintype.card (Fin 2) <
    Fintype.card (Fin 3)) 0 1 hLip.lipschitzOnWith

/-- **Chart, dimension-gap, and surjective obstruction witness on `Fin 3`**: for `I = {0, 1}`
and `J = {2}`, we have `Module.finrank ℝ (ChartSpace I J) = 4 < 6`, `(0, 0) ∈ chartOpenDomain I J`,
`(obstructionMatrix I J (0, 0)).mulVec` is surjective, and an invertible `6 × 6` minor exists. -/
theorem chartOpenDomain_obstructionMatrix_witness_fin_three :
    let I : Finset (Fin 3) := {0, 1}
    let J : Finset (Fin 3) := {2}
    I.card = 2 ∧ J.card = 1 ∧
      Module.finrank ℝ (ChartSpace I J) = 4 ∧
      Fintype.card (MonotoneTuple I 5 × ↥J) = 6 ∧
      ((0 : ChartSpace I J) ∈ chartOpenDomain I J) ∧
      Function.Surjective (obstructionMatrix I J (0, 0)).mulVec ∧
      ∃ S₀ : MonotoneTuple I 5 × ↥J ↪ GridNonzero 3,
        IsUnit ((obstructionMatrix I J (0, 0)).submatrix id S₀).det := by
  intro I J
  have hI : I.card = 2 := by decide
  have hJ : J.card = 1 := by decide
  have hcard : I.card + J.card = 3 := by omega
  have hfin : Module.finrank ℝ (ChartSpace I J) = 4 := by
    rw [finrank_chartSpace_of_add_eq hcard, hI, hJ]
  have hmon : Fintype.card (MonotoneTuple I 5 × ↥J) = 6 := by
    rw [Fintype.card_prod, card_monotoneTuple_five, Fintype.card_coe, hI, hJ]
    decide
  have hopen : (0 : ChartSpace I J) ∈ chartOpenDomain I J :=
    zero_mem_chartOpenDomain_of_disjoint (by decide)
  exact ⟨hI, hJ, hfin, hmon, hopen,
    obstructionMatrix_surjective hcard hopen,
    exists_invertible_submatrix_obstructionMatrix hcard hopen⟩

/-- **Sharpness witness at dimension `d = 1` on `Fin 3`**: for `I = {0}` and `J = {1, 2}`,
the equation count `Fintype.card (MonotoneTuple I 5 × ↥J) = 2` is strictly smaller than the
chart dimension `Module.finrank ℝ (ChartSpace I J) = 4`, showing `2 ≤ I.card` is necessary in
`finrank_chartSpace_lt_card_monotoneTuple_prod`. -/
theorem finrank_chartSpace_ge_card_monotoneTuple_prod_dim_one :
    let I : Finset (Fin 3) := {0}
    let J : Finset (Fin 3) := {1, 2}
    Fintype.card (MonotoneTuple I 5 × ↥J) < Module.finrank ℝ (ChartSpace I J) := by
  intro I J
  have hI : I.card = 1 := by decide
  have hJ : J.card = 2 := by decide
  have hcard : I.card + J.card = 3 := by omega
  rw [finrank_chartSpace_of_add_eq hcard, Fintype.card_prod, card_monotoneTuple_five,
    Fintype.card_coe, hI, hJ]
  decide

end NormedSpace

end PaperLib
