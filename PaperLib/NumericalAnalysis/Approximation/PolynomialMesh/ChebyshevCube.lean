module

public import PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Order.Bounds.Basic

/-!
# Chebyshev Constants, Chebyshev Angle Nets, and Product Cube Polynomial Meshes

Reusable infrastructure for Chebyshev constants $\Lambda_m^{\mathrm{mesh}} = \sec(\pi / (2 m))$,
first-kind Chebyshev zero and Chebyshev–Lobatto angle nets on $[-1, 1]$, a shared unit-circle
polynomial root-counting lemma, Szegő's trigonometric differential inequality, an ODE cosine lower
bound around extremal points, and the product Chebyshev polynomial mesh norming theorem on
$[-1, 1]^d$.

## Main declarations

* `NumericalAnalysis.chebyshevConstant`, `NumericalAnalysis.chebyshevConstant_def`,
  `NumericalAnalysis.chebyshevConstant_zero`, `NumericalAnalysis.chebyshevConstant_two`,
  `NumericalAnalysis.chebyshevConstant_pos`, `NumericalAnalysis.one_lt_chebyshevConstant`,
  `NumericalAnalysis.chebyshevConstant_le_div`, `NumericalAnalysis.tendsto_chebyshevConstant_atTop`,
  `NumericalAnalysis.tendsto_chebyshevConstant_sub_one_mul_sq`:
  the Chebyshev mesh constant $\sec(\pi / (2 m))$ for oversampling factor $m$, algebraic bounds,
  and asymptotic rate $\sec(\pi / (2 m)) - 1 \sim \pi^2 / (8 m^2)$.
* `NumericalAnalysis.chebyshevZeroFinset`, `NumericalAnalysis.chebyshevZeroFinset_def`,
  `NumericalAnalysis.chebyshevZeroFinset_succ`,
  `NumericalAnalysis.chebyshevZeroNode_mem_chebyshevZeroFinset`,
  `NumericalAnalysis.card_chebyshevZeroFinset`, `NumericalAnalysis.chebyshevZeroFinset_subset_Ioo`,
  `NumericalAnalysis.chebyshevZeroFinset_subset_Icc`:
  finite sets of first-kind Chebyshev zeros bridged to `Polynomial.Chebyshev.chebyshevZeroNode`.
* `NumericalAnalysis.chebyshevLobattoFinset`, `NumericalAnalysis.chebyshevLobattoFinset_def`,
  `NumericalAnalysis.chebyshevLobattoFinset_eq_image_clenshawCurtisNode`,
  `NumericalAnalysis.clenshawCurtisNode_mem_chebyshevLobattoFinset`,
  `NumericalAnalysis.card_chebyshevLobattoFinset`,
  `NumericalAnalysis.chebyshevLobattoFinset_subset_Icc`:
  finite sets of Chebyshev–Lobatto extrema bridged to `Polynomial.Chebyshev.clenshawCurtisNode`.
* `NumericalAnalysis.IsChebyshevAngleNet`, `NumericalAnalysis.isChebyshevAngleNet_def`,
  `NumericalAnalysis.chebyshevZeroFinset_isChebyshevAngleNet`,
  `NumericalAnalysis.chebyshevLobattoFinset_isChebyshevAngleNet`:
  angular $\pi / (2 k)$-net property in $[-1, 1]$ and verification for Chebyshev zero and
  Chebyshev–Lobatto grids.
* `Complex.false_of_unitCircle_alternating_and_double_root`:
  root-counting contradiction on the unit circle for degree-$\le N$ complex polynomials whose
  real trigonometric factor alternates strictly at $N + 1$ period points and vanishes with zero
  derivative in an interior subinterval.
* `Real.sq_mul_sq_add_deriv_sq_le_of_isTrigPolyDegLE`,
  `Real.ge_mul_cos_of_sq_add_deriv_sq_le`, `Real.abs_ge_mul_cos_of_isMax`:
  Szegő's differential inequality $(n f(\theta))^2 + (f'(\theta))^2 \le (n M)^2$ for real
  trigonometric polynomials of degree $\le n$, and the regularized ODE cosine lower bound around
  global maxima.
* `NumericalAnalysis.cubeGrid`, `NumericalAnalysis.cubeGrid_def`,
  `NumericalAnalysis.mem_cubeGrid`, `NumericalAnalysis.card_cubeGrid`,
  `NumericalAnalysis.cubeGrid_subset_unitCube`,
  `NumericalAnalysis.supNormOn_unitCube_le_of_isChebyshevAngleNet`:
  Cartesian product grids $S^d \subset [-1, 1]^d$ and the product Chebyshev polynomial mesh
  norming inequality $\|p\|_{[-1, 1]^d} \le \sec(\pi / (2 m)) \|p\|_{S^d}$ for multivariate
  polynomials of total degree $\le n$ when $S$ is a Chebyshev angle net of order $m n$.

## References

* L. Bialas-Ciez, D. J. Kenne, A. Sommariva, M. Vianello, *Evaluating Lebesgue constants by
  Chebyshev polynomial meshes on cube, simplex and ball*, arXiv:2311.18656 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. Chebyshev Mesh Constant -/

section ChebyshevConstant

/-- The Chebyshev polynomial mesh constant $\sec(\pi / (2 m)) = (\cos(\pi / (2 m)))^{-1}$
associated with oversampling factor $m \in \mathbb{N}$. -/
noncomputable def chebyshevConstant (m : ℕ) : ℝ :=
  (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹

/-- Definitional unfolding of `NumericalAnalysis.chebyshevConstant`. -/
theorem chebyshevConstant_def (m : ℕ) :
    chebyshevConstant m = (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ := rfl

/-- At $m = 0$, totalized division gives `chebyshevConstant 0 = 1`. -/
@[simp, grind =]
theorem chebyshevConstant_zero : chebyshevConstant 0 = 1 := by
  simp [chebyshevConstant_def]

/-- At $m = 2$, `chebyshevConstant 2 = Real.sqrt 2`. -/
@[simp, grind =]
theorem chebyshevConstant_two : chebyshevConstant 2 = Real.sqrt 2 := by
  rw [chebyshevConstant_def, show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by ring,
    Real.cos_pi_div_four, inv_div]
  have hsq : 0 < Real.sqrt 2 := by positivity
  field_simp
  norm_num

/-- Positivity of `chebyshevConstant m` for $m \ge 2$. -/
theorem chebyshevConstant_pos {m : ℕ} (hm : 2 ≤ m) : 0 < chebyshevConstant m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have h2 : Real.pi / (2 * (m : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity)
      (by exact_mod_cast (by omega : 2 < 2 * m))
  exact inv_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)

/-- Strict lower bound `1 < chebyshevConstant m` for $m \ge 2$. -/
theorem one_lt_chebyshevConstant {m : ℕ} (hm : 2 ≤ m) : 1 < chebyshevConstant m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have h2 : Real.pi / (2 * (m : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity)
      (by exact_mod_cast (by omega : 2 < 2 * m))
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hcos_lt : Real.cos (Real.pi / (2 * (m : ℝ))) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨h1.le, h2.le.trans (half_le_self Real.pi_pos.le)⟩ h1
  exact (one_lt_inv₀ hcos_pos).mpr hcos_lt

/-- Rational upper bound `chebyshevConstant m ≤ m / (m - 1)` for $m \ge 2$, proved via Jordan's
inequality on $\sin(\pi / 2 - \pi / (2 m))$. -/
theorem chebyshevConstant_le_div {m : ℕ} (hm : 2 ≤ m) :
    chebyshevConstant m ≤ (m : ℝ) / ((m : ℝ) - 1) := by
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set θ : ℝ := Real.pi / 2 - Real.pi / (2 * (m : ℝ))
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    linarith [show 0 < Real.pi / (2 * (m : ℝ)) by positivity]
  have hsin := Real.mul_le_sin hθ_nonneg hθ_le
  have hcos_eq : Real.cos (Real.pi / (2 * (m : ℝ))) = Real.sin θ := by
    dsimp [θ]
    rw [← Real.sin_pi_div_two_sub]
  have hmul_eq : 2 / Real.pi * θ = ((m : ℝ) - 1) / (m : ℝ) := by
    dsimp [θ]
    field_simp [Real.pi_ne_zero, show (m : ℝ) ≠ 0 by linarith]
  have hlow_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos (by linarith) (by linarith)
  have hlow_le : ((m : ℝ) - 1) / (m : ℝ) ≤ Real.cos (Real.pi / (2 * (m : ℝ))) := by
    rw [hcos_eq, ← hmul_eq]
    exact hsin
  rw [chebyshevConstant_def]
  exact (inv_anti₀ hlow_pos hlow_le).trans_eq (inv_div ((m : ℝ) - 1) (m : ℝ))

/-- Convergence `chebyshevConstant m → 1` as $m \to \infty$. -/
theorem tendsto_chebyshevConstant_atTop :
    Filter.Tendsto chebyshevConstant Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun m : ℕ ↦ Real.pi / (2 * (m : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hcos : Filter.Tendsto (fun m : ℕ ↦ Real.cos (Real.pi / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp harg
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹)
      Filter.atTop (nhds 1) := by
    simpa using hcos.inv₀ one_ne_zero
  exact hinv

/-- Second-order asymptotic rate `(chebyshevConstant m - 1) * m ^ 2 → π ^ 2 / 8` as $m \to \infty$.
-/
theorem tendsto_chebyshevConstant_sub_one_mul_sq :
    Filter.Tendsto (fun m : ℕ ↦ (chebyshevConstant m - 1) * (m : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
  let x : ℕ → ℝ := fun m ↦ Real.pi / (2 * (m : ℝ))
  let y : ℕ → ℝ := fun m ↦ x m / 2
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hy_tendsto : Filter.Tendsto y Filter.atTop (nhds 0) := by
    simpa [y] using hx_tendsto.div_const 2
  have hy_ne : Filter.Tendsto y Filter.atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hy_tendsto, Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    dsimp [y, x]
    exact div_ne_zero (div_ne_zero Real.pi_ne_zero (by positivity)) two_ne_zero
  have hsinc0 : Filter.Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_sin 0)
    refine hd.congr fun u ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hsinc : Filter.Tendsto (fun m : ℕ ↦ Real.sin (y m) / y m) Filter.atTop (nhds 1) :=
    hsinc0.comp hy_ne
  have hcos : Filter.Tendsto (fun m : ℕ ↦ Real.cos (x m)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp hx_tendsto
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ (Real.pi ^ 2 / 8) * (Real.cos (x m))⁻¹ * (Real.sin (y m) / y m) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 8)) := by
    have hprod :=
      ((tendsto_const_nhds (x := Real.pi ^ 2 / 8)).mul (hcos.inv₀ one_ne_zero)).mul
        (hsinc.pow 2)
    simpa using hprod
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcos_pos : 0 < Real.cos (x m) := by
    have h1 : 0 < x m := by dsimp [x]; positivity
    have h2 : x m < Real.pi / 2 := by
      dsimp [x]
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity)
        (by exact_mod_cast (by omega : 2 < 2 * m))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have h1c : 1 - Real.cos (x m) = 2 * Real.sin (y m) ^ 2 := by
    rw [show x m = 2 * y m by dsimp [y]; ring, Real.cos_two_mul']
    linear_combination -Real.cos_sq_add_sin_sq (y m)
  change (Real.pi ^ 2 / 8) * (Real.cos (x m))⁻¹ * (Real.sin (y m) / y m) ^ 2 =
    ((Real.cos (x m))⁻¹ - 1) * (m : ℝ) ^ 2
  have hsub : (Real.cos (x m))⁻¹ - 1 = 2 * Real.sin (y m) ^ 2 / Real.cos (x m) := by
    rw [← h1c]
    field_simp [hcos_pos.ne']
  rw [hsub]
  dsimp [y, x] at hcos_pos ⊢
  field_simp [Real.pi_ne_zero, hm_pos.ne', hcos_pos.ne']
  ring

end ChebyshevConstant

/-! ### 2. Chebyshev Zero and Chebyshev–Lobatto Point Sets and Angle Nets -/

section AngleNets

/-- The finite set of $k$ first-kind Chebyshev zero nodes
$\cos((2 j + 1)\pi / (2 k))$ for $0 \le j < k$. -/
noncomputable def chebyshevZeroFinset (k : ℕ) : Finset ℝ :=
  (Finset.range k).image fun j : ℕ ↦ Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ)))

/-- Definitional unfolding of `NumericalAnalysis.chebyshevZeroFinset`. -/
theorem chebyshevZeroFinset_def (k : ℕ) :
    chebyshevZeroFinset k =
      (Finset.range k).image fun j : ℕ ↦
        Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) := rfl

/-- For $k = 0$, `chebyshevZeroFinset 0` is empty. -/
@[simp, grind =]
theorem chebyshevZeroFinset_zero : chebyshevZeroFinset 0 = ∅ := by
  simp [chebyshevZeroFinset_def]

/-- Membership characterization for `NumericalAnalysis.chebyshevZeroFinset`. -/
@[simp, grind =]
theorem mem_chebyshevZeroFinset {k : ℕ} {x : ℝ} :
    x ∈ chebyshevZeroFinset k ↔
      ∃ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))) = x := by
  simp [chebyshevZeroFinset_def]

/-- Bridge between `chebyshevZeroFinset (n + 1)` and `Polynomial.Chebyshev.chebyshevZeroNode n`. -/
theorem chebyshevZeroFinset_succ (n : ℕ) :
    chebyshevZeroFinset (n + 1) =
      Finset.univ.image (Polynomial.Chebyshev.chebyshevZeroNode n) := by
  ext x
  simp only [mem_chebyshevZeroFinset, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, Polynomial.Chebyshev.chebyshevZeroNode_def]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨j, rfl⟩
    refine ⟨j.val, j.isLt, ?_⟩
    push_cast
    rfl

/-- Every first-kind Chebyshev zero node belongs to `chebyshevZeroFinset (n + 1)`. -/
theorem chebyshevZeroNode_mem_chebyshevZeroFinset (n : ℕ) (j : Fin (n + 1)) :
    Polynomial.Chebyshev.chebyshevZeroNode n j ∈ chebyshevZeroFinset (n + 1) := by
  rw [chebyshevZeroFinset_succ]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Cardinality `(chebyshevZeroFinset k).card = k` for $k \ge 1$. -/
theorem card_chebyshevZeroFinset {k : ℕ} (hk : 1 ≤ k) :
    (chebyshevZeroFinset k).card = k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [chebyshevZeroFinset_succ,
    Finset.card_image_of_injective _ (Polynomial.Chebyshev.injective_chebyshevZeroNode n),
    Finset.card_univ, Fintype.card_fin]

/-- Every node in `chebyshevZeroFinset k` lies strictly inside the open interval $(-1, 1)$. -/
theorem chebyshevZeroFinset_subset_Ioo (k : ℕ) :
    (chebyshevZeroFinset k : Set ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
  intro x hx
  rw [Finset.mem_coe, mem_chebyshevZeroFinset] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set θ : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hnum : 2 * (j : ℝ) + 1 < 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 < 2 * k)
    nlinarith [Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt.le⟩ hθ_pos

/-- Every node in `chebyshevZeroFinset k` lies in $[-1, 1]$. -/
theorem chebyshevZeroFinset_subset_Icc (k : ℕ) :
    (chebyshevZeroFinset k : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 :=
  (chebyshevZeroFinset_subset_Ioo k).trans Set.Ioo_subset_Icc_self

/-- The finite set of $k + 1$ Chebyshev–Lobatto nodes $\cos(j\pi / k)$ for $0 \le j \le k$. -/
noncomputable def chebyshevLobattoFinset (k : ℕ) : Finset ℝ :=
  (Finset.range (k + 1)).image fun j : ℕ ↦ Real.cos ((j : ℝ) * Real.pi / (k : ℝ))

/-- Definitional unfolding of `NumericalAnalysis.chebyshevLobattoFinset`. -/
theorem chebyshevLobattoFinset_def (k : ℕ) :
    chebyshevLobattoFinset k =
      (Finset.range (k + 1)).image fun j : ℕ ↦ Real.cos ((j : ℝ) * Real.pi / (k : ℝ)) := rfl

/-- Membership characterization for `NumericalAnalysis.chebyshevLobattoFinset`. -/
@[simp, grind =]
theorem mem_chebyshevLobattoFinset {k : ℕ} {x : ℝ} :
    x ∈ chebyshevLobattoFinset k ↔
      ∃ j ∈ Finset.range (k + 1), Real.cos ((j : ℝ) * Real.pi / (k : ℝ)) = x := by
  simp [chebyshevLobattoFinset_def]

/-- Bridge between `chebyshevLobattoFinset k` and `Polynomial.Chebyshev.clenshawCurtisNode k`. -/
theorem chebyshevLobattoFinset_eq_image_clenshawCurtisNode (k : ℕ) :
    chebyshevLobattoFinset k =
      Finset.univ.image (Polynomial.Chebyshev.clenshawCurtisNode k) := by
  ext x
  simp only [mem_chebyshevLobattoFinset, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and, Polynomial.Chebyshev.clenshawCurtisNode_eq_cos]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨j.val, j.isLt, h⟩⟩

/-- Every Chebyshev–Lobatto node belongs to `chebyshevLobattoFinset k`. -/
theorem clenshawCurtisNode_mem_chebyshevLobattoFinset (k : ℕ) (j : Fin (k + 1)) :
    Polynomial.Chebyshev.clenshawCurtisNode k j ∈ chebyshevLobattoFinset k := by
  rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, mem_chebyshevLobattoFinset]
  exact ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩

/-- Exact cardinality `(chebyshevLobattoFinset k).card = k + 1` for every `k : ℕ`. -/
theorem card_chebyshevLobattoFinset (k : ℕ) :
    (chebyshevLobattoFinset k).card = k + 1 := by
  rw [chebyshevLobattoFinset_eq_image_clenshawCurtisNode k,
    Finset.card_image_of_injective _ (Polynomial.Chebyshev.injective_clenshawCurtisNode k),
    Finset.card_univ, Fintype.card_fin]

/-- Every node in `chebyshevLobattoFinset k` lies in $[-1, 1]$. -/
theorem chebyshevLobattoFinset_subset_Icc (k : ℕ) :
    (chebyshevLobattoFinset k : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro x hx
  rw [Finset.mem_coe, mem_chebyshevLobattoFinset] at hx
  rcases hx with ⟨_, _, rfl⟩
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- A finite set $S \subset [-1, 1]$ is a *Chebyshev angle net of order $k$* if $S$ is nonempty and
the angles $\{\arccos x : x \in S\}$ form a $\pi / (2 k)$-net in $[0, \pi]$. -/
def IsChebyshevAngleNet (S : Finset ℝ) (k : ℕ) : Prop :=
  (S : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧ S.Nonempty ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ x ∈ S, |θ - Real.arccos x| ≤ Real.pi / (2 * (k : ℝ))

/-- Definitional unfolding of `NumericalAnalysis.IsChebyshevAngleNet`. -/
theorem isChebyshevAngleNet_def (S : Finset ℝ) (k : ℕ) :
    IsChebyshevAngleNet S k ↔
      (S : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1 ∧ S.Nonempty ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
          ∃ x ∈ S, |θ - Real.arccos x| ≤ Real.pi / (2 * (k : ℝ)) := Iff.rfl

/-- The empty finset is never a Chebyshev angle net. -/
@[simp]
theorem not_isChebyshevAngleNet_empty (k : ℕ) : ¬ IsChebyshevAngleNet ∅ k := by
  simp [isChebyshevAngleNet_def]

/-- For $k \ge 1$, the $k$-point first-kind Chebyshev zero finset `chebyshevZeroFinset k` is a
Chebyshev angle net of order $k$. -/
theorem chebyshevZeroFinset_isChebyshevAngleNet {k : ℕ} (hk : 1 ≤ k) :
    IsChebyshevAngleNet (chebyshevZeroFinset k) k := by
  refine ⟨chebyshevZeroFinset_subset_Icc k, ?_, fun θ hθ ↦ ?_⟩
  · exact ⟨_, mem_chebyshevZeroFinset.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hθ0 : 0 ≤ θ := hθ.1
    set u : ℝ := (k : ℝ) * θ / Real.pi
    have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ k := by
      dsimp [u]
      rw [div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left hθ.2 hk_pos.le
    set j : ℕ := min (Nat.floor u) (k - 1)
    have hj_lt : j < k := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hk Nat.zero_lt_one)
    have hj_le_u : (j : ℝ) ≤ u := by
      exact le_trans (by exact_mod_cast min_le_left (Nat.floor u) (k - 1))
        (Nat.floor_le hu_nonneg)
    have hu_le_succ : u ≤ (j : ℝ) + 1 := by
      rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
      · have hfl_lt : Nat.floor u < k := (Nat.floor_lt hu_nonneg).mpr hu_lt
        have hj_eq : j = Nat.floor u := min_eq_left (Nat.le_pred_of_lt hfl_lt)
        rw [hj_eq]
        exact (Nat.lt_floor_add_one u).le
      · have hfl_eq : Nat.floor u = k := by rw [hu_eq, Nat.floor_natCast]
        have hj_eq : j = k - 1 := by simp [j, hfl_eq]
        rw [hj_eq, Nat.cast_sub hk, Nat.cast_one]
        linarith
    set φ : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * (k : ℝ))
    have hφ_nonneg : 0 ≤ φ := by dsimp [φ]; positivity
    have hφ_le : φ ≤ Real.pi := by
      dsimp [φ]
      rw [div_le_iff₀ (by positivity)]
      have hnum : 2 * (j : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * k)
      nlinarith [Real.pi_pos]
    refine ⟨Real.cos φ, mem_chebyshevZeroFinset.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
    rw [Real.arccos_cos hφ_nonneg hφ_le, abs_le]
    have hθ_eq : θ = Real.pi / (k : ℝ) * u := by
      dsimp [u]
      field_simp [Real.pi_ne_zero, hk_pos.ne']
    have hφ_eq : φ = Real.pi / (k : ℝ) * ((j : ℝ) + 1 / 2) := by
      dsimp [φ]
      field_simp [hk_pos.ne']
    have hpi_k : 0 < Real.pi / (k : ℝ) := by positivity
    rw [hθ_eq, hφ_eq, ← mul_sub]
    constructor
    · rw [show -(Real.pi / (2 * (k : ℝ))) = Real.pi / (k : ℝ) * (-(1 / 2)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpi_k.le
    · rw [show Real.pi / (2 * (k : ℝ)) = Real.pi / (k : ℝ) * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpi_k.le

/-- For $k \ge 1$, the $(k + 1)$-point Chebyshev–Lobatto finset `chebyshevLobattoFinset k` is a
Chebyshev angle net of order $k$. -/
theorem chebyshevLobattoFinset_isChebyshevAngleNet {k : ℕ} (hk : 1 ≤ k) :
    IsChebyshevAngleNet (chebyshevLobattoFinset k) k := by
  refine ⟨chebyshevLobattoFinset_subset_Icc k, ?_, fun θ hθ ↦ ?_⟩
  · exact ⟨_, mem_chebyshevLobattoFinset.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), rfl⟩⟩
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hθ0 : 0 ≤ θ := hθ.1
    set u : ℝ := (k : ℝ) * θ / Real.pi
    have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ k := by
      dsimp [u]
      rw [div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left hθ.2 hk_pos.le
    set j : ℕ := Nat.floor (u + 1 / 2)
    have hj_lt : j < k + 1 := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      push_cast
      linarith
    have hj_le : (j : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by positivity)
    have hu_lt : u + 1 / 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
    set φ : ℝ := (j : ℝ) * Real.pi / (k : ℝ)
    have hφ_nonneg : 0 ≤ φ := by dsimp [φ]; positivity
    have hφ_le : φ ≤ Real.pi := by
      dsimp [φ]
      rw [div_le_iff₀ hk_pos]
      have hj_le_k : (j : ℝ) ≤ k := by exact_mod_cast (Nat.lt_succ_iff.mp hj_lt)
      exact (mul_le_mul_of_nonneg_right hj_le_k Real.pi_pos.le).trans_eq (mul_comm _ _)
    refine ⟨Real.cos φ, mem_chebyshevLobattoFinset.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
    rw [Real.arccos_cos hφ_nonneg hφ_le, abs_le]
    have hθ_eq : θ = Real.pi / (k : ℝ) * u := by
      dsimp [u]
      field_simp [Real.pi_ne_zero, hk_pos.ne']
    have hφ_eq : φ = Real.pi / (k : ℝ) * (j : ℝ) := by
      dsimp [φ]
      ring
    have hpi_k : 0 < Real.pi / (k : ℝ) := by positivity
    rw [hθ_eq, hφ_eq, ← mul_sub]
    constructor
    · rw [show -(Real.pi / (2 * (k : ℝ))) = Real.pi / (k : ℝ) * (-(1 / 2)) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpi_k.le
    · rw [show Real.pi / (2 * (k : ℝ)) = Real.pi / (k : ℝ) * (1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hpi_k.le

end AngleNets

end NumericalAnalysis

/-! ### 3. Shared Unit-Circle Polynomial Root-Counting Lemma -/

namespace Complex

/-- Unit-circle polynomial root-counting contradiction: if $N \ge 1$, $P \in \mathbb{C}[X]$ has
$\deg P \le N$, $\gamma : \mathbb{R} \to \mathbb{C}$ is nonvanishing and continuous at
$\tau^*$, and $h : \mathbb{R} \to \mathbb{R}$ is continuous with
$P(e^{i\tau}) = \gamma(\tau)\,h(\tau)$ everywhere, then $h$ cannot simultaneously alternate
strictly in sign across $N + 1$ strictly increasing points $\tau_0 < \dots < \tau_N = \tau_0 + 2\pi$
and have a critical zero $h(\tau^*) = h'(\tau^*) = 0$ in an interior subinterval
$(\tau_{k_0}, \tau_{k_0 + 1})$. (Continuity of $\gamma$ at $\tau^*$ prevents $1/\gamma$ from
absorbing multiplicity at $\tau^*$.) -/
theorem false_of_unitCircle_alternating_and_double_root
    {N : ℕ} (hN : 1 ≤ N) {P : ℂ[X]} (hP : P.natDegree ≤ N)
    {γ : ℝ → ℂ} (hγ_ne : ∀ τ : ℝ, γ τ ≠ 0)
    {h : ℝ → ℝ} (hc : Continuous h)
    (hP_eq : ∀ τ : ℝ, P.eval (Complex.exp (Complex.I * τ)) = γ τ * (h τ : ℂ))
    {τ : Fin (N + 1) → ℝ} (hτ_mono : StrictMono τ)
    (hτ_per : τ ⟨N, Nat.lt_succ_self N⟩ = τ 0 + 2 * Real.pi)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (halt : ∀ k : Fin (N + 1), 0 < s * (-1 : ℝ) ^ (k : ℕ) * h (τ k))
    {k₀ : Fin N} {τStar : ℝ}
    (hτStar_mem : τStar ∈ Set.Ioo (τ k₀.castSucc) (τ k₀.succ))
    (hτStar_zero : h τStar = 0) (hτStar_deriv : HasDerivAt h 0 τStar)
    (hγ_cont : ContinuousAt γ τStar) : False := by
  have hP_ne : P ≠ 0 := by
    have h0 := halt 0
    simp only [Fin.val_zero, pow_zero, mul_one] at h0
    have hh0 : h (τ 0) ≠ 0 := right_ne_zero_of_mul h0.ne'
    have hev : P.eval (Complex.exp (Complex.I * τ 0)) ≠ 0 := by
      rw [hP_eq]
      exact mul_ne_zero (hγ_ne (τ 0)) (Complex.ofReal_ne_zero.mpr hh0)
    intro hP0
    simp [hP0] at hev
  have hexists_root : ∀ k : Fin N, ∃ t ∈ Set.Ioo (τ k.castSucc) (τ k.succ), h t = 0 := by
    intro k
    have hab : τ k.castSucc < τ k.succ := hτ_mono Fin.castSucc_lt_succ
    have ha := halt k.castSucc
    have hb := halt k.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
    rcases hs with rfl | rfl
    · simp only [one_mul] at ha hb
      rcases neg_one_pow_eq_or ℝ (k : ℕ) with hk_sgn | hk_sgn
      · have ha' : 0 < h (τ k.castSucc) := by simpa [hk_sgn] using ha
        have hb' : h (τ k.succ) < 0 := by
          rw [pow_succ, hk_sgn] at hb
          linarith
        exact intermediate_value_Ioo' hab.le hc.continuousOn ⟨hb', ha'⟩
      · have ha' : h (τ k.castSucc) < 0 := by
          rw [hk_sgn] at ha
          linarith
        have hb' : 0 < h (τ k.succ) := by
          rw [pow_succ, hk_sgn] at hb
          linarith
        exact intermediate_value_Ioo hab.le hc.continuousOn ⟨ha', hb'⟩
    · rcases neg_one_pow_eq_or ℝ (k : ℕ) with hk_sgn | hk_sgn
      · have ha' : h (τ k.castSucc) < 0 := by
          rw [hk_sgn] at ha
          linarith
        have hb' : 0 < h (τ k.succ) := by
          rw [pow_succ, hk_sgn] at hb
          linarith
        exact intermediate_value_Ioo hab.le hc.continuousOn ⟨ha', hb'⟩
      · have ha' : 0 < h (τ k.castSucc) := by
          rw [hk_sgn] at ha
          linarith
        have hb' : h (τ k.succ) < 0 := by
          rw [pow_succ, hk_sgn] at hb
          linarith
        exact intermediate_value_Ioo' hab.le hc.continuousOn ⟨hb', ha'⟩
  classical
  let t : Fin N → ℝ := fun k ↦
    if hk : k = k₀ then τStar else Classical.choose (hexists_root k)
  have ht_mem : ∀ k : Fin N, t k ∈ Set.Ioo (τ k.castSucc) (τ k.succ) := by
    intro k
    dsimp [t]
    split_ifs with hk
    · subst hk
      exact hτStar_mem
    · exact (Classical.choose_spec (hexists_root k)).1
  have ht_zero : ∀ k : Fin N, h (t k) = 0 := by
    intro k
    dsimp [t]
    split_ifs with hk
    · subst hk
      exact hτStar_zero
    · exact (Classical.choose_spec (hexists_root k)).2
  have ht_mono : StrictMono t := by
    intro j k hjk
    have hsucc : j.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hjk
    exact lt_of_lt_of_le (ht_mem j).2
      (le_trans (hτ_mono.monotone hsucc) (ht_mem k).1.le)
  have ht_range : ∀ k : Fin N, t k ∈ Set.Ioo (τ 0) (τ 0 + 2 * Real.pi) := by
    intro k
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (hτ_mono.monotone (Fin.zero_le k.castSucc)) (ht_mem k).1
    · rw [← hτ_per]
      exact lt_of_lt_of_le (ht_mem k).2 (hτ_mono.monotone (Fin.le_last k.succ))
  let z : Fin N → ℂ := fun k ↦ Complex.exp (Complex.I * t k)
  have hz_inj : Function.Injective z := by
    intro j k hjk
    rcases Complex.exp_eq_exp_iff_exists_int.mp hjk with ⟨m, hm⟩
    have hdiff : t j - t k = 2 * (m : ℝ) * Real.pi := by
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ Complex.I_ne_zero
      push_cast
      linear_combination hm
    have hj_rng := ht_range j
    have hk_rng := ht_range k
    have hlo : -(2 * Real.pi) < 2 * (m : ℝ) * Real.pi := by linarith [hj_rng.1, hk_rng.2]
    have hhi : 2 * (m : ℝ) * Real.pi < 2 * Real.pi := by linarith [hj_rng.2, hk_rng.1]
    have hm1 : (-1 : ℤ) < m := by
      exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < m)
    have hm2 : m < 1 := by
      exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 1)
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, mul_zero, zero_mul, sub_eq_zero] at hdiff
    exact ht_mono.injective hdiff
  have hz_mem : ∀ k : Fin N, z k ∈ P.roots := by
    intro k
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp [z]
    rw [hP_eq, ht_zero k, Complex.ofReal_zero, mul_zero]
  let z₀ : ℂ := Complex.exp (Complex.I * τStar)
  have hzk₀ : z k₀ = z₀ := by simp [z, z₀, t]
  have hPz₀ : P.eval z₀ = 0 := by
    rw [← hzk₀]
    exact (Polynomial.mem_roots hP_ne).mp (hz_mem k₀)
  have hd_left : HasDerivAt (fun τ : ℝ ↦ P.eval (Complex.exp (Complex.I * (τ : ℂ))))
      (P.derivative.eval z₀ * (z₀ * Complex.I)) τStar := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) Complex.I τStar := by
      simpa using ((hasDerivAt_id (τStar : ℂ)).const_mul Complex.I).comp_ofReal
    exact (Polynomial.hasDerivAt P z₀).comp τStar h1.cexp
  have hd_right : HasDerivAt (fun τ : ℝ ↦ γ τ * (h τ : ℂ)) 0 τStar := by
    have hsl : Filter.Tendsto (slope h τStar) (𝓝[≠] τStar) (nhds 0) :=
      hasDerivAt_iff_tendsto_slope.mp hτStar_deriv
    have hslC : Filter.Tendsto (fun τ : ℝ ↦ ((slope h τStar τ : ℝ) : ℂ))
        (𝓝[≠] τStar) (nhds 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsl
    have hγ_tend : Filter.Tendsto γ (𝓝[≠] τStar) (nhds (γ τStar)) :=
      hγ_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Filter.Tendsto (fun τ : ℝ ↦ γ τ * ((slope h τStar τ : ℝ) : ℂ))
        (𝓝[≠] τStar) (nhds (γ τStar * 0)) := hγ_tend.mul hslC
    rw [mul_zero] at hprod
    have hslope_eq : slope (fun τ : ℝ ↦ γ τ * (h τ : ℂ)) τStar =
        fun τ : ℝ ↦ γ τ * ((slope h τStar τ : ℝ) : ℂ) := by
      ext τ
      simp only [slope_def_field, slope_def_module, hτStar_zero, Complex.ofReal_zero, mul_zero,
        sub_zero]
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hasDerivAt_iff_tendsto_slope, hslope_eq]
    exact hprod
  have heq_fn : (fun τ : ℝ ↦ P.eval (Complex.exp (Complex.I * (τ : ℂ)))) =
      fun τ : ℝ ↦ γ τ * (h τ : ℂ) := funext hP_eq
  have hd_eval : P.derivative.eval z₀ = 0 := by
    have huniq := hd_left.unique (heq_fn ▸ hd_right)
    exact mul_eq_zero.mp huniq |>.resolve_right
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  have hcount : 2 ≤ P.roots.count z₀ := by
    rcases Polynomial.dvd_iff_isRoot.mpr hPz₀ with ⟨Q, hPQ⟩
    have hdP : P.derivative = Q + (Polynomial.X - Polynomial.C z₀) * Q.derivative := by
      rw [hPQ]
      simp
    have hQz₀ : Q.eval z₀ = 0 := by
      have h0 := congr_arg (Polynomial.eval z₀) hdP
      simpa [hd_eval] using h0.symm
    rcases Polynomial.dvd_iff_isRoot.mpr hQz₀ with ⟨R, hQR⟩
    have hPR : P = (Polynomial.X - Polynomial.C z₀) * ((Polynomial.X - Polynomial.C z₀) * R) := by
      rw [hPQ, hQR]
    have hX_ne : Polynomial.X - Polynomial.C z₀ ≠ 0 := Polynomial.X_sub_C_ne_zero z₀
    have hR_ne : R ≠ 0 := by
      intro hR0
      apply hP_ne
      rw [hPR, hR0, mul_zero, mul_zero]
    have hXR_ne : (Polynomial.X - Polynomial.C z₀) * R ≠ 0 := mul_ne_zero hX_ne hR_ne
    rw [hPR, Polynomial.roots_mul (mul_ne_zero hX_ne hXR_ne), Polynomial.roots_mul hXR_ne,
      Polynomial.roots_X_sub_C]
    simp only [Multiset.count_add, Multiset.count_singleton_self]
    omega
  have hmem_erase : ∀ k : Fin N, z k ∈ P.roots.erase z₀ := by
    intro k
    by_cases hk : k = k₀
    · subst hk
      rw [hzk₀, ← Multiset.count_pos, Multiset.count_erase_self]
      omega
    · exact Multiset.mem_erase_of_ne (by rw [← hzk₀]; exact hz_inj.ne hk) |>.mpr (hz_mem k)
  have hsub : Finset.univ.image z ⊆ (P.roots.erase z₀).toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hmem_erase k)
  have hcard1 : N ≤ (P.roots.erase z₀).card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans (Multiset.toFinset_card_le _)
  have hcard2 : (P.roots.erase z₀).card + 1 = P.roots.card :=
    Multiset.card_erase_add_one ((Polynomial.mem_roots hP_ne).mpr hPz₀)
  have hcard3 : P.roots.card ≤ N := (Polynomial.card_roots' P).trans hP
  rw [← Nat.sub_add_cancel hN] at hcard3
  omega

end Complex

/-! ### 4. Szegő's Differential Inequality and ODE Cosine Lower Bound -/

namespace Real

private lemma differentiable_of_isTrigPolyDegLE {n : ℕ} {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE n (fun θ ↦ (f θ : ℂ))) : Differentiable ℝ f := by
  rcases hf with ⟨a, b, hfab⟩
  have hsum : f = fun θ : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        ((a k).re * Real.cos ((k : ℝ) * θ) + (b k).re * Real.sin ((k : ℝ) * θ)) := by
    ext θ
    have hre := congr_arg Complex.re (hfab θ)
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re, Complex.mul_re] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcos_re : (Complex.cos ((k : ℂ) * (θ : ℂ))).re = Real.cos ((k : ℝ) * θ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
    have hcos_im : (Complex.cos ((k : ℂ) * (θ : ℂ))).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
    have hsin_re : (Complex.sin ((k : ℂ) * (θ : ℂ))).re = Real.sin ((k : ℝ) * θ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re]
    have hsin_im : (Complex.sin ((k : ℂ) * (θ : ℂ))).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im]
    rw [hcos_re, hcos_im, hsin_re, hsin_im]
    ring
  rw [hsum]
  fun_prop

private lemma isTrigPolyDegLE_cos_nat_mul_add {n : ℕ} (r α : ℝ) :
    Complex.IsTrigPolyDegLE n (fun u : ℝ ↦ ((r * Real.cos ((n : ℝ) * u + α) : ℝ) : ℂ)) := by
  have h1 := Complex.isTrigPolyDegLE_cos_sin (k := n) (d := n) le_rfl
    ((r * Real.cos α : ℝ) : ℂ) ((-(r * Real.sin α) : ℝ) : ℂ)
  refine h1.congr fun u ↦ ?_
  have hcos : Complex.cos ((n : ℂ) * (u : ℂ)) = (Real.cos ((n : ℝ) * u) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
  have hsin : Complex.sin ((n : ℂ) * (u : ℂ)) = (Real.sin ((n : ℝ) * u) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_sin]
  rw [hcos, hsin]
  push_cast
  rw [Complex.cos_add]
  ring

private lemma exists_unitCircle_poly_of_isTrigPolyDegLE {n : ℕ} {h : ℝ → ℝ}
    (hh : Complex.IsTrigPolyDegLE n (fun u ↦ (h u : ℂ))) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * n ∧
      ∀ u : ℝ, P.eval (Complex.exp (Complex.I * u)) =
        Complex.exp (Complex.I * n * u) * (h u : ℂ) := by
  rcases hh with ⟨a, b, hab⟩
  let P : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    (Polynomial.C ((a k - Complex.I * b k) / 2) * Polynomial.X ^ (n + k) +
      Polynomial.C ((a k + Complex.I * b k) / 2) * Polynomial.X ^ (n - k))
  refine ⟨P, ?_, fun u ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  · have hu := hab u
    dsimp only at hu
    rw [hu, Finset.mul_sum]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, Complex.cos, Complex.sin,
      show ↑(n + k) * (Complex.I * ↑u) = Complex.I * ↑n * ↑u + ↑k * ↑u * Complex.I by
        push_cast; ring,
      show ↑(n - k) * (Complex.I * ↑u) = Complex.I * ↑n * ↑u + -↑k * ↑u * Complex.I by
        rw [Nat.cast_sub hkd]; ring,
      Complex.exp_add, Complex.exp_add,
      show -((k : ℂ) * ↑u) * Complex.I = -↑k * ↑u * Complex.I by ring]
    ring

/-- **Szegő's Trigonometric Differential Inequality**: if $n \ge 1$, $M \ge 0$, and
$f : \mathbb{R} \to \mathbb{R}$ is a trigonometric polynomial of degree $\le n$ bounded by
$\lvert f(\theta) \rvert \le M$ on $\mathbb{R}$, then
$(n f(\theta))^2 + (f'(\theta))^2 \le (n M)^2$ for every $\theta \in \mathbb{R}$. -/
theorem sq_mul_sq_add_deriv_sq_le_of_isTrigPolyDegLE {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM0 : 0 ≤ M)
    {f : ℝ → ℝ} (hf : Complex.IsTrigPolyDegLE n (fun θ ↦ (f θ : ℂ)))
    (hM : ∀ θ : ℝ, |f θ| ≤ M) (θ₀ : ℝ) :
    ((n : ℝ) * f θ₀) ^ 2 + (deriv f θ₀) ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hdf0 : deriv f θ₀ = 0
  · rw [hdf0, zero_pow two_ne_zero, add_zero]
    exact sq_le_sq.mpr (by
      rw [abs_mul, abs_of_pos hn_pos, abs_of_nonneg (mul_nonneg hn_pos.le hM0)]
      exact mul_le_mul_of_nonneg_left (hM θ₀) hn_pos.le)
  · by_contra! hcontra
    set R : ℝ := Real.sqrt (((n : ℝ) * f θ₀) ^ 2 + (deriv f θ₀) ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = ((n : ℝ) * f θ₀) ^ 2 + (deriv f θ₀) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hnM_lt_R : (n : ℝ) * M < R := by
      nlinarith [mul_nonneg hn_pos.le hM0]
    have hM_lt_Rn : M < R / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
    set w : ℂ := ((n : ℝ) * f θ₀ : ℂ) - Complex.I * ((deriv f θ₀ : ℝ) : ℂ)
    have hw_norm : ‖w‖ = R := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [w, R, sq]
    set α : ℝ := Complex.arg w
    have hR_cos : R * Real.cos α = (n : ℝ) * f θ₀ := by
      have h := Complex.norm_mul_cos_arg w
      rw [hw_norm] at h
      simpa [w, α] using h
    have hR_sin : R * Real.sin α = -deriv f θ₀ := by
      have h := Complex.norm_mul_sin_arg w
      rw [hw_norm] at h
      simpa [w, α] using h
    have hα_neg_pi : -Real.pi < α := Complex.neg_pi_lt_arg w
    have hα_le_pi : α ≤ Real.pi := Complex.arg_le_pi w
    have hα_ne_zero : α ≠ 0 := by
      intro h0
      rw [h0, Real.sin_zero, mul_zero] at hR_sin
      exact hdf0 (by linarith)
    have hα_ne_pi : α ≠ Real.pi := by
      intro hpi
      rw [hpi, Real.sin_pi, mul_zero] at hR_sin
      exact hdf0 (by linarith)
    have hα_lt_pi : α < Real.pi := lt_of_le_of_ne hα_le_pi hα_ne_pi
    let h : ℝ → ℝ := fun u ↦ (R / (n : ℝ)) * Real.cos ((n : ℝ) * u + α) - f (θ₀ + u)
    have hf_diff : Differentiable ℝ f := differentiable_of_isTrigPolyDegLE hf
    have hh_cont : Continuous h := by
      dsimp [h]
      exact (continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))).sub
        (hf_diff.continuous.comp (continuous_const.add continuous_id))
    have hh_zero : h 0 = 0 := by
      dsimp [h]
      rw [mul_zero, zero_add, add_zero]
      have hdiv : (R / (n : ℝ)) * Real.cos α = f θ₀ := by
        rw [div_mul_eq_mul_div, hR_cos, mul_div_cancel_left₀ _ hn_pos.ne']
      linarith
    have hh_deriv : HasDerivAt h 0 0 := by
      have hcos_d : HasDerivAt (fun u : ℝ ↦ (R / (n : ℝ)) * Real.cos ((n : ℝ) * u + α))
          ((R / (n : ℝ)) * (-Real.sin ((n : ℝ) * 0 + α) * (n : ℝ))) 0 := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (n : ℝ) * u + α) (n : ℝ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).add_const α
        exact hlin.cos.const_mul (R / (n : ℝ))
      have hcos_val : (R / (n : ℝ)) * (-Real.sin ((n : ℝ) * 0 + α) * (n : ℝ)) = deriv f θ₀ := by
        rw [mul_zero, zero_add]
        have h1 : (R / (n : ℝ)) * (-Real.sin α * (n : ℝ)) = -(R * Real.sin α) := by
          field_simp [hn_pos.ne']
        rw [h1, hR_sin, neg_neg]
      have hf_d : HasDerivAt (fun u : ℝ ↦ f (θ₀ + u)) (deriv f θ₀) 0 := by
        simpa using (hf_diff (θ₀ + 0)).hasDerivAt.comp_const_add θ₀ 0
      simpa [h] using (hcos_d.congr_deriv hcos_val).fun_sub hf_d
    have hh_trig : Complex.IsTrigPolyDegLE n (fun u ↦ (h u : ℂ)) := by
      have h1 := isTrigPolyDegLE_cos_nat_mul_add (n := n) (R / (n : ℝ)) α
      have h2 := (hf.comp_add θ₀).smul (-1 : ℂ)
      refine (h1.add h2).congr fun u ↦ ?_
      simp [h, sub_eq_add_neg]
    rcases exists_unitCircle_poly_of_isTrigPolyDegLE hh_trig with ⟨P, hP_deg, hP_eq⟩
    let γ : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * n * u)
    have hγ_ne : ∀ u : ℝ, γ u ≠ 0 := fun u ↦ Complex.exp_ne_zero _
    have hγ_cont : ContinuousAt γ 0 := by
      dsimp [γ]
      fun_prop
    rcases lt_or_gt_of_ne hα_ne_zero with hα_neg | hα_pos
    · let τ : Fin (2 * n + 1) → ℝ := fun k ↦ (((k : ℝ) - 1) * Real.pi - α) / (n : ℝ)
      have hτ_mono : StrictMono τ := by
        intro j k hjk
        have hjkR : (j : ℝ) < k := Nat.cast_lt.mpr hjk
        dsimp [τ]
        gcongr
      have hτ_per : τ ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ = τ 0 + 2 * Real.pi := by
        dsimp [τ]
        push_cast
        field_simp [hn_pos.ne']
        ring
      let k₀ : Fin (2 * n) := ⟨0, by omega⟩
      have hτStar_mem : (0 : ℝ) ∈ Set.Ioo (τ k₀.castSucc) (τ k₀.succ) := by
        dsimp [τ, k₀]
        simp only [CharP.cast_eq_zero, zero_sub, neg_mul, one_mul, Nat.cast_one, sub_self,
          zero_mul, Set.mem_Ioo]
        exact ⟨div_neg_of_neg_of_pos (by linarith) hn_pos,
          div_pos (by linarith) hn_pos⟩
      have halt : ∀ k : Fin (2 * n + 1), 0 < (-1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) * h (τ k) := by
        intro k
        have harg : (n : ℝ) * τ k + α = (k : ℝ) * Real.pi - Real.pi := by
          dsimp [τ]
          field_simp [hn_pos.ne']
          ring
        have hcos_k : Real.cos ((n : ℝ) * τ k + α) = -((-1 : ℝ) ^ (k : ℕ)) := by
          rw [harg, Real.cos_sub_pi, Real.cos_nat_mul_pi]
        have hsq : (-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ) = 1 := by
          rw [← mul_pow]
          norm_num
        have hval : (-1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) * h (τ k) =
            R / (n : ℝ) + (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by
          dsimp [h]
          rw [hcos_k]
          calc
            (-1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
                ((R / (n : ℝ)) * -((-1 : ℝ) ^ (k : ℕ)) - f (θ₀ + τ k))
              = (R / (n : ℝ)) * ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) +
                  (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by ring
            _ = R / (n : ℝ) + (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by rw [hsq, mul_one]
        have hf_bd : -((-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k)) ≤ M := by
          have habs : |-((-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k))| ≤ M := by
            simpa [abs_mul] using hM (θ₀ + τ k)
          exact (le_abs_self _).trans habs
        linarith
      exact Complex.false_of_unitCircle_alternating_and_double_root (by omega : 1 ≤ 2 * n)
        hP_deg hγ_ne hh_cont hP_eq hτ_mono hτ_per (Or.inr rfl) halt hτStar_mem hh_zero
        hh_deriv hγ_cont
    · let τ : Fin (2 * n + 1) → ℝ := fun k ↦ ((k : ℝ) * Real.pi - α) / (n : ℝ)
      have hτ_mono : StrictMono τ := by
        intro j k hjk
        have hjkR : (j : ℝ) < k := Nat.cast_lt.mpr hjk
        dsimp [τ]
        gcongr
      have hτ_per : τ ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ = τ 0 + 2 * Real.pi := by
        dsimp [τ]
        push_cast
        field_simp [hn_pos.ne']
        ring
      let k₀ : Fin (2 * n) := ⟨0, by omega⟩
      have hτStar_mem : (0 : ℝ) ∈ Set.Ioo (τ k₀.castSucc) (τ k₀.succ) := by
        dsimp [τ, k₀]
        simp only [CharP.cast_eq_zero, zero_mul, zero_sub, Nat.cast_one, one_mul, Set.mem_Ioo]
        exact ⟨div_neg_of_neg_of_pos (by linarith) hn_pos,
          div_pos (by linarith) hn_pos⟩
      have halt : ∀ k : Fin (2 * n + 1), 0 < (1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) * h (τ k) := by
        intro k
        have harg : (n : ℝ) * τ k + α = (k : ℝ) * Real.pi := by
          dsimp [τ]
          field_simp [hn_pos.ne']
          ring
        have hcos_k : Real.cos ((n : ℝ) * τ k + α) = (-1 : ℝ) ^ (k : ℕ) := by
          rw [harg, Real.cos_nat_mul_pi]
        have hsq : (-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ) = 1 := by
          rw [← mul_pow]
          norm_num
        have hval : (1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) * h (τ k) =
            R / (n : ℝ) - (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by
          dsimp [h]
          rw [hcos_k]
          calc
            (1 : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
                ((R / (n : ℝ)) * (-1 : ℝ) ^ (k : ℕ) - f (θ₀ + τ k))
              = (R / (n : ℝ)) * ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) -
                  (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by ring
            _ = R / (n : ℝ) - (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) := by rw [hsq, mul_one]
        have hf_bd : (-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k) ≤ M := by
          have habs : |(-1 : ℝ) ^ (k : ℕ) * f (θ₀ + τ k)| ≤ M := by
            simpa [abs_mul] using hM (θ₀ + τ k)
          exact (le_abs_self _).trans habs
        linarith
      exact Complex.false_of_unitCircle_alternating_and_double_root (by omega : 1 ≤ 2 * n)
        hP_deg hγ_ne hh_cont hP_eq hτ_mono hτ_per (Or.inl rfl) halt hτStar_mem hh_zero
        hh_deriv hγ_cont

/-- **ODE Cosine Lower Bound**: if $n \ge 1$, $M > 0$, $g, g' : \mathbb{R} \to \mathbb{R}$ satisfy
$g'(t) = \frac{d}{dt} g(t)$ and $(n g(t))^2 + (g'(t))^2 \le (n M)^2$ everywhere, and $g(0) = M$,
then $M \cos(n t) \le g(t)$ for all $t \in [0, \pi / n]$. Proved via $M + \varepsilon$
regularization of $\arccos(g(t) / (M + \varepsilon))$ and taking $\varepsilon \to 0^+$. -/
theorem ge_mul_cos_of_sq_add_deriv_sq_le {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M)
    {g g' : ℝ → ℝ} (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hdiff : ∀ t : ℝ, ((n : ℝ) * g t) ^ 2 + (g' t) ^ 2 ≤ ((n : ℝ) * M) ^ 2)
    (hg0 : g 0 = M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / (n : ℝ))) :
    M * Real.cos ((n : ℝ) * t) ≤ g t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg_abs : ∀ s : ℝ, |g s| ≤ M := by
    intro s
    have hsq1 : ((n : ℝ) * g s) ^ 2 ≤ ((n : ℝ) * M) ^ 2 :=
      (le_add_of_nonneg_right (sq_nonneg (g' s))).trans (hdiff s)
    have hsq2 : |g s| ≤ M := by
      have habs : |(n : ℝ) * g s| ≤ (n : ℝ) * M :=
        abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by positivity))
      rw [abs_mul, abs_of_pos hn_pos] at habs
      exact le_of_mul_le_mul_left habs hn_pos
    exact hsq2
  have hreg : ∀ ε : ℝ, 0 < ε →
      (M + ε) * Real.cos (min Real.pi (Real.arccos (M / (M + ε)) + (n : ℝ) * t)) ≤ g t := by
    intro ε hε
    set Mε : ℝ := M + ε
    have hMε_pos : 0 < Mε := by positivity
    have hquot_lt_one : ∀ s : ℝ, g s / Mε < 1 := fun s ↦ by
      rw [div_lt_one hMε_pos]
      exact (le_abs_self (g s)).trans_lt ((hg_abs s).trans_lt (by linarith))
    have hneg_one_lt_quot : ∀ s : ℝ, -1 < g s / Mε := fun s ↦ by
      rw [lt_div_iff₀ hMε_pos]
      have h1 : -M ≤ g s := neg_le.mpr ((neg_le_abs (g s)).trans (hg_abs s))
      linarith
    let φ : ℝ → ℝ := fun s ↦ Real.arccos (g s / Mε)
    let φ' : ℝ → ℝ := fun s ↦ -(1 / Real.sqrt (1 - (g s / Mε) ^ 2)) * (g' s / Mε)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
      intro s
      have harccos := Real.hasDerivAt_arccos (hneg_one_lt_quot s).ne' (hquot_lt_one s).ne
      have hcomp : HasDerivAt (Real.arccos ∘ fun u ↦ g u / Mε) (φ' s) s :=
        harccos.comp s ((hg s).div_const Mε)
      exact hcomp
    have hφ'_le : ∀ s : ℝ, φ' s ≤ (n : ℝ) := by
      intro s
      dsimp [φ']
      set D : ℝ := Real.sqrt (1 - (g s / Mε) ^ 2)
      have h1sub_pos : 0 < 1 - (g s / Mε) ^ 2 := by
        have h1 : 0 < 1 - g s / Mε := sub_pos.mpr (hquot_lt_one s)
        have h2 : 0 < 1 + g s / Mε := by linarith [hneg_one_lt_quot s]
        nlinarith
      have hD_pos : 0 < D := Real.sqrt_pos.mpr h1sub_pos
      have hD_sq : D ^ 2 = 1 - (g s / Mε) ^ 2 := Real.sq_sqrt h1sub_pos.le
      have hprod_sq : ((n : ℝ) * Mε * D) ^ 2 = ((n : ℝ) * Mε) ^ 2 - ((n : ℝ) * g s) ^ 2 := by
        calc
          ((n : ℝ) * Mε * D) ^ 2 = (n : ℝ) ^ 2 * (Mε ^ 2 * D ^ 2) := by ring
          _ = (n : ℝ) ^ 2 * (Mε ^ 2 * (1 - (g s / Mε) ^ 2)) := by rw [hD_sq]
          _ = (n : ℝ) ^ 2 * (Mε ^ 2 - (g s) ^ 2) := by
            congr 1
            field_simp [hMε_pos.ne']
          _ = ((n : ℝ) * Mε) ^ 2 - ((n : ℝ) * g s) ^ 2 := by ring
      have hg'_sq : (g' s) ^ 2 ≤ ((n : ℝ) * Mε * D) ^ 2 := by
        have hM_sq : ((n : ℝ) * M) ^ 2 ≤ ((n : ℝ) * Mε) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
        linarith [hdiff s]
      have hneg_g' : -g' s ≤ (n : ℝ) * Mε * D := by
        linarith [(abs_le_of_sq_le_sq' hg'_sq (by positivity)).1]
      have hdiv_eq : -(1 / D) * (g' s / Mε) = (-g' s) / (Mε * D) := by
        field_simp
      rw [hdiv_eq, div_le_iff₀ (mul_pos hMε_pos hD_pos)]
      linarith
    have hmvi : φ t - φ 0 ≤ (n : ℝ) * (t - 0) :=
      Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 t)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hφ_deriv s).deriv]; exact hφ'_le s)
        0 (Set.left_mem_Icc.mpr ht.1) t (Set.right_mem_Icc.mpr ht.1) ht.1
    have hφt_le : φ t ≤ min Real.pi (Real.arccos (M / Mε) + (n : ℝ) * t) := by
      refine le_min (Real.arccos_le_pi _) ?_
      have hφ0 : φ 0 = Real.arccos (M / Mε) := by simp [φ, hg0]
      linarith
    have hcos_le : Real.cos (min Real.pi (Real.arccos (M / Mε) + (n : ℝ) * t)) ≤
        Real.cos (φ t) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (min_le_left _ _) hφt_le
    have hcos_φt : Real.cos (φ t) = g t / Mε :=
      Real.cos_arccos (hneg_one_lt_quot t).le (hquot_lt_one t).le
    rw [hcos_φt] at hcos_le
    exact (le_div_iff₀ hMε_pos).mp hcos_le |>.trans_eq' (mul_comm _ _)
  have htend : Filter.Tendsto
      (fun ε : ℝ ↦ (M + ε) * Real.cos (min Real.pi (Real.arccos (M / (M + ε)) + (n : ℝ) * t)))
      (𝓝[>] (0 : ℝ)) (nhds (M * Real.cos ((n : ℝ) * t))) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ M + ε) (𝓝[>] (0 : ℝ)) (nhds M) := by
      simpa using (tendsto_const_nhds (x := M)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have h2 : Filter.Tendsto (fun ε : ℝ ↦ M / (M + ε)) (𝓝[>] (0 : ℝ)) (nhds 1) := by
      have hdiv : Filter.Tendsto ((fun _ : ℝ ↦ M) / (fun ε : ℝ ↦ M + ε))
          (𝓝[>] (0 : ℝ)) (nhds (M / M)) :=
        (tendsto_const_nhds (x := M)).div h1 hM.ne'
      rw [div_self hM.ne'] at hdiv
      exact hdiv
    have h3 : Filter.Tendsto (fun ε : ℝ ↦ Real.arccos (M / (M + ε)))
        (𝓝[>] (0 : ℝ)) (nhds 0) := by
      simpa [Function.comp_def, Real.arccos_one] using
        Real.continuous_arccos.continuousAt.tendsto.comp h2
    have h4 : Filter.Tendsto
        (fun ε : ℝ ↦ min Real.pi (Real.arccos (M / (M + ε)) + (n : ℝ) * t))
        (𝓝[>] (0 : ℝ)) (nhds ((n : ℝ) * t)) := by
      have hnt_le : (n : ℝ) * t ≤ Real.pi := (le_div_iff₀' hn_pos).mp ht.2
      have hmin : Filter.Tendsto
          (fun ε : ℝ ↦ min Real.pi (Real.arccos (M / (M + ε)) + (n : ℝ) * t))
          (𝓝[>] (0 : ℝ)) (nhds (min Real.pi (0 + (n : ℝ) * t))) :=
        tendsto_const_nhds.min (h3.add tendsto_const_nhds)
      simpa [min_eq_right hnt_le] using hmin
    exact h1.mul (Real.continuous_cos.continuousAt.tendsto.comp h4)
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hreg)

private lemma abs_ge_mul_cos_of_nonneg_aux {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM0 : 0 ≤ M)
    {g g' : ℝ → ℝ} (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hdiff : ∀ t : ℝ, ((n : ℝ) * g t) ^ 2 + (g' t) ^ 2 ≤ ((n : ℝ) * M) ^ 2)
    {t₀ : ℝ} (ht₀ : |g t₀| = M) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (Real.pi / (n : ℝ))) :
    M * Real.cos ((n : ℝ) * u) ≤ |g (t₀ + u)| ∧ M * Real.cos ((n : ℝ) * u) ≤ |g (t₀ - u)| := by
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · simp [abs_nonneg]
  · rcases abs_eq hM0 |>.mp ht₀ with hgt₀ | hgt₀
    · have hplus : M * Real.cos ((n : ℝ) * u) ≤ g (t₀ + u) :=
        ge_mul_cos_of_sq_add_deriv_sq_le hn hM_pos (g := fun s ↦ g (t₀ + s))
          (fun s ↦ by simpa using (hg (t₀ + s)).comp_const_add t₀ s)
          (fun s ↦ hdiff (t₀ + s)) (by simp [hgt₀]) hu
      have hminus : M * Real.cos ((n : ℝ) * u) ≤ g (t₀ - u) := by
        refine ge_mul_cos_of_sq_add_deriv_sq_le hn hM_pos (g := fun s ↦ g (t₀ - s))
          (g' := fun s ↦ -g' (t₀ - s))
          (fun s ↦ ?_) (fun s ↦ by simpa using hdiff (t₀ - s)) (by simp [hgt₀]) hu
        have hlin : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t₀
        simpa [Function.comp_def, mul_neg] using (hg (t₀ - s)).comp s hlin
      exact ⟨hplus.trans (le_abs_self _), hminus.trans (le_abs_self _)⟩
    · have hplus : M * Real.cos ((n : ℝ) * u) ≤ -g (t₀ + u) :=
        ge_mul_cos_of_sq_add_deriv_sq_le hn hM_pos (g := fun s ↦ -g (t₀ + s))
          (g' := fun s ↦ -g' (t₀ + s))
          (fun s ↦ by simpa using ((hg (t₀ + s)).comp_const_add t₀ s).fun_neg)
          (fun s ↦ by simpa using hdiff (t₀ + s)) (by simp [hgt₀]) hu
      have hminus : M * Real.cos ((n : ℝ) * u) ≤ -g (t₀ - u) := by
        refine ge_mul_cos_of_sq_add_deriv_sq_le hn hM_pos (g := fun s ↦ -g (t₀ - s))
          (g' := fun s ↦ g' (t₀ - s))
          (fun s ↦ ?_) (fun s ↦ by simpa using hdiff (t₀ - s)) (by simp [hgt₀]) hu
        have hlin : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub t₀
        simpa [Function.comp_def] using ((hg (t₀ - s)).comp s hlin).fun_neg
      exact ⟨hplus.trans (neg_le_abs _), hminus.trans (neg_le_abs _)⟩

/-- Symmetric ODE cosine lower bound around an extremal point: if $n \ge 1$,
$g'(t) = \frac{d}{dt} g(t)$, $(n g(t))^2 + (g'(t))^2 \le (n M)^2$, $\lvert g(t) \rvert \le M$,
and $\lvert g(t_0) \rvert = M$, then $M \cos(n (t - t_0)) \le \lvert g(t) \rvert$ whenever
$\lvert t - t_0 \rvert \le \pi / (2 n)$. -/
theorem abs_ge_mul_cos_of_isMax {n : ℕ} (hn : 1 ≤ n) {M : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hdiff : ∀ t : ℝ, ((n : ℝ) * g t) ^ 2 + (g' t) ^ 2 ≤ ((n : ℝ) * M) ^ 2)
    (hM : ∀ t : ℝ, |g t| ≤ M) {t₀ : ℝ} (ht₀ : |g t₀| = M)
    {t : ℝ} (ht : |t - t₀| ≤ Real.pi / (2 * (n : ℝ))) :
    M * Real.cos ((n : ℝ) * (t - t₀)) ≤ |g t| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hpi_le : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / (n : ℝ) :=
    div_le_div_of_nonneg_left Real.pi_pos.le hn_pos (by linarith)
  rcases le_total t₀ t with hle | hle
  · have hu : t - t₀ ∈ Set.Icc (0 : ℝ) (Real.pi / (n : ℝ)) :=
      ⟨sub_nonneg.mpr hle, (le_abs_self (t - t₀)).trans (ht.trans hpi_le)⟩
    have hres := (abs_ge_mul_cos_of_nonneg_aux hn hM0 hg hdiff ht₀ hu).1
    rwa [add_sub_cancel] at hres
  · have hu : t₀ - t ∈ Set.Icc (0 : ℝ) (Real.pi / (n : ℝ)) :=
      ⟨sub_nonneg.mpr hle, (abs_sub_comm t t₀ ▸ le_abs_self (t₀ - t)).trans (ht.trans hpi_le)⟩
    have hres := (abs_ge_mul_cos_of_nonneg_aux hn hM0 hg hdiff ht₀ hu).2
    rw [sub_sub_cancel] at hres
    rwa [show (n : ℝ) * (t - t₀) = -((n : ℝ) * (t₀ - t)) by ring, Real.cos_neg]

end Real

/-! ### 5. Product Chebyshev Cube Polynomial Mesh Norming Theorem -/

namespace NumericalAnalysis

section CubeMesh

/-- The $d$-dimensional Cartesian product grid $S^d \subset \mathbb{R}^d$ formed from a finite
1D point set $S : \mathrm{Finset}\,\mathbb{R}$. -/
noncomputable def cubeGrid (d : ℕ) (S : Finset ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ S).image (WithLp.toLp 2)

/-- Definitional unfolding of `NumericalAnalysis.cubeGrid`. -/
theorem cubeGrid_def (d : ℕ) (S : Finset ℝ) :
    cubeGrid d S = (Fintype.piFinset fun _ : Fin d ↦ S).image (WithLp.toLp 2) := rfl

/-- Membership characterization for `NumericalAnalysis.cubeGrid`. -/
@[simp, grind =]
theorem mem_cubeGrid {d : ℕ} {S : Finset ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeGrid d S ↔ ∀ i : Fin d, x i ∈ S := by
  rw [cubeGrid_def, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact (Fintype.mem_piFinset.mp hf) i
  · intro hx
    exact ⟨fun i ↦ x i, Fintype.mem_piFinset.mpr hx, rfl⟩

/-- Cardinality `(cubeGrid d S).card = S.card ^ d`. -/
@[simp, grind =]
theorem card_cubeGrid (d : ℕ) (S : Finset ℝ) :
    (cubeGrid d S).card = S.card ^ d := by
  rw [cubeGrid_def, Finset.card_image_of_injective _ (WithLp.toLp_injective 2),
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- If $S \subseteq [-1, 1]$, then `cubeGrid d S` is contained in the unit cube $[-1, 1]^d$. -/
theorem cubeGrid_subset_unitCube {d : ℕ} {S : Finset ℝ}
    (hS : (S : Set ℝ) ⊆ Set.Icc (-1 : ℝ) 1) :
    (cubeGrid d S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by
  intro x hx i
  exact hS (mem_cubeGrid.mp (Finset.mem_coe.mp hx) i)

private lemma isTrigPolyDegLE_finsetProd {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    {F : ι → ℝ → ℂ} (hF : ∀ i ∈ s, Complex.IsTrigPolyDegLE (deg i) (F i)) :
    Complex.IsTrigPolyDegLE (∑ i ∈ s, deg i) (fun u : ℝ ↦ ∏ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Complex.isTrigPolyDegLE_const 1 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma isTrigPolyDegLE_cos_add_int_mul {N : ℕ} (θ : ℝ) {k : ℤ} (hk : k.natAbs ≤ N) :
    Complex.IsTrigPolyDegLE N (fun u : ℝ ↦ ((Real.cos (θ + (k : ℝ) * u) : ℝ) : ℂ)) := by
  set m : ℕ := k.natAbs
  rcases Int.natAbs_eq k with hk_pos | hk_neg
  · have h1 := Complex.isTrigPolyDegLE_cos_sin (k := m) (d := N) hk
      ((Real.cos θ : ℝ) : ℂ) ((-(Real.sin θ) : ℝ) : ℂ)
    refine h1.congr fun u ↦ ?_
    have hkR : (k : ℝ) = (m : ℝ) := by rw [hk_pos]; rfl
    have hcos : Complex.cos ((m : ℂ) * (u : ℂ)) = (Real.cos ((m : ℝ) * u) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
    have hsin : Complex.sin ((m : ℂ) * (u : ℂ)) = (Real.sin ((m : ℝ) * u) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [hcos, hsin, hkR]
    push_cast
    rw [Complex.cos_add]
    ring
  · have h1 := Complex.isTrigPolyDegLE_cos_sin (k := m) (d := N) hk
      ((Real.cos θ : ℝ) : ℂ) ((Real.sin θ : ℝ) : ℂ)
    refine h1.congr fun u ↦ ?_
    have hkR : (k : ℝ) = -(m : ℝ) := by
      rw [hk_neg]
      simp [m]
    have hcos : Complex.cos ((m : ℂ) * (u : ℂ)) = (Real.cos ((m : ℝ) * u) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
    have hsin : Complex.sin ((m : ℂ) * (u : ℂ)) = (Real.sin ((m : ℝ) * u) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_sin]
    rw [hcos, hsin, hkR, show θ + -(m : ℝ) * u = θ - (m : ℝ) * u by ring]
    push_cast
    rw [Complex.cos_sub]

private lemma isTrigPolyDegLE_mvPolynomial_cos {d n N : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n)
    (θ : Fin d → ℝ) {k : Fin d → ℤ} (hk : ∀ i : Fin d, (k i).natAbs ≤ N) :
    Complex.IsTrigPolyDegLE (n * N) (fun u : ℝ ↦
      ((TauCeti.polynomialEvalₗ (Fin d) p
        (WithLp.toLp 2 fun i ↦ Real.cos (θ i + (k i : ℝ) * u)) : ℝ) : ℂ)) := by
  have hev : ∀ u : ℝ,
      ((TauCeti.polynomialEvalₗ (Fin d) p
        (WithLp.toLp 2 fun i ↦ Real.cos (θ i + (k i : ℝ) * u)) : ℝ) : ℂ) =
      ∑ s ∈ p.support, (p.coeff s : ℂ) *
        ∏ i : Fin d, ((Real.cos (θ i + (k i : ℝ) * u) : ℝ) : ℂ) ^ (s i) := by
    intro u
    rw [TauCeti.polynomialEvalₗ_apply]
    nth_rw 1 [MvPolynomial.as_sum p]
    rw [MvPolynomial.eval_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    push_cast
    rfl
  refine (Complex.isTrigPolyDegLE_finsetSum p.support
    (F := fun s u ↦ (p.coeff s : ℂ) *
      ∏ i : Fin d, ((Real.cos (θ i + (k i : ℝ) * u) : ℝ) : ℂ) ^ (s i))
    fun s hs ↦ ?_).congr fun u ↦ (hev u).symm
  have hdeg_le : ∑ i : Fin d, s i * N ≤ n * N := by
    rw [← Finset.sum_mul]
    have hsum : ∑ i : Fin d, s i = s.sum (fun _ e ↦ e) :=
      (Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    rw [hsum]
    exact Nat.mul_le_mul_right N ((MvPolynomial.le_totalDegree hs).trans hp)
  have hprod := (isTrigPolyDegLE_finsetProd Finset.univ (fun i ↦ s i * N)
    fun i _ ↦ (isTrigPolyDegLE_cos_add_int_mul (θ i) (hk i)).pow (s i)).mono hdeg_le
  exact hprod.smul (p.coeff s : ℂ)

private lemma continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (continuous_apply i)

/-- **Product Chebyshev Cube Polynomial Mesh Norming Theorem**: for dimension $d \ge 1$,
oversampling factor $m \ge 2$, degree $n \ge 1$, any Chebyshev angle net $S$ of order $m n$, and
any multivariate polynomial $p \in \mathbb{R}[X_1, \dots, X_d]$ of total degree $\le n$,
$$
  \sup_{x \in [-1, 1]^d} \lvert p(x) \rvert
  \le \sec\!\left(\frac{\pi}{2 m}\right) \sup_{y \in S^d} \lvert p(y) \rvert.
$$ -/
theorem supNormOn_unitCube_le_of_isChebyshevAngleNet
    {d m n : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {S : Finset ℝ} (hS : IsChebyshevAngleNet S (m * n))
    {p : MvPolynomial (Fin d) ℝ} (hp : p.totalDegree ≤ n) :
    FiniteElement.supNormOn {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
        (TauCeti.polynomialEvalₗ (Fin d) p) ≤
      chebyshevConstant m *
        FiniteElement.supNormOn (cubeGrid d S) (TauCeti.polynomialEvalₗ (Fin d) p) := by
  let unitCube : Set (EuclideanSpace ℝ (Fin d)) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
  change FiniteElement.supNormOn unitCube (TauCeti.polynomialEvalₗ (Fin d) p) ≤
    chebyshevConstant m *
      FiniteElement.supNormOn (cubeGrid d S) (TauCeti.polynomialEvalₗ (Fin d) p)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube := fun i ↦ by simp
  have hunit_compact : IsCompact unitCube := by
    have hpre : unitCube =
        (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
      ext x
      simp [unitCube, Pi.le_def, forall_and]
    rw [hpre]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have heval_cont : Continuous (TauCeti.polynomialEvalₗ (Fin d) p) := by
    have hfun : (TauCeti.polynomialEvalₗ (Fin d) p : EuclideanSpace ℝ (Fin d) → ℝ) =
        (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) ∘ (EuclideanSpace.equiv (Fin d) ℝ) := by
      ext x
      exact TauCeti.polynomialEvalₗ_apply (Fin d) p x
    rw [hfun]
    exact (continuous_mvPolynomial_eval p).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    hunit_compact.exists_isMaxOn ⟨0, h0_mem⟩ heval_cont.abs.continuousOn
  set M : ℝ := FiniteElement.supNormOn unitCube (TauCeti.polynomialEvalₗ (Fin d) p)
  have hM_nonneg : 0 ≤ M := FiniteElement.supNormOn_nonneg _
  have hM_eq : |TauCeti.polynomialEvalₗ (Fin d) p xStar| = M := by
    apply le_antisymm
    · refine FiniteElement.abs_apply_le_supNormOn ⟨|TauCeti.polynomialEvalₗ (Fin d) p xStar|, ?_⟩
        hxStar_mem
      rintro _ ⟨x, hx, rfl⟩
      exact hxStar_max hx
    · exact FiniteElement.supNormOn_le_of_forall ⟨0, h0_mem⟩ fun x hx ↦ hxStar_max hx
  rcases hS with ⟨hS_sub, _, hS_net⟩
  let θStar : Fin d → ℝ := fun i ↦ Real.arccos (xStar i)
  have hθStar_mem : ∀ i : Fin d, θStar i ∈ Set.Icc (0 : ℝ) Real.pi := fun i ↦
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_θStar : ∀ i : Fin d, Real.cos (θStar i) = xStar i := fun i ↦
    Real.cos_arccos (hxStar_mem i).1 (hxStar_mem i).2
  choose y hy_mem hy_ang using fun i : Fin d ↦ hS_net (θStar i) (hθStar_mem i)
  let δ : Fin d → ℝ := fun i ↦ Real.arccos (y i) - θStar i
  have hδ_bound : ∀ i : Fin d, |δ i| ≤ Real.pi / (2 * ((m * n : ℕ) : ℝ)) := fun i ↦ by
    simpa [δ, abs_sub_comm] using hy_ang i
  have hcos_δ : ∀ i : Fin d, Real.cos (θStar i + δ i) = y i := fun i ↦ by
    dsimp [δ]
    rw [add_sub_cancel]
    exact Real.cos_arccos (hS_sub (hy_mem i)).1 (hS_sub (hy_mem i)).2
  let yVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hyVec_mem : yVec ∈ cubeGrid d S := mem_cubeGrid.mpr hy_mem
  set M_grid : ℝ := FiniteElement.supNormOn (cubeGrid d S) (TauCeti.polynomialEvalₗ (Fin d) p)
  have hyVec_le : |TauCeti.polynomialEvalₗ (Fin d) p yVec| ≤ M_grid := by
    refine FiniteElement.abs_apply_le_supNormOn ?_ (Finset.mem_coe.mpr hyVec_mem)
    exact ((cubeGrid d S).image fun x ↦ |TauCeti.polynomialEvalₗ (Fin d) p x|).bddAbove.mono
      (by simp [Finset.coe_image])
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let Nseq : ℕ → ℕ := fun K ↦ (K + 1) * d
  let hseq : ℕ → ℝ := fun K ↦ Real.pi / (2 * ((m * n : ℕ) : ℝ) * (Nseq K : ℝ))
  let kseq : ℕ → Fin d → ℤ := fun K i ↦ ⌊δ i / hseq K + 1 / 2⌋
  let zseq : ℕ → EuclideanSpace ℝ (Fin d) := fun K ↦
    WithLp.toLp 2 fun i ↦ Real.cos (θStar i + (kseq K i : ℝ) * hseq K)
  have hNseq_pos : ∀ K : ℕ, 1 ≤ Nseq K := fun K ↦
    Nat.mul_pos (Nat.succ_pos K) hd
  have hhseq_pos : ∀ K : ℕ, 0 < hseq K := fun K ↦ by
    have hN : (0 : ℝ) < Nseq K := by exact_mod_cast (by have := hNseq_pos K; omega : 0 < Nseq K)
    dsimp [hseq]
    positivity
  have hstep : ∀ K : ℕ,
      M * Real.cos (Real.pi / (2 * (m : ℝ))) ≤
        |TauCeti.polynomialEvalₗ (Fin d) p (zseq K)| := by
    intro K
    have hNK_pos : (0 : ℝ) < Nseq K := by
      exact_mod_cast (by have := hNseq_pos K; omega : 0 < Nseq K)
    have hNK_ne : ((K : ℝ) + 1) * (d : ℝ) ≠ 0 := by positivity
    have hk_natAbs : ∀ i : Fin d, (kseq K i).natAbs ≤ Nseq K := by
      intro i
      have hdiv_le : |δ i / hseq K| ≤ (Nseq K : ℝ) := by
        rw [abs_div, abs_of_pos (hhseq_pos K), div_le_iff₀ (hhseq_pos K)]
        have hmul_eq : (Nseq K : ℝ) * hseq K = Real.pi / (2 * ((m * n : ℕ) : ℝ)) := by
          dsimp [hseq]
          field_simp [hm_pos.ne', hn_pos.ne', hNK_pos.ne']
        exact (hδ_bound i).trans_eq hmul_eq.symm
      rcases abs_le.mp hdiv_le with ⟨hlo, hhi⟩
      have hk_lo : -(Nseq K : ℤ) ≤ kseq K i := by
        have h1 : (((-(Nseq K : ℤ)) : ℤ) : ℝ) ≤ δ i / hseq K + 1 / 2 := by
          push_cast
          linarith
        have h2 := Int.floor_mono h1
        rw [Int.floor_intCast] at h2
        exact h2
      have hk_hi : kseq K i ≤ (Nseq K : ℤ) := by
        have hlt : kseq K i < ((Nseq K + 1 : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by push_cast; linarith)
        omega
      have habs_int : |kseq K i| ≤ (Nseq K : ℤ) := abs_le.mpr ⟨hk_lo, hk_hi⟩
      exact Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habs_int)
    let gK : ℝ → ℝ := fun u ↦
      TauCeti.polynomialEvalₗ (Fin d) p
        (WithLp.toLp 2 fun i ↦ Real.cos (θStar i + (kseq K i : ℝ) * u))
    have hgK_trig : Complex.IsTrigPolyDegLE (n * Nseq K) (fun u ↦ (gK u : ℂ)) :=
      isTrigPolyDegLE_mvPolynomial_cos hp θStar hk_natAbs
    have hgK_bound : ∀ u : ℝ, |gK u| ≤ M := by
      intro u
      have hw_mem : (WithLp.toLp 2 fun i ↦ Real.cos (θStar i + (kseq K i : ℝ) * u)) ∈ unitCube :=
        fun i ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      exact (hxStar_max hw_mem).trans_eq hM_eq
    have hgK_zero : |gK 0| = M := by
      have hz0 : (WithLp.toLp 2 fun i ↦ Real.cos (θStar i + (kseq K i : ℝ) * 0)) = xStar := by
        ext i
        simp [hcos_θStar i]
      dsimp [gK]
      rw [hz0]
      exact hM_eq
    have hnNK_pos : 1 ≤ n * Nseq K := Nat.mul_pos hn (hNseq_pos K)
    have hhK_le : |hseq K - 0| ≤ Real.pi / (2 * ((n * Nseq K : ℕ) : ℝ)) := by
      rw [sub_zero, abs_of_pos (hhseq_pos K)]
      dsimp [hseq, Nseq]
      push_cast
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hNK_pos' : (0 : ℝ) < ((K : ℝ) + 1) * (d : ℝ) := by positivity
      nlinarith [mul_pos hn_pos hNK_pos']
    have hgK_diff : Differentiable ℝ gK := Real.differentiable_of_isTrigPolyDegLE hgK_trig
    have hode := Real.abs_ge_mul_cos_of_isMax hnNK_pos (fun u ↦ (hgK_diff u).hasDerivAt)
      (Real.sq_mul_sq_add_deriv_sq_le_of_isTrigPolyDegLE hnNK_pos hM_nonneg hgK_trig hgK_bound)
      hgK_bound hgK_zero hhK_le
    have hang_eq : ((n * Nseq K : ℕ) : ℝ) * (hseq K - 0) = Real.pi / (2 * (m : ℝ)) := by
      dsimp [hseq, Nseq]
      push_cast
      field_simp [hm_pos.ne', hn_pos.ne', hNK_ne]
      ring
    rwa [hang_eq] at hode
  have hhseq_tendsto : Filter.Tendsto hseq Filter.atTop (nhds 0) := by
    have hN_tendsto : Filter.Tendsto (fun K : ℕ ↦ (Nseq K : ℝ)) Filter.atTop Filter.atTop := by
      dsimp [Nseq]
      push_cast
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd_pos
    have hden_tendsto :
        Filter.Tendsto (fun K : ℕ ↦ 2 * ((m * n : ℕ) : ℝ) * (Nseq K : ℝ))
          Filter.atTop Filter.atTop :=
      hN_tendsto.const_mul_atTop (by positivity)
    exact tendsto_const_nhds.div_atTop hden_tendsto
  have hzseq_tendsto : Filter.Tendsto zseq Filter.atTop (nhds yVec) := by
    have hcoord : ∀ i : Fin d,
        Filter.Tendsto (fun K : ℕ ↦ Real.cos (θStar i + (kseq K i : ℝ) * hseq K))
          Filter.atTop (nhds (y i)) := by
      intro i
      have hdiff_tendsto :
          Filter.Tendsto (fun K : ℕ ↦ (kseq K i : ℝ) * hseq K - δ i)
            Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun K ↦ ?_) (by simpa using hhseq_tendsto.div_const 2)
        have hpos := hhseq_pos K
        have h1 : (kseq K i : ℝ) * hseq K - δ i = hseq K * ((kseq K i : ℝ) - δ i / hseq K) := by
          field_simp [hpos.ne']
        rw [Real.norm_eq_abs, h1, abs_mul, abs_of_pos hpos, abs_sub_comm]
        have hk_le : (kseq K i : ℝ) ≤ δ i / hseq K + 1 / 2 := Int.floor_le _
        have hk_lt : δ i / hseq K + 1 / 2 < (kseq K i : ℝ) + 1 := Int.lt_floor_add_one _
        have habs_half : |δ i / hseq K - (kseq K i : ℝ)| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left habs_half hpos.le
      have hmul_tendsto :
          Filter.Tendsto (fun K : ℕ ↦ (kseq K i : ℝ) * hseq K) Filter.atTop (nhds (δ i)) := by
        simpa using hdiff_tendsto.add_const (δ i)
      have hcos_tendsto :=
        Real.continuous_cos.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := θStar i)).add hmul_tendsto)
      simpa [Function.comp_def, hcos_δ i] using hcos_tendsto
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hcoord)
  have habs_tendsto :
      Filter.Tendsto (fun K : ℕ ↦ |TauCeti.polynomialEvalₗ (Fin d) p (zseq K)|)
        Filter.atTop (nhds |TauCeti.polynomialEvalₗ (Fin d) p yVec|) :=
    heval_cont.abs.continuousAt.tendsto.comp hzseq_tendsto
  have hcos_le_grid : M * Real.cos (Real.pi / (2 * (m : ℝ))) ≤ M_grid :=
    (ge_of_tendsto habs_tendsto (Filter.Eventually.of_forall hstep)).trans hyVec_le
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := by
    have h1 : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
    have h2 : Real.pi / (2 * (m : ℝ)) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by positivity)
        (by exact_mod_cast (by omega : 2 < 2 * m))
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  rw [chebyshevConstant_def]
  calc
    M = (M * Real.cos (Real.pi / (2 * (m : ℝ)))) * (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ := by
      field_simp [hcos_pos.ne']
    _ ≤ M_grid * (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ :=
      mul_le_mul_of_nonneg_right hcos_le_grid (inv_pos.mpr hcos_pos).le
    _ = (Real.cos (Real.pi / (2 * (m : ℝ))))⁻¹ * M_grid := mul_comm _ _

end CubeMesh

end NumericalAnalysis

end
