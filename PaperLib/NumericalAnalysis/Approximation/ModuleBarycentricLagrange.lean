module

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Algebra.Polynomial.NodalDerivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Module-Valued Barycentric Lagrange Interpolation and Cauchy-Kernel Identities

Module- and Banach/Hilbert-valued Lagrange polynomial interpolation, interpolation remainder
operators, monomial coefficient expansions, and top divided differences over arbitrary fields and
nontrivially normed fields, together with linear/continuous-linear/inner-product equivariance,
first and second barycentric formulas, simple-pole Cauchy-kernel divided-difference and remainder
identities, iterated-derivative extraction, and concrete Hilbert-space witnesses.

## Main declarations

* `Lagrange.moduleInterpolate`, `Lagrange.moduleInterpError`, `Lagrange.moduleDividedDiff`,
  `Lagrange.moduleInterpolateCoeff`: module-valued Lagrange interpolant, pointwise interpolation
  error operator, top divided difference, and monomial coefficients.
* `Lagrange.moduleDividedDiff_fin_eq_dividedDiff`,
  `Lagrange.moduleInterpolateCoeff_fin_eq_dividedDiff`,
  `Lagrange.moduleInterpolate_eq_eval_interpolate`: scalar bridges to `Lagrange.dividedDiff` and
  `Lagrange.interpolate`.
* `Lagrange.moduleInterpolate_apply_node`, `Lagrange.moduleInterpError_apply_node`,
  `Lagrange.moduleInterpolate_comp_moduleInterpolate`,
  `Lagrange.moduleInterpError_moduleInterpolate`,
  `Lagrange.moduleInterpError_smul_moduleInterpolate`: nodal exactness, idempotence, and scalar
  multiplier decomposition.
* `LinearMap.map_moduleInterpolate`, `LinearMap.map_moduleInterpError`,
  `LinearMap.map_moduleDividedDiff`, `ContinuousLinearMap.map_moduleInterpolate`,
  `ContinuousLinearMap.map_moduleInterpError`, `ContinuousLinearMap.map_moduleDividedDiff`,
  `Lagrange.inner_moduleInterpolate_right`, `Lagrange.inner_moduleInterpError_right`,
  `Lagrange.inner_moduleDividedDiff_right`: equivariance under linear maps, continuous linear maps,
  and inner products.
* `Lagrange.moduleInterpolate_polynomial_smul`, `Lagrange.moduleInterpError_polynomial_smul`,
  `Lagrange.moduleInterpolate_sum_pow_smul`, `Lagrange.moduleInterpolate_eq_sum_pow_smul`,
  `Lagrange.moduleInterpolateCoeff_card_sub_one`, `Lagrange.moduleInterpError_pow_card_smul`,
  `Lagrange.moduleInterpError_id_smul_moduleInterpolate`: polynomial reproduction, monomial
  expansion, top-coefficient divided difference, and nodal-polynomial remainders.
* `Lagrange.moduleInterpolate_eq_nodal_smul_sum`, `Lagrange.moduleInterpolate_eq_div_sum`,
  `Lagrange.moduleDividedDiff_eval_div_sub_smul`,
  `Lagrange.sub_smul_moduleInterpolate_eval_div_sub`,
  `Lagrange.eval_div_sub_smul_sub_moduleInterpolate`: barycentric formulas and simple-pole
  Cauchy-kernel identities.
* `Lagrange.contDiff_moduleInterpolate`, `Lagrange.iteratedDeriv_card_sub_one_moduleInterpolate`,
  `Lagrange.inv_factorial_smul_iteratedDeriv_moduleInterpolate`: smoothness and extraction of
  `Lagrange.moduleDividedDiff` from the `(#s - 1)`-st iterated derivative.
* `Lagrange.exists_moduleInterpolate_barycentric_witness`,
  `Lagrange.exists_moduleInterpolate_cauchy_kernel_witness`,
  `Lagrange.exists_moduleInterpError_ne_zero_witness`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Lagrange

/-! ### Module-valued Lagrange interpolant, error operator, and top divided difference -/

section CoreMonoid
variable {K ι M : Type*} [Field K] [AddCommMonoid M] [Module K M]

/-- Module-valued Lagrange polynomial interpolation `∑ i ∈ s, (Lagrange.basis s v i).eval x • f i`
of nodal values `f : ι → M` at nodes `v : ι → K` on `s : Finset ι`. -/
noncomputable def moduleInterpolate (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) : M := by
  classical exact ∑ i ∈ s, ((Lagrange.basis s v i).eval x) • f i

/-- Unapplied unfolding equation for `Lagrange.moduleInterpolate`. -/
theorem moduleInterpolate_def [DecidableEq ι] :
    moduleInterpolate (K := K) (ι := ι) (M := M) =
      fun s v f x ↦ ∑ i ∈ s, ((Lagrange.basis s v i).eval x) • f i := by
  ext s v f x; unfold moduleInterpolate; congr!

/-- Evaluates `Lagrange.moduleInterpolate` as a Lagrange-basis linear combination. -/
@[simp, grind =]
theorem moduleInterpolate_apply [DecidableEq ι] (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) :
    moduleInterpolate s v f x = ∑ i ∈ s, ((Lagrange.basis s v i).eval x) • f i := by
  rw [moduleInterpolate_def]

/-- Over the empty node index set, `Lagrange.moduleInterpolate` vanishes identically. -/
theorem moduleInterpolate_empty (v : ι → K) (f : ι → M) (x : K) :
    moduleInterpolate ∅ v f x = 0 := by classical rw [moduleInterpolate_apply, Finset.sum_empty]

/-- `Lagrange.moduleInterpolate` maps the zero nodal family to `0`. -/
theorem moduleInterpolate_zero (s : Finset ι) (v : ι → K) (x : K) :
    moduleInterpolate s v (0 : ι → M) x = 0 := by classical simp [moduleInterpolate_apply]

/-- Additivity of `Lagrange.moduleInterpolate` in the nodal values. -/
theorem moduleInterpolate_add (s : Finset ι) (v : ι → K) (f₁ f₂ : ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ f₁ i + f₂ i) x =
      moduleInterpolate s v f₁ x + moduleInterpolate s v f₂ x := by
  classical simp only [moduleInterpolate_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `Lagrange.moduleInterpolate` in the nodal values. -/
theorem moduleInterpolate_smul {R : Type*} [DistribSMul R M] [SMulCommClass R K M]
    (s : Finset ι) (v : ι → K) (c : R) (f : ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ c • f i) x = c • moduleInterpolate s v f x := by
  classical
  simp only [moduleInterpolate_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_comm c _ (f i)).symm

/-- `Lagrange.moduleInterpolate` depends only on the restriction of `f` to `s`. -/
theorem moduleInterpolate_congr {s : Finset ι} {v : ι → K} {f₁ f₂ : ι → M}
    (hf : ∀ i ∈ s, f₁ i = f₂ i) (x : K) :
    moduleInterpolate s v f₁ x = moduleInterpolate s v f₂ x := by
  classical
  simp only [moduleInterpolate_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hf i hi]

/-- Linearity of `Lagrange.moduleInterpolate` over finite sums in the nodal family. -/
theorem moduleInterpolate_finset_sum {α : Type*} (s : Finset ι) (v : ι → K) (t : Finset α)
    (F : α → ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ ∑ a ∈ t, F a i) x =
      ∑ a ∈ t, moduleInterpolate s v (F a) x := by
  classical simp only [moduleInterpolate_apply, Finset.smul_sum]; exact Finset.sum_comm

/-- Every value of `Lagrange.moduleInterpolate s v f` lies in `Submodule.span K (f '' s)`. -/
theorem moduleInterpolate_mem_span (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) :
    moduleInterpolate s v f x ∈ Submodule.span K (f '' (s : Set ι)) := by
  classical
  rw [moduleInterpolate_apply]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Module-valued top divided difference `∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ •
f i`; vanishing derivatives at repeated nodes are totalized via `0⁻¹ = 0` in `K`. -/
noncomputable def moduleDividedDiff (s : Finset ι) (v : ι → K) (f : ι → M) : M :=
  ∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ • f i

/-- Unapplied unfolding equation for `Lagrange.moduleDividedDiff`. -/
theorem moduleDividedDiff_def :
    moduleDividedDiff (K := K) (ι := ι) (M := M) =
      fun s v f ↦ ∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ • f i := rfl

/-- Evaluates `Lagrange.moduleDividedDiff` as a nodal-derivative weighted sum. -/
@[simp, grind =]
theorem moduleDividedDiff_apply (s : Finset ι) (v : ι → K) (f : ι → M) :
    moduleDividedDiff s v f = ∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ • f i := rfl

/-- Over the empty node index set, `Lagrange.moduleDividedDiff` vanishes. -/
theorem moduleDividedDiff_empty (v : ι → K) (f : ι → M) :
    moduleDividedDiff ∅ v f = 0 := Finset.sum_empty

/-- `Lagrange.moduleDividedDiff` maps the zero nodal family to `0`. -/
theorem moduleDividedDiff_zero (s : Finset ι) (v : ι → K) :
    moduleDividedDiff s v (0 : ι → M) = 0 := by simp [moduleDividedDiff_apply]

/-- Additivity of `Lagrange.moduleDividedDiff` in the nodal values. -/
theorem moduleDividedDiff_add (s : Finset ι) (v : ι → K) (f₁ f₂ : ι → M) :
    moduleDividedDiff s v (fun i ↦ f₁ i + f₂ i) =
      moduleDividedDiff s v f₁ + moduleDividedDiff s v f₂ := by
  simp only [moduleDividedDiff_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `Lagrange.moduleDividedDiff` in the nodal values. -/
theorem moduleDividedDiff_smul {R : Type*} [DistribSMul R M] [SMulCommClass R K M]
    (s : Finset ι) (v : ι → K) (c : R) (f : ι → M) :
    moduleDividedDiff s v (fun i ↦ c • f i) = c • moduleDividedDiff s v f := by
  simp only [moduleDividedDiff_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_comm c _ (f i)).symm

/-- `Lagrange.moduleDividedDiff` depends only on the restriction of `f` to `s`. -/
theorem moduleDividedDiff_congr {s : Finset ι} {v : ι → K} {f₁ f₂ : ι → M}
    (hf : ∀ i ∈ s, f₁ i = f₂ i) :
    moduleDividedDiff s v f₁ = moduleDividedDiff s v f₂ :=
  Finset.sum_congr rfl fun i hi ↦ by rw [hf i hi]

/-- `Lagrange.moduleDividedDiff s v f` lies in `Submodule.span K (f '' s)`. -/
theorem moduleDividedDiff_mem_span (s : Finset ι) (v : ι → K) (f : ι → M) :
    moduleDividedDiff s v f ∈ Submodule.span K (f '' (s : Set ι)) :=
  Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- The `k`-th monomial coefficient `∑ i ∈ s, (Lagrange.basis s v i).coeff k • f i` of
`Lagrange.moduleInterpolate`. -/
noncomputable def moduleInterpolateCoeff (s : Finset ι) (v : ι → K) (f : ι → M) (k : ℕ) : M := by
  classical exact ∑ i ∈ s, ((Lagrange.basis s v i).coeff k) • f i

/-- Unapplied unfolding equation for `Lagrange.moduleInterpolateCoeff`. -/
theorem moduleInterpolateCoeff_def [DecidableEq ι] :
    moduleInterpolateCoeff (K := K) (ι := ι) (M := M) =
      fun s v f k ↦ ∑ i ∈ s, ((Lagrange.basis s v i).coeff k) • f i := by
  ext s v f k; unfold moduleInterpolateCoeff; congr!

/-- Evaluates `Lagrange.moduleInterpolateCoeff` in terms of `Lagrange.basis` coefficients. -/
@[simp, grind =]
theorem moduleInterpolateCoeff_apply [DecidableEq ι] (s : Finset ι) (v : ι → K) (f : ι → M)
    (k : ℕ) :
    moduleInterpolateCoeff s v f k = ∑ i ∈ s, ((Lagrange.basis s v i).coeff k) • f i := by
  rw [moduleInterpolateCoeff_def]
end CoreMonoid

section CoreGroup
variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Compatibility of `Lagrange.moduleInterpolate` with negation of nodal values. -/
theorem moduleInterpolate_neg (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ -f i) x = -moduleInterpolate s v f x := by
  classical simp only [moduleInterpolate_apply, smul_neg, Finset.sum_neg_distrib]

/-- Compatibility of `Lagrange.moduleInterpolate` with subtraction of nodal values. -/
theorem moduleInterpolate_sub (s : Finset ι) (v : ι → K) (f₁ f₂ : ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ f₁ i - f₂ i) x =
      moduleInterpolate s v f₁ x - moduleInterpolate s v f₂ x := by
  classical simp only [moduleInterpolate_apply, smul_sub, Finset.sum_sub_distrib]

/-- Compatibility of `Lagrange.moduleDividedDiff` with negation of nodal values. -/
theorem moduleDividedDiff_neg (s : Finset ι) (v : ι → K) (f : ι → M) :
    moduleDividedDiff s v (fun i ↦ -f i) = -moduleDividedDiff s v f := by
  simp only [moduleDividedDiff_apply, smul_neg, Finset.sum_neg_distrib]

/-- Compatibility of `Lagrange.moduleDividedDiff` with subtraction of nodal values. -/
theorem moduleDividedDiff_sub (s : Finset ι) (v : ι → K) (f₁ f₂ : ι → M) :
    moduleDividedDiff s v (fun i ↦ f₁ i - f₂ i) =
      moduleDividedDiff s v f₁ - moduleDividedDiff s v f₂ := by
  simp only [moduleDividedDiff_apply, smul_sub, Finset.sum_sub_distrib]

/-- Pointwise Lagrange interpolation error `g x - moduleInterpolate s v (fun i ↦ g (v i)) x` of
`g : K → M` relative to nodes `v : ι → K` on `s : Finset ι`. -/
noncomputable def moduleInterpError (s : Finset ι) (v : ι → K) (g : K → M) (x : K) : M :=
  g x - moduleInterpolate s v (fun i ↦ g (v i)) x

/-- Unapplied unfolding equation for `Lagrange.moduleInterpError`. -/
theorem moduleInterpError_def :
    moduleInterpError (K := K) (ι := ι) (M := M) =
      fun s v g x ↦ g x - moduleInterpolate s v (fun i ↦ g (v i)) x := rfl

/-- Evaluates `Lagrange.moduleInterpError` as `g x - moduleInterpolate s v (fun i ↦ g (v i)) x`. -/
@[simp, grind =]
theorem moduleInterpError_apply (s : Finset ι) (v : ι → K) (g : K → M) (x : K) :
    moduleInterpError s v g x = g x - moduleInterpolate s v (fun i ↦ g (v i)) x := rfl

/-- Over the empty node set, `Lagrange.moduleInterpError ∅ v g` equals `g`. -/
theorem moduleInterpError_empty (v : ι → K) (g : K → M) (x : K) :
    moduleInterpError ∅ v g x = g x := by
  rw [moduleInterpError_apply, moduleInterpolate_empty, sub_zero]

/-- `Lagrange.moduleInterpError` vanishes on the zero function. -/
theorem moduleInterpError_zero (s : Finset ι) (v : ι → K) (x : K) :
    moduleInterpError s v (0 : K → M) x = 0 := by
  rw [moduleInterpError_apply, Pi.zero_apply]
  exact sub_eq_zero.mpr (moduleInterpolate_zero s v x).symm

/-- Additivity of `Lagrange.moduleInterpError` in the target function. -/
theorem moduleInterpError_add (s : Finset ι) (v : ι → K) (g₁ g₂ : K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ g₁ μ + g₂ μ) x =
      moduleInterpError s v g₁ x + moduleInterpError s v g₂ x := by
  simp only [moduleInterpError_apply, moduleInterpolate_add]; abel

/-- Compatibility of `Lagrange.moduleInterpError` with negation. -/
theorem moduleInterpError_neg (s : Finset ι) (v : ι → K) (g : K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ -g μ) x = -moduleInterpError s v g x := by
  simp only [moduleInterpError_apply, moduleInterpolate_neg]; abel

/-- Compatibility of `Lagrange.moduleInterpError` with subtraction. -/
theorem moduleInterpError_sub (s : Finset ι) (v : ι → K) (g₁ g₂ : K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ g₁ μ - g₂ μ) x =
      moduleInterpError s v g₁ x - moduleInterpError s v g₂ x := by
  simp only [moduleInterpError_apply, moduleInterpolate_sub]; abel

/-- Scalar-multiplication homogeneity of `Lagrange.moduleInterpError`. -/
theorem moduleInterpError_smul {R : Type*} [DistribSMul R M] [SMulCommClass R K M]
    (s : Finset ι) (v : ι → K) (c : R) (g : K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ c • g μ) x = c • moduleInterpError s v g x := by
  rw [moduleInterpError_apply, moduleInterpError_apply, moduleInterpolate_smul, smul_sub]

/-- Linearity of `Lagrange.moduleInterpError` over finite sums. -/
theorem moduleInterpError_finset_sum {α : Type*} (s : Finset ι) (v : ι → K) (t : Finset α)
    (G : α → K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ ∑ a ∈ t, G a μ) x =
      ∑ a ∈ t, moduleInterpError s v (G a) x := by
  rw [moduleInterpError_apply, moduleInterpolate_finset_sum, ← Finset.sum_sub_distrib]; rfl
end CoreGroup

section ScalarBridges
variable {K ι : Type*} [Field K]

/-- Scalar bridge: for `M = K`, `Lagrange.moduleInterpolate` coincides with evaluation of
`Lagrange.interpolate`. -/
theorem moduleInterpolate_eq_eval_interpolate [DecidableEq ι] (s : Finset ι) (v : ι → K)
    (f : ι → K) (x : K) :
    moduleInterpolate s v f x = (Lagrange.interpolate s v f).eval x := by
  rw [moduleInterpolate_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, mul_comm]

/-- Scalar bridge: on `Fin m`, `Lagrange.moduleDividedDiff Finset.univ v (g ∘ v)` coincides with
`Lagrange.dividedDiff v g`. -/
theorem moduleDividedDiff_fin_eq_dividedDiff {m : ℕ} (v : Fin m → K) (g : K → K) :
    moduleDividedDiff Finset.univ v (g ∘ v) = Lagrange.dividedDiff v g := by
  rw [moduleDividedDiff_apply, Lagrange.dividedDiff_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Lagrange.eval_derivative_nodal_eq_prod hi, Finset.prod_inv_distrib, Function.comp_apply,
    smul_eq_mul, mul_comm]
end ScalarBridges

/-! ### Nodal interpolation, idempotence, and multiplier error identity -/

section NodeInterpolationMonoid
variable {K ι M : Type*} [Field K] [AddCommMonoid M] [Module K M]

/-- When `v` is injective on `s`, `Lagrange.moduleInterpolate s v f` takes the prescribed value
`f k` at each node `v k` (`k ∈ s`). -/
theorem moduleInterpolate_apply_node {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {k : ι} (hk : k ∈ s) (f : ι → M) :
    moduleInterpolate s v f (v k) = f k := by
  classical
  rw [moduleInterpolate_apply, ← Finset.add_sum_erase _ _ hk, Lagrange.eval_basis_self hvs hk,
    one_smul, Finset.sum_eq_zero fun j hj ↦ by
      rw [Lagrange.eval_basis_of_ne (Finset.mem_erase.mp hj).1 hk, zero_smul], add_zero]

/-- Re-interpolating the nodal evaluations of `Lagrange.moduleInterpolate s v f` reproduces
`Lagrange.moduleInterpolate s v f` identically when `v` is injective on `s`. -/
theorem moduleInterpolate_comp_moduleInterpolate {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (f : ι → M) (x : K) :
    moduleInterpolate s v (fun i ↦ moduleInterpolate s v f (v i)) x =
      moduleInterpolate s v f x :=
  moduleInterpolate_congr (fun _ hi ↦ moduleInterpolate_apply_node hvs hi f) x

/-- When `v` is injective on a nonempty index set `s`, `Lagrange.moduleInterpolate` reproduces
constant vectors. -/
theorem moduleInterpolate_const {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (m : M) (x : K) :
    moduleInterpolate s v (fun _ ↦ m) x = m := by
  classical
  rw [moduleInterpolate_apply, ← Finset.sum_smul, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis hvs hs, Polynomial.eval_one, one_smul]
end NodeInterpolationMonoid

section NodeInterpolationGroup
variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- When `v` is injective on `s`, `Lagrange.moduleInterpError s v g` vanishes at every node `v k`
(`k ∈ s`). -/
theorem moduleInterpError_apply_node {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {k : ι} (hk : k ∈ s) (g : K → M) :
    moduleInterpError s v g (v k) = 0 := by
  rw [moduleInterpError_apply, moduleInterpolate_apply_node hvs hk, sub_self]

/-- The interpolation error operator annihilates every output of `Lagrange.moduleInterpolate` when
`v` is injective on `s`. -/
theorem moduleInterpError_moduleInterpolate {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (f : ι → M) (x : K) :
    moduleInterpError s v (moduleInterpolate s v f) x = 0 := by
  rw [moduleInterpError_apply, moduleInterpolate_comp_moduleInterpolate hvs, sub_self]

/-- Multiplier decomposition for the interpolation error of `μ ↦ θ μ • I(g)(μ)` when `v` is
injective on `s`. -/
theorem moduleInterpError_smul_moduleInterpolate {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (θ : K → K) (g : K → M) (x : K) :
    moduleInterpError s v (fun μ ↦ θ μ • moduleInterpolate s v (fun i ↦ g (v i)) μ) x =
      θ x • moduleInterpolate s v (fun i ↦ g (v i)) x -
        moduleInterpolate s v (fun i ↦ θ (v i) • g (v i)) x := by
  rw [moduleInterpError_apply]; congr 1
  exact moduleInterpolate_congr
    (fun i hi ↦ by rw [moduleInterpolate_apply_node hvs hi (fun j ↦ g (v j))]) x
end NodeInterpolationGroup

end Lagrange

/-! ### Linear map, continuous linear map, and inner-product equivariance -/

namespace LinearMap

section Monoid
variable {K ι M N : Type*} [Field K] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]

/-- `K`-linear maps commute with `Lagrange.moduleInterpolate`. -/
theorem map_moduleInterpolate (L : M →ₗ[K] N) (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) :
    L (Lagrange.moduleInterpolate s v f x) =
      Lagrange.moduleInterpolate s v (fun i ↦ L (f i)) x := by
  classical simp only [Lagrange.moduleInterpolate_apply, map_sum, map_smul]

/-- `K`-linear maps commute with `Lagrange.moduleDividedDiff`. -/
theorem map_moduleDividedDiff (L : M →ₗ[K] N) (s : Finset ι) (v : ι → K) (f : ι → M) :
    L (Lagrange.moduleDividedDiff s v f) = Lagrange.moduleDividedDiff s v (fun i ↦ L (f i)) := by
  simp only [Lagrange.moduleDividedDiff_apply, map_sum, map_smul]
end Monoid

section Group
variable {K ι M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `K`-linear maps commute with `Lagrange.moduleInterpError`. -/
theorem map_moduleInterpError (L : M →ₗ[K] N) (s : Finset ι) (v : ι → K) (g : K → M) (x : K) :
    L (Lagrange.moduleInterpError s v g x) =
      Lagrange.moduleInterpError s v (fun μ ↦ L (g μ)) x := by
  rw [Lagrange.moduleInterpError_apply, Lagrange.moduleInterpError_apply, map_sub,
    L.map_moduleInterpolate]
end Group

end LinearMap

namespace ContinuousLinearMap

section Monoid
variable {K ι M N : Type*} [Field K] [TopologicalSpace M] [AddCommMonoid M] [Module K M]
  [TopologicalSpace N] [AddCommMonoid N] [Module K N]

/-- Continuous `K`-linear maps commute with `Lagrange.moduleInterpolate`. -/
theorem map_moduleInterpolate (L : M →L[K] N) (s : Finset ι) (v : ι → K) (f : ι → M) (x : K) :
    L (Lagrange.moduleInterpolate s v f x) =
      Lagrange.moduleInterpolate s v (fun i ↦ L (f i)) x :=
  L.toLinearMap.map_moduleInterpolate s v f x

/-- Continuous `K`-linear maps commute with `Lagrange.moduleDividedDiff`. -/
theorem map_moduleDividedDiff (L : M →L[K] N) (s : Finset ι) (v : ι → K) (f : ι → M) :
    L (Lagrange.moduleDividedDiff s v f) = Lagrange.moduleDividedDiff s v (fun i ↦ L (f i)) :=
  L.toLinearMap.map_moduleDividedDiff s v f
end Monoid

section Group
variable {K ι M N : Type*} [Field K] [TopologicalSpace M] [AddCommGroup M] [Module K M]
  [TopologicalSpace N] [AddCommGroup N] [Module K N]

/-- Continuous `K`-linear maps commute with `Lagrange.moduleInterpError`. -/
theorem map_moduleInterpError (L : M →L[K] N) (s : Finset ι) (v : ι → K) (g : K → M) (x : K) :
    L (Lagrange.moduleInterpError s v g x) =
      Lagrange.moduleInterpError s v (fun μ ↦ L (g μ)) x :=
  L.toLinearMap.map_moduleInterpError s v g x
end Group

end ContinuousLinearMap

namespace Lagrange

section InnerProduct
variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Inner product in the right slot commutes with `Lagrange.moduleInterpolate`. -/
theorem inner_moduleInterpolate_right (y : E) (s : Finset ι) (v : ι → 𝕜) (f : ι → E) (x : 𝕜) :
    inner 𝕜 y (moduleInterpolate s v f x) =
      moduleInterpolate s v (fun i ↦ inner 𝕜 y (f i)) x :=
  (innerₛₗ 𝕜 y).map_moduleInterpolate s v f x

/-- Inner product in the right slot commutes with `Lagrange.moduleInterpError`. -/
theorem inner_moduleInterpError_right (y : E) (s : Finset ι) (v : ι → 𝕜) (g : 𝕜 → E) (x : 𝕜) :
    inner 𝕜 y (moduleInterpError s v g x) =
      moduleInterpError s v (fun μ ↦ inner 𝕜 y (g μ)) x :=
  (innerₛₗ 𝕜 y).map_moduleInterpError s v g x

/-- Inner product in the right slot commutes with `Lagrange.moduleDividedDiff`. -/
theorem inner_moduleDividedDiff_right (y : E) (s : Finset ι) (v : ι → 𝕜) (f : ι → E) :
    inner 𝕜 y (moduleDividedDiff s v f) =
      moduleDividedDiff s v (fun i ↦ inner 𝕜 y (f i)) :=
  (innerₛₗ 𝕜 y).map_moduleDividedDiff s v f
end InnerProduct

/-! ### Exact polynomial reproduction, monomial expansion, and nodal-polynomial remainders -/

section PolynomialReproductionMonoid
variable {K ι M : Type*} [Field K] [AddCommMonoid M] [Module K M]

private lemma X_sub_C_mul_basis_eq [DecidableEq ι] {s : Finset ι} (v : ι → K) {i : ι}
    (hi : i ∈ s) :
    (Polynomial.X - Polynomial.C (v i)) * Lagrange.basis s v i =
      Polynomial.C ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ * Lagrange.nodal s v := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    Lagrange.nodalWeight_eq_eval_derivative_nodal hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
    mul_left_comm, ← Lagrange.nodal_eq_mul_nodal_erase hi]

/-- Exact reproduction of scalar polynomials tensored with `m : M` when `v` is injective on `s`
and `P = 0 ∨ P.natDegree < s.card`. -/
theorem moduleInterpolate_polynomial_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {P : K[X]} (hP : P = 0 ∨ P.natDegree < s.card) (m : M) (x : K) :
    moduleInterpolate s v (fun i ↦ P.eval (v i) • m) x = P.eval x • m := by
  classical
  have hdeg : P.degree < s.card := by
    rcases hP with rfl | hlt
    · simp
    · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have heval : ∑ i ∈ s, (Lagrange.basis s v i).eval x * P.eval (v i) = P.eval x := by
    simpa only [moduleInterpolate_apply, smul_eq_mul] using
      (moduleInterpolate_eq_eval_interpolate s v (fun i ↦ P.eval (v i)) x).trans
        (congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hvs hdeg).symm)
  simp only [moduleInterpolate_apply, smul_smul, ← Finset.sum_smul, heval]

/-- Exact reproduction of vector-valued polynomials `x ↦ ∑ k ∈ Finset.range d, (x ^ k) • c k` of
length `d ≤ s.card` when `v` is injective on `s`. -/
theorem moduleInterpolate_sum_pow_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {d : ℕ} (hd : d ≤ s.card) (c : ℕ → M) (x : K) :
    moduleInterpolate s v (fun i ↦ ∑ k ∈ Finset.range d, (v i ^ k) • c k) x =
      ∑ k ∈ Finset.range d, (x ^ k) • c k := by
  rw [moduleInterpolate_finset_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : (Polynomial.X ^ k : K[X]).natDegree < s.card := by
    rw [Polynomial.natDegree_X_pow]; exact (Finset.mem_range.mp hk).trans_le hd
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    moduleInterpolate_polynomial_smul hvs (Or.inr hk_lt) (c k) x

/-- Monomial expansion of `Lagrange.moduleInterpolate` when `v` is injective on `s`. -/
theorem moduleInterpolate_eq_sum_pow_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (f : ι → M) (x : K) :
    moduleInterpolate s v f x =
      ∑ k ∈ Finset.range s.card, (x ^ k) • moduleInterpolateCoeff s v f k := by
  classical
  rw [moduleInterpolate_apply]
  have hterm : ∀ i ∈ s, ((Lagrange.basis s v i).eval x) • f i =
      ∑ k ∈ Finset.range s.card, (x ^ k) • (((Lagrange.basis s v i).coeff k) • f i) := by
    intro i hi
    have hdeg : (Lagrange.basis s v i).natDegree < s.card := by
      rw [Lagrange.natDegree_basis hvs hi]
      exact Nat.sub_lt (Finset.card_pos.mpr ⟨i, hi⟩) zero_lt_one
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, mul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.smul_sum, moduleInterpolateCoeff_apply]

/-- When `v` is injective on a nonempty node set `s`, the top monomial coefficient of degree
`s.card - 1` of `Lagrange.moduleInterpolate s v f` equals `Lagrange.moduleDividedDiff s v f`. -/
theorem moduleInterpolateCoeff_card_sub_one {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (f : ι → M) :
    moduleInterpolateCoeff s v f (s.card - 1) = moduleDividedDiff s v f := by
  classical
  have hcard : (s.card - 1) + 1 = s.card := Nat.sub_add_cancel hs.card_pos
  rw [moduleInterpolateCoeff_apply, moduleDividedDiff_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff s.card) (X_sub_C_mul_basis_eq v hi)
  have htop : (Lagrange.basis s v i).coeff ((s.card - 1) + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Lagrange.natDegree_basis hvs hi]; exact Nat.lt_succ_self _)
  have hlhs : ((Polynomial.X - Polynomial.C (v i)) * Lagrange.basis s v i).coeff s.card =
      (Lagrange.basis s v i).coeff (s.card - 1) := by
    conv_lhs => rw [← hcard]
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, htop,
      mul_zero, sub_zero]
  have hrhs :
      (Polynomial.C ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ *
          Lagrange.nodal s v).coeff s.card =
        ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ := by
    rw [Polynomial.coeff_C_mul, ← Lagrange.natDegree_nodal (s := s) (v := v),
      ← Polynomial.leadingCoeff, Lagrange.nodal_monic.leadingCoeff, mul_one]
  rw [hlhs, hrhs] at hcoeff; rw [hcoeff]

/-- On `Fin m` with `[NeZero m]` and injective nodes `v`, the `(m - 1)`-st coefficient of
`Lagrange.moduleInterpolate` for `g ∘ v` coincides with `Lagrange.dividedDiff v g`. -/
theorem moduleInterpolateCoeff_fin_eq_dividedDiff {m : ℕ} [NeZero m] {v : Fin m → K}
    (hv : Function.Injective v) (g : K → K) :
    moduleInterpolateCoeff Finset.univ v (g ∘ v) (m - 1) = Lagrange.dividedDiff v g := by
  have hs : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, NeZero.pos m⟩⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (moduleInterpolateCoeff_card_sub_one hv.injOn hs (g ∘ v)).trans
      (moduleDividedDiff_fin_eq_dividedDiff v g)
end PolynomialReproductionMonoid

section PolynomialReproductionGroup
variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The interpolation error vanishes on scalar polynomials of degree strictly less than `s.card`
tensored with `m : M`. -/
theorem moduleInterpError_polynomial_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {P : K[X]} (hP : P = 0 ∨ P.natDegree < s.card) (m : M) (x : K) :
    moduleInterpError s v (fun μ ↦ P.eval μ • m) x = 0 := by
  rw [moduleInterpError_apply, moduleInterpolate_polynomial_smul hvs hP, sub_self]

/-- Exact interpolation remainder for the degree-`s.card` monomial `μ ↦ (μ ^ s.card) • m`. -/
theorem moduleInterpError_pow_card_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (m : M) (x : K) :
    moduleInterpError s v (fun μ ↦ (μ ^ s.card) • m) x = (Lagrange.nodal s v).eval x • m := by
  let R : K[X] := Polynomial.X ^ s.card - Lagrange.nodal s v
  have hR : R = 0 ∨ R.natDegree < s.card := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · refine Or.inr ?_
      have hdeg_eq : (Polynomial.X ^ s.card : K[X]).degree = (Lagrange.nodal s v).degree := by
        rw [Polynomial.degree_X_pow, Lagrange.degree_nodal]
      have hlc_eq :
          (Polynomial.X ^ s.card : K[X]).leadingCoeff = (Lagrange.nodal s v).leadingCoeff := by
        rw [(Polynomial.monic_X_pow s.card).leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
      have hlt : R.degree < (Polynomial.X ^ s.card : K[X]).degree :=
        Polynomial.degree_sub_lt_left hdeg_eq (pow_ne_zero s.card Polynomial.X_ne_zero) hlc_eq
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_X_pow, Nat.cast_lt] at hlt
      exact hlt
  have hcongr : moduleInterpolate s v (fun i ↦ (v i ^ s.card) • m) x =
      moduleInterpolate s v (fun i ↦ R.eval (v i) • m) x :=
    moduleInterpolate_congr (fun i hi ↦ by
      simp only [R, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Lagrange.eval_nodal_at_node hi, sub_zero]) x
  rw [moduleInterpError_apply, hcongr, moduleInterpolate_polynomial_smul hvs hR,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_smul, sub_sub_cancel]

/-- Exact remainder for multiplying an interpolant by the coordinate `μ`: when `v` is injective on
a nonempty set `s`, `moduleInterpError s v (fun μ ↦ μ • moduleInterpolate s v f μ) x` equals
`(Lagrange.nodal s v).eval x • moduleDividedDiff s v f`. -/
theorem moduleInterpError_id_smul_moduleInterpolate {s : Finset ι} {v : ι → K}
    (hvs : Set.InjOn v s) (hs : s.Nonempty) (f : ι → M) (x : K) :
    moduleInterpError s v (fun μ ↦ μ • moduleInterpolate s v f μ) x =
      (Lagrange.nodal s v).eval x • moduleDividedDiff s v f := by
  have hcard : (s.card - 1) + 1 = s.card := Nat.sub_add_cancel hs.card_pos
  have hexpand : (fun μ : K ↦ μ • moduleInterpolate s v f μ) =
      fun μ : K ↦
        (∑ k ∈ Finset.range (s.card - 1), (μ ^ (k + 1)) • moduleInterpolateCoeff s v f k) +
          (μ ^ s.card) • moduleInterpolateCoeff s v f (s.card - 1) := by
    ext μ; rw [moduleInterpolate_eq_sum_pow_smul hvs f μ, Finset.smul_sum]
    conv_lhs => rw [← hcard, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← pow_succ']
    · rw [smul_smul, ← pow_succ', hcard]
  rw [hexpand, moduleInterpError_add, moduleInterpError_finset_sum]
  have hlow : ∑ k ∈ Finset.range (s.card - 1),
      moduleInterpError s v (fun μ ↦ (μ ^ (k + 1)) • moduleInterpolateCoeff s v f k) x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : (Polynomial.X ^ (k + 1) : K[X]).natDegree < s.card := by
      rw [Polynomial.natDegree_X_pow, ← hcard]
      exact Nat.add_lt_add_right (Finset.mem_range.mp hk) 1
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      moduleInterpError_polynomial_smul hvs (Or.inr hk_lt) (moduleInterpolateCoeff s v f k) x
  rw [hlow, zero_add, moduleInterpError_pow_card_smul hvs,
    moduleInterpolateCoeff_card_sub_one hvs hs]
end PolynomialReproductionGroup

/-! ### Barycentric formulas and simple-pole Cauchy-kernel identities -/

section BarycentricMonoid
variable {K ι M : Type*} [Field K] [AddCommMonoid M] [Module K M]

/-- First barycentric form of `Lagrange.moduleInterpolate` at any `x : K` avoiding all nodes. -/
theorem moduleInterpolate_eq_nodal_smul_sum {s : Finset ι} {v : ι → K} (f : ι → M) {x : K}
    (hx : ∀ i ∈ s, x ≠ v i) :
    moduleInterpolate s v f x =
      (Lagrange.nodal s v).eval x •
        ∑ i ∈ s, (((Lagrange.nodal s v).derivative.eval (v i) * (x - v i))⁻¹) • f i := by
  classical
  rw [moduleInterpolate_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Lagrange.eval_basis_not_at_node hi (hx i hi),
    Lagrange.nodalWeight_eq_eval_derivative_nodal hi, ← mul_inv, mul_smul]

/-- Second (scale-invariant) barycentric form of `Lagrange.moduleInterpolate` when `v` is injective
on a nonempty node set `s` and `x` avoids all nodes. -/
theorem moduleInterpolate_eq_div_sum {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) (f : ι → M) {x : K} (hx : ∀ i ∈ s, x ≠ v i) :
    moduleInterpolate s v f x =
      (∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i) * (x - v i))⁻¹)⁻¹ •
        ∑ i ∈ s, (((Lagrange.nodal s v).derivative.eval (v i) * (x - v i))⁻¹) • f i := by
  have h1 := moduleInterpolate_const hvs hs (1 : K) x
  rw [moduleInterpolate_eq_nodal_smul_sum (fun _ ↦ (1 : K)) hx] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [moduleInterpolate_eq_nodal_smul_sum f hx, eq_inv_of_mul_eq_one_left h1]

/-- Simple-pole Cauchy-kernel top divided-difference identity: for `v` injective on `s`, a pole
`p : K` avoiding all nodes, and `Q = 0 ∨ Q.natDegree < s.card`, the top divided difference of
`i ↦ (Q.eval (v i) / (p - v i)) • m` equals `(Q.eval p / (Lagrange.nodal s v).eval p) • m`. -/
theorem moduleDividedDiff_eval_div_sub_smul {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {p : K} (hp : ∀ i ∈ s, p ≠ v i) {Q : K[X]} (hQ : Q = 0 ∨ Q.natDegree < s.card) (m : M) :
    moduleDividedDiff s v (fun i ↦ (Q.eval (v i) / (p - v i)) • m) =
      (Q.eval p / (Lagrange.nodal s v).eval p) • m := by
  have hnod_ne : (Lagrange.nodal s v).eval p ≠ 0 := Lagrange.eval_nodal_not_at_node hp
  have hbary :=
    Lagrange.eval_eq_eval_nodal_mul_sum_div_eval_derivative_nodal_of_natDegree_lt hvs hQ hp
  have hsum :
      ∑ i ∈ s, ((Lagrange.nodal s v).derivative.eval (v i))⁻¹ * (Q.eval (v i) / (p - v i)) =
        Q.eval p / (Lagrange.nodal s v).eval p := by
    rw [hbary, mul_div_cancel_left₀ _ hnod_ne]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_mul_eq_div, div_right_comm, div_div]
  simp only [moduleDividedDiff_apply, smul_smul, ← Finset.sum_smul, hsum]
end BarycentricMonoid

section BarycentricGroup
variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Cleared-denominator simple-pole Cauchy-kernel interpolation identity valid for every `x : K`. -/
theorem sub_smul_moduleInterpolate_eval_div_sub {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {p : K} (hp : ∀ i ∈ s, p ≠ v i) {Q : K[X]} (hQ : Q = 0 ∨ Q.natDegree < s.card)
    (m : M) (x : K) :
    (p - x) • moduleInterpolate s v (fun i ↦ (Q.eval (v i) / (p - v i)) • m) x =
      (Q.eval x - Q.eval p / (Lagrange.nodal s v).eval p * (Lagrange.nodal s v).eval x) • m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hQ0 : Q = 0 := hQ.resolve_right (by simp)
    subst hQ0; simp [moduleInterpolate_empty]
  · let g : ι → M := fun i ↦ (Q.eval (v i) / (p - v i)) • m
    let G : K → M := moduleInterpolate s v g
    have herr : moduleInterpError s v (fun μ ↦ (p - μ) • G μ) x =
        -((Lagrange.nodal s v).eval x • moduleDividedDiff s v g) := by
      have hsplit : (fun μ ↦ (p - μ) • G μ) = (fun μ ↦ p • G μ - μ • G μ) :=
        funext fun μ ↦ sub_smul p μ (G μ)
      rw [hsplit, moduleInterpError_sub, moduleInterpError_smul,
        moduleInterpError_moduleInterpolate hvs, smul_zero, zero_sub,
        moduleInterpError_id_smul_moduleInterpolate hvs hs]
    have hnodal_interp :
        moduleInterpolate s v (fun i ↦ (p - v i) • G (v i)) x = Q.eval x • m := by
      have hcongr : moduleInterpolate s v (fun i ↦ (p - v i) • G (v i)) x =
          moduleInterpolate s v (fun i ↦ Q.eval (v i) • m) x :=
        moduleInterpolate_congr (fun i hi ↦ by
          dsimp only [G, g]
          rw [moduleInterpolate_apply_node hvs hi, smul_smul,
            mul_div_cancel₀ _ (sub_ne_zero.mpr (hp i hi))]) x
      rw [hcongr, moduleInterpolate_polynomial_smul hvs hQ]
    rw [moduleInterpError_apply, hnodal_interp, moduleDividedDiff_eval_div_sub_smul hvs hp hQ m,
      smul_smul, mul_comm ((Lagrange.nodal s v).eval x)] at herr
    calc
      (p - x) • G x = ((p - x) • G x - Q.eval x • m) + Q.eval x • m := (sub_add_cancel _ _).symm
      _ = -((Q.eval p / (Lagrange.nodal s v).eval p * (Lagrange.nodal s v).eval x) • m) +
            Q.eval x • m := by rw [herr]
      _ = (Q.eval x -
            Q.eval p / (Lagrange.nodal s v).eval p * (Lagrange.nodal s v).eval x) • m := by
        rw [sub_smul, add_comm, sub_eq_add_neg]

/-- Exact simple-pole Cauchy-kernel interpolation error at any `x ≠ p`. -/
theorem eval_div_sub_smul_sub_moduleInterpolate {s : Finset ι} {v : ι → K} (hvs : Set.InjOn v s)
    {p : K} (hp : ∀ i ∈ s, p ≠ v i) {Q : K[X]} (hQ : Q = 0 ∨ Q.natDegree < s.card)
    (m : M) {x : K} (hpx : p ≠ x) :
    (Q.eval x / (p - x)) • m -
        moduleInterpolate s v (fun i ↦ (Q.eval (v i) / (p - v i)) • m) x =
      ((Lagrange.nodal s v).eval x * Q.eval p /
        ((p - x) * (Lagrange.nodal s v).eval p)) • m := by
  have hsub_ne : p - x ≠ 0 := sub_ne_zero.mpr hpx
  have hnod_ne : (Lagrange.nodal s v).eval p ≠ 0 := Lagrange.eval_nodal_not_at_node hp
  have hclear :=
    congrArg ((p - x)⁻¹ • ·) (sub_smul_moduleInterpolate_eval_div_sub hvs hp hQ m x)
  rw [inv_smul_smul₀ hsub_ne, smul_smul] at hclear
  rw [hclear, ← sub_smul]; congr 1; field_simp [hsub_ne, hnod_ne]; ring
end BarycentricGroup

/-! ### Smoothness and iterated derivatives over normed fields -/

section IteratedDerivative
variable {𝕜 ι V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private lemma contDiff_polynomial_eval_field (P : 𝕜[X]) (n : WithTop ℕ∞) :
    ContDiff 𝕜 n (fun z : 𝕜 ↦ P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]; exact contDiff_const.mul (contDiff_id.pow k)

private lemma iteratedDeriv_polynomial_eval_smul (P : 𝕜[X]) (c : V) (n : ℕ) :
    iteratedDeriv n (fun z : 𝕜 ↦ P.eval z • c) =
      fun z : 𝕜 ↦ (Polynomial.derivative^[n] P).eval z • c := by
  induction n generalizing P with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have hderiv : deriv (fun z : 𝕜 ↦ P.eval z • c) = fun z : 𝕜 ↦ P.derivative.eval z • c :=
      funext fun z ↦ ((P.hasDerivAt z).smul_const c).deriv
    rw [iteratedDeriv_succ', hderiv, ih]; ext z; rw [Function.iterate_succ_apply]

private lemma iteratedDeriv_finset_sum {α : Type*} (t : Finset α) (F : α → 𝕜 → V) (n : ℕ)
    (hF : ∀ a ∈ t, ContDiff 𝕜 n (F a)) (x : 𝕜) :
    iteratedDeriv n (fun z ↦ ∑ a ∈ t, F a z) x = ∑ a ∈ t, iteratedDeriv n (F a) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    have ha : ContDiff 𝕜 n (F a) := hF a (Finset.mem_insert_self a u)
    have hu : ∀ b ∈ u, ContDiff 𝕜 n (F b) := fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    have hsum_u : ContDiff 𝕜 n (fun z ↦ ∑ b ∈ u, F b z) := ContDiff.sum fun b hb ↦ hu b hb
    have hfun : (fun z ↦ ∑ b ∈ insert a u, F b z) = F a + (fun z ↦ ∑ b ∈ u, F b z) :=
      funext fun _ ↦ Finset.sum_insert hau
    rw [hfun, iteratedDeriv_add ha.contDiffAt hsum_u.contDiffAt, Finset.sum_insert hau, ih hu]

/-- `Lagrange.moduleInterpolate s v f` is `C^∞` (`ContDiff 𝕜 ⊤`) over any nontrivially normed
field `𝕜` (in particular over `ℂ` and `ℝ`). -/
theorem contDiff_moduleInterpolate (s : Finset ι) (v : ι → 𝕜) (f : ι → V) :
    ContDiff 𝕜 ⊤ (moduleInterpolate s v f) := by
  classical
  rw [show moduleInterpolate s v f = fun z ↦ ∑ i ∈ s, ((Lagrange.basis s v i).eval z) • f i from
    funext (moduleInterpolate_apply s v f)]
  exact ContDiff.sum fun i _ ↦
    (contDiff_polynomial_eval_field (Lagrange.basis s v i) ⊤).smul contDiff_const

/-- For `v` injective on a nonempty node set `s`, the `(s.card - 1)`-st iterated derivative of
`Lagrange.moduleInterpolate s v f` equals
`((s.card - 1).factorial : 𝕜) • moduleDividedDiff s v f`. -/
theorem iteratedDeriv_card_sub_one_moduleInterpolate {s : Finset ι} {v : ι → 𝕜}
    (hvs : Set.InjOn v s) (hs : s.Nonempty) (f : ι → V) (x : 𝕜) :
    iteratedDeriv (s.card - 1) (moduleInterpolate s v f) x =
      ((s.card - 1).factorial : 𝕜) • moduleDividedDiff s v f := by
  let d : ℕ := s.card - 1
  have hcard : d + 1 = s.card := Nat.sub_add_cancel hs.card_pos
  have hexpand : moduleInterpolate s v f =
      fun z ↦ ∑ k ∈ Finset.range (d + 1), (z ^ k) • moduleInterpolateCoeff s v f k := by
    ext z; simpa only [hcard] using moduleInterpolate_eq_sum_pow_smul hvs f z
  rw [show s.card - 1 = d from rfl, hexpand,
    iteratedDeriv_finset_sum (Finset.range (d + 1))
      (fun k z ↦ (z ^ k) • moduleInterpolateCoeff s v f k) d
      (fun k _ ↦ (contDiff_id.pow k).smul contDiff_const) x,
    Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range d,
      iteratedDeriv d (fun z : 𝕜 ↦ (z ^ k) • moduleInterpolateCoeff s v f k) x = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [show (fun z : 𝕜 ↦ (z ^ k) • moduleInterpolateCoeff s v f k) =
        fun z ↦ (Polynomial.X ^ k : 𝕜[X]).eval z • moduleInterpolateCoeff s v f k from by ext; simp,
      iteratedDeriv_polynomial_eval_smul,
      Polynomial.iterate_derivative_eq_zero
        (by rw [Polynomial.natDegree_X_pow]; exact Finset.mem_range.mp hk)]
    simp
  have htop : iteratedDeriv d (fun z : 𝕜 ↦ (z ^ d) • moduleInterpolateCoeff s v f d) x =
      (d.factorial : 𝕜) • moduleInterpolateCoeff s v f d := by
    rw [show (fun z : 𝕜 ↦ (z ^ d) • moduleInterpolateCoeff s v f d) =
        fun z ↦ (Polynomial.X ^ d : 𝕜[X]).eval z • moduleInterpolateCoeff s v f d from by ext; simp,
      iteratedDeriv_polynomial_eval_smul]
    have hdeg0 : (Polynomial.derivative^[d] (Polynomial.X ^ d : 𝕜[X])).natDegree = 0 := by
      have hle := Polynomial.natDegree_iterate_derivative (Polynomial.X ^ d : 𝕜[X]) d
      rw [Polynomial.natDegree_X_pow, Nat.sub_self] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_iterate_derivative, zero_add,
      Polynomial.coeff_X_pow_self, Nat.descFactorial_self, nsmul_one]
    simp only [Polynomial.eval_C]
  rw [hlow, zero_add, htop, show d = s.card - 1 from rfl,
    moduleInterpolateCoeff_card_sub_one hvs hs]

/-- Over a characteristic-zero nontrivially normed field `𝕜` (in particular `ℂ` and `ℝ`), scaling
the `(s.card - 1)`-st iterated derivative of `Lagrange.moduleInterpolate s v f` by
`((s.card - 1)! : 𝕜)⁻¹` extracts `Lagrange.moduleDividedDiff s v f`. -/
theorem inv_factorial_smul_iteratedDeriv_moduleInterpolate [CharZero 𝕜] {s : Finset ι}
    {v : ι → 𝕜} (hvs : Set.InjOn v s) (hs : s.Nonempty) (f : ι → V) (x : 𝕜) :
    (((s.card - 1).factorial : 𝕜)⁻¹) •
        iteratedDeriv (s.card - 1) (moduleInterpolate s v f) x =
      moduleDividedDiff s v f := by
  rw [iteratedDeriv_card_sub_one_moduleInterpolate hvs hs f x,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
end IteratedDerivative

/-! ### Concrete Hilbert-space non-vacuity and sharpness witnesses -/

section Witnesses

private lemma injective_twoNodes : Function.Injective (![(0 : ℂ), 1]) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` simultaneously exercising nodal interpolation,
barycentric evaluation off the nodes, nonzero top divided difference, and extraction via
`iteratedDeriv`. -/
theorem exists_moduleInterpolate_barycentric_witness :
    ∃ (v : Fin 2 → ℂ) (f : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∧
      moduleInterpolate Finset.univ v f (v 0) = f 0 ∧
      moduleInterpolate Finset.univ v f (v 1) = f 1 ∧
      moduleInterpolate Finset.univ v f (2 : ℂ) ≠ 0 ∧
      moduleDividedDiff Finset.univ v f ≠ 0 ∧
      iteratedDeriv 1 (moduleInterpolate Finset.univ v f) (0 : ℂ) =
        moduleDividedDiff Finset.univ v f := by
  let v : Fin 2 → ℂ := ![0, 1]
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let f : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e₀, e₁]
  have hvs : Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := injective_twoNodes.injOn
  have hlin : moduleInterpolate Finset.univ v f (2 : ℂ) = (-1 : ℂ) • e₀ + (2 : ℂ) • e₁ := by
    have hpoly : f = fun i ↦
        (1 - Polynomial.X : ℂ[X]).eval (v i) • e₀ + (Polynomial.X : ℂ[X]).eval (v i) • e₁ := by
      ext i k; fin_cases i <;> simp [v, f]
    rw [hpoly, moduleInterpolate_add,
      moduleInterpolate_polynomial_smul hvs (Or.inr (by compute_degree!)) e₀ 2,
      moduleInterpolate_polynomial_smul hvs (Or.inr (by compute_degree!)) e₁ 2]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]; norm_num
  have hne2 : moduleInterpolate Finset.univ v f (2 : ℂ) ≠ 0 := by
    rw [hlin]; intro h0
    have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) h0; simp [e₀, e₁] at hc
  have hdd : moduleDividedDiff Finset.univ v f = e₁ - e₀ := by
    rw [moduleDividedDiff_apply, Fin.sum_univ_two]
    have hd0 : (Lagrange.nodal Finset.univ v).derivative.eval (v 0) = -1 := by
      rw [Lagrange.eval_derivative_nodal_eq_prod (Finset.mem_univ 0),
        show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]
      simp [v]
    have hd1 : (Lagrange.nodal Finset.univ v).derivative.eval (v 1) = 1 := by
      rw [Lagrange.eval_derivative_nodal_eq_prod (Finset.mem_univ 1),
        show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]
      simp [v]
    rw [hd0, hd1, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, neg_one_smul, one_smul,
      sub_eq_neg_add]
  have hdd_ne : moduleDividedDiff Finset.univ v f ≠ 0 := by
    rw [hdd]; intro h0
    have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) h0; simp [e₀, e₁] at hc
  exact ⟨v, f, hvs,
    moduleInterpolate_apply_node hvs (Finset.mem_univ 0) f,
    moduleInterpolate_apply_node hvs (Finset.mem_univ 1) f,
    hne2, hdd_ne,
    by simpa using iteratedDeriv_card_sub_one_moduleInterpolate hvs Finset.univ_nonempty f 0⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` satisfying all hypotheses of the simple-pole
Cauchy-kernel identities with nonzero divided difference and nonzero interpolation remainder. -/
theorem exists_moduleInterpolate_cauchy_kernel_witness :
    ∃ (v : Fin 2 → ℂ) (p : ℂ) (Q : ℂ[X]) (m : EuclideanSpace ℂ (Fin 2)) (x : ℂ),
      Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), p ≠ v i) ∧
      Q.natDegree < Fintype.card (Fin 2) ∧
      p ≠ x ∧
      moduleDividedDiff Finset.univ v (fun i ↦ (Q.eval (v i) / (p - v i)) • m) ≠ 0 ∧
      (Q.eval x / (p - x)) • m -
        moduleInterpolate Finset.univ v (fun i ↦ (Q.eval (v i) / (p - v i)) • m) x ≠ 0 := by
  let v : Fin 2 → ℂ := ![0, 1]
  let m : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hvs : Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := injective_twoNodes.injOn
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (2 : ℂ) ≠ v i := fun i _ ↦ by
    fin_cases i <;> norm_num [v]
  have hQ : (Polynomial.X : ℂ[X]).natDegree < (Finset.univ : Finset (Fin 2)).card := by simp
  have hpx : (2 : ℂ) ≠ (-1 : ℂ) := by norm_num
  have hnod2 : (Lagrange.nodal Finset.univ v).eval (2 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Fin.prod_univ_two]; simp [v]; norm_num
  have hnod_neg1 : (Lagrange.nodal Finset.univ v).eval (-1 : ℂ) = 2 := by
    rw [Lagrange.eval_nodal, Fin.prod_univ_two]; simp [v]; norm_num
  refine ⟨v, 2, Polynomial.X, m, -1, hvs, hp, by simp, hpx, ?_, ?_⟩
  · rw [moduleDividedDiff_eval_div_sub_smul hvs hp (Or.inr hQ) m, hnod2,
      Polynomial.eval_X, div_self (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    intro h0; have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0; simp [m] at hc
  · rw [eval_div_sub_smul_sub_moduleInterpolate hvs hp (Or.inr hQ) m hpx, hnod2,
      hnod_neg1, Polynomial.eval_X]
    intro h0
    have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0
    simp [m] at hc; norm_num at hc

/-- Sharpness witness for exact polynomial reproduction: at degree `s.card`, the interpolation
error on `EuclideanSpace ℂ (Fin 2)` is nonzero off the nodes. -/
theorem exists_moduleInterpError_ne_zero_witness :
    ∃ (v : Fin 2 → ℂ) (P : ℂ[X]) (m : EuclideanSpace ℂ (Fin 2)) (x : ℂ),
      Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∧
      P.natDegree = Fintype.card (Fin 2) ∧
      moduleInterpError Finset.univ v (fun μ ↦ P.eval μ • m) x ≠ 0 := by
  let v : Fin 2 → ℂ := ![0, 1]
  let m : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hvs : Set.InjOn v ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := injective_twoNodes.injOn
  refine ⟨v, Polynomial.X ^ 2, m, 2, hvs, by simp, ?_⟩
  have herr := moduleInterpError_pow_card_smul (s := (Finset.univ : Finset (Fin 2))) hvs m (2 : ℂ)
  simp only [Finset.card_univ, Fintype.card_fin] at herr
  rw [show (fun μ : ℂ ↦ (Polynomial.X ^ 2 : ℂ[X]).eval μ • m) = fun μ ↦ (μ ^ 2) • m from by
      ext; simp,
    herr, Lagrange.eval_nodal, Fin.prod_univ_two]
  intro h0
  have hc := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0
  simp [v, m] at hc; norm_num at hc

end Witnesses

end Lagrange
