module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Laurent Polynomial Amoebas, Ronkin Regions, and Madani–Nisse Criticality

This module develops Archimedean logarithmic amoebas on the complex algebraic torus
$(\mathbb{C}^\times)^\iota$, Laurent polynomial torus zero loci and Ronkin dominance regions,
Madani–Nisse real rank-nullity criticality for complex linear subspaces, and the inclusion of
Ronkin dominance regions into open Archimedean tropical strata:

1. **Complex Algebraic Torus, Coordinatewise Logarithmic Map, and Torus Amoebas**:
   `Complex.algebraicTorus ι = {z : ι → ℂ | ∀ i, z i ≠ 0}`, `Complex.torusLog z i =
   Real.log ‖z i‖` (satisfying guarded multiplicativity `torusLog (a * z) = torusLog a + torusLog z`
   on `algebraicTorus ι` and surjectivity onto `ι → ℝ`), and `Complex.amoeba V =
   torusLog '' (V ∩ algebraicTorus ι)` with torus translation covariance `Complex.amoeba_mul_left`.
2. **Laurent Torus Evaluation, Torus Subvarieties, and Ronkin Dominance Regions**:
   On `AddMonoidAlgebra ℂ (ι →₀ ℤ)`, `AddMonoidAlgebra.laurentEval f z` evaluates Laurent
   polynomials on $(\mathbb{C}^\times)^\iota$, cutting out `AddMonoidAlgebra.torusZeroLocus S`.
   For each exponent $\nu \in \iota \to_0 \mathbb{Z}$, `AddMonoidAlgebra.ronkinRegion f ν` is
   disjoint from `amoeba (torusZeroLocus {f})` (`disjoint_ronkinRegion_amoeba_torusZeroLocus`)
   and pairwise disjoint across distinct exponents (`disjoint_ronkinRegion_of_ne`).
3. **Logarithmically Critical Subspaces and the Madani–Nisse Dimension Criterion**:
   `Complex.coordReLinear ι` and its purely imaginary kernel `Complex.pureImagSubspace ι`
   ($(i \mathbb{R})^\iota$) define `Submodule.IsLogCritical W` (failure of surjectivity of the
   restricted real-part projection $W_{\mathbb{R}} \to \mathbb{R}^\iota$). Over `[Fintype ι]`,
   `Submodule.isLogCritical_iff_finrank` proves
   $W.\mathrm{IsLogCritical} \iff 2 \dim_{\mathbb{C}} W + 1 \le |\iota| +
   \dim_{\mathbb{R}}(W \cap (i \mathbb{R})^\iota)$.
4. **Archimedean Tropicalization, Open Strata, and Concrete Witnesses**:
   For `f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)`, `AddMonoidAlgebra.archTropPoly f` has support
   $\iota_{\mathbb{R}}(\mathrm{supp}(f))$ and coefficients $\log \|c_\alpha\|$, satisfying
   `f.ronkinRegion ν ⊆ f.archTropPoly.openStratum {intVecToReal (fun i ↦ ν i)}` and disjointness
   from `f.archTropPoly.hypersurface`, complemented by critical/non-critical complex lines in
   $\mathbb{C}^2$ and Ronkin dominance witnesses for $1 + Z_0 + Z_1$.

## Main declarations

* `Complex.algebraicTorus`, `Complex.torusLog`, `Complex.torusLog_mul`, `Complex.amoeba`,
  `Complex.amoeba_mul_left`
* `AddMonoidAlgebra.laurentEval`, `AddMonoidAlgebra.torusZeroLocus`,
  `AddMonoidAlgebra.ronkinRegion`,
  `AddMonoidAlgebra.disjoint_ronkinRegion_amoeba_torusZeroLocus`,
  `AddMonoidAlgebra.disjoint_ronkinRegion_of_ne`
* `Complex.coordReLinear`, `Complex.pureImagSubspace`, `Submodule.IsLogCritical`,
  `Submodule.isLogCritical_iff_finrank`
* `AddMonoidAlgebra.archTropPoly`, `AddMonoidAlgebra.coeff_archTropPoly_of_mem_support`,
  `AddMonoidAlgebra.ronkinRegion_subset_openStratum_archTropPoly`,
  `AddMonoidAlgebra.disjoint_ronkinRegion_hypersurface_archTropPoly`
* `Submodule.exists_isLogCritical_fin_two`, `Submodule.exists_not_isLogCritical_fin_two`,
  `AddMonoidAlgebra.exists_ronkinRegion_nonempty_trinomial`

## References

* Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan, *A Tropical Geometric
  Approach To Exceptional Points*, arXiv:2301.13485 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### Complex algebraic torus, logarithmic map, and amoeba translation -/

namespace Complex

section TorusAndAmoeba

variable {ι : Type*}

/-- The *complex algebraic torus* $(\mathbb{C}^\times)^\iota = \{z : \iota \to \mathbb{C} \mid
\forall i,\, z_i \neq 0\}$. -/
def algebraicTorus (ι : Type*) : Set (ι → ℂ) :=
  {z | ∀ i, z i ≠ 0}

/-- Explicit set-builder formula for `Complex.algebraicTorus`. -/
theorem algebraicTorus_def (ι : Type*) :
    algebraicTorus ι = {z : ι → ℂ | ∀ i, z i ≠ 0} := rfl

/-- Membership in `Complex.algebraicTorus ι` holds iff every coordinate is nonzero. -/
@[simp, grind =] theorem mem_algebraicTorus_iff {z : ι → ℂ} :
    z ∈ algebraicTorus ι ↔ ∀ i, z i ≠ 0 := Iff.rfl

/-- The all-ones tuple `1 : ι → ℂ` belongs to `Complex.algebraicTorus ι`. -/
theorem one_mem_algebraicTorus : (1 : ι → ℂ) ∈ algebraicTorus ι := fun _ ↦ one_ne_zero

/-- `Complex.algebraicTorus ι` is closed under coordinatewise multiplication. -/
theorem mul_mem_algebraicTorus {a z : ι → ℂ} (ha : a ∈ algebraicTorus ι)
    (hz : z ∈ algebraicTorus ι) : a * z ∈ algebraicTorus ι :=
  fun i ↦ mul_ne_zero (ha i) (hz i)

/-- Left multiplication by `a ∈ algebraicTorus ι` reflects membership in `algebraicTorus ι`. -/
theorem mem_algebraicTorus_mul_left_iff {a z : ι → ℂ} (ha : a ∈ algebraicTorus ι) :
    a * z ∈ algebraicTorus ι ↔ z ∈ algebraicTorus ι :=
  ⟨fun haz i ↦ right_ne_zero_of_mul (haz i), mul_mem_algebraicTorus ha⟩

/-- `Complex.algebraicTorus ι` is closed under coordinatewise inversion. -/
theorem inv_mem_algebraicTorus {z : ι → ℂ} (hz : z ∈ algebraicTorus ι) :
    z⁻¹ ∈ algebraicTorus ι := fun i ↦ inv_ne_zero (hz i)

/-- Coordinatewise logarithmic map $\mathrm{Log} : (\iota \to \mathbb{C}) \to$
$(\iota \to \mathbb{R})$
sending $z \mapsto (\log \|z_i\|)_{i \in \iota}$. -/
noncomputable def torusLog (z : ι → ℂ) : ι → ℝ :=
  fun i ↦ Real.log ‖z i‖

/-- Explicit defining formula for `Complex.torusLog`. -/
theorem torusLog_def (z : ι → ℂ) : torusLog z = fun i ↦ Real.log ‖z i‖ := rfl

/-- Coordinatewise evaluation formula for `Complex.torusLog`. -/
@[simp, grind =] theorem torusLog_apply (z : ι → ℂ) (i : ι) :
    torusLog z i = Real.log ‖z i‖ := rfl

/-- The logarithmic map `Complex.torusLog` sends `1 : ι → ℂ` to `0`. -/
@[simp] theorem torusLog_one : torusLog (1 : ι → ℂ) = 0 := by ext i; simp

/-- Torus-guarded multiplicativity: for $a, z \in (\mathbb{C}^\times)^\iota$,
`torusLog (a * z) = torusLog a + torusLog z`. -/
theorem torusLog_mul {a z : ι → ℂ} (ha : a ∈ algebraicTorus ι) (hz : z ∈ algebraicTorus ι) :
    torusLog (a * z) = torusLog a + torusLog z := by
  ext i
  simp only [torusLog_apply, Pi.mul_apply, Pi.add_apply, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.mpr (ha i)) (norm_ne_zero_iff.mpr (hz i))

/-- Coordinatewise inversion negates `Complex.torusLog`. -/
@[simp] theorem torusLog_inv (z : ι → ℂ) : torusLog z⁻¹ = -torusLog z := by
  ext i; simp [Real.log_inv]

/-- Exponential section `(fun i ↦ (Real.exp (x i) : ℂ))` witnesses surjectivity of `torusLog` from
`algebraicTorus ι` onto `ι → ℝ`. -/
theorem exists_mem_algebraicTorus_torusLog_eq (x : ι → ℝ) :
    ∃ z ∈ algebraicTorus ι, torusLog z = x := by
  refine ⟨fun i ↦ (Real.exp (x i) : ℂ), fun i ↦ ?_, ?_⟩
  · exact ofReal_ne_zero.mpr (Real.exp_ne_zero (x i))
  · ext i
    simp

/-- The *amoeba* $\mathscr{A}(V) = \mathrm{Log}(V \cap (\mathbb{C}^\times)^\iota) \subseteq
\mathbb{R}^\iota$ of a subset $V \subseteq \mathbb{C}^\iota$. -/
noncomputable def amoeba (V : Set (ι → ℂ)) : Set (ι → ℝ) :=
  torusLog '' (V ∩ algebraicTorus ι)

/-- Explicit defining formula for `Complex.amoeba`. -/
theorem amoeba_def (V : Set (ι → ℂ)) :
    amoeba V = torusLog '' (V ∩ algebraicTorus ι) := rfl

/-- Membership characterization for `Complex.amoeba`. -/
theorem mem_amoeba_iff {V : Set (ι → ℂ)} {x : ι → ℝ} :
    x ∈ amoeba V ↔ ∃ z ∈ V, z ∈ algebraicTorus ι ∧ torusLog z = x := by
  simp only [amoeba, Set.mem_image, Set.mem_inter_iff, and_assoc]

/-- The amoeba of the empty set is empty. -/
@[simp] theorem amoeba_empty : amoeba (∅ : Set (ι → ℂ)) = ∅ := by simp [amoeba]

/-- Monotonicity of `Complex.amoeba` under set inclusion. -/
theorem amoeba_mono {U V : Set (ι → ℂ)} (h : U ⊆ V) : amoeba U ⊆ amoeba V :=
  Set.image_mono (Set.inter_subset_inter_left _ h)

/-- `Complex.amoeba` distributes over binary unions. -/
theorem amoeba_union (U V : Set (ι → ℂ)) : amoeba (U ∪ V) = amoeba U ∪ amoeba V := by
  rw [amoeba, amoeba, amoeba, Set.union_inter_distrib_right, Set.image_union]

/-- The amoeba of the full torus `algebraicTorus ι` is `Set.univ`. -/
@[simp] theorem amoeba_algebraicTorus : amoeba (algebraicTorus ι) = Set.univ := by
  ext x
  simp only [mem_amoeba_iff, Set.mem_univ, iff_true]
  obtain ⟨z, hz, hlog⟩ := exists_mem_algebraicTorus_torusLog_eq x
  exact ⟨z, hz, hz, hlog⟩

/-- **Torus Translation Covariance**: for every $a \in (\mathbb{C}^\times)^\iota$ and
$V \subseteq \mathbb{C}^\iota$, $\mathscr{A}(a \cdot V) = \mathrm{Log}(a) + \mathscr{A}(V)$. -/
theorem amoeba_mul_left {a : ι → ℂ} (ha : a ∈ algebraicTorus ι) (V : Set (ι → ℂ)) :
    amoeba ((a * ·) '' V) = (torusLog a + ·) '' amoeba V := by
  ext x
  simp only [mem_amoeba_iff, Set.mem_image]
  constructor
  · rintro ⟨w, ⟨z, hzV, rfl⟩, haz, rfl⟩
    have hzT : z ∈ algebraicTorus ι := (mem_algebraicTorus_mul_left_iff ha).mp haz
    exact ⟨torusLog z, ⟨z, hzV, hzT, rfl⟩, (torusLog_mul ha hzT).symm⟩
  · rintro ⟨y, ⟨z, hzV, hzT, rfl⟩, rfl⟩
    exact ⟨a * z, ⟨z, hzV, rfl⟩, mul_mem_algebraicTorus ha hzT, torusLog_mul ha hzT⟩

/-- Pointwise-set formulation of `Complex.amoeba_mul_left`:
`amoeba ({a} * V) = {torusLog a} + amoeba V` for `a ∈ algebraicTorus ι`. -/
theorem amoeba_singleton_mul {a : ι → ℂ} (ha : a ∈ algebraicTorus ι) (V : Set (ι → ℂ)) :
    amoeba ({a} * V) = {torusLog a} + amoeba V := by
  simpa [Set.singleton_mul, Set.singleton_add] using amoeba_mul_left ha V

end TorusAndAmoeba

/-! ### Coordinatewise real-part projection and purely imaginary subspace -/

section RealPartProjection

/-- Coordinatewise real-part $\mathbb{R}$-linear map
$\mathrm{Re} : \mathbb{C}^\iota \to_{\mathbb{R}}
\mathbb{R}^\iota$ sending $z \mapsto (\mathrm{Re}(z_i))_{i \in \iota}$. -/
noncomputable def coordReLinear (ι : Type*) : (ι → ℂ) →ₗ[ℝ] (ι → ℝ) where
  toFun z i := (z i).re
  map_add' z w := by ext i; simp
  map_smul' c z := by ext i; simp

/-- Coordinatewise evaluation formula for `Complex.coordReLinear`. -/
@[simp, grind =] theorem coordReLinear_apply {ι : Type*} (z : ι → ℂ) (i : ι) :
    coordReLinear ι z i = (z i).re := rfl

/-- The purely imaginary $\mathbb{R}$-subspace $(i \mathbb{R})^\iota = \ker(\mathrm{Re}) \le
\mathbb{C}^\iota$ consisting of tuples with vanishing real part in every coordinate. -/
noncomputable def pureImagSubspace (ι : Type*) : Submodule ℝ (ι → ℂ) :=
  LinearMap.ker (coordReLinear ι)

/-- Explicit kernel definition of `Complex.pureImagSubspace`. -/
theorem pureImagSubspace_def (ι : Type*) :
    pureImagSubspace ι = LinearMap.ker (coordReLinear ι) := rfl

/-- Membership in `Complex.pureImagSubspace ι` holds iff every coordinate has zero real part. -/
@[simp, grind =] theorem mem_pureImagSubspace_iff {ι : Type*} {z : ι → ℂ} :
    z ∈ pureImagSubspace ι ↔ ∀ i, (z i).re = 0 := by
  simp [pureImagSubspace, funext_iff]

end RealPartProjection

end Complex

/-! ### Logarithmically critical subspaces and Madani–Nisse criticality -/

namespace Submodule

section LogCritical

/-- A complex linear subspace $W \le \mathbb{C}^\iota$ is *logarithmically critical*
(`Submodule.IsLogCritical`) if the restricted real-part map $\mathrm{Re}|_{W_{\mathbb{R}}} :
W_{\mathbb{R}} \to \mathbb{R}^\iota$ is not surjective. -/
def IsLogCritical {ι : Type*} (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ¬ Function.Surjective ((Complex.coordReLinear ι).comp (W.restrictScalars ℝ).subtype)

/-- Explicit defining formula for `Submodule.IsLogCritical`. -/
theorem isLogCritical_def {ι : Type*} (W : Submodule ℂ (ι → ℂ)) :
    W.IsLogCritical =
      ¬ Function.Surjective ((Complex.coordReLinear ι).comp (W.restrictScalars ℝ).subtype) := rfl

/-- Equivalence unfolding `Submodule.IsLogCritical`. -/
@[simp, grind =] theorem isLogCritical_iff {ι : Type*} {W : Submodule ℂ (ι → ℂ)} :
    W.IsLogCritical ↔
      ¬ Function.Surjective ((Complex.coordReLinear ι).comp (W.restrictScalars ℝ).subtype) :=
  Iff.rfl

/-- Elementwise characterization of `Submodule.IsLogCritical`. -/
theorem isLogCritical_iff_exists_not_mem {ι : Type*} {W : Submodule ℂ (ι → ℂ)} :
    W.IsLogCritical ↔ ∃ x : ι → ℝ, ∀ w ∈ W, Complex.coordReLinear ι w ≠ x := by
  rw [isLogCritical_iff, Function.Surjective]
  push Not
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun w hw ↦ hx ⟨w, hw⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, fun w ↦ hx w.val w.property⟩⟩

/-- **Madani–Nisse Criticality Criterion**: when $\iota$ is finite, a complex subspace
$W \le \mathbb{C}^\iota$ is logarithmically critical if and only if
$2 \dim_{\mathbb{C}} W + 1 \le |\iota| +
\dim_{\mathbb{R}}(W_{\mathbb{R}} \cap (i \mathbb{R})^\iota)$. -/
theorem isLogCritical_iff_finrank {ι : Type*} [Fintype ι] (W : Submodule ℂ (ι → ℂ)) :
    W.IsLogCritical ↔
      2 * Module.finrank ℂ W + 1 ≤
        Fintype.card ι +
          Module.finrank ℝ (↥(W.restrictScalars ℝ ⊓ Complex.pureImagSubspace ι)) := by
  let L : (W.restrictScalars ℝ) →ₗ[ℝ] (ι → ℝ) :=
    (Complex.coordReLinear ι).comp (W.restrictScalars ℝ).subtype
  let I : Submodule ℝ (ι → ℂ) := W.restrictScalars ℝ ⊓ Complex.pureImagSubspace ι
  let restrictEquiv : (W.restrictScalars ℝ) ≃ₗ[ℝ] W :=
    { toFun := fun w ↦ ⟨w.val, w.property⟩
      invFun := fun w ↦ ⟨w.val, w.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdim_W : Module.finrank ℝ (W.restrictScalars ℝ) = 2 * Module.finrank ℂ W := by
    rw [restrictEquiv.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ W,
      Complex.finrank_real_complex]
  let kerEquiv : LinearMap.ker L ≃ₗ[ℝ] I :=
    { toFun := fun u ↦ ⟨u.val.val, ⟨u.val.property, u.property⟩⟩
      invFun := fun v ↦ ⟨⟨v.val, v.property.1⟩, v.property.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hker : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ I :=
    kerEquiv.finrank_eq
  have hrn : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) =
      2 * Module.finrank ℂ W :=
    (LinearMap.finrank_range_add_finrank_ker L).trans hdim_W
  have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card ι := by
    simpa [Module.finrank_pi (R := ℝ)] using Submodule.finrank_le (LinearMap.range L)
  have hsurj_iff : Function.Surjective L ↔
      Module.finrank ℝ (LinearMap.range L) = Fintype.card ι := by
    rw [← LinearMap.range_eq_top]
    refine ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_pi],
      fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_pi])⟩
  rw [isLogCritical_iff]
  change ¬ Function.Surjective L ↔ 2 * Module.finrank ℂ W + 1 ≤ Fintype.card ι + Module.finrank ℝ I
  rw [hker] at hrn
  rw [hsurj_iff]
  omega

end LogCritical

end Submodule

/-! ### Laurent polynomial evaluation, Ronkin dominance regions, and Archimedean strata -/

namespace AddMonoidAlgebra

section LaurentAndRonkin

variable {ι : Type*}

/-- Evaluates a complex Laurent polynomial $f \in \mathbb{C}[\mathbb{Z}^{(\iota)}]$ at
$z : \iota \to \mathbb{C}$ via $f(z) = \sum_\alpha c_\alpha \prod_i z_i^{\alpha_i}$. -/
noncomputable def laurentEval (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (z : ι → ℂ) : ℂ :=
  f.coeff.sum (fun α c ↦ c * α.prod (fun i m ↦ (z i) ^ m))

/-- Explicit defining formula for `AddMonoidAlgebra.laurentEval`. -/
theorem laurentEval_def (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (z : ι → ℂ) :
    f.laurentEval z = f.coeff.sum (fun α c ↦ c * α.prod (fun i m ↦ (z i) ^ m)) := rfl

/-- Support-sum expansion of `AddMonoidAlgebra.laurentEval`. -/
theorem laurentEval_eq_sum_support (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (z : ι → ℂ) :
    f.laurentEval z = ∑ α ∈ f.coeff.support, f.coeff α * α.prod (fun i m ↦ (z i) ^ m) := rfl

/-- Evaluating the zero Laurent polynomial yields `0`. -/
@[simp, grind =] theorem laurentEval_zero (z : ι → ℂ) :
    laurentEval (0 : AddMonoidAlgebra ℂ (ι →₀ ℤ)) z = 0 := by
  simp [laurentEval]

/-- Evaluating a single Laurent monomial `single α c` at `z` yields `c * ∏ i, (z i) ^ (α i)`. -/
@[simp, grind =] theorem laurentEval_single (α : ι →₀ ℤ) (c : ℂ) (z : ι → ℂ) :
    laurentEval (single α c) z = c * α.prod (fun i m ↦ (z i) ^ m) := by
  rw [laurentEval, coeff_single, Finsupp.sum_single_index (by simp)]

/-- Additivity of `AddMonoidAlgebra.laurentEval` in the Laurent polynomial argument. -/
theorem laurentEval_add (f g : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (z : ι → ℂ) :
    (f + g).laurentEval z = f.laurentEval z + g.laurentEval z := by
  rw [laurentEval, laurentEval, laurentEval, coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Torus zero locus $V(S) = \{z \in (\mathbb{C}^\times)^\iota \mid \forall f \in S,\, f(z) = 0\}$
cut out by a family $S \subseteq \mathbb{C}[\mathbb{Z}^{(\iota)}]$. -/
def torusZeroLocus (S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) : Set (ι → ℂ) :=
  {z ∈ Complex.algebraicTorus ι | ∀ f ∈ S, f.laurentEval z = 0}

/-- Explicit set-builder formula for `AddMonoidAlgebra.torusZeroLocus`. -/
theorem torusZeroLocus_def (S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) :
    torusZeroLocus S = {z ∈ Complex.algebraicTorus ι | ∀ f ∈ S, f.laurentEval z = 0} := rfl

/-- Membership in `AddMonoidAlgebra.torusZeroLocus S` holds iff `z ∈ Complex.algebraicTorus ι`
and every `f ∈ S` vanishes at `z`. -/
@[simp, grind =] theorem mem_torusZeroLocus_iff {S : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))}
    {z : ι → ℂ} :
    z ∈ torusZeroLocus S ↔ z ∈ Complex.algebraicTorus ι ∧ ∀ f ∈ S, f.laurentEval z = 0 := Iff.rfl

/-- The torus zero locus of the empty set is the full complex algebraic torus. -/
@[simp] theorem torusZeroLocus_empty :
    torusZeroLocus (∅ : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) = Complex.algebraicTorus ι := by
  ext z; simp

/-- Antitonicity of `AddMonoidAlgebra.torusZeroLocus` in the defining polynomial set. -/
theorem torusZeroLocus_anti {S T : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))} (h : S ⊆ T) :
    torusZeroLocus T ⊆ torusZeroLocus S :=
  fun _ ⟨hzT, hzero⟩ ↦ ⟨hzT, fun f hf ↦ hzero f (h hf)⟩

/-- `AddMonoidAlgebra.torusZeroLocus` sends binary unions to intersections. -/
theorem torusZeroLocus_union (S T : Set (AddMonoidAlgebra ℂ (ι →₀ ℤ))) :
    torusZeroLocus (S ∪ T) = torusZeroLocus S ∩ torusZeroLocus T := by
  ext z
  simp only [mem_torusZeroLocus_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨⟨hz, fun f hf ↦ h f (Or.inl hf)⟩, ⟨hz, fun f hf ↦ h f (Or.inr hf)⟩⟩,
    fun ⟨⟨hz, hS⟩, _, hT⟩ ↦ ⟨hz, fun f hf ↦ hf.elim (hS f) (hT f)⟩⟩

/-- Pairing $\langle \alpha, x \rangle = \sum_{i \in \mathrm{supp}(\alpha)} \alpha_i x_i$ of a
finitely supported integer exponent $\alpha : \iota \to_0 \mathbb{Z}$ with
$x : \iota \to \mathbb{R}$. -/
def expPairing (α : ι →₀ ℤ) (x : ι → ℝ) : ℝ :=
  α.sum (fun i m ↦ (m : ℝ) * x i)

/-- Defining formula for `AddMonoidAlgebra.expPairing`. -/
@[simp, grind =] theorem expPairing_def (α : ι →₀ ℤ) (x : ι → ℝ) :
    expPairing α x = α.sum (fun i m ↦ (m : ℝ) * x i) := rfl

/-- The *Ronkin dominance region*
$E_\nu(f) = \{x \in \mathbb{R}^\iota \mid \sum_{\alpha \in \mathrm{supp}(f) \setminus \{\nu\}}
\|c_\alpha\| \exp\langle \alpha, x \rangle < \|c_\nu\| \exp\langle \nu, x \rangle\}$. -/
noncomputable def ronkinRegion (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (ν : ι →₀ ℤ) : Set (ι → ℝ) := by
  classical
  exact {x : ι → ℝ |
    ∑ α ∈ f.coeff.support.erase ν,
      ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i)) <
      ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * x i))}

/-- Explicit defining formula for `AddMonoidAlgebra.ronkinRegion`. -/
theorem ronkinRegion_def [DecidableEq (ι →₀ ℤ)] (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (ν : ι →₀ ℤ) :
    f.ronkinRegion ν =
      {x : ι → ℝ |
        ∑ α ∈ f.coeff.support.erase ν,
          ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i)) <
          ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * x i))} := by
  ext x
  dsimp only [ronkinRegion]
  convert Iff.rfl

/-- Membership characterization for the Ronkin dominance region `f.ronkinRegion ν`. -/
theorem mem_ronkinRegion_iff [DecidableEq (ι →₀ ℤ)] {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)}
    {ν : ι →₀ ℤ} {x : ι → ℝ} :
    x ∈ f.ronkinRegion ν ↔
      ∑ α ∈ f.coeff.support.erase ν,
        ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i)) <
        ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * x i)) := by
  rw [ronkinRegion_def]; rfl

/-- Whenever $\nu \notin \mathrm{supp}(f)$, `f.ronkinRegion ν = ∅`. -/
theorem ronkinRegion_of_notMem_support {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {ν : ι →₀ ℤ}
    (hν : ν ∉ f.coeff.support) : f.ronkinRegion ν = ∅ := by
  classical
  ext x
  simp only [mem_ronkinRegion_iff, Finsupp.notMem_support_iff.mp hν, norm_zero, zero_mul,
    Set.mem_empty_iff_false, iff_false, not_lt]
  exact Finset.sum_nonneg fun α _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- Nonemptiness of `f.ronkinRegion ν` implies `ν ∈ f.coeff.support`. -/
theorem mem_support_of_mem_ronkinRegion {f : AddMonoidAlgebra ℂ (ι →₀ ℤ)} {ν : ι →₀ ℤ}
    {x : ι → ℝ} (hx : x ∈ f.ronkinRegion ν) : ν ∈ f.coeff.support := by
  by_contra hnot
  rw [ronkinRegion_of_notMem_support hnot] at hx
  exact hx

private theorem norm_torus_monomial {z : ι → ℂ} (hz : z ∈ Complex.algebraicTorus ι)
    (α : ι →₀ ℤ) :
    ‖α.prod (fun i m ↦ (z i) ^ m)‖ =
      Real.exp (α.sum (fun i m ↦ (m : ℝ) * Complex.torusLog z i)) := by
  change ‖∏ i ∈ α.support, (z i) ^ (α i)‖ =
    Real.exp (∑ i ∈ α.support, (α i : ℝ) * Complex.torusLog z i)
  rw [norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i)
  rw [Complex.torusLog_apply, mul_comm, Real.exp_mul, Real.rpow_intCast, Real.exp_log hpos,
    norm_zpow]

/-- **Ronkin–Amoeba Disjointness**: for every Laurent polynomial $f$ and exponent $\nu$,
$E_\nu(f) \cap \mathscr{A}(V(\{f\})) = \emptyset$. -/
theorem disjoint_ronkinRegion_amoeba_torusZeroLocus
    (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) (ν : ι →₀ ℤ) :
    Disjoint (f.ronkinRegion ν) (Complex.amoeba (torusZeroLocus ({f} : Set _))) := by
  classical
  rw [Set.disjoint_left]
  intro x hxR hxA
  have hν : ν ∈ f.coeff.support := mem_support_of_mem_ronkinRegion hxR
  rcases Complex.mem_amoeba_iff.mp hxA with ⟨z, hz0, hzT, rfl⟩
  have hfz : f.laurentEval z = 0 := (mem_torusZeroLocus_iff.mp hz0).2 f (Set.mem_singleton f)
  rw [laurentEval_eq_sum_support, ← Finset.add_sum_erase _ _ hν, add_eq_zero_iff_eq_neg] at hfz
  have hnorm_eq :
      ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * Complex.torusLog z i)) ≤
        ∑ α ∈ f.coeff.support.erase ν,
          ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * Complex.torusLog z i)) := by
    calc
      ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * Complex.torusLog z i))
          = ‖f.coeff ν * ν.prod (fun i m ↦ (z i) ^ m)‖ := by
            rw [norm_mul, norm_torus_monomial hzT]
      _ = ‖∑ α ∈ f.coeff.support.erase ν, f.coeff α * α.prod (fun i m ↦ (z i) ^ m)‖ := by
            rw [hfz, norm_neg]
      _ ≤ ∑ α ∈ f.coeff.support.erase ν, ‖f.coeff α * α.prod (fun i m ↦ (z i) ^ m)‖ :=
            norm_sum_le _ _
      _ = ∑ α ∈ f.coeff.support.erase ν,
            ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * Complex.torusLog z i)) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [norm_mul, norm_torus_monomial hzT]
  exact (not_lt_of_ge hnorm_eq) (mem_ronkinRegion_iff.mp hxR)

/-- **Pairwise Disjointness of Ronkin Regions**: whenever $\nu_1 \neq \nu_2$,
$E_{\nu_1}(f) \cap E_{\nu_2}(f) = \emptyset$. -/
theorem disjoint_ronkinRegion_of_ne (f : AddMonoidAlgebra ℂ (ι →₀ ℤ)) {ν₁ ν₂ : ι →₀ ℤ}
    (hν : ν₁ ≠ ν₂) : Disjoint (f.ronkinRegion ν₁) (f.ronkinRegion ν₂) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hmem₁ : ν₁ ∈ f.coeff.support := mem_support_of_mem_ronkinRegion hx₁
  have hmem₂ : ν₂ ∈ f.coeff.support := mem_support_of_mem_ronkinRegion hx₂
  let term : (ι →₀ ℤ) → ℝ :=
    fun α ↦ ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i))
  have hterm_nn : ∀ α ∈ f.coeff.support.erase ν₁, 0 ≤ term α :=
    fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hterm_nn₂ : ∀ α ∈ f.coeff.support.erase ν₂, 0 ≤ term α :=
    fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hle₁ : term ν₂ ≤ ∑ α ∈ f.coeff.support.erase ν₁, term α :=
    Finset.single_le_sum hterm_nn (Finset.mem_erase.mpr ⟨hν.symm, hmem₂⟩)
  have hle₂ : term ν₁ ≤ ∑ α ∈ f.coeff.support.erase ν₂, term α :=
    Finset.single_le_sum hterm_nn₂ (Finset.mem_erase.mpr ⟨hν, hmem₁⟩)
  linarith [mem_ronkinRegion_iff.mp hx₁, mem_ronkinRegion_iff.mp hx₂]

end LaurentAndRonkin

/-! ### Archimedean tropicalization and open tropical stratum inclusion -/

section ArchimedeanTropicalization

variable {n : ℕ}

/-- Injectivity of the exponent cast `(α : Fin n →₀ ℤ) ↦ intVecToReal (fun i ↦ α i)`. -/
theorem finsuppIntVecToReal_injective :
    Function.Injective (fun α : Fin n →₀ ℤ ↦ intVecToReal (fun i ↦ α i)) := by
  intro α β h
  have hfun := intVecToReal_injective h
  ext i
  exact congrFun hfun i

/-- *Archimedean tropicalization* $\mathrm{Trop}_{\mathrm{arch}}(f)$ of a Laurent polynomial
`f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)`, with support $\iota_{\mathbb{R}}(\mathrm{supp}(f))$ and
coefficient $\log \|c_\alpha\|$ at $\iota_{\mathbb{R}}(\alpha)$ for
$\alpha \in \mathrm{supp}(f)$. -/
noncomputable def archTropPoly (f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)) : TropicalPolynomial n where
  support := by
    classical
    exact f.coeff.support.image (fun α ↦ intVecToReal (fun i ↦ α i))
  coeff w := by
    classical
    exact if h : ∃ α ∈ f.coeff.support, intVecToReal (fun i ↦ α i) = w then
      Real.log ‖f.coeff h.choose‖
    else 0

/-- Membership in `f.archTropPoly.support` holds iff `w` is the real cast of an exponent in
`f.coeff.support`. -/
@[simp, grind =] theorem mem_support_archTropPoly_iff {f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)}
    {w : Fin n → ℝ} :
    w ∈ f.archTropPoly.support ↔ ∃ α ∈ f.coeff.support, intVecToReal (fun i ↦ α i) = w := by
  classical simp [archTropPoly]

/-- Membership of `intVecToReal (fun i ↦ α i)` in `f.archTropPoly.support`. -/
theorem intVecToReal_mem_support_archTropPoly_iff {f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)}
    {α : Fin n →₀ ℤ} :
    intVecToReal (fun i ↦ α i) ∈ f.archTropPoly.support ↔ α ∈ f.coeff.support := by
  rw [mem_support_archTropPoly_iff]
  exact ⟨fun ⟨β, hβ, heq⟩ ↦ finsuppIntVecToReal_injective heq ▸ hβ,
    fun hα ↦ ⟨α, hα, rfl⟩⟩

/-- On `α ∈ f.coeff.support`, `f.archTropPoly.coeff (intVecToReal α)` equals `Real.log ‖f.coeff α‖`
(with `f.coeff α ≠ 0`). -/
@[simp, grind =] theorem coeff_archTropPoly_of_mem_support {f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)}
    {α : Fin n →₀ ℤ} (hα : α ∈ f.coeff.support) :
    f.archTropPoly.coeff (intVecToReal (fun i ↦ α i)) = Real.log ‖f.coeff α‖ := by
  have hex : ∃ β ∈ f.coeff.support, intVecToReal (fun i ↦ β i) = intVecToReal (fun i ↦ α i) :=
    ⟨α, hα, rfl⟩
  classical
  change (if h : ∃ β ∈ f.coeff.support, intVecToReal (fun i ↦ β i) = intVecToReal (fun i ↦ α i)
    then Real.log ‖f.coeff h.choose‖ else 0) = Real.log ‖f.coeff α‖
  rw [dite_eq_left hex]
  have hchoose : hex.choose = α := finsuppIntVecToReal_injective hex.choose_spec.2
  rw [hchoose]

private theorem finsupp_sum_eq_dotProduct (α : Fin n →₀ ℤ) (x : Fin n → ℝ) :
    α.sum (fun i m ↦ (m : ℝ) * x i) = dotProduct x (intVecToReal (fun i ↦ α i)) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- **Archimedean Open-Stratum Inclusion**: for every Laurent polynomial
`f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ)` and exponent `ν : Fin n →₀ ℤ`,
`f.ronkinRegion ν ⊆ f.archTropPoly.openStratum {intVecToReal (fun i ↦ ν i)}`. -/
theorem ronkinRegion_subset_openStratum_archTropPoly (f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ))
    (ν : Fin n →₀ ℤ) :
    f.ronkinRegion ν ⊆ f.archTropPoly.openStratum {intVecToReal (fun i ↦ ν i)} := by
  classical
  intro x hx
  have hν : ν ∈ f.coeff.support := mem_support_of_mem_ronkinRegion hx
  have hstrict : ∀ {α : Fin n →₀ ℤ}, α ∈ f.coeff.support → α ≠ ν →
      f.archTropPoly.coeff (intVecToReal (fun i ↦ α i)) +
          dotProduct x (intVecToReal (fun i ↦ α i)) <
        f.archTropPoly.coeff (intVecToReal (fun i ↦ ν i)) +
          dotProduct x (intVecToReal (fun i ↦ ν i)) := by
    intro α hα hαν
    have hα_ne : f.coeff α ≠ 0 := Finsupp.mem_support_iff.mp hα
    have hν_ne : f.coeff ν ≠ 0 := Finsupp.mem_support_iff.mp hν
    have hpos_α : 0 < ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i)) :=
      mul_pos (norm_pos_iff.mpr hα_ne) (Real.exp_pos _)
    let term : (Fin n →₀ ℤ) → ℝ :=
      fun β ↦ ‖f.coeff β‖ * Real.exp (β.sum (fun i m ↦ (m : ℝ) * x i))
    have hterm_nn : ∀ β ∈ f.coeff.support.erase ν, 0 ≤ term β :=
      fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hle_sum : term α ≤ ∑ β ∈ f.coeff.support.erase ν, term β :=
      Finset.single_le_sum hterm_nn (Finset.mem_erase.mpr ⟨hαν, hα⟩)
    have hlt_exp :
        ‖f.coeff α‖ * Real.exp (α.sum (fun i m ↦ (m : ℝ) * x i)) <
          ‖f.coeff ν‖ * Real.exp (ν.sum (fun i m ↦ (m : ℝ) * x i)) :=
      hle_sum.trans_lt (mem_ronkinRegion_iff.mp hx)
    have hlog := Real.log_lt_log hpos_α hlt_exp
    rw [Real.log_mul (norm_ne_zero_iff.mpr hα_ne) (Real.exp_ne_zero _),
      Real.log_mul (norm_ne_zero_iff.mpr hν_ne) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp, finsupp_sum_eq_dotProduct, finsupp_sum_eq_dotProduct,
      ← coeff_archTropPoly_of_mem_support hα, ← coeff_archTropPoly_of_mem_support hν] at hlog
    exact hlog
  rw [TropicalPolynomial.mem_openStratum]
  ext w
  simp only [TropicalPolynomial.mem_activeMonomials, Finset.mem_singleton]
  constructor
  · rintro ⟨hw_supp, hmax⟩
    rcases mem_support_archTropPoly_iff.mp hw_supp with ⟨α, hα, rfl⟩
    by_contra hne_w
    have hαν : α ≠ ν := fun h ↦ hne_w (h ▸ rfl)
    have hle := hmax (intVecToReal (fun i ↦ ν i))
      (intVecToReal_mem_support_archTropPoly_iff.mpr hν)
    exact (not_lt_of_ge hle) (hstrict hα hαν)
  · rintro rfl
    refine ⟨intVecToReal_mem_support_archTropPoly_iff.mpr hν, fun w' hw' ↦ ?_⟩
    rcases mem_support_archTropPoly_iff.mp hw' with ⟨α, hα, rfl⟩
    by_cases hαν : α = ν
    · subst hαν; exact le_rfl
    · exact (hstrict hα hαν).le

/-- Every Ronkin dominance region `f.ronkinRegion ν` is disjoint from the Archimedean tropical
hypersurface `f.archTropPoly.hypersurface`. -/
theorem disjoint_ronkinRegion_hypersurface_archTropPoly (f : AddMonoidAlgebra ℂ (Fin n →₀ ℤ))
    (ν : Fin n →₀ ℤ) :
    Disjoint (f.ronkinRegion ν) f.archTropPoly.hypersurface := by
  rw [Set.disjoint_left]
  intro x hxR hxH
  have hact : f.archTropPoly.activeMonomials x = {intVecToReal (fun i ↦ ν i)} :=
    TropicalPolynomial.mem_openStratum.mp (ronkinRegion_subset_openStratum_archTropPoly f ν hxR)
  have hcard : 2 ≤ (f.archTropPoly.activeMonomials x).card :=
    TropicalPolynomial.mem_hypersurface_iff.mp hxH
  rw [hact, Finset.card_singleton] at hcard
  omega

end ArchimedeanTropicalization

end AddMonoidAlgebra

/-! ### Non-vacuity and non-tautology witnesses -/

namespace Submodule

section Witnesses

/-- Positive criticality witness in $\mathbb{C}^2$: the coordinate complex line
$W = \mathbb{C} \cdot (1, 0)$ satisfies `W.IsLogCritical`. -/
theorem exists_isLogCritical_fin_two :
    ∃ W : Submodule ℂ (Fin 2 → ℂ), Nontrivial W ∧ W.IsLogCritical := by
  let v : Fin 2 → ℂ := ![1, 0]
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let W : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ v
  have hnt : Nontrivial W :=
    ⟨⟨⟨v, Submodule.mem_span_singleton_self v⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  refine ⟨W, hnt, isLogCritical_iff_exists_not_mem.mpr ⟨![0, 1], fun w hw hre ↦ ?_⟩⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  have h1 := congrFun hre 1
  simp [v] at h1

/-- Negative criticality witness in $\mathbb{C}^2$: the complex line
$W = \mathbb{C} \cdot (1, i)$ is NOT logarithmically critical
(`Re((a - b i) • (1, i)) = (a, b)`). -/
theorem exists_not_isLogCritical_fin_two :
    ∃ W : Submodule ℂ (Fin 2 → ℂ), W ≠ ⊤ ∧ ¬ W.IsLogCritical := by
  let v : Fin 2 → ℂ := ![1, Complex.I]
  let W : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ v
  have hne_top : W ≠ ⊤ := by
    intro htop
    have hmem : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ W := htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc0 : c = 1 := by simpa [v] using congrFun hc 0
    have hc1 : c * Complex.I = 0 := by simpa [v] using congrFun hc 1
    rw [hc0, one_mul] at hc1
    exact Complex.I_ne_zero hc1
  refine ⟨W, hne_top, ?_⟩
  rw [isLogCritical_iff, not_not]
  intro x
  let c : ℂ := (x 0 : ℂ) - (x 1 : ℂ) * Complex.I
  refine ⟨⟨c • v, Submodule.smul_mem W c (Submodule.mem_span_singleton_self v)⟩, ?_⟩
  ext j
  fin_cases j <;> simp [c, v]

end Witnesses

end Submodule

namespace AddMonoidAlgebra

section Witnesses

/-- Concrete trinomial witness $1 + Z_0 + Z_1 \in \mathbb{C}[\mathbb{Z}^2]$ whose Ronkin dominance
region at $\nu = e_0$ is nonempty (`![2, 0] ∈ E_{e_0}(f)`) and proper
(`![0, 0] ∉ E_{e_0}(f)`). -/
theorem exists_ronkinRegion_nonempty_trinomial :
    ∃ (f : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ)) (ν : Fin 2 →₀ ℤ),
      (f.ronkinRegion ν).Nonempty ∧ (f.ronkinRegion ν) ≠ Set.univ := by
  classical
  let e₀ : Fin 2 →₀ ℤ := Finsupp.single 0 1
  let e₁ : Fin 2 →₀ ℤ := Finsupp.single 1 1
  have he0_ne0 : e₀ ≠ 0 := fun h ↦ by have := Finsupp.ext_iff.mp h 0; simp [e₀] at this
  have he1_ne0 : e₁ ≠ 0 := fun h ↦ by have := Finsupp.ext_iff.mp h 1; simp [e₁] at this
  have he01 : e₀ ≠ e₁ := fun h ↦ by have := Finsupp.ext_iff.mp h 0; simp [e₀, e₁] at this
  let f : AddMonoidAlgebra ℂ (Fin 2 →₀ ℤ) := single 0 1 + single e₀ 1 + single e₁ 1
  have hf_coeff : ∀ α : Fin 2 →₀ ℤ,
      f.coeff α = if α = 0 ∨ α = e₀ ∨ α = e₁ then 1 else 0 := by
    intro α
    simp only [f, coeff_add, coeff_single, add_apply, Finsupp.single_apply]
    rcases eq_or_ne α 0 with rfl | h0
    · simp [he0_ne0.symm, he1_ne0.symm]
    · rcases eq_or_ne α e₀ with rfl | h1
      · simp [h0, he01]
      · rcases eq_or_ne α e₁ with rfl | h2
        · simp [h0, h1]
        · simp [h0, h1, h2]
  have hf_supp : f.coeff.support = {0, e₀, e₁} := by
    ext α
    simp only [Finsupp.mem_support_iff, hf_coeff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h : α = 0 ∨ α = e₀ ∨ α = e₁ <;> simp [h]
  have herase : f.coeff.support.erase e₀ = {0, e₁} := by
    ext α
    simp only [hf_supp, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨he0_ne0.symm, Or.inl rfl⟩
      · exact ⟨he01.symm, Or.inr (Or.inr rfl)⟩
  have he0_sum : ∀ x : Fin 2 → ℝ, e₀.sum (fun i m ↦ (m : ℝ) * x i) = x 0 :=
    fun x ↦ by simp [e₀]
  have he1_sum : ∀ x : Fin 2 → ℝ, e₁.sum (fun i m ↦ (m : ℝ) * x i) = x 1 :=
    fun x ↦ by simp [e₁]
  refine ⟨f, e₀, ⟨![2, 0], ?_⟩, ?_⟩
  · rw [mem_ronkinRegion_iff, herase, Finset.sum_pair he1_ne0.symm]
    simp only [hf_coeff, true_or, or_true, ↓reduceIte, norm_one, one_mul, Finsupp.sum_zero_index,
      he0_sum, he1_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    linarith
  · intro huniv
    have h0_mem : (![(0 : ℝ), 0] : Fin 2 → ℝ) ∈ f.ronkinRegion e₀ := huniv ▸ Set.mem_univ _
    rw [mem_ronkinRegion_iff, herase, Finset.sum_pair he1_ne0.symm] at h0_mem
    simp only [hf_coeff, true_or, or_true, ↓reduceIte, norm_one, one_mul, Finsupp.sum_zero_index,
      he0_sum, he1_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero] at h0_mem
    linarith

/-- Exact amoeba computation for the binomial $1 + Z_0 \in \mathbb{C}[\mathbb{Z}^2]$:
$\mathscr{A}(V(\{1 + Z_0\})) = \{x \in \mathbb{R}^2 \mid x_0 = 0\}$. -/
theorem amoeba_torusZeroLocus_binomial :
    Complex.amoeba
      (torusZeroLocus {(single (0 : Fin 2 →₀ ℤ) (1 : ℂ) +
        single (Finsupp.single 0 1) (1 : ℂ))}) =
      {x : Fin 2 → ℝ | x 0 = 0} := by
  have hg_eval : ∀ z : Fin 2 → ℂ,
      (single (0 : Fin 2 →₀ ℤ) (1 : ℂ) +
        single (Finsupp.single 0 1) (1 : ℂ)).laurentEval z = 1 + z 0 := fun z ↦ by
    rw [laurentEval_add, laurentEval_single, laurentEval_single]
    simp
  ext x
  simp only [Complex.mem_amoeba_iff, mem_torusZeroLocus_iff, Set.mem_singleton_iff, forall_eq,
    hg_eval, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨_, hz_eq⟩, _, rfl⟩
    have hz0 : z 0 = -1 := eq_neg_of_add_eq_zero_right hz_eq
    simp [hz0]
  · intro hx0
    let z : Fin 2 → ℂ := ![-1, (Real.exp (x 1) : ℂ)]
    have hzT : z ∈ Complex.algebraicTorus (Fin 2) := by
      intro i
      fin_cases i <;> simp [z]
    refine ⟨z, ⟨hzT, by simp [z]⟩, hzT, ?_⟩
    ext i
    fin_cases i
    · simp [z, hx0]
    · simp [z]

end Witnesses

end AddMonoidAlgebra
