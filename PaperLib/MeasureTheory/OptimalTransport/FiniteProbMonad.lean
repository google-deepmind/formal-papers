module

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability Monad, Couplings, Variance, and Total Variation on Finite Probability Measures

Building on `OptimalTransport.FiniteProbMeasure` from
`PaperLib.MeasureTheory.OptimalTransport.ArensEells`, this module develops the algebraic,
monadic, tensorial, coupling, moment, and total-variation calculus of finitely supported
probability measures on an arbitrary type $X$:

1. **Simplex and PMF identifications**: canonical equivalences of `FiniteProbMeasure X` with
   `{η : X →₀ ℝ // η.IsProbMeasure}`, `Convexity.StdSimplex ℝ X`, and finite-support `PMF X` mass
   functions, together with support, Dirac, pushforward, and convex-combination evaluation rules.
2. **Probability monad, Kleisli category, and product laws**: monadic flattening `flatten`, bind
   `bind`, Kleisli composition `kleisliComp`, deterministic channels `detChannel`, binary and
   finite independent products `prod` and `piFin`, and finite-set uniform distributions
   `uniformOfFinset`.
3. **Couplings, expectation, and variance**: coupling sets `couplings` (bridged to
   `FiniteProbMeasure.IsCoupling`), diagonal couplings `diag`, Fubini and tower identities for
   `integral`, and `variance` with second-moment and Cauchy--Schwarz bounds.
4. **Total variation distance**: `tvDist` as half the $\ell^1$-norm of `μ.toFun - ν.toFun`, metric
   properties, excess-mass balance and overlap identities, agreement with half of
   `MeasureTheory.tvDist` on measurable singleton spaces, and concrete discrete witnesses.

## Main declarations

- `OptimalTransport.FiniteProbMeasure.equivFinsuppProbMeasure`,
  `OptimalTransport.FiniteProbMeasure.equivStdSimplex`,
  `OptimalTransport.FiniteProbMeasure.toPMF`,
  `OptimalTransport.FiniteProbMeasure.equivPMFFiniteSupport`.
- `OptimalTransport.FiniteProbMeasure.flatten`, `OptimalTransport.FiniteProbMeasure.bind`,
  `OptimalTransport.FiniteProbMeasure.kleisliComp`,
  `OptimalTransport.FiniteProbMeasure.detChannel`, `OptimalTransport.FiniteProbMeasure.prod`,
  `OptimalTransport.FiniteProbMeasure.piFin`,
  `OptimalTransport.FiniteProbMeasure.uniformOfFinset`.
- `OptimalTransport.FiniteProbMeasure.couplings`,
  `OptimalTransport.FiniteProbMeasure.mem_couplings_iff_isCoupling`,
  `OptimalTransport.FiniteProbMeasure.diag`,
  `OptimalTransport.FiniteProbMeasure.variance`.
- `OptimalTransport.FiniteProbMeasure.tvDist`,
  `OptimalTransport.FiniteProbMeasure.tvDist_eq_sum_pos_diff`,
  `OptimalTransport.FiniteProbMeasure.tvDist_eq_one_sub_sum_min`,
  `OptimalTransport.FiniteProbMeasure.tvDist_eq_measure_tvDist`.

## References

* Bart Jacobs, *Drawing with Distance*, arXiv:2405.18182 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped BigOperators ENNReal

namespace OptimalTransport
namespace FiniteProbMeasure

/-! ### 1. Core Support Properties and Canonical Equivalences -/

section Core

variable {X : Type*}

/-- Pointwise extensionality of `FiniteProbMeasure` via its underlying weight function `toFun`. -/
theorem ext_toFun {μ ν : FiniteProbMeasure X} (h : ∀ x, μ.toFun x = ν.toFun x) : μ = ν := by
  ext x
  exact h x

/-- Non-membership in `μ.support` characterizes points carrying zero mass. -/
theorem notMem_support_iff (μ : FiniteProbMeasure X) (x : X) :
    x ∉ μ.support ↔ μ.toFun x = 0 :=
  Finsupp.notMem_support_iff

/-- Every point `x ∈ μ.support` carries strictly positive mass `0 < μ.toFun x`. -/
theorem pos_of_mem_support {μ : FiniteProbMeasure X} {x : X} (hx : x ∈ μ.support) :
    0 < μ.toFun x :=
  lt_of_le_of_ne (μ.nonneg x) ((μ.mem_support_iff x).1 hx).symm

/-- The underlying `Finsupp` of a `FiniteProbMeasure` satisfies `Finsupp.IsProbMeasure`. -/
theorem isProbMeasure_toFun (μ : FiniteProbMeasure X) : μ.toFun.IsProbMeasure :=
  ⟨μ.nonneg, μ.sum_eq_one⟩

/-- Every point `x : X` receives probability mass at most `1`. -/
theorem le_one (μ : FiniteProbMeasure X) (x : X) : μ.toFun x ≤ 1 :=
  μ.isProbMeasure_toFun.le_one x

/-- For any finite superset `s ⊇ μ.support`, the weights `μ.toFun x` over `s` sum to `1`. -/
theorem sum_eq_one_of_support_subset (μ : FiniteProbMeasure X) {s : Finset X}
    (hs : μ.support ⊆ s) :
    ∑ x ∈ s, μ.toFun x = 1 := by
  rw [← Finsupp.sum_of_support_subset μ.toFun hs (fun _ a ↦ a) (fun _ _ ↦ rfl)]
  exact μ.sum_eq_one

/-- Any type admitting a `FiniteProbMeasure` is nonempty. -/
theorem nonempty (μ : FiniteProbMeasure X) : Nonempty X := ⟨μ.support_nonempty.choose⟩

/-- Canonical equivalence between `FiniteProbMeasure X` and `{η : X →₀ ℝ // η.IsProbMeasure}`. -/
def equivFinsuppProbMeasure : FiniteProbMeasure X ≃ {η : X →₀ ℝ // η.IsProbMeasure} where
  toFun μ := ⟨μ.toFun, μ.isProbMeasure_toFun⟩
  invFun η := ⟨η.val, η.property.nonneg, η.property.mass_eq_one⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `FiniteProbMeasure.equivFinsuppProbMeasure`. -/
lemma equivFinsuppProbMeasure_def :
    (equivFinsuppProbMeasure : FiniteProbMeasure X ≃ {η : X →₀ ℝ // η.IsProbMeasure}) =
      { toFun := fun μ ↦ ⟨μ.toFun, μ.isProbMeasure_toFun⟩
        invFun := fun η ↦ ⟨η.val, η.property.nonneg, η.property.mass_eq_one⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl } := by
  rfl

/-- Forward evaluation of `FiniteProbMeasure.equivFinsuppProbMeasure`. -/
@[simp, grind =]
lemma equivFinsuppProbMeasure_apply (μ : FiniteProbMeasure X) :
    (equivFinsuppProbMeasure μ).val = μ.toFun := by
  rfl

/-- Inverse evaluation of `FiniteProbMeasure.equivFinsuppProbMeasure`. -/
@[simp, grind =]
lemma equivFinsuppProbMeasure_symm_apply (η : {η : X →₀ ℝ // η.IsProbMeasure}) (x : X) :
    (equivFinsuppProbMeasure.symm η).toFun x = η.val x := by
  rfl

/-- Canonical equivalence between `FiniteProbMeasure X` and `Convexity.StdSimplex ℝ X`. -/
def equivStdSimplex : FiniteProbMeasure X ≃ Convexity.StdSimplex ℝ X :=
  equivFinsuppProbMeasure.trans Finsupp.probMeasureEquivStdSimplex

/-- Definitional unfolding of `FiniteProbMeasure.equivStdSimplex`. -/
lemma equivStdSimplex_def :
    (equivStdSimplex : FiniteProbMeasure X ≃ Convexity.StdSimplex ℝ X) =
      equivFinsuppProbMeasure.trans Finsupp.probMeasureEquivStdSimplex := by
  rfl

/-- Forward evaluation of `FiniteProbMeasure.equivStdSimplex`. -/
@[simp, grind =]
lemma equivStdSimplex_apply (μ : FiniteProbMeasure X) :
    (equivStdSimplex μ).weights = μ.toFun := by
  rfl

/-- Inverse evaluation of `FiniteProbMeasure.equivStdSimplex`. -/
@[simp, grind =]
lemma equivStdSimplex_symm_apply (s : Convexity.StdSimplex ℝ X) (x : X) :
    (equivStdSimplex.symm s).toFun x = s.weights x := by
  rfl

/-- Associated discrete probability mass function (`PMF X`) of `μ : FiniteProbMeasure X`. -/
def toPMF (μ : FiniteProbMeasure X) : PMF X := μ.isProbMeasure_toFun.toPMF

/-- Definitional unfolding of `FiniteProbMeasure.toPMF`. -/
lemma toPMF_def (μ : FiniteProbMeasure X) : μ.toPMF = μ.isProbMeasure_toFun.toPMF := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.toPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma toPMF_apply (μ : FiniteProbMeasure X) (x : X) :
    μ.toPMF x = ENNReal.ofReal (μ.toFun x) := by
  rfl

/-- Converting `μ.toPMF x` back to `ℝ` via `ENNReal.toReal` recovers `μ.toFun x`. -/
@[grind =]
lemma toReal_toPMF_apply (μ : FiniteProbMeasure X) (x : X) :
    (μ.toPMF x).toReal = μ.toFun x :=
  μ.isProbMeasure_toFun.toReal_toPMF_apply x

/-- Canonical equivalence between `FiniteProbMeasure X` and `{p : PMF X // p.support.Finite}`. -/
def equivPMFFiniteSupport : FiniteProbMeasure X ≃ {p : PMF X // p.support.Finite} :=
  equivFinsuppProbMeasure.trans Finsupp.probMeasureEquivPMFFiniteSupport

/-- Definitional unfolding of `FiniteProbMeasure.equivPMFFiniteSupport`. -/
lemma equivPMFFiniteSupport_def :
    (equivPMFFiniteSupport : FiniteProbMeasure X ≃ {p : PMF X // p.support.Finite}) =
      equivFinsuppProbMeasure.trans Finsupp.probMeasureEquivPMFFiniteSupport := by
  rfl

/-- Forward evaluation of `FiniteProbMeasure.equivPMFFiniteSupport`. -/
@[simp, grind =]
lemma equivPMFFiniteSupport_apply (μ : FiniteProbMeasure X) :
    (equivPMFFiniteSupport μ).val = μ.toPMF := by
  rfl

/-- Inverse evaluation of `FiniteProbMeasure.equivPMFFiniteSupport`. -/
@[simp, grind =]
lemma equivPMFFiniteSupport_symm_apply (p : {p : PMF X // p.support.Finite}) (x : X) :
    (equivPMFFiniteSupport.symm p).toFun x = (p.val x).toReal := by
  rfl

end Core

/-! ### 2. Monad, Kleisli, Product, Convex, and Uniform Operations -/

section MonadAndTensors

variable {X Y Z W X' Y' : Type*}

/-- Pointwise evaluation of the Dirac measure `dirac x` under `[DecidableEq X]`. -/
theorem dirac_apply [DecidableEq X] (x y : X) :
    (dirac x).toFun y = if x = y then 1 else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

/-- Evaluation of `(dirac x).toFun` at `x` without requiring `[DecidableEq X]`. -/
theorem dirac_apply_same (x : X) : (dirac x).toFun x = 1 :=
  Finsupp.single_eq_same

/-- Evaluation of `(dirac x).toFun` away from `x` without requiring `[DecidableEq X]`. -/
theorem dirac_apply_of_ne {x y : X} (h : x ≠ y) : (dirac x).toFun y = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- Pointwise evaluation of `μ.map f` as the fiber sum over `{x ∈ μ.support | f x = y}`. -/
theorem map_apply [DecidableEq Y] (μ : FiniteProbMeasure X) (f : X → Y) (y : Y) :
    (μ.map f).toFun y = ∑ x ∈ μ.support with f x = y, μ.toFun x :=
  Finsupp.mapDomain_apply_sum_filter f μ.toFun y

/-- Pointwise evaluation of `μ.map f` along an injective map `f` without `[DecidableEq Y]`. -/
theorem map_apply_of_injective (μ : FiniteProbMeasure X) {f : X → Y} (hf : Function.Injective f)
    (x : X) :
    (μ.map f).toFun (f x) = μ.toFun x :=
  Finsupp.mapDomain_apply_of_injective hf μ.toFun x

/-- The support of `μ.map f` equals `μ.support.image f`. -/
@[simp]
theorem support_map [DecidableEq Y] (μ : FiniteProbMeasure X) (f : X → Y) :
    (μ.map f).support = μ.support.image f := by
  ext y
  rw [mem_support_iff, map_apply, Finset.mem_image]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hfx⟩ ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hempty : (μ.support.filter fun x ↦ f x = y) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx hfx ↦ hne x hx hfx
    rw [hempty, Finset.sum_empty] at h
    exact h rfl
  · exact ne_of_gt (lt_of_lt_of_le (μ.pos_of_mem_support hx)
      (Finset.single_le_sum (fun x' _ ↦ μ.nonneg x') (Finset.mem_filter.2 ⟨hx, hfx⟩)))

/-- Functorial identity law `μ.map id = μ` for `FiniteProbMeasure.map`. -/
@[simp]
theorem map_id (μ : FiniteProbMeasure X) : μ.map id = μ := by
  apply FiniteProbMeasure.ext
  rw [map_toFun]
  exact Finsupp.mapDomain_id

/-- Functorial identity law `μ.map (fun x ↦ x) = μ` for `FiniteProbMeasure.map`. -/
@[simp]
theorem map_id' (μ : FiniteProbMeasure X) : μ.map (fun x ↦ x) = μ :=
  map_id μ

/-- Functorial composition law `(μ.map f).map g = μ.map (g ∘ f)` for `FiniteProbMeasure.map`. -/
theorem map_comp (μ : FiniteProbMeasure X) (f : X → Y) (g : Y → Z) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply FiniteProbMeasure.ext
  rw [map_toFun, map_toFun, map_toFun]
  exact Finsupp.mapDomain_comp.symm

private theorem map_const (μ : FiniteProbMeasure X) (y : Y) : μ.map (fun _ ↦ y) = dirac y := by
  classical
  ext z
  rw [map_apply, dirac_apply]
  by_cases hyz : y = z
  · subst hyz
    simp [μ.sum_support_eq_one]
  · rw [Finset.filter_false_of_mem (fun _ _ ↦ hyz), Finset.sum_empty,
      ite_eq_right_iff.2 (fun h ↦ absurd h hyz)]

/-- Pointwise evaluation of `μ.convexComb ν ht0 ht1` at `x : X`. -/
theorem convexComb_apply (μ ν : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : X) :
    (μ.convexComb ν ht0 ht1).toFun x = (1 - t) * μ.toFun x + t * ν.toFun x := rfl

/-- Convex combination of `μ` with itself returns `μ`. -/
@[simp]
theorem convexComb_self (μ : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ.convexComb μ ht0 ht1 = μ := by
  ext x
  rw [convexComb_apply]
  ring

/-- Pushforward commutes with `FiniteProbMeasure.convexComb`. -/
theorem map_convexComb (μ ν : FiniteProbMeasure X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f : X → Y) :
    (μ.convexComb ν ht0 ht1).map f = (μ.map f).convexComb (ν.map f) ht0 ht1 := by
  classical
  ext y
  rw [map_apply, convexComb_apply, map_apply, map_apply]
  let s := (μ.convexComb ν ht0 ht1).support ∪ (μ.support ∪ ν.support)
  have hs0 : (μ.convexComb ν ht0 ht1).support ⊆ s := Finset.subset_union_left
  have hs1 : μ.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_right
  have hs2 : ν.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_right
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_subset hs0 (fun x _ hx ↦ by split_ifs; exacts [(notMem_support_iff _ _).1 hx, rfl]),
    Finset.sum_subset hs1 (fun x _ hx ↦ by split_ifs; exacts [(notMem_support_iff _ _).1 hx, rfl]),
    Finset.sum_subset hs2 (fun x _ hx ↦ by split_ifs; exacts [(notMem_support_iff _ _).1 hx, rfl])]
  simp only [convexComb_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Monadic join (flattening) of a finitely supported probability measure over
`FiniteProbMeasure X`. -/
def flatten (M : FiniteProbMeasure (FiniteProbMeasure X)) : FiniteProbMeasure X where
  toFun := Finsupp.linearCombination ℝ FiniteProbMeasure.toFun M.toFun
  nonneg := (M.isProbMeasure_toFun.linearCombination
    (fun μ ↦ μ.isProbMeasure_toFun)).nonneg
  sum_eq_one := (M.isProbMeasure_toFun.linearCombination
    (fun μ ↦ μ.isProbMeasure_toFun)).mass_eq_one

/-- Definitional unfolding of `FiniteProbMeasure.flatten`. -/
lemma flatten_def (M : FiniteProbMeasure (FiniteProbMeasure X)) :
    M.flatten.toFun = Finsupp.linearCombination ℝ FiniteProbMeasure.toFun M.toFun := by
  rfl

/-- Pointwise evaluation of `M.flatten` at `x : X`. -/
@[simp, grind =]
lemma flatten_apply (M : FiniteProbMeasure (FiniteProbMeasure X)) (x : X) :
    M.flatten.toFun x = ∑ μ ∈ M.support, M.toFun μ * μ.toFun x := by
  change (Finsupp.linearCombination ℝ FiniteProbMeasure.toFun M.toFun) x = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Left monad unit law `(dirac μ).flatten = μ` for `FiniteProbMeasure.flatten`. -/
@[simp]
theorem flatten_dirac (μ : FiniteProbMeasure X) : (dirac μ).flatten = μ := by
  ext x
  rw [flatten_apply, support_dirac, Finset.sum_singleton, dirac_apply_same, one_mul]

/-- Monadic bind (`μ.bind K`) pushing `μ : FiniteProbMeasure X` through a Markov kernel
`K : X → FiniteProbMeasure Y`. -/
def bind (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) : FiniteProbMeasure Y where
  toFun := Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun
  nonneg := (μ.isProbMeasure_toFun.linearCombination
    (fun x ↦ (K x).isProbMeasure_toFun)).nonneg
  sum_eq_one := (μ.isProbMeasure_toFun.linearCombination
    (fun x ↦ (K x).isProbMeasure_toFun)).mass_eq_one

/-- Definitional unfolding of `FiniteProbMeasure.bind`. -/
lemma bind_def (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) :
    (μ.bind K).toFun = Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun := by
  rfl

/-- Pointwise evaluation of `μ.bind K` at `y : Y`. -/
@[simp, grind =]
lemma bind_apply (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) (y : Y) :
    (μ.bind K).toFun y = ∑ x ∈ μ.support, μ.toFun x * (K x).toFun y := by
  change (Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun) y = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Relationship `μ.bind K = (μ.map K).flatten` between bind, map, and flatten. -/
theorem bind_eq_flatten_map (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) :
    μ.bind K = (μ.map K).flatten := by
  apply FiniteProbMeasure.ext
  change Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun =
    Finsupp.linearCombination ℝ FiniteProbMeasure.toFun (Finsupp.mapDomain K μ.toFun)
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapDomain_index (f := K) (s := μ.toFun)
      (h := fun ν a ↦ a • ν.toFun) (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]

/-- Left monad unit law `(dirac x).bind K = K x`. -/
@[simp]
theorem dirac_bind (x : X) (K : X → FiniteProbMeasure Y) : (dirac x).bind K = K x := by
  ext y
  rw [bind_apply, support_dirac, Finset.sum_singleton, dirac_apply_same, one_mul]

/-- Right monad unit law `μ.bind dirac = μ`. -/
@[simp]
theorem bind_dirac (μ : FiniteProbMeasure X) : μ.bind dirac = μ := by
  classical
  ext x
  rw [bind_apply]
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single_of_mem x hx (fun y _ hyx ↦ by rw [dirac_apply_of_ne hyx, mul_zero]),
      dirac_apply_same, mul_one]
  · rw [Finset.sum_eq_zero (fun y hy ↦ by
      rw [dirac_apply_of_ne (fun h ↦ by subst h; exact hx hy), mul_zero]),
      (μ.notMem_support_iff x).1 hx]

/-- Right monad unit law `(μ.map dirac).flatten = μ` for `FiniteProbMeasure.flatten`. -/
@[simp]
theorem flatten_map_dirac (μ : FiniteProbMeasure X) : (μ.map dirac).flatten = μ := by
  rw [← bind_eq_flatten_map, bind_dirac]

/-- Monad associativity law `(μ.bind K).bind L = μ.bind (fun x ↦ (K x).bind L)`. -/
theorem bind_assoc (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y)
    (L : Y → FiniteProbMeasure Z) :
    (μ.bind K).bind L = μ.bind (fun x ↦ (K x).bind L) := by
  apply FiniteProbMeasure.ext
  change Finsupp.linearCombination ℝ (fun y ↦ (L y).toFun)
      (Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun) =
    Finsupp.linearCombination ℝ (fun x ↦ ((K x).bind L).toFun) μ.toFun
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_sum_index (h := fun y b ↦ b • (L y).toFun)
      (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  rw [Finsupp.sum_smul_index' (h := fun y b ↦ b • (L y).toFun) (fun _ ↦ zero_smul ℝ _)]
  have hsmul : (fun (i : Y) (a : ℝ) ↦ (μ.toFun x • a) • (L i).toFun) =
      fun (i : Y) (a : ℝ) ↦ μ.toFun x • (a • (L i).toFun) := by
    ext i a z
    simp [smul_eq_mul, mul_assoc]
  rw [hsmul, ← Finsupp.smul_sum]
  rfl

/-- Compatibility `(μ.bind K).map f = μ.bind (fun x ↦ (K x).map f)` of pushforward and bind. -/
theorem map_bind (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) (f : Y → Z) :
    (μ.bind K).map f = μ.bind (fun x ↦ (K x).map f) := by
  apply FiniteProbMeasure.ext
  change Finsupp.mapDomain f
      (Finsupp.linearCombination ℝ (fun x ↦ (K x).toFun) μ.toFun) =
    Finsupp.linearCombination ℝ (fun x ↦ ((K x).map f).toFun) μ.toFun
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  change (Finsupp.mapDomain.addMonoidHom f : (Y →₀ ℝ) →+ Z →₀ ℝ)
      (μ.toFun.sum fun x a ↦ a • (K x).toFun) =
    μ.toFun.sum fun x a ↦ a • Finsupp.mapDomain f (K x).toFun
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  exact Finsupp.mapDomain_smul _ _

/-- Compatibility `(μ.map f).bind K = μ.bind (K ∘ f)` of bind and pushforward. -/
theorem bind_map (μ : FiniteProbMeasure X) (f : X → Y) (K : Y → FiniteProbMeasure Z) :
    (μ.map f).bind K = μ.bind (K ∘ f) := by
  rw [bind_eq_flatten_map, map_comp, ← bind_eq_flatten_map]

/-- Monad multiplication associativity `M.flatten.flatten = (M.map flatten).flatten`. -/
theorem flatten_flatten (M : FiniteProbMeasure (FiniteProbMeasure (FiniteProbMeasure X))) :
    M.flatten.flatten = (M.map flatten).flatten := by
  have h1 : M.flatten.flatten = M.flatten.bind id := by
    rw [bind_eq_flatten_map, map_id]
  have h2 : M.flatten = M.bind id := by
    rw [bind_eq_flatten_map, map_id]
  rw [h1, h2, bind_assoc, ← bind_eq_flatten_map]
  rfl

private theorem bind_const (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    μ.bind (fun _ ↦ ν) = ν := by
  ext y
  rw [bind_apply, ← Finset.sum_mul, μ.sum_support_eq_one, one_mul]

/-- Kleisli composition of finite-support Markov kernels `K : X → FiniteProbMeasure Y` and
`L : Y → FiniteProbMeasure Z`. -/
def kleisliComp (K : X → FiniteProbMeasure Y) (L : Y → FiniteProbMeasure Z) :
    X → FiniteProbMeasure Z :=
  fun x ↦ (K x).bind L

/-- Definitional unfolding of `FiniteProbMeasure.kleisliComp`. -/
lemma kleisliComp_def (K : X → FiniteProbMeasure Y) (L : Y → FiniteProbMeasure Z) :
    kleisliComp K L = fun x ↦ (K x).bind L := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.kleisliComp K L` at `x : X`. -/
@[simp, grind =]
lemma kleisliComp_apply (K : X → FiniteProbMeasure Y) (L : Y → FiniteProbMeasure Z) (x : X) :
    kleisliComp K L x = (K x).bind L := by
  rfl

/-- Associativity of Kleisli composition of Markov kernels. -/
theorem kleisliComp_assoc (K : X → FiniteProbMeasure Y) (L : Y → FiniteProbMeasure Z)
    (M : Z → FiniteProbMeasure W) :
    kleisliComp (kleisliComp K L) M = kleisliComp K (kleisliComp L M) := by
  funext x
  exact bind_assoc (K x) L M

/-- Deterministic Markov channel `x ↦ dirac (f x)` induced by a map `f : X → Y`. -/
def detChannel (f : X → Y) : X → FiniteProbMeasure Y := fun x ↦ dirac (f x)

/-- Definitional unfolding of `FiniteProbMeasure.detChannel`. -/
lemma detChannel_def (f : X → Y) : detChannel f = fun x ↦ dirac (f x) := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.detChannel f` at `x : X`. -/
@[simp, grind =]
lemma detChannel_apply (f : X → Y) (x : X) : detChannel f x = dirac (f x) := by
  rfl

/-- Independent product measure `μ ⊗ ν` on `X × Y`. -/
def prod (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) : FiniteProbMeasure (X × Y) where
  toFun := Finsupp.onFinset (μ.support ×ˢ ν.support) (fun p ↦ μ.toFun p.1 * ν.toFun p.2)
    fun p hp ↦ Finset.mem_product.2
      ⟨(μ.mem_support_iff p.1).2 (left_ne_zero_of_mul hp),
       (ν.mem_support_iff p.2).2 (right_ne_zero_of_mul hp)⟩
  nonneg p := mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  sum_eq_one := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl),
      Finset.sum_product]
    simp only [Finsupp.onFinset_apply]
    rw [← Finset.sum_mul_sum, μ.sum_support_eq_one, ν.sum_support_eq_one, mul_one]

/-- Definitional unfolding of `FiniteProbMeasure.prod`. -/
lemma prod_def (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    (μ.prod ν).toFun = Finsupp.onFinset (μ.support ×ˢ ν.support)
      (fun p ↦ μ.toFun p.1 * ν.toFun p.2) fun p hp ↦ Finset.mem_product.2
        ⟨(μ.mem_support_iff p.1).2 (left_ne_zero_of_mul hp),
         (ν.mem_support_iff p.2).2 (right_ne_zero_of_mul hp)⟩ := by
  rfl

/-- Pointwise evaluation of the independent product `(μ.prod ν).toFun p`. -/
@[simp, grind =]
lemma prod_apply (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) (p : X × Y) :
    (μ.prod ν).toFun p = μ.toFun p.1 * ν.toFun p.2 := by
  rfl

/-- The support of `μ.prod ν` equals `μ.support ×ˢ ν.support`. -/
@[simp]
lemma support_prod (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext p
  simp

/-- Monadic representation `μ.prod ν = μ.bind (fun x ↦ ν.map (fun y ↦ (x, y)))`. -/
theorem prod_eq_bind (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    μ.prod ν = μ.bind fun x ↦ ν.map fun y ↦ (x, y) := by
  classical
  ext ⟨x, y⟩
  rw [prod_apply, bind_apply]
  have hinj : ∀ x' : X, Function.Injective (fun y' : Y ↦ (x', y')) :=
    fun x' _ _ h ↦ (Prod.mk.inj h).2
  by_cases hx : x ∈ μ.support
  · rw [Finset.sum_eq_single_of_mem x hx]
    · rw [map_apply_of_injective ν (hinj x)]
    · intro x' _ hx'x
      have hnot : (x, y) ∉ (ν.map fun y' : Y ↦ (x', y')).support := by
        rw [support_map, Finset.mem_image]
        rintro ⟨y', _, hpair⟩
        exact hx'x (Prod.mk.inj hpair).1
      rw [(notMem_support_iff _ _).1 hnot, mul_zero]
  · rw [Finset.sum_eq_zero, (μ.notMem_support_iff x).1 hx, zero_mul]
    intro x' hx'
    have hnot : (x, y) ∉ (ν.map fun y' : Y ↦ (x', y')).support := by
      rw [support_map, Finset.mem_image]
      rintro ⟨y', _, hpair⟩
      exact hx ((Prod.mk.inj hpair).1 ▸ hx')
    rw [(notMem_support_iff _ _).1 hnot, mul_zero]

/-- The first marginal of `μ.prod ν` is `μ`. -/
@[simp]
theorem map_fst_prod (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    (μ.prod ν).map Prod.fst = μ := by
  rw [prod_eq_bind, map_bind]
  have hcomp : (fun x : X ↦ (ν.map fun y : Y ↦ (x, y)).map Prod.fst) = dirac := by
    funext x
    rw [map_comp]
    exact map_const ν x
  rw [hcomp, bind_dirac]

/-- The second marginal of `μ.prod ν` is `ν`. -/
@[simp]
theorem map_snd_prod (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    (μ.prod ν).map Prod.snd = ν := by
  rw [prod_eq_bind, map_bind]
  have hcomp : (fun x : X ↦ (ν.map fun y : Y ↦ (x, y)).map Prod.snd) = fun _ ↦ ν := by
    funext x
    rw [map_comp]
    exact map_id ν
  rw [hcomp, bind_const]

/-- Naturality of `FiniteProbMeasure.prod` under `Prod.map f g`. -/
theorem map_prod_map (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) (f : X → X')
    (g : Y → Y') :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  rw [prod_eq_bind, map_bind, prod_eq_bind, bind_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  rw [map_comp, map_comp]
  rfl

/-- Independent finite product probability measure `⨂ i, μ i` on `∀ i : Fin n, X i`. -/
def piFin {n : ℕ} {X : Fin n → Type*} (μ : ∀ i, FiniteProbMeasure (X i)) :
    FiniteProbMeasure (∀ i, X i) where
  toFun := Finsupp.onFinset (Fintype.piFinset fun i ↦ (μ i).support)
    (fun f ↦ ∏ i, (μ i).toFun (f i)) fun f hf ↦ Fintype.mem_piFinset.2 fun i ↦
      ((μ i).mem_support_iff (f i)).2 (Finset.prod_ne_zero_iff.1 hf i (Finset.mem_univ i))
  nonneg f :=
    Finset.prod_nonneg (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ (μ i).nonneg (f i)
  sum_eq_one := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    rw [← Finset.prod_univ_sum]
    simp [sum_support_eq_one]

/-- Definitional unfolding of `FiniteProbMeasure.piFin`. -/
lemma piFin_def {n : ℕ} {X : Fin n → Type*} (μ : ∀ i, FiniteProbMeasure (X i)) :
    (piFin μ).toFun = Finsupp.onFinset (Fintype.piFinset fun i ↦ (μ i).support)
      (fun f ↦ ∏ i, (μ i).toFun (f i)) fun f hf ↦ Fintype.mem_piFinset.2 fun i ↦
        ((μ i).mem_support_iff (f i)).2 (Finset.prod_ne_zero_iff.1 hf i (Finset.mem_univ i)) := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.piFin μ` at a tuple `f`. -/
@[simp, grind =]
lemma piFin_apply {n : ℕ} {X : Fin n → Type*} (μ : ∀ i, FiniteProbMeasure (X i))
    (f : ∀ i, X i) :
    (piFin μ).toFun f = ∏ i, (μ i).toFun (f i) := by
  rfl

/-- Uniform probability measure supported on a nonempty finite subset `s : Finset X`. -/
def uniformOfFinset (s : Finset X) (hs : s.Nonempty) : FiniteProbMeasure X where
  toFun := s.sum fun x ↦ Finsupp.single x (s.card : ℝ)⁻¹
  nonneg y := by
    rw [sum_apply]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    classical
    rw [Finsupp.single_apply]
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    change (s.sum fun x ↦ Finsupp.single x (s.card : ℝ)⁻¹).mass = 1
    rw [Finsupp.mass_sum]
    simp only [Finsupp.mass_single, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.card_ne_zero)

/-- Definitional unfolding of `FiniteProbMeasure.uniformOfFinset`. -/
lemma uniformOfFinset_def (s : Finset X) (hs : s.Nonempty) :
    (uniformOfFinset s hs).toFun = s.sum fun x ↦ Finsupp.single x (s.card : ℝ)⁻¹ := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.uniformOfFinset s hs` at `y : X`. -/
@[simp, grind =]
lemma uniformOfFinset_apply [DecidableEq X] (s : Finset X) (hs : s.Nonempty) (y : X) :
    (uniformOfFinset s hs).toFun y = if y ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  change (s.sum fun x ↦ Finsupp.single x (s.card : ℝ)⁻¹) y = _
  rw [sum_apply]
  by_cases hy : y ∈ s
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hy h), Finset.sum_eq_single_of_mem y hy,
      Finsupp.single_eq_same]
    intro x _ hxy
    exact Finsupp.single_eq_of_ne hxy.symm
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hy), Finset.sum_eq_zero]
    intro x hx
    exact Finsupp.single_eq_of_ne (fun h ↦ hy (h ▸ hx))

/-- Pointwise evaluation of `FiniteProbMeasure.uniformOfFinset s hs` on `y ∈ s` without
`[DecidableEq X]`. -/
lemma uniformOfFinset_apply_of_mem {s : Finset X} (hs : s.Nonempty) {y : X} (hy : y ∈ s) :
    (uniformOfFinset s hs).toFun y = (s.card : ℝ)⁻¹ := by
  classical
  rw [uniformOfFinset_apply, ite_eq_left_iff.2 (fun h ↦ absurd hy h)]

/-- The support of `FiniteProbMeasure.uniformOfFinset s hs` is `s`. -/
@[simp]
lemma support_uniformOfFinset (s : Finset X) (hs : s.Nonempty) :
    (uniformOfFinset s hs).support = s := by
  classical
  ext y
  rw [mem_support_iff, uniformOfFinset_apply]
  by_cases hy : y ∈ s
  · simp [hy, hs.card_ne_zero]
  · simp [hy]

end MonadAndTensors

/-! ### 3. Couplings, Diagonal Measures, Expectation, and Variance -/

section Couplings

variable {X Y X' Y' : Type*}

/-- The set of couplings `Π(μ, ν)` of `μ : FiniteProbMeasure X` and `ν : FiniteProbMeasure Y`. -/
def couplings (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    Set (FiniteProbMeasure (X × Y)) :=
  {π : FiniteProbMeasure (X × Y) | π.map Prod.fst = μ ∧ π.map Prod.snd = ν}

/-- Definitional unfolding of `FiniteProbMeasure.couplings`. -/
lemma couplings_def (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    μ.couplings ν = {π : FiniteProbMeasure (X × Y) | π.map Prod.fst = μ ∧ π.map Prod.snd = ν} := by
  rfl

/-- Characterization of membership in `μ.couplings ν` by coordinate pushforwards. -/
@[simp, grind =]
lemma mem_couplings_iff {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y}
    {π : FiniteProbMeasure (X × Y)} :
    π ∈ μ.couplings ν ↔ π.map Prod.fst = μ ∧ π.map Prod.snd = ν := by
  rfl

/-- Bridge between `FiniteProbMeasure.couplings` and `FiniteProbMeasure.IsCoupling` when `Y = X`. -/
theorem mem_couplings_iff_isCoupling {μ ν : FiniteProbMeasure X}
    {π : FiniteProbMeasure (X × X)} :
    π ∈ μ.couplings ν ↔ IsCoupling μ ν π.toFun := by
  rw [mem_couplings_iff, isCoupling_iff, FiniteProbMeasure.ext_iff, FiniteProbMeasure.ext_iff,
    map_toFun, map_toFun]
  exact ⟨fun h ↦ ⟨π.nonneg, h⟩, fun h ↦ h.2⟩

/-- The independent product `μ.prod ν` belongs to `μ.couplings ν`. -/
theorem prod_mem_couplings (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    μ.prod ν ∈ μ.couplings ν :=
  ⟨map_fst_prod μ ν, map_snd_prod μ ν⟩

/-- The set of couplings `μ.couplings ν` is always nonempty. -/
theorem couplings_nonempty (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) :
    (μ.couplings ν).Nonempty :=
  ⟨μ.prod ν, prod_mem_couplings μ ν⟩

/-- Swapping coordinates maps a coupling in `μ.couplings ν` to `ν.couplings μ`. -/
theorem swap_mem_couplings {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y}
    {π : FiniteProbMeasure (X × Y)} (hπ : π ∈ μ.couplings ν) :
    π.map Prod.swap ∈ ν.couplings μ :=
  ⟨by rw [map_comp]; exact hπ.2, by rw [map_comp]; exact hπ.1⟩

/-- The diagonal coupling `(x ↦ (x, x))_# μ` of `μ` with itself on `X × X`. -/
def diag (μ : FiniteProbMeasure X) : FiniteProbMeasure (X × X) := μ.map fun x ↦ (x, x)

/-- Definitional unfolding of `FiniteProbMeasure.diag`. -/
lemma diag_def (μ : FiniteProbMeasure X) : μ.diag = μ.map fun x ↦ (x, x) := by
  rfl

/-- Pointwise evaluation of `μ.diag` at a pair `p : X × X`. -/
@[simp, grind =]
lemma diag_apply [DecidableEq X] (μ : FiniteProbMeasure X) (p : X × X) :
    μ.diag.toFun p = if p.1 = p.2 then μ.toFun p.1 else 0 := by
  rcases p with ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), diag_def]
    exact map_apply_of_injective μ (fun _ _ h ↦ (Prod.mk.inj h).1) x
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hxy), diag_def, map_apply, Finset.sum_eq_zero]
    intro z hz
    have hpair := Prod.mk.inj (Finset.mem_filter.1 hz).2
    exact absurd (hpair.1.symm.trans hpair.2) hxy

/-- The diagonal measure `μ.diag` is a self-coupling in `μ.couplings μ`. -/
theorem diag_mem_couplings (μ : FiniteProbMeasure X) : μ.diag ∈ μ.couplings μ :=
  ⟨by rw [diag_def, map_comp]; exact μ.map_id, by rw [diag_def, map_comp]; exact μ.map_id⟩

/-- The support of any coupling `π ∈ μ.couplings ν` is contained in `μ.support ×ˢ ν.support`. -/
theorem support_subset_prod_of_mem_couplings {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y}
    {π : FiniteProbMeasure (X × Y)} (hπ : π ∈ μ.couplings ν) :
    π.support ⊆ μ.support ×ˢ ν.support := by
  classical
  rcases hπ with ⟨hfst, hsnd⟩
  intro ⟨x, y⟩ hxy
  have hpos : 0 < π.toFun (x, y) := π.pos_of_mem_support hxy
  have hx : 0 < μ.toFun x := by
    rw [← hfst, map_apply]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun p _ ↦ π.nonneg p)
      (Finset.mem_filter.2 ⟨hxy, rfl⟩))
  have hy : 0 < ν.toFun y := by
    rw [← hsnd, map_apply]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun p _ ↦ π.nonneg p)
      (Finset.mem_filter.2 ⟨hxy, rfl⟩))
  exact Finset.mem_product.2 ⟨(μ.mem_support_iff x).2 (ne_of_gt hx),
    (ν.mem_support_iff y).2 (ne_of_gt hy)⟩

/-- Pushing forward a coupling `π ∈ μ.couplings ν` along `Prod.map f g` yields a coupling in
`(μ.map f).couplings (ν.map g)`. -/
theorem map_prod_mem_couplings {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y}
    {π : FiniteProbMeasure (X × Y)} (hπ : π ∈ μ.couplings ν) (f : X → X') (g : Y → Y') :
    π.map (Prod.map f g) ∈ (μ.map f).couplings (ν.map g) := by
  refine ⟨?_, ?_⟩
  · rw [map_comp]
    change π.map (f ∘ Prod.fst) = μ.map f
    rw [← map_comp, hπ.1]
  · rw [map_comp]
    change π.map (g ∘ Prod.snd) = ν.map g
    rw [← map_comp, hπ.2]

/-- Convex combinations preserve membership in `μ.couplings ν`. -/
theorem convexComb_mem_couplings {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y}
    {π₁ π₂ : FiniteProbMeasure (X × Y)} (h₁ : π₁ ∈ μ.couplings ν) (h₂ : π₂ ∈ μ.couplings ν)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    π₁.convexComb π₂ ht0 ht1 ∈ μ.couplings ν :=
  ⟨by rw [map_convexComb, h₁.1, h₂.1, convexComb_self],
    by rw [map_convexComb, h₁.2, h₂.2, convexComb_self]⟩

end Couplings

section IntegralAndVariance

variable {X Y : Type*}

/-- Evaluation of `μ.integral f` as a finite sum over `μ.support`. -/
@[grind =]
theorem integral_eq_sum_support (μ : FiniteProbMeasure X) (f : X → ℝ) :
    μ.integral f = ∑ x ∈ μ.support, μ.toFun x * f x := rfl

/-- Evaluation of `μ.integral f` over any finite superset `s ⊇ μ.support`. -/
theorem integral_eq_sum_of_support_subset (μ : FiniteProbMeasure X) {s : Finset X}
    (hs : μ.support ⊆ s) (f : X → ℝ) :
    μ.integral f = ∑ x ∈ s, μ.toFun x * f x :=
  Finsupp.sum_of_support_subset μ.toFun hs (fun x p ↦ p * f x) (fun _ _ ↦ zero_mul _)

/-- Tower property for expectation under `FiniteProbMeasure.flatten`. -/
theorem integral_flatten (M : FiniteProbMeasure (FiniteProbMeasure X)) (f : X → ℝ) :
    M.flatten.integral f = M.integral (fun μ ↦ μ.integral f) := by
  rw [integral_def, flatten_def, integral_def, Finsupp.linearCombination_apply,
    Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finsupp.sum_congr fun μ _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), integral_def, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [smul_eq_mul, mul_assoc]

/-- Tower property for expectation under `FiniteProbMeasure.bind`. -/
theorem integral_bind (μ : FiniteProbMeasure X) (K : X → FiniteProbMeasure Y) (f : Y → ℝ) :
    (μ.bind K).integral f = μ.integral (fun x ↦ (K x).integral f) := by
  rw [bind_eq_flatten_map, integral_flatten, integral_map]
  rfl

/-- Fubini formula for expectation under `FiniteProbMeasure.prod`. -/
theorem integral_prod (μ : FiniteProbMeasure X) (ν : FiniteProbMeasure Y) (f : X × Y → ℝ) :
    (μ.prod ν).integral f = μ.integral (fun x ↦ ν.integral (fun y ↦ f (x, y))) := by
  rw [prod_eq_bind, integral_bind]
  simp_rw [integral_map]
  rfl

/-- Expectation with respect to the diagonal coupling `μ.diag`. -/
theorem integral_diag (μ : FiniteProbMeasure X) (f : X × X → ℝ) :
    μ.diag.integral f = μ.integral (fun x ↦ f (x, x)) := by
  rw [diag_def, integral_map]
  rfl

/-- Nonnegativity of expectation for functions nonnegative on `μ.support`. -/
theorem integral_nonneg {μ : FiniteProbMeasure X} {f : X → ℝ}
    (hf : ∀ x ∈ μ.support, 0 ≤ f x) :
    0 ≤ μ.integral f :=
  Finset.sum_nonneg fun x hx ↦ mul_nonneg (μ.nonneg x) (hf x hx)

/-- Monotonicity of expectation from pointwise inequality restricted to `μ.support`. -/
theorem integral_mono_of_mem_support {μ : FiniteProbMeasure X} {f g : X → ℝ}
    (h : ∀ x ∈ μ.support, f x ≤ g x) :
    μ.integral f ≤ μ.integral g :=
  Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)

/-- Congruence of expectation from pointwise equality restricted to `μ.support`. -/
theorem integral_congr_of_mem_support {μ : FiniteProbMeasure X} {f g : X → ℝ}
    (h : ∀ x ∈ μ.support, f x = g x) :
    μ.integral f = μ.integral g := by
  rw [integral_eq_sum_support, integral_eq_sum_support]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

/-- Triangle inequality `|μ.integral f| ≤ μ.integral (fun x ↦ |f x|)` for expectation. -/
theorem abs_integral_le (μ : FiniteProbMeasure X) (f : X → ℝ) :
    |μ.integral f| ≤ μ.integral (fun x ↦ |f x|) := by
  rw [integral_eq_sum_support, integral_eq_sum_support]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (μ.nonneg x)]

/-- Expectation against `uniformOfFinset s hs` equals the empirical average over `s`. -/
theorem integral_uniformOfFinset (s : Finset X) (hs : s.Nonempty) (f : X → ℝ) :
    (uniformOfFinset s hs).integral f = (∑ x ∈ s, f x) / s.card := by
  rw [integral_eq_sum_support, support_uniformOfFinset]
  have hcongr : ∑ x ∈ s, (uniformOfFinset s hs).toFun x * f x = ∑ x ∈ s, (s.card : ℝ)⁻¹ * f x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [uniformOfFinset_apply_of_mem hs hx]
  rw [hcongr, ← Finset.mul_sum, inv_mul_eq_div]

/-- Variance `Var_μ(f) = ∫ (f(x) - ∫ f dμ)^2 dμ(x)` of `f : X → ℝ` under `μ`. -/
def variance (μ : FiniteProbMeasure X) (f : X → ℝ) : ℝ :=
  μ.integral (fun x ↦ (f x - μ.integral f) ^ 2)

/-- Definitional unfolding of `FiniteProbMeasure.variance`. -/
lemma variance_def (μ : FiniteProbMeasure X) (f : X → ℝ) :
    μ.variance f = μ.integral (fun x ↦ (f x - μ.integral f) ^ 2) := by
  rfl

/-- Nonnegativity `0 ≤ μ.variance f` of variance. -/
theorem variance_nonneg (μ : FiniteProbMeasure X) (f : X → ℝ) : 0 ≤ μ.variance f :=
  integral_nonneg fun _ _ ↦ sq_nonneg _

/-- Second-moment identity `μ.variance f = μ.integral (fun x ↦ f x ^ 2) - (μ.integral f) ^ 2`. -/
theorem variance_eq_integral_sq_sub (μ : FiniteProbMeasure X) (f : X → ℝ) :
    μ.variance f = μ.integral (fun x ↦ f x ^ 2) - (μ.integral f) ^ 2 := by
  rw [variance_def]
  have hexp : (fun x ↦ (f x - μ.integral f) ^ 2) =
      fun x ↦ (f x ^ 2 - 2 * μ.integral f * f x) + (μ.integral f) ^ 2 := by
    funext x
    ring
  rw [hexp, integral_add, integral_sub,
    show (fun x ↦ 2 * μ.integral f * f x) = fun x ↦ (2 * μ.integral f) * f x from rfl,
    integral_smul, integral_const]
  ring

/-- Jensen / Cauchy--Schwarz inequality `(μ.integral f) ^ 2 ≤ μ.integral (fun x ↦ f x ^ 2)`. -/
theorem sq_integral_le_integral_sq (μ : FiniteProbMeasure X) (f : X → ℝ) :
    (μ.integral f) ^ 2 ≤ μ.integral (fun x ↦ f x ^ 2) := by
  linarith [μ.variance_nonneg f, μ.variance_eq_integral_sq_sub f]

/-- First absolute central moment bound
`μ.integral (fun x ↦ |f x - μ.integral f|) ≤ Real.sqrt (μ.variance f)`. -/
theorem integral_abs_sub_le_sqrt_variance (μ : FiniteProbMeasure X) (f : X → ℝ) :
    μ.integral (fun x ↦ |f x - μ.integral f|) ≤ Real.sqrt (μ.variance f) := by
  rw [variance_def]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [sq_abs] using μ.sq_integral_le_integral_sq (fun x ↦ |f x - μ.integral f|)

end IntegralAndVariance

/-! ### 4. Total Variation Distance -/

section TotalVariation

variable {X : Type*}

/-- Total variation distance `d_TV(μ, ν) = ‖μ - ν‖₁ / 2` between two finitely supported
probability measures. -/
def tvDist (μ ν : FiniteProbMeasure X) : ℝ :=
  (μ.toFun - ν.toFun).l1Norm / 2

/-- Definitional unfolding of `FiniteProbMeasure.tvDist`. -/
@[grind =]
lemma tvDist_def (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = (μ.toFun - ν.toFun).l1Norm / 2 := by
  rfl

/-- Evaluation of `μ.tvDist ν` over any finite superset `s ⊇ μ.support ∪ ν.support`. -/
theorem tvDist_eq_sum_of_support_subset {μ ν : FiniteProbMeasure X} {s : Finset X}
    (hμ : μ.support ⊆ s) (hν : ν.support ⊆ s) :
    μ.tvDist ν = (∑ x ∈ s, |μ.toFun x - ν.toFun x|) / 2 := by
  rw [tvDist_def, Finsupp.l1Norm_apply]
  have hsub : (μ.toFun - ν.toFun).support ⊆ s := by
    intro x hx
    rw [Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply] at hx
    by_contra hxs
    have h1 : μ.toFun x = 0 := (μ.notMem_support_iff x).1 (fun h ↦ hxs (hμ h))
    have h2 : ν.toFun x = 0 := (ν.notMem_support_iff x).1 (fun h ↦ hxs (hν h))
    exact hx (by rw [h1, h2, sub_zero])
  have hsum : (μ.toFun - ν.toFun).sum (fun _ a ↦ |a|) = ∑ x ∈ s, |μ.toFun x - ν.toFun x| := by
    rw [Finsupp.sum_of_support_subset _ hsub (fun _ a ↦ |a|) (fun _ _ ↦ abs_zero)]
    rfl
  rw [hsum]

/-- Evaluation of `μ.tvDist ν` as half the $\ell^1$-sum over `μ.support ∪ ν.support`. -/
theorem tvDist_eq_sum [DecidableEq X] (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = (∑ x ∈ μ.support ∪ ν.support, |μ.toFun x - ν.toFun x|) / 2 :=
  tvDist_eq_sum_of_support_subset Finset.subset_union_left Finset.subset_union_right

/-- Nonnegativity `0 ≤ μ.tvDist ν` of total variation distance. -/
theorem tvDist_nonneg (μ ν : FiniteProbMeasure X) : 0 ≤ μ.tvDist ν :=
  div_nonneg (Finsupp.l1Norm_nonneg _) zero_le_two

/-- Symmetry `μ.tvDist ν = ν.tvDist μ` of total variation distance. -/
theorem tvDist_comm (μ ν : FiniteProbMeasure X) : μ.tvDist ν = ν.tvDist μ := by
  rw [tvDist_def, Finsupp.l1Norm_sub_comm, tvDist_def]

/-- Reflexivity `μ.tvDist μ = 0` of total variation distance. -/
@[simp]
theorem tvDist_self (μ : FiniteProbMeasure X) : μ.tvDist μ = 0 := by
  simp [tvDist_def]

/-- Upper bound `μ.tvDist ν ≤ 1` on total variation distance. -/
theorem tvDist_le_one (μ ν : FiniteProbMeasure X) : μ.tvDist ν ≤ 1 := by
  linarith [μ.isProbMeasure_toFun.l1Norm_sub_le_two ν.isProbMeasure_toFun, μ.tvDist_def ν]

/-- Separation `μ.tvDist ν = 0 ↔ μ = ν` for total variation distance. -/
@[simp]
theorem tvDist_eq_zero_iff (μ ν : FiniteProbMeasure X) : μ.tvDist ν = 0 ↔ μ = ν := by
  rw [tvDist_def, div_eq_zero_iff, Finsupp.l1Norm_eq_zero_iff, sub_eq_zero]
  simp [FiniteProbMeasure.ext_iff]

/-- Triangle inequality `μ.tvDist ρ ≤ μ.tvDist ν + ν.tvDist ρ` for total variation distance. -/
theorem tvDist_triangle (μ ν ρ : FiniteProbMeasure X) :
    μ.tvDist ρ ≤ μ.tvDist ν + ν.tvDist ρ := by
  have h := Finsupp.l1Norm_add_le (μ.toFun - ν.toFun) (ν.toFun - ρ.toFun)
  rw [sub_add_sub_cancel] at h
  linarith [μ.tvDist_def ρ, μ.tvDist_def ν, ν.tvDist_def ρ]

private lemma sum_pos_diff_eq_of_support_subset {μ ν : FiniteProbMeasure X} {s : Finset X}
    (hμ : μ.support ⊆ s) :
    ∑ x ∈ s, max (μ.toFun x - ν.toFun x) 0 =
      ∑ x ∈ μ.support, max (μ.toFun x - ν.toFun x) 0 := by
  refine (Finset.sum_subset hμ fun x _ hx ↦ ?_).symm
  rw [(μ.notMem_support_iff x).1 hx, zero_sub]
  exact max_eq_right (neg_nonpos.2 (ν.nonneg x))

/-- Balance of positive and negative excess masses between `μ` and `ν`. -/
theorem sum_pos_diff_eq_sum_neg_diff (μ ν : FiniteProbMeasure X) :
    ∑ x ∈ μ.support, max (μ.toFun x - ν.toFun x) 0 =
      ∑ x ∈ ν.support, max (ν.toFun x - μ.toFun x) 0 := by
  classical
  let s := μ.support ∪ ν.support
  rw [← sum_pos_diff_eq_of_support_subset (Finset.subset_union_left : μ.support ⊆ s),
    ← sum_pos_diff_eq_of_support_subset (Finset.subset_union_right : ν.support ⊆ s)]
  have hdiff : ∑ x ∈ s, (max (μ.toFun x - ν.toFun x) 0 - max (ν.toFun x - μ.toFun x) 0) = 0 := by
    have hcongr : ∑ x ∈ s, (max (μ.toFun x - ν.toFun x) 0 - max (ν.toFun x - μ.toFun x) 0) =
        ∑ x ∈ s, (μ.toFun x - ν.toFun x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases le_total (μ.toFun x) (ν.toFun x) with h | h
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
    rw [hcongr, Finset.sum_sub_distrib,
      μ.sum_eq_one_of_support_subset Finset.subset_union_left,
      ν.sum_eq_one_of_support_subset Finset.subset_union_right, sub_self]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  exact hdiff

/-- Total variation distance equals the positive excess mass over `μ.support`. -/
theorem tvDist_eq_sum_pos_diff (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = ∑ x ∈ μ.support, max (μ.toFun x - ν.toFun x) 0 := by
  classical
  let s := μ.support ∪ ν.support
  rw [tvDist_eq_sum μ ν]
  have habs : ∑ x ∈ s, |μ.toFun x - ν.toFun x| =
      (∑ x ∈ s, max (μ.toFun x - ν.toFun x) 0) +
        (∑ x ∈ s, max (ν.toFun x - μ.toFun x) 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases le_total (μ.toFun x) (ν.toFun x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h),
        max_eq_left (sub_nonneg.2 h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h),
        max_eq_right (sub_nonpos.2 h)]; ring
  rw [habs, sum_pos_diff_eq_of_support_subset Finset.subset_union_left,
    sum_pos_diff_eq_of_support_subset Finset.subset_union_right,
    ← sum_pos_diff_eq_sum_neg_diff μ ν]
  ring

/-- Total variation distance equals the negative excess mass over `ν.support`. -/
theorem tvDist_eq_sum_neg_diff (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = ∑ x ∈ ν.support, max (ν.toFun x - μ.toFun x) 0 := by
  rw [tvDist_comm, tvDist_eq_sum_pos_diff]

/-- Total variation distance in terms of the support-intersection overlap:
`μ.tvDist ν = 1 - ∑ x ∈ μ.support ∩ ν.support, min (μ.toFun x) (ν.toFun x)`. -/
theorem tvDist_eq_one_sub_sum_min [DecidableEq X] (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = 1 - ∑ x ∈ μ.support ∩ ν.support, min (μ.toFun x) (ν.toFun x) := by
  let s := μ.support ∪ ν.support
  rw [tvDist_eq_sum μ ν]
  have hid : ∑ x ∈ s, |μ.toFun x - ν.toFun x| =
      (∑ x ∈ s, μ.toFun x) + (∑ x ∈ s, ν.toFun x) -
        2 * ∑ x ∈ s, min (μ.toFun x) (ν.toFun x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases le_total (μ.toFun x) (ν.toFun x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
  have hmin : ∑ x ∈ s, min (μ.toFun x) (ν.toFun x) =
      ∑ x ∈ μ.support ∩ ν.support, min (μ.toFun x) (ν.toFun x) := by
    refine (Finset.sum_subset Finset.inter_subset_union fun x _ hnot ↦ ?_).symm
    rw [Finset.mem_inter, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [(μ.notMem_support_iff x).1 h1]
      exact min_eq_left (ν.nonneg x)
    · rw [(ν.notMem_support_iff x).1 h2]
      exact min_eq_right (μ.nonneg x)
  rw [hid, hmin, μ.sum_eq_one_of_support_subset Finset.subset_union_left,
    ν.sum_eq_one_of_support_subset Finset.subset_union_right]
  ring

private lemma measureReal_toPMF_eq_sum [MeasurableSpace X]
    (η : FiniteProbMeasure X) {s : Finset X} (hs : η.support ⊆ s) {A : Set X}
    (hA : MeasurableSet A) :
    η.toPMF.toMeasure.real A = ∑ x ∈ s, A.indicator η.toFun x := by
  classical
  rw [MeasureTheory.Measure.real_def, η.toPMF.toMeasure_apply hA]
  have htsum : ∑' x, A.indicator η.toPMF x = ∑ x ∈ s, A.indicator η.toPMF x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp [Set.indicator_apply, (η.notMem_support_iff x).1 (fun h ↦ hx (hs h))]
  rw [htsum, ENNReal.toReal_sum fun x _ ↦ by
    by_cases hxA : x ∈ A <;> simp [hxA, ENNReal.ofReal_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA, η.toReal_toPMF_apply]
  · simp [hxA]

/-- On any measurable space with measurable singletons, `μ.tvDist ν` equals half of Mathlib's
`MeasureTheory.tvDist μ.toPMF.toMeasure ν.toPMF.toMeasure`. -/
theorem tvDist_eq_measure_tvDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : FiniteProbMeasure X) :
    μ.tvDist ν = MeasureTheory.tvDist μ.toPMF.toMeasure ν.toPMF.toMeasure / 2 := by
  classical
  let s := μ.support ∪ ν.support
  have hs1 : μ.support ⊆ s := Finset.subset_union_left
  have hs2 : ν.support ⊆ s := Finset.subset_union_right
  have hupper : ∀ P : Finpartition (⟨Set.univ, MeasurableSet.univ⟩ :
      Subtype (MeasurableSet (α := X))),
      ∑ p ∈ P.parts, |μ.toPMF.toMeasure.real p.val - ν.toPMF.toMeasure.real p.val| ≤
        ∑ x ∈ s, |μ.toFun x - ν.toFun x| := by
    intro P
    calc ∑ p ∈ P.parts, |μ.toPMF.toMeasure.real p.val - ν.toPMF.toMeasure.real p.val|
        = ∑ p ∈ P.parts, |∑ x ∈ s, (p.val.indicator μ.toFun x - p.val.indicator ν.toFun x)| := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [measureReal_toPMF_eq_sum μ hs1 p.property, measureReal_toPMF_eq_sum ν hs2 p.property,
            Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ P.parts, ∑ x ∈ s, |p.val.indicator μ.toFun x - p.val.indicator ν.toFun x| :=
          Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ s, ∑ p ∈ P.parts, if x ∈ p.val then |μ.toFun x - ν.toFun x| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hx : x ∈ p.val <;> simp [hx]
      _ ≤ ∑ x ∈ s, |μ.toFun x - ν.toFun x| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (P.parts.filter fun p ↦ x ∈ p.val).card ≤ 1 := by
            refine Finset.card_le_one.2 fun p hp q hq ↦ ?_
            by_contra hpq
            have hdisj : Disjoint p.val q.val :=
              disjoint_iff.2 (congr_arg Subtype.val (disjoint_iff.1
                (P.disjoint (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 hpq)))
            exact Set.disjoint_left.1 hdisj
              (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2
          exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hcard)
  have hne_bot : (⟨Set.univ, MeasurableSet.univ⟩ : Subtype (MeasurableSet (α := X))) ≠ ⊥ := by
    obtain ⟨x₀⟩ := μ.nonempty
    intro h
    have hset : (Set.univ : Set X) = ∅ := congr_arg Subtype.val h
    exact Set.notMem_empty x₀ (by rw [← hset]; exact Set.mem_univ x₀)
  have hne_part : Nonempty (Finpartition (⟨Set.univ, MeasurableSet.univ⟩ :
      Subtype (MeasurableSet (α := X)))) :=
    ⟨Finpartition.indiscrete hne_bot⟩
  have hle : MeasureTheory.tvDist μ.toPMF.toMeasure ν.toPMF.toMeasure ≤
      ∑ x ∈ s, |μ.toFun x - ν.toFun x| := by
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
    cases hne_part with
    | intro _ => exact ciSup_le hupper
  have hge : ∑ x ∈ s, |μ.toFun x - ν.toFun x| ≤
      MeasureTheory.tvDist μ.toPMF.toMeasure ν.toPMF.toMeasure := by
    let A : Finset X := s.filter fun x ↦ ν.toFun x < μ.toFun x
    let pA : Subtype (MeasurableSet (α := X)) := ⟨(A : Set X), A.measurableSet⟩
    let pAc : Subtype (MeasurableSet (α := X)) := ⟨(A : Set X)ᶜ, A.measurableSet.compl⟩
    let parts : Finset (Subtype (MeasurableSet (α := X))) := {pA, pAc}
    have hdisj : Set.Pairwise (parts : Set (Subtype (MeasurableSet (α := X)))) Disjoint := by
      intro u hu v hv huv
      simp only [parts, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact disjoint_iff.2 (Subtype.ext disjoint_compl_right.eq_bot)
      · exact disjoint_iff.2 (Subtype.ext disjoint_compl_left.eq_bot)
      · exact absurd rfl huv
    have hsup : parts.sup id = ⟨Set.univ, MeasurableSet.univ⟩ := by
      ext x
      simp [parts, pA, pAc]
    let P := Finpartition.ofErase parts (Finset.supIndep_iff_pairwiseDisjoint.2 hdisj) hsup
    let f : Subtype (MeasurableSet (α := X)) → ℝ :=
      fun p ↦ |μ.toPMF.toMeasure.real p.val - ν.toPMF.toMeasure.real p.val|
    have hf_bot : f ⊥ = 0 := by simp [f]
    have hsumP : ∑ p ∈ P.parts, f p = ∑ x ∈ s, |μ.toFun x - ν.toFun x| := by
      have hparts_eq : ∑ p ∈ P.parts, f p = ∑ p ∈ parts, f p := by
        change ∑ p ∈ parts.erase ⊥, f p = ∑ p ∈ parts, f p
        by_cases hbot : (⊥ : Subtype (MeasurableSet (α := X))) ∈ parts
        · have heq := Finset.sum_erase_eq_sub hbot (f := f)
          rwa [hf_bot, sub_zero] at heq
        · rw [Finset.erase_eq_of_notMem hbot]
      rw [hparts_eq]
      have hne : pA ≠ pAc := by
        intro h
        have hset : (A : Set X) = (A : Set X)ᶜ := congr_arg Subtype.val h
        obtain ⟨x₀⟩ := μ.nonempty
        by_cases hx₀ : x₀ ∈ (A : Set X)
        · exact (hset ▸ hx₀) hx₀
        · exact hx₀ (hset.symm ▸ hx₀)
      rw [Finset.sum_pair hne]
      have hA_eq : f pA = ∑ x ∈ s, max (μ.toFun x - ν.toFun x) 0 := by
        simp only [f, measureReal_toPMF_eq_sum μ hs1 pA.property, measureReal_toPMF_eq_sum ν hs2
            pA.property,
          ← Finset.sum_sub_distrib]
        have hpos : 0 ≤ ∑ x ∈ s, (pA.val.indicator μ.toFun x - pA.val.indicator ν.toFun x) :=
          Finset.sum_nonneg fun x _ ↦ by
            by_cases hx : x ∈ pA.val
            · simp only [hx, Set.indicator_of_mem]
              linarith [(Finset.mem_filter.1 hx).2]
            · simp [hx]
        rw [abs_of_nonneg hpos]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hlt : ν.toFun x < μ.toFun x
        · have hxA : x ∈ pA.val := Finset.mem_filter.2 ⟨hx, hlt⟩
          rw [Set.indicator_of_mem hxA, Set.indicator_of_mem hxA,
            max_eq_left (sub_nonneg.2 hlt.le)]
        · have hxA : x ∉ pA.val := fun h ↦ hlt (Finset.mem_filter.1 h).2
          rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxA, sub_zero,
            max_eq_right (sub_nonpos.2 (not_lt.1 hlt))]
      have hAc_eq : f pAc = ∑ x ∈ s, max (ν.toFun x - μ.toFun x) 0 := by
        simp only [f, measureReal_toPMF_eq_sum μ hs1 pAc.property, measureReal_toPMF_eq_sum ν hs2
            pAc.property,
          ← Finset.sum_sub_distrib]
        have hnonpos : ∑ x ∈ s, (pAc.val.indicator μ.toFun x - pAc.val.indicator ν.toFun x) ≤ 0 :=
          Finset.sum_nonpos fun x hx_s ↦ by
            by_cases hx : x ∈ pAc.val
            · simp only [hx, Set.indicator_of_mem]
              linarith [not_lt.1 (fun hlt ↦ hx (Finset.mem_filter.2 ⟨hx_s, hlt⟩))]
            · simp [hx]
        rw [abs_of_nonpos hnonpos, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hlt : ν.toFun x < μ.toFun x
        · have hxAc : x ∉ pAc.val := fun h ↦ h (Finset.mem_filter.2 ⟨hx, hlt⟩)
          rw [Set.indicator_of_notMem hxAc, Set.indicator_of_notMem hxAc, sub_zero, neg_zero,
            max_eq_right (sub_nonpos.2 hlt.le)]
        · have hxAc : x ∈ pAc.val := fun h ↦ hlt (Finset.mem_filter.1 h).2
          rw [Set.indicator_of_mem hxAc, Set.indicator_of_mem hxAc, neg_sub,
            max_eq_left (sub_nonneg.2 (not_lt.1 hlt))]
      rw [hA_eq, hAc_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases le_total (μ.toFun x) (ν.toFun x) with h | h
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h),
          abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h),
          abs_of_nonneg (sub_nonneg.2 h)]; ring
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs, ← hsumP]
    exact le_ciSup ⟨∑ x ∈ s, |μ.toFun x - ν.toFun x|, Set.forall_mem_range.2 hupper⟩ P
  rw [tvDist_eq_sum μ ν, le_antisymm hle hge]

/-- Distinct Dirac probability measures have total variation distance `1`, attaining
`tvDist_le_one`. -/
theorem tvDist_dirac_of_ne {x y : X} (h : x ≠ y) : (dirac x).tvDist (dirac y) = 1 := by
  rw [tvDist_eq_sum_pos_diff, support_dirac, Finset.sum_singleton, dirac_apply_same,
    dirac_apply_of_ne h.symm]
  norm_num

/-- Non-vacuity and benchmark witness on `Bool`: the uniform distribution on `{false, true}` and
`dirac true` have total variation distance `1 / 2`, while the uniform distribution has variance
`1 / 4` on the indicator of `true`. -/
theorem exists_nontrivial_coupling_strict_tvDist :
    ∃ (μ ν : FiniteProbMeasure Bool) (π : FiniteProbMeasure (Bool × Bool)),
      π ∈ μ.couplings ν ∧ μ.tvDist ν = 1 / 2 ∧
        μ.variance (fun b ↦ if b then 1 else 0) = 1 / 4 := by
  let s : Finset Bool := {false, true}
  have hs : s.Nonempty := ⟨true, by decide⟩
  let μ := uniformOfFinset s hs
  let ν := dirac true
  have hcard : s.card = 2 := by decide
  refine ⟨μ, ν, μ.prod ν, prod_mem_couplings μ ν, ?_, ?_⟩
  · rw [tvDist_eq_sum_pos_diff, support_uniformOfFinset]
    simp [s, μ, ν, uniformOfFinset_apply, hcard]
    norm_num
  · rw [variance_eq_integral_sq_sub]
    have hexp1 : μ.integral (fun b ↦ if b then (1 : ℝ) else 0) = 1 / 2 := by
      rw [integral_uniformOfFinset]
      simp [s, hcard]
    have hexp2 : μ.integral (fun b ↦ (if b then (1 : ℝ) else 0) ^ 2) = 1 / 2 := by
      rw [integral_uniformOfFinset]
      simp [s, hcard]
    rw [hexp1, hexp2]
    norm_num

end TotalVariation

end FiniteProbMeasure
end OptimalTransport
