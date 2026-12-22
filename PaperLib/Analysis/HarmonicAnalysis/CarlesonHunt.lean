module

public import PaperLib.Analysis.Fourier.Summability.Convergence
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.Analysis.Fourier.WienerAlgebra

import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.CircleReduction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.Kronecker

/-!
# The Carleson–Hunt Theorem on `AddCircle T`

This module defines the Carleson maximal operator `AddCircle.carlesonMaximalOperator` on
`AddCircle T` (`[Fact (0 < T)]`, measure `haarAddCircle`), proves unconditional (Lean with standard
axioms) convergence and maximal bounds for trigonometric polynomials, Wiener-algebra functions, and
supercritical periodic Sobolev functions (`s > 1 / 2`), proves sharpness in Lean with standard
axioms counterexamples
(Lebesgue constant divergence, $L^1$/$L^\infty$ failure, du Bois-Reymond divergence in
`C(AddCircle T, ℂ)`, and Kolmogorov's $L^1$ almost-everywhere divergent Fourier series via Kahane's
Kronecker proof), and proves the Carleson–Hunt $L^p$ maximal theorem together with its
pointwise and maximal consequences under standard Lean axioms.

## Main declarations

* `AddCircle.carlesonMaximalOperator` and its (under standard Lean axioms) API.
* Base-case (under standard Lean axioms) witnesses: `circlePartialSum_eq_self_of_finset_sum`,
  `tendsto_circlePartialSum_of_finset_sum`, `carlesonMaximalOperator_finset_sum_le`,
  `tendstoUniformly_circlePartialSum_of_hasAbsSummableFourier`,
  `tendsto_circlePartialSum_of_hasAbsSummableFourier`,
  `carlesonMaximalOperator_le_tsum_of_hasAbsSummableFourier`,
  `tendsto_circlePartialSum_of_circleSobolev`, `tendsto_circlePartialSum_fourier_witness`,
  `carlesonMaximalOperator_fourier_witness_le`.
* Sharpness counterexamples (under standard Lean axioms):
  `tendsto_integral_norm_circleDirichletKernel_atTop`,
  `not_exists_eLpNorm_one_circlePartialSum_le`, `not_exists_eLpNorm_one_carlesonMaximalOperator_le`,
  `not_exists_eLpNorm_top_carlesonMaximalOperator_le`,
  `exists_continuous_carlesonMaximalOperator_zero_eq_top`,
  `exists_continuous_not_tendsto_circlePartialSum_zero`,
  `exists_integrable_ae_carlesonMaximalOperator_eq_top`,
  `exists_integrable_ae_not_tendsto_circlePartialSum`.
* Carleson–Hunt $L^p$ maximal theorem & corollaries:
  `carleson_hunt_eLpNorm_carlesonMaximalOperator_le`,
  `carleson_eLpNorm_two_carlesonMaximalOperator_le`, `carleson_hunt_eLpNorm_circlePartialSum_le`,
  `carleson_hunt_weakType_carlesonMaximalOperator`,
  `carleson_hunt_ae_carlesonMaximalOperator_lt_top`,
  `carleson_hunt_ae_tendsto_circlePartialSum`, `carleson_ae_tendsto_circlePartialSum_of_memLp_two`,
  `carleson_hunt_ae_tendsto_circlePartialSum_of_continuous`,
  `carleson_hunt_ae_tendsto_circlePartialSum_of_memLp_top`,
  `carleson_hunt_ae_tendsto_circlePartialSum_lp`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Finset NNReal Real Topology

namespace AddCircle

private lemma integrable_of_continuous {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ### 1. standard Lean axioms Definitions and API for the Carleson Maximal Operator -/

section CarlesonMaximalAPI

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Continuity of the `N`-th symmetric Fourier partial sum `circlePartialSum N f`. -/
@[fun_prop] theorem continuous_circlePartialSum (N : ℕ) (f : AddCircle T → ℂ) :
    Continuous (circlePartialSum N f) := by
  rw [circlePartialSum_def]; fun_prop

/-- Scalar homogeneity of `circlePartialSum N`. -/
@[simp] theorem circlePartialSum_const_smul (N : ℕ) (c : ℂ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    circlePartialSum N (fun y ↦ c * f y) x = c * circlePartialSum N f x := by
  simp only [circlePartialSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfc := fourierCoeff_const_smul f c k
  simp only [smul_eq_mul] at hfc; rw [show (fun y ↦ c * f y) = c • f from rfl, hfc]; ring

/-- Additivity of `circlePartialSum N` for Haar-integrable functions. -/
theorem circlePartialSum_add (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circlePartialSum N (f + g) x = circlePartialSum N f x + circlePartialSum N g x := by
  simp only [circlePartialSum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [congr_fun (fourierCoeff_add hf hg) k, Pi.add_apply, smul_add]

/-- Subtractivity of `circlePartialSum N` for Haar-integrable functions. -/
theorem circlePartialSum_sub (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circlePartialSum N (f - g) x = circlePartialSum N f x - circlePartialSum N g x := by
  rw [show f - g = f + (fun y ↦ (-1 : ℂ) * g y) by ext y; simp [sub_eq_add_neg],
    circlePartialSum_add N hf (hg.const_mul (-1)), circlePartialSum_const_smul]; ring

private lemma circlePartialSum_sum {ι : Type*} (N : ℕ) (s : Finset ι) (g : ι → AddCircle T → ℂ)
    (hg : ∀ i ∈ s, Integrable (g i) haarAddCircle) (x : AddCircle T) :
    circlePartialSum N (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, circlePartialSum N (g i) x := by
  classical
  suffices h : Integrable (fun y ↦ ∑ i ∈ s, g i y) haarAddCircle ∧
      circlePartialSum N (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, circlePartialSum N (g i) x from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by change circlePartialSum N (0 : AddCircle T → ℂ) x = 0; simp⟩
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hfn : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y := by
      ext y; simp [Finset.sum_insert ha]
    exact ⟨hfn ▸ ha_int.add hs_int, by
      rw [hfn, circlePartialSum_add N ha_int hs_int, hs_eq, Finset.sum_insert ha]⟩

/-- Almost-everywhere congruence for `circlePartialSum N`. -/
theorem circlePartialSum_congr_ae (N : ℕ) {f g : AddCircle T → ℂ}
    (hfg : f =ᵐ[haarAddCircle] g) (x : AddCircle T) :
    circlePartialSum N f x = circlePartialSum N g x := by
  simp only [circlePartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg (fourier k x • ·) (congr_fun (fourierCoeff_congr_ae hfg) k)

/-- Exact evaluation of `circlePartialSum N` on a Fourier monomial `fourier k`. -/
theorem circlePartialSum_fourier (N : ℕ) (k : ℤ) (x : AddCircle T) :
    circlePartialSum N (fourier k) x = if k.natAbs ≤ N then fourier k x else 0 := by
  simp only [circlePartialSum_apply, fourierCoeff_fourier, smul_eq_mul]
  by_cases hk : k.natAbs ≤ N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Pi.single_eq_of_ne hmk])
      (fun h ↦ absurd (Finset.mem_Icc.mpr (by omega)) h)]; simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [Pi.single_eq_of_ne (show m ≠ k from fun h ↦ by rw [h, Finset.mem_Icc] at hm; omega)]

/-- The **Carleson maximal operator** `C f x = ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ` on
`AddCircle T` with respect to normalized Haar measure `haarAddCircle`. -/
def carlesonMaximalOperator (f : AddCircle T → ℂ) (x : AddCircle T) : ℝ≥0∞ :=
  ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ

/-- Function-level definitional formula for `AddCircle.carlesonMaximalOperator`. -/
theorem carlesonMaximalOperator_def (f : AddCircle T → ℂ) :
    carlesonMaximalOperator f = fun x ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ := by rfl

/-- Pointwise evaluation formula for `AddCircle.carlesonMaximalOperator`. -/
@[grind =] theorem carlesonMaximalOperator_apply (f : AddCircle T → ℂ) (x : AddCircle T) :
    carlesonMaximalOperator f x = ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ := by rfl

/-- Every symmetric Fourier partial sum is bounded pointwise by `carlesonMaximalOperator`. -/
theorem le_carlesonMaximalOperator (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    ‖circlePartialSum N f x‖ₑ ≤ carlesonMaximalOperator f x :=
  le_iSup (fun n ↦ ‖circlePartialSum n f x‖ₑ) N

/-- Characterization of upper bounds on `carlesonMaximalOperator f x`. -/
theorem carlesonMaximalOperator_le_iff (f : AddCircle T → ℂ) (x : AddCircle T) (a : ℝ≥0∞) :
    carlesonMaximalOperator f x ≤ a ↔ ∀ N : ℕ, ‖circlePartialSum N f x‖ₑ ≤ a :=
  iSup_le_iff

@[simp, grind =] theorem carlesonMaximalOperator_zero (x : AddCircle T) :
    carlesonMaximalOperator (0 : AddCircle T → ℂ) x = 0 := by
  simp [carlesonMaximalOperator_apply]

/-- Positive homogeneity of `carlesonMaximalOperator` under complex scalar multiplication. -/
@[simp] theorem carlesonMaximalOperator_const_smul (c : ℂ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    carlesonMaximalOperator (c • f) x = ‖c‖ₑ * carlesonMaximalOperator f x := by
  simp only [carlesonMaximalOperator_apply]
  have hmul (N : ℕ) : ‖circlePartialSum N (c • f) x‖ₑ = ‖c‖ₑ * ‖circlePartialSum N f x‖ₑ := by
    change ‖circlePartialSum N (fun y ↦ c * f y) x‖ₑ = _
    rw [circlePartialSum_const_smul, eNorm_mul]
  simp_rw [hmul, ENNReal.mul_iSup]

/-- Subadditivity of `carlesonMaximalOperator` for Haar-integrable functions. -/
theorem carlesonMaximalOperator_add_le {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    carlesonMaximalOperator (f + g) x ≤
      carlesonMaximalOperator f x + carlesonMaximalOperator g x := by
  rw [carlesonMaximalOperator_le_iff]; intro N; rw [circlePartialSum_add N hf hg]
  exact (eNorm_add_le _ _).trans
    (add_le_add (le_carlesonMaximalOperator N f x) (le_carlesonMaximalOperator N g x))

/-- Almost-everywhere equal functions have identical `carlesonMaximalOperator` everywhere. -/
theorem carlesonMaximalOperator_congr_ae {f g : AddCircle T → ℂ}
    (hfg : f =ᵐ[haarAddCircle] g) (x : AddCircle T) :
    carlesonMaximalOperator f x = carlesonMaximalOperator g x := by
  simp only [carlesonMaximalOperator_apply]
  exact iSup_congr fun N ↦ congrArg eNorm (circlePartialSum_congr_ae N hfg x)

/-- Measurability of `carlesonMaximalOperator f` on `AddCircle T` for arbitrary `f`. -/
@[fun_prop] theorem measurable_carlesonMaximalOperator (f : AddCircle T → ℂ) :
    Measurable (carlesonMaximalOperator f) := by
  rw [carlesonMaximalOperator_def]
  exact Measurable.iSup fun N ↦ (continuous_circlePartialSum N f).measurable.eNorm

/-- On any Fourier monomial `fourier k`, `carlesonMaximalOperator (fourier k) x = 1`. -/
@[simp] theorem carlesonMaximalOperator_fourier (k : ℤ) (x : AddCircle T) :
    carlesonMaximalOperator (fourier k) x = 1 := by
  refine le_antisymm ?_ ?_
  · rw [carlesonMaximalOperator_le_iff]; intro N
    rw [circlePartialSum_fourier]; split_ifs <;> simp [fourier_apply]
  · have h := le_carlesonMaximalOperator k.natAbs (fourier k) x
    rw [circlePartialSum_fourier] at h; simpa [fourier_apply] using h

/-- On a constant function `fun _ ↦ c`, `carlesonMaximalOperator` equals `‖c‖ₑ`. -/
@[simp] theorem carlesonMaximalOperator_const (c : ℂ) (x : AddCircle T) :
    carlesonMaximalOperator (fun _ : AddCircle T ↦ c) x = ‖c‖ₑ := by
  rw [show (fun _ : AddCircle T ↦ c) = c • (fourier 0 : AddCircle T → ℂ) by ext; simp,
    carlesonMaximalOperator_const_smul, carlesonMaximalOperator_fourier, mul_one]

end CarlesonMaximalAPI

/-! ### 2. Base-Case (under standard Lean axioms) Witness Theorems -/

section BaseCaseWitnesses

variable {T : ℝ} [hT : Fact (0 < T)]

private theorem circlePartialSum_finset_sum (N : ℕ) (s : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    circlePartialSum N (fun y ↦ ∑ k ∈ s, c k * fourier k y) x =
      ∑ k ∈ s, if k.natAbs ≤ N then c k * fourier k x else 0 := by
  rw [circlePartialSum_sum N s _ fun k _ ↦ integrable_of_continuous (by fun_prop)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [circlePartialSum_const_smul, circlePartialSum_fourier]; split_ifs <;> simp

/-- Exact reproduction of trigonometric polynomials by `circlePartialSum N` once `N` exceeds the
maximum frequency `s.sup Int.natAbs`. -/
theorem circlePartialSum_eq_self_of_finset_sum (s : Finset ℤ) (c : ℤ → ℂ) {N : ℕ}
    (hN : s.sup Int.natAbs ≤ N) (x : AddCircle T) :
    circlePartialSum N (fun y ↦ ∑ k ∈ s, c k * fourier k y) x =
      ∑ k ∈ s, c k * fourier k x := by
  rw [circlePartialSum_finset_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.le_sup (f := Int.natAbs) hk).trans hN]

/-- Everywhere convergence of symmetric Fourier partial sums for every trigonometric polynomial. -/
theorem tendsto_circlePartialSum_of_finset_sum (s : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N (fun y ↦ ∑ k ∈ s, c k * fourier k y) x) atTop
      (𝓝 (∑ k ∈ s, c k * fourier k x)) :=
  tendsto_const_nhds.congr' <| eventually_atTop.mpr
    ⟨s.sup Int.natAbs, fun _ hN ↦ (circlePartialSum_eq_self_of_finset_sum s c hN x).symm⟩

/-- Pointwise Wiener-norm bound on `carlesonMaximalOperator` for trigonometric polynomials. -/
theorem carlesonMaximalOperator_finset_sum_le (s : Finset ℤ) (c : ℤ → ℂ) (x : AddCircle T) :
    carlesonMaximalOperator (fun y ↦ ∑ k ∈ s, c k * fourier k y) x ≤ ∑ k ∈ s, ‖c k‖ₑ := by
  rw [carlesonMaximalOperator_le_iff]; intro N; rw [circlePartialSum_finset_sum]
  refine (eNorm_sum_le s _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs <;> simp [eNorm_mul, fourier_apply]

/-- Uniform everywhere convergence of symmetric Fourier partial sums for every continuous function
in the Wiener algebra (`HasAbsSummableFourier f`). -/
theorem tendstoUniformly_circlePartialSum_of_hasAbsSummableFourier {f : C(AddCircle T, ℂ)}
    (hf : HasAbsSummableFourier (f : AddCircle T → ℂ)) :
    TendstoUniformly (fun N ↦ circlePartialSum N (f : AddCircle T → ℂ)) f atTop := by
  set a := (fourierSynthesisStarAlgEquiv T).symm ⟨f, (mem_wienerSubalgebra_iff f).mpr hf⟩
  have hsyn : fourierSynthesis T a = f := by
    simpa only [coe_fourierSynthesisStarAlgEquiv_apply] using congrArg
      (fun g : wienerSubalgebra T ↦ (g : C(AddCircle T, ℂ)))
      ((fourierSynthesisStarAlgEquiv T).apply_symm_apply ⟨f, (mem_wienerSubalgebra_iff f).mpr hf⟩)
  have hIcc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr <| by
      have := (Finset.le_sup (f := Int.natAbs) hk).trans hN; omega⟩
  rw [show (fun N ↦ circlePartialSum N (f : AddCircle T → ℂ)) =
      fun (N : ℕ) x ↦ (∑ k ∈ Finset.Icc (-(N : ℤ)) N, a.ofConv k • fourier (T := T) k) x by
    ext N x
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      circlePartialSum_apply, smul_eq_mul, a, ofConv_fourierSynthesisStarAlgEquiv_symm_apply,
      mul_comm]]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((hsyn ▸ hasSum_fourierSynthesis a).comp hIcc)

/-- Pointwise everywhere convergence of symmetric Fourier partial sums for Wiener-algebra
functions. -/
theorem tendsto_circlePartialSum_of_hasAbsSummableFourier {f : C(AddCircle T, ℂ)}
    (hf : HasAbsSummableFourier (f : AddCircle T → ℂ)) (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N (f : AddCircle T → ℂ) x) atTop (𝓝 (f x)) :=
  (tendstoUniformly_circlePartialSum_of_hasAbsSummableFourier hf).tendsto_at x

/-- Pointwise Wiener-norm bound on `carlesonMaximalOperator` for functions with an absolutely
summable Fourier series. -/
theorem carlesonMaximalOperator_le_tsum_of_hasAbsSummableFourier {f : AddCircle T → ℂ}
    (hf : HasAbsSummableFourier f) (x : AddCircle T) :
    carlesonMaximalOperator f x ≤ ENNReal.ofReal (∑' k : ℤ, ‖fourierCoeff f k‖) := by
  rw [carlesonMaximalOperator_le_iff]; intro N; rw [circlePartialSum_apply]
  refine (eNorm_sum_le _ _).trans <| (show ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ‖fourier k x • fourierCoeff f k‖ₑ =
      ENNReal.ofReal (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeff f k‖) by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [eNorm_smul, fourier_apply, eNorm_eq_nnNorm, Circle.nnNorm_coe, ENNReal.coe_one, one_mul,
        ofReal_norm]).le.trans <|
    ENNReal.ofReal_le_ofReal (((hasAbsSummableFourier_iff f).mp hf).sum_le_tsum _ fun _ _ ↦
      norm_nonneg _)

/-- Everywhere convergence of symmetric Fourier partial sums for every supercritical periodic
Sobolev function `u : TauCeti.CircleSobolev s ℂ` (`s > 1 / 2`) via Bernstein's Wiener embedding. -/
theorem tendsto_circlePartialSum_of_circleSobolev {s : ℝ} (hs : 1 / 2 < s)
    (u : TauCeti.CircleSobolev s ℂ) (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N (TauCeti.CircleSobolev.toContinuousMap T hs u) x)
      atTop (𝓝 (TauCeti.CircleSobolev.toContinuousMap T hs u x)) :=
  tendsto_circlePartialSum_of_hasAbsSummableFourier
    ((mem_wienerSubalgebra_iff _).mp (toContinuousMap_mem_wienerSubalgebra hs u)) x

/-- Concrete nontrivial witness under standard Lean axioms: the Fourier series of `e₁ + 2 e_{-2}`
converges
everywhere on `AddCircle T`. -/
theorem tendsto_circlePartialSum_fourier_witness (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N
      (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) x)
      atTop (𝓝 (fourier 1 x + (2 : ℂ) * fourier (-2) x)) := by
  let s : Finset ℤ := {1, -2}; let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else 2
  have heq : (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) =
      fun y ↦ ∑ k ∈ s, c k * fourier k y := by ext y; simp [s, c]
  rw [heq, congr_fun heq x]; exact tendsto_circlePartialSum_of_finset_sum s c x

/-- Concrete nontrivial (under standard Lean axioms) maximal bound for `e₁ + 2 e_{-2}` (`C(e₁ + 2
e_{-2}) ≤ 3`). -/
theorem carlesonMaximalOperator_fourier_witness_le (x : AddCircle T) :
    carlesonMaximalOperator (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) x ≤
      3 := by
  let s : Finset ℤ := {1, -2}; let c : ℤ → ℂ := fun k ↦ if k = 1 then 1 else 2
  have heq : (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) =
      fun y ↦ ∑ k ∈ s, c k * fourier k y := by ext y; simp [s, c]
  rw [heq]; refine (carlesonMaximalOperator_finset_sum_le s c x).trans_eq ?_
  simp only [s, c, Finset.sum_pair (by decide : (1 : ℤ) ≠ -2), ↓reduceIte,
    show (-2 : ℤ) ≠ 1 by decide, ← ofReal_norm, Complex.norm_ofNat]; norm_num

end BaseCaseWitnesses

/-! ### 3. Sharpness (under standard Lean axioms) and Endpoint Counterexamples -/

section SharpnessCounterexamples

variable {T : ℝ}

private lemma card_Icc_neg_nat (N : ℕ) :
    (#(Finset.Icc (-(N : ℤ)) N) : ℝ) = 2 * (N : ℝ) + 1 := by
  rw [Int.card_Icc, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]; push_cast; ring

private lemma norm_circleDirichletKernel_le (N : ℕ) (x : AddCircle T) :
    ‖circleDirichletKernel N x‖ ≤ 2 * (N : ℝ) + 1 := by
  rw [circleDirichletKernel_def]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
    simp [fourier_apply] : _ ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ)).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_neg_nat]

private def dirichletSign (N : ℕ) (x : AddCircle T) : ℂ :=
  if 0 ≤ (circleDirichletKernel N (-x)).re then 1 else -1

private lemma norm_dirichletSign (N : ℕ) (x : AddCircle T) : ‖dirichletSign N x‖ = 1 := by
  dsimp only [dirichletSign]; split_ifs <;> simp

private lemma measurable_dirichletSign (N : ℕ) : Measurable (dirichletSign (T := T) N) :=
  Measurable.ite (isClosed_le continuous_const (Complex.continuous_re.comp
    ((continuous_circleDirichletKernel N).comp continuous_neg))).measurableSet
    measurable_const measurable_const

variable [hT : Fact (0 < T)]

private lemma circlePartialSum_comp_sub_right (N : ℕ) (f : AddCircle T → ℂ) (a x : AddCircle T) :
    circlePartialSum N (fun y ↦ f (y - a)) x = circlePartialSum N f (x - a) := by
  simp only [circlePartialSum_apply, fourierCoeff_comp_sub_right, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show fourier k (x - a) = fourier k x * fourier (-k) a by
    rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add,
      Circle.coe_mul, smul_neg, neg_smul]]
  ring

private lemma norm_circlePartialSum_circleFejerKernel_sub_le {N M : ℕ} (hNM : N < M)
    (x : AddCircle T) :
    ‖circlePartialSum N (circleFejerKernel M) x - circleDirichletKernel N x‖ ≤
      (2 * (N : ℝ) + 1) * (N : ℝ) / (M : ℝ) := by
  have hM_pos : 0 < M := by omega
  rw [circlePartialSum_apply, circleDirichletKernel_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ (N : ℝ) / (M : ℝ)) fun k hk ↦ ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg_nat]; ring)
  rw [Finset.mem_Icc] at hk
  have hkM : |(k : ℝ)| ≤ (M : ℝ) := abs_le.mpr
    ⟨by exact_mod_cast (by omega : -(M : ℤ) ≤ k), by exact_mod_cast (by omega : k ≤ (M : ℤ))⟩
  have hkN : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  rw [fourierCoeff_circleFejerKernel hM_pos,
    max_eq_right (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hM_pos)).mpr hkM)),
    smul_eq_mul, show fourier k x * ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) - fourier k x =
      -(((|(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourier k x) by push_cast; ring,
    norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    fourier_apply, Circle.norm_coe, mul_one]
  exact div_le_div_of_nonneg_right hkN (by positivity)

private lemma integral_norm_circleFejerKernel_eq_one {M : ℕ} (hM : 0 < M) :
    ∫ x : AddCircle T, ‖circleFejerKernel M x‖ ∂haarAddCircle = 1 := by
  have hnorm (x : AddCircle T) : ‖circleFejerKernel M x‖ = (circleFejerKernel M x).re := by
    conv_lhs => rw [← ofReal_re_circleFejerKernel M x]
    rw [Complex.norm_real, Real.norm_of_nonneg (circleFejerKernel_re_nonneg M x)]
  simp_rw [hnorm]
  have hre : ∫ x : AddCircle T, (circleFejerKernel M x).re ∂haarAddCircle =
      (∫ x : AddCircle T, circleFejerKernel M x ∂haarAddCircle).re := by
    simpa using Complex.reCLM.integral_comp_comm
      (integrable_of_continuous (continuous_circleFejerKernel M))
  rw [hre, integral_circleFejerKernel hM, Complex.one_re]

private lemma not_exists_tendsto_of_carlesonMaximalOperator_eq_top {f : AddCircle T → ℂ}
    {x : AddCircle T} (hx : carlesonMaximalOperator f x = ∞) :
    ¬ ∃ y : ℂ, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 y) := by
  rintro ⟨y, hy⟩; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy 1 one_pos
  let B : ℝ := max (‖y‖ + 1) (∑ n ∈ Finset.range M, ‖circlePartialSum n f x‖)
  have hle (N : ℕ) : ‖circlePartialSum N f x‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    by_cases hNM : M ≤ N
    · have h1 := hM N hNM; rw [dist_eq_norm] at h1
      exact (by linarith [norm_sub_norm_le (circlePartialSum N f x) y] :
        ‖circlePartialSum N f x‖ ≤ ‖y‖ + 1).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun n ↦ ‖circlePartialSum n f x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hNM))).trans
        (le_max_right _ _)
  exact ENNReal.ofReal_ne_top (top_unique (hx ▸ (carlesonMaximalOperator_le_iff _ _ _).mpr hle))

private lemma integral_abs_sin_interval (k : ℕ) :
    ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| = 2 := by
  have hshift : ∫ u in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sin u| =
      ∫ v in (0 : ℝ)..Real.pi, |Real.sin (v + (k : ℝ) * Real.pi)| := by
    rw [show (((k + 1 : ℕ) : ℝ) * Real.pi) = Real.pi + (k : ℝ) * Real.pi by push_cast; ring]
    simpa [zero_add] using (intervalIntegral.integral_comp_add_right (fun u ↦ |Real.sin u|)
      ((k : ℝ) * Real.pi) (a := 0) (b := Real.pi)).symm
  have heq : ∫ v in (0 : ℝ)..Real.pi, |Real.sin (v + (k : ℝ) * Real.pi)| =
      ∫ v in (0 : ℝ)..Real.pi, Real.sin v := intervalIntegral.integral_congr fun v hv ↦ by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hv
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hv)]
  rw [hshift, heq, integral_sin]; norm_num

private lemma integral_norm_circleDirichletKernel_eq_two_div_mul (N : ℕ) :
    ∫ x : AddCircle T, ‖circleDirichletKernel N x‖ ∂haarAddCircle =
      (2 / T) * ∫ t in (0 : ℝ)..(T / 2), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
  have hcont : Continuous fun t : ℝ ↦ ‖circleDirichletKernel N (t : AddCircle T)‖ :=
    (continuous_circleDirichletKernel N).norm.comp (AddCircle.continuous_mk' T)
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.integral_preimage T 0 (fun x : AddCircle T ↦ ‖circleDirichletKernel N x‖),
    zero_add, ← intervalIntegral.integral_of_le hT.out.le,
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (T / 2)) (hcont.intervalIntegrable (T / 2) T)]
  have hsym : ∫ t in (T / 2)..T, ‖circleDirichletKernel N (t : AddCircle T)‖ =
      ∫ t in (0 : ℝ)..(T / 2), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ ‖circleDirichletKernel N (t : AddCircle T)‖) T (a := 0) (b := T / 2)
    rw [sub_zero, show T - T / 2 = T / 2 by ring] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show ((T - t : ℝ) : AddCircle T) = -((t : ℝ) : AddCircle T) by
      rw [show T - t = T + (-t) by ring, QuotientAddGroup.mk_add, AddCircle.coe_period, zero_add,
        QuotientAddGroup.mk_neg], circleDirichletKernel_neg]
  rw [hsym]; ring

private lemma sum_Icc_one_eq_range (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ :=
  Finset.sum_nbij (fun k ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ ha _ hb hab ↦ by dsimp only at hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
      rw [Finset.mem_coe, Finset.mem_range] at hk; omega)), by dsimp only; omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])

/-- **Lower bound on the Lebesgue constants** `L_N = ∫ ‖D_N‖`: for every `N : ℕ`,
`(4 / π^2) * ∑_{k = 1}^N k⁻¹ ≤ ∫ x, ‖circleDirichletKernel N x‖ ∂haarAddCircle`. -/
theorem four_div_pi_sq_mul_harmonic_le_integral_norm_circleDirichletKernel (N : ℕ) :
    (4 / Real.pi ^ 2) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤
      ∫ x : AddCircle T, ‖circleDirichletKernel N x‖ ∂haarAddCircle := by
  have hT_pos : 0 < T := hT.out
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [integral_norm_circleDirichletKernel_eq_two_div_mul, sum_Icc_one_eq_range]
  set M : ℝ := 2 * (N : ℝ) + 1; have hM_pos : 0 < M := by positivity
  set pts : ℕ → ℝ := fun k ↦ (k : ℝ) * T / M
  have hcont : Continuous fun t : ℝ ↦ ‖circleDirichletKernel N (t : AddCircle T)‖ :=
    (continuous_circleDirichletKernel N).norm.comp (AddCircle.continuous_mk' T)
  have hle_half : ∫ t in (0 : ℝ)..(pts N), ‖circleDirichletKernel N (t : AddCircle T)‖ ≤
      ∫ t in (0 : ℝ)..(T / 2), ‖circleDirichletKernel N (t : AddCircle T)‖ :=
    intervalIntegral.integral_mono_interval le_rfl (by simp only [pts]; positivity)
      (by simp only [pts, M]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hcont.intervalIntegrable 0 (T / 2))
  have hpiece (k : ℕ) (hk : k ∈ Finset.range N) :
      (2 * T / Real.pi ^ 2) * ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        ∫ t in (pts k)..(pts (k + 1)), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
    have hk_lt : k < N := Finset.mem_range.mp hk
    set c : ℝ := M / (Real.pi * ((k + 1 : ℕ) : ℝ))
    have hmono : ∫ t in (pts k)..(pts (k + 1)), c * |Real.sin (M * Real.pi * t / T)| ≤
        ∫ t in (pts k)..(pts (k + 1)), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
      refine intervalIntegral.integral_mono_ae_restrict
        (by simp only [pts]; gcongr; exact_mod_cast Nat.le_succ k)
        ((continuous_const.mul (by fun_prop)).intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) ?_
      filter_upwards [ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
        (ae_restrict_mem measurableSet_Ioo)] with t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (by simp only [pts]; positivity) ht.1
      have ht_lt : t < T / 2 := ht.2.trans_le (by
        simp only [pts, M]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_lt
        nlinarith)
      have harg_pos : 0 < Real.pi * t / T := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi * t / T) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos (by rw [div_lt_iff₀ hT_pos]; nlinarith [Real.pi_pos])
      have hsin_le : Real.sin (Real.pi * t / T) ≤ Real.pi * ((k + 1 : ℕ) : ℝ) / M :=
        (Real.sin_le harg_pos.le).trans <|
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.le Real.pi_pos.le)
            hT_pos.le).trans_eq (by simp only [pts]; field_simp [hT_pos.ne', hM_pos.ne'])
      rw [circleDirichletKernel_coe_of_sin_ne_zero N hsin_pos.ne', Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hsin_pos, le_div_iff₀ hsin_pos]
      exact (mul_le_mul_of_nonneg_left hsin_le (by positivity)).trans_eq <| by
        rw [show c * |Real.sin (M * Real.pi * t / T)| * (Real.pi * ((k + 1 : ℕ) : ℝ) / M) =
            |Real.sin (M * Real.pi * t / T)| by
          simp only [c]; field_simp [Real.pi_ne_zero, hM_pos.ne']]
    refine le_trans (le_of_eq ?_) hmono
    rw [intervalIntegral.integral_const_mul]; set α : ℝ := M * Real.pi / T
    have hα (j : ℕ) : α * pts j = (j : ℝ) * Real.pi := by
      simp only [α, pts]; field_simp [hT_pos.ne', hM_pos.ne']
    rw [show (fun t : ℝ ↦ |Real.sin (M * Real.pi * t / T)|) = fun t ↦ |Real.sin (α * t)| from
        funext fun _ ↦ by congr 2; simp only [α]; ring,
      intervalIntegral.integral_comp_mul_left (fun u ↦ |Real.sin u|) (by positivity : α ≠ 0),
      hα k, hα (k + 1), integral_abs_sin_interval k, smul_eq_mul]
    simp only [c, α]; field_simp [Real.pi_ne_zero, hM_pos.ne', hT_pos.ne']
  have hsum_le : (2 * T / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
      ∫ t in (0 : ℝ)..(T / 2), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
    have hsplit : ∑ k ∈ Finset.range N,
        ∫ t in (pts k)..(pts (k + 1)), ‖circleDirichletKernel N (t : AddCircle T)‖ =
        ∫ t in (0 : ℝ)..(pts N), ‖circleDirichletKernel N (t : AddCircle T)‖ := by
      simpa [pts] using intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hcont.intervalIntegrable (pts k) (pts (k + 1)))
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hpiece).trans (hsplit.le.trans hle_half)
  rw [show (4 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ =
    (2 / T) * ((2 * T / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹) by
    field_simp [hT_pos.ne', Real.pi_ne_zero]; ring]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

/-- **Divergence of the Lebesgue constants**: the $L^1$ norms of the Dirichlet kernels on
`AddCircle T` diverge to `+∞`. -/
theorem tendsto_integral_norm_circleDirichletKernel_atTop :
    Tendsto (fun N : ℕ ↦ ∫ x : AddCircle T, ‖circleDirichletKernel N x‖ ∂haarAddCircle)
      atTop atTop :=
  tendsto_atTop_mono four_div_pi_sq_mul_harmonic_le_integral_norm_circleDirichletKernel <|
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun N ↦ by
      rw [sum_Icc_one_eq_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div])
    |>.const_mul_atTop (by positivity : (0 : ℝ) < 4 / Real.pi ^ 2)

/-- **$p = 1$ sharpness (partial sums)**: symmetric Fourier partial sums are NOT uniformly bounded
on $L^1(\mathrm{AddCircle}\ T)$. -/
theorem not_exists_eLpNorm_one_circlePartialSum_le :
    ¬ ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f 1 haarAddCircle →
      ∀ N : ℕ, eLpNorm (circlePartialSum N f) 1 haarAddCircle ≤
        C * eLpNorm f 1 haarAddCircle := by
  rintro ⟨C, hC⟩
  have hbound (N : ℕ) :
      ∫ x : AddCircle T, ‖circleDirichletKernel N x‖ ∂haarAddCircle ≤ (C : ℝ) := by
    have hlim : Tendsto (fun M : ℕ ↦ (C : ℝ) + (2 * (N : ℝ) + 1) * (N : ℝ) / (M : ℝ))
        atTop (𝓝 (C : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (C : ℝ))).add
        ((tendsto_const_nhds (x := (2 * (N : ℝ) + 1) * (N : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop)
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨N + 1, fun M hM ↦ ?_⟩)
    have hK_int := integrable_of_continuous (continuous_circleFejerKernel (T := T) M)
    have hK_eLp : eLpNorm (circleFejerKernel (T := T) M) 1 haarAddCircle = 1 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hK_int,
        integral_norm_circleFejerKernel_eq_one (by omega), ENNReal.ofReal_one]
    have hle := hC (circleFejerKernel M)
      ((continuous_circleFejerKernel M).memLp_of_hasCompactSupport (.of_compactSpace _)) N
    rw [hK_eLp, mul_one,
      eLpNorm_one_eq_lintegral_eNorm (continuous_circlePartialSum N _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm
        (integrable_of_continuous (continuous_circlePartialSum N _)),
      ← ENNReal.ofReal_coe_nnreal] at hle
    have hC' := (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hle
    have hint2 := integrable_of_continuous (continuous_circlePartialSum N
      (circleFejerKernel (T := T) M)).norm
    have hint_le := integral_mono
      (integrable_of_continuous (continuous_circleDirichletKernel N).norm)
      (hint2.add (integrable_const ((2 * (N : ℝ) + 1) * (N : ℝ) / (M : ℝ)))) fun x ↦ by
        simp only [Pi.add_apply]
        have hd := norm_circlePartialSum_circleFejerKernel_sub_le (T := T) (by omega : N < M) x
        rw [norm_sub_rev] at hd
        linarith [norm_sub_norm_le (circleDirichletKernel N x)
          (circlePartialSum N (circleFejerKernel M) x)]
    simp only [Pi.add_apply] at hint_le
    rw [integral_add hint2 (integrable_const _), integral_const] at hint_le
    simp only [probReal_univ, one_smul] at hint_le; linarith
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_integral_norm_circleDirichletKernel_atTop (T := T)) ((C : ℝ) + 1)).exists
  linarith [hbound N]

/-- **$p = 1$ sharpness (Carleson maximal operator)**: Hunt's $L^p$ maximal bound fails at
`p = 1`. -/
theorem not_exists_eLpNorm_one_carlesonMaximalOperator_le :
    ¬ ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f 1 haarAddCircle →
      eLpNorm (carlesonMaximalOperator f) 1 haarAddCircle ≤
        C * eLpNorm f 1 haarAddCircle := fun ⟨C, hC⟩ ↦
  not_exists_eLpNorm_one_circlePartialSum_le (T := T) ⟨C, fun f hf N ↦
    (eLpNorm_mono_eNorm (continuous_circlePartialSum N f).aestronglyMeasurable fun x ↦ by
      simpa only [eNorm_eq_self] using le_carlesonMaximalOperator N f x).trans (hC f hf)⟩

private lemma circlePartialSum_dirichletSign_zero (N : ℕ) :
    circlePartialSum N (dirichletSign (T := T) N) 0 =
      ((∫ y : AddCircle T, ‖circleDirichletKernel N y‖ ∂haarAddCircle : ℝ) : ℂ) := by
  have hint : Integrable (dirichletSign (T := T) N) haarAddCircle :=
    Integrable.of_bound (measurable_dirichletSign N).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (norm_dirichletSign N x).le)
  rw [circlePartialSum_eq_circleConv N hint 0, circleConv_apply]
  refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans integral_ofReal
  simp only [zero_sub, smul_eq_mul, dirichletSign, neg_neg]
  split_ifs with h
  · rw [mul_one, ← ofReal_re_circleDirichletKernel N y, Complex.norm_real,
      Real.norm_of_nonneg h]; rfl
  · push Not at h
    rw [mul_neg, mul_one, ← ofReal_re_circleDirichletKernel N y, ← Complex.ofReal_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]; rfl

/-- **$p = \infty$ sharpness**: Hunt's $L^p$ maximal bound fails at `p = ∞`. -/
theorem not_exists_eLpNorm_top_carlesonMaximalOperator_le :
    ¬ ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f ∞ haarAddCircle →
      eLpNorm (carlesonMaximalOperator f) ∞ haarAddCircle ≤
        C * eLpNorm f ∞ haarAddCircle := by
  rintro ⟨C, hC⟩
  have hbound (N : ℕ) :
      ∫ y : AddCircle T, ‖circleDirichletKernel N y‖ ∂haarAddCircle ≤ (C : ℝ) := by
    have hmem : MemLp (dirichletSign (T := T) N) ∞ haarAddCircle :=
      memLp_top_of_bound (measurable_dirichletSign N).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ (norm_dirichletSign N x).le)
    have htop1 : eLpNorm (dirichletSign (T := T) N) ∞ haarAddCircle ≤ 1 := by
      simpa using eLpNorm_le_of_ae_bound (p := ∞) (C := 1) hmem.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_dirichletSign N x).le)
    have hleC : eLpNorm (circlePartialSum N (dirichletSign (T := T) N)) ∞ haarAddCircle ≤ C :=
      (eLpNorm_mono_eNorm (continuous_circlePartialSum N _).aestronglyMeasurable fun x ↦ by
        simpa only [eNorm_eq_self] using le_carlesonMaximalOperator N _ x).trans
        ((hC _ hmem).trans (by simpa using mul_le_mul_right htop1 (C : ℝ≥0∞)))
    have hpt : ‖circlePartialSum N (dirichletSign (T := T) N) 0‖ₑ ≤ C := by
      by_contra hgt; push Not at hgt
      have hpos := (isOpen_lt continuous_const (continuous_circlePartialSum N
        (dirichletSign (T := T) N)).eNorm).measure_pos haarAddCircle ⟨0, hgt⟩
      rw [eLpNorm_exponent_top (continuous_circlePartialSum N _).aestronglyMeasurable] at hleC
      have hae := (ae_le_eLpNormEssSup (f := circlePartialSum N (dirichletSign N))).mono
        fun _ hx ↦ hx.trans hleC
      rw [ae_iff] at hae; exact hpos.ne' (by simpa only [not_le] using hae)
    rw [circlePartialSum_dirichletSign_zero, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_coe_nnreal] at hpt
    exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hpt
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_integral_norm_circleDirichletKernel_atTop (T := T)) ((C : ℝ) + 1)).exists
  linarith [hbound N]

private def partialSumZeroCLM (N : ℕ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ circlePartialSum N (f : AddCircle T → ℂ) 0
      map_add' := fun f g ↦ circlePartialSum_add N (integrable_of_continuous f.continuous)
        (integrable_of_continuous g.continuous) 0
      map_smul' := fun c f ↦ circlePartialSum_const_smul N c (f : AddCircle T → ℂ) 0 }
    (2 * (N : ℝ) + 1) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [circlePartialSum_apply]
      refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, card_Icc_neg_nat])
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, fourierCoeff]
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact f.norm_coe_le_norm x)).trans_eq (by simp)

private lemma integral_norm_circleDirichletKernel_le_opNorm_partialSumZeroCLM (N : ℕ) :
    ∫ y : AddCircle T, ‖circleDirichletKernel N y‖ ∂haarAddCircle ≤
      ‖partialSumZeroCLM (T := T) N‖ := by
  set fN : AddCircle T → ℂ := dirichletSign (T := T) N
  have hfN_mem : MemLp fN 1 haarAddCircle :=
    (memLp_top_of_bound (measurable_dirichletSign N).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (norm_dirichletSign N x).le)).mono_exponent le_top
  have hfN_int : Integrable fN haarAddCircle := hfN_mem.integrable le_rfl
  let g : ℕ → C(AddCircle T, ℂ) := fun M ↦ ⟨circleCesaroMean M fN, continuous_circleCesaroMean M fN⟩
  have hg_norm (M : ℕ) : ‖g M‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    change ‖circleCesaroMean M fN x‖ ≤ 1; rw [circleCesaroMean_eq_circleConv M hfN_int x]
    refine (norm_circleConv_le_of_norm_le
      (integrable_of_continuous (continuous_circleFejerKernel M))
      (fun y ↦ (norm_dirichletSign N y).le) x).trans ?_
    rw [mul_one]; rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · exact (integral_norm_circleFejerKernel_eq_one hM).le
  have hlim_L1 : Tendsto (fun M ↦ ∫ y, ‖(g M : AddCircle T → ℂ) y - fN y‖ ∂haarAddCircle)
      atTop (𝓝 0) := by
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_eLpNorm_circleCesaroMean_sub (T := T) le_rfl ENNReal.one_ne_top hfN_mem)
    simpa only [ENNReal.toReal_zero] using hto.congr fun M ↦ by
      have hsub := (integrable_of_continuous (continuous_circleCesaroMean M fN)).sub hfN_int
      rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl
  have hsub_zero : Tendsto
      (fun M ↦ ‖partialSumZeroCLM (T := T) N (g M) - circlePartialSum N fN 0‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_)
      (by simpa using hlim_L1.const_mul (2 * (N : ℝ) + 1))
    have hg_int := integrable_of_continuous (g M).continuous
    change ‖circlePartialSum N (g M : AddCircle T → ℂ) 0 - circlePartialSum N fN 0‖ ≤ _
    rw [← circlePartialSum_sub N hg_int hfN_int,
      circlePartialSum_eq_circleConv N (hg_int.sub hfN_int), circleConv_apply]
    refine (norm_integral_le_of_norm_le
      (((hg_int.sub hfN_int).norm.comp_neg).const_mul (2 * (N : ℝ) + 1))
      (Eventually.of_forall fun y ↦ by
        simp only [zero_sub, norm_smul, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (norm_circleDirichletKernel_le N y)
          (norm_nonneg _))).trans_eq ?_
    rw [integral_const_mul, integral_neg_eq_self (fun a ↦ ‖(⇑(g M) - fN) a‖)]; rfl
  refine le_of_tendsto (by
    simpa [fN, circlePartialSum_dirichletSign_zero, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using
      (tendsto_iff_norm_sub_tendsto_zero.mpr hsub_zero).norm) (Eventually.of_forall fun M ↦
    ((partialSumZeroCLM (T := T) N).le_opNorm (g M)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hg_norm M)))

/-- **du Bois-Reymond's divergence theorem (maximal form)**: there exists a continuous function
`f : C(AddCircle T, ℂ)` whose Carleson maximal operator is `∞` at `0`. -/
theorem exists_continuous_carlesonMaximalOperator_zero_eq_top :
    ∃ f : C(AddCircle T, ℂ), carlesonMaximalOperator (f : AddCircle T → ℂ) 0 = ∞ := by
  by_contra hall; push Not at hall
  have hbdd := banach_steinhaus_iSup_nnNorm (g := partialSumZeroCLM (T := T)) fun f ↦ by
    change ⨆ n : ℕ, (‖circlePartialSum n (f : AddCircle T → ℂ) 0‖₊ : ℝ≥0∞) < ∞
    simpa only [← eNorm_eq_nnNorm, ← carlesonMaximalOperator_apply, lt_top_iff_ne_top] using hall f
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_integral_norm_circleDirichletKernel_atTop (T := T))
    ((⨆ n : ℕ, (‖partialSumZeroCLM (T := T) n‖₊ : ℝ≥0∞)).toReal + 1)).exists
  have hreal : ‖partialSumZeroCLM (T := T) N‖ ≤
      (⨆ n : ℕ, (‖partialSumZeroCLM (T := T) n‖₊ : ℝ≥0∞)).toReal := by
    simpa using ENNReal.toReal_mono hbdd.ne
      (le_iSup (fun n : ℕ ↦ (‖partialSumZeroCLM (T := T) n‖₊ : ℝ≥0∞)) N)
  linarith [integral_norm_circleDirichletKernel_le_opNorm_partialSumZeroCLM (T := T) N]

/-- **du Bois-Reymond's divergence theorem**: there exists `f : C(AddCircle T, ℂ)` whose symmetric
Fourier partial sums diverge at `0`, showing that almost-everywhere convergence in the
Carleson–Hunt theorem cannot be upgraded to everywhere convergence even for continuous functions. -/
theorem exists_continuous_not_tendsto_circlePartialSum_zero :
    ∃ f : C(AddCircle T, ℂ),
      ¬ ∃ y : ℂ, Tendsto (fun N ↦ circlePartialSum N (f : AddCircle T → ℂ) 0) atTop (𝓝 y) :=
  let ⟨f, hf⟩ := exists_continuous_carlesonMaximalOperator_zero_eq_top (T := T)
  ⟨f, not_exists_tendsto_of_carlesonMaximalOperator_eq_top hf⟩

/-! #### Kolmogorov's $L^1$ Almost-Everywhere Divergent Fourier Series (Kahane's Proof) -/

private lemma exists_zlinindep_in_Ioo {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ j, a j < b j) :
    ∃ t : Fin m → ℝ, (∀ j, t j ∈ Set.Ioo (a j) (b j)) ∧
      ∀ (k₀ : ℤ) (k : Fin m → ℤ),
        (k₀ : ℝ) * T + ∑ j, (k j : ℝ) * t j = 0 → k₀ = 0 ∧ k = 0 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun k₀ k h ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    exact ⟨by exact_mod_cast (mul_eq_zero.mp h).resolve_right hT.out.ne', Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨t, ht_mem, ht_ind⟩ :=
      ih (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc) (fun j ↦ hab j.castSucc)
    have hne : (Set.Ioo (a (Fin.last m)) (b (Fin.last m)) \
        Set.range fun p : ℚ × (Fin m → ℚ) ↦ (p.1 : ℝ) * T + ∑ j, (p.2 j : ℝ) * t j).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have hcnt := (Set.countable_range _).mono h
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (hab (Fin.last m))] at hcnt
      exact hcnt.not_gt Cardinal.aleph0_lt_continuum
    obtain ⟨r, hr_Ioo, hr_notS⟩ := hne
    refine ⟨Fin.snoc t r,
      fun j ↦ Fin.lastCases (by simpa using hr_Ioo) (fun i ↦ by simpa using ht_mem i) j,
      fun k₀ k hsum ↦ ?_⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hsum; simp_rw [Fin.snoc_castSucc] at hsum
    by_cases hkl : k (Fin.last m) = 0
    · rw [hkl, Int.cast_zero, zero_mul, add_zero] at hsum
      obtain ⟨hk₀, hk'⟩ := ht_ind k₀ (fun i ↦ k i.castSucc) hsum
      exact ⟨hk₀, funext fun j ↦ Fin.lastCases hkl (fun i ↦ congr_fun hk' i) j⟩
    · exfalso; refine hr_notS ⟨(-(k₀ : ℚ) / (k (Fin.last m) : ℚ),
        fun i ↦ -(k i.castSucc : ℚ) / (k (Fin.last m) : ℚ)), ?_⟩
      push_cast
      have h1 : r = (-(k₀ : ℝ) * T - ∑ i, (k i.castSucc : ℝ) * t i) / (k (Fin.last m) : ℝ) :=
        eq_div_of_mul_eq (Int.cast_ne_zero.mpr hkl) (by linarith)
      rw [h1, sub_div, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma sin_ne_zero_of_zlinindep {n : ℕ} {t : Fin n → ℝ} {s : ℝ}
    (hs : ∀ (k₀ : ℤ) (k : Fin n → ℤ),
      (k₀ : ℝ) * T + ∑ j, (k j : ℝ) * (s - t j) = 0 → k₀ = 0 ∧ k = 0) (j : Fin n) :
    Real.sin (Real.pi * (s - t j) / T) ≠ 0 := by
  intro h0; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  have hrel : ((-m : ℤ) : ℝ) * T +
      ∑ i : Fin n, ((Pi.single (M := fun _ : Fin n ↦ ℤ) j 1 i : ℤ) : ℝ) * (s - t i) = 0 := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun h ↦ absurd (Finset.mem_univ j) h), Pi.single_eq_same, Int.cast_one, one_mul,
      Int.cast_neg]
    have h1 := congrArg (· * T) hm; rw [div_mul_cancel₀ _ hT.out.ne'] at h1
    apply mul_left_cancel₀ Real.pi_ne_zero; linarith
  have := congr_fun (hs (-m) (Pi.single j 1) hrel).2 j; simp at this

private lemma sin_two_pi_div_ge_of_dist {a r : ℝ} (ha : a ≠ 0)
    (hr : dist (r : UnitAddCircle)
      (((if 0 < a then (1 / 4 : ℝ) else (3 / 4 : ℝ)) : ℝ) : UnitAddCircle) < 1 / 12) :
    (2 * |a|)⁻¹ ≤ Real.sin (2 * Real.pi * r) / a := by
  let x : ℝ := if 0 < a then r else r - 1 / 2
  have hx : dist (x : UnitAddCircle) (((1 / 4 : ℝ) : UnitAddCircle)) < 1 / 12 := by
    by_cases hpos : 0 < a
    · simpa only [x, hpos, ↓reduceIte] using hr
    · have heq : ((r - 1 / 2 : ℝ) : UnitAddCircle) - (((1 / 4 : ℝ) : UnitAddCircle)) =
          (r : UnitAddCircle) - (((3 / 4 : ℝ) : UnitAddCircle)) := by
        simp only [← QuotientAddGroup.mk_sub]; congr 1; ring
      simpa only [x, hpos, ↓reduceIte, dist_eq_norm, heq] using hr
  obtain ⟨u, hu_coe, hu_abs⟩ := exists_coe_eq_and_abs_eq_norm ((x - 1 / 4 : ℝ) : UnitAddCircle)
  have hu_lt : |u| < 1 / 12 := by
    rw [hu_abs]; simpa only [dist_eq_norm, QuotientAddGroup.mk_sub] using hx
  obtain ⟨k, hk⟩ : (x - 1 / 4) - u ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hu_coe.symm
  have hge : (1 / 2 : ℝ) ≤ Real.sin (2 * Real.pi * x) := by
    have hx_eq : x = (k : ℝ) + 1 / 4 + u := by simp only [zsmul_eq_mul, mul_one] at hk; linarith
    rw [hx_eq, show 2 * Real.pi * ((k : ℝ) + 1 / 4 + u) =
        (2 * Real.pi * u + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two, ← Real.cos_abs,
      ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  by_cases hpos : 0 < a
  · simp only [x, hpos, ↓reduceIte] at hge
    rw [abs_of_pos hpos, inv_eq_one_div, le_div_iff₀ hpos]
    have : 1 / (2 * a) * a = 1 / 2 := by field_simp [hpos.ne']
    linarith
  · have hneg : a < 0 := lt_of_le_of_ne (not_lt.mp hpos) ha
    simp only [x, hpos, ↓reduceIte, show 2 * Real.pi * (r - 1 / 2) = 2 * Real.pi * r - Real.pi by
      ring, Real.sin_sub_pi] at hge
    rw [abs_of_neg hneg, inv_eq_one_div, le_div_iff_of_neg hneg]
    have : 1 / (2 * -a) * a = -(1 / 2) := by field_simp [hneg.ne]
    linarith

private lemma exists_dirichlet_avg_ge_of_nonresonant {n : ℕ} (t : Fin n → ℝ)
    {s : ℝ} (hs : ∀ (k₀ : ℤ) (k : Fin n → ℤ),
      (k₀ : ℝ) * T + ∑ j, (k j : ℝ) * (s - t j) = 0 → k₀ = 0 ∧ k = 0) :
    ∃ N : ℕ, (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, |Real.sin (Real.pi * (s - t j) / T)|⁻¹ ≤
      ‖(((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n,
        circleDirichletKernel N (((s - t j : ℝ) : AddCircle T))‖ := by
  have hT_pos : 0 < T := hT.out
  let ν : Fin (n + 1) → ℝ := Fin.cons 1 (fun j ↦ (s - t j) / T)
  let θ : Fin (n + 1) → ℝ := Fin.cons 0 (fun j ↦ (s - t j) / (2 * T))
  have hsin_ne := sin_ne_zero_of_zlinindep (T := T) hs
  have hdense := (TauCeti.AddCircle.denseRange_coe_add_mul_iff one_ne_zero θ ν).mpr fun k hk ↦ by
    rw [Fin.sum_univ_succ] at hk; simp only [ν, Fin.cons_zero, Fin.cons_succ, mul_one] at hk
    have hmul : (k 0 : ℝ) * T + ∑ j : Fin n, (k j.succ : ℝ) * (s - t j) = 0 := by
      have := congrArg (· * T) hk; simp only [add_mul, Finset.sum_mul, zero_mul] at this
      rw [← this]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hT_pos.ne']
    obtain ⟨hk0, hks⟩ := hs (k 0) (fun j ↦ k j.succ) hmul
    exact funext fun i ↦ Fin.cases hk0 (fun j ↦ congr_fun hks j) i
  let y : Fin (n + 1) → UnitAddCircle := Fin.cons 0 fun j ↦
    (((if 0 < Real.sin (Real.pi * (s - t j) / T) then (1 / 4 : ℝ) else (3 / 4 : ℝ)) : ℝ) :
      UnitAddCircle)
  set S : ℝ := 1 + ∑ j : Fin n, |(s - t j) / T|
  have hS_ge : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  set δ : ℝ := (25 * S)⁻¹
  have hδ_lt : δ < 1 / 24 := by
    simp only [δ]; rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨_, ⟨τ, rfl⟩, hτ⟩ := Metric.mem_closure_iff.mp (hdense y) δ (by positivity)
  have hτ_coord (i : Fin (n + 1)) : dist (((θ i + ν i * τ : ℝ) : UnitAddCircle)) (y i) < δ :=
    lt_of_le_of_lt (dist_le_pi_dist (fun i ↦ ((θ i + ν i * τ : ℝ) : UnitAddCircle)) y i)
      (by rwa [dist_comm])
  obtain ⟨u, hu_coe, hu_abs⟩ := exists_coe_eq_and_abs_eq_norm (τ : UnitAddCircle)
  obtain ⟨m, hm⟩ : τ - u ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hu_coe.symm
  have hτm : |τ - (m : ℝ)| < δ := by
    have hu_lt : |u| < δ := by rw [hu_abs]; simpa [dist_eq_norm, θ, ν, y] using hτ_coord 0
    simp only [zsmul_eq_mul, mul_one] at hm; rwa [show τ - (m : ℝ) = u by linarith]
  have hsin_m (j : Fin n) : (2 * |Real.sin (Real.pi * (s - t j) / T)|)⁻¹ ≤
      Real.sin ((2 * (m : ℝ) + 1) * Real.pi * (s - t j) / T) /
        Real.sin (Real.pi * (s - t j) / T) := by
    set r : ℝ := θ j.succ + ν j.succ * (m : ℝ)
    have hprod_le : |ν j.succ| * |τ - (m : ℝ)| ≤ 1 / 25 := by
      have hle_sum : |ν j.succ| ≤ S := by
        simpa only [ν, Fin.cons_succ, S] using
          (Finset.single_le_sum (f := fun i : Fin n ↦ |(s - t i) / T|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
      exact (mul_le_mul hle_sum hτm.le (abs_nonneg _) (by positivity)).trans_eq
        (by simp only [δ]; field_simp)
    have hstep1 : dist (r : UnitAddCircle) (((θ j.succ + ν j.succ * τ : ℝ) : UnitAddCircle)) ≤
        1 / 25 := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
        show r - (θ j.succ + ν j.succ * τ) = -(ν j.succ * (τ - (m : ℝ))) by simp only [r]; ring]
      have habs : |-(ν j.succ * (τ - (m : ℝ)))| ≤ 1 / 25 := by rwa [abs_neg, abs_mul]
      rwa [(AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).mpr (by rw [abs_one]; linarith)]
    rw [show (2 * (m : ℝ) + 1) * Real.pi * (s - t j) / T = 2 * Real.pi * r by
      simp only [r, θ, ν, Fin.cons_succ]; ring]
    exact sin_two_pi_div_ge_of_dist (hsin_ne j) (by
      simpa [y] using (dist_triangle (r : UnitAddCircle)
        (((θ j.succ + ν j.succ * τ : ℝ) : UnitAddCircle)) (y j.succ)).trans_lt
        (by linarith [hτ_coord j.succ]))
  let N : ℕ := if 0 ≤ m then m.toNat else (-m - 1).toNat
  refine ⟨N, le_trans ?_ (Complex.abs_re_le_norm _)⟩
  have hsum_ge : (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, |Real.sin (Real.pi * (s - t j) / T)|⁻¹ ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, Real.sin ((2 * (m : ℝ) + 1) * Real.pi * (s - t j) / T) /
        Real.sin (Real.pi * (s - t j) / T) := by
    rw [show (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, |Real.sin (Real.pi * (s - t j) / T)|⁻¹ =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (2 * |Real.sin (Real.pi * (s - t j) / T)|)⁻¹ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hsin_m j) (by positivity)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    show ∑ j : Fin n, (circleDirichletKernel N ((s - t j : ℝ) : AddCircle T)).re =
      ∑ j : Fin n, Real.sin ((2 * (N : ℝ) + 1) * Real.pi * (s - t j) / T) /
        Real.sin (Real.pi * (s - t j) / T) from Finset.sum_congr rfl fun j _ ↦ by
      rw [circleDirichletKernel_coe_of_sin_ne_zero N (hsin_ne j), Complex.ofReal_re]]
  by_cases hm0 : 0 ≤ m
  · have hN : (2 * (N : ℝ) + 1) = 2 * (m : ℝ) + 1 := by
      simp only [N, hm0, ↓reduceIte]; exact_mod_cast (by omega : 2 * m.toNat + 1 = 2 * m + 1)
    simp_rw [hN]; exact hsum_ge.trans (le_abs_self _)
  · have hN : (2 * (N : ℝ) + 1) = -(2 * (m : ℝ) + 1) := by
      simp only [N, hm0, ↓reduceIte]
      exact_mod_cast (by omega : (2 * ((-m - 1).toNat : ℤ) + 1) = -(2 * m + 1))
    simp_rw [hN, neg_mul, neg_div, Real.sin_neg, neg_div, Finset.sum_neg_distrib, mul_neg, abs_neg]
    exact hsum_ge.trans (le_abs_self _)

private lemma harmonic_le_sum_inv_abs_sin {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht : ∀ j : Fin n, t j ∈ Set.Ioo ((j : ℝ) * T / n - T / (4 * n))
      ((j : ℝ) * T / n + T / (4 * n)))
    (s : ℝ) (hsin : ∀ j : Fin n, Real.sin (Real.pi * (s - t j) / T) ≠ 0) :
    (2 * Real.pi)⁻¹ * ∑ r ∈ Finset.range (n / 2), ((r : ℝ) + 2)⁻¹ ≤
      (2 * (n : ℝ))⁻¹ * ∑ j : Fin n, |Real.sin (Real.pi * (s - t j) / T)|⁻¹ := by
  have hT_pos : 0 < T := hT.out; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set q : ℤ := ⌊s / T⌋; set s' : ℝ := s - (q : ℝ) * T
  have hs'_0 : 0 ≤ s' := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (s / T)) hT_pos.le
    rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
  have hs'_T : s' < T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (s / T)) hT_pos
    rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith
  have habs_sin (j : Fin n) :
      |Real.sin (Real.pi * (s - t j) / T)| = |Real.sin (Real.pi * (s' - t j) / T)| := by
    rw [show Real.pi * (s - t j) / T = Real.pi * (s' - t j) / T + (q : ℝ) * Real.pi by
        simp only [s']; field_simp [hT_pos.ne']; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  simp_rw [habs_sin]; set k : ℕ := ⌊s' * (n : ℝ) / T⌋₊
  have hk_lt : k < n := (Nat.floor_lt (by positivity)).mpr <|
    (div_lt_iff₀ hT_pos).mpr (by linarith [mul_lt_mul_of_pos_right hs'_T hn_pos])
  have hk_le : (k : ℝ) * T / n ≤ s' := (div_le_iff₀ hn_pos).mpr <| by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le (a := s' * (n : ℝ) / T) (by positivity))
      hT_pos.le
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
  have hk_gt : s' < ((k : ℝ) + 1) * T / n := (lt_div_iff₀ hn_pos).mpr <| by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s' * (n : ℝ) / T)) hT_pos
    rwa [div_mul_cancel₀ _ hT_pos.ne'] at this
  have hterm (j : Fin n) (r : ℕ) (hr : |(k : ℝ) - (j : ℝ)| ≤ (r : ℝ)) :
      (n : ℝ) / (Real.pi * ((r : ℝ) + 2)) ≤ |Real.sin (Real.pi * (s' - t j) / T)|⁻¹ := by
    have hdist : |s' - t j| ≤ ((r : ℝ) + 2) * T / n := by
      have h1 : |s' - (k : ℝ) * T / n| ≤ T / n := by
        rw [abs_of_nonneg (sub_nonneg.mpr hk_le)]
        linarith [show ((k : ℝ) + 1) * T / n = (k : ℝ) * T / n + T / n by ring]
      have h2 : |(j : ℝ) * T / n - t j| ≤ T / (4 * n) :=
        abs_le.mpr ⟨by linarith [(ht j).2], by linarith [(ht j).1]⟩
      have h3 : |(k : ℝ) * T / n - (j : ℝ) * T / n| ≤ (r : ℝ) * T / n := by
        rw [show (k : ℝ) * T / n - (j : ℝ) * T / n = ((k : ℝ) - (j : ℝ)) * (T / n) by ring,
          abs_mul, abs_of_pos (div_pos hT_pos hn_pos)]
        exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq (by ring)
      have h4 : T / (4 * n) ≤ T / n := div_le_div_of_nonneg_left hT_pos.le hn_pos (by linarith)
      have htri : |s' - t j| ≤ |s' - (k : ℝ) * T / n| + |(k : ℝ) * T / n - (j : ℝ) * T / n| +
          |(j : ℝ) * T / n - t j| := by
        rw [show s' - t j = (s' - (k : ℝ) * T / n) + ((k : ℝ) * T / n - (j : ℝ) * T / n) +
            ((j : ℝ) * T / n - t j) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith [show ((r : ℝ) + 2) * T / n = (r : ℝ) * T / n + T / n + T / n by ring]
    have hsin_le : |Real.sin (Real.pi * (s' - t j) / T)| ≤ Real.pi * ((r : ℝ) + 2) / n := by
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT_pos]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist Real.pi_pos.le)
        hT_pos.le).trans_eq (by field_simp [hT_pos.ne'])
    rw [div_le_iff₀ (by positivity), inv_eq_one_div,
      show 1 / |Real.sin (Real.pi * (s' - t j) / T)| * (Real.pi * ((r : ℝ) + 2)) =
        Real.pi * ((r : ℝ) + 2) / |Real.sin (Real.pi * (s' - t j) / T)| by ring,
      le_div_iff₀ (by rw [← habs_sin j]; exact abs_pos.mpr (hsin j))]
    have := mul_le_mul_of_nonneg_left hsin_le hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hsum_inj (f : ℕ → Fin n) (hf_inj : Set.InjOn f (Finset.range (n / 2)))
      (hf_dist : ∀ r ∈ Finset.range (n / 2), |(k : ℝ) - ((f r : ℕ) : ℝ)| ≤ (r : ℝ)) :
      ∑ r ∈ Finset.range (n / 2), (n : ℝ) / (Real.pi * ((r : ℝ) + 2)) ≤
        ∑ j : Fin n, |Real.sin (Real.pi * (s' - t j) / T)|⁻¹ :=
    (Finset.sum_le_sum fun r hr ↦ hterm (f r) r (hf_dist r hr)).trans <|
      (Finset.sum_image (f := fun j : Fin n ↦ |Real.sin (Real.pi * (s' - t j) / T)|⁻¹)
        hf_inj).symm.le.trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ inv_nonneg.mpr (abs_nonneg _))
  have hmain : ∑ r ∈ Finset.range (n / 2), (n : ℝ) / (Real.pi * ((r : ℝ) + 2)) ≤
      ∑ j : Fin n, |Real.sin (Real.pi * (s' - t j) / T)|⁻¹ := by
    by_cases hk_half : k < n / 2
    · refine hsum_inj (fun r ↦ if h : k + r < n then ⟨k + r, h⟩ else ⟨0, hn⟩)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          have h1 : k + r₁ < n := by omega
          have h2 : k + r₂ < n := by omega
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at h; omega)
        (fun r hr ↦ by
          rw [Finset.mem_range] at hr; have h1 : k + r < n := by omega
          simp only [h1, ↓reduceDIte, Nat.cast_add, sub_add_cancel_left, abs_neg]
          rw [abs_of_nonneg (Nat.cast_nonneg r)])
    · refine hsum_inj (fun r ↦ ⟨k - r, by omega⟩)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂; simp only [Fin.mk.injEq] at h; omega)
        (fun r hr ↦ by
          rw [Finset.mem_range] at hr; simp only [Nat.cast_sub (by omega : r ≤ k), sub_sub_cancel]
          rw [abs_of_nonneg (Nat.cast_nonneg r)])
  rw [show (2 * Real.pi)⁻¹ * ∑ r ∈ Finset.range (n / 2), ((r : ℝ) + 2)⁻¹ =
    (2 * (n : ℝ))⁻¹ * ∑ r ∈ Finset.range (n / 2), (n : ℝ) / (Real.pi * ((r : ℝ) + 2)) by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by field_simp [Real.pi_ne_zero, hn_pos.ne']]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

private lemma haarAddCircle_countable_eq_zero {s : Set (AddCircle T)} (hs : s.Countable) :
    haarAddCircle s = 0 := by
  have : NullSingletonClass (haarAddCircle (T := T)) := ⟨fun x ↦ by
    by_contra hne
    have : Infinite (Set.Ico (0 : ℝ) (0 + T)) :=
      (Set.Ico_infinite (by linarith [hT.out])).to_subtype
    have hinf : (Set.univ : Set (AddCircle T)).Infinite := Set.infinite_univ_iff.mpr <|
      Infinite.of_injective (AddCircle.equivIco T 0).symm (AddCircle.equivIco T 0).symm.injective
    exact measure_ne_top haarAddCircle Set.univ (hinf.meas_eq_top ⟨haarAddCircle {x}, hne,
      fun y _ ↦ by rw [Measure.addHaar_singleton haarAddCircle y,
        Measure.addHaar_singleton haarAddCircle x]⟩)⟩
  exact hs.measure_zero haarAddCircle

private lemma exists_trigPoly_kolmogorov_block (R : ℝ) (hR : 0 ≤ R) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (d : ℕ) (Q : AddCircle T → ℂ) (E : Set (AddCircle T)),
      Continuous Q ∧ MeasurableSet E ∧
      (∀ k : ℤ, d < k.natAbs → fourierCoeff Q k = 0) ∧
      (∫ x : AddCircle T, ‖Q x‖ ∂haarAddCircle ≤ 1) ∧
      (1 - η ≤ haarAddCircle E) ∧
      (∀ x ∈ E, ∃ N ≤ d, R < ‖circlePartialSum N Q x‖) := by
  have hharm : Tendsto (fun n : ℕ ↦ (2 * Real.pi)⁻¹ *
      ∑ r ∈ Finset.range (n / 2), ((r : ℝ) + 2)⁻¹) atTop atTop := by
    have hshift : Tendsto (fun m : ℕ ↦ ∑ r ∈ Finset.range m, ((r : ℝ) + 2)⁻¹) atTop atTop :=
      ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun m ↦ by
        dsimp only [Function.comp_apply]; rw [Finset.sum_range_succ']
        simp only [one_div, Nat.cast_zero, zero_add, inv_one, add_neg_cancel_right]
        exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring_nf
    exact (hshift.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun _ hn ↦ by omega⟩))
      |>.const_mul_atTop (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)
  obtain ⟨n, hn_1, hn_ge⟩ := ((eventually_ge_atTop 1).and
    (Filter.tendsto_atTop.mp hharm (2 * R + 2))).exists
  have hn_pos : 0 < n := hn_1
  obtain ⟨t, ht_Ioo, ht_ind⟩ := exists_zlinindep_in_Ioo (T := T)
    (fun j : Fin n ↦ (j : ℝ) * T / n - T / (4 * n))
    (fun j : Fin n ↦ (j : ℝ) * T / n + T / (4 * n))
    (fun j ↦ by have : 0 < T / (4 * (n : ℝ)) := div_pos hT.out (by positivity); linarith)
  let B : Set ℝ := {s : ℝ | ∃ (k₀ : ℤ) (k : Fin n → ℤ), (k₀ ≠ 0 ∨ k ≠ 0) ∧
    (k₀ : ℝ) * T + ∑ j, (k j : ℝ) * (s - t j) = 0}
  have hB_cnt : B.Countable := (Set.countable_range fun p : ℤ × (Fin n → ℤ) ↦
    (∑ j : Fin n, (p.2 j : ℝ) * t j - (p.1 : ℝ) * T) / ((∑ j : Fin n, p.2 j : ℤ) : ℝ)).mono
    fun s ⟨k₀, k, hne, hrel⟩ ↦ by
      have hsplit : ∑ j : Fin n, (k j : ℝ) * (s - t j) =
          ((∑ j : Fin n, k j : ℤ) : ℝ) * s - ∑ j : Fin n, (k j : ℝ) * t j := by
        rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc_ne : (∑ j : Fin n, k j : ℤ) ≠ 0 := fun hc0 ↦ by
        obtain ⟨hk0, hkn⟩ := ht_ind k₀ (-k) (by
          rw [hsplit, hc0, Int.cast_zero, zero_mul, zero_sub] at hrel
          simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; linarith)
        exact hne.elim (fun h ↦ h hk0) (fun h ↦ h (neg_eq_zero.mp hkn))
      exact ⟨(k₀, k), div_eq_of_eq_mul (Int.cast_ne_zero.mpr hc_ne) (by linarith)⟩
  let D_avg : ℕ → AddCircle T → ℂ := fun N x ↦
    (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n, circleDirichletKernel N (x - (t j : AddCircle T))
  let U : ℕ → Set (AddCircle T) := fun K ↦ {x | ∃ N ≤ K, 2 * R + 1 < ‖D_avg N x‖}
  have hU_open (K : ℕ) : IsOpen (U K) := by
    rw [show U K = ⋃ N ∈ Finset.range (K + 1), {x | 2 * R + 1 < ‖D_avg N x‖} by ext x; simp [U]]
    exact isOpen_biUnion fun N _ ↦ isOpen_lt continuous_const (by dsimp only [D_avg]; fun_prop)
  have hcov : (((↑) : ℝ → AddCircle T) '' B)ᶜ ⊆ ⋃ K : ℕ, U K := fun x hx ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have hs_ind : ∀ (k₀ : ℤ) (k : Fin n → ℤ),
        (k₀ : ℝ) * T + ∑ j, (k j : ℝ) * (s - t j) = 0 → k₀ = 0 ∧ k = 0 := fun k₀ k hrel ↦ by
      by_contra hnot; rw [not_and_or] at hnot; exact hx ⟨s, ⟨k₀, k, hnot, hrel⟩, rfl⟩
    obtain ⟨N, hN⟩ := exists_dirichlet_avg_ge_of_nonresonant t hs_ind
    have hge := hn_ge.trans ((harmonic_le_sum_inv_abs_sin hn_pos ht_Ioo s
      (sin_ne_zero_of_zlinindep hs_ind)).trans hN)
    refine Set.mem_iUnion.mpr ⟨N, N, le_rfl, ?_⟩
    change 2 * R + 1 < ‖D_avg N (s : AddCircle T)‖
    simp only [D_avg, ← QuotientAddGroup.mk_sub]; linarith
  have hUnion_one : haarAddCircle (⋃ K : ℕ, U K) = 1 := le_antisymm prob_le_one <| by
    have hc1 : haarAddCircle (((↑) : ℝ → AddCircle T) '' B)ᶜ = 1 := by
      rw [measure_compl (hB_cnt.image _).measurableSet (measure_ne_top _ _),
        haarAddCircle_countable_eq_zero (hB_cnt.image _), measure_univ, tsub_zero]
    exact hc1 ▸ measure_mono hcov
  have htend_U : Tendsto (fun K : ℕ ↦ haarAddCircle (U K)) atTop (𝓝 1) :=
    hUnion_one ▸ tendsto_measure_iUnion_atTop fun _ _ hK _ ⟨N, hNK, hgt⟩ ↦ ⟨N, hNK.trans hK, hgt⟩
  obtain ⟨K, hK⟩ := (htend_U.eventually
    (eventually_gt_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη.ne'))).exists
  set M : ℕ := (2 * K + 1) * K + K + 1; have hM_pos : 0 < M := by omega
  let Q : AddCircle T → ℂ := fun y ↦
    (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n, circleFejerKernel M (y - (t j : AddCircle T))
  have hQ_cont : Continuous Q := by dsimp only [Q]; fun_prop
  have hQ_supp (k : ℤ) (hk : M < k.natAbs) : fourierCoeff Q k = 0 := by
    rw [show Q = (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j : Fin n,
        fun y : AddCircle T ↦ circleFejerKernel M (y - (t j : AddCircle T)) by
      ext y; simp [Q, Finset.sum_apply, smul_eq_mul], fourierCoeff_const_smul,
      congr_fun (fourierCoeff_sum Finset.univ _ fun _ _ ↦
        integrable_of_continuous (by fun_prop)) k, Finset.sum_apply]
    simp_rw [fourierCoeff_comp_sub_right, fourierCoeff_circleFejerKernel hM_pos]
    have hge : (M : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hk.le
    simp [max_eq_left (sub_nonpos.mpr ((one_le_div (Nat.cast_pos.mpr hM_pos)).mpr hge))]
  have hQ_int_norm : ∫ x : AddCircle T, ‖Q x‖ ∂haarAddCircle ≤ 1 := by
    have hpt (x : AddCircle T) : ‖Q x‖ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
        ‖circleFejerKernel M (x - (t j : AddCircle T))‖ := by
      simp only [Q, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    refine (integral_mono (integrable_of_continuous hQ_cont.norm)
      (integrable_of_continuous (by fun_prop)) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ integrable_of_continuous (by fun_prop)]
    have hterm (j : Fin n) : ∫ x : AddCircle T,
        ‖circleFejerKernel M (x - (t j : AddCircle T))‖ ∂haarAddCircle = 1 := by
      simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (μ := haarAddCircle)
        (fun x : AddCircle T ↦ ‖circleFejerKernel M x‖) (-(t j : AddCircle T))).trans
        (integral_norm_circleFejerKernel_eq_one hM_pos)
    simp [hterm, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn_pos.ne')]
  refine ⟨M, Q, U K, hQ_cont, (hU_open K).measurableSet, hQ_supp, hQ_int_norm, hK.le,
    fun x ⟨N, hNK, hgt⟩ ↦ ⟨N, by omega, ?_⟩⟩
  have hSN_Q : circlePartialSum N Q x = (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n,
      circlePartialSum N (circleFejerKernel M) (x - (t j : AddCircle T)) := by
    rw [show Q = fun y ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n,
        circleFejerKernel M (y - (t j : AddCircle T)) from rfl,
      circlePartialSum_const_smul, circlePartialSum_sum N Finset.univ _
        (fun _ _ ↦ integrable_of_continuous (by fun_prop))]
    simp_rw [circlePartialSum_comp_sub_right]
  have herr : ‖circlePartialSum N Q x - D_avg N x‖ ≤ 1 := by
    rw [hSN_Q, show D_avg N x = (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n,
        circleDirichletKernel N (x - (t j : AddCircle T)) from rfl,
      ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      norm_circlePartialSum_circleFejerKernel_sub_le (T := T) (by omega : N < M) _))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn_pos.ne'), one_mul,
      div_le_one (Nat.cast_pos.mpr hM_pos)]
    have hN_le : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hNK
    have hM_eq : (M : ℝ) = (2 * (K : ℝ) + 1) * (K : ℝ) + (K : ℝ) + 1 := by
      simp only [M]; push_cast; ring
    nlinarith
  linarith [norm_sub_norm_le (D_avg N x) (circlePartialSum N Q x),
    norm_sub_rev (D_avg N x) (circlePartialSum N Q x)]

private lemma integrable_tsum_of_summable_integral_norm {g : ℕ → AddCircle T → ℂ}
    (hg_int : ∀ m, Integrable (g m) haarAddCircle)
    (hg_sum : Summable fun m ↦ ∫ x, ‖g m x‖ ∂haarAddCircle) :
    Integrable (fun x ↦ ∑' m, g m x) haarAddCircle := by
  have hlint_lt : ∫⁻ x, ∑' m, ‖g m x‖ₑ ∂haarAddCircle < ∞ := by
    rw [lintegral_tsum fun m ↦ (hg_int m).aestronglyMeasurable.eNorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg_int _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hg_sum]
    exact ENNReal.ofReal_lt_top
  have hae_lim : ∀ᵐ x ∂haarAddCircle,
      Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range K, g m x) atTop (𝓝 (∑' m, g m x)) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun m ↦ (hg_int m).aestronglyMeasurable.eNorm)
      hlint_lt.ne] with x hx
    exact (Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.mp
      (by simpa only [eNorm_eq_nnNorm] using hx.ne))).hasSum.tendsto_sum_nat
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun K ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ (hg_int m).aestronglyMeasurable)
      hae_lim,
    lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlint_lt⟩

/-- **Kolmogorov's $L^1$ almost-everywhere divergence theorem (maximal form)**: there exists a
Haar-integrable function `f : AddCircle T → ℂ` whose Carleson maximal operator is `∞` almost
everywhere on `AddCircle T`. -/
theorem exists_integrable_ae_carlesonMaximalOperator_eq_top :
    ∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      ∀ᵐ x ∂haarAddCircle, carlesonMaximalOperator f x = ∞ := by
  have hblock (m : ℕ) :=
    exists_trigPoly_kolmogorov_block (T := T) (2 * (m : ℝ) * (2 : ℝ) ^ m) (by positivity)
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) m)
  choose d Q E hQ_cont hE_meas_set hQ_supp hQ_norm hE_meas hE_max using hblock
  let ω : ℕ → ℕ := Nat.rec (d 0 + 1) fun m w ↦ w + d m + d (m + 1) + 2
  let ωz : ℕ → ℤ := fun m ↦ Nat.cast (ω m)
  have hω_gt (m : ℕ) : d m < ω m := by
    cases m with | zero => simp [ω] | succ m => simp only [ω]; omega
  have hω_step (m : ℕ) : ω m + d m + 1 < ω (m + 1) - d (m + 1) := by
    have : ω (m + 1) = ω m + d m + d (m + 1) + 2 := rfl; omega
  have hdisj {j m : ℕ} (hjm : j < m) : ω j + d j < ω m - d m := by
    induction m, hjm using Nat.le_induction with
    | base => exact lt_trans (Nat.lt_succ_self _) (hω_step j)
    | succ k _ ih => have := hω_step k; have := hω_gt k; omega
  have h2pow (m : ℕ) : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := pow_nonneg (by norm_num) m
  let g : ℕ → AddCircle T → ℂ := fun m x ↦ (((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * fourier (ωz m) x * Q m x
  have hg_int (m : ℕ) : Integrable (g m) haarAddCircle :=
    integrable_of_continuous <| (continuous_const.mul (fourier (ωz m)).continuous).mul (hQ_cont m)
  have hg_sum : Summable fun m ↦ ∫ x, ‖g m x‖ ∂haarAddCircle := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) summable_geometric_two
    have hpt (x : AddCircle T) : ‖g m x‖ = (2 : ℝ)⁻¹ ^ m * ‖Q m x‖ := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h2pow m),
        fourier_apply, Circle.norm_coe, mul_one]
    simp_rw [hpt, integral_const_mul]
    simpa only [one_div] using mul_le_of_le_one_right (h2pow m) (hQ_norm m)
  let f : AddCircle T → ℂ := fun x ↦ ∑' m, g m x
  have hfc_g (m : ℕ) (k : ℤ) :
      fourierCoeff (g m) k = (((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * fourierCoeff (Q m) (k - ωz m) := by
    simp only [fourierCoeff, g, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    have hchar : fourier (-k) x * fourier (ωz m) x = fourier (-(k - ωz m)) x := by
      rw [← fourier_add, show -k + ωz m = -(k - ωz m) by ring]
    rw [← mul_assoc, mul_left_comm (fourier (-k) x), mul_assoc, hchar]
  have hfc_f (k : ℤ) : fourierCoeff f k = ∑' m, fourierCoeff (g m) k := by
    simp only [fourierCoeff, f, smul_eq_mul]
    rw [show (fun x ↦ fourier (-k) x * ∑' m, g m x) = fun x ↦ ∑' m, fourier (-k) x * g m x from
        funext fun x ↦ (tsum_mul_left (a := fourier (-k) x)).symm,
      ← integral_tsum_of_summable_integral_norm
        (fun m ↦ by simpa [smul_eq_mul] using (hg_int m).fourier_smul (-k))
        (hg_sum.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [fourier_apply]))]
  have hfc_nonpos {k : ℤ} (hk : k ≤ 0) : fourierCoeff f k = 0 := by
    rw [hfc_f]; simp_rw [hfc_g]
    have h0 (m : ℕ) : fourierCoeff (Q m) (k - ωz m) = 0 :=
      hQ_supp m _ (by simp only [ωz]; have := hω_gt m; omega)
    simp [h0]
  have hfc_block (m : ℕ) {k : ℤ} (hk1 : ((ω m - d m : ℕ) : ℤ) ≤ k)
      (hk2 : k ≤ ((ω m + d m : ℕ) : ℤ)) :
      fourierCoeff f k = (((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * fourierCoeff (Q m) (k - ωz m) := by
    rw [hfc_f, tsum_eq_single m (fun j hjm ↦ ?_), hfc_g]
    rw [hfc_g, hQ_supp j _ ?_, mul_zero]; simp only [ωz]
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · have := hdisj hlt; have := hω_gt m; omega
    · have := hdisj hgt; have := hω_gt j; omega
  have hdiff (m N : ℕ) (hN : N ≤ d m) (x : AddCircle T) :
      circlePartialSum (ω m + N) f x - circlePartialSum (ω m - N - 1) f x =
        (((2 : ℝ)⁻¹ ^ m : ℝ) : ℂ) * fourier (ωz m) x * circlePartialSum N (Q m) x := by
    have hsub : Finset.Icc (-((ω m - N - 1 : ℕ) : ℤ)) ((ω m - N - 1 : ℕ) : ℤ) ⊆
        Finset.Icc (-((ω m + N : ℕ) : ℤ)) ((ω m + N : ℕ) : ℤ) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢; omega
    rw [circlePartialSum_apply, circlePartialSum_apply, ← Finset.sum_sdiff hsub,
      add_sub_cancel_right]
    have hpos_only :
        ∑ k ∈ Finset.Icc (-((ω m + N : ℕ) : ℤ)) ((ω m + N : ℕ) : ℤ) \
            Finset.Icc (-((ω m - N - 1 : ℕ) : ℤ)) ((ω m - N - 1 : ℕ) : ℤ),
          fourier k x • fourierCoeff f k =
        ∑ k ∈ Finset.Icc (((ω m - N : ℕ) : ℤ)) ((ω m + N : ℕ) : ℤ),
          fourier k x • fourierCoeff f k :=
      (Finset.sum_subset (fun k hk ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]; rw [Finset.mem_Icc] at hk
        have := hω_gt m; omega) fun k hk hnot ↦ by
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk; rw [Finset.mem_Icc] at hnot
        rw [hfc_nonpos (by have := hω_gt m; omega), smul_zero]).symm
    rw [hpos_only, circlePartialSum_apply, Finset.mul_sum]
    refine Finset.sum_nbij (fun k ↦ k - ωz m)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; simp only [ωz]; have := hω_gt m; omega)
      (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
      (fun r hr ↦ ⟨r + ωz m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
        rw [Finset.mem_coe, Finset.mem_Icc] at hr; simp only [ωz]; have := hω_gt m; omega)),
        by dsimp only; omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; have := hω_gt m
        rw [hfc_block m (by omega) (by omega), smul_eq_mul, smul_eq_mul,
          show fourier k x = fourier (ωz m) x * fourier (k - ωz m) x by
            rw [← fourier_add, show ωz m + (k - ωz m) = k by ring]]; ring)
  refine ⟨f, integrable_tsum_of_summable_integral_norm hg_int hg_sum, ?_⟩
  have hge_nat (k : ℕ) : ∀ᵐ x ∂haarAddCircle, (k : ℝ≥0∞) ≤ carlesonMaximalOperator f x := by
    rw [ae_iff]; refine le_antisymm ?_ bot_le
    refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) (eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩)
    have hsub : E m ⊆ {x | (k : ℝ≥0∞) ≤ carlesonMaximalOperator f x} := fun x hx ↦ by
      obtain ⟨N, hNd, hgt⟩ := hE_max m x hx
      have htri : (2 : ℝ)⁻¹ ^ m * ‖circlePartialSum N (Q m) x‖ ≤
          ‖circlePartialSum (ω m + N) f x‖ + ‖circlePartialSum (ω m - N - 1) f x‖ := by
        have heq := congrArg norm (hdiff m N hNd x)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h2pow m),
          fourier_apply, Circle.norm_coe, mul_one] at heq
        exact heq.symm.le.trans (norm_sub_le _ _)
      have h2m : 2 * (m : ℝ) <
          ‖circlePartialSum (ω m + N) f x‖ + ‖circlePartialSum (ω m - N - 1) f x‖ := by
        have : (2 : ℝ)⁻¹ ^ m * (2 * (m : ℝ) * (2 : ℝ) ^ m) = 2 * (m : ℝ) := by
          rw [inv_pow]; field_simp
        nlinarith [mul_lt_mul_of_pos_left hgt (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m)]
      have hof {n : ℕ} (hn : (m : ℝ) ≤ ‖circlePartialSum n f x‖) :
          (k : ℝ≥0∞) ≤ carlesonMaximalOperator f x :=
        (Nat.cast_le.mpr hm).trans (((ENNReal.ofReal_natCast m).symm.trans_le
          (ENNReal.ofReal_le_ofReal hn)).trans
          (by simpa [ofReal_norm] using le_carlesonMaximalOperator n f x))
      by_cases h1 : (m : ℝ) ≤ ‖circlePartialSum (ω m + N) f x‖
      · exact hof h1
      · exact hof (by linarith)
    have hcompl_le : haarAddCircle (E m)ᶜ ≤ ((2 : ℝ≥0∞)⁻¹) ^ m := by
      rw [measure_compl (hE_meas_set m) (measure_ne_top _ _), measure_univ]
      refine tsub_le_iff_right.mpr ?_
      have h1 := add_le_add (hE_meas m) (le_refl (((2 : ℝ≥0∞)⁻¹) ^ m))
      rwa [tsub_add_cancel_of_le (pow_le_one₀ zero_le (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1)),
        add_comm] at h1
    exact (measure_mono (Set.compl_subset_compl.mpr hsub)).trans hcompl_le
  filter_upwards [ae_all_iff.mpr hge_nat] with x hx
  exact eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt ha.ne; exact hk.trans_le (hx k))

/-- **Kolmogorov's $L^1$ almost-everywhere divergence theorem**: there exists a Haar-integrable
function `f : AddCircle T → ℂ` whose symmetric Fourier partial sums diverge almost everywhere on
`AddCircle T`, demonstrating that `1 < p` is sharp in the Carleson–Hunt theorem. -/
theorem exists_integrable_ae_not_tendsto_circlePartialSum :
    ∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      ∀ᵐ x ∂haarAddCircle, ¬ ∃ y : ℂ, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 y) :=
  let ⟨f, hf_int, hf_top⟩ := exists_integrable_ae_carlesonMaximalOperator_eq_top (T := T)
  ⟨f, hf_int, hf_top.mono fun _ hx ↦ not_exists_tendsto_of_carlesonMaximalOperator_eq_top hx⟩

end SharpnessCounterexamples

/-! ### 4. Carleson–Hunt Theorem and Proved Corollaries -/

section CarlesonHuntTheorem

/-- **Hunt's $L^p$ maximal theorem (Carleson–Hunt Theorem)** (Carleson 1966; Hunt 1968): for
every period `T > 0` and every exponent `1 < p < ∞`, there exists a finite constant `C : ℝ≥0`
such that the Carleson maximal operator satisfies
`eLpNorm (carlesonMaximalOperator f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle`
for every `f : AddCircle T → ℂ` with `MemLp f p haarAddCircle`. -/
theorem carleson_hunt_eLpNorm_carlesonMaximalOperator_le
    {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      eLpNorm (carlesonMaximalOperator f) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  simpa only [carlesonMaximalOperator_def] using
    CarlesonHunt.eLpNorm_iSup_circlePartialSum_le (T := T) hp hp_top

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Carleson's $L^2$ maximal theorem** (Carleson 1966): the `p = 2` specialization of
`carleson_hunt_eLpNorm_carlesonMaximalOperator_le`. -/
theorem carleson_eLpNorm_two_carlesonMaximalOperator_le :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f 2 haarAddCircle →
      eLpNorm (carlesonMaximalOperator f) 2 haarAddCircle ≤
        C * eLpNorm f 2 haarAddCircle :=
  carleson_hunt_eLpNorm_carlesonMaximalOperator_le (by norm_num) (by norm_num)

/-- **Uniform $L^p$ boundedness of symmetric Fourier partial sums** for `1 < p < ∞`. -/
theorem carleson_hunt_eLpNorm_circlePartialSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      ∀ N : ℕ, eLpNorm (circlePartialSum N f) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  exact ⟨C, fun f hf N ↦
    (eLpNorm_mono_eNorm (continuous_circlePartialSum N f).aestronglyMeasurable fun x ↦ by
      simpa only [eNorm_eq_self] using le_carlesonMaximalOperator N f x).trans (hC f hf)⟩

/-- **Weak-type $(p, p)$ bound for the Carleson maximal operator** for `1 < p < ∞`. -/
theorem carleson_hunt_weakType_carlesonMaximalOperator {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      ∀ t : ℝ≥0∞, t ^ p.toReal * haarAddCircle {x | t < carlesonMaximalOperator f x} ≤
        (C * eLpNorm f p haarAddCircle) ^ p.toReal := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  refine ⟨C, fun f hf t ↦ ?_⟩
  have hsub : {x : AddCircle T | t < carlesonMaximalOperator f x} ⊆
      {x | t ≤ ‖carlesonMaximalOperator f x‖ₑ} :=
    fun _ hx ↦ by simpa only [Set.mem_ofPred_eq, eNorm_eq_self] using hx.le
  exact (mul_le_mul_right (measure_mono hsub) _).trans <|
    (mul_meas_ge_le_pow_eLpNorm' haarAddCircle (zero_lt_one.trans hp).ne' hp_top t).trans
      (ENNReal.rpow_le_rpow (hC f hf) ENNReal.toReal_nonneg)

/-- **Almost-everywhere finiteness of the Carleson maximal operator** for `f ∈ L^p`
(`1 < p < ∞`). -/
theorem carleson_hunt_ae_carlesonMaximalOperator_lt_top {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, carlesonMaximalOperator f x < ∞ := by
  obtain ⟨C, hC⟩ := carleson_hunt_weakType_carlesonMaximalOperator (T := T) hp hp_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  set M : ℝ≥0∞ := (C * eLpNorm f p haarAddCircle) ^ p.toReal
  have hM_fin : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne)
  rw [ae_iff]; simp only [not_lt, top_le_iff]; by_contra hne
  set q := M / haarAddCircle {x | carlesonMaximalOperator f x = ∞}
  obtain ⟨n, hn⟩ := exists_nat_gt (q.toReal ^ (p.toReal)⁻¹)
  have hdiv : (n : ℝ≥0∞) ^ p.toReal ≤ q :=
    (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl (measure_ne_top _ _))).mpr <|
      (mul_le_mul_right (measure_mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [hx]; exact ENNReal.natCast_lt_top n) _).trans
        (hC f hf n)
  have hreal : (n : ℝ) ^ p.toReal ≤ q.toReal := by
    have := ENNReal.toReal_mono (ENNReal.div_ne_top hM_fin hne) hdiv
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at this
  have hpow : q.toReal < (n : ℝ) ^ p.toReal := by
    rw [← Real.rpow_one q.toReal, ← inv_mul_cancel₀ hp_pos.ne',
      Real.rpow_mul ENNReal.toReal_nonneg]
    exact Real.rpow_lt_rpow (by positivity) hn hp_pos
  linarith

/-- **Carleson–Hunt Pointwise Almost-Everywhere Convergence Theorem** (Carleson 1966; Hunt 1968):
for every `1 < p < ∞` and every `f : AddCircle T → ℂ` with `MemLp f p haarAddCircle`, the
symmetric Fourier partial sums `circlePartialSum N f x` converge to `f x` for almost every
`x : AddCircle T`. -/
theorem carleson_hunt_ae_tendsto_circlePartialSum {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne hp_top
  let E : AddCircle T → ℝ≥0∞ := fun x ↦ limsup (fun N ↦ ‖circlePartialSum N f x - f x‖ₑ) atTop
  have hE_null (t : ℝ≥0∞) (ht0 : 0 < t) (ht_top : t ≠ ∞) : haarAddCircle {x | t < E x} = 0 := by
    have hbound (M : ℕ) : (t / 2) ^ p.toReal * haarAddCircle {x | t < E x} ≤
        ((C : ℝ≥0∞) ^ p.toReal + 1) *
          eLpNorm (circleCesaroMean M f - f) p haarAddCircle ^ p.toReal := by
      let P : AddCircle T → ℂ := circleCesaroMean M f
      have hP_mem : MemLp P p haarAddCircle :=
        (continuous_circleCesaroMean M f).memLp_of_hasCompactSupport (.of_compactSpace _)
      have hP_fixed (N : ℕ) (hN : M ≤ N) (x : AddCircle T) : circlePartialSum N P x = P x := by
        have hP_eq : P = fun y ↦ ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
            (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) * fourier k y := by
          ext y; rw [show P y = circleCesaroMean M f y from rfl, circleCesaroMean_eq_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]; ring
        rw [hP_eq, circlePartialSum_eq_self_of_finset_sum _ _
          (Finset.sup_le fun k hk ↦ by rw [Finset.mem_Ioo] at hk; omega) x]
      have hE_le (x : AddCircle T) : E x ≤ carlesonMaximalOperator (f - P) x + ‖(f - P) x‖ₑ :=
        limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨M, fun N hN ↦ by
          rw [show circlePartialSum N f x - f x = circlePartialSum N (f - P) x - (f - P) x by
            rw [circlePartialSum_sub N (hf.integrable hp.le) (hP_mem.integrable hp.le),
              hP_fixed N hN x, Pi.sub_apply]; ring]
          exact eNorm_sub_le.trans (add_le_add (le_carlesonMaximalOperator N (f - P) x) le_rfl)⟩)
      have hsub : {x : AddCircle T | t < E x} ⊆
          {x | t / 2 ≤ ‖carlesonMaximalOperator (f - P) x‖ₑ} ∪ {x | t / 2 ≤ ‖(f - P) x‖ₑ} :=
        fun x hx ↦ by
          by_contra hnot
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, eNorm_eq_self] at hnot
          exact (lt_of_lt_of_le hx (hE_le x)).not_ge
            ((ENNReal.add_lt_add hnot.1 hnot.2).trans_eq (ENNReal.add_halves t)).le
      have h1 := (mul_meas_ge_le_pow_eLpNorm' haarAddCircle hp_ne hp_top (t / 2)).trans
        (ENNReal.rpow_le_rpow (hC (f - P) (hf.sub hP_mem)) hp_pos.le)
      have h2 := mul_meas_ge_le_pow_eLpNorm' (f := f - P) haarAddCircle hp_ne hp_top (t / 2)
      refine (mul_le_mul_right ((measure_mono hsub).trans (measure_union_le _ _)) _).trans ?_
      rw [mul_add]; refine (add_le_add h1 h2).trans_eq ?_
      rw [show eLpNorm (f - P) p haarAddCircle = eLpNorm (P - f) p haarAddCircle by
          rw [← eLpNorm_neg (P - f), neg_sub],
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, add_mul, one_mul]
    have hrpow : Tendsto (fun M ↦ eLpNorm (circleCesaroMean M f - f) p haarAddCircle ^ p.toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp
          (tendsto_eLpNorm_circleCesaroMean_sub hp.le hp_top hf)
    have hlim : Tendsto (fun M ↦ ((C : ℝ≥0∞) ^ p.toReal + 1) *
        eLpNorm (circleCesaroMean M f - f) p haarAddCircle ^ p.toReal) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hrpow (Or.inr (ENNReal.add_ne_top.mpr
        ⟨ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))
    exact (mul_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound))
      bot_le)).resolve_left (ENNReal.rpow_pos (ENNReal.div_pos ht0.ne' ENNReal.ofNat_ne_top)
        (ENNReal.div_ne_top ht_top (by norm_num))).ne'
  have hE_zero : ∀ᵐ x ∂haarAddCircle, E x = 0 := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ show ∀ᵐ x ∂haarAddCircle,
        E x ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ by
      rw [ae_iff]; simpa only [not_le] using hE_null ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))] with x hx
    exact le_antisymm
      (ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall hx)) bot_le
  filter_upwards [hE_zero] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [ENNReal.toReal_zero] using
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_of_le_liminf_of_limsup_le bot_le (by simpa [E] using hx.le))).congr fun N ↦ by
    simp [Function.comp_apply]

/-- **Carleson's $L^2$ almost-everywhere convergence theorem** (Carleson 1966). -/
theorem carleson_ae_tendsto_circlePartialSum_of_memLp_two {f : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) :=
  carleson_hunt_ae_tendsto_circlePartialSum (by norm_num) (by norm_num) hf

/-- **Almost-everywhere Fourier convergence for continuous functions** on `AddCircle T`. -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_of_continuous (f : C(AddCircle T, ℂ)) :
    ∀ᵐ x ∂haarAddCircle,
      Tendsto (fun N ↦ circlePartialSum N (f : AddCircle T → ℂ) x) atTop (𝓝 (f x)) :=
  carleson_ae_tendsto_circlePartialSum_of_memLp_two
    (f.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))

/-- **Almost-everywhere Fourier convergence for essentially bounded functions** on `AddCircle T`. -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_of_memLp_top {f : AddCircle T → ℂ}
    (hf : MemLp f ∞ haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) :=
  carleson_ae_tendsto_circlePartialSum_of_memLp_two (hf.mono_exponent le_top)

/-- **Carleson–Hunt almost-everywhere Fourier convergence for bundled `Lp` elements**
(`1 < p < ∞`). -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_lp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) :=
  carleson_hunt_ae_tendsto_circlePartialSum hp hp_top (Lp.memLp f)

end CarlesonHuntTheorem

end AddCircle
