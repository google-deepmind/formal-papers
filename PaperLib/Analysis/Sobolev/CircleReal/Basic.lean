module

public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Real-Valued `2π`-Periodic Sobolev Spaces on the Circle

This module constructs the real Hilbert spaces `Sobolev.CircleRealSobolev s` (`s : ℝ`) of
real-valued `2π`-periodic functions (and distributions, for `s ≤ 0`) on `AddCircle (2 * Real.pi)`,
realized directly as the closed real subspace of `TauCeti.CircleSobolev s ℂ` whose Fourier
coefficients satisfy the conjugate-symmetry reality condition `u.coeff (-n) = star (u.coeff n)`.

## Main definitions

* `Sobolev.CircleRealSobolev s`: the real Sobolev space `H^s(AddCircle (2 * π), ℝ)` for `s : ℝ`.
* `Sobolev.CircleRealSobolev.coeff`: the `n`-th complex Fourier coefficient `u.toComplex.coeff n`.
* `Sobolev.CircleRealSobolev.coeffCLM`, `Sobolev.CircleRealSobolev.toComplexLI`,
  `Sobolev.CircleRealSobolev.toComplexCLM`: continuous real-linear coefficient functionals and the
  isometric embedding into `CircleSobolev s ℂ`.
* `Sobolev.CircleRealSobolev.inclusion`: continuous inclusion `H^s →L[ℝ] H^t` for `t ≤ s`.
* `Sobolev.CircleRealSobolev.toRealContinuousMap`: for `1 / 2 < s`, the continuous linear
  embedding `H^s →L[ℝ] C(AddCircle (2 * π), ℝ)`.
* `Sobolev.CircleRealSobolev.toLpₗᵢ`: linear isometric equivalence
  `CircleRealSobolev 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π))`.
* `Sobolev.CircleRealSobolev.ofRealContinuousMap`: continuous linear map
  `C(AddCircle (2 * π), ℝ) →L[ℝ] CircleRealSobolev 0`.
* `Sobolev.CircleRealSobolev.ofRealCoeff`, `Sobolev.CircleRealSobolev.ofRealCoeffOfSummable`:
  constructors from conjugate-symmetric weighted square-summable coefficient sequences.
* `Sobolev.CircleRealSobolev.cosMode`, `Sobolev.CircleRealSobolev.sinMode`,
  `Sobolev.CircleRealSobolev.constMode`: real trigonometric modes `v * cos (k x)`, `v * sin (k x)`,
  and constant functions in `CircleRealSobolev s`.

## Main statements

* `Sobolev.CircleRealSobolev.instCompleteSpace`,
  `Sobolev.CircleRealSobolev.instInnerProductSpace`: `CircleRealSobolev s` is a complete real
  Hilbert space.
* `Sobolev.CircleRealSobolev.im_inner_toComplex_eq_zero`,
  `Sobolev.CircleRealSobolev.hasSum_inner`, `Sobolev.CircleRealSobolev.hasSum_norm_sq`,
  `Sobolev.CircleRealSobolev.norm_le_of_forall_le`,
  `Sobolev.CircleRealSobolev.tendsto_of_tendsto_coeff`: reality of the complex inner product,
  Parseval/Plancherel identities, norm comparisons, and dominated convergence in `H^s`.
* `Sobolev.CircleRealSobolev.im_toContinuousMap_toComplex_eq_zero`,
  `Sobolev.CircleRealSobolev.inner_zero_eq_integral_toRealContinuousMap`,
  `Sobolev.CircleRealSobolev.ofRealContinuousMap_toRealContinuousMap`: reality of the continuous
  representative for `1 / 2 < s`, explicit `L²` integral formula on `[-π, π]`, and recovery of
  continuous representatives in `H⁰`.
* `Sobolev.CircleRealSobolev.tsum_one_add_sq_mul_norm_sq_le`,
  `Sobolev.CircleRealSobolev.norm_sq_le_two_rpow_abs_mul_tsum_one_add_sq`: equivalence between
  the `(1 + |k|) ^ s` and `(1 + k ^ 2) ^ (s / 2)` Sobolev weights and norms.

## References

* M. E. Taylor, *Partial Differential Equations I*, Chapter 3 (Sobolev spaces on the torus via
  Fourier series).
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real TauCeti Topology
open scoped InnerProductSpace

namespace Sobolev

/-- Real-valued `2π`-periodic Sobolev space `H^s(AddCircle (2 * π), ℝ)` of real order `s : ℝ`,
realized as the subspace of `CircleSobolev s ℂ` whose Fourier coefficients satisfy the reality
condition `coeff (-n) = star (coeff n)` for every `n : ℤ`. -/
@[ext]
structure CircleRealSobolev (s : ℝ) where
  /-- The underlying complex-valued Sobolev element in `CircleSobolev s ℂ`. -/
  toComplex : CircleSobolev s ℂ
  /-- Conjugate-symmetry (reality) of the Fourier coefficients: `ĉ(-n) = star (ĉ(n))`. -/
  coeff_neg : ∀ n : ℤ, toComplex.coeff (-n) = star (toComplex.coeff n)

namespace CircleRealSobolev

variable {s t : ℝ}

/-- The `n`-th complex Fourier coefficient of `u : CircleRealSobolev s`. -/
def coeff (u : CircleRealSobolev s) (n : ℤ) : ℂ :=
  u.toComplex.coeff n

/-- Definitional unfolding of `CircleRealSobolev.coeff`. -/
theorem coeff_def (u : CircleRealSobolev s) (n : ℤ) : u.coeff n = u.toComplex.coeff n :=
  rfl

/-- Viewing `u.toComplex` at frequency `n` yields `u.coeff n`. -/
@[simp]
theorem toComplex_coeff (u : CircleRealSobolev s) (n : ℤ) : u.toComplex.coeff n = u.coeff n :=
  rfl

/-- `CircleRealSobolev.toComplex` is injective. -/
theorem toComplex_injective :
    Function.Injective (toComplex : CircleRealSobolev s → CircleSobolev s ℂ) :=
  fun _ _ h ↦ CircleRealSobolev.ext h

/-- Two elements of `CircleRealSobolev s` with identical Fourier coefficients are equal. -/
theorem ext_coeff {u v : CircleRealSobolev s} (h : ∀ n : ℤ, u.coeff n = v.coeff n) : u = v :=
  CircleRealSobolev.ext (CircleSobolev.ext (funext h))

/-- Conjugate-symmetry of Fourier coefficients expressed in terms of `coeff`. -/
theorem coeff_neg_eq (u : CircleRealSobolev s) (n : ℤ) : u.coeff (-n) = star (u.coeff n) :=
  u.coeff_neg n

/-- Complex conjugation of `u.coeff n` reverses the frequency index. -/
theorem star_coeff (u : CircleRealSobolev s) (n : ℤ) : star (u.coeff n) = u.coeff (-n) :=
  (u.coeff_neg n).symm

/-- The zeroth Fourier coefficient of a real Sobolev element is real. -/
theorem im_coeff_zero (u : CircleRealSobolev s) : (u.coeff 0).im = 0 := by
  have h := congrArg Complex.im (u.coeff_neg 0)
  simp only [neg_zero, toComplex_coeff, star_def, conj_im] at h
  linarith

/-! ### Algebraic and real vector space structure -/

instance : Zero (CircleRealSobolev s) :=
  ⟨⟨0, fun _ ↦ by simp⟩⟩

instance : Add (CircleRealSobolev s) :=
  ⟨fun u v ↦ ⟨u.toComplex + v.toComplex, fun n ↦ by
    simp only [CircleSobolev.coeff_add, Pi.add_apply, toComplex_coeff, u.coeff_neg_eq,
      v.coeff_neg_eq, star_add]⟩⟩

instance : Neg (CircleRealSobolev s) :=
  ⟨fun u ↦ ⟨-u.toComplex, fun n ↦ by
    simp only [CircleSobolev.coeff_neg, Pi.neg_apply, toComplex_coeff, u.coeff_neg_eq,
      star_neg]⟩⟩

instance : Sub (CircleRealSobolev s) :=
  ⟨fun u v ↦ ⟨u.toComplex - v.toComplex, fun n ↦ by
    simp only [CircleSobolev.coeff_sub, Pi.sub_apply, toComplex_coeff, u.coeff_neg_eq,
      v.coeff_neg_eq, star_sub]⟩⟩

instance : SMul ℝ (CircleRealSobolev s) :=
  ⟨fun c u ↦ ⟨c • u.toComplex, fun n ↦ by
    simp only [CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul, toComplex_coeff,
      u.coeff_neg_eq, star_mul', RCLike.star_def, conj_ofReal]⟩⟩

instance : SMul ℕ (CircleRealSobolev s) :=
  ⟨fun k u ↦ (k : ℝ) • u⟩

instance : SMul ℤ (CircleRealSobolev s) :=
  ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp]
theorem toComplex_zero : (0 : CircleRealSobolev s).toComplex = 0 :=
  rfl

@[simp]
theorem toComplex_add (u v : CircleRealSobolev s) :
    (u + v).toComplex = u.toComplex + v.toComplex :=
  rfl

@[simp]
theorem toComplex_neg (u : CircleRealSobolev s) : (-u).toComplex = -u.toComplex :=
  rfl

@[simp]
theorem toComplex_sub (u v : CircleRealSobolev s) :
    (u - v).toComplex = u.toComplex - v.toComplex :=
  rfl

@[simp]
theorem toComplex_smul (c : ℝ) (u : CircleRealSobolev s) :
    (c • u).toComplex = c • u.toComplex :=
  rfl

instance : AddCommGroup (CircleRealSobolev s) :=
  toComplex_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u k ↦ by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      change (((k : ℝ) • u.toComplex).coeff n) = (k • u.toComplex).coeff n
      rw [← Nat.cast_smul_eq_nsmul ℝ k u.toComplex])
    (fun u k ↦ by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      change (((k : ℝ) • u.toComplex).coeff n) = (k • u.toComplex).coeff n
      rw [← Int.cast_smul_eq_zsmul ℝ k u.toComplex])

@[simp]
theorem toComplex_nsmul (k : ℕ) (u : CircleRealSobolev s) :
    (k • u).toComplex = k • u.toComplex :=
  Nat.cast_smul_eq_nsmul ℝ k u.toComplex

@[simp]
theorem toComplex_zsmul (k : ℤ) (u : CircleRealSobolev s) :
    (k • u).toComplex = k • u.toComplex :=
  Int.cast_smul_eq_zsmul ℝ k u.toComplex

instance : Module ℝ (CircleRealSobolev s) :=
  toComplex_injective.module ℝ ⟨⟨toComplex, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp]
theorem coeff_zero (n : ℤ) : (0 : CircleRealSobolev s).coeff n = 0 :=
  rfl

@[simp]
theorem coeff_add (u v : CircleRealSobolev s) (n : ℤ) :
    (u + v).coeff n = u.coeff n + v.coeff n :=
  rfl

@[simp]
theorem coeff_neg_apply (u : CircleRealSobolev s) (n : ℤ) : (-u).coeff n = -u.coeff n :=
  rfl

@[simp]
theorem coeff_sub (u v : CircleRealSobolev s) (n : ℤ) :
    (u - v).coeff n = u.coeff n - v.coeff n :=
  rfl

@[simp]
theorem coeff_smul (c : ℝ) (u : CircleRealSobolev s) (n : ℤ) :
    (c • u).coeff n = c • u.coeff n := by
  rw [← toComplex_coeff, toComplex_smul, CircleSobolev.coeff_real_smul, Pi.smul_apply,
    toComplex_coeff]

/-- The inclusion `CircleRealSobolev s →ₗ[ℝ] CircleSobolev s ℂ` as a real linear map. -/
def toComplexₗ : CircleRealSobolev s →ₗ[ℝ] CircleSobolev s ℂ where
  toFun := toComplex
  map_add' := toComplex_add
  map_smul' := toComplex_smul

@[simp]
theorem toComplexₗ_apply (u : CircleRealSobolev s) : toComplexₗ u = u.toComplex :=
  rfl

@[simp]
theorem toComplex_sum {ι : Type*} (S : Finset ι) (u : ι → CircleRealSobolev s) :
    (∑ i ∈ S, u i).toComplex = ∑ i ∈ S, (u i).toComplex :=
  map_sum toComplexₗ u S

@[simp]
theorem coeff_sum {ι : Type*} (S : Finset ι) (u : ι → CircleRealSobolev s) (n : ℤ) :
    (∑ i ∈ S, u i).coeff n = ∑ i ∈ S, (u i).coeff n := by
  rw [← toComplex_coeff, toComplex_sum, CircleSobolev.coeff_sum, Finset.sum_apply]
  rfl

/-! ### Normed, complete, and real Hilbert space structure -/

instance : NormedAddCommGroup (CircleRealSobolev s) :=
  NormedAddCommGroup.induced _ _ (toComplexₗ : CircleRealSobolev s →ₗ[ℝ] _) toComplex_injective

instance : NormedSpace ℝ (CircleRealSobolev s) :=
  NormedSpace.induced ℝ _ _ (toComplexₗ : CircleRealSobolev s →ₗ[ℝ] _)

/-- Definitional norm equality `‖u‖ = ‖u.toComplex‖`. -/
theorem norm_def (u : CircleRealSobolev s) : ‖u‖ = ‖u.toComplex‖ :=
  rfl

/-- Definitional distance equality `dist u v = dist u.toComplex v.toComplex`. -/
theorem dist_def (u v : CircleRealSobolev s) : dist u v = dist u.toComplex v.toComplex :=
  rfl

/-- Distance in `CircleSobolev s ℂ` equals distance in `CircleRealSobolev s`. -/
theorem dist_toComplex (u v : CircleRealSobolev s) : dist u.toComplex v.toComplex = dist u v :=
  rfl

/-- `CircleRealSobolev.toComplex` is an isometry into `CircleSobolev s ℂ`. -/
theorem isometry_toComplex :
    Isometry (toComplex : CircleRealSobolev s → CircleSobolev s ℂ) :=
  fun _ _ ↦ rfl

/-- The linear isometry `CircleRealSobolev s →ₗᵢ[ℝ] CircleSobolev s ℂ`. -/
def toComplexLI : CircleRealSobolev s →ₗᵢ[ℝ] CircleSobolev s ℂ where
  toLinearMap := toComplexₗ
  norm_map' _ := rfl

@[simp]
theorem coe_toComplexLI : ⇑(toComplexLI (s := s)) = toComplex :=
  rfl

/-- The continuous real-linear embedding `CircleRealSobolev s →L[ℝ] CircleSobolev s ℂ`. -/
def toComplexCLM : CircleRealSobolev s →L[ℝ] CircleSobolev s ℂ :=
  toComplexLI.toContinuousLinearMap

@[simp]
theorem toComplexCLM_apply (u : CircleRealSobolev s) : toComplexCLM u = u.toComplex :=
  rfl

theorem isometry_toComplexCLM : Isometry (toComplexCLM (s := s)) :=
  toComplexLI.isometry

@[simp]
theorem norm_toComplex (u : CircleRealSobolev s) : ‖u.toComplex‖ = ‖u‖ :=
  rfl

theorem norm_toComplexCLM_apply (u : CircleRealSobolev s) : ‖toComplexCLM u‖ = ‖u‖ :=
  rfl

/-- `u.coeff n` is bounded by `(1 + |n|) ^ (-s) * ‖u‖`. -/
theorem norm_coeff_le (u : CircleRealSobolev s) (n : ℤ) :
    ‖u.coeff n‖ ≤ CircleSobolev.weight (-s) n * ‖u‖ :=
  CircleSobolev.norm_coeff_le u.toComplex n

/-- The `n`-th Fourier coefficient as a continuous real-linear functional. -/
def coeffCLM (n : ℤ) : CircleRealSobolev s →L[ℝ] ℂ :=
  ((CircleSobolev.coeffCLM (s := s) (E := ℂ) n).restrictScalars ℝ).comp toComplexCLM

@[simp]
theorem coeffCLM_apply (n : ℤ) (u : CircleRealSobolev s) : coeffCLM n u = u.coeff n := by
  simp [coeffCLM, toComplexCLM_apply]

theorem opNorm_coeffCLM_le (n : ℤ) :
    ‖(coeffCLM n : CircleRealSobolev s →L[ℝ] ℂ)‖ ≤ CircleSobolev.weight (-s) n :=
  ContinuousLinearMap.opNorm_le_bound _ (CircleSobolev.weight_nonneg (-s) n)
    fun u ↦ by simpa [coeffCLM_apply] using norm_coeff_le u n

private theorem range_toComplex_eq :
    Set.range (toComplex : CircleRealSobolev s → CircleSobolev s ℂ) =
      ⋂ n : ℤ,
        {a : CircleSobolev s ℂ |
          CircleSobolev.coeffCLM (-n) a = star (CircleSobolev.coeffCLM n a)} := by
  ext a
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, CircleSobolev.coeffCLM_apply]
  exact ⟨fun ⟨u, hu⟩ n ↦ hu ▸ u.coeff_neg n, fun h ↦ ⟨⟨a, h⟩, rfl⟩⟩

private theorem isClosed_range_toComplex :
    IsClosed (Set.range (toComplex : CircleRealSobolev s → CircleSobolev s ℂ)) := by
  rw [range_toComplex_eq]
  refine isClosed_iInter fun n ↦ isClosed_eq (CircleSobolev.coeffCLM (-n)).continuous ?_
  exact continuous_star.comp (CircleSobolev.coeffCLM n).continuous

instance : CompleteSpace (CircleRealSobolev s) :=
  (completeSpace_iff_isComplete_range isometry_toComplex.isUniformInducing).2
    isClosed_range_toComplex.isComplete

instance : Inner ℝ (CircleRealSobolev s) :=
  ⟨fun u v ↦ (inner ℂ u.toComplex v.toComplex).re⟩

/-- Definitional unfolding of the real inner product on `CircleRealSobolev s`. -/
theorem inner_def (u v : CircleRealSobolev s) :
    inner ℝ u v = (inner ℂ u.toComplex v.toComplex).re :=
  rfl

instance : InnerProductSpace ℝ (CircleRealSobolev s) where
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℂ) u.toComplex
  conj_inner_symm u v := inner_re_symm (𝕜 := ℂ) v.toComplex u.toComplex
  add_left u v w := by
    rw [inner_def, inner_def, inner_def, toComplex_add, inner_add_left, Complex.add_re]
  smul_left u v r := by
    rw [inner_def, inner_def, toComplex_smul, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul]
    simp

/-- The complex `CircleSobolev s ℂ` inner product of two real Sobolev elements has vanishing
imaginary part. -/
theorem im_inner_toComplex_eq_zero (u v : CircleRealSobolev s) :
    (inner ℂ u.toComplex v.toComplex).im = 0 := by
  have hsum := CircleSobolev.hasSum_inner u.toComplex v.toComplex
  have hconj : HasSum (fun n : ℤ ↦
      starRingEnd ℂ ((CircleSobolev.weight (2 * s) n : ℂ) * inner ℂ (u.coeff n) (v.coeff n)))
      (starRingEnd ℂ (inner ℂ u.toComplex v.toComplex)) :=
    Complex.conjCLE.toContinuousLinearMap.hasSum hsum
  have hconj' : HasSum (fun n : ℤ ↦
      (CircleSobolev.weight (2 * s) (-n) : ℂ) * inner ℂ (u.coeff (-n)) (v.coeff (-n)))
      (starRingEnd ℂ (inner ℂ u.toComplex v.toComplex)) := by
    refine hconj.congr_fun fun n ↦ ?_
    simp only [CircleSobolev.weight_neg_right, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply, star_def, Complex.conj_conj, u.coeff_neg_eq, v.coeff_neg_eq]
  have hconj'' : HasSum (fun n : ℤ ↦
      (CircleSobolev.weight (2 * s) n : ℂ) * inner ℂ (u.coeff n) (v.coeff n))
      (starRingEnd ℂ (inner ℂ u.toComplex v.toComplex)) :=
    (Equiv.neg ℤ).hasSum_iff.1 hconj'
  have heq : starRingEnd ℂ (inner ℂ u.toComplex v.toComplex) = inner ℂ u.toComplex v.toComplex :=
    hconj''.unique hsum
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

/-- Embedding `inner ℝ u v` into `ℂ` recovers `inner ℂ u.toComplex v.toComplex`. -/
theorem ofReal_inner_eq_inner_toComplex (u v : CircleRealSobolev s) :
    ((inner ℝ u v : ℝ) : ℂ) = inner ℂ u.toComplex v.toComplex :=
  Complex.ext (by simp [inner_def]) (by simp [im_inner_toComplex_eq_zero])

/-- Parseval's identity for the real inner product on `CircleRealSobolev s`. -/
theorem hasSum_inner (u v : CircleRealSobolev s) :
    HasSum (fun n ↦ CircleSobolev.weight (2 * s) n * inner ℝ (u.coeff n) (v.coeff n))
      (inner ℝ u v) := by
  have h := Complex.reCLM.hasSum (CircleSobolev.hasSum_inner u.toComplex v.toComplex)
  refine h.congr_fun fun n ↦ ?_
  simp only [Complex.reCLM_apply, toComplex_coeff, Complex.re_ofReal_mul, Complex.inner,
    RCLike.inner_apply]

/-- Series formula for the real inner product on `CircleRealSobolev s`. -/
theorem inner_eq_tsum (u v : CircleRealSobolev s) :
    inner ℝ u v = ∑' n, CircleSobolev.weight (2 * s) n * inner ℝ (u.coeff n) (v.coeff n) :=
  (hasSum_inner u v).tsum_eq.symm

/-- The squared norm of `CircleRealSobolev s` is `∑ₙ (weight s n * ‖u.coeff n‖) ^ 2`. -/
theorem hasSum_sq_weight_mul_norm_coeff (u : CircleRealSobolev s) :
    HasSum (fun n ↦ (CircleSobolev.weight s n * ‖u.coeff n‖) ^ 2) (‖u‖ ^ 2) :=
  CircleSobolev.hasSum_sq_weight_mul_norm_coeff u.toComplex

/-- The squared norm of `CircleRealSobolev s` is `∑ₙ (1 + |n|) ^ (2 s) ‖u.coeff n‖²`. -/
theorem hasSum_norm_sq (u : CircleRealSobolev s) :
    HasSum (fun n ↦ CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) :=
  CircleSobolev.hasSum_norm_sq u.toComplex

/-- Series formula for `‖u‖ ^ 2` on `CircleRealSobolev s`. -/
theorem norm_sq_eq_tsum (u : CircleRealSobolev s) :
    ‖u‖ ^ 2 = ∑' n, CircleSobolev.weight (2 * s) n * ‖u.coeff n‖ ^ 2 :=
  CircleSobolev.norm_sq_eq_tsum u.toComplex

/-- A coefficientwise bound of weighted norms implies the corresponding Sobolev norm bound. -/
theorem norm_le_of_forall_le {u : CircleRealSobolev s} {v : CircleRealSobolev t} {C : ℝ}
    (h : ∀ n, CircleSobolev.weight t n * ‖v.coeff n‖ ≤
      C * (CircleSobolev.weight s n * ‖u.coeff n‖)) :
    ‖v‖ ≤ C * ‖u‖ :=
  CircleSobolev.norm_le_of_forall_le h

/-- Dominated convergence in `CircleRealSobolev s` from convergence of Fourier coefficients. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α} {b : α → CircleRealSobolev s}
    {a : CircleRealSobolev s} {bound : ℤ → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ n, Tendsto (fun x ↦ (b x).coeff n) l (𝓝 (a.coeff n)))
    (hle : ∀ᶠ x in l, ∀ n,
      (CircleSobolev.weight s n * ‖(b x).coeff n - a.coeff n‖) ^ 2 ≤ bound n) :
    Tendsto b l (𝓝 a) := by
  have h := CircleSobolev.tendsto_of_tendsto_coeff hbound hcoeff hle
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simpa only [Function.comp_def, norm_def, toComplex_sub] using h

/-! ### Inclusions between the real Sobolev spaces -/

/-- The continuous real-linear inclusion `H^s →L[ℝ] H^t` for `t ≤ s`, keeping Fourier
coefficients unchanged. -/
def inclusion (h : t ≤ s) : CircleRealSobolev s →L[ℝ] CircleRealSobolev t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨CircleSobolev.inclusion h u.toComplex, fun n ↦ by
        simp only [CircleSobolev.coeff_inclusion, u.coeff_neg]⟩
      map_add' := fun u v ↦ CircleRealSobolev.ext (map_add (CircleSobolev.inclusion h) _ _)
      map_smul' := fun c u ↦ by
        refine CircleRealSobolev.ext ?_
        change CircleSobolev.inclusion h (c • u.toComplex) =
          c • CircleSobolev.inclusion h u.toComplex
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
    1 fun u ↦ by
      rw [one_mul]
      exact CircleSobolev.norm_inclusion_le h u.toComplex

@[simp]
theorem toComplex_inclusion (h : t ≤ s) (u : CircleRealSobolev s) :
    (inclusion h u).toComplex = CircleSobolev.inclusion h u.toComplex :=
  rfl

@[simp]
theorem coeff_inclusion (h : t ≤ s) (u : CircleRealSobolev s) (n : ℤ) :
    (inclusion h u).coeff n = u.coeff n := by
  rw [← toComplex_coeff, toComplex_inclusion, CircleSobolev.coeff_inclusion]
  rfl

@[simp]
theorem inclusion_refl (u : CircleRealSobolev s) : inclusion le_rfl u = u :=
  ext_coeff fun n ↦ coeff_inclusion le_rfl u n

@[simp]
theorem inclusion_inclusion {r : ℝ} (h₁ : r ≤ t) (h₂ : t ≤ s) (u : CircleRealSobolev s) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u :=
  ext_coeff fun n ↦ by simp

theorem inclusion_injective (h : t ≤ s) :
    Function.Injective (inclusion h : CircleRealSobolev s → CircleRealSobolev t) :=
  fun _ _ huv ↦ ext_coeff fun n ↦ by
    have := congrArg (fun w : CircleRealSobolev t ↦ w.coeff n) huv
    simpa using this

theorem norm_inclusion_le (h : t ≤ s) (u : CircleRealSobolev s) : ‖inclusion h u‖ ≤ ‖u‖ :=
  CircleSobolev.norm_inclusion_le h u.toComplex

/-! ### Continuous representative for `1 / 2 < s` and `L²` identification -/

/-- Positivity of the period `2π` for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- For `1 / 2 < s`, the continuous representative of a real Sobolev element has zero imaginary
part everywhere on `AddCircle (2 * π)`. -/
theorem im_toContinuousMap_toComplex_eq_zero (hs : 1 / 2 < s) (u : CircleRealSobolev s)
    (x : AddCircle (2 * π)) :
    (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x).im = 0 := by
  have hhas := (CircleSobolev.hasSum_toContinuousMap (2 * π) hs u.toComplex).mapL
    (ContinuousMap.evalCLM ℂ x)
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum hhas
  have hconj' : HasSum (fun n : ℤ ↦ (AddCircle.fourier (-n) x • u.coeff (-n) : ℂ))
      (starRingEnd ℂ (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x)) := by
    refine hconj.congr_fun fun n ↦ ?_
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply', ContinuousMap.const_apply,
      show (Complex.conjCLE.toContinuousLinearMap : ℂ → ℂ)
        (AddCircle.fourier n x • u.toComplex.coeff n) =
        starRingEnd ℂ (AddCircle.fourier n x • u.toComplex.coeff n) from rfl,
      toComplex_coeff, smul_eq_mul, smul_eq_mul, map_mul, ← AddCircle.fourier_neg, ←
          RCLike.star_def,
      ← u.coeff_neg_eq]
  have hconj'' : HasSum (fun n : ℤ ↦ (AddCircle.fourier n x • u.coeff n : ℂ))
      (starRingEnd ℂ (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x)) :=
    (Equiv.neg ℤ).hasSum_iff.1 hconj'
  have hhas' : HasSum (fun n : ℤ ↦ (AddCircle.fourier n x • u.coeff n : ℂ))
      (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x) := by
    refine hhas.congr_fun fun n ↦ ?_
    rw [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply', ContinuousMap.const_apply]
    rfl
  have heq : starRingEnd ℂ (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x) =
      CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x :=
    hconj''.unique hhas'
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

/-- For `1 / 2 < s`, the real-valued continuous representative on `AddCircle (2 * π)` of an
element of `CircleRealSobolev s`, as a continuous real-linear map. -/
def toRealContinuousMap (hs : 1 / 2 < s) :
    CircleRealSobolev s →L[ℝ] C(AddCircle (2 * π), ℝ) :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨fun x ↦ (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x).re,
        Complex.continuous_re.comp
          (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex).continuous⟩
       map_add' := fun u v ↦ ContinuousMap.ext fun x ↦ by
         simp [toComplex_add, map_add]
       map_smul' := fun c u ↦ ContinuousMap.ext fun x ↦ by
         simp only [ContinuousMap.coe_mk, toComplex_smul, ← Complex.coe_smul, map_smul,
           smul_apply, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply] } :
      CircleRealSobolev s →ₗ[ℝ] C(AddCircle (2 * π), ℝ))
    (√(∑' n, CircleSobolev.weight (-(2 * s)) n)) fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))]
      intro x
      have hre : ‖(CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x).re‖ ≤
          ‖CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x‖ := by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      exact hre.trans ((ContinuousMap.norm_coe_le_norm
        (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex) x).trans
        (CircleSobolev.norm_toContinuousMap_le (2 * π) hs u.toComplex))

/-- Pointwise evaluation of `toRealContinuousMap`. -/
theorem toRealContinuousMap_apply (hs : 1 / 2 < s) (u : CircleRealSobolev s)
    (x : AddCircle (2 * π)) :
    toRealContinuousMap hs u x = (CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x).re :=
  rfl

/-- Coercing `toRealContinuousMap hs u x` to `ℂ` recovers the complex continuous representative
`CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x`. -/
@[simp]
theorem ofReal_toRealContinuousMap_apply (hs : 1 / 2 < s) (u : CircleRealSobolev s)
    (x : AddCircle (2 * π)) :
    ((toRealContinuousMap hs u x : ℝ) : ℂ) =
      CircleSobolev.toContinuousMap (2 * π) hs u.toComplex x :=
  Complex.ext (toRealContinuousMap_apply hs u x) (im_toContinuousMap_toComplex_eq_zero hs u x).symm

/-- `toRealContinuousMap` is injective for `1 / 2 < s`. -/
theorem toRealContinuousMap_injective (hs : 1 / 2 < s) :
    Function.Injective (toRealContinuousMap (s := s) hs) := by
  intro u v huv
  refine toComplex_injective (CircleSobolev.toContinuousMap_injective (2 * π) hs ?_)
  ext x
  rw [← ofReal_toRealContinuousMap_apply hs u x, ← ofReal_toRealContinuousMap_apply hs v x, huv]

/-- Operator-norm bound on `toRealContinuousMap hs`. -/
theorem opNorm_toRealContinuousMap_le (hs : 1 / 2 < s) :
    ‖toRealContinuousMap (s := s) hs‖ ≤ √(∑' n, CircleSobolev.weight (-(2 * s)) n) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Sup-norm bound on `toRealContinuousMap hs u` in terms of `‖u‖`. -/
theorem norm_toRealContinuousMap_le (hs : 1 / 2 < s) (u : CircleRealSobolev s) :
    ‖toRealContinuousMap hs u‖ ≤ √(∑' n, CircleSobolev.weight (-(2 * s)) n) * ‖u‖ :=
  ((toRealContinuousMap hs).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (opNorm_toRealContinuousMap_le hs) (norm_nonneg u))

/-- For `1 / 2 < s`, the Fourier coefficients of `toRealContinuousMap hs u` are `u.coeff`. -/
theorem fourierCoeff_toRealContinuousMap (hs : 1 / 2 < s) (u : CircleRealSobolev s) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ ((toRealContinuousMap hs u x : ℝ) : ℂ)) n = u.coeff n := by
  have heq : (fun x ↦ ((toRealContinuousMap hs u x : ℝ) : ℂ)) =
      CircleSobolev.toContinuousMap (2 * π) hs u.toComplex :=
    funext (ofReal_toRealContinuousMap_apply hs u)
  rw [heq, CircleSobolev.fourierCoeff_toContinuousMap]
  rfl

/-- Compatibility of `toRealContinuousMap` with the Sobolev inclusions `inclusion`. -/
@[simp]
theorem toRealContinuousMap_inclusion {t : ℝ} (ht : 1 / 2 < t) (h : t ≤ s)
    (u : CircleRealSobolev s) :
    toRealContinuousMap ht (inclusion h u) = toRealContinuousMap (ht.trans_le h) u := by
  ext x
  rw [toRealContinuousMap_apply, toRealContinuousMap_apply, toComplex_inclusion,
    CircleSobolev.toContinuousMap_inclusion]

private theorem star_toLpₗᵢ_toComplex_eq (u : CircleRealSobolev 0) :
    star (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex) =
      CircleSobolev.toLpₗᵢ (2 * π) u.toComplex := by
  refine AddCircle.fourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, Lp.fourierCoeff_star,
    CircleSobolev.fourierCoeff_toLpₗᵢ, CircleSobolev.fourierCoeff_toLpₗᵢ,
    toComplex_coeff, toComplex_coeff, u.coeff_neg_eq, star_def, Complex.conj_conj]

/-- The `L²` function `CircleSobolev.toLpₗᵢ (2 * π) u.toComplex` of `u : CircleRealSobolev 0`
has zero imaginary part almost everywhere. -/
theorem im_toLpₗᵢ_toComplex_ae_eq_zero (u : CircleRealSobolev 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 2 * π)),
      (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex x).im = 0 := by
  let F := CircleSobolev.toLpₗᵢ (2 * π) u.toComplex
  have hstar := Lp.coeFn_star F
  have heq : (⇑(star F) : AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle] F := by
    rw [star_toLpₗᵢ_toComplex_eq u]
  filter_upwards [hstar, heq] with x hx1 hx2
  have him := congrArg Complex.im (hx1.symm.trans hx2)
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_im] at him
  linarith

private theorem coeFn_ofRealLp (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π))) :
    (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f : AddCircle (2 * π) → ℂ) =ᵐ[
      AddCircle.haarAddCircle] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

private theorem star_ofRealLp_eq (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π))) :
    star (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f) =
      Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f),
    coeFn_ofRealLp f] with x hx1 hx2
  simp only [Pi.star_apply, hx1, hx2, RCLike.star_def, Complex.conj_ofReal]

private theorem ofRealLp_reLp_eq (u : CircleRealSobolev 0) :
    Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle
        (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle
          (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex)) =
      CircleSobolev.toLpₗᵢ (2 * π) u.toComplex := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLp (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle
      (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex)),
    Complex.reCLM.coeFn_compLpL (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex),
    im_toLpₗᵢ_toComplex_ae_eq_zero u] with x hx1 hx2 him
  rw [hx1]
  apply Complex.ext
  · simpa [Complex.reCLM_apply] using hx2
  · simp [him]

/-- Linear isometric equivalence `CircleRealSobolev 0 ≃ₗᵢ[ℝ] L²(AddCircle (2 * π), ℝ)` for
the normalized Haar probability measure `AddCircle.haarAddCircle`. -/
def toLpₗᵢ :
    CircleRealSobolev 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π)) where
  toFun u :=
    Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex)
  map_add' u v := by
    simp only [toComplex_add, map_add]
  map_smul' c u := by
    rw [toComplex_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul, map_smul]
    rfl
  invFun f :=
    { toComplex :=
        (CircleSobolev.toLpₗᵢ (2 * π)).symm
          (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f)
      coeff_neg := fun n ↦ by
        rw [CircleSobolev.coeff_toLpₗᵢ_symm, CircleSobolev.coeff_toLpₗᵢ_symm]
        have h := Lp.fourierCoeff_star (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f) (-n)
        rwa [star_ofRealLp_eq f, neg_neg] at h }
  left_inv u := by
    refine toComplex_injective ?_
    simp only [ofRealLp_reLp_eq, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := by
    refine Lp.ext ?_
    have hsim : CircleSobolev.toLpₗᵢ (2 * π)
        ((CircleSobolev.toLpₗᵢ (2 * π)).symm
          (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f)) =
        Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f :=
      LinearIsometryEquiv.apply_symm_apply _ _
    filter_upwards [Complex.reCLM.coeFn_compLpL
        (CircleSobolev.toLpₗᵢ (2 * π)
          ((CircleSobolev.toLpₗᵢ (2 * π)).symm
            (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle f))),
      coeFn_ofRealLp f] with x hx1 hx2
    rw [hsim] at hx1 ⊢
    rw [hx1, hx2, Complex.reCLM_apply, Complex.ofReal_re]
  norm_map' u := by
    let g : Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
      Complex.reCLM.compLpL 2 AddCircle.haarAddCircle (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex)
    have hsq : ‖g‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : ‖g‖ ^ 2 =
          ∫ x : AddCircle (2 * π), g x * g x ∂AddCircle.haarAddCircle := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [Real.inner_apply]
      have h2 : ‖u‖ ^ 2 =
          ∫ x : AddCircle (2 * π),
            (inner ℂ (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex x)
              (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex x)).re ∂AddCircle.haarAddCircle := by
        have hF : ‖CircleSobolev.toLpₗᵢ (2 * π) u.toComplex‖ = ‖u‖ :=
          (CircleSobolev.toLpₗᵢ (2 * π)).norm_map u.toComplex
        rw [← hF, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
          ← integral_re (L2.integrable_inner _ _)]
        simp only [RCLike.re_to_complex]
      rw [h1, h2]
      have hof : (fun x ↦ (g x : ℂ)) =ᵐ[AddCircle.haarAddCircle]
          CircleSobolev.toLpₗᵢ (2 * π) u.toComplex := by
        have hae : (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle g :
            AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle]
            CircleSobolev.toLpₗᵢ (2 * π) u.toComplex := by
          rw [ofRealLp_reLp_eq]
        exact (coeFn_ofRealLp g).symm.trans hae
      refine integral_congr_ae ?_
      filter_upwards [hof] with x hx
      rw [← hx]
      simp [sq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Almost everywhere, coercing `toLpₗᵢ u x` to `ℂ` agrees with
`CircleSobolev.toLpₗᵢ (2 * π) u.toComplex x`. -/
theorem ofReal_toLpₗᵢ_ae (u : CircleRealSobolev 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 2 * π)),
      ((toLpₗᵢ u x : ℝ) : ℂ) = CircleSobolev.toLpₗᵢ (2 * π) u.toComplex x := by
  have hae : (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle (toLpₗᵢ u) :
      AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      CircleSobolev.toLpₗᵢ (2 * π) u.toComplex := by
    change Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle
      (Complex.reCLM.compLpL 2 AddCircle.haarAddCircle
        (CircleSobolev.toLpₗᵢ (2 * π) u.toComplex)) =ᵐ[AddCircle.haarAddCircle] _
    rw [ofRealLp_reLp_eq]
  exact (coeFn_ofRealLp (toLpₗᵢ u)).symm.trans hae

/-- The Fourier coefficients of `toLpₗᵢ u` (coerced to `ℂ`) equal `u.coeff`. -/
@[simp]
theorem fourierCoeff_toLpₗᵢ (u : CircleRealSobolev 0) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ ((toLpₗᵢ u x : ℝ) : ℂ)) n = u.coeff n := by
  rw [congrFun (AddCircle.fourierCoeff_congr_ae (ofReal_toLpₗᵢ_ae u)) n,
    CircleSobolev.fourierCoeff_toLpₗᵢ]
  rfl

/-- The Fourier coefficients of `toLpₗᵢ.symm f` are the Fourier coefficients of `f`. -/
@[simp]
theorem coeff_toLpₗᵢ_symm (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := 2 * π))) (n : ℤ) :
    (toLpₗᵢ.symm f).coeff n = AddCircle.fourierCoeff (fun x ↦ ((f x : ℝ) : ℂ)) n := by
  have h : (toLpₗᵢ.symm f).coeff n =
      AddCircle.fourierCoeff (fun x ↦ (((toLpₗᵢ (toLpₗᵢ.symm f)) x : ℝ) : ℂ)) n :=
    (fourierCoeff_toLpₗᵢ (toLpₗᵢ.symm f) n).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

/-- For `1 / 2 < s`, the `L²` class of `inclusion _ u` is the `L²` class of the continuous
representative `toRealContinuousMap hs u`. -/
theorem toLpₗᵢ_inclusion_eq_toLp_toRealContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleRealSobolev s) :
    toLpₗᵢ (inclusion (t := 0) (by linarith) u) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℝ (toRealContinuousMap hs u) := by
  refine toLpₗᵢ.symm.injective ?_
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine ext_coeff fun n ↦ ?_
  rw [coeff_toLpₗᵢ_symm, congrFun (AddCircle.fourierCoeff_congr_ae
      ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) AddCircle.haarAddCircle
        (toRealContinuousMap hs u)).mono fun x hx ↦ congrArg Complex.ofReal hx)) n,
    fourierCoeff_toRealContinuousMap, coeff_inclusion]

/-- The `H⁰` inner product matches the `L²` inner product under `toLpₗᵢ`. -/
theorem inner_toLpₗᵢ (u v : CircleRealSobolev 0) :
    inner ℝ u v = inner ℝ (toLpₗᵢ u) (toLpₗᵢ v) :=
  (toLpₗᵢ.inner_map_map u v).symm

/-- For `1 / 2 < s, t`, the `H⁰` inner product of `u ∈ H^s` and `v ∈ H^t` equals the integral of
their continuous representatives against normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem inner_zero_eq_integral_haarAddCircle {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (u : CircleRealSobolev s) (v : CircleRealSobolev t) :
    inner ℝ (inclusion (t := 0) (by linarith) u) (inclusion (t := 0) (by linarith) v) =
      ∫ x : AddCircle (2 * π),
        toRealContinuousMap hs u x * toRealContinuousMap ht v x ∂AddCircle.haarAddCircle := by
  rw [inner_toLpₗᵢ, toLpₗᵢ_inclusion_eq_toLp_toRealContinuousMap hs u,
    toLpₗᵢ_inclusion_eq_toLp_toRealContinuousMap ht v, ContinuousMap.inner_toLp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

/-- For `1 / 2 < s, t`, the `H⁰` inner product of `u ∈ H^s` and `v ∈ H^t` equals
`(1 / (2 * π)) * ∫ x in (-π)..π, toRealContinuousMap hs u x * toRealContinuousMap ht v x`. -/
theorem inner_zero_eq_integral_toRealContinuousMap {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (u : CircleRealSobolev s) (v : CircleRealSobolev t) :
    inner ℝ (inclusion (t := 0) (by linarith) u) (inclusion (t := 0) (by linarith) v) =
      (1 / (2 * π)) * ∫ x in (-π)..π,
        toRealContinuousMap hs u (x : AddCircle (2 * π)) *
          toRealContinuousMap ht v (x : AddCircle (2 * π)) := by
  rw [inner_zero_eq_integral_haarAddCircle hs ht u v, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) (-π),
    show (-π) + 2 * π = π by ring, smul_eq_mul, one_div]

/-- Continuous real-linear map sending a continuous real-valued `2π`-periodic function to its
element in `CircleRealSobolev 0`. -/
def ofRealContinuousMap : C(AddCircle (2 * π), ℝ) →L[ℝ] CircleRealSobolev 0 :=
  toLpₗᵢ.symm.toLinearIsometry.toContinuousLinearMap.comp
    (ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ)

/-- Under `toLpₗᵢ`, `ofRealContinuousMap f` is the `L²` class of `f`. -/
@[simp]
theorem toLpₗᵢ_ofRealContinuousMap (f : C(AddCircle (2 * π), ℝ)) :
    toLpₗᵢ (ofRealContinuousMap f) =
      ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ f := by
  rw [ofRealContinuousMap, ContinuousLinearMap.comp_apply]
  exact toLpₗᵢ.apply_symm_apply _

/-- The Fourier coefficients of `ofRealContinuousMap f` are the Fourier coefficients of `f`. -/
@[simp]
theorem coeff_ofRealContinuousMap (f : C(AddCircle (2 * π), ℝ)) (n : ℤ) :
    (ofRealContinuousMap f).coeff n = AddCircle.fourierCoeff (fun x ↦ ((f x : ℝ) : ℂ)) n := by
  rw [ofRealContinuousMap, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    coeff_toLpₗᵢ_symm]
  exact congrFun (AddCircle.fourierCoeff_congr_ae
    ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) AddCircle.haarAddCircle f).mono fun x hx ↦
      congrArg Complex.ofReal hx)) n

/-- Applying `ofRealContinuousMap` to `toRealContinuousMap hs u` recovers `u` in `H⁰`. -/
@[simp]
theorem ofRealContinuousMap_toRealContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleRealSobolev s) :
    ofRealContinuousMap (toRealContinuousMap hs u) = inclusion (t := 0) (by linarith) u :=
  ext_coeff fun n ↦ by simp

/-- The `H⁰` norm of `ofRealContinuousMap f` is bounded by the sup norm of `f`. -/
theorem norm_ofRealContinuousMap_le (f : C(AddCircle (2 * π), ℝ)) :
    ‖ofRealContinuousMap f‖ ≤ ‖f‖ := by
  have h1 : ‖ofRealContinuousMap f‖ =
      ‖ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ f‖ := by
    rw [ofRealContinuousMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    exact toLpₗᵢ.symm.norm_map _
  have h2 := ContinuousMap.toLp_norm_le (E := ℝ) (p := 2) (𝕜 := ℝ)
    (AddCircle.haarAddCircle (T := 2 * π))
  have hm : (measureUnivNNReal (AddCircle.haarAddCircle (T := 2 * π)) : ℝ) = 1 := by
    simp [measureUnivNNReal, measure_univ]
  have hle := (ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ).le_opNorm f
  have hnorm1 : ‖(ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ :
      C(AddCircle (2 * π), ℝ) →L[ℝ] Lp ℝ 2 AddCircle.haarAddCircle)‖ ≤ 1 := by
    refine h2.trans_eq ?_
    rw [← NNReal.coe_one, ← NNReal.coe_rpow]
    congr 1
    ext
    simp [hm]
  calc
    ‖ofRealContinuousMap f‖
      = ‖ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ f‖ := h1
    _ ≤ ‖(ContinuousMap.toLp (E := ℝ) 2 AddCircle.haarAddCircle ℝ :
        C(AddCircle (2 * π), ℝ) →L[ℝ] Lp ℝ 2 AddCircle.haarAddCircle)‖ * ‖f‖ := hle
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-! ### Real Fourier synthesis and trigonometric modes -/

/-- Construct an element of `CircleRealSobolev s` from a conjugate-symmetric coefficient sequence
satisfying `Memℓp (fun n ↦ CircleSobolev.weight s n • c n) 2`. -/
def ofRealCoeff (c : ℤ → ℂ) (hc_neg : ∀ n : ℤ, c (-n) = star (c n))
    (hc_mem : Memℓp (fun n ↦ CircleSobolev.weight s n • c n) 2) : CircleRealSobolev s where
  toComplex := ⟨c, hc_mem⟩
  coeff_neg := hc_neg

@[simp]
theorem toComplex_ofRealCoeff (c : ℤ → ℂ) (hc_neg : ∀ n : ℤ, c (-n) = star (c n))
    (hc_mem : Memℓp (fun n ↦ CircleSobolev.weight s n • c n) 2) :
    (ofRealCoeff c hc_neg hc_mem).toComplex = ⟨c, hc_mem⟩ :=
  rfl

@[simp]
theorem coeff_ofRealCoeff (c : ℤ → ℂ) (hc_neg : ∀ n : ℤ, c (-n) = star (c n))
    (hc_mem : Memℓp (fun n ↦ CircleSobolev.weight s n • c n) 2) (n : ℤ) :
    (ofRealCoeff c hc_neg hc_mem).coeff n = c n :=
  rfl

/-- Construct an element of `CircleRealSobolev s` from a conjugate-symmetric coefficient sequence
with summable weighted `ℓ²` energy `∑ₙ (weight s n * ‖c n‖) ^ 2`. -/
def ofRealCoeffOfSummable (c : ℤ → ℂ) (hc_neg : ∀ n : ℤ, c (-n) = star (c n))
    (hc_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖c n‖) ^ 2) :
    CircleRealSobolev s :=
  ofRealCoeff c hc_neg ((CircleSobolev.memℓp_weight_smul_iff c).2 hc_sum)

@[simp]
theorem coeff_ofRealCoeffOfSummable (c : ℤ → ℂ) (hc_neg : ∀ n : ℤ, c (-n) = star (c n))
    (hc_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖c n‖) ^ 2) (n : ℤ) :
    (ofRealCoeffOfSummable c hc_neg hc_sum).coeff n = c n :=
  rfl

/-- The real cosine mode `x ↦ v * cos (k * x)` in `CircleRealSobolev s`. -/
def cosMode (k : ℤ) (v : ℝ) : CircleRealSobolev s where
  toComplex := CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2)
  coeff_neg n := by
    simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
      Pi.single_apply, star_add]
    rw [add_comm]
    by_cases h1 : n = k <;> by_cases h2 : n = -k
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [h1, star_div₀]
    · have hne : k ≠ -k := fun h ↦ h2 (h1.trans h)
      simp [h1, hne, hne.symm, star_div₀]
    · have hne : k ≠ -k := fun h ↦ h1 (h2.trans h.symm)
      simp [h2, hne, hne.symm, star_div₀]
    · simp [h1, h2, neg_eq_iff_eq_neg]

/-- The real sine mode `x ↦ v * sin (k * x)` in `CircleRealSobolev s`. -/
def sinMode (k : ℤ) (v : ℝ) : CircleRealSobolev s where
  toComplex := CircleSobolev.single k (-(v : ℂ) * I / 2) +
    CircleSobolev.single (-k) ((v : ℂ) * I / 2)
  coeff_neg n := by
    simp only [CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_single,
      Pi.single_apply, star_add]
    rw [add_comm]
    by_cases h1 : n = k <;> by_cases h2 : n = -k
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [h1, star_div₀]
    · have hne : k ≠ -k := fun h ↦ h2 (h1.trans h)
      simp [h1, hne, hne.symm, star_div₀]
    · have hne : k ≠ -k := fun h ↦ h1 (h2.trans h.symm)
      simp [h2, hne, hne.symm, star_div₀]
    · simp [h1, h2, neg_eq_iff_eq_neg]

/-- The constant function `x ↦ v` in `CircleRealSobolev s`, defined as `cosMode 0 v`. -/
def constMode (v : ℝ) : CircleRealSobolev s :=
  cosMode 0 v

@[simp]
theorem coeff_cosMode (k : ℤ) (v : ℝ) (n : ℤ) :
    (cosMode (s := s) k v).coeff n =
      (Pi.single k ((v : ℂ) / 2) : ℤ → ℂ) n + (Pi.single (-k) ((v : ℂ) / 2) : ℤ → ℂ) n := by
  simp [coeff_def, cosMode]

@[simp]
theorem coeff_sinMode (k : ℤ) (v : ℝ) (n : ℤ) :
    (sinMode (s := s) k v).coeff n =
      (Pi.single k (-(v : ℂ) * I / 2) : ℤ → ℂ) n +
        (Pi.single (-k) ((v : ℂ) * I / 2) : ℤ → ℂ) n := by
  simp [coeff_def, sinMode]

@[simp]
theorem coeff_constMode (v : ℝ) (n : ℤ) :
    (constMode (s := s) v).coeff n = (Pi.single 0 (v : ℂ) : ℤ → ℂ) n := by
  rw [constMode, coeff_cosMode, neg_zero]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

@[simp]
theorem cosMode_zero_right (k : ℤ) : (cosMode (s := s) k 0) = 0 :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem sinMode_zero_left (v : ℝ) : (sinMode (s := s) 0 v) = 0 :=
  ext_coeff fun n ↦ by
    simp only [coeff_sinMode, coeff_zero, neg_zero, Pi.single_apply]
    split_ifs <;> ring

@[simp]
theorem sinMode_zero_right (k : ℤ) : (sinMode (s := s) k 0) = 0 :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem constMode_zero : (constMode (s := s) 0) = 0 :=
  cosMode_zero_right 0

theorem cosMode_add (k : ℤ) (v w : ℝ) :
    (cosMode (s := s) k (v + w)) = cosMode k v + cosMode k w :=
  ext_coeff fun n ↦ by
    simp only [coeff_cosMode, coeff_add, Pi.single_apply, Complex.ofReal_add]
    split_ifs <;> ring

theorem cosMode_smul (k : ℤ) (c v : ℝ) :
    (cosMode (s := s) k (c * v)) = c • cosMode k v :=
  ext_coeff fun n ↦ by
    simp only [coeff_cosMode, coeff_smul, Pi.single_apply, Complex.ofReal_mul, Complex.real_smul]
    split_ifs <;> ring

theorem cosMode_neg_index (k : ℤ) (v : ℝ) :
    (cosMode (s := s) (-k) v) = cosMode k v :=
  ext_coeff fun n ↦ by simp only [coeff_cosMode, neg_neg, add_comm]

theorem sinMode_add (k : ℤ) (v w : ℝ) :
    (sinMode (s := s) k (v + w)) = sinMode k v + sinMode k w :=
  ext_coeff fun n ↦ by
    simp only [coeff_sinMode, coeff_add, Pi.single_apply, Complex.ofReal_add]
    split_ifs <;> ring

theorem sinMode_smul (k : ℤ) (c v : ℝ) :
    (sinMode (s := s) k (c * v)) = c • sinMode k v :=
  ext_coeff fun n ↦ by
    simp only [coeff_sinMode, coeff_smul, Pi.single_apply, Complex.ofReal_mul, Complex.real_smul]
    split_ifs <;> ring

theorem sinMode_neg_index (k : ℤ) (v : ℝ) :
    (sinMode (s := s) (-k) v) = -sinMode k v :=
  ext_coeff fun n ↦ by
    simp only [coeff_sinMode, coeff_neg_apply, neg_neg, Pi.single_apply]
    split_ifs <;> ring

theorem constMode_add (v w : ℝ) :
    (constMode (s := s) (v + w)) = constMode v + constMode w :=
  cosMode_add 0 v w

theorem constMode_smul (c v : ℝ) :
    (constMode (s := s) (c * v)) = c • constMode v :=
  cosMode_smul 0 c v

theorem cosMode_neg (k : ℤ) (v : ℝ) : (cosMode (s := s) k (-v)) = -cosMode k v := by
  rw [neg_eq_neg_one_mul, cosMode_smul, neg_one_smul]

theorem sinMode_neg (k : ℤ) (v : ℝ) : (sinMode (s := s) k (-v)) = -sinMode k v := by
  rw [neg_eq_neg_one_mul, sinMode_smul, neg_one_smul]

theorem constMode_neg (v : ℝ) : (constMode (s := s) (-v)) = -constMode v :=
  cosMode_neg 0 v

@[simp]
theorem inclusion_cosMode (h : t ≤ s) (k : ℤ) (v : ℝ) :
    inclusion h (cosMode k v) = cosMode k v :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem inclusion_sinMode (h : t ≤ s) (k : ℤ) (v : ℝ) :
    inclusion h (sinMode k v) = sinMode k v :=
  ext_coeff fun n ↦ by simp

@[simp]
theorem inclusion_constMode (h : t ≤ s) (v : ℝ) :
    inclusion h (constMode v) = constMode v :=
  inclusion_cosMode h 0 v

private theorem fourier_two_pi_coe_apply (k : ℤ) (x : ℝ) :
    AddCircle.fourier (T := 2 * π) k (x : AddCircle (2 * π)) =
      (Real.cos (k * x) : ℂ) + (Real.sin (k * x) : ℂ) * I := by
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  have hexp : 2 * (π : ℂ) * I * k * x / ((2 * π : ℝ) : ℂ) = ((k * x : ℝ) : ℂ) * I := by
    push_cast
    field_simp [h2pi]
  rw [AddCircle.fourier_coe_apply, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- For `1 / 2 < s`, the continuous representative of `cosMode k v` at `(x : AddCircle (2 * π))`
equals `v * Real.cos (k * x)`. -/
@[simp]
theorem toRealContinuousMap_cosMode (hs : 1 / 2 < s) (k : ℤ) (v x : ℝ) :
    toRealContinuousMap hs (cosMode k v) (x : AddCircle (2 * π)) = v * Real.cos (k * x) := by
  rw [← Complex.ofReal_inj, ofReal_toRealContinuousMap_apply]
  have hto : (cosMode (s := s) k v).toComplex =
      CircleSobolev.single k ((v : ℂ) / 2) + CircleSobolev.single (-k) ((v : ℂ) / 2) := rfl
  rw [hto, map_add, add_apply, CircleSobolev.toContinuousMap_single,
    CircleSobolev.toContinuousMap_single]
  simp only [ContinuousMap.smul_apply', ContinuousMap.const_apply]
  simp only [smul_eq_mul, fourier_two_pi_coe_apply, Int.cast_neg, neg_mul, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- For `1 / 2 < s`, the continuous representative of `sinMode k v` at `(x : AddCircle (2 * π))`
equals `v * Real.sin (k * x)`. -/
@[simp]
theorem toRealContinuousMap_sinMode (hs : 1 / 2 < s) (k : ℤ) (v x : ℝ) :
    toRealContinuousMap hs (sinMode k v) (x : AddCircle (2 * π)) = v * Real.sin (k * x) := by
  rw [← Complex.ofReal_inj, ofReal_toRealContinuousMap_apply]
  have hto : (sinMode (s := s) k v).toComplex =
      CircleSobolev.single k (-(v : ℂ) * I / 2) +
        CircleSobolev.single (-k) ((v : ℂ) * I / 2) := rfl
  rw [hto, map_add, add_apply, CircleSobolev.toContinuousMap_single,
    CircleSobolev.toContinuousMap_single]
  simp only [ContinuousMap.smul_apply', ContinuousMap.const_apply]
  simp only [smul_eq_mul, fourier_two_pi_coe_apply, Int.cast_neg, neg_mul, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
  linear_combination -(v : ℂ) * (Real.sin ((k : ℝ) * x) : ℂ) * Complex.I_sq

/-- For `1 / 2 < s`, the continuous representative of `constMode v` is identically `v`. -/
@[simp]
theorem toRealContinuousMap_constMode (hs : 1 / 2 < s) (v : ℝ) (x : AddCircle (2 * π)) :
    toRealContinuousMap hs (constMode v) x = v := by
  induction x using QuotientAddGroup.induction_on with | H x =>
  rw [constMode, toRealContinuousMap_cosMode]
  simp

/-- Squared norm of `constMode v` in `CircleRealSobolev s`. -/
theorem norm_constMode (v : ℝ) : ‖(constMode (s := s) v)‖ = |v| := by
  have hsq : ‖(constMode (s := s) v)‖ ^ 2 = |v| ^ 2 := by
    have h := hasSum_norm_sq (constMode (s := s) v)
    rw [← h.tsum_eq, tsum_eq_single (0 : ℤ)]
    · simp [CircleSobolev.weight_def, sq_abs]
    · intro n hn
      have h0 : (constMode (s := s) v).coeff n = 0 := by simp [hn]
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg v) two_ne_zero).1 hsq

/-- Squared norm of `cosMode k v` in `CircleRealSobolev s` for `k ≠ 0`. -/
theorem norm_cosMode_sq {k : ℤ} (hk : k ≠ 0) (v : ℝ) :
    ‖(cosMode (s := s) k v)‖ ^ 2 = CircleSobolev.weight (2 * s) k * v ^ 2 / 2 := by
  have h := hasSum_norm_sq (cosMode (s := s) k v)
  rw [← h.tsum_eq]
  have hne : k ≠ -k := fun hkn ↦ hk (by omega)
  have hts : ∑' n : ℤ, CircleSobolev.weight (2 * s) n * ‖(cosMode (s := s) k v).coeff n‖ ^ 2 =
      ∑ n ∈ ({k, -k} : Finset ℤ),
        CircleSobolev.weight (2 * s) n * ‖(cosMode (s := s) k v).coeff n‖ ^ 2 := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h0 : (cosMode (s := s) k v).coeff n = 0 := by
      simp [coeff_cosMode, hn.1, hn.2]
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hts, Finset.sum_pair hne]
  have h1 : ‖(cosMode (s := s) k v).coeff k‖ ^ 2 = v ^ 2 / 4 := by
    simp only [coeff_cosMode, hne, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq,
      not_false_eq_true, add_zero, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    rw [div_pow, sq_abs]
    ring
  have h2 : ‖(cosMode (s := s) k v).coeff (-k)‖ ^ 2 = v ^ 2 / 4 := by
    simp only [coeff_cosMode, hne.symm, Pi.single_eq_of_ne, ne_eq, not_false_eq_true,
      Pi.single_eq_same, zero_add, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    rw [div_pow, sq_abs]
    ring
  rw [h1, h2, CircleSobolev.weight_neg_right]
  ring

/-- Squared norm of `sinMode k v` in `CircleRealSobolev s` for `k ≠ 0`. -/
theorem norm_sinMode_sq {k : ℤ} (hk : k ≠ 0) (v : ℝ) :
    ‖(sinMode (s := s) k v)‖ ^ 2 = CircleSobolev.weight (2 * s) k * v ^ 2 / 2 := by
  have h := hasSum_norm_sq (sinMode (s := s) k v)
  rw [← h.tsum_eq]
  have hne : k ≠ -k := fun hkn ↦ hk (by omega)
  have hts : ∑' n : ℤ, CircleSobolev.weight (2 * s) n * ‖(sinMode (s := s) k v).coeff n‖ ^ 2 =
      ∑ n ∈ ({k, -k} : Finset ℤ),
        CircleSobolev.weight (2 * s) n * ‖(sinMode (s := s) k v).coeff n‖ ^ 2 := by
    refine tsum_eq_sum fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have h0 : (sinMode (s := s) k v).coeff n = 0 := by
      simp [coeff_sinMode, hn.1, hn.2]
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [hts, Finset.sum_pair hne]
  have h1 : ‖(sinMode (s := s) k v).coeff k‖ ^ 2 = v ^ 2 / 4 := by
    simp only [coeff_sinMode, hne, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq,
      not_false_eq_true, add_zero, Complex.norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_pow, sq_abs]
    ring
  have h2 : ‖(sinMode (s := s) k v).coeff (-k)‖ ^ 2 = v ^ 2 / 4 := by
    simp only [coeff_sinMode, hne.symm, Pi.single_eq_of_ne, ne_eq, not_false_eq_true,
      Pi.single_eq_same, zero_add, Complex.norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_pow, sq_abs]
    ring
  rw [h1, h2, CircleSobolev.weight_neg_right]
  ring

/-- Every cosine mode is orthogonal to every sine mode in `CircleRealSobolev s`. -/
theorem inner_cosMode_sinMode (k m : ℤ) (v w : ℝ) :
    inner ℝ (cosMode (s := s) k v) (sinMode (s := s) m w) = 0 := by
  rw [inner_eq_tsum]
  have hzero (n : ℤ) :
      CircleSobolev.weight (2 * s) n *
        inner ℝ ((cosMode (s := s) k v).coeff n) ((sinMode (s := s) m w).coeff n) = 0 := by
    have him : ((cosMode (s := s) k v).coeff n).im = 0 := by
      simp only [coeff_cosMode, Complex.add_im, Pi.single_apply]
      split_ifs <;> simp
    have hre : ((sinMode (s := s) m w).coeff n).re = 0 := by
      simp only [coeff_sinMode, Complex.add_re, Pi.single_apply]
      split_ifs <;> simp
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
    ring
  simp_rw [hzero, tsum_zero]

/-- Cosine modes of distinct frequency magnitudes are orthogonal in `CircleRealSobolev s`. -/
theorem inner_cosMode_cosMode_of_ne {k m : ℤ} (h1 : k ≠ m) (h2 : k ≠ -m) (v w : ℝ) :
    inner ℝ (cosMode (s := s) k v) (cosMode (s := s) m w) = 0 := by
  rw [inner_eq_tsum]
  have hzero (n : ℤ) :
      CircleSobolev.weight (2 * s) n *
        inner ℝ ((cosMode (s := s) k v).coeff n) ((cosMode (s := s) m w).coeff n) = 0 := by
    by_cases hnk : n = k ∨ n = -k
    · have hnm : n ≠ m ∧ n ≠ -m := by
        rcases hnk with rfl | rfl <;> exact ⟨by omega, by omega⟩
      have hm0 : (cosMode (s := s) m w).coeff n = 0 := by
        simp [coeff_cosMode, hnm.1, hnm.2]
      simp [hm0]
    · push Not at hnk
      have hk0 : (cosMode (s := s) k v).coeff n = 0 := by
        simp [coeff_cosMode, hnk.1, hnk.2]
      simp [hk0]
  simp_rw [hzero, tsum_zero]

/-- Sine modes of distinct frequency magnitudes are orthogonal in `CircleRealSobolev s`. -/
theorem inner_sinMode_sinMode_of_ne {k m : ℤ} (h1 : k ≠ m) (h2 : k ≠ -m) (v w : ℝ) :
    inner ℝ (sinMode (s := s) k v) (sinMode (s := s) m w) = 0 := by
  rw [inner_eq_tsum]
  have hzero (n : ℤ) :
      CircleSobolev.weight (2 * s) n *
        inner ℝ ((sinMode (s := s) k v).coeff n) ((sinMode (s := s) m w).coeff n) = 0 := by
    by_cases hnk : n = k ∨ n = -k
    · have hnm : n ≠ m ∧ n ≠ -m := by
        rcases hnk with rfl | rfl <;> exact ⟨by omega, by omega⟩
      have hm0 : (sinMode (s := s) m w).coeff n = 0 := by
        simp [coeff_sinMode, hnm.1, hnm.2]
      simp [hm0]
    · push Not at hnk
      have hk0 : (sinMode (s := s) k v).coeff n = 0 := by
        simp [coeff_sinMode, hnk.1, hnk.2]
      simp [hk0]
  simp_rw [hzero, tsum_zero]

/-- Inner product of two cosine modes of the same nonzero frequency `k ≠ 0`. -/
theorem inner_cosMode_cosMode {k : ℤ} (hk : k ≠ 0) (v w : ℝ) :
    inner ℝ (cosMode (s := s) k v) (cosMode (s := s) k w) =
      CircleSobolev.weight (2 * s) k * (v * w) / 2 := by
  rw [← mul_one v, cosMode_smul, ← mul_one w, cosMode_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_cosMode_sq hk 1]
  ring

/-- Inner product of two sine modes of the same nonzero frequency `k ≠ 0`. -/
theorem inner_sinMode_sinMode {k : ℤ} (hk : k ≠ 0) (v w : ℝ) :
    inner ℝ (sinMode (s := s) k v) (sinMode (s := s) k w) =
      CircleSobolev.weight (2 * s) k * (v * w) / 2 := by
  rw [← mul_one v, sinMode_smul, ← mul_one w, sinMode_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sinMode_sq hk 1]
  ring

/-- Inner product of two constant modes in `CircleRealSobolev s`. -/
theorem inner_constMode_constMode (v w : ℝ) :
    inner ℝ (constMode (s := s) v) (constMode (s := s) w) = v * w := by
  rw [← mul_one v, constMode_smul, ← mul_one w, constMode_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_constMode 1]
  norm_num

/-- A constant mode is orthogonal to every cosine mode of nonzero frequency. -/
theorem inner_constMode_cosMode_of_ne {k : ℤ} (hk : k ≠ 0) (v w : ℝ) :
    inner ℝ (constMode (s := s) v) (cosMode (s := s) k w) = 0 :=
  inner_cosMode_cosMode_of_ne hk.symm (by omega) v w

/-- A constant mode is orthogonal to every sine mode. -/
theorem inner_constMode_sinMode (k : ℤ) (v w : ℝ) :
    inner ℝ (constMode (s := s) v) (sinMode (s := s) k w) = 0 :=
  inner_cosMode_sinMode 0 k v w

/-! ### Equivalence between `(1 + |k|) ^ s` and `(1 + k ^ 2) ^ (s / 2)` weights -/

/-- Elementary comparison `1 + k ^ 2 ≤ (1 + |k|) ^ 2`. -/
private theorem one_add_sq_le_one_add_abs_sq (k : ℤ) :
    1 + (k : ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by
  have habs : 0 ≤ |(k : ℝ)| := abs_nonneg _
  rw [← sq_abs (k : ℝ)]
  nlinarith

/-- Elementary comparison `(1 + |k|) ^ 2 ≤ 2 * (1 + k ^ 2)`. -/
private theorem one_add_abs_sq_le (k : ℤ) :
    (1 + |(k : ℝ)|) ^ 2 ≤ 2 * (1 + (k : ℝ) ^ 2) := by
  rw [← sq_abs (k : ℝ)]
  nlinarith [sq_nonneg (1 - |(k : ℝ)|)]

private theorem weight_eq_sq_rpow_half (s : ℝ) (k : ℤ) :
    CircleSobolev.weight s k = ((1 + |(k : ℝ)|) ^ 2) ^ (s / 2) := by
  rw [CircleSobolev.weight_def, ← Real.rpow_natCast (1 + |(k : ℝ)|) 2,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem weight_two_mul_eq_sq_rpow (s : ℝ) (k : ℤ) :
    CircleSobolev.weight (2 * s) k = ((1 + |(k : ℝ)|) ^ 2) ^ s := by
  rw [CircleSobolev.weight_def, ← Real.rpow_natCast (1 + |(k : ℝ)|) 2,
    ← Real.rpow_mul (by positivity)]
  congr 1

/-- For `0 ≤ s`, `(1 + k ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k`. -/
theorem one_add_sq_rpow_half_le_weight {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    (1 + (k : ℝ) ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k := by
  rw [weight_eq_sq_rpow_half]
  exact Real.rpow_le_rpow (by positivity) (one_add_sq_le_one_add_abs_sq k)
    (div_nonneg hs zero_le_two)

/-- For `0 ≤ s`, `CircleSobolev.weight s k ≤ 2 ^ (s / 2) * (1 + k ^ 2) ^ (s / 2)`. -/
theorem weight_le_two_rpow_half_mul_one_add_sq_rpow_half {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    CircleSobolev.weight s k ≤ 2 ^ (s / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2) := by
  rw [weight_eq_sq_rpow_half, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_sq_le k) (div_nonneg hs zero_le_two)

/-- For `s ≤ 0`, `2 ^ (s / 2) * (1 + k ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k`. -/
theorem two_rpow_half_mul_one_add_sq_rpow_half_le_weight {s : ℝ} (hs : s ≤ 0) (k : ℤ) :
    2 ^ (s / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k := by
  rw [weight_eq_sq_rpow_half, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_abs_sq_le k)
    (div_nonpos_of_nonpos_of_nonneg hs zero_le_two)

/-- For `s ≤ 0`, `CircleSobolev.weight s k ≤ (1 + k ^ 2) ^ (s / 2)`. -/
theorem weight_le_one_add_sq_rpow_half {s : ℝ} (hs : s ≤ 0) (k : ℤ) :
    CircleSobolev.weight s k ≤ (1 + (k : ℝ) ^ 2) ^ (s / 2) := by
  rw [weight_eq_sq_rpow_half]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_sq_le_one_add_abs_sq k)
    (div_nonpos_of_nonpos_of_nonneg hs zero_le_two)

/-- Lower weight comparison for arbitrary `s : ℝ`:
`2 ^ (-|s| / 2) * (1 + k ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k`. -/
theorem two_rpow_neg_abs_half_mul_one_add_sq_le_weight (s : ℝ) (k : ℤ) :
    2 ^ (-|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2) ≤ CircleSobolev.weight s k := by
  rcases le_total 0 s with hs | hs
  · have h1 : (2 : ℝ) ^ (-|s| / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [abs_nonneg s])
    calc
      2 ^ (-|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2)
        ≤ 1 * (1 + (k : ℝ) ^ 2) ^ (s / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)
      _ = (1 + (k : ℝ) ^ 2) ^ (s / 2) := one_mul _
      _ ≤ CircleSobolev.weight s k := one_add_sq_rpow_half_le_weight hs k
  · rw [abs_of_nonpos hs, neg_neg]
    exact two_rpow_half_mul_one_add_sq_rpow_half_le_weight hs k

/-- Upper weight comparison for arbitrary `s : ℝ`:
`CircleSobolev.weight s k ≤ 2 ^ (|s| / 2) * (1 + k ^ 2) ^ (s / 2)`. -/
theorem weight_le_two_rpow_abs_half_mul_one_add_sq (s : ℝ) (k : ℤ) :
    CircleSobolev.weight s k ≤ 2 ^ (|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact weight_le_two_rpow_half_mul_one_add_sq_rpow_half hs k
  · have h1 : (1 : ℝ) ≤ 2 ^ (|s| / 2) := Real.one_le_rpow one_le_two (by positivity)
    calc
      CircleSobolev.weight s k
        ≤ 1 * (1 + (k : ℝ) ^ 2) ^ (s / 2) := by
          rw [one_mul]
          exact weight_le_one_add_sq_rpow_half hs k
      _ ≤ 2 ^ (|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (s / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)

/-- For `0 ≤ s`, `(1 + k ^ 2) ^ s ≤ CircleSobolev.weight (2 * s) k`. -/
theorem one_add_sq_rpow_le_weight_two_mul {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    (1 + (k : ℝ) ^ 2) ^ s ≤ CircleSobolev.weight (2 * s) k := by
  rw [weight_two_mul_eq_sq_rpow]
  exact Real.rpow_le_rpow (by positivity) (one_add_sq_le_one_add_abs_sq k) hs

/-- For `0 ≤ s`, `CircleSobolev.weight (2 * s) k ≤ 2 ^ s * (1 + k ^ 2) ^ s`. -/
theorem weight_two_mul_le_two_rpow_mul_one_add_sq_rpow {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    CircleSobolev.weight (2 * s) k ≤ 2 ^ s * (1 + (k : ℝ) ^ 2) ^ s := by
  rw [weight_two_mul_eq_sq_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_sq_le k) hs

/-- Squared weight comparison `(1 + k ^ 2) ^ s ≤ 2 ^ |s| * CircleSobolev.weight (2 * s) k` for
arbitrary `s : ℝ`. -/
theorem one_add_sq_rpow_le_two_rpow_abs_mul_weight_two_mul (s : ℝ) (k : ℤ) :
    (1 + (k : ℝ) ^ 2) ^ s ≤ 2 ^ |s| * CircleSobolev.weight (2 * s) k := by
  have hpos : (0 : ℝ) < 2 ^ |s| := by positivity
  have h1 : (2 : ℝ) ^ (-|s|) * (1 + (k : ℝ) ^ 2) ^ s ≤ CircleSobolev.weight (2 * s) k := by
    rcases le_total 0 s with hs | hs
    · have h2 : (2 : ℝ) ^ (-|s|) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [abs_nonneg s])
      calc
        2 ^ (-|s|) * (1 + (k : ℝ) ^ 2) ^ s
          ≤ 1 * (1 + (k : ℝ) ^ 2) ^ s :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
        _ = (1 + (k : ℝ) ^ 2) ^ s := one_mul _
        _ ≤ CircleSobolev.weight (2 * s) k := one_add_sq_rpow_le_weight_two_mul hs k
    · rw [abs_of_nonpos hs, neg_neg, weight_two_mul_eq_sq_rpow,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_abs_sq_le k) hs
  rw [Real.rpow_neg zero_le_two] at h1
  calc
    (1 + (k : ℝ) ^ 2) ^ s
      = 2 ^ |s| * ((2 ^ |s|)⁻¹ * (1 + (k : ℝ) ^ 2) ^ s) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ 2 ^ |s| * CircleSobolev.weight (2 * s) k :=
        mul_le_mul_of_nonneg_left h1 hpos.le

/-- Squared weight comparison `CircleSobolev.weight (2 * s) k ≤ 2 ^ |s| * (1 + k ^ 2) ^ s` for
arbitrary `s : ℝ`. -/
theorem weight_two_mul_le_two_rpow_abs_mul_one_add_sq_rpow (s : ℝ) (k : ℤ) :
    CircleSobolev.weight (2 * s) k ≤ 2 ^ |s| * (1 + (k : ℝ) ^ 2) ^ s := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact weight_two_mul_le_two_rpow_mul_one_add_sq_rpow hs k
  · have h1 : (1 : ℝ) ≤ 2 ^ |s| := Real.one_le_rpow one_le_two (abs_nonneg _)
    have hle : CircleSobolev.weight (2 * s) k ≤ (1 + (k : ℝ) ^ 2) ^ s := by
      rw [weight_two_mul_eq_sq_rpow]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_sq_le_one_add_abs_sq k) hs
    calc
      CircleSobolev.weight (2 * s) k
        ≤ 1 * (1 + (k : ℝ) ^ 2) ^ s := by rwa [one_mul]
      _ ≤ 2 ^ |s| * (1 + (k : ℝ) ^ 2) ^ s :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by positivity) _)

/-- Equivalence of weighted `ℓ²` summability between the `(1 + k ^ 2) ^ s` and
`CircleSobolev.weight (2 * s)` weights. -/
theorem summable_one_add_sq_rpow_mul_norm_sq_iff (s : ℝ) (c : ℤ → ℂ) :
    (Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) ↔
      Summable fun k : ℤ ↦ CircleSobolev.weight (2 * s) k * ‖c k‖ ^ 2 := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (CircleSobolev.weight_nonneg _ k) (sq_nonneg _)) (fun k ↦ ?_)
      (h.mul_left (2 ^ |s|))
    calc
      CircleSobolev.weight (2 * s) k * ‖c k‖ ^ 2
        ≤ (2 ^ |s| * (1 + (k : ℝ) ^ 2) ^ s) * ‖c k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (weight_two_mul_le_two_rpow_abs_mul_one_add_sq_rpow s k) (sq_nonneg _)
      _ = 2 ^ |s| * ((1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := by ring
  · intro h
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (fun k ↦ ?_)
      (h.mul_left (2 ^ |s|))
    calc
      (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2
        ≤ (2 ^ |s| * CircleSobolev.weight (2 * s) k) * ‖c k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (one_add_sq_rpow_le_two_rpow_abs_mul_weight_two_mul s k) (sq_nonneg _)
      _ = 2 ^ |s| * (CircleSobolev.weight (2 * s) k * ‖c k‖ ^ 2) := by ring

/-- Every `u : CircleRealSobolev s` has summable `(1 + k ^ 2) ^ s * ‖u.coeff k‖ ^ 2`. -/
theorem summable_one_add_sq_mul_norm_coeff_sq (u : CircleRealSobolev s) :
    Summable fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2 :=
  (summable_one_add_sq_rpow_mul_norm_sq_iff s u.coeff).2 (hasSum_norm_sq u).summable

/-- Upper bound `∑ₖ (1 + k ^ 2) ^ s * ‖u.coeff k‖ ^ 2 ≤ 2 ^ |s| * ‖u‖ ^ 2`. -/
theorem tsum_one_add_sq_mul_norm_sq_le (u : CircleRealSobolev s) :
    ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2 ≤ 2 ^ |s| * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum, ← tsum_mul_left]
  refine (summable_one_add_sq_mul_norm_coeff_sq u).tsum_le_tsum (fun k ↦ ?_)
    ((hasSum_norm_sq u).summable.mul_left _)
  calc
    (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2
      ≤ (2 ^ |s| * CircleSobolev.weight (2 * s) k) * ‖u.coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (one_add_sq_rpow_le_two_rpow_abs_mul_weight_two_mul s k) (sq_nonneg _)
    _ = 2 ^ |s| * (CircleSobolev.weight (2 * s) k * ‖u.coeff k‖ ^ 2) := by ring

/-- Lower norm comparison `‖u‖ ^ 2 ≤ 2 ^ |s| * ∑ₖ (1 + k ^ 2) ^ s * ‖u.coeff k‖ ^ 2`. -/
theorem norm_sq_le_two_rpow_abs_mul_tsum_one_add_sq (u : CircleRealSobolev s) :
    ‖u‖ ^ 2 ≤ 2 ^ |s| * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2 := by
  rw [norm_sq_eq_tsum, ← tsum_mul_left]
  refine (hasSum_norm_sq u).summable.tsum_le_tsum (fun k ↦ ?_)
    ((summable_one_add_sq_mul_norm_coeff_sq u).mul_left _)
  calc
    CircleSobolev.weight (2 * s) k * ‖u.coeff k‖ ^ 2
      ≤ (2 ^ |s| * (1 + (k : ℝ) ^ 2) ^ s) * ‖u.coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (weight_two_mul_le_two_rpow_abs_mul_one_add_sq_rpow s k) (sq_nonneg _)
    _ = 2 ^ |s| * ((1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2) := by ring

/-- For `0 ≤ s`, `∑ₖ (1 + k ^ 2) ^ s * ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2`. -/
theorem tsum_one_add_sq_mul_norm_sq_le_of_nonneg (hs : 0 ≤ s) (u : CircleRealSobolev s) :
    ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_tsum]
  refine (summable_one_add_sq_mul_norm_coeff_sq u).tsum_le_tsum (fun k ↦ ?_)
    (hasSum_norm_sq u).summable
  exact mul_le_mul_of_nonneg_right (one_add_sq_rpow_le_weight_two_mul hs k) (sq_nonneg _)

/-- For `0 ≤ s`, `‖u‖ ^ 2 ≤ 2 ^ s * ∑ₖ (1 + k ^ 2) ^ s * ‖u.coeff k‖ ^ 2`. -/
theorem norm_sq_le_two_rpow_mul_tsum_one_add_sq_of_nonneg (hs : 0 ≤ s) (u : CircleRealSobolev s) :
    ‖u‖ ^ 2 ≤ 2 ^ s * ∑' k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖u.coeff k‖ ^ 2 := by
  simpa only [abs_of_nonneg hs] using norm_sq_le_two_rpow_abs_mul_tsum_one_add_sq u

end CircleRealSobolev

end Sobolev
