module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.FormCurrent
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Pointwise Form Norm, Interior Contraction, and Euclidean Sobolev Forms

This module develops the pointwise Gram norm, interior contraction bounds, and Euclidean
`L^p` and `W^{d, p}` Sobolev spaces of differential `k`-forms on open subsets of
finite-dimensional real inner product spaces:

1. **Pointwise form norm and interior contraction**: the Gram norm `FormSobolev.alternatingFormNorm`
   induced by `TauCeti.alternatingFormEquiv`, its orthonormal-basis expansion, degree-zero and
   top-degree identities, and the interior contraction `FormSobolev.interiorContract` with its
   Cartan/Koszul homotopy norm identity and sharp contraction bounds.
2. **Euclidean `L^p` and Sobolev spaces of differential forms**: `FormSobolev.FormLp`, the
   distributional exterior derivative `FormSobolev.HasDistributionalExtDerivOn` defined via
   `TauCeti.Orientation.formCurrent`, a.e. uniqueness
   (`FormSobolev.HasDistributionalExtDerivOn.ae_eq`), compatibility with `C^1` forms
   (`FormSobolev.hasDistributionalExtDerivOn_of_contDiffOn`), the Sobolev norm
   `FormSobolev.FormWppNorm`, and the closed and exact subspaces `FormSobolev.ClosedFormLp`
   (`Z^k_p`) and `FormSobolev.ExactFormLp` (`B^k_p`) with `B^k_p ≤ Z^k_p`.

## Main declarations

* `FormSobolev.alternatingFormNorm`, `FormSobolev.alternatingFormNorm_eq_sqrt_sum`
* `FormSobolev.interiorContract`, `FormSobolev.norm_interiorContract_sq_add_norm_wedgeLeft_sq`,
  `FormSobolev.norm_interiorContract_le`, `FormSobolev.norm_interiorContract_le_sqrt_choose`
* `FormSobolev.FormLp`, `FormSobolev.HasDistributionalExtDerivOn`,
  `FormSobolev.HasDistributionalExtDerivOn.ae_eq`,
  `FormSobolev.hasDistributionalExtDerivOn_of_contDiffOn`,
  `FormSobolev.HasDistributionalExtDerivOn.extDeriv_eq_zero`
* `FormSobolev.FormLp.HasDistExtDeriv`, `FormSobolev.FormLp.distExtDeriv`,
  `FormSobolev.FormWppNorm`, `FormSobolev.ClosedFormLp`, `FormSobolev.ExactFormLp`,
  `FormSobolev.exactFormLp_le_closedFormLp`

## References

* Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko, *Some Poincaré--Sobolev inequalities
  for differential forms*, arXiv:2507.05851 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace FormSobolev

/-! ### Pointwise Differential Form Norm and Interior Contraction -/

section PointwiseNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise Gram norm of an alternating `k`-form on a finite-dimensional real inner product
space `E`, defined as the Hilbert norm of its musical dual in `⋀[ℝ]^k E`. -/
def alternatingFormNorm (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ‖(alternatingFormEquiv E k).symm α‖

theorem alternatingFormNorm_def (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k α = ‖(alternatingFormEquiv E k).symm α‖ :=
  rfl

@[simp]
theorem alternatingFormNorm_alternatingFormEquiv (k : ℕ) (x : ⋀[ℝ]^k E) :
    alternatingFormNorm k (alternatingFormEquiv E k x) = ‖x‖ := by
  simp [alternatingFormNorm]

@[simp]
theorem alternatingFormNorm_zero (k : ℕ) :
    alternatingFormNorm k (0 : E [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  simp [alternatingFormNorm]

@[simp]
theorem alternatingFormNorm_neg (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k (-α) = alternatingFormNorm k α := by
  simp [alternatingFormNorm]

@[simp]
theorem alternatingFormNorm_smul (k : ℕ) (c : ℝ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k (c • α) = |c| * alternatingFormNorm k α := by
  simp [alternatingFormNorm, norm_smul]

@[simp]
theorem alternatingFormNorm_nonneg (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ alternatingFormNorm k α :=
  norm_nonneg _

@[simp]
theorem alternatingFormNorm_eq_zero_iff (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k α = 0 ↔ α = 0 := by
  simp [alternatingFormNorm]

theorem alternatingFormNorm_add_le (k : ℕ) (α β : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k (α + β) ≤ alternatingFormNorm k α + alternatingFormNorm k β := by
  simpa only [alternatingFormNorm, map_add] using norm_add_le _ _

theorem alternatingFormNorm_sq_eq_alternatingFormInner (k : ℕ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k α ^ 2 = alternatingFormInner E k α α := by
  rw [alternatingFormNorm_def, alternatingFormInner_apply, real_inner_self_eq_norm_sq]

/-- Orthonormal-basis expansion of the pointwise Gram norm of a `k`-form:
`‖α‖ = √(∑ s, α(b_{s₁}, …, b_{sₖ})²)`, summed over strictly increasing `k`-tuples. -/
theorem alternatingFormNorm_eq_sqrt_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) {k : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormNorm k α =
      Real.sqrt (∑ s : Set.powersetCard ι k,
        α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) ^ 2) := by
  rw [← Real.sqrt_sq (alternatingFormNorm_nonneg k α),
    alternatingFormNorm_sq_eq_alternatingFormInner, alternatingFormInner_eq_sum b]
  simp_rw [sq]

/-- In degree `0`, the exterior power norm equals the absolute value of the scalar evaluation. -/
theorem norm_exteriorPower_zero_eq_abs (x : ⋀[ℝ]^0 E) :
    ‖x‖ = |alternatingFormEquiv E 0 x 0| := by
  rw [← alternatingFormNorm_alternatingFormEquiv 0 x,
    alternatingFormNorm_eq_sqrt_sum (stdOrthonormalBasis ℝ E)]
  let s₀ : Set.powersetCard (Fin (Module.finrank ℝ E)) 0 := ⟨∅, Finset.card_empty⟩
  rw [Fintype.sum_eq_single s₀ fun s hs ↦
    absurd (Subtype.ext (Finset.card_eq_zero.mp s.property)) hs]
  have hfun : (stdOrthonormalBasis ℝ E ∘ Set.powersetCard.ofFinEmbEquiv.symm s₀) =
      (0 : Fin 0 → E) :=
    Subsingleton.elim _ _
  rw [hfun, Real.sqrt_sq_eq_abs]

/-- Any `k`-vector in degree strictly above the dimension of `E` vanishes. -/
theorem exteriorPower_eq_zero_of_finrank_lt {k : ℕ} (hk : Module.finrank ℝ E < k)
    (x : ⋀[ℝ]^k E) : x = 0 :=
  exteriorPower.eq_zero_of_finrank_lt k hk x

end PointwiseNorm

section InteriorContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Interior contraction `ι_u : ⋀[ℝ]^(k + 1) E →ₗ[ℝ] ⋀[ℝ]^k E` by a vector `u : E`,
defined as the Koszul differential for the inner product functional `⟪u, ·⟫`. -/
def interiorContract (u : E) (k : ℕ) : ⋀[ℝ]^(k + 1) E →ₗ[ℝ] ⋀[ℝ]^k E :=
  koszulDifferential (innerₗ E u) k

theorem interiorContract_def (u : E) (k : ℕ) :
    interiorContract u k = koszulDifferential (innerₗ E u) k :=
  rfl

variable [FiniteDimensional ℝ E]

@[simp]
theorem alternatingFormEquiv_interiorContract (u : E) (k : ℕ) (x : ⋀[ℝ]^(k + 1) E) :
    alternatingFormEquiv E k (interiorContract u k x) =
      (alternatingFormEquiv E (k + 1) x).curryLeft u :=
  alternatingFormEquiv_koszulDifferential u x

/-- Cartan/Koszul orthogonal decomposition identity:
`‖ι_u x‖² + ‖u ∧ x‖² = ‖u‖² ‖x‖²` for every `u : E` and `x : ⋀[ℝ]^(k + 1) E`. -/
theorem norm_interiorContract_sq_add_norm_wedgeLeft_sq (u : E) (k : ℕ) (x : ⋀[ℝ]^(k + 1) E) :
    ‖interiorContract u k x‖ ^ 2 + ‖ExteriorAlgebra.wedgeLeft u (k + 1) x‖ ^ 2 =
      ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  have hhom := congrArg (fun f : ⋀[ℝ]^(k + 1) E →ₗ[ℝ] ⋀[ℝ]^(k + 1) E ↦ ⟪f x, x⟫_ℝ)
    (wedgeLeft_comp_koszulDifferential_add (innerₗ E u) u k)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    inner_add_left, real_inner_smul_left] at hhom
  have h1 : ⟪ExteriorAlgebra.wedgeLeft u k (koszulDifferential (innerₗ E u) k x), x⟫_ℝ =
      ‖koszulDifferential (innerₗ E u) k x‖ ^ 2 := by
    rw [inner_wedgeLeft_eq_inner_koszulDifferential u k (koszulDifferential (innerₗ E u) k x) x,
      real_inner_self_eq_norm_sq]
  have h2 : ⟪koszulDifferential (innerₗ E u) (k + 1) (ExteriorAlgebra.wedgeLeft u (k + 1) x),
      x⟫_ℝ = ‖ExteriorAlgebra.wedgeLeft u (k + 1) x‖ ^ 2 := by
    rw [real_inner_comm,
      ← inner_wedgeLeft_eq_inner_koszulDifferential u (k + 1) x
        (ExteriorAlgebra.wedgeLeft u (k + 1) x),
      real_inner_self_eq_norm_sq]
  rw [h1, h2] at hhom
  simpa only [interiorContract_def] using hhom

/-- Sharp contraction bound for interior multiplication: `‖ι_u x‖ ≤ ‖u‖ ‖x‖`. -/
theorem norm_interiorContract_le (u : E) (k : ℕ) (x : ⋀[ℝ]^(k + 1) E) :
    ‖interiorContract u k x‖ ≤ ‖u‖ * ‖x‖ := by
  have hsq := norm_interiorContract_sq_add_norm_wedgeLeft_sq u k x
  have hle : ‖interiorContract u k x‖ ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 := by
    rw [mul_pow]
    linarith [sq_nonneg ‖ExteriorAlgebra.wedgeLeft u (k + 1) x‖]
  exact (abs_le_of_sq_le_sq' hle (mul_nonneg (norm_nonneg u) (norm_nonneg x))).2

/-- Combinatorial contraction bound `‖ι_u x‖ ≤ √(dim E choose (k + 1)) ‖u‖ ‖x‖`,
valid for all `k` including `dim E < k + 1`. -/
theorem norm_interiorContract_le_sqrt_choose (u : E) (k : ℕ) (x : ⋀[ℝ]^(k + 1) E) :
    ‖interiorContract u k x‖ ≤
      Real.sqrt ((Module.finrank ℝ E).choose (k + 1)) * ‖u‖ * ‖x‖ := by
  rcases lt_or_ge (Module.finrank ℝ E) (k + 1) with hk | hk
  · obtain rfl : x = 0 := exteriorPower_eq_zero_of_finrank_lt hk x
    simp [interiorContract]
  · have h1 : (1 : ℝ) ≤ Real.sqrt ((Module.finrank ℝ E).choose (k + 1)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_pos hk)
    calc ‖interiorContract u k x‖ ≤ ‖u‖ * ‖x‖ := norm_interiorContract_le u k x
      _ = 1 * ‖u‖ * ‖x‖ := by ring
      _ ≤ Real.sqrt ((Module.finrank ℝ E).choose (k + 1)) * ‖u‖ * ‖x‖ := by gcongr

end InteriorContraction

/-! ### Lebesgue and Sobolev Spaces of Differential Forms on Open Sets -/

section FormLpAndSobolev

/-- The Banach space `L^p(U; ⋀^k E)` of `p`-integrable differential `k`-forms on a measurable
subset `U ⊆ E` with respect to `volume.restrict U`. -/
abbrev FormLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : Set E) (k : ℕ) (p : ℝ≥0∞) : Type _ :=
  Lp ↥(⋀[ℝ]^k E) p (volume.restrict U)

private lemma orientation_reindex_finCongr_trans {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (o : Orientation ℝ E (Fin a)) :
    Orientation.reindex ℝ E (finCongr h2) (Orientation.reindex ℝ E (finCongr h1) o) =
      Orientation.reindex ℝ E (finCongr (h1.trans h2)) o := by
  subst h1 h2
  simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma formLp_coeFn_zero (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) :
    ((0 : FormLp E Ω k p) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
  Lp.coeFn_zero ↥(⋀[ℝ]^k E) p (volume.restrict (Ω : Set E))

lemma formLp_coeFn_add (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞)
    (ω₁ ω₂ : FormLp E Ω k p) :
    ((ω₁ + ω₂ : FormLp E Ω k p) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (Ω : Set E)]
      (ω₁ : E → ⋀[ℝ]^k E) + (ω₂ : E → ⋀[ℝ]^k E) :=
  Lp.coeFn_add ω₁ ω₂

lemma formLp_coeFn_smul (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞)
    (c : ℝ) (ω : FormLp E Ω k p) :
    ((c • ω : FormLp E Ω k p) : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (Ω : Set E)]
      c • (ω : E → ⋀[ℝ]^k E) :=
  Lp.coeFn_smul c ω

private lemma formLp_norm_nonneg {U : Set E} {k : ℕ} {p : ℝ≥0∞} (ω : FormLp E U k p) :
    0 ≤ ‖ω‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma formLp_norm_smul {U : Set E} {k : ℕ} {p : ℝ≥0∞} (c : ℝ) (ω : FormLp E U k p) :
    ‖c • ω‖ = |c| * ‖ω‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_smul c ω), eLpNorm_const_smul,
    ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs]

/-- Distributional exterior derivative `dω = η` on an open set `Ω ⊆ E` relative to an orientation
`o : Orientation ℝ E (Fin n)`: both `ω` and `η` are locally integrable on `Ω` and satisfy
`∫_Ω ω ∧ dζ = (-1) ^ (k + 1) ∫_Ω η ∧ ζ` for every compactly supported smooth test `m`-form
`ζ ∈ 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ)` with `k + 1 + m = n`, while `η = 0` a.e. on `Ω` when `n < k + 1`. -/
def HasDistributionalExtDerivOn {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (ω : E → ⋀[ℝ]^k E) (η : E → ⋀[ℝ]^(k + 1) E) : Prop :=
  LocallyIntegrableOn ω Ω volume ∧
  LocallyIntegrableOn η Ω volume ∧
  (∀ (m : ℕ) (hm : k + 1 + m = n),
    let o' : Orientation ℝ E (Fin (k + (m + 1))) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o
    o'.formCurrent Ω (alternatingFormEquiv E k ∘ ω) ∘L
        (TestFunction.extDerivCLM : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _) =
      (-1 : ℝ) ^ (k + 1) •
        (Orientation.reindex ℝ E (finCongr (by omega)) o').formCurrent Ω
          (alternatingFormEquiv E (k + 1) ∘ η)) ∧
  (n < k + 1 → η =ᵐ[volume.restrict Ω] 0)

theorem hasDistributionalExtDerivOn_def {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    {k : ℕ} (ω : E → ⋀[ℝ]^k E) (η : E → ⋀[ℝ]^(k + 1) E) :
    HasDistributionalExtDerivOn o Ω ω η ↔
      LocallyIntegrableOn ω Ω volume ∧
      LocallyIntegrableOn η Ω volume ∧
      (∀ (m : ℕ) (hm : k + 1 + m = n),
        let o' : Orientation ℝ E (Fin (k + (m + 1))) :=
          Orientation.reindex ℝ E (finCongr (by omega)) o
        o'.formCurrent Ω (alternatingFormEquiv E k ∘ ω) ∘L
            (TestFunction.extDerivCLM : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _) =
          (-1 : ℝ) ^ (k + 1) •
            (Orientation.reindex ℝ E (finCongr (by omega)) o').formCurrent Ω
              (alternatingFormEquiv E (k + 1) ∘ η)) ∧
      (n < k + 1 → η =ᵐ[volume.restrict Ω] 0) :=
  Iff.rfl

theorem HasDistributionalExtDerivOn.locallyIntegrableOn_left {n : ℕ}
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η) :
    LocallyIntegrableOn ω Ω volume :=
  h.1

theorem HasDistributionalExtDerivOn.locallyIntegrableOn_right {n : ℕ}
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η) :
    LocallyIntegrableOn η Ω volume :=
  h.2.1

/-- Compatibility of `HasDistributionalExtDerivOn` with `volume.restrict Ω`-a.e. equality. -/
theorem HasDistributionalExtDerivOn.congr_ae {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {ω ω' : E → ⋀[ℝ]^k E} {η η' : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η)
    (hω : ω =ᵐ[volume.restrict Ω] ω') (hη : η =ᵐ[volume.restrict Ω] η') :
    HasDistributionalExtDerivOn o Ω ω' η' := by
  refine ⟨h.1.congr hω, h.2.1.congr hη, fun m hm ↦ ?_, fun hn ↦ hη.symm.trans (h.2.2.2 hn)⟩
  dsimp only
  rw [← Orientation.formCurrent_congr_ae _ Ω (hω.fun_comp (alternatingFormEquiv E k)),
    ← Orientation.formCurrent_congr_ae _ Ω (hη.fun_comp (alternatingFormEquiv E (k + 1)))]
  exact h.2.2.1 m hm

/-- Zero form has zero distributional exterior derivative. -/
theorem HasDistributionalExtDerivOn.zero {n : ℕ} (o : Orientation ℝ E (Fin n))
    (Ω : Opens E) (k : ℕ) :
    HasDistributionalExtDerivOn o Ω (0 : E → ⋀[ℝ]^k E) (0 : E → ⋀[ℝ]^(k + 1) E) := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun m hm ↦ ?_,
    fun _ ↦ ae_eq_refl _⟩
  dsimp only
  have h0k : alternatingFormEquiv E k ∘ (0 : E → ⋀[ℝ]^k E) = 0 := by
    ext1 x; simp
  have h0k1 : alternatingFormEquiv E (k + 1) ∘ (0 : E → ⋀[ℝ]^(k + 1) E) = 0 := by
    ext1 x; simp
  rw [h0k, h0k1, Orientation.formCurrent_zero, Orientation.formCurrent_zero,
    ContinuousLinearMap.zero_comp, smul_zero]

/-- Additivity of `HasDistributionalExtDerivOn`. -/
theorem HasDistributionalExtDerivOn.add {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {ω₁ ω₂ : E → ⋀[ℝ]^k E} {η₁ η₂ : E → ⋀[ℝ]^(k + 1) E}
    (h₁ : HasDistributionalExtDerivOn o Ω ω₁ η₁)
    (h₂ : HasDistributionalExtDerivOn o Ω ω₂ η₂) :
    HasDistributionalExtDerivOn o Ω (ω₁ + ω₂) (η₁ + η₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun m hm ↦ ?_,
    fun hn ↦ by simpa using (h₁.2.2.2 hn).add (h₂.2.2.2 hn)⟩
  dsimp only
  have hk : alternatingFormEquiv E k ∘ (ω₁ + ω₂) =
      alternatingFormEquiv E k ∘ ω₁ + alternatingFormEquiv E k ∘ ω₂ := by
    ext1 x; simp
  have hk1 : alternatingFormEquiv E (k + 1) ∘ (η₁ + η₂) =
      alternatingFormEquiv E (k + 1) ∘ η₁ + alternatingFormEquiv E (k + 1) ∘ η₂ := by
    ext1 x; simp
  have hloc₁ : LocallyIntegrableOn (alternatingFormEquiv E k ∘ ω₁) Ω volume :=
    (alternatingFormEquiv E k).toContinuousLinearMap.locallyIntegrableOn_comp h₁.1
  have hloc₂ : LocallyIntegrableOn (alternatingFormEquiv E k ∘ ω₂) Ω volume :=
    (alternatingFormEquiv E k).toContinuousLinearMap.locallyIntegrableOn_comp h₂.1
  have hloc₁' : LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ η₁) Ω volume :=
    (alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp h₁.2.1
  have hloc₂' : LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ η₂) Ω volume :=
    (alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp h₂.2.1
  rw [hk, hk1, Orientation.formCurrent_add _ Ω hloc₁ hloc₂,
    Orientation.formCurrent_add _ Ω hloc₁' hloc₂', ContinuousLinearMap.add_comp, smul_add,
    h₁.2.2.1 m hm, h₂.2.2.1 m hm]

/-- Scalar homogeneity of `HasDistributionalExtDerivOn`. -/
theorem HasDistributionalExtDerivOn.smul {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} (c : ℝ) {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η) :
    HasDistributionalExtDerivOn o Ω (c • ω) (c • η) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun m hm ↦ ?_,
    fun hn ↦ by simpa using (h.2.2.2 hn).const_smul c⟩
  dsimp only
  have hk : alternatingFormEquiv E k ∘ (c • ω) = c • (alternatingFormEquiv E k ∘ ω) := by
    ext1 x; simp
  have hk1 : alternatingFormEquiv E (k + 1) ∘ (c • η) =
      c • (alternatingFormEquiv E (k + 1) ∘ η) := by
    ext1 x; simp
  rw [hk, hk1, Orientation.formCurrent_smul, Orientation.formCurrent_smul,
    ContinuousLinearMap.smul_comp, h.2.2.1 m hm, smul_comm]

theorem HasDistributionalExtDerivOn.neg {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η) :
    HasDistributionalExtDerivOn o Ω (-ω) (-η) := by
  simpa using h.smul (-1)

theorem HasDistributionalExtDerivOn.sub {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {ω₁ ω₂ : E → ⋀[ℝ]^k E} {η₁ η₂ : E → ⋀[ℝ]^(k + 1) E}
    (h₁ : HasDistributionalExtDerivOn o Ω ω₁ η₁)
    (h₂ : HasDistributionalExtDerivOn o Ω ω₂ η₂) :
    HasDistributionalExtDerivOn o Ω (ω₁ - ω₂) (η₁ - η₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Distributional exterior derivative of a `C^1` form agrees with its classical exterior
derivative. -/
theorem hasDistributionalExtDerivOn_of_contDiffOn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} (hω : ContDiffOn ℝ 1 ω Ω) :
    HasDistributionalExtDerivOn o Ω ω
      (fun x ↦ (alternatingFormEquiv E (k + 1)).symm
        (extDeriv (alternatingFormEquiv E k ∘ ω) x)) := by
  have hω' : ContDiffOn ℝ 1 (alternatingFormEquiv E k ∘ ω) Ω :=
    (alternatingFormEquiv E k).toContinuousLinearMap.contDiff.comp_contDiffOn hω
  have hd_cont : ContinuousOn (extDeriv (alternatingFormEquiv E k ∘ ω)) Ω :=
    (TauCeti.contDiffOn_extDeriv hω' Ω.isOpen (r := 0) (by simp)).continuousOn
  have hη_cont : ContinuousOn (fun x ↦ (alternatingFormEquiv E (k + 1)).symm
      (extDeriv (alternatingFormEquiv E k ∘ ω) x)) Ω :=
    (alternatingFormEquiv E (k + 1)).symm.toContinuousLinearMap.continuous.comp_continuousOn hd_cont
  refine ⟨hω.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
    hη_cont.locallyIntegrableOn Ω.isOpen.measurableSet, fun m hm ↦ ?_, fun hn ↦ ?_⟩
  · have hcomp : (alternatingFormEquiv E (k + 1) ∘ fun x ↦ (alternatingFormEquiv E (k + 1)).symm
        (extDeriv (alternatingFormEquiv E k ∘ ω) x)) =
        extDeriv (alternatingFormEquiv E k ∘ ω) := by
      ext1 x; simp
    rw [hcomp]
    exact Orientation.formCurrent_comp_extDerivCLM
      (Orientation.reindex ℝ E (finCongr (by omega)) o) Ω hω'
  · refine ae_of_all _ fun x ↦ ?_
    exact exteriorPower_eq_zero_of_finrank_lt (by rw [hdim]; exact hn) _

/-- `d(dθ) = 0` in the sense of distributions on `Ω` for any `θ` with distributional exterior
derivative `ω`. -/
theorem HasDistributionalExtDerivOn.extDeriv_eq_zero {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {θ : E → ⋀[ℝ]^k E} {ω : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω θ ω) :
    HasDistributionalExtDerivOn o Ω ω (0 : E → ⋀[ℝ]^(k + 2) E) := by
  refine ⟨h.2.1, locallyIntegrableOn_zero, fun m hm ↦ ?_, fun _ ↦ ae_eq_refl _⟩
  dsimp only
  have h0 : alternatingFormEquiv E (k + 2) ∘ (0 : E → ⋀[ℝ]^(k + 2) E) = 0 := by
    ext1 x; simp
  rw [h0, Orientation.formCurrent_zero, smul_zero]
  have hm' : k + 1 + (m + 1) = n := by omega
  have hstep := congrArg
    (fun L : 𝓓(Ω, E [⋀^Fin (m + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ ↦
      L ∘L (TestFunction.extDerivCLM : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] _))
    (h.2.2.1 (m + 1) hm')
  rw [ContinuousLinearMap.comp_assoc, TestFunction.extDerivCLM_comp_extDerivCLM,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.smul_comp,
    orientation_reindex_finCongr_trans] at hstep
  have hunit : IsUnit ((-1 : ℝ) ^ (k + 1)) :=
    (pow_ne_zero (k + 1) (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
  exact hunit.smul_eq_zero.mp hstep.symm

/-- Almost-everywhere uniqueness of the distributional exterior derivative on `Ω`. -/
theorem HasDistributionalExtDerivOn.ae_eq {n : ℕ} (hdim_n : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} {η₁ η₂ : E → ⋀[ℝ]^(k + 1) E}
    (h₁ : HasDistributionalExtDerivOn o Ω ω η₁)
    (h₂ : HasDistributionalExtDerivOn o Ω ω η₂) :
    η₁ =ᵐ[volume.restrict Ω] η₂ := by
  rcases lt_or_ge n (k + 1) with hn | hn
  · exact (h₁.2.2.2 hn).trans (h₂.2.2.2 hn).symm
  · set m := n - (k + 1)
    have hm : k + 1 + m = n := by omega
    set η := η₁ - η₂
    have hη_loc : LocallyIntegrableOn η Ω volume := h₁.2.1.sub h₂.2.1
    set o₁ : Orientation ℝ E (Fin (k + (m + 1))) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o
    set o₂ : Orientation ℝ E (Fin (k + 1 + m)) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o₁
    have hcurr_eq :
        (o₂.formCurrent Ω (alternatingFormEquiv E (k + 1) ∘ η₁) :
          𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] ℝ) =
        o₂.formCurrent Ω (alternatingFormEquiv E (k + 1) ∘ η₂) := by
      have hunit : IsUnit ((-1 : ℝ) ^ (k + 1)) :=
        (pow_ne_zero (k + 1) (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
      exact hunit.smul_left_cancel.mp ((h₁.2.2.1 m hm).symm.trans (h₂.2.2.1 m hm))
    have hdim : Module.finrank ℝ E = k + 1 + m := hdim_n.trans hm.symm
    let b : OrthonormalBasis (Fin (k + 1 + m)) ℝ E :=
      (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
    have hη_haar : LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ η) Ω b.toBasis.addHaar :=
      ((alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp
        hη_loc).of_isAddHaarMeasure b.toBasis.addHaar
    have hη₁_haar :
        LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ η₁) Ω b.toBasis.addHaar :=
      ((alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp
        h₁.2.1).of_isAddHaarMeasure b.toBasis.addHaar
    have hη₂_haar :
        LocallyIntegrableOn (alternatingFormEquiv E (k + 1) ∘ η₂) Ω b.toBasis.addHaar :=
      ((alternatingFormEquiv E (k + 1)).toContinuousLinearMap.locallyIntegrableOn_comp
        h₂.2.1).of_isAddHaarMeasure b.toBasis.addHaar
    have hint_zero : ∀ ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ),
        ∫ x, ContinuousAlternatingMap.wedge
          (alternatingFormEquiv E (k + 1) (η x)) (ζ x) b.toBasis ∂b.toBasis.addHaar = 0 := by
      intro ζ
      have hcur : o₂.formCurrent Ω (alternatingFormEquiv E (k + 1) ∘ η) ζ = 0 := by
        have hcomp : alternatingFormEquiv E (k + 1) ∘ η =
            alternatingFormEquiv E (k + 1) ∘ η₁ - alternatingFormEquiv E (k + 1) ∘ η₂ := by
          ext1 x; simp [η]
        rw [hcomp, sub_eq_add_neg,
          Orientation.formCurrent_add o₂ Ω hη₁_haar hη₂_haar.neg,
          Orientation.formCurrent_neg]
        simp [hcurr_eq]
      rw [Orientation.formCurrent_apply_eq_signBasis_mul o₂ Ω b.toBasis hη_haar] at hcur
      have hsign : (o₂.signBasis b.toBasis : ℝ) ≠ 0 :=
        Int.cast_ne_zero.mpr (o₂.signBasis b.toBasis).ne_zero
      exact (mul_eq_zero.mp hcur).resolve_left hsign
    have hinner_zero : ∀ y : ⋀[ℝ]^(k + 1) E, ∀ᵐ x ∂volume.restrict Ω, ⟪η x, y⟫_ℝ = 0 := by
      intro y
      let _ : Fact (Module.finrank ℝ E = k + 1 + m) := ⟨hdim⟩
      let β : E [⋀^Fin (k + 1)]→L[ℝ] ℝ := alternatingFormEquiv E (k + 1) y
      let α : E [⋀^Fin m]→L[ℝ] ℝ := o₂.formHodgeStar hdim.symm β
      let Lα : ℝ →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ α
      have hvol_ne : o₂.volumeForm (b.toBasis ∘ finCongr (hdim.symm.trans hdim)) ≠ 0 := by
        have habs := o₂.abs_volumeForm_apply_eq_sqrt_det_gram
          (b.toBasis ∘ finCongr (hdim.symm.trans hdim))
        have horth : Orthonormal ℝ (b.toBasis ∘ finCongr (hdim.symm.trans hdim)) := by
          simp
        rw [Matrix.gram_eq_one_iff_orthonormal.mpr horth, Matrix.det_one, Real.sqrt_one] at habs
        exact abs_ne_zero.mp (by rw [habs]; exact one_ne_zero)
      have hloc_in : LocallyIntegrableOn (fun x ↦ ⟪η x, y⟫_ℝ) Ω volume := by
        have hL : (fun x ↦ ⟪η x, y⟫_ℝ) = innerSL ℝ y ∘ η := by
          ext1 x; simp [real_inner_comm]
        rw [hL]
        exact (innerSL ℝ y).locallyIntegrableOn_comp hη_loc
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2
        (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_in
          fun g hg hgc hg_supp ↦ ?_)
      let φ : 𝓓(Ω, ℝ) := ⟨g, hg.of_le (mod_cast le_top), hgc, hg_supp⟩
      let ζ : 𝓓(Ω, E [⋀^Fin m]→L[ℝ] ℝ) := TestFunction.postcompCLM Lα φ
      have h0 := hint_zero ζ
      rw [b.addHaar_eq_volume] at h0
      have heq : (fun x ↦ ContinuousAlternatingMap.wedge
          (alternatingFormEquiv E (k + 1) (η x)) (ζ x) b.toBasis) =
          fun x ↦ (o₂.volumeForm (b.toBasis ∘ finCongr (hdim.symm.trans hdim))) •
            (g x • ⟪η x, y⟫_ℝ) := by
        funext x
        have hζx : ζ x = g x • α := by
          simp [ζ, TestFunction.postcompCLM_apply, Lα, φ]
        rw [hζx, ContinuousAlternatingMap.wedge_smul_right, smul_apply,
          Orientation.wedge_formHodgeStar_apply]
        simp only [β, alternatingFormInner_alternatingFormEquiv, smul_eq_mul]
        ring
      rw [heq, integral_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left hvol_ne
    let B := (stdOrthonormalBasis ℝ E).exteriorPower (k + 1)
    have hall : ∀ᵐ x ∂volume.restrict Ω,
        ∀ s : Set.powersetCard (Fin (Module.finrank ℝ E)) (k + 1), ⟪η x, B s⟫_ℝ = 0 :=
      ae_all_iff.mpr fun s ↦ hinner_zero (B s)
    rw [← sub_ae_eq_zero]
    filter_upwards [hall] with x hx
    have hrepr : B.repr (η₁ x) = B.repr (η₂ x) := by
      ext s
      rw [B.repr_apply_apply, B.repr_apply_apply, ← sub_eq_zero, ← inner_sub_right,
        real_inner_comm]
      exact hx s
    exact sub_eq_zero.mpr (B.repr.injective hrepr)

/-! ### Distributional Exterior Derivative on `FormLp`, Sobolev Norm, and `Z^k_p / B^k_p` -/

/-- An element `ω : FormLp E Ω k p` has a distributional exterior derivative in `FormLp` if there
exists `η : FormLp E Ω (k + 1) p` with `HasDistributionalExtDerivOn o Ω ω η`. -/
def FormLp.HasDistExtDeriv {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    {p : ℝ≥0∞} (ω : FormLp E Ω k p) : Prop :=
  ∃ η : FormLp E Ω (k + 1) p, HasDistributionalExtDerivOn o Ω ω η

/-- The distributional exterior derivative of `ω : FormLp E Ω k p` as an element of
`FormLp E Ω (k + 1) p` (taking the default value `0` when `¬ FormLp.HasDistExtDeriv o Ω ω`). -/
def FormLp.distExtDeriv {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    {p : ℝ≥0∞} (ω : FormLp E Ω k p) : FormLp E Ω (k + 1) p := by
  classical
  exact if h : FormLp.HasDistExtDeriv o Ω ω then h.choose else 0

theorem FormLp.hasDistExtDeriv_distExtDeriv {n : ℕ} (o : Orientation ℝ E (Fin n))
    (Ω : Opens E) {k : ℕ} {p : ℝ≥0∞} {ω : FormLp E Ω k p}
    (h : FormLp.HasDistExtDeriv o Ω ω) :
    HasDistributionalExtDerivOn o Ω ω (FormLp.distExtDeriv o Ω ω) := by
  classical
  rw [FormLp.distExtDeriv, dite_eq_left h]
  exact h.choose_spec

theorem FormLp.distExtDeriv_eq_of_hasDistExtDeriv {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ} {p : ℝ≥0∞}
    {ω : FormLp E Ω k p} {η : FormLp E Ω (k + 1) p}
    (h : HasDistributionalExtDerivOn o Ω ω η) :
    FormLp.distExtDeriv o Ω ω = η := by
  have h' : FormLp.HasDistExtDeriv o Ω ω := ⟨η, h⟩
  exact Lp.ext ((FormLp.hasDistExtDeriv_distExtDeriv o Ω h').ae_eq hdim h)

theorem FormLp.distExtDeriv_of_not_hasDistExtDeriv {n : ℕ} (o : Orientation ℝ E (Fin n))
    (Ω : Opens E) {k : ℕ} {p : ℝ≥0∞} {ω : FormLp E Ω k p}
    (h : ¬ FormLp.HasDistExtDeriv o Ω ω) :
    FormLp.distExtDeriv o Ω ω = 0 := by
  classical
  rw [FormLp.distExtDeriv, dite_eq_right h]

@[simp]
theorem FormLp.hasDistExtDeriv_zero {n : ℕ} (o : Orientation ℝ E (Fin n))
    (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) :
    FormLp.HasDistExtDeriv o Ω (0 : FormLp E Ω k p) :=
  ⟨0, (HasDistributionalExtDerivOn.zero o Ω k).congr_ae
    (formLp_coeFn_zero Ω k p).symm (formLp_coeFn_zero Ω (k + 1) p).symm⟩

theorem FormLp.distExtDeriv_zero {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) :
    FormLp.distExtDeriv o Ω (0 : FormLp E Ω k p) = 0 :=
  FormLp.distExtDeriv_eq_of_hasDistExtDeriv hdim o Ω
    ((HasDistributionalExtDerivOn.zero o Ω k).congr_ae
      (formLp_coeFn_zero Ω k p).symm (formLp_coeFn_zero Ω (k + 1) p).symm)

theorem FormLp.hasDistExtDeriv_add {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {p : ℝ≥0∞} {ω₁ ω₂ : FormLp E Ω k p}
    (h₁ : FormLp.HasDistExtDeriv o Ω ω₁) (h₂ : FormLp.HasDistExtDeriv o Ω ω₂) :
    FormLp.HasDistExtDeriv o Ω (ω₁ + ω₂) := by
  obtain ⟨η₁, hη₁⟩ := h₁
  obtain ⟨η₂, hη₂⟩ := h₂
  exact ⟨η₁ + η₂, (hη₁.add hη₂).congr_ae
    (formLp_coeFn_add Ω k p ω₁ ω₂).symm (formLp_coeFn_add Ω (k + 1) p η₁ η₂).symm⟩

theorem FormLp.distExtDeriv_add {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ} {p : ℝ≥0∞}
    {ω₁ ω₂ : FormLp E Ω k p}
    (h₁ : FormLp.HasDistExtDeriv o Ω ω₁) (h₂ : FormLp.HasDistExtDeriv o Ω ω₂) :
    FormLp.distExtDeriv o Ω (ω₁ + ω₂) =
      FormLp.distExtDeriv o Ω ω₁ + FormLp.distExtDeriv o Ω ω₂ := by
  refine FormLp.distExtDeriv_eq_of_hasDistExtDeriv hdim o Ω ?_
  exact ((FormLp.hasDistExtDeriv_distExtDeriv o Ω h₁).add
    (FormLp.hasDistExtDeriv_distExtDeriv o Ω h₂)).congr_ae
    (formLp_coeFn_add Ω k p ω₁ ω₂).symm
    (formLp_coeFn_add Ω (k + 1) p
      (FormLp.distExtDeriv o Ω ω₁) (FormLp.distExtDeriv o Ω ω₂)).symm

theorem FormLp.hasDistExtDeriv_smul {n : ℕ} {o : Orientation ℝ E (Fin n)}
    {Ω : Opens E} {k : ℕ} {p : ℝ≥0∞} (c : ℝ) {ω : FormLp E Ω k p}
    (h : FormLp.HasDistExtDeriv o Ω ω) :
    FormLp.HasDistExtDeriv o Ω (c • ω) := by
  obtain ⟨η, hη⟩ := h
  exact ⟨c • η, (hη.smul c).congr_ae
    (formLp_coeFn_smul Ω k p c ω).symm (formLp_coeFn_smul Ω (k + 1) p c η).symm⟩

theorem FormLp.distExtDeriv_smul {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {Ω : Opens E} {k : ℕ} {p : ℝ≥0∞}
    (c : ℝ) (ω : FormLp E Ω k p) :
    FormLp.distExtDeriv o Ω (c • ω) = c • FormLp.distExtDeriv o Ω ω := by
  classical
  by_cases h : FormLp.HasDistExtDeriv o Ω ω
  · refine FormLp.distExtDeriv_eq_of_hasDistExtDeriv hdim o Ω ?_
    exact ((FormLp.hasDistExtDeriv_distExtDeriv o Ω h).smul c).congr_ae
      (formLp_coeFn_smul Ω k p c ω).symm
      (formLp_coeFn_smul Ω (k + 1) p c (FormLp.distExtDeriv o Ω ω)).symm
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [FormLp.distExtDeriv_zero hdim]
    · have hc' : ¬ FormLp.HasDistExtDeriv o Ω (c • ω) := fun h' ↦ by
        have h'' := FormLp.hasDistExtDeriv_smul c⁻¹ h'
        rw [inv_smul_smul₀ hc] at h''
        exact h h''
      rw [FormLp.distExtDeriv_of_not_hasDistExtDeriv o Ω h,
        FormLp.distExtDeriv_of_not_hasDistExtDeriv o Ω hc', smul_zero]

/-- On `FormLp`, `d(dω) = 0` whenever `ω` admits a distributional exterior derivative in
`FormLp`. -/
theorem FormLp.distExtDeriv_distExtDeriv_eq_zero {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ} {p : ℝ≥0∞}
    {ω : FormLp E Ω k p} (h : FormLp.HasDistExtDeriv o Ω ω) :
    FormLp.distExtDeriv o Ω (FormLp.distExtDeriv o Ω ω) = 0 := by
  have hd := (FormLp.hasDistExtDeriv_distExtDeriv o Ω h).extDeriv_eq_zero
  exact FormLp.distExtDeriv_eq_of_hasDistExtDeriv hdim o Ω
    (hd.congr_ae (ae_eq_refl _) (formLp_coeFn_zero Ω (k + 2) p).symm)

/-- The `W^{d, p}` graph norm `‖ω‖_{L^p} + ‖dω‖_{L^p}` on `FormLp E Ω k p`. -/
def FormWppNorm {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (p : ℝ≥0∞) (ω : FormLp E Ω k p) : ℝ :=
  ‖ω‖ + ‖FormLp.distExtDeriv o Ω ω‖

theorem FormWppNorm_def {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (p : ℝ≥0∞) (ω : FormLp E Ω k p) :
    FormWppNorm o Ω p ω = ‖ω‖ + ‖FormLp.distExtDeriv o Ω ω‖ :=
  rfl

@[simp]
theorem FormWppNorm_nonneg {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (p : ℝ≥0∞) (ω : FormLp E Ω k p) :
    0 ≤ FormWppNorm o Ω p ω :=
  add_nonneg (formLp_norm_nonneg ω) (formLp_norm_nonneg _)

theorem FormWppNorm_zero {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (k : ℕ) (p : ℝ≥0∞) :
    FormWppNorm o Ω p (0 : FormLp E Ω k p) = 0 := by
  simp [FormWppNorm, FormLp.distExtDeriv_zero hdim]

theorem FormWppNorm_smul {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (p : ℝ≥0∞) (c : ℝ) (ω : FormLp E Ω k p) :
    FormWppNorm o Ω p (c • ω) = |c| * FormWppNorm o Ω p ω := by
  simp only [FormWppNorm, FormLp.distExtDeriv_smul hdim, formLp_norm_smul, mul_add]

theorem FormWppNorm_add_le {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ω₁ ω₂ : FormLp E Ω k p}
    (h₁ : FormLp.HasDistExtDeriv o Ω ω₁) (h₂ : FormLp.HasDistExtDeriv o Ω ω₂) :
    FormWppNorm o Ω p (ω₁ + ω₂) ≤ FormWppNorm o Ω p ω₁ + FormWppNorm o Ω p ω₂ := by
  simp only [FormWppNorm, FormLp.distExtDeriv_add hdim h₁ h₂]
  linarith [norm_add_le ω₁ ω₂,
    norm_add_le (FormLp.distExtDeriv o Ω ω₁) (FormLp.distExtDeriv o Ω ω₂)]

theorem FormWppNorm_eq_zero_iff {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (o : Orientation ℝ E (Fin n)) (Ω : Opens E) {k : ℕ}
    {p : ℝ≥0∞} (hp : 0 < p) (ω : FormLp E Ω k p) :
    FormWppNorm o Ω p ω = 0 ↔ ω = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ FormWppNorm_zero hdim o Ω k p⟩
  have hnorm : ‖ω‖ = 0 := by
    linarith [formLp_norm_nonneg ω, formLp_norm_nonneg (FormLp.distExtDeriv o Ω ω),
      show ‖ω‖ + ‖FormLp.distExtDeriv o Ω ω‖ = 0 from h]
  exact (Lp.norm_eq_zero_iff hp).mp hnorm

end FormLpAndSobolev

section ClosedAndExact

/-- The submodule `Z^k_p(Ω)` of closed `L^p` differential `k`-forms on `Ω` (`dω = 0` in the sense
of distributions). -/
def ClosedFormLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) : Submodule ℝ (FormLp E Ω k p) where
  carrier := {ω : FormLp E Ω k p | HasDistributionalExtDerivOn o Ω ω 0}
  zero_mem' := by
    change HasDistributionalExtDerivOn o Ω (0 : FormLp E Ω k p) 0
    exact (HasDistributionalExtDerivOn.zero o Ω k).congr_ae
      (formLp_coeFn_zero Ω k p).symm (ae_eq_refl _)
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    change HasDistributionalExtDerivOn o Ω (ω₁ + ω₂ : FormLp E Ω k p) 0
    exact (h₁.add h₂).congr_ae (formLp_coeFn_add Ω k p ω₁ ω₂).symm (by simp)
  smul_mem' c {ω} h := by
    change HasDistributionalExtDerivOn o Ω (c • ω : FormLp E Ω k p) 0
    exact (h.smul c).congr_ae (formLp_coeFn_smul Ω k p c ω).symm (by simp)

@[simp]
theorem mem_closedFormLp_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) (ω : FormLp E Ω k p) :
    ω ∈ ClosedFormLp E o Ω k p ↔ HasDistributionalExtDerivOn o Ω ω 0 :=
  Iff.rfl

/-- The submodule `B^k_p(Ω)` of exact `L^p` differential `k`-forms on `Ω`, with `B^0_p(Ω) = ⊥` and
`B^(k+1)_p(Ω) = {dθ | θ ∈ W^{d,p}_k(Ω)}`. -/
def ExactFormLp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) :
    (k : ℕ) → (p : ℝ≥0∞) → Submodule ℝ (FormLp E Ω k p)
  | 0, _ => ⊥
  | k + 1, p =>
    { carrier := {ω : FormLp E Ω (k + 1) p |
        ∃ θ : FormLp E Ω k p, HasDistributionalExtDerivOn o Ω θ ω}
      zero_mem' := ⟨0, (HasDistributionalExtDerivOn.zero o Ω k).congr_ae
        (formLp_coeFn_zero Ω k p).symm (formLp_coeFn_zero Ω (k + 1) p).symm⟩
      add_mem' := by
        rintro ω₁ ω₂ ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
        exact ⟨θ₁ + θ₂, (h₁.add h₂).congr_ae
          (formLp_coeFn_add Ω k p θ₁ θ₂).symm (formLp_coeFn_add Ω (k + 1) p ω₁ ω₂).symm⟩
      smul_mem' := by
        rintro c ω ⟨θ, h⟩
        exact ⟨c • θ, (h.smul c).congr_ae
          (formLp_coeFn_smul Ω k p c θ).symm (formLp_coeFn_smul Ω (k + 1) p c ω).symm⟩ }

@[simp]
theorem exactFormLp_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E) (p : ℝ≥0∞) :
    ExactFormLp E o Ω 0 p = ⊥ :=
  rfl

@[simp]
theorem mem_exactFormLp_succ_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) (ω : FormLp E Ω (k + 1) p) :
    ω ∈ ExactFormLp E o Ω (k + 1) p ↔
      ∃ θ : FormLp E Ω k p, HasDistributionalExtDerivOn o Ω θ ω :=
  Iff.rfl

/-- Every exact `L^p` form is closed (`B^k_p(Ω) ≤ Z^k_p(Ω)`). -/
theorem exactFormLp_le_closedFormLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (o : Orientation ℝ E (Fin n)) (Ω : Opens E)
    (k : ℕ) (p : ℝ≥0∞) :
    ExactFormLp E o Ω k p ≤ ClosedFormLp E o Ω k p := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro ω ⟨θ, hθ⟩
    exact hθ.extDeriv_eq_zero

end ClosedAndExact

end FormSobolev
