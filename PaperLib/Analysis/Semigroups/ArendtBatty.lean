module

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Semigroups.Constructions
import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Neg
import TauCeti.Analysis.Semigroups.Group.Unitary
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Hilbert-Space Arendt–Batty Theorem and Compact-Resolvent Strong Stability

This module develops two spectral characterizations of strong stability (`S(t) x → 0` as `t → ∞`)
for complex-linear strongly continuous one-parameter semigroups (`C₀`-semigroups):

1. **Compact-resolvent spectral and strong-stability criteria** on complex Banach spaces: if
   `0 ∈ ρ(A)` and `R(0, A)` is a compact operator, then every `z ∈ σ(A)` is an eigenvalue of `A`
   (`LinearPMap.mem_resolventSet_iff_of_isCompactOperator_resolvent_zero`), and a uniformly bounded
   complex-linear `C₀`-semigroup (or contraction semigroup) is strongly stable if and only if its
   complex generator has no purely imaginary eigenvalues.
2. **Countable-spectrum Arendt–Batty–Lyubich–Vũ theorem on complex Hilbert spaces**: for any
   complex-linear contraction semigroup `S` on a complex Hilbert space `H` whose complex generator
   `A` has countable imaginary spectrum `σ(A) ∩ iℝ`, `S` is strongly stable if and only if `A` has
   no purely imaginary eigenvalues. The proof constructs the asymptotic pre-Hilbert inner product
   `lim_{t → ∞} ⟪S(t) x, S(t) y⟫_ℂ`, completes to a Hilbert space `Y` carrying an isometric
   `C₀`-semigroup `V` intertwined by a dense-range contraction `q : H →L[ℂ] Y`, lifts the imaginary
   resolvents of `A` to `V`'s generator `B`, upgrades `V` to a unitary `C₀`-group via uncountability
   of `ℝ` and Lumer–Phillips generation for `-B`, isolates an atomic spectral projection of the
   self-adjoint Stone generator `-i B`, and pulls the resulting imaginary eigenvector back to `H`
   along `q†` via contraction adjoint duality.

## Main declarations

* `LinearPMap.mem_resolventSet_iff_of_isCompactOperator_resolvent_zero`,
  `LinearPMap.mem_spectrum_iff_of_isCompactOperator_resolvent_zero` — Fredholm point-spectrum
  characterization of `ρ(A)` and `σ(A)` for operators with compact resolvent at `0`.
* `LinearPMap.countable_spectrum_inter_range_mul_I_iff` — equivalence between countability of
  `σ(A) ∩ iℝ` and countability of `{ω : ℝ | iω ∉ ρ(A)}`.
* `StronglyContinuousSemigroup.isStronglyStable_iff_of_isCompactOperator_resolvent_zero`,
  `ContractionSemigroup.isStronglyStable_iff_of_isCompactOperator_resolvent_zero` — strong
  stability characterizations under compact resolvent at `0`.
* `ContractionSemigroup.apply_eq_exp_smul_of_adjoint_eq`,
  `ContractionSemigroup.mem_domain_and_complexGenerator_eq_of_adjoint_eq` — contraction
  imaginary-eigenvector adjoint duality on complex Hilbert spaces.
* `ContractionSemigroup.isStronglyStable_of_countable_imag_spectrum`,
  `ContractionSemigroup.isStronglyStable_iff_of_countable_imag_spectrum`,
  `ContractionSemigroup.isStronglyStable_of_countable_spectrum_inter_imag`,
  `ContractionSemigroup.isStronglyStable_iff_of_countable_spectrum_inter_imag` — Hilbert-space
  Arendt–Batty–Lyubich–Vũ strong stability theorems for countable imaginary spectrum.
* `ContractionSemigroup.exists_complex_isStronglyStable_witness`,
  `ContractionSemigroup.exists_complex_countable_imag_spectrum_not_isStronglyStable` — concrete
  positive (`e^{-t}`) and sharpness (`e^{i t}`) witnesses on `ℂ`.

## References

* Wafa Ahmedi, Akram Ben Aissa, *Stabilization of a locally transmission problems of two
  strongly-weakly coupled wave systems*, arXiv:2310.08290 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Compact-resolvent spectral characterization and imaginary spectrum sets -/

namespace LinearPMap

section CompactResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Compact-resolvent spectral characterization**: if `0 ∈ ρ(A)` and `R(0, A)` is a compact
operator on a complex Banach space `X`, then `z ∈ ρ(A)` if and only if `z` is not an eigenvalue of
`A` (`∀ x : A.domain, A x = z • (x : X) → (x : X) = 0`). -/
theorem mem_resolventSet_iff_of_isCompactOperator_resolvent_zero {A : X →ₗ.[ℂ] X}
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hcomp : IsCompactOperator (A.resolvent 0 : X → X))
    (z : ℂ) :
    z ∈ A.continuousResolventSet ↔ ∀ x : A.domain, A x = z • (x : X) → (x : X) = 0 := by
  refine ⟨fun hz x hx ↦ congrArg Subtype.val (A.eq_zero_of_apply_eq_smul hz x hx),
    fun h_no_eig ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · exact h0
  · set R₀ : X →L[ℂ] X := A.resolvent 0
    set μ : ℂ := -z⁻¹
    have hμ : μ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
    have hspec := TauCeti.LinearPMap.notMem_spectrum_resolvent_iff h0 hμ
    have hz_eq : (0 : ℂ) - μ⁻¹ = z := by simp [μ]
    rw [hz_eq] at hspec
    refine hspec.mp fun hmem ↦ ?_
    obtain ⟨y, hy⟩ := ((hcomp.hasEigenvalue_iff_mem_spectrum hμ).mpr hmem).exists_hasEigenvector
    have hy_ne : y ≠ 0 := hy.2
    have hR₀y : R₀ y = μ • y := Module.End.mem_eigenspace_iff.mp hy.1
    have hy_eq : R₀ ((-z) • y) = y := by
      rw [R₀.map_smul, hR₀y, smul_smul]
      simp [μ, mul_inv_cancel₀ hz]
    have hy_dom : y ∈ A.domain := hy_eq ▸ A.resolvent_mem_domain h0 ((-z) • y)
    have hAy : A ⟨y, hy_dom⟩ = z • y := by
      have hsub : (⟨y, hy_dom⟩ : A.domain) =
          ⟨R₀ ((-z) • y), A.resolvent_mem_domain h0 ((-z) • y)⟩ := Subtype.ext hy_eq.symm
      rw [hsub, A.apply_resolvent h0 ((-z) • y), zero_smul, zero_sub, _root_.neg_smul, neg_neg]
    exact hy_ne (h_no_eig ⟨y, hy_dom⟩ hAy)

/-- If `0 ∈ ρ(A)` and `R(0, A)` is compact on a complex Banach space `X`, then `z ∈ σ(A)` if and
only if `z` is an eigenvalue of `A`. -/
theorem mem_spectrum_iff_of_isCompactOperator_resolvent_zero {A : X →ₗ.[ℂ] X}
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hcomp : IsCompactOperator (A.resolvent 0 : X → X))
    (z : ℂ) :
    z ∈ A.spectrum ↔ ∃ x : A.domain, (x : X) ≠ 0 ∧ A x = z • (x : X) := by
  rw [A.mem_spectrum_iff, A.mem_resolventSet_iff_of_isCompactOperator_resolvent_zero h0 hcomp]
  push Not
  exact exists_congr fun _ ↦ and_comm

end CompactResolvent

section ImaginarySpectrumCountable

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [Module ℂ X]

/-- Countability of `σ(A) ∩ iℝ` is equivalent to countability of `{ω : ℝ | iω ∉ ρ(A)}`. -/
theorem countable_spectrum_inter_range_mul_I_iff (A : X →ₗ.[ℂ] X) :
    (A.spectrum ∩ Set.range fun ω : ℝ ↦ (ω : ℂ) * Complex.I).Countable ↔
      {ω : ℝ | (ω : ℂ) * Complex.I ∉ A.continuousResolventSet}.Countable := by
  let f : ℝ → ℂ := fun ω ↦ (ω : ℂ) * Complex.I
  have hf_inj : Function.Injective f := fun ω₁ ω₂ h ↦ by
    simpa [f] using congrArg Complex.im h
  have himg : f '' {ω : ℝ | f ω ∉ A.continuousResolventSet} = A.spectrum ∩ Set.range f := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, A.mem_spectrum_iff,
      Set.mem_range]
    exact ⟨fun ⟨ω, hω, hfw⟩ ↦ ⟨hfw ▸ hω, ω, hfw⟩, fun ⟨hz, ω, hfw⟩ ↦ ⟨ω, hfw.symm ▸ hz, hfw⟩⟩
  rw [← himg]
  exact ⟨fun hc ↦ hf_inj.preimage_image {ω : ℝ | f ω ∉ A.continuousResolventSet} ▸
      hc.preimage hf_inj,
    fun hc ↦ hc.image f⟩

end ImaginarySpectrumCountable

end LinearPMap

namespace TauCeti.Semigroups

/-! ### Section 2: Imaginary-eigenvector orbits and compact-resolvent strong stability -/

namespace StronglyContinuousSemigroup

section CompactResolventStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Any eigenvector `x ∈ D(A)` of the complex generator `A` with eigenvalue `z ∈ ℂ` evolves by the
scalar exponential `S(t) x = exp(z t) • x` for all `t ≥ 0`. -/
theorem realOperator_eq_exp_smul_of_complexGenerator_eq (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {z : ℂ} {x : (S.complexGenerator hS).domain}
    (hx : S.complexGenerator hS x = z • (x : X)) {t : ℝ} (ht : 0 ≤ t) :
    S.realOperator t (x : X) = Complex.exp (z * (t : ℂ)) • (x : X) := by
  have hftc := S.exp_neg_smul_realOperator_sub_eq_integral hS z ht x
  rw [hx, sub_self] at hftc
  have hzero_int : (∫ s in (0 : ℝ)..t,
      Complex.exp (-(z * (s : ℂ))) • S.realOperator s (0 : X)) = 0 := by
    have hfn : (fun s : ℝ ↦ Complex.exp (-(z * (s : ℂ))) • S.realOperator s (0 : X)) =
        fun _ ↦ 0 := funext fun s ↦ by rw [(S.realOperator s).map_zero, smul_zero]
    rw [hfn, intervalIntegral.integral_zero]
  rw [hzero_int] at hftc
  have heq : Complex.exp (-(z * (t : ℂ))) • S.realOperator t (x : X) = (x : X) :=
    sub_eq_zero.mp hftc
  calc S.realOperator t (x : X)
      = Complex.exp (z * (t : ℂ)) • (Complex.exp (-(z * (t : ℂ))) • S.realOperator t (x : X)) := by
          rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    _ = Complex.exp (z * (t : ℂ)) • (x : X) := by rw [heq]

/-- A strongly stable complex-linear `C₀`-semigroup on a complex Banach space has no nonzero purely
imaginary eigenvectors. -/
theorem IsStronglyStable.eq_zero_of_complexGenerator_eq_imag {S : StronglyContinuousSemigroup X}
    (hstab : S.IsStronglyStable) (hS : S.IsComplexLinear) (ω : ℝ)
    (x : (S.complexGenerator hS).domain)
    (hx : S.complexGenerator hS x = ((ω : ℂ) * Complex.I) • (x : X)) :
    (x : X) = 0 := by
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖S.realOperator t (x : X)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hstab (x : X))
  have hconst : (fun t : ℝ ↦ ‖S.realOperator t (x : X)‖) =ᶠ[atTop] fun _ ↦ ‖(x : X)‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [S.realOperator_eq_exp_smul_of_complexGenerator_eq hS hx ht, norm_smul, Complex.norm_exp]
    have hre : (((ω : ℂ) * Complex.I) * (t : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
  exact norm_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hnorm_lim)

/-- **Compact-resolvent strong stability characterization** (uniformly bounded `C₀`-semigroups):
if `S` is a uniformly bounded complex-linear `C₀`-semigroup on a complex Banach space `X` with
`0 ∈ ρ(A)` and compact resolvent `R(0, A)`, then `S` is strongly stable if and only if `A` has no
purely imaginary eigenvalues. -/
theorem isStronglyStable_iff_of_isCompactOperator_resolvent_zero
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (hcomp : IsCompactOperator ((S.complexGenerator hS).resolvent 0 : X → X)) :
    S.IsStronglyStable ↔
      ∀ (ω : ℝ) (x : (S.complexGenerator hS).domain),
        S.complexGenerator hS x = ((ω : ℂ) * Complex.I) • (x : X) → (x : X) = 0 := by
  refine ⟨fun hstab ω x hx ↦ hstab.eq_zero_of_complexGenerator_eq_imag hS ω x hx,
    fun h_no_eig ↦ ?_⟩
  refine S.isStronglyStable_of_imag_subset_resolventSet hS hb fun ω ↦ ?_
  exact ((S.complexGenerator hS).mem_resolventSet_iff_of_isCompactOperator_resolvent_zero h0 hcomp
    ((ω : ℂ) * Complex.I)).mpr (h_no_eig ω)

end CompactResolventStability

end StronglyContinuousSemigroup

namespace ContractionSemigroup

section CompactResolventStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Compact-resolvent strong stability characterization** (contraction semigroups): a
complex-linear contraction semigroup `S` on a complex Banach space `X` with `0 ∈ ρ(A)` and compact
resolvent `R(0, A)` is strongly stable if and only if `A` has no purely imaginary eigenvalues. -/
theorem isStronglyStable_iff_of_isCompactOperator_resolvent_zero
    (S : ContractionSemigroup X) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h0 : (0 : ℂ) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    (hcomp : IsCompactOperator
      ((S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent 0 : X → X)) :
    S.toStronglyContinuousSemigroup.IsStronglyStable ↔
      ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
        S.toStronglyContinuousSemigroup.complexGenerator hS x =
          ((ω : ℂ) * Complex.I) • (x : X) → (x : X) = 0 :=
  S.toStronglyContinuousSemigroup.isStronglyStable_iff_of_isCompactOperator_resolvent_zero
    hS S.hasGrowthBound h0 hcomp

end CompactResolventStability

/-! ### Section 3: Contraction imaginary-eigenvector adjoint duality -/

section AdjointEigenvectorDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Contraction imaginary-eigenvector adjoint duality (semigroup form)**: if `S` is a
complex-linear contraction semigroup on a complex Hilbert space `H` and
`(S(t))† x = exp(-i ω t) • x` for all `t ≥ 0`, then `S(t) x = exp(i ω t) • x` for all `t ≥ 0`. -/
theorem apply_eq_exp_smul_of_adjoint_eq (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {ω : ℝ} {x : H}
    (hadj : ∀ t : ℝ≥0, (S.toStronglyContinuousSemigroup.complexLinearOperator hS t).adjoint x =
      Complex.exp (-(ω : ℂ) * Complex.I * (t : ℝ)) • x)
    (t : ℝ≥0) :
    S t x = Complex.exp ((ω : ℂ) * Complex.I * (t : ℝ)) • x := by
  let T : H →L[ℂ] H := S.toStronglyContinuousSemigroup.complexLinearOperator hS t
  have hTx_eq : T x = S t x := by
    rw [S.toStronglyContinuousSemigroup.complexLinearOperator_apply hS,
      S.toStronglyContinuousSemigroup_apply]
  set c : ℂ := Complex.exp ((ω : ℂ) * Complex.I * (t : ℝ))
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((ω : ℂ) * Complex.I * (t : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hc_conj : starRingEnd ℂ c = Complex.exp (-(ω : ℂ) * Complex.I * (t : ℝ)) := by
    dsimp only [c]
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_assoc]
  have hTx_le : ‖T x‖ ≤ ‖x‖ := by
    rw [hTx_eq, ← S.toStronglyContinuousSemigroup_apply]
    exact ((S.toStronglyContinuousSemigroup t).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (S.contracting t) (norm_nonneg x)).trans_eq (one_mul ‖x‖))
  have hTx_sq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTx_le 2
  have hinner : ⟪T x, c • x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪T x, c • x⟫_ℂ = c * ⟪T x, x⟫_ℂ := inner_smul_right _ _ _
      _ = c * ⟪x, T.adjoint x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = c * ⟪x, (starRingEnd ℂ c) • x⟫_ℂ := by rw [hadj t, hc_conj]
      _ = (c * starRingEnd ℂ c) * ⟪x, x⟫_ℂ := by rw [inner_smul_right, mul_assoc]
      _ = (‖c‖ : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj', inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
      _ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
          rw [hc_norm, Complex.ofReal_one, one_pow, one_mul, ← Complex.ofReal_pow]
  have hsub_sq : ‖T x - c • x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hinner, norm_smul, hc_norm, one_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  have hzero : T x - c • x = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsub_sq (sq_nonneg _)))
  rw [← hTx_eq]
  exact sub_eq_zero.mp hzero

/-- **Contraction imaginary-eigenvector adjoint duality (generator form)**: if `S` is a
complex-linear contraction semigroup on a complex Hilbert space `H` and
`(S(t))† x = exp(-i ω t) • x` for all `t ≥ 0`, then `x ∈ D(A)` and `A x = (i ω) • x`. -/
theorem mem_domain_and_complexGenerator_eq_of_adjoint_eq (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {ω : ℝ} {x : H}
    (hadj : ∀ t : ℝ≥0, (S.toStronglyContinuousSemigroup.complexLinearOperator hS t).adjoint x =
      Complex.exp (-(ω : ℂ) * Complex.I * (t : ℝ)) • x) :
    ∃ hx : x ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
      S.toStronglyContinuousSemigroup.complexGenerator hS ⟨x, hx⟩ =
        ((ω : ℂ) * Complex.I) • x := by
  let S₀ := S.toStronglyContinuousSemigroup
  have horb := S.apply_eq_exp_smul_of_adjoint_eq hS hadj
  have hslope : Tendsto
      (fun t : ℝ ↦ t⁻¹ • (Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((ω : ℂ) * Complex.I)) :=
    (TauCeti.tendsto_inv_smul_exp_mul_ofReal_sub_one ((ω : ℂ) * Complex.I)).mono_left
      (nhdsGT_le_nhdsNE 0)
  have hquot : Tendsto (fun t : ℝ ↦ (1 / t) • (S₀.realOperator t x - x))
      (𝓝[>] (0 : ℝ)) (𝓝 (((ω : ℂ) * Complex.I) • x)) := by
    refine (hslope.smul_const x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hreal : S₀.realOperator t x = Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) • x := by
      rw [S₀.realOperator_def, S.toStronglyContinuousSemigroup_apply, horb t.toNNReal,
        Real.coe_toNNReal t ht.le]
    calc (t⁻¹ • (Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) - 1)) • x
        = (t⁻¹ : ℝ) • ((Complex.exp (((ω : ℂ) * Complex.I) * (t : ℂ)) - 1) • x) := by
            rw [Complex.real_smul, RCLike.real_smul_eq_coe_smul (K := ℂ) t⁻¹, mul_smul]; rfl
      _ = (1 / t) • (S₀.realOperator t x - x) := by
            rw [hreal, sub_smul, one_smul, one_div]
  have hx_dom : x ∈ S₀.domain := (S₀.mem_domain_iff_tendsto x).mpr ⟨_, hquot⟩
  have hx_cdom : x ∈ (S₀.complexGenerator hS).domain := by
    rwa [S₀.complexGenerator_domain hS, S₀.mem_complexDomain_iff hS]
  refine ⟨hx_cdom, ?_⟩
  rw [S₀.complexGenerator_apply hS]
  exact S₀.generator_eq_of_tendsto hx_dom hquot

end AdjointEigenvectorDuality

/-! ### Section 4: Asymptotic Hilbert space and countable-spectrum Arendt–Batty theorem -/

section AsymptoticPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def asympNorm (S : ContractionSemigroup H) (x : H) : ℝ :=
  ⨅ t : ℝ≥0, ‖S t x‖

private lemma antitone_norm_orbit (S : ContractionSemigroup H) (x : H) :
    Antitone (fun t : ℝ≥0 ↦ ‖S t x‖) := by
  intro t₁ t₂ ht
  dsimp only
  rw [← tsub_add_cancel_of_le ht, ← S.toStronglyContinuousSemigroup_apply,
    S.toStronglyContinuousSemigroup.map_add_apply, S.toStronglyContinuousSemigroup_apply]
  exact ((S.toStronglyContinuousSemigroup (t₂ - t₁)).le_opNorm (S t₁ x)).trans
    ((mul_le_mul_of_nonneg_right (S.contracting (t₂ - t₁)) (norm_nonneg _)).trans_eq (one_mul _))

private lemma tendsto_norm_orbit_asympNorm (S : ContractionSemigroup H) (x : H) :
    Tendsto (fun t : ℝ≥0 ↦ ‖S t x‖) atTop (𝓝 (asympNorm S x)) :=
  tendsto_atTop_ciInf (antitone_norm_orbit S x)
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩

private lemma asympNorm_nonneg (S : ContractionSemigroup H) (x : H) :
    0 ≤ asympNorm S x :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

private lemma asympNorm_le_norm (S : ContractionSemigroup H) (x : H) :
    asympNorm S x ≤ ‖x‖ := by
  have hle : asympNorm S x ≤ ‖S 0 x‖ :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ : ℝ≥0 ↦ norm_nonneg _⟩ (0 : ℝ≥0)
  rwa [← S.toStronglyContinuousSemigroup_apply,
    S.toStronglyContinuousSemigroup.map_zero_apply] at hle

private lemma asympNorm_apply (S : ContractionSemigroup H) (s : ℝ≥0) (x : H) :
    asympNorm S (S s x) = asympNorm S x := by
  have h1 := tendsto_norm_orbit_asympNorm S (S s x)
  have hshift : Tendsto (fun t : ℝ≥0 ↦ t + s) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ht ↦ le_trans ht (le_add_right le_rfl)⟩
  have h2 : Tendsto (fun t : ℝ≥0 ↦ ‖S (t + s) x‖) atTop (𝓝 (asympNorm S x)) :=
    (tendsto_norm_orbit_asympNorm S x).comp hshift
  have heq : (fun t : ℝ≥0 ↦ ‖S (t + s) x‖) = fun t : ℝ≥0 ↦ ‖S t (S s x)‖ := by
    funext t
    rw [← S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup.map_add_apply,
      S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup_apply]
  rw [heq] at h2
  exact tendsto_nhds_unique h1 h2

private lemma asympNorm_comm_le (S : ContractionSemigroup H) (T : H →L[ℂ] H)
    (hT : ∀ (s : ℝ≥0) (x : H), S s (T x) = T (S s x)) (x : H) :
    asympNorm S (T x) ≤ ‖T‖ * asympNorm S x := by
  refine le_of_tendsto_of_tendsto (tendsto_norm_orbit_asympNorm S (T x))
    ((tendsto_norm_orbit_asympNorm S x).const_mul ‖T‖) (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [hT t x]
  exact T.le_opNorm (S t x)

private lemma exists_asympNorm_pos_of_not_isStronglyStable {S : ContractionSemigroup H}
    (hnot : ¬ S.toStronglyContinuousSemigroup.IsStronglyStable) :
    ∃ x₀ : H, 0 < asympNorm S x₀ := by
  by_contra! hall
  refine hnot (S.toStronglyContinuousSemigroup.isStronglyStable_iff.mpr fun x ↦ ?_)
  have h0 : asympNorm S x = 0 := le_antisymm (hall x) (asympNorm_nonneg S x)
  have hnn : Tendsto (fun t : ℝ≥0 ↦ ‖S t x‖) atTop (𝓝 0) :=
    h0 ▸ tendsto_norm_orbit_asympNorm S x
  have htoNN : Tendsto Real.toNNReal atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b : ℝ), fun _ ht ↦ Real.toNNReal_coe (r := b) ▸ Real.toNNReal_mono ht⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ((hnn.comp htoNN).congr fun t ↦ ?_)
  simp [StronglyContinuousSemigroup.realOperator_def]

private def asympInner (S : ContractionSemigroup H) (x y : H) : ℂ :=
  ((asympNorm S (x + y) : ℂ) ^ 2 - (asympNorm S (x - y) : ℂ) ^ 2 +
    ((asympNorm S (x - Complex.I • y) : ℂ) ^ 2 -
      (asympNorm S (x + Complex.I • y) : ℂ) ^ 2) * Complex.I) / 4

private lemma tendsto_inner_orbit_asympInner (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (x y : H) :
    Tendsto (fun t : ℝ≥0 ↦ ⟪S t x, S t y⟫_ℂ) atTop (𝓝 (asympInner S x y)) := by
  have hterm : ∀ z : H, Tendsto (fun t : ℝ≥0 ↦ (‖S t z‖ : ℂ) ^ 2) atTop
      (𝓝 ((asympNorm S z : ℂ) ^ 2)) := fun z ↦
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_norm_orbit_asympNorm S z)).pow 2
  have hcomb := (((hterm (x + y)).sub (hterm (x - y))).add
    (((hterm (x - Complex.I • y)).sub (hterm (x + Complex.I • y))).mul_const Complex.I)).div_const
      (4 : ℂ)
  refine hcomb.congr fun t ↦ ?_
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (S t x) (S t y), RCLike.I_to_complex,
    RCLike.ofReal_eq_complex_ofReal]
  simp only [← S.toStronglyContinuousSemigroup_apply, ← hS.map_smul, ← map_add, ← map_sub]

private lemma asympInner_self (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (x : H) :
    asympInner S x x = (asympNorm S x : ℂ) ^ 2 := by
  have h1 := tendsto_inner_orbit_asympInner S hS x x
  have h2 : Tendsto (fun t : ℝ≥0 ↦ ⟪S t x, S t x⟫_ℂ) atTop (𝓝 ((asympNorm S x : ℂ) ^ 2)) := by
    simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_norm_orbit_asympNorm S x)).pow 2
  exact tendsto_nhds_unique h1 h2

@[ext]
private structure AsympSpace {S : ContractionSemigroup H}
    (_hS : S.toStronglyContinuousSemigroup.IsComplexLinear) where
  vec : H

private instance instSeminormedAddCommGroupAsympSpace {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    SeminormedAddCommGroup (AsympSpace hS) where
  zero := ⟨0⟩
  add a b := ⟨a.vec + b.vec⟩
  neg a := ⟨-a.vec⟩
  sub a b := ⟨a.vec - b.vec⟩
  nsmul n a := ⟨n • a.vec⟩
  zsmul n a := ⟨n • a.vec⟩
  add_assoc _ _ _ := AsympSpace.ext (add_assoc _ _ _)
  zero_add _ := AsympSpace.ext (zero_add _)
  add_zero _ := AsympSpace.ext (add_zero _)
  nsmul_zero _ := AsympSpace.ext (zero_smul _ _)
  nsmul_succ n a := AsympSpace.ext (succ_nsmul a.vec n)
  neg_add_cancel _ := AsympSpace.ext (neg_add_cancel _)
  zsmul_zero' _ := AsympSpace.ext (zero_smul _ _)
  zsmul_succ' n a := AsympSpace.ext (SubNegMonoid.zsmul_succ' n a.vec)
  zsmul_neg' n a := AsympSpace.ext (SubNegMonoid.zsmul_neg' n a.vec)
  sub_eq_add_neg _ _ := AsympSpace.ext (sub_eq_add_neg _ _)
  add_comm _ _ := AsympSpace.ext (add_comm _ _)
  norm a := asympNorm S a.vec
  dist a b := asympNorm S (a.vec - b.vec)
  dist_self a := by
    rw [sub_self]
    exact le_antisymm ((asympNorm_le_norm S 0).trans_eq norm_zero) (asympNorm_nonneg S 0)
  dist_comm a b := by
    refine tendsto_nhds_unique (tendsto_norm_orbit_asympNorm S (a.vec - b.vec))
      ((tendsto_norm_orbit_asympNorm S (b.vec - a.vec)).congr fun t ↦ ?_)
    rw [map_sub, map_sub, norm_sub_rev]
  dist_triangle a b c := by
    refine le_of_tendsto_of_tendsto (tendsto_norm_orbit_asympNorm S (a.vec - c.vec))
      ((tendsto_norm_orbit_asympNorm S (a.vec - b.vec)).add
        (tendsto_norm_orbit_asympNorm S (b.vec - c.vec)))
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_sub, map_sub, map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  dist_eq a b := by
    refine tendsto_nhds_unique (tendsto_norm_orbit_asympNorm S (a.vec - b.vec))
      ((tendsto_norm_orbit_asympNorm S (-a.vec + b.vec)).congr fun t ↦ ?_)
    rw [map_sub, map_add, map_neg, ← sub_eq_neg_add, norm_sub_rev]

private lemma asympSpace_zero_vec {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (0 : AsympSpace hS).vec = 0 := rfl

private lemma asympSpace_add_vec {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (a b : AsympSpace hS) :
    (a + b).vec = a.vec + b.vec := rfl

private lemma norm_asympSpace {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (a : AsympSpace hS) :
    ‖a‖ = asympNorm S a.vec := rfl

private instance instInnerProductSpaceAsympSpace {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    InnerProductSpace ℂ (AsympSpace hS) where
  smul c a := ⟨c • a.vec⟩
  one_smul _ := AsympSpace.ext (one_smul _ _)
  mul_smul _ _ _ := AsympSpace.ext (mul_smul _ _ _)
  smul_zero a := AsympSpace.ext (by rw [asympSpace_zero_vec]; exact smul_zero a)
  smul_add c a b := AsympSpace.ext (by rw [asympSpace_add_vec]; exact smul_add c a.vec b.vec)
  add_smul c d a := AsympSpace.ext (by rw [asympSpace_add_vec]; exact add_smul c d a.vec)
  zero_smul a := AsympSpace.ext (by rw [asympSpace_zero_vec]; exact zero_smul ℂ a.vec)
  norm_smul_le r a := by
    rw [norm_asympSpace, norm_asympSpace]
    refine le_of_tendsto_of_tendsto (tendsto_norm_orbit_asympNorm S (r • a.vec))
      ((tendsto_norm_orbit_asympNorm S a.vec).const_mul ‖r‖)
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← S.toStronglyContinuousSemigroup_apply, hS.map_smul,
      S.toStronglyContinuousSemigroup_apply, norm_smul]
  inner a b := asympInner S a.vec b.vec
  norm_sq_eq_re_inner a := by
    rw [norm_asympSpace, RCLike.re_to_complex, asympInner_self S hS a.vec, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  conj_inner_symm a b := by
    have h1 := (Complex.continuous_conj.continuousAt.tendsto).comp
      (tendsto_inner_orbit_asympInner S hS b.vec a.vec)
    have h2 := tendsto_inner_orbit_asympInner S hS a.vec b.vec
    exact tendsto_nhds_unique (h1.congr fun _ ↦ inner_conj_symm _ _) h2
  add_left a b c := by
    rw [asympSpace_add_vec]
    have h1 := tendsto_inner_orbit_asympInner S hS (a.vec + b.vec) c.vec
    have h2 := (tendsto_inner_orbit_asympInner S hS a.vec c.vec).add
      (tendsto_inner_orbit_asympInner S hS b.vec c.vec)
    exact tendsto_nhds_unique (h1.congr fun _ ↦ by rw [map_add, inner_add_left]) h2
  smul_left a b r := by
    have h1 := tendsto_inner_orbit_asympInner S hS (r • a.vec) b.vec
    have h2 := (tendsto_inner_orbit_asympInner S hS a.vec b.vec).const_mul (starRingEnd ℂ r)
    exact tendsto_nhds_unique
      (h1.congr fun _ ↦ by
        rw [← S.toStronglyContinuousSemigroup_apply, hS.map_smul,
          S.toStronglyContinuousSemigroup_apply, inner_smul_left]) h2

private lemma asympSpace_smul_vec {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (c : ℂ) (a : AsympSpace hS) :
    (c • a).vec = c • a.vec := rfl

private abbrev AsympCompletion {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) : Type _ :=
  UniformSpace.Completion (AsympSpace hS)

private def asympMkCLM {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) : H →L[ℂ] AsympSpace hS :=
  LinearMap.mkContinuous
    { toFun := fun x : H ↦ (⟨x⟩ : AsympSpace hS)
      map_add' := fun _ _ ↦ AsympSpace.ext rfl
      map_smul' := fun _ _ ↦ AsympSpace.ext rfl }
    1 fun x ↦ by
      rw [one_mul, norm_asympSpace]
      exact asympNorm_le_norm S x

private def asympQuotCLM {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) : H →L[ℂ] AsympCompletion hS :=
  (UniformSpace.Completion.toComplL (S := ℂ) (α := AsympSpace hS)).comp (asympMkCLM hS)

private lemma asympQuotCLM_apply {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (x : H) :
    asympQuotCLM hS x = ((⟨x⟩ : AsympSpace hS) : AsympCompletion hS) :=
  rfl

private lemma norm_asympQuotCLM_apply {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (x : H) :
    ‖asympQuotCLM hS x‖ = asympNorm S x := by
  rw [asympQuotCLM_apply, UniformSpace.Completion.norm_coe, norm_asympSpace]

private lemma denseRange_asympQuotCLM {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    DenseRange (asympQuotCLM hS) := by
  have hsurj : Function.Surjective (asympMkCLM hS) := fun a ↦ ⟨a.vec, AsympSpace.ext rfl⟩
  exact UniformSpace.Completion.denseRange_coe.comp hsurj.denseRange
    (UniformSpace.Completion.continuous_coe (AsympSpace hS))

private def asympLift {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (T : H →L[ℂ] H)
    (hT : ∀ (s : ℝ≥0) (x : H), S s (T x) = T (S s x)) :
    AsympCompletion hS →L[ℂ] AsympCompletion hS :=
  (LinearMap.mkContinuous
    { toFun := fun a : AsympSpace hS ↦ (⟨T a.vec⟩ : AsympSpace hS)
      map_add' := fun a b ↦ AsympSpace.ext (by
        rw [asympSpace_add_vec, asympSpace_add_vec, T.map_add])
      map_smul' := fun c a ↦ AsympSpace.ext (by
        rw [asympSpace_smul_vec, RingHom.id_apply, asympSpace_smul_vec, T.map_smul]) }
    ‖T‖ fun a ↦ by
      rw [norm_asympSpace, norm_asympSpace]
      exact asympNorm_comm_le S T hT a.vec).completion

private lemma asympLift_apply_quot {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (T : H →L[ℂ] H)
    (hT : ∀ (s : ℝ≥0) (x : H), S s (T x) = T (S s x)) (x : H) :
    asympLift hS T hT (asympQuotCLM hS x) = asympQuotCLM hS (T x) := by
  rw [asympQuotCLM_apply, asympLift, ContinuousLinearMap.completion_apply_coe]; rfl

private lemma asympSemigroup_comm {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t s : ℝ≥0) (x : H) :
    S s (S.toStronglyContinuousSemigroup.complexLinearOperator hS t x) =
      S.toStronglyContinuousSemigroup.complexLinearOperator hS t (S s x) := by
  rw [S.toStronglyContinuousSemigroup.complexLinearOperator_apply hS,
    S.toStronglyContinuousSemigroup.complexLinearOperator_apply hS,
    ← S.toStronglyContinuousSemigroup_apply s,
    ← S.toStronglyContinuousSemigroup.map_add_apply,
    ← S.toStronglyContinuousSemigroup.map_add_apply, add_comm]

private def asympOp {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) :
    AsympCompletion hS →L[ℂ] AsympCompletion hS :=
  asympLift hS (S.toStronglyContinuousSemigroup.complexLinearOperator hS t)
    (asympSemigroup_comm hS t)

private lemma asympOp_apply_quot {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) (x : H) :
    asympOp hS t (asympQuotCLM hS x) = asympQuotCLM hS (S t x) := by
  rw [asympOp, asympLift_apply_quot, S.toStronglyContinuousSemigroup.complexLinearOperator_apply hS,
    S.toStronglyContinuousSemigroup_apply]

private lemma norm_asympOp_apply {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) (y : AsympCompletion hS) :
    ‖asympOp hS t y‖ = ‖y‖ := by
  have hcl : IsClosed {z : AsympCompletion hS | ‖asympOp hS t z‖ = ‖z‖} :=
    isClosed_eq (continuous_norm.comp (asympOp hS t).continuous) continuous_norm
  refine DenseRange.induction_on (denseRange_asympQuotCLM hS) y hcl fun x ↦ ?_
  change ‖asympOp hS t (asympQuotCLM hS x)‖ = ‖asympQuotCLM hS x‖
  rw [asympOp_apply_quot, norm_asympQuotCLM_apply, norm_asympQuotCLM_apply, asympNorm_apply]

private lemma norm_asympOp_restrictScalars_le {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) :
    ‖(asympOp hS t).restrictScalars ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    change ‖asympOp hS t y‖ ≤ 1 * ‖y‖
    rw [norm_asympOp_apply, one_mul]

private lemma asympOp_zero_eq_id {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (asympOp hS 0).restrictScalars ℝ = ContinuousLinearMap.id ℝ (AsympCompletion hS) :=
  ContinuousLinearMap.ext fun y ↦
    DenseRange.induction_on (denseRange_asympQuotCLM hS) y
      (isClosed_eq ((asympOp hS 0).restrictScalars ℝ).continuous
        (ContinuousLinearMap.id ℝ (AsympCompletion hS)).continuous) fun x ↦ by
        change asympOp hS 0 (asympQuotCLM hS x) = asympQuotCLM hS x
        rw [asympOp_apply_quot, ← S.toStronglyContinuousSemigroup_apply,
          S.toStronglyContinuousSemigroup.map_zero_apply]

private lemma asympOp_add_eq_comp {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (s t : ℝ≥0) :
    (asympOp hS (s + t)).restrictScalars ℝ =
      ((asympOp hS s).restrictScalars ℝ).comp ((asympOp hS t).restrictScalars ℝ) :=
  ContinuousLinearMap.ext fun y ↦
    DenseRange.induction_on (denseRange_asympQuotCLM hS) y
      (isClosed_eq ((asympOp hS (s + t)).restrictScalars ℝ).continuous
        (((asympOp hS s).restrictScalars ℝ).comp
          ((asympOp hS t).restrictScalars ℝ)).continuous) fun x ↦ by
        change asympOp hS (s + t) (asympQuotCLM hS x) =
          asympOp hS s (asympOp hS t (asympQuotCLM hS x))
        rw [asympOp_apply_quot, asympOp_apply_quot, asympOp_apply_quot,
          ← S.toStronglyContinuousSemigroup_apply,
          S.toStronglyContinuousSemigroup.map_add_apply,
          S.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup_apply]

private lemma asympOp_continuousAt_zero_on_range {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    ∀ y ∈ Set.range (asympQuotCLM hS),
      ContinuousAt (fun t : ℝ≥0 ↦ (asympOp hS t).restrictScalars ℝ y) 0 := by
  rintro _ ⟨x, rfl⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hSx⟩ :=
    Metric.continuousAt_iff.mp (S.toStronglyContinuousSemigroup.continuousAt_zero x) ε hε
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  have hStx : ‖S t x - x‖ < ε := by
    simpa [S.toStronglyContinuousSemigroup.map_zero_apply, dist_eq_norm] using hSx ht
  change dist (asympOp hS t (asympQuotCLM hS x)) (asympOp hS 0 (asympQuotCLM hS x)) < ε
  rw [asympOp_apply_quot, asympOp_apply_quot, ← S.toStronglyContinuousSemigroup_apply 0,
    S.toStronglyContinuousSemigroup.map_zero_apply, dist_eq_norm,
    ← (asympQuotCLM hS).map_sub, norm_asympQuotCLM_apply]
  exact (asympNorm_le_norm S (S t x - x)).trans_lt hStx

private def asympSCS {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    StronglyContinuousSemigroup (AsympCompletion hS) :=
  StronglyContinuousSemigroup.ofDense
    (fun t : ℝ≥0 ↦ (asympOp hS t).restrictScalars ℝ)
    (asympOp_zero_eq_id hS)
    (asympOp_add_eq_comp hS)
    ⟨1, zero_lt_one, 1, fun t _ ↦ norm_asympOp_restrictScalars_le hS t⟩
    (denseRange_asympQuotCLM hS)
    (asympOp_continuousAt_zero_on_range hS)

private lemma asympSCS_op_eq {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) :
    asympSCS hS t = (asympOp hS t).restrictScalars ℝ :=
  StronglyContinuousSemigroup.ofDense_apply _ _ _ _ _ _ t

private def asympContractionSemigroup {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    ContractionSemigroup (AsympCompletion hS) where
  toStronglyContinuousSemigroup := asympSCS hS
  contracting t := by
    change ‖asympSCS hS t‖ ≤ 1
    rw [asympSCS_op_eq]
    exact norm_asympOp_restrictScalars_le hS t

private lemma asympContractionSemigroup_apply {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) (y : AsympCompletion hS) :
    asympContractionSemigroup hS t y = asympOp hS t y := by
  change asympSCS hS t y = asympOp hS t y
  rw [asympSCS_op_eq]; rfl

private lemma isComplexLinear_asympContractionSemigroup {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    (asympContractionSemigroup hS).toStronglyContinuousSemigroup.IsComplexLinear :=
  (asympContractionSemigroup hS).toStronglyContinuousSemigroup.isComplexLinear_iff.mpr fun t z y ↦
    by
      change asympContractionSemigroup hS t (z • y) = z • asympContractionSemigroup hS t y
      rw [asympContractionSemigroup_apply, asympContractionSemigroup_apply,
        (asympOp hS t).map_smul]

end AsymptoticPreHilbert

section AsymptoticResolventLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma mem_resolventSet_asympContractionSemigroup {S : ContractionSemigroup H}
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) {z : ℂ}
    (hz : z ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet) :
    z ∈ ((asympContractionSemigroup hS).toStronglyContinuousSemigroup.complexGenerator
      (isComplexLinear_asympContractionSemigroup hS)).continuousResolventSet := by
  let S₀ := S.toStronglyContinuousSemigroup
  let V := asympContractionSemigroup hS
  let V₀ := V.toStronglyContinuousSemigroup
  let hV := isComplexLinear_asympContractionSemigroup hS
  let q := asympQuotCLM hS
  have hq_dense : DenseRange q := denseRange_asympQuotCLM hS
  let A := S₀.complexGenerator hS
  let B := V₀.complexGenerator hV
  have hV_real_q : ∀ (t : ℝ) (x : H), V₀.realOperator t (q x) = q (S₀.realOperator t x) :=
    fun t x ↦ by
      rw [V₀.realOperator_def, S₀.realOperator_def, V.toStronglyContinuousSemigroup_apply,
        S.toStronglyContinuousSemigroup_apply, asympContractionSemigroup_apply,
        asympOp_apply_quot]
  have hq_graph : ∀ x : A.domain, (q (x : H), q (A x)) ∈ B.graph := fun x ↦ by
    have hxS : (x : H) ∈ S₀.domain := by
      rw [← S₀.mem_complexDomain_iff hS, ← S₀.complexGenerator_domain hS]; exact x.property
    have hlimS := S₀.generator_tendsto ⟨(x : H), hxS⟩
    have hlimV : Tendsto (fun t : ℝ ↦ (1 / t) • (V₀.realOperator t (q (x : H)) - q (x : H)))
        (𝓝[>] (0 : ℝ)) (𝓝 (q (A x))) := by
      let qR : H →L[ℝ] AsympCompletion hS := q.restrictScalars ℝ
      have h1 := (qR.continuous.tendsto _).comp hlimS
      refine (h1.congr fun t ↦ ?_).trans_eq ?_
      · dsimp only [Function.comp_apply]
        rw [qR.map_smul, qR.map_sub]
        simp only [qR, ContinuousLinearMap.coe_restrictScalars', hV_real_q]
      · congr 1
        rw [show qR _ = q _ from rfl, S₀.complexGenerator_apply hS x]
    have hq_dom : q (x : H) ∈ V₀.domain := (V₀.mem_domain_iff_tendsto _).mpr ⟨_, hlimV⟩
    have hq_Bdom : q (x : H) ∈ B.domain := by
      rwa [V₀.complexGenerator_domain hV, V₀.mem_complexDomain_iff hV]
    refine B.mem_graph_iff.mpr ⟨⟨q (x : H), hq_Bdom⟩, rfl, ?_⟩
    exact (V₀.complexGenerator_apply hV ⟨q (x : H), hq_Bdom⟩).trans
      (V₀.generator_eq_of_tendsto hq_dom hlimV)
  let R_z : H →L[ℂ] H := A.resolvent z
  have hR_comm : ∀ (s : ℝ≥0) (x : H), S s (R_z x) = R_z (S s x) := fun s x ↦ by
    simpa [S₀, R_z, StronglyContinuousSemigroup.realOperator_coe] using
      S₀.realOperator_resolvent_comm hS hz (s : ℝ) x
  let R_lift : AsympCompletion hS →L[ℂ] AsympCompletion hS := asympLift hS R_z hR_comm
  have hR_lift_V : ∀ (s : ℝ≥0) (y : AsympCompletion hS), V₀ s (R_lift y) = R_lift (V₀ s y) :=
    fun s y ↦
      DenseRange.induction_on hq_dense y
        (isClosed_eq ((V₀ s).continuous.comp R_lift.continuous)
          (R_lift.continuous.comp (V₀ s).continuous)) fun x ↦ by
        change V s (R_lift (q x)) = R_lift (V s (q x))
        rw [asympLift_apply_quot, asympContractionSemigroup_apply, asympOp_apply_quot,
          asympContractionSemigroup_apply, asympOp_apply_quot, asympLift_apply_quot, hR_comm]
  have hgraph_all : ∀ y : AsympCompletion hS, (R_lift y, z • R_lift y - y) ∈ B.graph := fun y ↦ by
    have hcl : IsClosed {w : AsympCompletion hS | (R_lift w, z • R_lift w - w) ∈ B.graph} :=
      (V₀.isClosed_complexGenerator hV).preimage
        (R_lift.continuous.prodMk ((R_lift.continuous.const_smul z).sub continuous_id))
    refine DenseRange.induction_on hq_dense y hcl fun x ↦ ?_
    let u : A.domain := ⟨R_z x, A.resolvent_mem_domain hz x⟩
    have hAu : A u = z • R_z x - x := A.apply_resolvent hz x
    have hg := hq_graph u
    change (R_lift (q x), z • R_lift (q x) - q x) ∈ B.graph
    rw [show R_lift (q x) = q (R_z x) from asympLift_apply_quot hS R_z hR_comm x]
    simpa only [u, hAu, map_sub, map_smul] using hg
  refine LinearPMap.IsResolventAt.mem_continuousResolventSet (R := R_lift)
    (LinearPMap.isResolventAt_iff_forall_mem_graph.mpr ⟨hgraph_all, ?_⟩)
  rintro ⟨u, v⟩ hp
  obtain ⟨u_dom, rfl, rfl⟩ := B.mem_graph_iff.mp hp
  obtain ⟨hmem_Ru, hB_Ru⟩ := V₀.complexGenerator_commute hV R_lift hR_lift_V u_dom
  obtain ⟨w_dom, hw_coe, hw_val⟩ := B.mem_graph_iff.mp (hgraph_all (u_dom : AsympCompletion hS))
  dsimp only at hw_coe hw_val
  have hw_eq : w_dom = ⟨R_lift (u_dom : AsympCompletion hS), hmem_Ru⟩ := Subtype.ext hw_coe
  have hright : z • R_lift (u_dom : AsympCompletion hS) - R_lift (B u_dom) =
      (u_dom : AsympCompletion hS) := by
    rw [← hB_Ru, ← hw_eq, show V₀.complexGenerator hV w_dom = B w_dom from rfl, hw_val,
      sub_sub_cancel]
  rw [map_sub, map_smul, hright]

end AsymptoticResolventLift

section IsometricUnitaryUpgrade

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- An isometric complex-linear `C₀`-semigroup preserves the complex inner product, so its
negative real generator `-V.generator` has vanishing real quadratic form and is dissipative. -/
private lemma isDissipative_neg_generator_of_isometric (V : StronglyContinuousSemigroup Y)
    (hV : V.IsComplexLinear) (hiso : ∀ (t : ℝ≥0) (y : Y), ‖V t y‖ = ‖y‖) :
    IsDissipative (-V.generator) := by
  let _ : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y
  refine (isDissipative_iff_real_inner_nonpos (-V.generator)).mpr fun x ↦ ?_
  have hinner_map : ∀ (t : ℝ), 0 ≤ t → ⟪V.realOperator t (x : Y), V.realOperator t (x : Y)⟫_ℂ =
      ⟪(x : Y), (x : Y)⟫_ℂ := fun t _ ↦ by
    let L : Y →ₗᵢ[ℂ] Y :=
      { toLinearMap := (V.complexLinearOperator hV t.toNNReal).toLinearMap
        norm_map' := fun y ↦ by simpa using hiso t.toNNReal y }
    simpa [V.realOperator_def, L] using L.inner_map_map (x : Y) (x : Y)
  have hxG : (x : Y) ∈ V.generator.domain := by
    rw [← LinearPMap.neg_domain]; exact x.property
  have hxV : (x : Y) ∈ V.domain := by
    rwa [← V.generator_domain]
  have hderiv := (V.realOperator_hasDerivWithinAt_zero ⟨(x : Y), hxV⟩).inner ℂ
    (V.realOperator_hasDerivWithinAt_zero ⟨(x : Y), hxV⟩)
  have hconst_deriv := (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) ⟪(x : Y), (x : Y)⟫_ℂ
    ).congr_of_mem (fun t ht ↦ hinner_map t ht) Set.self_mem_Ici
  have hzero : ⟪(x : Y), V.generator ⟨(x : Y), hxG⟩⟫_ℂ +
      ⟪V.generator ⟨(x : Y), hxG⟩, (x : Y)⟫_ℂ = 0 := by
    simpa only [V.realOperator_zero_apply] using
      UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ)) (uniqueDiffWithinAt_Ici 0) hderiv hconst_deriv
  have hre_zero : (⟪V.generator ⟨(x : Y), hxG⟩, (x : Y)⟫_ℂ).re = 0 := by
    have hre := congrArg Complex.re hzero
    have hconj : (⟪(x : Y), V.generator ⟨(x : Y), hxG⟩⟫_ℂ).re =
        (⟪V.generator ⟨(x : Y), hxG⟩, (x : Y)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    simp only [Complex.add_re, Complex.zero_re, hconj] at hre
    linarith
  have hneg_app : (-V.generator) x = -V.generator ⟨(x : Y), hxG⟩ :=
    LinearPMap.neg_apply V.generator x
  rw [real_inner_eq_re_inner, hneg_app, inner_neg_left, RCLike.re_to_complex,
    Complex.neg_re, hre_zero, neg_zero]

/-- If `-(R : ℂ)` (`R > 0`) lies in the resolvent set of `V.complexGenerator hV`, then
`y ↦ R • y - (-V.generator) y` is surjective onto `Y`. -/
private lemma neg_generator_smul_sub_surjective_of_neg_mem_resolventSet
    (V : StronglyContinuousSemigroup Y) (hV : V.IsComplexLinear) {R : ℝ}
    (hmem : -(R : ℂ) ∈ (V.complexGenerator hV).continuousResolventSet) :
    Function.Surjective fun x : (-V.generator).domain ↦ R • (x : Y) - (-V.generator) x := by
  intro y
  obtain ⟨u, hu⟩ := ((V.complexGenerator hV).smul_sub_bijective hmem).surjective (-y)
  dsimp only at hu
  have hu_dom : (u : Y) ∈ (-V.generator).domain := by
    rw [LinearPMap.neg_domain, V.generator_domain, ← V.mem_complexDomain_iff hV,
      ← V.complexGenerator_domain hV]
    exact u.property
  refine ⟨⟨(u : Y), hu_dom⟩, ?_⟩
  dsimp only
  have hu_gen : (u : Y) ∈ V.generator.domain := by rwa [← LinearPMap.neg_domain]
  have hgen : V.generator ⟨(u : Y), hu_gen⟩ = V.complexGenerator hV u :=
    (V.complexGenerator_apply hV u).symm
  have hneg_app : (-V.generator) ⟨(u : Y), hu_dom⟩ = -V.generator ⟨(u : Y), hu_gen⟩ :=
    LinearPMap.neg_apply V.generator ⟨(u : Y), hu_dom⟩
  calc R • (u : Y) - (-V.generator) ⟨(u : Y), hu_dom⟩
      = R • (u : Y) + V.complexGenerator hV u := by rw [hneg_app, sub_neg_eq_add, hgen]
    _ = -((-(R : ℂ)) • (u : Y) - V.complexGenerator hV u) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          module
    _ = y := by rw [hu, neg_neg]

variable [CompleteSpace Y]

/-- An isometric complex-linear `C₀`-semigroup on a complex Hilbert space whose complex generator
`B` has countable imaginary spectrum extends to a unitary `C₀`-group `U` with `U.toSemigroup = V`.
-/
private lemma exists_unitary_group_of_isometric_countable_imag_spectrum
    (V : ContractionSemigroup Y) (hV : V.toStronglyContinuousSemigroup.IsComplexLinear)
    (hiso : ∀ (t : ℝ≥0) (y : Y), ‖V t y‖ = ‖y‖)
    (hcount :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (V.toStronglyContinuousSemigroup.complexGenerator hV).continuousResolventSet}.Countable) :
    ∃ U : StronglyContinuousGroup Y,
      U.IsUnitary ∧ U.toSemigroup = V.toStronglyContinuousSemigroup := by
  let V₀ := V.toStronglyContinuousSemigroup
  let B := V₀.complexGenerator hV
  have hdiss_V : IsDissipative (-V₀.generator) :=
    isDissipative_neg_generator_of_isometric V₀ hV hiso
  -- Pick `ω₀ : ℝ` with `i ω₀ ∈ B.continuousResolventSet` using uncountability of `ℝ`
  have hex_ω₀ : ∃ ω₀ : ℝ, (ω₀ : ℂ) * Complex.I ∈ B.continuousResolventSet := by
    by_contra! hall
    have hsub : (Set.univ : Set ℝ) ⊆ {ω : ℝ | (ω : ℂ) * Complex.I ∉ B.continuousResolventSet} :=
      fun ω _ ↦ hall ω
    exact Cardinal.not_countable_real (hcount.mono hsub)
  obtain ⟨ω₀, hω₀⟩ := hex_ω₀
  let W₀ := V₀.phaseShift hV ω₀
  have hW : W₀.IsComplexLinear := hV.phaseShift ω₀
  have hiso_W : ∀ (t : ℝ≥0) (y : Y), ‖W₀ t y‖ = ‖y‖ := fun t y ↦ by
    change ‖(V₀.phaseShift hV ω₀) t y‖ = ‖y‖
    rw [V₀.phaseShift_apply_apply hV ω₀ t y, norm_smul, Complex.norm_exp]
    have hre : (-(ω₀ * (t : ℝ)) * Complex.I : ℂ).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul]
    exact hiso t y
  have hdiss_W : IsDissipative (-W₀.generator) :=
    isDissipative_neg_generator_of_isometric W₀ hW hiso_W
  have h0_W : (0 : ℂ) ∈ (W₀.complexGenerator hW).continuousResolventSet := by
    rw [V₀.complexGenerator_phaseShift hV ω₀,
      TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff, zero_add]
    exact hω₀
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (W₀.complexGenerator hW).isOpen_continuousResolventSet 0 h0_W
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  have hneg_δ_W : -(δ : ℂ) ∈ (W₀.complexGenerator hW).continuousResolventSet := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hδ_pos.le]
    exact half_lt_self hε
  have hmdiss_W : IsMDissipative (-W₀.generator) :=
    hdiss_W.isMDissipative hδ_pos
      (neg_generator_smul_sub_surjective_of_neg_mem_resolventSet W₀ hW hneg_δ_W)
  -- Propagate along the shifted horizontal ray to `R = |ω₀| + 1`, then step vertically to `-R`
  set R : ℝ := |ω₀| + 1
  have hR_pos : 0 < R := by positivity
  set z_R : ℂ := -(R : ℂ) + (ω₀ : ℂ) * Complex.I
  have hsurj_R_W := hmdiss_W.smul_sub_surjective hR_pos
  have hW_eval : ∀ (w : Y) (hw_B : w ∈ B.domain) (hw_neg : w ∈ (-W₀.generator).domain),
      (-W₀.generator) ⟨w, hw_neg⟩ = -(B ⟨w, hw_B⟩ - ((ω₀ : ℂ) * Complex.I) • w) := by
    intro w hw_B hw_neg
    have hw_cW : w ∈ (W₀.complexGenerator hW).domain := by
      rw [W₀.complexGenerator_domain hW, W₀.mem_complexDomain_iff hW, V₀.phaseShift_domain hV ω₀,
        ← V₀.mem_complexDomain_iff hV, ← V₀.complexGenerator_domain hV]
      exact hw_B
    have hw_sub : w ∈ (B.subScalar ((ω₀ : ℂ) * Complex.I)).domain := by
      rwa [LinearPMap.subScalar_domain]
    have hw_gen : w ∈ W₀.generator.domain := by rwa [← LinearPMap.neg_domain]
    calc (-W₀.generator) ⟨w, hw_neg⟩
        = -W₀.generator ⟨w, hw_gen⟩ := LinearPMap.neg_apply W₀.generator ⟨w, hw_neg⟩
      _ = -W₀.complexGenerator hW ⟨w, hw_cW⟩ := by rw [W₀.complexGenerator_apply hW ⟨w, hw_cW⟩]
      _ = -(B.subScalar ((ω₀ : ℂ) * Complex.I) ⟨w, hw_sub⟩) := by
            rw [LinearPMap.congr_fun (V₀.complexGenerator_phaseShift hV ω₀) hw_cW hw_sub]
      _ = -(B ⟨w, hw_B⟩ - ((ω₀ : ℂ) * Complex.I) • w) := by rw [LinearPMap.subScalar_apply]
  have hsurj_zR : Function.Surjective fun x : B.domain ↦ z_R • (x : Y) - B x := by
    intro y
    obtain ⟨u, hu⟩ := hsurj_R_W (-y)
    dsimp only at hu
    have hu_B : (u : Y) ∈ B.domain := by
      have h1 : (u : Y) ∈ W₀.domain := by
        rw [← W₀.generator_domain, ← LinearPMap.neg_domain]; exact u.property
      rw [V₀.phaseShift_domain hV ω₀] at h1
      rwa [V₀.complexGenerator_domain hV, V₀.mem_complexDomain_iff hV]
    refine ⟨⟨(u : Y), hu_B⟩, ?_⟩
    dsimp only
    rw [hW_eval (u : Y) hu_B u.property, sub_neg_eq_add] at hu
    have hlin : z_R • (u : Y) - B ⟨(u : Y), hu_B⟩ =
        -(R • (u : Y) + (B ⟨(u : Y), hu_B⟩ - ((ω₀ : ℂ) * Complex.I) • (u : Y))) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      dsimp only [z_R]
      module
    rw [hlin, hu, neg_neg]
  have hlb_zR : ∀ x : B.domain, R * ‖(x : Y)‖ ≤ ‖z_R • (x : Y) - B x‖ := fun x ↦ by
    have hx_W : (x : Y) ∈ (-W₀.generator).domain := by
      rw [LinearPMap.neg_domain, W₀.generator_domain, V₀.phaseShift_domain hV ω₀,
        ← V₀.mem_complexDomain_iff hV, ← V₀.complexGenerator_domain hV]
      exact x.property
    have hd := hdiss_W R hR_pos ⟨(x : Y), hx_W⟩
    have heq : ‖R • (x : Y) - (-W₀.generator) ⟨(x : Y), hx_W⟩‖ = ‖z_R • (x : Y) - B x‖ := by
      rw [← norm_neg (z_R • (x : Y) - B x)]
      congr 1
      rw [hW_eval (x : Y) x.property hx_W, sub_neg_eq_add,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      dsimp only [z_R]
      module
    rwa [heq] at hd
  have hzR_mem : z_R ∈ B.continuousResolventSet :=
    B.mem_continuousResolventSet_of_surjective_of_norm_le hsurj_zR hR_pos hlb_zR
  have hzR_norm : ‖B.resolvent z_R‖ ≤ R⁻¹ :=
    (B.isResolventAt_resolvent hzR_mem).norm_le_inv hR_pos hlb_zR
  have hdist_lt : ‖-(R : ℂ) - z_R‖ * ‖B.resolvent z_R‖ < 1 := by
    have hsub : ‖-(R : ℂ) - z_R‖ = |ω₀| := by
      rw [show -(R : ℂ) - z_R = -((ω₀ : ℂ) * Complex.I) by dsimp [z_R]; ring,
        norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [hsub]
    calc |ω₀| * ‖B.resolvent z_R‖ ≤ |ω₀| * R⁻¹ :=
          mul_le_mul_of_nonneg_left hzR_norm (abs_nonneg ω₀)
      _ < 1 := by rw [mul_inv_lt_iff₀ hR_pos]; dsimp [R]; linarith
  have hnegR_mem : -(R : ℂ) ∈ B.continuousResolventSet :=
    TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hzR_mem hdist_lt
  have hmdiss_V : IsMDissipative (-V₀.generator) :=
    hdiss_V.isMDissipative hR_pos
      (neg_generator_smul_sub_surjective_of_neg_mem_resolventSet V₀ hV hnegR_mem)
  have hdense_neg : Dense (((-V₀.generator).domain : Set Y)) := by
    rw [LinearPMap.neg_domain, V₀.generator_domain]
    exact V₀.dense_domain
  obtain ⟨V_inv, hV_inv⟩ := hmdiss_V.exists_contractionSemigroup_generator_eq hdense_neg
  let U : StronglyContinuousGroup Y :=
    V₀.toGroupOfInverse V_inv.toStronglyContinuousSemigroup
      (StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg hV_inv)
      (StronglyContinuousSemigroup.comp_eq_id_of_generator_eq_neg' hV_inv)
  have hU : U.IsUnitary :=
    StronglyContinuousGroup.isUnitary_toGroupOfInverse V V_inv hV _ _
  exact ⟨U, hU, V₀.toGroupOfInverse_toSemigroup _ _ _⟩

/-- A unitary `C₀`-group `U` on a complex Hilbert space `Y` with a nonzero vector `y₀ ≠ 0` and
countable imaginary generator spectrum admits a nonzero vector `y₁ ≠ 0` and `ω₁ : ℝ` such that
`U t y₁ = exp(i ω₁ t) • y₁` for all `t : ℝ`. -/
private lemma exists_unitary_eigenvector_of_countable_imag_spectrum
    (U : StronglyContinuousGroup Y) (hU : U.IsUnitary) {y₀ : Y} (hy₀ : y₀ ≠ 0)
    (hcount :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉ (U.complexGenerator hU).continuousResolventSet}.Countable) :
    ∃ (ω₁ : ℝ) (y₁ : Y), y₁ ≠ 0 ∧
      ∀ t : ℝ, U t y₁ = Complex.exp ((ω₁ : ℂ) * Complex.I * (t : ℂ)) • y₁ := by
  let B := U.complexGenerator hU
  let H_st := U.stoneGenerator hU
  have hH_sa : IsSelfAdjoint H_st := U.isSelfAdjoint_stoneGenerator hU
  let P := H_st.realSpectralPVM hH_sa
  -- Identify `ℝ ∩ σ(H_st)` inside `{ω | iω ∉ ρ(B)}` so it is countable and closed
  set specR : Set ℝ := Complex.ofReal ⁻¹' H_st.spectrum
  have hspec_compl : H_st.spectrum = H_st.continuousResolventSetᶜ :=
    Set.ext fun z ↦ H_st.mem_spectrum_iff z
  have hspecR_meas : MeasurableSet specR := by
    dsimp only [specR]
    rw [hspec_compl]
    exact (H_st.isOpen_continuousResolventSet.isClosed_compl.preimage
      Complex.continuous_ofReal).measurableSet
  have hspecR_sub : specR ⊆ {ω : ℝ | (ω : ℂ) * Complex.I ∉ B.continuousResolventSet} := by
    intro ω hω hB_mem
    refine (H_st.mem_spectrum_iff (ω : ℂ)).mp hω ?_
    let R_B : Y →L[ℂ] Y := B.resolvent ((ω : ℂ) * Complex.I)
    let R_H : Y →L[ℂ] Y := Complex.I • R_B
    refine LinearPMap.IsResolventAt.mem_continuousResolventSet (R := R_H)
      ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [show H_st.domain = (U.stoneGenerator hU).domain from rfl, U.stoneGenerator_domain hU,
        ← U.complexGenerator_domain hU]
      exact B.domain.smul_mem Complex.I (B.resolvent_mem_domain hB_mem y)
    · have hdom_RB : R_B y ∈ B.domain := B.resolvent_mem_domain hB_mem y
      have hdom_IR : Complex.I • R_B y ∈ B.domain := B.domain.smul_mem Complex.I hdom_RB
      have hsub : (⟨Complex.I • R_B y, hdom_IR⟩ : B.domain) =
          Complex.I • (⟨R_B y, hdom_RB⟩ : B.domain) := rfl
      rw [show H_st ⟨R_H y, _⟩ = U.stoneGenerator hU ⟨R_H y, _⟩ from rfl,
        U.stoneGenerator_apply hU]
      change (ω : ℂ) • (Complex.I • R_B y) - (-Complex.I) • B ⟨Complex.I • R_B y, hdom_IR⟩ = y
      rw [hsub, B.map_smul, smul_smul, smul_smul]
      have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
      rw [hI, one_smul]
      exact B.smul_sub_apply_resolvent hB_mem y
    · have hx_B : (x : Y) ∈ B.domain := by
        rw [show B.domain = (U.complexGenerator hU).domain from rfl, U.complexGenerator_domain hU,
          ← U.stoneGenerator_domain hU]
        exact x.property
      rw [show H_st x = U.stoneGenerator hU x from rfl, U.stoneGenerator_apply hU x]
      change Complex.I • R_B ((ω : ℂ) • (x : Y) - (-Complex.I) • B ⟨(x : Y), hx_B⟩) = (x : Y)
      have hrel : (ω : ℂ) • (x : Y) - (-Complex.I) • B ⟨(x : Y), hx_B⟩ =
          (-Complex.I) • (((ω : ℂ) * Complex.I) • (x : Y) - B ⟨(x : Y), hx_B⟩) := by
        rw [smul_sub, smul_smul]
        have h1 : (-Complex.I) * ((ω : ℂ) * Complex.I) = (ω : ℂ) := by ring_nf; simp
        rw [h1]
      rw [hrel, R_B.map_smul, smul_smul, show Complex.I * (-Complex.I) = (1 : ℂ) by simp, one_smul]
      exact B.resolvent_smul_sub_apply hB_mem ⟨(x : Y), hx_B⟩
  have hspecR_count : specR.Countable := hcount.mono hspecR_sub
  -- `P.diag y₀` vanishes on `specRᶜ` and has nonzero total mass, so it charges some `{ω₁}`
  have hproj_compl : P.proj specRᶜ hspecR_meas.compl = 0 :=
    H_st.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hH_sa hspecR_meas.compl
      disjoint_compl_left
  have hdiag_compl : P.diag y₀ specRᶜ = 0 := by
    have htoReal : (P.diag y₀ specRᶜ).toReal = 0 := by
      rw [← P.norm_sq_proj_apply specRᶜ hspecR_meas.compl y₀, hproj_compl, _root_.zero_apply,
        norm_zero, sq, mul_zero]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
      (measure_ne_top (P.diag y₀) specRᶜ)
  have hdiag_specR_ne : P.diag y₀ specR ≠ 0 := fun h0 ↦ by
    have huniv : P.diag y₀ Set.univ = 0 := by
      rw [← Set.union_compl_self specR]
      exact nonpos_iff_eq_zero.mp
        ((measure_union_le specR specRᶜ).trans_eq (by rw [h0, hdiag_compl, add_zero]))
    rw [P.diag_univ] at huniv
    exact hy₀ (eNorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp huniv))
  have hex_atom : ∃ ω₁ ∈ specR, P.diag y₀ {ω₁} ≠ 0 := by
    by_contra! hall
    refine hdiag_specR_ne ?_
    rw [← Set.biUnion_of_singleton specR, MeasureTheory.measure_biUnion_null_iff hspecR_count]
    exact hall
  obtain ⟨ω₁, -, hω₁_ne⟩ := hex_atom
  let y₁ : Y := P.proj {ω₁} (measurableSet_singleton ω₁) y₀
  have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
    have hsq := P.norm_sq_proj_apply {ω₁} (measurableSet_singleton ω₁) y₀
    rw [show P.proj {ω₁} (measurableSet_singleton ω₁) y₀ = y₁ from rfl, h0, norm_zero, sq,
      mul_zero] at hsq
    exact hω₁_ne ((ENNReal.toReal_eq_zero_iff _).mp hsq.symm |>.resolve_right
      (measure_ne_top (P.diag y₀) {ω₁}))
  refine ⟨ω₁, y₁, hy₁_ne, fun t ↦ ?_⟩
  rw [H_st.apply_eq_integral_expISymbol_of_complexGenerator_eq hH_sa hU
    (U.complexGenerator_eq_I_smul_stoneGenerator hU) t y₁]
  have h_ind : y₁ =
      P.integral (TauCeti.BoundedBorelFunction.indicator {ω₁} (measurableSet_singleton ω₁) 1) y₀ :=
    by rw [P.integral_indicator (measurableSet_singleton ω₁)]
  rw [h_ind, ← mul_apply_eq_comp, ← map_mul]
  have hsym_eq : TauCeti.ProjValMeasure.expISymbol t *
      TauCeti.BoundedBorelFunction.indicator {ω₁} (measurableSet_singleton ω₁) 1 =
      Complex.exp ((ω₁ : ℂ) * Complex.I * (t : ℂ)) •
        TauCeti.BoundedBorelFunction.indicator {ω₁} (measurableSet_singleton ω₁) 1 := by
    ext s
    by_cases hs : s = ω₁
    · subst hs
      simp only [_root_.mul_apply, TauCeti.ProjValMeasure.expISymbol_apply,
        TauCeti.BoundedBorelFunction.indicator_apply, Set.mem_singleton_iff, Set.indicator_of_mem,
        _root_.one_apply, mul_one, _root_.smul_apply, smul_eq_mul]
      congr 1; ring
    · simp [hs]
  rw [hsym_eq, _root_.map_smul, _root_.smul_apply]

end IsometricUnitaryUpgrade

section MainArendtBatty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Countable-spectrum Arendt–Batty–Lyubich–Vũ theorem on complex Hilbert spaces**: if `S` is a
complex-linear contraction semigroup on a complex Hilbert space `H` such that
`{ω : ℝ | iω ∉ ρ(A)}` is countable and `A` has no purely imaginary eigenvalues, then `S` is
strongly stable. -/
theorem isStronglyStable_of_countable_imag_spectrum (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hcount :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet}.Countable)
    (h_no_eig : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      S.toStronglyContinuousSemigroup.complexGenerator hS x =
        ((ω : ℂ) * Complex.I) • (x : H) → (x : H) = 0) :
    S.toStronglyContinuousSemigroup.IsStronglyStable := by
  by_contra hnot
  let q := asympQuotCLM hS
  let V := asympContractionSemigroup hS
  have hV : V.toStronglyContinuousSemigroup.IsComplexLinear :=
    isComplexLinear_asympContractionSemigroup hS
  have hq_dense : DenseRange q := denseRange_asympQuotCLM hS
  obtain ⟨x₀, hx₀_pos⟩ := exists_asympNorm_pos_of_not_isStronglyStable hnot
  have hqx₀ : q x₀ ≠ 0 := fun h0 ↦ by
    have hnorm := norm_asympQuotCLM_apply hS x₀
    change ‖q x₀‖ = asympNorm S x₀ at hnorm
    rw [h0, norm_zero] at hnorm
    exact hx₀_pos.ne hnorm
  have hiso : ∀ (t : ℝ≥0) (y : AsympCompletion hS), ‖V t y‖ = ‖y‖ := fun t y ↦ by
    rw [asympContractionSemigroup_apply, norm_asympOp_apply]
  have hsub_V : {ω : ℝ | (ω : ℂ) * Complex.I ∉
      (V.toStronglyContinuousSemigroup.complexGenerator hV).continuousResolventSet} ⊆
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet} :=
    fun ω hω hmem ↦ hω (mem_resolventSet_asympContractionSemigroup hS hmem)
  have hcount_V : {ω : ℝ | (ω : ℂ) * Complex.I ∉
      (V.toStronglyContinuousSemigroup.complexGenerator hV).continuousResolventSet}.Countable :=
    hcount.mono hsub_V
  obtain ⟨U, hU, hU_semi⟩ :=
    exists_unitary_group_of_isometric_countable_imag_spectrum V hV hiso hcount_V
  have hcount_U :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉ (U.complexGenerator hU).continuousResolventSet}.Countable :=
    by
      have hgen_eq : U.complexGenerator hU =
          V.toStronglyContinuousSemigroup.complexGenerator hV := by
        apply LinearPMap.restrictScalars_injective ℝ
        rw [U.complexGenerator_restrictScalars hU, U.generator_def, hU_semi,
          V.toStronglyContinuousSemigroup.complexGenerator_restrictScalars hV]
      rwa [hgen_eq]
  obtain ⟨ω₁, y₁, hy₁_ne, hUy₁⟩ :=
    exists_unitary_eigenvector_of_countable_imag_spectrum U hU hqx₀ hcount_U
  let x₁ : H := q.adjoint y₁
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
    have horth : ∀ y : AsympCompletion hS, ⟪y₁, y⟫_ℂ = 0 := fun y ↦
      DenseRange.induction_on hq_dense y
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun x ↦ by
          rw [← ContinuousLinearMap.adjoint_inner_left, show q.adjoint y₁ = x₁ from rfl, h0,
            inner_zero_left]
    exact hy₁_ne (inner_self_eq_zero.mp (horth y₁))
  have hadj_x₁ : ∀ t : ℝ≥0,
      (S.toStronglyContinuousSemigroup.complexLinearOperator hS t).adjoint x₁ =
        Complex.exp (-(ω₁ : ℂ) * Complex.I * (t : ℝ)) • x₁ := fun t ↦ by
    have hcomp : (V.toStronglyContinuousSemigroup.complexLinearOperator hV t).comp q =
        q.comp (S.toStronglyContinuousSemigroup.complexLinearOperator hS t) :=
      ContinuousLinearMap.ext fun x ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          V.toStronglyContinuousSemigroup.complexLinearOperator_apply hV,
          S.toStronglyContinuousSemigroup.complexLinearOperator_apply hS,
          V.toStronglyContinuousSemigroup_apply, S.toStronglyContinuousSemigroup_apply,
          asympContractionSemigroup_apply, asympOp_apply_quot]
    have hadj_comp := congrArg (fun L : AsympCompletion hS →L[ℂ] H ↦ L y₁)
      (congrArg ContinuousLinearMap.adjoint hcomp)
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply] at hadj_comp
    have hVadj_y₁ :
        (V.toStronglyContinuousSemigroup.complexLinearOperator hV t).adjoint y₁ =
          U (-(t : ℝ)) y₁ := by
      refine ext_inner_left ℂ fun z ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right,
        V.toStronglyContinuousSemigroup.complexLinearOperator_apply hV,
        ← hU_semi, U.toSemigroup_apply, ← hU.inner_map_map (-(t : ℝ)) (U (t : ℝ) z) y₁,
        U.map_neg_apply_map_apply]
    rw [← hadj_comp, hVadj_y₁, hUy₁ (-(t : ℝ)), q.adjoint.map_smul]
    congr 2; push_cast; ring
  obtain ⟨hx₁_dom, hAx₁⟩ := S.mem_domain_and_complexGenerator_eq_of_adjoint_eq hS hadj_x₁
  exact hx₁_ne (h_no_eig ω₁ ⟨x₁, hx₁_dom⟩ hAx₁)

/-- **Countable-spectrum Arendt–Batty–Lyubich–Vũ equivalence on complex Hilbert spaces**: if
`{ω : ℝ | iω ∉ ρ(A)}` is countable, then `S` is strongly stable if and only if `A` has no purely
imaginary eigenvalues. -/
theorem isStronglyStable_iff_of_countable_imag_spectrum (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hcount :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet}.Countable) :
    S.toStronglyContinuousSemigroup.IsStronglyStable ↔
      ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
        S.toStronglyContinuousSemigroup.complexGenerator hS x =
          ((ω : ℂ) * Complex.I) • (x : H) → (x : H) = 0 :=
  ⟨fun hstab ω x hx ↦ hstab.eq_zero_of_complexGenerator_eq_imag hS ω x hx,
    S.isStronglyStable_of_countable_imag_spectrum hS hcount⟩

/-- **Countable-spectrum Arendt–Batty–Lyubich–Vũ theorem** (`σ(A) ∩ iℝ` formulation): if `S` is a
complex-linear contraction semigroup on a complex Hilbert space `H` such that `σ(A) ∩ iℝ` is
countable and `A` has no purely imaginary eigenvalues, then `S` is strongly stable. -/
theorem isStronglyStable_of_countable_spectrum_inter_imag (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hcount :
      ((S.toStronglyContinuousSemigroup.complexGenerator hS).spectrum ∩
        Set.range fun ω : ℝ ↦ (ω : ℂ) * Complex.I).Countable)
    (h_no_eig : ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
      S.toStronglyContinuousSemigroup.complexGenerator hS x =
        ((ω : ℂ) * Complex.I) • (x : H) → (x : H) = 0) :
    S.toStronglyContinuousSemigroup.IsStronglyStable :=
  S.isStronglyStable_of_countable_imag_spectrum hS
    (((S.toStronglyContinuousSemigroup.complexGenerator hS).countable_spectrum_inter_range_mul_I_iff
      ).mp hcount) h_no_eig

/-- **Countable-spectrum Arendt–Batty–Lyubich–Vũ equivalence** (`σ(A) ∩ iℝ` formulation): if
`σ(A) ∩ iℝ` is countable, then `S` is strongly stable if and only if `A` has no purely imaginary
eigenvalues. -/
theorem isStronglyStable_iff_of_countable_spectrum_inter_imag (S : ContractionSemigroup H)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hcount :
      ((S.toStronglyContinuousSemigroup.complexGenerator hS).spectrum ∩
        Set.range fun ω : ℝ ↦ (ω : ℂ) * Complex.I).Countable) :
    S.toStronglyContinuousSemigroup.IsStronglyStable ↔
      ∀ (ω : ℝ) (x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
        S.toStronglyContinuousSemigroup.complexGenerator hS x =
          ((ω : ℂ) * Complex.I) • (x : H) → (x : H) = 0 :=
  S.isStronglyStable_iff_of_countable_imag_spectrum hS
    (((S.toStronglyContinuousSemigroup.complexGenerator hS).countable_spectrum_inter_range_mul_I_iff
      ).mp hcount)

end MainArendtBatty

/-! ### Section 5: Positive and negative `[Nontrivial]` witnesses on `ℂ` -/

section Witnesses

/-- **Positive witness on `ℂ` (`e^{-t}`)**: there exists a complex-linear contraction semigroup `S`
on `ℂ` acting by `S(t) z = e^{-t} z` whose complex generator `A` has `0 ∈ ρ(A)`, compact resolvent
`R(0, A)`, empty (hence countable) imaginary spectrum, and strong stability. -/
theorem exists_complex_isStronglyStable_witness :
    ∃ (S : ContractionSemigroup ℂ) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      (∀ (t : ℝ≥0) (z : ℂ), S t z = Real.exp (-(t : ℝ)) • z) ∧
      (0 : ℂ) ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet ∧
      IsCompactOperator
        ((S.toStronglyContinuousSemigroup.complexGenerator hS).resolvent 0 : ℂ → ℂ) ∧
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet} = ∅ ∧
      S.toStronglyContinuousSemigroup.IsStronglyStable := by
  let S₀ := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hcontract : ∀ t : ℝ≥0, ‖S₀ t‖ ≤ 1 := fun t ↦ by
    have hb := (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift (lambda := 1)
    have h1 := hb.bound (t : ℝ) t.coe_nonneg
    rw [S₀.realOperator_coe, zero_sub, neg_one_mul, one_mul] at h1
    exact h1.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
  let S : ContractionSemigroup ℂ := ⟨S₀, hcontract⟩
  have hS : S.toStronglyContinuousSemigroup.IsComplexLinear :=
    S₀.isComplexLinear_iff.mpr fun t w z ↦ by
      simp [S₀, mul_left_comm]
  have hexp : S₀.IsUniformlyExponentiallyStable := by
    rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
      StronglyContinuousSemigroup.growthBound_expShift, StronglyContinuousSemigroup.growthBound_id]
    simp
  have hres_re : ∀ z : ℂ, 0 ≤ z.re → z ∈ (S₀.complexGenerator hS).continuousResolventSet :=
    fun z hz ↦ hexp.mem_continuousResolventSet_complexGenerator_of_re_nonneg hS hz
  have h0 : (0 : ℂ) ∈ (S₀.complexGenerator hS).continuousResolventSet := hres_re 0 le_rfl
  have hcomp : IsCompactOperator ((S₀.complexGenerator hS).resolvent 0 : ℂ → ℂ) :=
    (isCompactOperator_id (E := ℂ)).comp_clm ((S₀.complexGenerator hS).resolvent 0)
  have hempty :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉ (S₀.complexGenerator hS).continuousResolventSet} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Classical.not_not]
    exact hres_re ((ω : ℂ) * Complex.I) (by simp)
  refine ⟨S, hS, fun t z ↦ ?_, h0, hcomp, hempty, hexp.isStronglyStable⟩
  change ((StronglyContinuousSemigroup.id ℂ).expShift 1) t z = Real.exp (-(t : ℝ)) • z
  simp

/-- **Sharpness witness on `ℂ` (`e^{i t}`)**: the rotation contraction semigroup
`S(t) z = e^{i t} z` on `ℂ` is complex-linear and has countable imaginary spectrum `{1}`, yet
possesses the nonzero imaginary eigenvector `1 ∈ ℂ` (`A 1 = i`) and is **not** strongly stable,
proving that the no-purely-imaginary-eigenvalue hypothesis in
`isStronglyStable_of_countable_imag_spectrum` cannot be omitted. -/
theorem exists_complex_countable_imag_spectrum_not_isStronglyStable :
    ∃ (S : ContractionSemigroup ℂ) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      (∀ (t : ℝ≥0) (z : ℂ), S t z = Complex.exp (Complex.I * (t : ℂ)) * z) ∧
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet} = {1} ∧
      {ω : ℝ | (ω : ℂ) * Complex.I ∉
        (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet}.Countable ∧
      (∃ x : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        (x : ℂ) ≠ 0 ∧ S.toStronglyContinuousSemigroup.complexGenerator hS x =
          ((1 : ℝ) * Complex.I) • (x : ℂ)) ∧
      ¬ S.toStronglyContinuousSemigroup.IsStronglyStable := by
  have hid_cl : (StronglyContinuousSemigroup.id ℂ).IsComplexLinear :=
    (StronglyContinuousSemigroup.id ℂ).isComplexLinear_iff.mpr fun _ _ _ ↦ by simp
  let S₀ := (StronglyContinuousSemigroup.id ℂ).phaseShift hid_cl (-1)
  have hcontract : ∀ t : ℝ≥0, ‖S₀ t‖ ≤ 1 := fun t ↦ by
    change ‖((StronglyContinuousSemigroup.id ℂ).phaseShift hid_cl (-1)) t‖ ≤ 1
    rw [StronglyContinuousSemigroup.phaseShift_apply]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Complex.norm_exp]
    have hre : (-((-1 : ℝ) * (t : ℝ)) * Complex.I : ℂ).re = 0 := by simp
    rw [hre, Real.exp_zero, one_mul, StronglyContinuousSemigroup.id_apply]
    exact ContinuousLinearMap.norm_id_le
  let S : ContractionSemigroup ℂ := ⟨S₀, hcontract⟩
  have hS : S.toStronglyContinuousSemigroup.IsComplexLinear := hid_cl.phaseShift (-1)
  have hzero_res : (0 : ℂ →ₗ.[ℂ] ℂ).restrictScalars ℝ = (0 : ℂ →ₗ.[ℝ] ℂ) :=
    LinearPMap.ext (by ext; simp) fun _ _ _ ↦ by simp
  have hA_id : (StronglyContinuousSemigroup.id ℂ).complexGenerator hid_cl = 0 :=
    (StronglyContinuousSemigroup.id ℂ).complexGenerator_eq_of_generator_eq_restrictScalars hid_cl
      ((StronglyContinuousSemigroup.id_generator_eq_zero (X := ℂ)).trans hzero_res.symm)
  have hA_eq : S₀.complexGenerator hS = LinearPMap.subScalar (0 : ℂ →ₗ.[ℂ] ℂ) (-Complex.I) := by
    simpa [S₀, hA_id] using
      (StronglyContinuousSemigroup.id ℂ).complexGenerator_phaseShift hid_cl (-1)
  have hres_zero : ∀ w : ℂ, w ∈ (0 : ℂ →ₗ.[ℂ] ℂ).continuousResolventSet ↔ w ≠ 0 := fun w ↦ by
    constructor
    · intro hw h0
      subst h0
      have hbij := LinearPMap.smul_sub_bijective hw
      obtain ⟨x, hx⟩ := hbij.surjective (1 : ℂ)
      simp at hx
    · intro hw
      refine LinearPMap.IsResolventAt.mem_continuousResolventSet
        (R := w⁻¹ • ContinuousLinearMap.id ℂ ℂ)
        ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
      · simp only [LinearPMap.zero_apply, sub_zero, _root_.smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        exact mul_inv_cancel_left₀ hw y
      · simp only [LinearPMap.zero_apply, sub_zero, _root_.smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul]
        exact inv_mul_cancel_left₀ hw (x : ℂ)
  have himag_set :
      {ω : ℝ | (ω : ℂ) * Complex.I ∉ (S₀.complexGenerator hS).continuousResolventSet} = {1} := by
    ext ω
    rw [Set.mem_ofPred_eq, hA_eq, TauCeti.LinearPMap.mem_continuousResolventSet_subScalar_iff,
      hres_zero, Classical.not_not, Set.mem_singleton_iff]
    constructor
    · intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    · rintro rfl
      simp
  have h1_sub : (1 : ℂ) ∈ (LinearPMap.subScalar (0 : ℂ →ₗ.[ℂ] ℂ) (-Complex.I)).domain := by
    rw [LinearPMap.subScalar_domain]; exact Submodule.mem_top
  have h1_dom : (1 : ℂ) ∈ (S₀.complexGenerator hS).domain := by rwa [hA_eq]
  have hA1 : S₀.complexGenerator hS ⟨1, h1_dom⟩ = ((1 : ℝ) * Complex.I) • (1 : ℂ) := by
    rw [LinearPMap.congr_fun hA_eq h1_dom h1_sub, LinearPMap.subScalar_apply]
    simp
  have hnot_stab : ¬ S₀.IsStronglyStable := fun hstab ↦
    one_ne_zero (hstab.eq_zero_of_complexGenerator_eq_imag hS 1 ⟨1, h1_dom⟩ hA1)
  refine ⟨S, hS, fun t z ↦ ?_, himag_set, himag_set ▸ Set.countable_singleton 1,
    ⟨⟨1, h1_dom⟩, one_ne_zero, hA1⟩, hnot_stab⟩
  change ((StronglyContinuousSemigroup.id ℂ).phaseShift hid_cl (-1)) t z =
    Complex.exp (Complex.I * (t : ℂ)) * z
  rw [StronglyContinuousSemigroup.phaseShift_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply, smul_eq_mul]
  congr 2; push_cast; ring

end Witnesses

end ContractionSemigroup

end TauCeti.Semigroups

end
