module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Martingale.MaximalInequality.L2

import PaperLib.Probability.FunctionalLimit.Donsker
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Cylindrical Brownian Families and Hilbert–Schmidt Stochastic Integrals

This module develops cylindrical filtered pre-Brownian families, truncated operator-valued
elementary stochastic integrals against orthonormal Hilbert bases, cross-mode and cross-time
orthogonality, the finite-mode Itô isometry, Hilbert–Schmidt energy bounds, discrete Hilbert
martingales with Doob $L^2$ maximal bounds, $Q^{1/2}$-coloring bounds, and separating witnesses.

## Main declarations

* `ProbabilityTheory.IsCylindricalPreBrownian`,
  `IsCylindricalPreBrownian.isFilteredPreBrownianReal`, `IsCylindricalPreBrownian.comp_injective`:
  cylindrical filtered pre-Brownian families, coordinate projections, and injective restriction.
* `ProbabilityTheory.cylindricalElemIntegral`, `cylindricalElemIntegral_apply`,
  `cylindricalElemIntegral_zero`, `cylindricalElemIntegral_succ`, `cylindricalElemIntegral_empty`:
  truncated cylindrical elementary stochastic integrals in a real inner product space `H`.
* `IsCylindricalPreBrownian.integral_inner_smul_sub_eq_zero_of_ne`,
  `IsCylindricalPreBrownian.integral_inner_smul_sub_eq_zero_of_le`,
  `IsCylindricalPreBrownian.memLp_cylindricalElemIntegral`,
  `IsCylindricalPreBrownian.integral_cylindricalElemIntegral_eq_zero`,
  `IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral`,
  `IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral_le`,
  `ProbabilityTheory.isHilbertSchmidt_of_finite_hilbertBasis`,
  `IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral_univ`: cross-mode and
  cross-time orthogonality, $L^2$ membership, zero mean, Itô isometry, and Hilbert–Schmidt bounds.
* `ProbabilityTheory.sampledFiltration`,
  `IsCylindricalPreBrownian.martingale_cylindricalElemIntegral`,
  `IsCylindricalPreBrownian.integral_sq_partialSups_cylindricalElemIntegral_le`,
  `IsCylindricalPreBrownian.integral_sq_partialSups_cylindricalElemIntegral_hs_le`,
  `ProbabilityTheory.hilbertSchmidtNorm_comp_left_le`,
  `ProbabilityTheory.isHilbertSchmidt_comp_and_hilbertSchmidtNorm_le`: sampled filtrations, the
  `H`-valued martingale property, Doob $L^2$ maximal bounds, and $Q^{1/2}$-coloring ideal bounds.
* `ProbabilityTheory.isCylindricalPreBrownian_const_of_unique`,
  `ProbabilityTheory.not_isCylindricalPreBrownian_const_of_nontrivial`,
  `ProbabilityTheory.exists_isCylindricalPreBrownian_fin_one`,
  `ProbabilityTheory.exists_isCylindricalPreBrownian_fin_two`,
  `ProbabilityTheory.exists_forall_isFilteredPreBrownianReal_and_not_isCylindricalPreBrownian`:
  single-mode lifting, two-mode duplicated separation, and unconditional concrete witnesses.
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Cylindrical filtered pre-Brownian families -/

/-- A family `β : κ → ℝ≥0 → Ω → ℝ` of scalar processes is a **cylindrical filtered pre-Brownian
family** relative to `ℱ` under `P` if every mode `β k` is a scalar pre-Brownian motion adapted to
`ℱ`, for every `s ≤ t` the full increment tuple `ω ↦ (fun k ↦ β k t ω - β k s ω)` is jointly
independent of `ℱ s`, and distinct modes have pairwise independent increments over `[s, t]`. -/
def IsCylindricalPreBrownian {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  (∀ k : κ, IsPreBrownianReal (β k) P) ∧ (∀ k : κ, Adapted ℱ (β k)) ∧
    (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω (k : κ) ↦ β k t ω - β k s ω) inferInstance) (ℱ s) P) ∧
    (∀ ⦃k l : κ⦄, k ≠ l → ∀ ⦃s t : ℝ≥0⦄, s ≤ t → IndepFun (β k t - β k s) (β l t - β l s) P)

section CylindricalPreBrownian

variable {Ω κ κ' : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Definitional expansion of `ProbabilityTheory.IsCylindricalPreBrownian`. -/
theorem isCylindricalPreBrownian_def (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) :
    IsCylindricalPreBrownian ℱ β P =
      ((∀ k : κ, IsPreBrownianReal (β k) P) ∧ (∀ k : κ, Adapted ℱ (β k)) ∧
        (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
          Indep (.comap (fun ω (k : κ) ↦ β k t ω - β k s ω) inferInstance) (ℱ s) P) ∧
        (∀ ⦃k l : κ⦄, k ≠ l → ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
          IndepFun (β k t - β k s) (β l t - β l s) P)) := rfl

/-- Characterization of `ProbabilityTheory.IsCylindricalPreBrownian` via coordinate pre-Brownian
regularity, adaptedness, joint independence from `ℱ s`, and pairwise mode independence. -/
@[simp, grind =]
theorem isCylindricalPreBrownian_iff :
    IsCylindricalPreBrownian ℱ β P ↔
      (∀ k : κ, IsPreBrownianReal (β k) P) ∧ (∀ k : κ, Adapted ℱ (β k)) ∧
        (∀ ⦃s t : ℝ≥0⦄, s ≤ t →
          Indep (.comap (fun ω (k : κ) ↦ β k t ω - β k s ω) inferInstance) (ℱ s) P) ∧
        (∀ ⦃k l : κ⦄, k ≠ l → ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
          IndepFun (β k t - β k s) (β l t - β l s) P) := Iff.rfl

/-- Every coordinate mode `β k` is a scalar pre-Brownian motion under `P`. -/
theorem IsCylindricalPreBrownian.isPreBrownianReal (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) :
    IsPreBrownianReal (β k) P := hβ.1 k

/-- Every coordinate mode `β k` is adapted to `ℱ`. -/
theorem IsCylindricalPreBrownian.adapted (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) :
    Adapted ℱ (β k) := hβ.2.1 k

/-- Every coordinate mode `β k` is strongly adapted to `ℱ`. -/
theorem IsCylindricalPreBrownian.stronglyAdapted (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) :
    StronglyAdapted ℱ (β k) := (hβ.adapted k).stronglyAdapted

/-- For `s ≤ t`, the full increment tuple is independent of `ℱ s` under `P`. -/
theorem IsCylindricalPreBrownian.indep_pi_sub (hβ : IsCylindricalPreBrownian ℱ β P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun ω (k : κ) ↦ β k t ω - β k s ω) inferInstance) (ℱ s) P := hβ.2.2.1 hst

/-- Distinct coordinate modes `k ≠ l` have independent increments over `[s, t]`. -/
theorem IsCylindricalPreBrownian.indepFun_sub_of_ne (hβ : IsCylindricalPreBrownian ℱ β P)
    {k l : κ} (hkl : k ≠ l) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (β k t - β k s) (β l t - β l s) P := hβ.2.2.2 hkl hst

/-- Each individual coordinate increment `β k t - β k s` (`s ≤ t`) is independent of `ℱ s`. -/
theorem IsCylindricalPreBrownian.indep_sub (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ)
    {s t : ℝ≥0} (hst : s ≤ t) : Indep (.comap (β k t - β k s) inferInstance) (ℱ s) P := by
  refine indep_of_indep_of_le_left (hβ.indep_pi_sub hst) ?_
  have heq : β k t - β k s = (fun x : κ → ℝ ↦ x k) ∘ fun ω j ↦ β j t ω - β j s ω := by ext ω; simp
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le

/-- Every coordinate `β k` is a filtered pre-Brownian motion relative to `ℱ` under `P`. -/
theorem IsCylindricalPreBrownian.isFilteredPreBrownianReal
    (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (β k) P :=
  ⟨hβ.isPreBrownianReal k, hβ.adapted k, fun _ _ hst ↦ hβ.indep_sub k hst⟩

/-- Whenever `κ` is nonempty, `P` is a probability measure. -/
theorem IsCylindricalPreBrownian.isProbabilityMeasure [Nonempty κ]
    (hβ : IsCylindricalPreBrownian ℱ β P) : IsProbabilityMeasure P :=
  let ⟨k⟩ := ‹Nonempty κ›; ((hβ.isPreBrownianReal k).hasLaw ∅).isProbabilityMeasure

/-- Restricting along an injective map `f : κ' → κ` preserves `IsCylindricalPreBrownian`. -/
theorem IsCylindricalPreBrownian.comp_injective (hβ : IsCylindricalPreBrownian ℱ β P)
    {f : κ' → κ} (hf : Function.Injective f) :
    IsCylindricalPreBrownian ℱ (fun k' ↦ β (f k')) P := by
  refine ⟨fun k' ↦ hβ.isPreBrownianReal (f k'), fun k' ↦ hβ.adapted (f k'), ?_,
    fun _ _ hne _ _ hst ↦ hβ.indepFun_sub_of_ne (hf.ne hne) hst⟩
  intro s t hst; refine indep_of_indep_of_le_left (hβ.indep_pi_sub hst) ?_
  have heq : (fun ω (k' : κ') ↦ β (f k') t ω - β (f k') s ω) =
      (fun (x : κ → ℝ) (k' : κ') ↦ x (f k')) ∘ fun ω k ↦ β k t ω - β k s ω := rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun k' ↦ measurable_pi_apply (f k')).comap_le

/-- Reindexing modes along `e : κ' ≃ κ` preserves `IsCylindricalPreBrownian`. -/
theorem IsCylindricalPreBrownian.comp_equiv (hβ : IsCylindricalPreBrownian ℱ β P) (e : κ' ≃ κ) :
    IsCylindricalPreBrownian ℱ (fun k' ↦ β (e k')) P := hβ.comp_injective e.injective

/-- Equivalence invariance of `IsCylindricalPreBrownian` along `e : κ' ≃ κ`. -/
theorem isCylindricalPreBrownian_comp_equiv_iff (e : κ' ≃ κ) :
    IsCylindricalPreBrownian ℱ (fun k' ↦ β (e k')) P ↔ IsCylindricalPreBrownian ℱ β P :=
  ⟨fun h ↦ by simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Negating every mode preserves `IsCylindricalPreBrownian`. -/
theorem IsCylindricalPreBrownian.neg (hβ : IsCylindricalPreBrownian ℱ β P) :
    IsCylindricalPreBrownian ℱ (fun k ↦ -β k) P := by
  refine ⟨fun k ↦ (hβ.isPreBrownianReal k).neg, fun k t ↦ (hβ.adapted k t).neg, ?_, ?_⟩
  · intro s t hst; refine indep_of_indep_of_le_left (hβ.indep_pi_sub hst) ?_
    have heq : (fun ω (k : κ) ↦ (-β k) t ω - (-β k) s ω) =
        (fun (x : κ → ℝ) (k : κ) ↦ -x k) ∘ fun ω k ↦ β k t ω - β k s ω := by ext ω k; dsimp; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun k ↦ (measurable_pi_apply k).neg).comap_le
  · intro k l hkl s t hst
    have heq (j : κ) : (-β j) t - (-β j) s = -(β j t - β j s) := by ext ω; dsimp; ring
    rw [heq k, heq l]; exact (hβ.indepFun_sub_of_ne hkl hst).comp measurable_neg measurable_neg

end CylindricalPreBrownian

/-! ### Truncated cylindrical elementary stochastic integrals -/

/-- The **truncated cylindrical elementary stochastic integral** of `Φ : ℕ → Ω → (U →L[ℝ] H)`
against `β : κ → ℝ≥0 → Ω → ℝ` over `F : Finset κ` and grid `τ : ℕ → ℝ≥0` through step `n`. -/
noncomputable def cylindricalElemIntegral {Ω κ U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0)
    (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) (ω : Ω) : H :=
  ∑ i ∈ Finset.range n, ∑ k ∈ F, (β k (τ (i + 1)) ω - β k (τ i) ω) • Φ i ω (e k)

section CylindricalElemIntegral

variable {Ω κ U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0)

/-- Definitional formula for `ProbabilityTheory.cylindricalElemIntegral`. -/
theorem cylindricalElemIntegral_def (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) :
    cylindricalElemIntegral e β τ Φ F n =
      fun ω ↦ ∑ i ∈ Finset.range n, ∑ k ∈ F, (β k (τ (i + 1)) ω - β k (τ i) ω) • Φ i ω (e k) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.cylindricalElemIntegral`. -/
@[simp, grind =]
theorem cylindricalElemIntegral_apply (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) (ω : Ω) :
    cylindricalElemIntegral e β τ Φ F n ω =
      ∑ i ∈ Finset.range n, ∑ k ∈ F, (β k (τ (i + 1)) ω - β k (τ i) ω) • Φ i ω (e k) := rfl

/-- At time horizon `n = 0`, `ProbabilityTheory.cylindricalElemIntegral` vanishes. -/
@[simp]
theorem cylindricalElemIntegral_zero (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) :
    cylindricalElemIntegral e β τ Φ F 0 = 0 := by ext ω; simp

/-- One-step recursion for `cylindricalElemIntegral` at horizon `n + 1`. -/
theorem cylindricalElemIntegral_succ (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) (ω : Ω) :
    cylindricalElemIntegral e β τ Φ F (n + 1) ω = cylindricalElemIntegral e β τ Φ F n ω +
      ∑ k ∈ F, (β k (τ (n + 1)) ω - β k (τ n) ω) • Φ n ω (e k) := by simp [Finset.sum_range_succ]

/-- Over an empty mode set `F = ∅`, `ProbabilityTheory.cylindricalElemIntegral` vanishes. -/
@[simp]
theorem cylindricalElemIntegral_empty (Φ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) :
    cylindricalElemIntegral e β τ Φ ∅ n = 0 := by ext ω; simp

/-- Additivity of `cylindricalElemIntegral` in `Φ`. -/
theorem cylindricalElemIntegral_add (Φ Ψ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) :
    cylindricalElemIntegral e β τ (Φ + Ψ) F n =
      cylindricalElemIntegral e β τ Φ F n + cylindricalElemIntegral e β τ Ψ F n := by
  ext ω; simp [smul_add, Finset.sum_add_distrib]

/-- Negation linearity of `cylindricalElemIntegral` in `Φ`. -/
theorem cylindricalElemIntegral_neg (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) :
    cylindricalElemIntegral e β τ (-Φ) F n = -cylindricalElemIntegral e β τ Φ F n := by
  ext ω; simp [Finset.sum_neg_distrib]

/-- Subtraction linearity of `cylindricalElemIntegral` in `Φ`. -/
theorem cylindricalElemIntegral_sub (Φ Ψ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) :
    cylindricalElemIntegral e β τ (Φ - Ψ) F n =
      cylindricalElemIntegral e β τ Φ F n - cylindricalElemIntegral e β τ Ψ F n := by
  rw [sub_eq_add_neg, cylindricalElemIntegral_add, cylindricalElemIntegral_neg, sub_eq_add_neg]

/-- Real scalar homogeneity of `cylindricalElemIntegral` in `Φ`. -/
theorem cylindricalElemIntegral_smul (c : ℝ) (Φ : ℕ → Ω → (U →L[ℝ] H)) (F : Finset κ) (n : ℕ) :
    cylindricalElemIntegral e β τ (c • Φ) F n = c • cylindricalElemIntegral e β τ Φ F n := by
  ext ω; simp only [cylindricalElemIntegral_apply, Pi.smul_apply, FunLike.coe_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Pointwise congruence of `cylindricalElemIntegral` on `≤ n` and `< n × F`. -/
theorem cylindricalElemIntegral_congr {e : HilbertBasis κ ℝ U} {β : κ → ℝ≥0 → Ω → ℝ}
    {τ τ' : ℕ → ℝ≥0} {Φ Φ' : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ} {n : ℕ} {ω : Ω}
    (hτ : ∀ j ≤ n, τ j = τ' j) (hΦ : ∀ i < n, ∀ k ∈ F, Φ i ω (e k) = Φ' i ω (e k)) :
    cylindricalElemIntegral e β τ Φ F n ω = cylindricalElemIntegral e β τ' Φ' F n ω := by
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [hτ (i + 1) (Nat.succ_le_of_lt hi'), hτ i hi'.le, hΦ i hi' k hk]

end CylindricalElemIntegral

/-! ### Cross-mode orthogonality, finite-mode Itô isometry, and Hilbert–Schmidt bounds -/

section SingleIncrement

variable {Ω κ H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- An `ℱ s`-measurable `L²` vector `ξ` scaled by `β k t - β k s` (`s ≤ t`) lies in `L²`. -/
theorem IsCylindricalPreBrownian.memLp_smul_sub (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ)
    {s t : ℝ≥0} (hst : s ≤ t) {ξ : Ω → H} (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P) :
    MemLp (fun ω ↦ (β k t ω - β k s ω) • ξ ω) 2 P := by
  have hnorm := (hβ.isFilteredPreBrownianReal k).memLp_mul_sub hst hξ.norm hξ₂.norm
  have hmeas : AEStronglyMeasurable (fun ω ↦ (β k t ω - β k s ω) • ξ ω) P :=
    (((hβ.adapted k t).mono (ℱ.le t) le_rfl).sub
      ((hβ.adapted k s).mono (ℱ.le s) le_rfl)).stronglyMeasurable.aestronglyMeasurable.smul
      hξ₂.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hnorm.integrable_sq.congr (.of_forall fun ω ↦ ?_)
  dsimp; rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_comm]

/-- Second-moment identity `E[‖(β k t - β k s) • ξ‖²] = (t - s) E[‖ξ‖²]` for `s ≤ t`. -/
theorem IsCylindricalPreBrownian.integral_norm_sq_smul_sub (hβ : IsCylindricalPreBrownian ℱ β P)
    (k : κ) {s t : ℝ≥0} (hst : s ≤ t) {ξ : Ω → H} (hξ : StronglyMeasurable[ℱ s] ξ) :
    ∫ ω, ‖(β k t ω - β k s ω) • ξ ω‖ ^ 2 ∂P = ((t : ℝ) - s) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P := by
  have hpt (ω : Ω) : ‖(β k t ω - β k s ω) • ξ ω‖ ^ 2 = (‖ξ ω‖ * (β k t ω - β k s ω)) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_comm]
  simp_rw [hpt]; rw [(hβ.isFilteredPreBrownianReal k).integral_sq_mul_sub hst hξ.norm, mul_comm]

/-- Pairwise inner products of Brownian-increment-weighted `L²` vectors are `P`-integrable. -/
theorem IsCylindricalPreBrownian.integrable_inner_smul_sub (hβ : IsCylindricalPreBrownian ℱ β P)
    (k l : κ) {u v s t : ℝ≥0} (huv : u ≤ v) (hst : s ≤ t) {ξ η : Ω → H}
    (hξ : StronglyMeasurable[ℱ u] ξ) (hη : StronglyMeasurable[ℱ s] η)
    (hξ₂ : MemLp ξ 2 P) (hη₂ : MemLp η 2 P) :
    Integrable (fun ω ↦ ⟪(β k v ω - β k u ω) • ξ ω, (β l t ω - β l s ω) • η ω⟫_ℝ) P := by
  have hZk := hβ.memLp_smul_sub k huv hξ hξ₂; have hZl := hβ.memLp_smul_sub l hst hη hη₂
  exact (hZk.norm.integrable_mul hZl.norm).mono'
    (hZk.aestronglyMeasurable.inner hZl.aestronglyMeasurable)
    (.of_forall fun _ ↦ norm_inner_le_norm _ _)

/-- **Cross-mode same-interval orthogonality** for `k ≠ l`, `s ≤ t`, and `ℱ s`-measurable `L²`
vectors `ξ, η : Ω → H`. -/
theorem IsCylindricalPreBrownian.integral_inner_smul_sub_eq_zero_of_ne
    (hβ : IsCylindricalPreBrownian ℱ β P) {k l : κ} (hkl : k ≠ l) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ η : Ω → H} (hξ : StronglyMeasurable[ℱ s] ξ) (hη : StronglyMeasurable[ℱ s] η)
    (hξ₂ : MemLp ξ 2 P) (hη₂ : MemLp η 2 P) :
    ∫ ω, ⟪(β k t ω - β k s ω) • ξ ω, (β l t ω - β l s ω) • η ω⟫_ℝ ∂P = 0 := by
  let Δk : Ω → ℝ := β k t - β k s; let Δl : Ω → ℝ := β l t - β l s
  have hcomap : MeasurableSpace.comap (fun ω ↦ Δk ω * Δl ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (j : κ) ↦ β j t ω - β j s ω) inferInstance := by
    have heq : (fun ω ↦ Δk ω * Δl ω) =
        (fun x : κ → ℝ ↦ x k * x l) ∘ fun ω (j : κ) ↦ β j t ω - β j s ω := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_pi_apply k).mul (measurable_pi_apply l)).comap_le
  have hind : IndepFun (fun ω ↦ Δk ω * Δl ω) (fun ω ↦ ⟪ξ ω, η ω⟫_ℝ) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hβ.indep_pi_sub hst) hcomap) (hξ.inner hη).measurable.comap_le)
  have hΔk_int := ((hβ.isPreBrownianReal k).integrable_eval t).sub
    ((hβ.isPreBrownianReal k).integrable_eval s)
  have hΔl_int := ((hβ.isPreBrownianReal l).integrable_eval t).sub
    ((hβ.isPreBrownianReal l).integrable_eval s)
  have hΔkl_int := (hβ.indepFun_sub_of_ne hkl hst).integrable_mul hΔk_int hΔl_int
  have hinner_int : Integrable (fun ω ↦ ⟪ξ ω, η ω⟫_ℝ) P :=
    (hξ₂.norm.integrable_mul hη₂.norm).mono'
      (hξ₂.aestronglyMeasurable.inner hη₂.aestronglyMeasurable)
      (.of_forall fun ω ↦ norm_inner_le_norm (ξ ω) (η ω))
  have hfact := hind.integral_bilin hΔkl_int hinner_int (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at hfact
  have hΔkl_zero : ∫ ω, Δk ω * Δl ω ∂P = 0 := by
    have hi := (hβ.indepFun_sub_of_ne hkl hst).integral_bilin hΔk_int hΔl_int
      (ContinuousLinearMap.mul ℝ ℝ)
    simp only [ContinuousLinearMap.mul_apply'] at hi
    have hk0 : ∫ ω, Δk ω ∂P = 0 := by
      simpa only [Δk, Pi.sub_apply] using
        ((hβ.isPreBrownianReal k).hasLaw_sub_of_le hst).integral_eq.trans integral_id_gaussianReal
    rw [hi, hk0, zero_mul]
  have hpt (ω : Ω) : ⟪(β k t ω - β k s ω) • ξ ω, (β l t ω - β l s ω) • η ω⟫_ℝ =
      (Δk ω * Δl ω) * ⟪ξ ω, η ω⟫_ℝ := by
    simp only [Δk, Δl, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hpt]; rw [hfact, hΔkl_zero, zero_mul]

/-- **Cross-time orthogonality** over ordered disjoint intervals `u ≤ v ≤ s ≤ t` and arbitrary
modes `k, l : κ`. -/
theorem IsCylindricalPreBrownian.integral_inner_smul_sub_eq_zero_of_le
    (hβ : IsCylindricalPreBrownian ℱ β P) (k l : κ) {u v s t : ℝ≥0}
    (huv : u ≤ v) (hvs : v ≤ s) (hst : s ≤ t) {ξ η : Ω → H}
    (hξ : StronglyMeasurable[ℱ u] ξ) (hη : StronglyMeasurable[ℱ s] η) :
    ∫ ω, ⟪(β k v ω - β k u ω) • ξ ω, (β l t ω - β l s ω) • η ω⟫_ℝ ∂P = 0 := by
  have hΔk : StronglyMeasurable[ℱ s] (fun ω ↦ β k v ω - β k u ω) :=
    ((hβ.stronglyAdapted k).stronglyMeasurable_le hvs).sub
      ((hβ.stronglyAdapted k).stronglyMeasurable_le (huv.trans hvs))
  have hpt (ω : Ω) : ⟪(β k v ω - β k u ω) • ξ ω, (β l t ω - β l s ω) • η ω⟫_ℝ =
      ((β k v ω - β k u ω) * ⟪ξ ω, η ω⟫_ℝ) * (β l t ω - β l s ω) := by
    simp only [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hpt]
  exact (hβ.isFilteredPreBrownianReal l).integral_mul_sub_eq_zero hst
    (hΔk.mul ((hξ.mono (ℱ.mono (huv.trans hvs))).inner hη))

/-- An `ℱ s`-strongly measurable `L²` vector `ξ` scaled by `β k t - β k s` (`s ≤ t`) has zero
Bochner expectation in a complete Hilbert space `H`. -/
theorem IsCylindricalPreBrownian.integral_smul_sub_eq_zero [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → H} (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P) :
    ∫ ω, (β k t ω - β k s ω) • ξ ω ∂P = 0 := by
  have : Nonempty κ := ⟨k⟩; have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hint := (hβ.memLp_smul_sub k hst hξ hξ₂).integrable one_le_two
  let v : H := ∫ ω, (β k t ω - β k s ω) • ξ ω ∂P
  have hv : ⟪v, v⟫_ℝ = 0 := by
    have hcomm : ⟪v, ∫ ω, (β k t ω - β k s ω) • ξ ω ∂P⟫_ℝ =
        ∫ ω, ⟪v, (β k t ω - β k s ω) • ξ ω⟫_ℝ ∂P := ((innerSL ℝ v).integral_comp_comm hint).symm
    change ⟪v, ∫ ω, (β k t ω - β k s ω) • ξ ω ∂P⟫_ℝ = 0; rw [hcomm]
    have hpt (ω : Ω) : ⟪v, (β k t ω - β k s ω) • ξ ω⟫_ℝ = ⟪v, ξ ω⟫_ℝ * (β k t ω - β k s ω) := by
      rw [real_inner_smul_right, mul_comm]
    simp_rw [hpt]
    exact (hβ.isFilteredPreBrownianReal k).integral_mul_sub_eq_zero hst
      (stronglyMeasurable_const.inner hξ)
  exact inner_self_eq_zero.mp hv

/-- On any `ℱ s`-measurable event `A`, `∫ ω in A, (β k t ω - β k s ω) • ξ ω ∂P = 0`. -/
theorem IsCylindricalPreBrownian.setIntegral_smul_sub_eq_zero [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (k : κ) {s t : ℝ≥0} (hst : s ≤ t)
    {ξ : Ω → H} (hξ : StronglyMeasurable[ℱ s] ξ) (hξ₂ : MemLp ξ 2 P)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (β k t ω - β k s ω) • ξ ω ∂P = 0 := by
  rw [← integral_indicator (ℱ.le s A hA)]
  have hind_eq : A.indicator (fun ω ↦ (β k t ω - β k s ω) • ξ ω) =
      fun ω ↦ (β k t ω - β k s ω) • A.indicator ξ ω := by ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [hind_eq]
  exact hβ.integral_smul_sub_eq_zero k hst (hξ.indicator hA)
    (MemLp.indicator (ℱ.le s A hA).nullMeasurableSet hξ₂)

end SingleIncrement

section FiniteModeIsometry

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Square-integrability of cylindrical elementary stochastic integrals.** -/
theorem IsCylindricalPreBrownian.memLp_cylindricalElemIntegral
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    MemLp (cylindricalElemIntegral e β τ Φ F n) 2 P := by
  rw [cylindricalElemIntegral_def]; refine memLp_finsetSum (Finset.range n) fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hstep := hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi'))
    (Nat.le_succ i)
  exact memLp_finsetSum F fun k hk ↦ hβ.memLp_smul_sub k hstep (hΦm i hi' k hk) (hΦ₂ i hi' k hk)

/-- **Zero expectation of cylindrical elementary stochastic integrals.** -/
theorem IsCylindricalPreBrownian.integral_cylindricalElemIntegral_eq_zero [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    ∫ ω, cylindricalElemIntegral e β τ Φ F n ω ∂P = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨k₀, _⟩
  · simp
  have : Nonempty κ := ⟨k₀⟩; have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  simp only [cylindricalElemIntegral_apply]
  have hstep (i : ℕ) (hi : i < n) : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
  have hint (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      Integrable (fun ω ↦ (β k (τ (i + 1)) ω - β k (τ i) ω) • Φ i ω (e k)) P :=
    (hβ.memLp_smul_sub k (hstep i hi) (hΦm i hi k hk) (hΦ₂ i hi k hk)).integrable one_le_two
  rw [integral_finsetSum (Finset.range n) fun i hi ↦
    integrable_finsetSum F fun k hk ↦ hint i (Finset.mem_range.mp hi) k hk]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [integral_finsetSum F fun k hk ↦ hint i hi' k hk]
  exact Finset.sum_eq_zero fun k hk ↦
    hβ.integral_smul_sub_eq_zero k (hstep i hi') (hΦm i hi' k hk) (hΦ₂ i hi' k hk)

/-- **Exact finite-mode cylindrical Itô isometry.** -/
theorem IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    ∫ ω, ‖cylindricalElemIntegral e β τ Φ F n ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) * ∫ ω, (∑ k ∈ F, ‖Φ i ω (e k)‖ ^ 2) ∂P := by
  let Z (p : ℕ × κ) (ω : Ω) : H :=
    (β p.2 (τ (p.1 + 1)) ω - β p.2 (τ p.1) ω) • Φ p.1 ω (e p.2)
  have hstep (i : ℕ) (hi : i < n) : τ i ≤ τ (i + 1) :=
    hτ (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
  have hordered (i j : ℕ) (hij : i < j) (hj : j < n) : τ (i + 1) ≤ τ j :=
    hτ (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hij).trans hj.le))
      (Set.mem_Iic.mpr hj.le) (Nat.succ_le_of_lt hij)
  have hrewrite (ω : Ω) :
      cylindricalElemIntegral e β τ Φ F n ω = ∑ p ∈ Finset.range n ×ˢ F, Z p ω := by
    rw [cylindricalElemIntegral_apply, ← Finset.sum_product']
  simp_rw [hrewrite]
  have hint : ∀ p ∈ Finset.range n ×ˢ F, ∀ q ∈ Finset.range n ×ˢ F,
      Integrable (fun ω ↦ ⟪Z p ω, Z q ω⟫_ℝ) P := fun p hp q hq ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    have hp1' := Finset.mem_range.mp hp1; have hq1' := Finset.mem_range.mp hq1
    exact hβ.integrable_inner_smul_sub p.2 q.2 (hstep p.1 hp1') (hstep q.1 hq1')
      (hΦm p.1 hp1' p.2 hp2) (hΦm q.1 hq1' q.2 hq2) (hΦ₂ p.1 hp1' p.2 hp2) (hΦ₂ q.1 hq1' q.2 hq2)
  have horth : Set.Pairwise (↑(Finset.range n ×ˢ F))
      fun p q ↦ ∫ ω, ⟪Z p ω, Z q ω⟫_ℝ ∂P = 0 := fun p hp q hq hpq ↦ by
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hq) with ⟨hq1, hq2⟩
    have hp1' := Finset.mem_range.mp hp1; have hq1' := Finset.mem_range.mp hq1
    rcases lt_trichotomy p.1 q.1 with hij | hij | hij
    · exact hβ.integral_inner_smul_sub_eq_zero_of_le p.2 q.2
        (hstep p.1 hp1') (hordered p.1 q.1 hij hq1') (hstep q.1 hq1')
        (hΦm p.1 hp1' p.2 hp2) (hΦm q.1 hq1' q.2 hq2)
    · change ∫ ω, ⟪(β p.2 (τ (p.1 + 1)) ω - β p.2 (τ p.1) ω) • Φ p.1 ω (e p.2),
        (β q.2 (τ (q.1 + 1)) ω - β q.2 (τ q.1) ω) • Φ q.1 ω (e q.2)⟫_ℝ ∂P = 0
      rw [← hij]
      exact hβ.integral_inner_smul_sub_eq_zero_of_ne (fun h2 ↦ hpq (Prod.ext hij h2))
        (hstep p.1 hp1') (hΦm p.1 hp1' p.2 hp2) (hij ▸ hΦm q.1 hq1' q.2 hq2)
        (hΦ₂ p.1 hp1' p.2 hp2) (hij ▸ hΦ₂ q.1 hq1' q.2 hq2)
    · simp_rw [real_inner_comm (Z q _)]
      exact hβ.integral_inner_smul_sub_eq_zero_of_le q.2 p.2
        (hstep q.1 hq1') (hordered q.1 p.1 hij hp1') (hstep p.1 hp1')
        (hΦm q.1 hq1' q.2 hq2) (hΦm p.1 hp1' p.2 hp2)
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero hint horth,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hterm : ∑ k ∈ F, ∫ ω, ‖Z (i, k) ω‖ ^ 2 ∂P =
      ((τ (i + 1) : ℝ) - τ i) * ∑ k ∈ F, ∫ ω, ‖Φ i ω (e k)‖ ^ 2 ∂P := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      hβ.integral_norm_sq_smul_sub k (hstep i hi') (hΦm i hi' k hk)
  rw [hterm, integral_finsetSum F fun k hk ↦ (hΦ₂ i hi' k hk).norm.integrable_sq]

end FiniteModeIsometry

section HilbertSchmidtBounds

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Every a.e.-strongly measurable column of a pointwise Hilbert–Schmidt operator with integrable
squared Hilbert–Schmidt norm lies in `L²(Ω, P; H)`. -/
theorem memLp_apply_of_isHilbertSchmidt (e : HilbertBasis κ ℝ U) {Ψ : Ω → (U →L[ℝ] H)}
    {k : κ} (hΨm : AEStronglyMeasurable (fun ω ↦ Ψ ω (e k)) P)
    (hHS : ∀ ω, (Ψ ω).IsHilbertSchmidt)
    (hHS_int : Integrable (fun ω ↦ (Ψ ω).hilbertSchmidtNorm ^ 2) P) :
    MemLp (fun ω ↦ Ψ ω (e k)) 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hΨm]
  refine hHS_int.mono' (hΨm.norm.pow 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← (hHS ω).tsum_norm_sq_apply e]
  exact ((hHS ω).summable_norm_sq_apply e).le_tsum k fun _ _ ↦ sq_nonneg _

/-- **Uniform Hilbert–Schmidt energy upper bound** across all finite mode sets `F : Finset κ`. -/
theorem IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral_le
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} (F : Finset κ)
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hHS : ∀ i < n, ∀ ω, (Φ i ω).IsHilbertSchmidt)
    (hHS_int : ∀ i < n, Integrable (fun ω ↦ (Φ i ω).hilbertSchmidtNorm ^ 2) P) :
    ∫ ω, ‖cylindricalElemIntegral e β τ Φ F n ω‖ ^ 2 ∂P ≤
      ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) * ∫ ω, (Φ i ω).hilbertSchmidtNorm ^ 2 ∂P := by
  have hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P := fun i hi k hk ↦
    memLp_apply_of_isHilbertSchmidt e
      (((hΦm i hi k hk).mono (ℱ.le (τ i))).aestronglyMeasurable) (hHS i hi) (hHS_int i hi)
  rw [hβ.integral_norm_sq_cylindricalElemIntegral e hτ hΦm hΦ₂]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hstep : 0 ≤ (τ (i + 1) : ℝ) - τ i := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
    (hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)))
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_finsetSum F fun k hk ↦ (hΦ₂ i hi' k hk).norm.integrable_sq)
      (hHS_int i hi') fun ω ↦ ?_) hstep
  rw [← (hHS i hi' ω).tsum_norm_sq_apply e]
  exact ((hHS i hi' ω).summable_norm_sq_apply e).sum_le_tsum F fun _ _ ↦ sq_nonneg _

/-- Over `[Finite κ]`, every `T : U →L[ℝ] H` out of a `κ`-basis space `U` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_finite_hilbertBasis [Finite κ] (e : HilbertBasis κ ℝ U)
    (T : U →L[ℝ] H) : T.IsHilbertSchmidt := by
  cases nonempty_fintype κ; rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top

/-- Over `[Fintype κ]`, `∑ k : κ, ‖T (e k)‖ ^ 2 = T.hilbertSchmidtNorm ^ 2`. -/
theorem sum_norm_sq_apply_eq_sq_hilbertSchmidtNorm [Fintype κ] (e : HilbertBasis κ ℝ U)
    (T : U →L[ℝ] H) : (∑ k : κ, ‖T (e k)‖ ^ 2) = T.hilbertSchmidtNorm ^ 2 := by
  have h := (isHilbertSchmidt_of_finite_hilbertBasis e T).tsum_norm_sq_apply e
  rwa [tsum_fintype] at h

/-- **Exact Hilbert–Schmidt Itô isometry on finite mode sets** (`[Fintype κ]`). -/
theorem IsCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral_univ [Fintype κ]
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)}
    (hΦm : ∀ i < n, ∀ k : κ, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i < n, ∀ k : κ, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    ∫ ω, ‖cylindricalElemIntegral e β τ Φ Finset.univ n ω‖ ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) * ∫ ω, (Φ i ω).hilbertSchmidtNorm ^ 2 ∂P := by
  rw [hβ.integral_norm_sq_cylindricalElemIntegral e hτ
    (fun i hi k _ ↦ hΦm i hi k) (fun i hi k _ ↦ hΦ₂ i hi k)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [sum_norm_sq_apply_eq_sq_hilbertSchmidtNorm e]

end HilbertSchmidtBounds

/-! ### Discrete Hilbert martingales, Doob maximal inequalities, and covariance coloring -/

/-- Time-sampled filtration `m ↦ ℱ (τ m)` obtained by pulling `ℱ` back along `Monotone τ`. -/
def sampledFiltration {Ω ι ι' : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ι' mΩ) {τ : ι → ι'} (hτ : Monotone τ) : Filtration ι mΩ :=
  ⟨fun m ↦ ℱ (τ m), fun _ _ hmn ↦ ℱ.mono (hτ hmn), fun m ↦ ℱ.le (τ m)⟩

/-- Evaluation of `ProbabilityTheory.sampledFiltration` at index `m`:
`sampledFiltration ℱ hτ m = ℱ (τ m)`. -/
@[simp, grind =]
theorem sampledFiltration_apply {Ω ι ι' : Type*} [Preorder ι] [Preorder ι']
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ι' mΩ) {τ : ι → ι'} (hτ : Monotone τ) (m : ι) :
    sampledFiltration ℱ hτ m = ℱ (τ m) := rfl

section MartingaleAndDoob

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Along any `Monotone τ`, `m ↦ cylindricalElemIntegral e β τ Φ F m` is strongly adapted to
`sampledFiltration ℱ hτ`. -/
theorem IsCylindricalPreBrownian.stronglyAdapted_cylindricalElemIntegral
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i : ℕ, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k))) :
    StronglyAdapted (sampledFiltration ℱ hτ)
      (fun m ↦ cylindricalElemIntegral e β τ Φ F m) := fun m ↦ by
  dsimp [sampledFiltration]; rw [cylindricalElemIntegral_def]
  refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  refine Finset.stronglyMeasurable_fun_sum F fun k hk ↦ ?_
  have hΔ : StronglyMeasurable[ℱ (τ m)] (fun ω ↦ β k (τ (i + 1)) ω - β k (τ i) ω) :=
    ((hβ.stronglyAdapted k).stronglyMeasurable_le (hτ (Nat.succ_le_of_lt hi'))).sub
      ((hβ.stronglyAdapted k).stronglyMeasurable_le (hτ hi'.le))
  exact hΔ.smul ((hΦm i k hk).mono (ℱ.mono (hτ hi'.le)))

/-- **Discrete Hilbert martingale property.** Under a finite measure `P` and `Monotone τ`,
`m ↦ cylindricalElemIntegral e β τ Φ F m` is an `H`-valued martingale relative to
`sampledFiltration ℱ hτ`. -/
theorem IsCylindricalPreBrownian.martingale_cylindricalElemIntegral
    [IsFiniteMeasure P] [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i : ℕ, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i : ℕ, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    Martingale (fun m ↦ cylindricalElemIntegral e β τ Φ F m) (sampledFiltration ℱ hτ) P := by
  have hadapt := hβ.stronglyAdapted_cylindricalElemIntegral e hτ hΦm
  have hint (m : ℕ) : Integrable (cylindricalElemIntegral e β τ Φ F m) P :=
    (hβ.memLp_cylindricalElemIntegral e (hτ.monotoneOn _)
      (fun i _ k hk ↦ hΦm i k hk) (fun i _ k hk ↦ hΦ₂ i k hk)).integrable one_le_two
  rw [hadapt.martingale_iff_setIntegral_eq hint]
  intro m₁ m₂ hm₁₂ A hA; induction m₂, hm₁₂ using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih]
    have hAm : MeasurableSet[ℱ (τ m)] A := ℱ.mono (hτ hm) A hA
    have hstep_int (k : κ) (hk : k ∈ F) :
        Integrable (fun ω ↦ (β k (τ (m + 1)) ω - β k (τ m) ω) • Φ m ω (e k)) P :=
      (hβ.memLp_smul_sub k (hτ (Nat.le_succ m)) (hΦm m k hk) (hΦ₂ m k hk)).integrable one_le_two
    simp_rw [cylindricalElemIntegral_succ]
    rw [integral_add (hint m).integrableOn
        (integrable_finsetSum F fun k hk ↦ hstep_int k hk).integrableOn,
      integral_finsetSum F fun k hk ↦ (hstep_int k hk).integrableOn]
    have hzero : ∑ k ∈ F, ∫ ω in A, (β k (τ (m + 1)) ω - β k (τ m) ω) • Φ m ω (e k) ∂P = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hβ.setIntegral_smul_sub_eq_zero k (hτ (Nat.le_succ m)) (hΦm m k hk) (hΦ₂ m k hk) hAm
    simp [hzero]

/-- **Finite-mode Doob $L^2$ maximal inequality for cylindrical elementary integrals.** -/
theorem IsCylindricalPreBrownian.integral_sq_partialSups_cylindricalElemIntegral_le
    [IsFiniteMeasure P] [CompleteSpace H]
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} {F : Finset κ}
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P) :
    ∫ ω, (partialSups (fun m ω ↦ ‖cylindricalElemIntegral e β τ Φ F m ω‖) n ω) ^ 2 ∂P ≤
      4 * ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) *
        ∫ ω, (∑ k ∈ F, ‖Φ i ω (e k)‖ ^ 2) ∂P := by
  let τ' (m : ℕ) : ℝ≥0 := τ (min m n)
  let Φ' (i : ℕ) (ω : Ω) : U →L[ℝ] H := if i < n then Φ i ω else 0
  have hτ' : Monotone τ' := fun m₁ m₂ hm ↦
    hτ (Set.mem_Iic.mpr (min_le_right m₁ n)) (Set.mem_Iic.mpr (min_le_right m₂ n))
      (min_le_min_right n hm)
  have hΦ'm (i : ℕ) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Φ' i ω (e k)) := by
    by_cases hi : i < n
    · have hτeq : τ' i = τ i := congrArg τ (min_eq_left hi.le)
      rw [hτeq]; simpa [Φ', hi] using hΦm i hi k hk
    · simp only [Φ', hi, ↓reduceIte, zero_apply]; exact stronglyMeasurable_zero
  have hΦ'₂ (i : ℕ) (k : κ) (hk : k ∈ F) : MemLp (fun ω ↦ Φ' i ω (e k)) 2 P := by
    by_cases hi : i < n
    · simpa [Φ', hi] using hΦ₂ i hi k hk
    · simp [Φ', hi]
  have hmart := hβ.martingale_cylindricalElemIntegral e hτ' hΦ'm hΦ'₂
  have hdoob := hmart.integral_sq_partialSups_norm_le n
    (hβ.memLp_cylindricalElemIntegral e (n := n) (hτ'.monotoneOn _)
      (fun i _ k hk ↦ hΦ'm i k hk) (fun i _ k hk ↦ hΦ'₂ i k hk))
  have heq_le (m : ℕ) (hm : m ≤ n) (ω : Ω) :
      cylindricalElemIntegral e β τ' Φ' F m ω = cylindricalElemIntegral e β τ Φ F m ω :=
    cylindricalElemIntegral_congr (fun j hj ↦ congrArg τ (min_eq_left (hj.trans hm)))
      (fun i hi _ _ ↦ by simp [Φ', hi.trans_le hm])
  have hsup_eq (ω : Ω) :
      partialSups (fun m ω ↦ ‖cylindricalElemIntegral e β τ' Φ' F m ω‖) n ω =
        partialSups (fun m ω ↦ ‖cylindricalElemIntegral e β τ Φ F m ω‖) n ω := by
    rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
    exact Finset.sup'_congr Finset.nonempty_Iic rfl fun m hm ↦
      congrArg norm (heq_le m (Finset.mem_Iic.mp hm) ω)
  simp_rw [hsup_eq, heq_le n le_rfl] at hdoob
  rwa [hβ.integral_norm_sq_cylindricalElemIntegral e hτ hΦm hΦ₂] at hdoob

end MartingaleAndDoob

section HilbertSchmidtDoobAndColoring

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {β : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Hilbert–Schmidt Doob $L^2$ maximal inequality for cylindrical elementary integrals.** -/
theorem IsCylindricalPreBrownian.integral_sq_partialSups_cylindricalElemIntegral_hs_le
    [IsFiniteMeasure P] (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Φ : ℕ → Ω → (U →L[ℝ] H)} (F : Finset κ)
    (hΦm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Φ i ω (e k)))
    (hHS : ∀ i < n, ∀ ω, (Φ i ω).IsHilbertSchmidt)
    (hHS_int : ∀ i < n, Integrable (fun ω ↦ (Φ i ω).hilbertSchmidtNorm ^ 2) P) :
    ∫ ω, (partialSups (fun m ω ↦ ‖cylindricalElemIntegral e β τ Φ F m ω‖) n ω) ^ 2 ∂P ≤
      4 * ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) *
        ∫ ω, (Φ i ω).hilbertSchmidtNorm ^ 2 ∂P := by
  have hΦ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Φ i ω (e k)) 2 P := fun i hi k hk ↦
    memLp_apply_of_isHilbertSchmidt e
      (((hΦm i hi k hk).mono (ℱ.le (τ i))).aestronglyMeasurable) (hHS i hi) (hHS_int i hi)
  refine (hβ.integral_sq_partialSups_cylindricalElemIntegral_le e hτ hΦm hΦ₂).trans ?_
  rw [← hβ.integral_norm_sq_cylindricalElemIntegral e hτ hΦm hΦ₂]
  exact mul_le_mul_of_nonneg_left
    (hβ.integral_norm_sq_cylindricalElemIntegral_le e hτ F hΦm hHS hHS_int) (by norm_num)

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Left operator-ideal inequality for the Hilbert–Schmidt norm.** -/
theorem hilbertSchmidtNorm_comp_left_le {T : U →L[ℝ] V} (hT : T.IsHilbertSchmidt)
    (L : V →L[ℝ] H) : (L.comp T).hilbertSchmidtNorm ≤ ‖L‖ * T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  have hle := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le L T
    (ContinuousLinearMap.id ℝ U) b (hT.hilbertSchmidtEnergy_ne_top b)
  rw [ContinuousLinearMap.comp_id] at hle
  exact hle.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg L) T.hilbertSchmidtNorm_nonneg) ContinuousLinearMap.norm_id_le)

omit [CompleteSpace H] in
/-- **Covariance square-root coloring ideal bound.** For any Hilbert–Schmidt operator
`Q_sqrt : U →L[ℝ] U` and bounded operator `L : U →L[ℝ] H`, `L.comp Q_sqrt` is Hilbert–Schmidt and
satisfies `(L.comp Q_sqrt).hilbertSchmidtNorm ≤ ‖L‖ * Q_sqrt.hilbertSchmidtNorm`. -/
theorem isHilbertSchmidt_comp_and_hilbertSchmidtNorm_le {Q_sqrt : U →L[ℝ] U}
    (hQ : Q_sqrt.IsHilbertSchmidt) (L : U →L[ℝ] H) :
    (L.comp Q_sqrt).IsHilbertSchmidt ∧
      (L.comp Q_sqrt).hilbertSchmidtNorm ≤ ‖L‖ * Q_sqrt.hilbertSchmidtNorm :=
  ⟨hQ.comp_left L, hilbertSchmidtNorm_comp_left_le hQ L⟩

/-- **Doob $L^2$ maximal bound for $Q^{1/2}$-colored bounded operator coefficients.** -/
theorem IsCylindricalPreBrownian.integral_sq_partialSups_cylindricalElemIntegral_comp_le
    [IsFiniteMeasure P] (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {Q_sqrt : U →L[ℝ] U} (hQ : Q_sqrt.IsHilbertSchmidt)
    {τ : ℕ → ℝ≥0} {n : ℕ} (hτ : MonotoneOn τ (Set.Iic n)) {Ψ : ℕ → Ω → (U →L[ℝ] H)} (F : Finset κ)
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (Q_sqrt (e k))))
    (hΨInt : ∀ i < n, Integrable (fun ω ↦ ‖Ψ i ω‖ ^ 2) P) :
    ∫ ω, (partialSups (fun m ω ↦ ‖cylindricalElemIntegral e β τ
          (fun i ω ↦ (Ψ i ω).comp Q_sqrt) F m ω‖) n ω) ^ 2 ∂P ≤
      4 * Q_sqrt.hilbertSchmidtNorm ^ 2 *
        ∑ i ∈ Finset.range n, ((τ (i + 1) : ℝ) - τ i) * ∫ ω, ‖Ψ i ω‖ ^ 2 ∂P := by
  have hF_le : ∑ k ∈ F, ‖Q_sqrt (e k)‖ ^ 2 ≤ Q_sqrt.hilbertSchmidtNorm ^ 2 := by
    rw [← hQ.tsum_norm_sq_apply e]
    exact (hQ.summable_norm_sq_apply e).sum_le_tsum F fun _ _ ↦ sq_nonneg _
  have hΦ₂ (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      MemLp (fun ω ↦ ((Ψ i ω).comp Q_sqrt) (e k)) 2 P := by
    have hm : AEStronglyMeasurable (fun ω ↦ ((Ψ i ω).comp Q_sqrt) (e k)) P :=
      ((hΨm i hi k hk).mono (ℱ.le (τ i))).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ((hΨInt i hi).mul_const (‖Q_sqrt (e k)‖ ^ 2)).mono' (hm.norm.pow 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ContinuousLinearMap.comp_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Ψ i ω).le_opNorm (Q_sqrt (e k))) 2
  refine (hβ.integral_sq_partialSups_cylindricalElemIntegral_le e hτ hΨm hΦ₂).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hstep : 0 ≤ (τ (i + 1) : ℝ) - τ i := sub_nonneg.mpr (NNReal.coe_le_coe.mpr
    (hτ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)))
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ hstep; rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum F fun k hk ↦ (hΦ₂ i hi' k hk).norm.integrable_sq)
    ((hΨInt i hi').const_mul _) fun ω ↦ ?_
  calc ∑ k ∈ F, ‖((Ψ i ω).comp Q_sqrt) (e k)‖ ^ 2
      ≤ ∑ k ∈ F, ‖Ψ i ω‖ ^ 2 * ‖Q_sqrt (e k)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [ContinuousLinearMap.comp_apply, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((Ψ i ω).le_opNorm (Q_sqrt (e k))) 2
    _ = (∑ k ∈ F, ‖Q_sqrt (e k)‖ ^ 2) * ‖Ψ i ω‖ ^ 2 := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ Q_sqrt.hilbertSchmidtNorm ^ 2 * ‖Ψ i ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hF_le (sq_nonneg _)

end HilbertSchmidtDoobAndColoring

/-! ### Separating single-mode, two-mode product, and two-mode duplicated witnesses -/

section SeparatingWitnesses

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- On `[Unique κ]`, repeating any filtered pre-Brownian motion `W` produces a cylindrical
filtered pre-Brownian family. -/
theorem isCylindricalPreBrownian_const_of_unique [Unique κ]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    IsCylindricalPreBrownian ℱ (fun _ : κ ↦ W) P := by
  refine ⟨fun _ ↦ hW.toIsPreBrownianReal, fun _ ↦ hW.adapted, ?_,
    fun k l hkl ↦ absurd (Subsingleton.elim k l) hkl⟩
  intro s t hst; refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
  have heq : (fun ω (_ : κ) ↦ W t ω - W s ω) = (fun (x : ℝ) (_ : κ) ↦ x) ∘ (W t - W s) := rfl
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le

/-- On `[Unique κ]`, `IsCylindricalPreBrownian ℱ β P` is equivalent to `β default` being a
filtered pre-Brownian motion relative to `ℱ` under `P`. -/
theorem isCylindricalPreBrownian_iff_isFilteredPreBrownianReal [Unique κ] {β : κ → ℝ≥0 → Ω → ℝ} :
    IsCylindricalPreBrownian ℱ β P ↔
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ (β default) P := by
  refine ⟨fun hβ ↦ hβ.isFilteredPreBrownianReal default, fun hW ↦ ?_⟩
  have heq : β = fun _ : κ ↦ β default := funext fun k ↦ by rw [Unique.eq_default k]
  exact heq ▸ isCylindricalPreBrownian_const_of_unique hW

/-- Single-mode (`Fin 1`) cylindrical lift of any filtered pre-Brownian motion `W`. -/
theorem isCylindricalPreBrownian_fin_one
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    IsCylindricalPreBrownian ℱ (fun _ : Fin 1 ↦ W) P := isCylindricalPreBrownian_const_of_unique hW

/-- **Duplicated-mode obstruction on `[Nontrivial κ]`.** Duplicating `W` across any nontrivial
mode index type `κ` fails `IsCylindricalPreBrownian` because `Var(W 1 - W 0) = 1 ≠ 0`. -/
theorem not_isCylindricalPreBrownian_const_of_nontrivial [Nontrivial κ]
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    ¬ IsCylindricalPreBrownian ℱ (fun _ : κ ↦ W) P := by
  intro hβ; obtain ⟨k, l, hkl⟩ := exists_pair_ne κ
  have : IsProbabilityMeasure P := (hW.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  have hind := hβ.indepFun_sub_of_ne hkl (zero_le (a := (1 : ℝ≥0)))
  have hlaw : HasLaw (W 1 - W 0) (gaussianReal 0 1) P := by
    simpa using hW.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le (a := (1 : ℝ≥0)))
  have hmem := hlaw.memLp (memLp_id_gaussianReal 2)
  have hcov0 : cov[W 1 - W 0, W 1 - W 0; P] = 0 := hind.covariance_eq_zero hmem hmem
  have hcov1 : cov[W 1 - W 0, W 1 - W 0; P] = 1 := by
    rw [covariance_self hlaw.aemeasurable, hlaw.variance_eq, variance_id_gaussianReal]; norm_num
  exact one_ne_zero (hcov1.symm.trans hcov0)

/-- **Two-mode separating criterion (`Fin 2`).** For any filtered pre-Brownian motion `W`,
`fun _ : Fin 2 ↦ W` makes every coordinate a filtered pre-Brownian motion yet fails
`IsCylindricalPreBrownian`. -/
theorem isFilteredPreBrownianReal_and_not_isCylindricalPreBrownian_fin_two
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    (∀ k : Fin 2, TauCeti.Probability.IsFilteredPreBrownianReal ℱ ((fun _ : Fin 2 ↦ W) k) P) ∧
      ¬ IsCylindricalPreBrownian ℱ (fun _ : Fin 2 ↦ W) P :=
  ⟨fun _ ↦ hW, not_isCylindricalPreBrownian_const_of_nontrivial hW⟩

private lemma indep_sup_comap_prod {Ω₁ Ω₂ : Type*}
    {mA₁ mB₁ : MeasurableSpace Ω₁} {mA₂ mB₂ : MeasurableSpace Ω₂}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hA₁ : mA₁ ≤ mΩ₁) (hB₁ : mB₁ ≤ mΩ₁) (hA₂ : mA₂ ≤ mΩ₂) (hB₂ : mB₂ ≤ mΩ₂)
    (h₁ : Indep mA₁ mB₁ P₁) (h₂ : Indep mA₂ mB₂ P₂) :
    Indep (mA₁.comap Prod.fst ⊔ mA₂.comap Prod.snd)
      (mB₁.comap Prod.fst ⊔ mB₂.comap Prod.snd) (P₁.prod P₂) := by
  have hf := (@measurable_fst Ω₁ Ω₂ mΩ₁ mΩ₂).comap_le
  have hs := (@measurable_snd Ω₁ Ω₂ mΩ₁ mΩ₂).comap_le
  refine IndepSets.indep
    (sup_le ((MeasurableSpace.comap_mono (g := Prod.fst) hA₁).trans hf)
      ((MeasurableSpace.comap_mono (g := Prod.snd) hA₂).trans hs))
    (sup_le ((MeasurableSpace.comap_mono (g := Prod.fst) hB₁).trans hf)
      ((MeasurableSpace.comap_mono (g := Prod.snd) hB₂).trans hs))
    (MeasurableSpace.isPiSystem_inter_measurableSet _ _)
    (MeasurableSpace.isPiSystem_inter_measurableSet _ _)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨_, _, ⟨A₁, hA₁m, rfl⟩, ⟨A₂, hA₂m, rfl⟩, rfl⟩
    ⟨_, _, ⟨B₁, hB₁m, rfl⟩, ⟨B₂, hB₂m, rfl⟩, rfl⟩
  have hrect (S₁ : Set Ω₁) (S₂ : Set Ω₂) : Prod.fst ⁻¹' S₁ ∩ Prod.snd ⁻¹' S₂ = S₁ ×ˢ S₂ := rfl
  rw [hrect, hrect, Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).1 h₁ A₁ B₁ hA₁m hB₁m, (Indep_iff _ _ _).1 h₂ A₂ B₂ hA₂m hB₂m]; ring

private def prodFiltration {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    (ℱ₁ : Filtration ℝ≥0 mΩ₁) (ℱ₂ : Filtration ℝ≥0 mΩ₂) :
    Filtration ℝ≥0 (Prod.instMeasurableSpace (α := Ω₁) (β := Ω₂)) where
  seq t := (ℱ₁ t).comap Prod.fst ⊔ (ℱ₂ t).comap Prod.snd
  mono' _ _ hst := sup_le
    ((MeasurableSpace.comap_mono (g := Prod.fst) (ℱ₁.mono hst)).trans le_sup_left)
    ((MeasurableSpace.comap_mono (g := Prod.snd) (ℱ₂.mono hst)).trans le_sup_right)
  le' t := sup_le
    ((MeasurableSpace.comap_mono (g := Prod.fst) (ℱ₁.le t)).trans
      (@measurable_fst Ω₁ Ω₂ mΩ₁ mΩ₂).comap_le)
    ((MeasurableSpace.comap_mono (g := Prod.snd) (ℱ₂.le t)).trans
      (@measurable_snd Ω₁ Ω₂ mΩ₁ mΩ₂).comap_le)

private def prodProcessFinTwo {Ω₁ Ω₂ : Type*}
    (W₁ : ℝ≥0 → Ω₁ → ℝ) (W₂ : ℝ≥0 → Ω₂ → ℝ) (k : Fin 2) (t : ℝ≥0) (p : Ω₁ × Ω₂) : ℝ :=
  if k = 0 then W₁ t p.1 else W₂ t p.2

private lemma isCylindricalPreBrownian_prodProcessFinTwo {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    (hW₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱ₁ W₁ P₁)
    (hW₂ : TauCeti.Probability.IsFilteredPreBrownianReal ℱ₂ W₂ P₂) :
    IsCylindricalPreBrownian (prodFiltration ℱ₁ ℱ₂) (prodProcessFinTwo W₁ W₂) (P₁.prod P₂) := by
  have : IsProbabilityMeasure P₁ := (hW₁.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := (hW₂.toIsPreBrownianReal.hasLaw ∅).isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ⟨fun I ↦ (hW₁.toIsPreBrownianReal.hasLaw I).comp measurePreserving_fst.hasLaw⟩
    · exact ⟨fun I ↦ (hW₂.toIsPreBrownianReal.hasLaw I).comp measurePreserving_snd.hasLaw⟩
  · intro k t; fin_cases k
    · exact ((hW₁.adapted t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
    · exact ((hW₂.adapted t).comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl
  · intro s t hst
    have hcomap_le :
        MeasurableSpace.comap (fun (p : Ω₁ × Ω₂) (k : Fin 2) ↦
            prodProcessFinTwo W₁ W₂ k t p - prodProcessFinTwo W₁ W₂ k s p) inferInstance ≤
          (MeasurableSpace.comap (W₁ t - W₁ s) inferInstance).comap Prod.fst ⊔
            (MeasurableSpace.comap (W₂ t - W₂ s) inferInstance).comap Prod.snd := by
      let φ : ℝ × ℝ → (Fin 2 → ℝ) := fun q k ↦ if k = 0 then q.1 else q.2
      have hφ : Measurable φ := Measurable.of_eval fun k ↦ by
        fin_cases k
        · exact measurable_fst
        · exact measurable_snd
      have heq : (fun (p : Ω₁ × Ω₂) (k : Fin 2) ↦
            prodProcessFinTwo W₁ W₂ k t p - prodProcessFinTwo W₁ W₂ k s p) =
          φ ∘ fun p : Ω₁ × Ω₂ ↦ ((W₁ t - W₁ s) p.1, (W₂ t - W₂ s) p.2) := by
        ext p k; fin_cases k <;> rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      refine (MeasurableSpace.comap_mono hφ.comap_le).trans ?_
      have hprod_ms : Prod.instMeasurableSpace (α := ℝ) (β := ℝ) =
          MeasurableSpace.comap Prod.fst inferInstance ⊔
            MeasurableSpace.comap Prod.snd inferInstance := rfl
      change MeasurableSpace.comap (fun p : Ω₁ × Ω₂ ↦ ((W₁ t - W₁ s) p.1, (W₂ t - W₂ s) p.2))
          (Prod.instMeasurableSpace (α := ℝ) (β := ℝ)) ≤ _
      rw [hprod_ms, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
        MeasurableSpace.comap_comp]
      have h1 : (Prod.fst ∘ fun p : Ω₁ × Ω₂ ↦ ((W₁ t - W₁ s) p.1, (W₂ t - W₂ s) p.2)) =
          (W₁ t - W₁ s) ∘ Prod.fst := rfl
      have h2 : (Prod.snd ∘ fun p : Ω₁ × Ω₂ ↦ ((W₁ t - W₁ s) p.1, (W₂ t - W₂ s) p.2)) =
          (W₂ t - W₂ s) ∘ Prod.snd := rfl
      rw [h1, h2, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp]
    refine indep_of_indep_of_le_left ?_ hcomap_le
    exact indep_sup_comap_prod
      (((hW₁.adapted t).mono (ℱ₁.le t) le_rfl).sub
        ((hW₁.adapted s).mono (ℱ₁.le s) le_rfl)).comap_le (ℱ₁.le s)
      (((hW₂.adapted t).mono (ℱ₂.le t) le_rfl).sub
        ((hW₂.adapted s).mono (ℱ₂.le s) le_rfl)).comap_le (ℱ₂.le s)
      (hW₁.indep_sub hst) (hW₂.indep_sub hst)
  · intro k l hkl s t hst
    have hm₁ := ((hW₁.adapted t).mono (ℱ₁.le t) le_rfl).sub ((hW₁.adapted s).mono (ℱ₁.le s) le_rfl)
    have hm₂ := ((hW₂.adapted t).mono (ℱ₂.le t) le_rfl).sub ((hW₂.adapted s).mono (ℱ₂.le s) le_rfl)
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact indepFun_prod hm₁ hm₂
    · exact (indepFun_prod hm₁ hm₂).symm
    · exact absurd rfl hkl

private noncomputable def gluedNatFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

private lemma isFilteredPreBrownianReal_gluedWienerProcess :
    TauCeti.Probability.IsFilteredPreBrownianReal
      gluedNatFiltration gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- **Unconditional single-mode (`Fin 1`) positive witness.** -/
theorem exists_isCylindricalPreBrownian_fin_one :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Fin 1 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsCylindricalPreBrownian Ω (Fin 1) mΩ ℱ β P :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, gluedNatFiltration,
    fun _ ↦ gluedWienerProcess, inferInstance, inferInstance,
    isCylindricalPreBrownian_fin_one isFilteredPreBrownianReal_gluedWienerProcess⟩

/-- **Unconditional two-mode (`Fin 2`) positive witness.** -/
theorem exists_isCylindricalPreBrownian_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        @IsCylindricalPreBrownian Ω (Fin 2) mΩ ℱ β P :=
  ⟨(ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)), inferInstance,
    stdWienerInfinitePi.prod stdWienerInfinitePi,
    prodFiltration gluedNatFiltration gluedNatFiltration,
    prodProcessFinTwo gluedWienerProcess gluedWienerProcess, inferInstance, inferInstance,
    isCylindricalPreBrownian_prodProcessFinTwo
      isFilteredPreBrownianReal_gluedWienerProcess isFilteredPreBrownianReal_gluedWienerProcess⟩

/-- **Unconditional two-mode (`Fin 2`) separating negative witness.** -/
theorem exists_forall_isFilteredPreBrownianReal_and_not_isCylindricalPreBrownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧
        (∀ k : Fin 2, @TauCeti.Probability.IsFilteredPreBrownianReal Ω mΩ ℱ (β k) P) ∧
        ¬ @IsCylindricalPreBrownian Ω (Fin 2) mΩ ℱ β P :=
  ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, gluedNatFiltration,
    fun _ ↦ gluedWienerProcess, inferInstance, inferInstance,
    isFilteredPreBrownianReal_and_not_isCylindricalPreBrownian_fin_two
      isFilteredPreBrownianReal_gluedWienerProcess⟩

end SeparatingWitnesses

end ProbabilityTheory
