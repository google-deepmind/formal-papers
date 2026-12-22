module

public import PaperLib.Geometry.Euclidean.ReifenbergFlat.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Piecewise Hölder Spaces, Stratified $C^{1,\gamma}$ Partitions, and Elliptic Systems

This module develops the foundational analytic and geometric carriers for divergence-form
elliptic systems with piecewise Hölder coefficients on domains partitioned by stratified
$C^{1,\gamma}$ interfaces:

1. **Guarded supremum, Hölder, and $C^{1,\gamma'}$ norms on subsets**:
   `EllipticPDE.supNormOn`, `EllipticPDE.holderQuotientSet`, `EllipticPDE.holderSeminormOn`,
   `EllipticPDE.IsHolderBoundedOn`, `EllipticPDE.cHolderNormOn`, `EllipticPDE.IsC1HolderOn`,
   and `EllipticPDE.c1HolderNormOn`, together with subset monotonicity and unconditional
   exponent monotonicity `cHolderNormOn γ' f s ≤ 3 * cHolderNormOn μ f s` for `0 ≤ γ' ≤ μ` on
   arbitrary (possibly unbounded) metric subsets.
2. **Interior margin subdomains**: `EllipticPDE.interiorSubdomain`, openness for `0 ≤ ε`,
   and exact equivalence with `{x ∈ U | ε < Metric.infDist x (frontier U)}` whenever
   `frontier U` is nonempty while avoiding totalized zero-distance artifacts on `U = univ`.
3. **Locally stratified $C^{1,\gamma}$ partitions**: `EllipticPDE.IsLocallyStratifiedC1Gamma`,
   parameter monotonicity, single-phase and two-phase hyperplane-split witnesses, and the
   topological non-crossing theorem showing that disjointness of strata prevents slab boundary
   inversions inside every coordinate ball.
4. **Legendre vs. rank-one Legendre–Hadamard ellipticity and weak divergence systems**:
   `EllipticPDE.IsStronglyLegendreElliptic`, `EllipticPDE.IsRankOneLegendreHadamard`,
   their implication for general `N` and equivalence in the scalar case `N = 1`, the canonical
   identity tensor `EllipticPDE.identityEllipticTensor`, and the guarded weak system formulation
   `EllipticPDE.IsWeakDivergenceSystemSolution` on `TauCeti.W1p`.

## Main declarations

* `EllipticPDE.supNormOn`, `EllipticPDE.holderQuotientSet`, `EllipticPDE.holderSeminormOn`,
  `EllipticPDE.IsHolderBoundedOn`, `EllipticPDE.cHolderNormOn`
* `EllipticPDE.IsHolderBoundedOn.mono_exponent`,
  `EllipticPDE.IsHolderBoundedOn.cHolderNormOn_mono_exponent`
* `EllipticPDE.IsC1HolderOn`, `EllipticPDE.c1HolderNormOn`
* `EllipticPDE.interiorSubdomain`, `EllipticPDE.isOpen_interiorSubdomain`,
  `EllipticPDE.mem_interiorSubdomain_iff_lt_infDist_frontier`
* `EllipticPDE.IsLocallyStratifiedC1Gamma`,
  `EllipticPDE.isLocallyStratifiedC1Gamma_single`,
  `EllipticPDE.hyperplaneSplitPiece`,
  `EllipticPDE.isLocallyStratifiedC1Gamma_hyperplaneSplitPiece`,
  `EllipticPDE.IsLocallyStratifiedC1Gamma.no_slab_inversion_in_ball`
* `EllipticPDE.IsStronglyLegendreElliptic`, `EllipticPDE.IsRankOneLegendreHadamard`,
  `EllipticPDE.IsStronglyLegendreElliptic.toRankOneLegendreHadamard`,
  `EllipticPDE.isStronglyLegendreElliptic_iff_rankOne_of_scalar`,
  `EllipticPDE.identityEllipticTensor`,
  `EllipticPDE.isStronglyLegendreElliptic_identityEllipticTensor`,
  `EllipticPDE.IsWeakDivergenceSystemSolution`

## References

* Youchan Kim, Pilsoo Shin, *A geometric result for composite materials with
  $C^{1,\gamma}$-boundaries*, arXiv:2206.08291 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Distributions InnerProductSpace

namespace EllipticPDE

/-! ### 1. Guarded Supremum, Hölder, and $C^{1,\gamma'}$ Norms on Subsets -/

section SupNorm

variable {X E : Type*} [SeminormedAddCommGroup E]

/-- Pointwise supremum norm `sup_{x ∈ s} ‖f x‖` of `f : X → E` on `s ⊆ X` (`0` when `s = ∅`). -/
def supNormOn (f : X → E) (s : Set X) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' s)

/-- Unfolding identity for `supNormOn`. -/
theorem supNormOn_def (f : X → E) (s : Set X) :
    supNormOn f s = sSup ((fun x ↦ ‖f x‖) '' s) := by
  rfl

@[simp, grind =]
theorem supNormOn_empty (f : X → E) : supNormOn f (∅ : Set X) = 0 := by
  simp [supNormOn_def]

/-- Nonnegativity `0 ≤ supNormOn f s` for every function `f` and subset `s`. -/
theorem supNormOn_nonneg (f : X → E) (s : Set X) : 0 ≤ supNormOn f s := by
  rw [supNormOn_def]
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg (f x)

@[simp, grind =]
theorem supNormOn_zero (s : Set X) : supNormOn (0 : X → E) s = 0 := by
  rw [supNormOn_def]
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have himg : ((fun x : X ↦ ‖(0 : X → E) x‖) '' s) = {(0 : ℝ)} := by
      ext y
      constructor
      · rintro ⟨_, _, rfl⟩
        simp
      · rintro rfl
        exact ⟨x₀, hx₀, by simp⟩
    rw [himg, csSup_singleton]

/-- Upper bound criterion `supNormOn f s ≤ M` when `0 ≤ M` and `‖f x‖ ≤ M` on `s`. -/
theorem supNormOn_le_of_forall_le {f : X → E} {s : Set X} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ M) :
    supNormOn f s ≤ M := by
  rw [supNormOn_def]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · refine csSup_le (hs.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx

/-- Pointwise evaluation bound `‖f x‖ ≤ supNormOn f s` when `f` is bounded on `s`. -/
theorem norm_le_supNormOn {f : X → E} {s : Set X} {M : ℝ} (hf : ∀ y ∈ s, ‖f y‖ ≤ M)
    {x : X} (hx : x ∈ s) :
    ‖f x‖ ≤ supNormOn f s := by
  rw [supNormOn_def]
  refine le_csSup ⟨M, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hf y hy

end SupNorm

section HolderSpaces

variable {X E : Type*} [MetricSpace X] [SeminormedAddCommGroup E]

/-- Set of `μ`-Hölder difference quotients `‖f x - f y‖ / dist x y ^ μ` over distinct `x, y ∈ s`. -/
def holderQuotientSet (μ : ℝ) (f : X → E) (s : Set X) : Set ℝ :=
  {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = ‖f x - f y‖ / dist x y ^ μ}

/-- Unfolding identity for `holderQuotientSet`. -/
theorem holderQuotientSet_def (μ : ℝ) (f : X → E) (s : Set X) :
    holderQuotientSet μ f s =
      {q : ℝ | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = ‖f x - f y‖ / dist x y ^ μ} := by
  rfl

@[simp, grind =]
theorem mem_holderQuotientSet {μ : ℝ} {f : X → E} {s : Set X} {q : ℝ} :
    q ∈ holderQuotientSet μ f s ↔
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ q = ‖f x - f y‖ / dist x y ^ μ :=
  Iff.rfl

@[simp, grind =]
theorem holderQuotientSet_empty (μ : ℝ) (f : X → E) :
    holderQuotientSet μ f (∅ : Set X) = ∅ := by
  ext q
  simp

/-- Subset `μ`-Hölder seminorm `[f]_{C^μ(s)} = sup_{x, y ∈ s, x ≠ y} ‖f x - f y‖ / dist x y ^ μ`. -/
def holderSeminormOn (μ : ℝ) (f : X → E) (s : Set X) : ℝ :=
  sSup (holderQuotientSet μ f s)

/-- Unfolding identity for `holderSeminormOn`. -/
theorem holderSeminormOn_def (μ : ℝ) (f : X → E) (s : Set X) :
    holderSeminormOn μ f s = sSup (holderQuotientSet μ f s) := by
  rfl

@[simp, grind =]
theorem holderSeminormOn_empty (μ : ℝ) (f : X → E) :
    holderSeminormOn μ f (∅ : Set X) = 0 := by
  simp [holderSeminormOn_def]

/-- Nonnegativity `0 ≤ holderSeminormOn μ f s` for all `μ`, `f`, and `s`. -/
theorem holderSeminormOn_nonneg (μ : ℝ) (f : X → E) (s : Set X) :
    0 ≤ holderSeminormOn μ f s := by
  rw [holderSeminormOn_def]
  apply Real.sSup_nonneg
  rintro q ⟨x, _, y, _, hxy, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg μ)

/-- Every constant function has vanishing `μ`-Hölder seminorm on any subset `s`. -/
@[simp]
theorem holderSeminormOn_const (μ : ℝ) (c : E) (s : Set X) :
    holderSeminormOn μ (fun _ : X ↦ c) s = 0 := by
  rw [holderSeminormOn_def]
  rcases (holderQuotientSet μ (fun _ : X ↦ c) s).eq_empty_or_nonempty with h | h
  · rw [h, Real.sSup_empty]
  · have hsub : holderQuotientSet μ (fun _ : X ↦ c) s = {0} := by
      ext q
      constructor
      · rintro ⟨x, _, y, _, _, rfl⟩
        simp
      · rintro rfl
        rcases h with ⟨q₀, x, hx, y, hy, hxy, _⟩
        exact ⟨x, hx, y, hy, hxy, by simp⟩
    rw [hsub, csSup_singleton]

@[simp, grind =]
theorem holderSeminormOn_zero (μ : ℝ) (s : Set X) :
    holderSeminormOn μ (0 : X → E) s = 0 :=
  holderSeminormOn_const μ 0 s

/-- Upper bound criterion `holderSeminormOn μ f s ≤ H` from pairwise Hölder bounds on `s`. -/
theorem holderSeminormOn_le_of_forall_le {μ H : ℝ} {f : X → E} {s : Set X} (hH : 0 ≤ H)
    (hf : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ μ) :
    holderSeminormOn μ f s ≤ H := by
  rw [holderSeminormOn_def]
  rcases (holderQuotientSet μ f s).eq_empty_or_nonempty with h | h
  · rw [h]
    simpa using hH
  · refine csSup_le h ?_
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.mpr hxy) μ
    exact (div_le_iff₀ hd).mpr (hf x hx y hy hxy)

/-- Guarded `C^μ(s)` membership predicate asserting both uniform boundedness of `f` on `s` and a
finite `μ`-Hölder constant on `s`, preventing totalized `sSup = 0` values on unbounded sets. -/
def IsHolderBoundedOn (μ : ℝ) (f : X → E) (s : Set X) : Prop :=
  (∃ M₀ ≥ 0, ∀ x ∈ s, ‖f x‖ ≤ M₀) ∧
    (∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ μ)

/-- Unfolding equivalence for `IsHolderBoundedOn`. -/
theorem isHolderBoundedOn_def {μ : ℝ} {f : X → E} {s : Set X} :
    IsHolderBoundedOn μ f s ↔
      (∃ M₀ ≥ 0, ∀ x ∈ s, ‖f x‖ ≤ M₀) ∧
        (∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ μ) :=
  Iff.rfl

@[simp, grind =]
theorem isHolderBoundedOn_iff {μ : ℝ} {f : X → E} {s : Set X} :
    IsHolderBoundedOn μ f s ↔
      (∃ M₀ ≥ 0, ∀ x ∈ s, ‖f x‖ ≤ M₀) ∧
        (∃ H ≥ 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ μ) :=
  Iff.rfl

theorem isHolderBoundedOn_empty (μ : ℝ) (f : X → E) :
    IsHolderBoundedOn μ f (∅ : Set X) :=
  ⟨⟨0, le_rfl, by simp⟩, ⟨0, le_rfl, by simp⟩⟩

/-- Constant functions satisfy `IsHolderBoundedOn μ` on every subset `s`. -/
theorem isHolderBoundedOn_const (μ : ℝ) (c : E) (s : Set X) :
    IsHolderBoundedOn μ (fun _ : X ↦ c) s :=
  ⟨⟨‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩, ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩⟩

/-- Combined `C^μ(s)` norm `‖f‖_{C^μ(s)} = supNormOn f s + holderSeminormOn μ f s`. -/
def cHolderNormOn (μ : ℝ) (f : X → E) (s : Set X) : ℝ :=
  supNormOn f s + holderSeminormOn μ f s

/-- Unfolding identity for `cHolderNormOn`. -/
theorem cHolderNormOn_def (μ : ℝ) (f : X → E) (s : Set X) :
    cHolderNormOn μ f s = supNormOn f s + holderSeminormOn μ f s := by
  rfl

@[simp, grind =]
theorem cHolderNormOn_empty (μ : ℝ) (f : X → E) :
    cHolderNormOn μ f (∅ : Set X) = 0 := by
  simp [cHolderNormOn_def]

/-- Nonnegativity `0 ≤ cHolderNormOn μ f s` for all `μ`, `f`, and `s`. -/
theorem cHolderNormOn_nonneg (μ : ℝ) (f : X → E) (s : Set X) :
    0 ≤ cHolderNormOn μ f s :=
  add_nonneg (supNormOn_nonneg f s) (holderSeminormOn_nonneg μ f s)

@[simp, grind =]
theorem cHolderNormOn_zero (μ : ℝ) (s : Set X) :
    cHolderNormOn μ (0 : X → E) s = 0 := by
  simp [cHolderNormOn_def]

namespace IsHolderBoundedOn

variable {μ γ' : ℝ} {f : X → E} {s t : Set X}

/-- Pointwise norm bound `‖f x‖ ≤ supNormOn f s` for `x ∈ s` under `IsHolderBoundedOn`. -/
theorem norm_le_supNormOn (hf : IsHolderBoundedOn μ f s) {x : X} (hx : x ∈ s) :
    ‖f x‖ ≤ EllipticPDE.supNormOn f s := by
  rcases hf.1 with ⟨M₀, _, hM₀⟩
  exact EllipticPDE.norm_le_supNormOn hM₀ hx

/-- Pointwise norm bound `‖f x‖ ≤ cHolderNormOn μ f s` for `x ∈ s` under `IsHolderBoundedOn`. -/
theorem norm_le_cHolderNormOn (hf : IsHolderBoundedOn μ f s) {x : X} (hx : x ∈ s) :
    ‖f x‖ ≤ cHolderNormOn μ f s :=
  (hf.norm_le_supNormOn hx).trans (le_add_of_nonneg_right (holderSeminormOn_nonneg μ f s))

/-- Pairwise Hölder difference bound `‖f x - f y‖ ≤ holderSeminormOn μ f s * dist x y ^ μ` for all
`x, y ∈ s` under `IsHolderBoundedOn`. -/
theorem norm_sub_le_holderSeminormOn (hf : IsHolderBoundedOn μ f s) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ holderSeminormOn μ f s * dist x y ^ μ := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero]
    exact mul_nonneg (holderSeminormOn_nonneg μ f s) (Real.rpow_nonneg dist_nonneg μ)
  · rcases hf.2 with ⟨H, _, hH⟩
    have hd : 0 < dist x y ^ μ := Real.rpow_pos_of_pos (dist_pos.mpr hxy) μ
    rw [← div_le_iff₀ hd, holderSeminormOn_def]
    refine le_csSup ⟨H, ?_⟩ ⟨x, hx, y, hy, hxy, rfl⟩
    rintro q ⟨u, hu, v, hv, huv, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr huv) μ)).mpr (hH u hu v hv huv)

/-- Continuity of `f` on `s` when `0 < μ` and `IsHolderBoundedOn μ f s`. -/
theorem continuousOn (hf : IsHolderBoundedOn μ f s) (hμ : 0 < μ) : ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  let H := holderSeminormOn μ f s + 1
  have hH_pos : 0 < H := by linarith [holderSeminormOn_nonneg μ f s]
  refine ⟨(ε / H) ^ (1 / μ), Real.rpow_pos_of_pos (div_pos hε hH_pos) _, fun y hy hdist ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖f y - f x‖ ≤ holderSeminormOn μ f s * dist y x ^ μ :=
      hf.norm_sub_le_holderSeminormOn hy hx
    _ ≤ H * dist y x ^ μ := by
      have hd_nonneg : 0 ≤ dist y x ^ μ := Real.rpow_nonneg dist_nonneg μ
      nlinarith
    _ < H * ((ε / H) ^ (1 / μ)) ^ μ := by
      have hrpow : dist y x ^ μ < ((ε / H) ^ (1 / μ)) ^ μ :=
        Real.rpow_lt_rpow dist_nonneg hdist hμ
      exact mul_lt_mul_of_pos_left hrpow hH_pos
    _ = ε := by
      rw [← Real.rpow_mul (div_nonneg hε.le hH_pos.le), one_div_mul_cancel hμ.ne', Real.rpow_one,
        mul_div_cancel₀ _ hH_pos.ne']

/-- Restriction of `IsHolderBoundedOn` to a subset `t ⊆ s`. -/
theorem mono_set (hf : IsHolderBoundedOn μ f s) (hts : t ⊆ s) :
    IsHolderBoundedOn μ f t := by
  rcases hf with ⟨⟨M₀, hM₀0, hM₀⟩, ⟨H, hH0, hH⟩⟩
  exact ⟨⟨M₀, hM₀0, fun x hx ↦ hM₀ x (hts hx)⟩,
    ⟨H, hH0, fun x hx y hy hxy ↦ hH x (hts hx) y (hts hy) hxy⟩⟩

/-- Subset monotonicity of `supNormOn` under `IsHolderBoundedOn`. -/
theorem supNormOn_mono_set (hf : IsHolderBoundedOn μ f s) (hts : t ⊆ s) :
    supNormOn f t ≤ supNormOn f s :=
  supNormOn_le_of_forall_le (supNormOn_nonneg f s) fun _ hx ↦ hf.norm_le_supNormOn (hts hx)

/-- Subset monotonicity of `holderSeminormOn` under `IsHolderBoundedOn`. -/
theorem holderSeminormOn_mono_set (hf : IsHolderBoundedOn μ f s) (hts : t ⊆ s) :
    holderSeminormOn μ f t ≤ holderSeminormOn μ f s :=
  holderSeminormOn_le_of_forall_le (holderSeminormOn_nonneg μ f s) fun _ hx _ hy _ ↦
    hf.norm_sub_le_holderSeminormOn (hts hx) (hts hy)

/-- Subset monotonicity of `cHolderNormOn` under `IsHolderBoundedOn`. -/
theorem cHolderNormOn_mono_set (hf : IsHolderBoundedOn μ f s) (hts : t ⊆ s) :
    cHolderNormOn μ f t ≤ cHolderNormOn μ f s :=
  add_le_add (hf.supNormOn_mono_set hts) (hf.holderSeminormOn_mono_set hts)

/-- Lowering the Hölder exponent from `μ` to `γ'` (`0 ≤ γ' ≤ μ`) preserves `IsHolderBoundedOn`
on any subset `s` (even when `s` is unbounded) via small-scale/large-scale splitting at `dist = 1`.
-/
theorem mono_exponent (hf : IsHolderBoundedOn μ f s) (hγ0 : 0 ≤ γ') (hγμ : γ' ≤ μ) :
    IsHolderBoundedOn γ' f s := by
  refine ⟨hf.1, ⟨2 * supNormOn f s + holderSeminormOn μ f s,
    by positivity [supNormOn_nonneg f s, holderSeminormOn_nonneg μ f s], ?_⟩⟩
  intro x hx y hy hxy
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  by_cases hd1 : dist x y ≤ 1
  · calc
      ‖f x - f y‖ ≤ holderSeminormOn μ f s * dist x y ^ μ :=
        hf.norm_sub_le_holderSeminormOn hx hy
      _ ≤ holderSeminormOn μ f s * dist x y ^ γ' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hγμ)
          (holderSeminormOn_nonneg μ f s)
      _ ≤ (2 * supNormOn f s + holderSeminormOn μ f s) * dist x y ^ γ' := by
        have hrp : 0 ≤ dist x y ^ γ' := Real.rpow_nonneg dist_nonneg γ'
        have hs0 : 0 ≤ supNormOn f s := supNormOn_nonneg f s
        nlinarith
  · push Not at hd1
    have h1_le : 1 ≤ dist x y ^ γ' := Real.one_le_rpow hd1.le hγ0
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le (f x) (f y)
      _ ≤ 2 * supNormOn f s := by
        linarith [hf.norm_le_supNormOn hx, hf.norm_le_supNormOn hy]
      _ ≤ (2 * supNormOn f s) * dist x y ^ γ' :=
        le_mul_of_one_le_right (mul_nonneg zero_le_two (supNormOn_nonneg f s)) h1_le
      _ ≤ (2 * supNormOn f s + holderSeminormOn μ f s) * dist x y ^ γ' := by
        have hrp : 0 ≤ dist x y ^ γ' := Real.rpow_nonneg dist_nonneg γ'
        have hh0 : 0 ≤ holderSeminormOn μ f s := holderSeminormOn_nonneg μ f s
        nlinarith

/-- Quantitative `C^{γ'}`-norm control `cHolderNormOn γ' f s ≤ 3 * cHolderNormOn μ f s` for
`0 ≤ γ' ≤ μ` on any (possibly unbounded) subset `s`. -/
theorem cHolderNormOn_mono_exponent (hf : IsHolderBoundedOn μ f s) (hγ0 : 0 ≤ γ') (hγμ : γ' ≤ μ) :
    cHolderNormOn γ' f s ≤ 3 * cHolderNormOn μ f s := by
  have hsem : holderSeminormOn γ' f s ≤ 2 * supNormOn f s + holderSeminormOn μ f s := by
    refine holderSeminormOn_le_of_forall_le
      (by positivity [supNormOn_nonneg f s, holderSeminormOn_nonneg μ f s])
      fun x hx y hy hxy ↦ ?_
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    by_cases hd1 : dist x y ≤ 1
    · calc
        ‖f x - f y‖ ≤ holderSeminormOn μ f s * dist x y ^ μ :=
          hf.norm_sub_le_holderSeminormOn hx hy
        _ ≤ holderSeminormOn μ f s * dist x y ^ γ' :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hγμ)
            (holderSeminormOn_nonneg μ f s)
        _ ≤ (2 * supNormOn f s + holderSeminormOn μ f s) * dist x y ^ γ' := by
          have hrp : 0 ≤ dist x y ^ γ' := Real.rpow_nonneg dist_nonneg γ'
          have hs0 : 0 ≤ supNormOn f s := supNormOn_nonneg f s
          nlinarith
    · push Not at hd1
      have h1_le : 1 ≤ dist x y ^ γ' := Real.one_le_rpow hd1.le hγ0
      calc
        ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le (f x) (f y)
        _ ≤ 2 * supNormOn f s := by
          linarith [hf.norm_le_supNormOn hx, hf.norm_le_supNormOn hy]
        _ ≤ (2 * supNormOn f s) * dist x y ^ γ' :=
          le_mul_of_one_le_right (mul_nonneg zero_le_two (supNormOn_nonneg f s)) h1_le
        _ ≤ (2 * supNormOn f s + holderSeminormOn μ f s) * dist x y ^ γ' := by
          have hrp : 0 ≤ dist x y ^ γ' := Real.rpow_nonneg dist_nonneg γ'
          have hh0 : 0 ≤ holderSeminormOn μ f s := holderSeminormOn_nonneg μ f s
          nlinarith
  rw [cHolderNormOn_def, cHolderNormOn_def]
  linarith [holderSeminormOn_nonneg μ f s]

end IsHolderBoundedOn

end HolderSpaces

section C1HolderSpaces

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Guarded `C^{1,γ'}(s)` predicate asserting `ContDiffOn ℝ 1 u s`, uniform boundedness of `u` on
`s`, and `IsHolderBoundedOn γ' (fderiv ℝ u) s`. On open subsets `s`, `fderiv ℝ u` agrees with the
intrinsic derivative within `s`. -/
def IsC1HolderOn (γ' : ℝ) (u : X → F) (s : Set X) : Prop :=
  ContDiffOn ℝ 1 u s ∧ (∃ M₀ ≥ 0, ∀ x ∈ s, ‖u x‖ ≤ M₀) ∧ IsHolderBoundedOn γ' (fderiv ℝ u) s

/-- Unfolding equivalence for `IsC1HolderOn`. -/
theorem isC1HolderOn_def {γ' : ℝ} {u : X → F} {s : Set X} :
    IsC1HolderOn γ' u s ↔
      ContDiffOn ℝ 1 u s ∧ (∃ M₀ ≥ 0, ∀ x ∈ s, ‖u x‖ ≤ M₀) ∧
        IsHolderBoundedOn γ' (fderiv ℝ u) s :=
  Iff.rfl

@[simp, grind =]
theorem isC1HolderOn_iff {γ' : ℝ} {u : X → F} {s : Set X} :
    IsC1HolderOn γ' u s ↔
      ContDiffOn ℝ 1 u s ∧ (∃ M₀ ≥ 0, ∀ x ∈ s, ‖u x‖ ≤ M₀) ∧
        IsHolderBoundedOn γ' (fderiv ℝ u) s :=
  Iff.rfl

theorem isC1HolderOn_empty (γ' : ℝ) (u : X → F) :
    IsC1HolderOn γ' u (∅ : Set X) :=
  ⟨contDiffOn_empty, ⟨0, le_rfl, by simp⟩, isHolderBoundedOn_empty γ' (fderiv ℝ u)⟩

/-- Subset `C^{1,γ'}(s)` norm `‖u‖_{C^{1,γ'}(s)} = supNormOn u s + cHolderNormOn γ' (fderiv ℝ u) s`.
-/
def c1HolderNormOn (γ' : ℝ) (u : X → F) (s : Set X) : ℝ :=
  supNormOn u s + cHolderNormOn γ' (fderiv ℝ u) s

/-- Unfolding identity for `c1HolderNormOn`. -/
theorem c1HolderNormOn_def (γ' : ℝ) (u : X → F) (s : Set X) :
    c1HolderNormOn γ' u s = supNormOn u s + cHolderNormOn γ' (fderiv ℝ u) s := by
  rfl

@[simp, grind =]
theorem c1HolderNormOn_empty (γ' : ℝ) (u : X → F) :
    c1HolderNormOn γ' u (∅ : Set X) = 0 := by
  simp [c1HolderNormOn_def]

/-- Nonnegativity `0 ≤ c1HolderNormOn γ' u s` for all `γ'`, `u`, and `s`. -/
theorem c1HolderNormOn_nonneg (γ' : ℝ) (u : X → F) (s : Set X) :
    0 ≤ c1HolderNormOn γ' u s :=
  add_nonneg (supNormOn_nonneg u s) (cHolderNormOn_nonneg γ' (fderiv ℝ u) s)

@[simp, grind =]
theorem c1HolderNormOn_zero (γ' : ℝ) (s : Set X) :
    c1HolderNormOn γ' (0 : X → F) s = 0 := by
  have hf : fderiv ℝ (0 : X → F) = 0 := by
    ext x v
    simp
  simp [c1HolderNormOn_def, hf]

namespace IsC1HolderOn

variable {γ' : ℝ} {u : X → F} {s t : Set X}

/-- Restriction of `IsC1HolderOn` to a subset `t ⊆ s`. -/
theorem mono_set (hu : IsC1HolderOn γ' u s) (hts : t ⊆ s) :
    IsC1HolderOn γ' u t := by
  rcases hu with ⟨hc, ⟨M₀, hM₀0, hM₀⟩, hdf⟩
  exact ⟨hc.mono hts, ⟨M₀, hM₀0, fun x hx ↦ hM₀ x (hts hx)⟩, hdf.mono_set hts⟩

/-- Pointwise value bound `‖u x‖ ≤ supNormOn u s` for `x ∈ s` under `IsC1HolderOn`. -/
theorem norm_le_supNormOn (hu : IsC1HolderOn γ' u s) {x : X} (hx : x ∈ s) :
    ‖u x‖ ≤ EllipticPDE.supNormOn u s := by
  rcases hu.2.1 with ⟨M₀, _, hM₀⟩
  exact EllipticPDE.norm_le_supNormOn hM₀ hx

/-- Pointwise derivative bound `‖fderiv ℝ u x‖ ≤ c1HolderNormOn γ' u s` for `x ∈ s`. -/
theorem norm_fderiv_le_c1HolderNormOn (hu : IsC1HolderOn γ' u s) {x : X} (hx : x ∈ s) :
    ‖fderiv ℝ u x‖ ≤ c1HolderNormOn γ' u s :=
  (hu.2.2.norm_le_cHolderNormOn hx).trans (le_add_of_nonneg_left (supNormOn_nonneg u s))

/-- Subset monotonicity of `c1HolderNormOn` under `IsC1HolderOn`. -/
theorem c1HolderNormOn_mono_set (hu : IsC1HolderOn γ' u s) (hts : t ⊆ s) :
    c1HolderNormOn γ' u t ≤ c1HolderNormOn γ' u s := by
  rw [c1HolderNormOn_def, c1HolderNormOn_def]
  have hsup : supNormOn u t ≤ supNormOn u s :=
    supNormOn_le_of_forall_le (supNormOn_nonneg u s) fun _ hx ↦ hu.norm_le_supNormOn (hts hx)
  exact add_le_add hsup (hu.2.2.cHolderNormOn_mono_set hts)

end IsC1HolderOn

end C1HolderSpaces

/-! ### 2. Interior Margin Subdomains (`interiorSubdomain`) -/

section InteriorSubdomain

variable {X : Type*} [MetricSpace X]

/-- Interior `ε`-margin subdomain `{x ∈ U | ∃ r > ε, ball x r ⊆ U}` of `U ⊆ X`. When `U` is open
in a normed space and `frontier U` is nonempty, this coincides with
`{x ∈ U | ε < Metric.infDist x (frontier U)}`, while equalling `univ` cleanly when `U = univ`. -/
def interiorSubdomain (U : Set X) (ε : ℝ) : Set X :=
  {x ∈ U | ∃ r > ε, ball x r ⊆ U}

/-- Unfolding identity for `interiorSubdomain`. -/
theorem interiorSubdomain_def (U : Set X) (ε : ℝ) :
    interiorSubdomain U ε = {x ∈ U | ∃ r > ε, ball x r ⊆ U} := by
  rfl

@[simp, grind =]
theorem mem_interiorSubdomain {U : Set X} {ε : ℝ} {x : X} :
    x ∈ interiorSubdomain U ε ↔ x ∈ U ∧ ∃ r > ε, ball x r ⊆ U :=
  Iff.rfl

/-- Inclusion `interiorSubdomain U ε ⊆ U`. -/
theorem interiorSubdomain_subset (U : Set X) (ε : ℝ) :
    interiorSubdomain U ε ⊆ U :=
  fun _ hx ↦ hx.1

/-- Antitonicity of `interiorSubdomain U ε` in `ε`. -/
theorem interiorSubdomain_antitone (U : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    interiorSubdomain U ε₂ ⊆ interiorSubdomain U ε₁ :=
  fun _ ⟨hxU, r, hr, hball⟩ ↦ ⟨hxU, r, hε.trans_lt hr, hball⟩

@[simp, grind =]
theorem interiorSubdomain_empty (ε : ℝ) :
    interiorSubdomain (∅ : Set X) ε = ∅ := by
  ext x
  simp

@[simp, grind =]
theorem interiorSubdomain_univ (ε : ℝ) :
    interiorSubdomain (univ : Set X) ε = univ := by
  ext x
  refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨mem_univ x, max ε 0 + 1, ?_, subset_univ _⟩⟩
  linarith [le_max_left ε 0]

/-- Every point `x ∈ interiorSubdomain U ε` satisfies `ball x ε ⊆ U`. -/
theorem ball_subset_of_mem_interiorSubdomain {U : Set X} {ε : ℝ} {x : X}
    (hx : x ∈ interiorSubdomain U ε) :
    ball x ε ⊆ U := by
  rcases hx.2 with ⟨r, hr, hball⟩
  exact (ball_subset_ball hr.le).trans hball

/-- For `0 ≤ ε`, `interiorSubdomain U ε` is open in `X`. -/
theorem isOpen_interiorSubdomain (U : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    IsOpen (interiorSubdomain U ε) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨_, r, hr, hball⟩
  refine ⟨(r - ε) / 2, by linarith, fun y hy ↦ ?_⟩
  have hr' : ε < (r + ε) / 2 := by linarith
  have hsub : ball y ((r + ε) / 2) ⊆ U := by
    intro z hz
    apply hball
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x]
  exact ⟨hsub (mem_ball_self (by linarith)), (r + ε) / 2, hr', hsub⟩

end InteriorSubdomain

section InteriorSubdomainNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In any real normed space, for an open set `U` with `(frontier U).Nonempty` and `0 ≤ ε`,
`interiorSubdomain U ε` coincides with `{x ∈ U | ε < Metric.infDist x (frontier U)}`. -/
theorem mem_interiorSubdomain_iff_lt_infDist_frontier {U : Set X} (hU : IsOpen U) {ε : ℝ}
    (hε : 0 ≤ ε) (hfr : (frontier U).Nonempty) {x : X} :
    x ∈ interiorSubdomain U ε ↔ x ∈ U ∧ ε < Metric.infDist x (frontier U) := by
  rw [mem_interiorSubdomain]
  refine and_congr_right fun hxU ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, hball⟩
    refine hr.trans_le ((Metric.le_infDist hfr).mpr fun z hz ↦ ?_)
    by_contra! hlt
    have hzU : z ∈ U := hball (by rwa [mem_ball, dist_comm])
    rw [hU.frontier_eq] at hz
    exact hz.2 hzU
  · intro hlt
    let r := (ε + Metric.infDist x (frontier U)) / 2
    have hr_gt : ε < r := by dsimp [r]; linarith
    have hr_lt : r < Metric.infDist x (frontier U) := by dsimp [r]; linarith
    have hr_pos : 0 < r := hε.trans_lt hr_gt
    refine ⟨r, hr_gt, fun y hy ↦ ?_⟩
    by_contra hyU
    have hpre : IsPreconnected (ball x r) := (convex_ball x r).isPreconnected
    have h_sub : ball x r ⊆ U ∪ (closure U)ᶜ := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · right
        intro hzcl
        have hzf : z ∈ frontier U := by
          rw [hU.frontier_eq]
          exact ⟨hzcl, hzU⟩
        have hle : Metric.infDist x (frontier U) ≤ dist x z := Metric.infDist_le_dist_of_mem hzf
        rw [mem_ball, dist_comm] at hz
        linarith
    have hleft : ball x r ⊆ U :=
      hpre.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz2 (subset_closure hz1))
        h_sub ⟨x, mem_ball_self hr_pos, hxU⟩
    exact hyU (hleft hy)

end InteriorSubdomainNormed

/-! ### 3. Locally Stratified $C^{1,\gamma}$ Partitions (`IsLocallyStratifiedC1Gamma`) -/

section StratifiedDomain

/-- Local $C^{1,\gamma}$ slab-stratification predicate on an open domain `U ⊆ ℝⁿ` (`2 ≤ n`)
partitioned into pairwise disjoint pieces `W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))`.
Every interior ball `ball x₀ r ⊆ U` with `0 < r ≤ R₀` admits an oriented orthonormal coordinate
frame `V ∈ SO(n)` and `C^{1,γ}` graph interfaces `-r ≡ φ₀, φ₁, ..., φ_{N_slab} ≡ r` on
`ball 0 r ⊆ ℝⁿ⁻¹` with `‖Dφ_d‖ ≤ 1` and `[Dφ_d]_{C^γ} ≤ M` trapping `W (idx d) ∩ ball x₀ r`
between `{φ_d < y¹ < φ_{d+1}}` and `{φ_d ≤ y¹ ≤ φ_{d+1}}`. -/
def IsLocallyStratifiedC1Gamma {n K : ℕ} (γ R₀ M : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  2 ≤ n ∧ γ ∈ Ioc 0 1 ∧ 0 < R₀ ∧ 0 ≤ M ∧ IsOpen U ∧
    Pairwise (fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂)) ∧
    (⋃ j, W j) = U ∧
    ∀ x₀ ∈ U, ∀ r ∈ Ioc 0 R₀, ball x₀ r ⊆ U →
      ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∃ (N_slab : ℕ) (_ : 0 < N_slab) (idx : Fin N_slab → Fin (K + 1))
        (φ : Fin (N_slab + 1) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
        Function.Injective idx ∧
        φ 0 = (fun _ ↦ -r) ∧
        φ (Fin.last N_slab) = (fun _ ↦ r) ∧
        (∀ d : Fin (N_slab + 1),
          ContDiffOn ℝ 1 (φ d) (ball 0 r) ∧
            (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ (φ d) y'‖ ≤ 1) ∧
            IsHolderBoundedOn γ (fderiv ℝ (φ d)) (ball 0 r) ∧
            holderSeminormOn γ (fderiv ℝ (φ d)) (ball 0 r) ≤ M) ∧
        U ∩ ball x₀ r = (⋃ d : Fin N_slab, W (idx d)) ∩ ball x₀ r ∧
        ∀ d : Fin N_slab,
          {z ∈ ball x₀ r |
            φ d.castSucc (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) <
              EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
            EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) <
              φ d.succ (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} ⊆
            W (idx d) ∩ ball x₀ r ∧
          W (idx d) ∩ ball x₀ r ⊆
            {z ∈ ball x₀ r |
              φ d.castSucc (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) ≤
                EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
              EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ≤
                φ d.succ (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))}

/-- Unfolding equivalence for `IsLocallyStratifiedC1Gamma`. -/
theorem isLocallyStratifiedC1Gamma_def {n K : ℕ} {γ R₀ M : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))} :
    IsLocallyStratifiedC1Gamma γ R₀ M U W ↔
      2 ≤ n ∧ γ ∈ Ioc 0 1 ∧ 0 < R₀ ∧ 0 ≤ M ∧ IsOpen U ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂)) ∧
        (⋃ j, W j) = U ∧
        ∀ x₀ ∈ U, ∀ r ∈ Ioc 0 R₀, ball x₀ r ⊆ U →
          ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∃ (N_slab : ℕ) (_ : 0 < N_slab) (idx : Fin N_slab → Fin (K + 1))
            (φ : Fin (N_slab + 1) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
            Function.Injective idx ∧
            φ 0 = (fun _ ↦ -r) ∧
            φ (Fin.last N_slab) = (fun _ ↦ r) ∧
            (∀ d : Fin (N_slab + 1),
              ContDiffOn ℝ 1 (φ d) (ball 0 r) ∧
                (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ (φ d) y'‖ ≤ 1) ∧
                IsHolderBoundedOn γ (fderiv ℝ (φ d)) (ball 0 r) ∧
                holderSeminormOn γ (fderiv ℝ (φ d)) (ball 0 r) ≤ M) ∧
            U ∩ ball x₀ r = (⋃ d : Fin N_slab, W (idx d)) ∩ ball x₀ r ∧
            ∀ d : Fin N_slab,
              {z ∈ ball x₀ r |
                φ d.castSucc
                    (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) <
                  EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
                EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) <
                  φ d.succ
                    (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} ⊆
                W (idx d) ∩ ball x₀ r ∧
              W (idx d) ∩ ball x₀ r ⊆
                {z ∈ ball x₀ r |
                  φ d.castSucc
                      (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) ≤
                    EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
                  EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ≤
                    φ d.succ
                      (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} :=
  Iff.rfl

@[simp, grind =]
theorem isLocallyStratifiedC1Gamma_iff {n K : ℕ} {γ R₀ M : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))} :
    IsLocallyStratifiedC1Gamma γ R₀ M U W ↔
      2 ≤ n ∧ γ ∈ Ioc 0 1 ∧ 0 < R₀ ∧ 0 ≤ M ∧ IsOpen U ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂)) ∧
        (⋃ j, W j) = U ∧
        ∀ x₀ ∈ U, ∀ r ∈ Ioc 0 R₀, ball x₀ r ⊆ U →
          ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∃ (N_slab : ℕ) (_ : 0 < N_slab) (idx : Fin N_slab → Fin (K + 1))
            (φ : Fin (N_slab + 1) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
            Function.Injective idx ∧
            φ 0 = (fun _ ↦ -r) ∧
            φ (Fin.last N_slab) = (fun _ ↦ r) ∧
            (∀ d : Fin (N_slab + 1),
              ContDiffOn ℝ 1 (φ d) (ball 0 r) ∧
                (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, ‖fderiv ℝ (φ d) y'‖ ≤ 1) ∧
                IsHolderBoundedOn γ (fderiv ℝ (φ d)) (ball 0 r) ∧
                holderSeminormOn γ (fderiv ℝ (φ d)) (ball 0 r) ≤ M) ∧
            U ∩ ball x₀ r = (⋃ d : Fin N_slab, W (idx d)) ∩ ball x₀ r ∧
            ∀ d : Fin N_slab,
              {z ∈ ball x₀ r |
                φ d.castSucc
                    (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) <
                  EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
                EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) <
                  φ d.succ
                    (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} ⊆
                W (idx d) ∩ ball x₀ r ∧
              W (idx d) ∩ ball x₀ r ⊆
                {z ∈ ball x₀ r |
                  φ d.castSucc
                      (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) ≤
                    EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
                  EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ≤
                    φ d.succ
                      (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} :=
  Iff.rfl

namespace IsLocallyStratifiedC1Gamma

variable {n K : ℕ} {γ R₀ M : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
  {W : Fin (K + 1) → Set (EuclideanSpace ℝ (Fin n))}

/-- Dimension bound `2 ≤ n`. -/
theorem dim_ge_two (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : 2 ≤ n := h.1

/-- Exponent positivity `0 < γ`. -/
theorem gamma_pos (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : 0 < γ := h.2.1.1

/-- Exponent upper bound `γ ≤ 1`. -/
theorem gamma_le_one (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : γ ≤ 1 := h.2.1.2

/-- Scale positivity `0 < R₀`. -/
theorem radius_pos (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : 0 < R₀ := h.2.2.1

/-- Seminorm bound nonnegativity `0 ≤ M`. -/
theorem holder_nonneg (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : 0 ≤ M := h.2.2.2.1

/-- Openness of `U`. -/
theorem isOpen_domain (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : IsOpen U := h.2.2.2.2.1

/-- Pairwise disjointness of the pieces `W j`. -/
theorem pairwise_disjoint (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) :
    Pairwise (fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂)) :=
  h.2.2.2.2.2.1

/-- Exhaustion `(⋃ j, W j) = U`. -/
theorem iUnion_eq (h : IsLocallyStratifiedC1Gamma γ R₀ M U W) : (⋃ j, W j) = U :=
  h.2.2.2.2.2.2.1

/-- Monotonicity of `IsLocallyStratifiedC1Gamma` when shrinking `R₀` and enlarging `M`. -/
theorem mono {R₀' M' : ℝ} (h : IsLocallyStratifiedC1Gamma γ R₀ M U W)
    (hR₀' : 0 < R₀') (hR : R₀' ≤ R₀) (hM : M ≤ M') :
    IsLocallyStratifiedC1Gamma γ R₀' M' U W := by
  refine ⟨h.dim_ge_two, h.2.1, hR₀', h.holder_nonneg.trans hM, h.isOpen_domain,
    h.pairwise_disjoint, h.iUnion_eq, fun x₀ hx₀ r hr hball ↦ ?_⟩
  obtain ⟨V, hV, N_slab, hN, idx, φ, hidx, hφ0, hφlast, hreg, hcov, hslab⟩ :=
    h.2.2.2.2.2.2.2 x₀ hx₀ r ⟨hr.1, hr.2.trans hR⟩ hball
  refine ⟨V, hV, N_slab, hN, idx, φ, hidx, hφ0, hφlast, fun d ↦ ?_, hcov, hslab⟩
  exact ⟨(hreg d).1, (hreg d).2.1, (hreg d).2.2.1, (hreg d).2.2.2.trans hM⟩

private lemma exists_upward_crossing {N : ℕ} {a : Fin (N + 1) → ℝ} {t : ℝ}
    {i₀ i₁ : Fin (N + 1)} (hi : i₀.val < i₁.val) (h₀ : a i₀ < t) (h₁ : t < a i₁)
    (hne : ∀ m : Fin (N + 1), a m ≠ t) :
    ∃ d : Fin N, i₀.val ≤ d.val ∧ d.val < i₁.val ∧ a d.castSucc < t ∧ t < a d.succ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i₁.val = i₀.val + (k + 1) := ⟨i₁.val - i₀.val - 1, by omega⟩
  induction k generalizing i₁ with
  | zero =>
    refine ⟨⟨i₀.val, by omega⟩, le_rfl, by omega, ?_, ?_⟩
    · have heq : (⟨i₀.val, by omega⟩ : Fin N).castSucc = i₀ := Fin.ext rfl
      rwa [heq]
    · have heq : (⟨i₀.val, by omega⟩ : Fin N).succ = i₁ := Fin.ext (by dsimp; omega)
      rwa [heq]
  | succ k ih =>
    let mid : Fin (N + 1) := ⟨i₀.val + (k + 1), by omega⟩
    have hmid_val : mid.val = i₀.val + (k + 1) := rfl
    rcases lt_trichotomy (a mid) t with hlt | heq | hgt
    · refine ⟨⟨mid.val, by omega⟩, by dsimp; omega, by dsimp; omega, ?_, ?_⟩
      · have heq1 : (⟨mid.val, by omega⟩ : Fin N).castSucc = mid := Fin.ext rfl
        rwa [heq1]
      · have heq2 : (⟨mid.val, by omega⟩ : Fin N).succ = i₁ := Fin.ext (by dsimp; omega)
        rwa [heq2]
    · exact False.elim (hne mid heq)
    · obtain ⟨d, hd1, hd2, hd3, hd4⟩ := ih (i₁ := mid) (by omega) hgt hmid_val
      exact ⟨d, hd1, by omega, hd3, hd4⟩

/-- **Topological non-crossing of slab boundaries inside coordinate balls.** Under
`IsLocallyStratifiedC1Gamma`, no slab in any local chart can invert inside `ball x₀ r`: there is
no point `z ∈ ball x₀ r` with `φ (d + 1) z' < z¹ < φ d z'`, because any such point (after an
arbitrarily small normal perturbation avoiding the finite value set `{φ m z'}`) would lie in both
an earlier upward-crossing slab `< d` and a later upward-crossing slab `> d`, contradicting
pairwise disjointness of `W`. -/
theorem no_slab_inversion_in_ball (h : IsLocallyStratifiedC1Gamma γ R₀ M U W)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {N_slab : ℕ} {idx : Fin N_slab → Fin (K + 1)}
    {φ : Fin (N_slab + 1) → EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hidx : Function.Injective idx)
    (hφ0 : φ 0 = fun _ ↦ -r) (hφlast : φ (Fin.last N_slab) = fun _ ↦ r)
    (hslab : ∀ d : Fin N_slab,
      {z ∈ ball x₀ r |
        φ d.castSucc (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) <
          EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
        EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) <
          φ d.succ (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))} ⊆
        W (idx d) ∩ ball x₀ r)
    (d : Fin N_slab) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball x₀ r) :
    ¬ (φ d.succ (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z)) <
        EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) ∧
      EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z) <
        φ d.castSucc (EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z))) := by
  rintro ⟨hlow, hhigh⟩
  have hn_pos : 0 < n := by linarith [h.dim_ge_two]
  have hVo : V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hV).1
  let c := EuclideanGeometry.toFrameCoords V x₀ z
  let y' := EuclideanGeometry.tailCoords c
  let y1 := EuclideanGeometry.headCoord c
  have hc_norm : ‖c‖ < r := by
    have h1 : ‖c‖ = ‖z - x₀‖ :=
      EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup hVo x₀ z
    rwa [mem_ball, dist_eq_norm, ← h1] at hz
  let δ₀ := min ((y1 - φ d.succ y') / 2)
    (min ((φ d.castSucc y' - y1) / 2) ((r - ‖c‖) / 2))
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  -- Pigeonhole over `N_slab + 2` distinct points in `(y1, y1 + δ₀)` to avoid `φ m y'`.
  let cand : Fin (N_slab + 2) → ℝ :=
    fun k ↦ y1 + ((k.val : ℝ) + 1) / ((N_slab : ℝ) + 3) * δ₀
  have hex_cand : ∃ k : Fin (N_slab + 2), ∀ m : Fin (N_slab + 1), φ m y' ≠ cand k := by
    by_contra! hall
    obtain ⟨k₁, k₂, hkne, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k ↦ (hall k).choose) (by simp)
    have hceq : cand k₁ = cand k₂ := by
      rw [← (hall k₁).choose_spec, ← (hall k₂).choose_spec, hfeq]
    dsimp [cand] at hceq
    have hdenom_pos : (0 : ℝ) < (N_slab : ℝ) + 3 := by positivity
    have hmul := congrArg (fun u ↦ (u - y1) / δ₀ * ((N_slab : ℝ) + 3)) hceq
    have hcancel1 : (y1 + ((k₁.val : ℝ) + 1) / ((N_slab : ℝ) + 3) * δ₀ - y1) / δ₀ *
        ((N_slab : ℝ) + 3) = (k₁.val : ℝ) + 1 := by
      field_simp [hδ₀_pos.ne', hdenom_pos.ne']
      ring
    have hcancel2 : (y1 + ((k₂.val : ℝ) + 1) / ((N_slab : ℝ) + 3) * δ₀ - y1) / δ₀ *
        ((N_slab : ℝ) + 3) = (k₂.val : ℝ) + 1 := by
      field_simp [hδ₀_pos.ne', hdenom_pos.ne']
      ring
    change (y1 + ((k₁.val : ℝ) + 1) / ((N_slab : ℝ) + 3) * δ₀ - y1) / δ₀ *
        ((N_slab : ℝ) + 3) =
      (y1 + ((k₂.val : ℝ) + 1) / ((N_slab : ℝ) + 3) * δ₀ - y1) / δ₀ *
        ((N_slab : ℝ) + 3) at hmul
    rw [hcancel1, hcancel2] at hmul
    have hnat : k₁.val = k₂.val := by exact_mod_cast (by linarith : (k₁.val : ℝ) = k₂.val)
    exact hkne (Fin.ext hnat)
  obtain ⟨k₀, hne⟩ := hex_cand
  let t := cand k₀
  have hfrac_pos : 0 < ((k₀.val : ℝ) + 1) / ((N_slab : ℝ) + 3) := by positivity
  have hfrac_lt : ((k₀.val : ℝ) + 1) / ((N_slab : ℝ) + 3) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk₀ : (k₀.val : ℝ) ≤ (N_slab : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ k₀.isLt
    linarith
  have ht_lo : y1 < t := by
    dsimp [t, cand]
    nlinarith
  have ht_hi : t < y1 + δ₀ := by
    dsimp [t, cand]
    nlinarith
  have ht_gt_succ : φ d.succ y' < t := by linarith
  have ht_lt_cast : t < φ d.castSucc y' := by
    have : δ₀ ≤ (φ d.castSucc y' - y1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  -- Reconstruct `z_t ∈ ball x₀ r` with `toFrameCoords V x₀ z_t = consCoords t y'`.
  let z_t : EuclideanSpace ℝ (Fin n) :=
    x₀ + (Matrix.toEuclideanLin Vᵀ) (EuclideanGeometry.consCoords t y')
  have hVtV : V * Vᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVo
  have hz_t_frame : EuclideanGeometry.toFrameCoords V x₀ z_t =
      EuclideanGeometry.consCoords t y' := by
    rw [EuclideanGeometry.toFrameCoords_def]
    ext k
    have hsub : z_t - x₀ = (Matrix.toEuclideanLin Vᵀ) (EuclideanGeometry.consCoords t y') :=
      add_sub_cancel_left _ _
    rw [hsub]
    change (V *ᵥ (Vᵀ *ᵥ (EuclideanGeometry.consCoords t y').ofLp)) k = _
    rw [Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  have hz_t_head :
      EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords V x₀ z_t) = t := by
    rw [hz_t_frame, EuclideanGeometry.headCoord_consCoords hn_pos]
  have hz_t_tail :
      EuclideanGeometry.tailCoords (EuclideanGeometry.toFrameCoords V x₀ z_t) = y' := by
    rw [hz_t_frame, EuclideanGeometry.tailCoords_consCoords]
  have hz_t_ball : z_t ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm,
      ← EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup hVo x₀ z_t, hz_t_frame]
    have hdiff : EuclideanGeometry.consCoords t y' - c =
        EuclideanGeometry.consCoords (t - y1) 0 := by
      rw [← EuclideanGeometry.consCoords_headCoord_tailCoords c]
      ext i
      rw [PiLp.sub_apply, EuclideanGeometry.consCoords_apply, EuclideanGeometry.consCoords_apply,
        EuclideanGeometry.consCoords_apply]
      split_ifs <;> simp [y1, y']
    have hnorm_diff :
        ‖EuclideanGeometry.consCoords (t - y1) (0 : EuclideanSpace ℝ (Fin (n - 1)))‖ =
          |t - y1| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
        EuclideanGeometry.norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq,
        EuclideanGeometry.headCoord_consCoords hn_pos, EuclideanGeometry.tailCoords_consCoords,
        norm_zero, sq_abs]
      ring
    have habs : |t - y1| < δ₀ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hδ_rad : δ₀ ≤ (r - ‖c‖) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc
      ‖EuclideanGeometry.consCoords t y'‖
          ≤ ‖c‖ + ‖EuclideanGeometry.consCoords t y' - c‖ := norm_le_insert' _ _
      _ = ‖c‖ + |t - y1| := by rw [hdiff, hnorm_diff]
      _ < r := by linarith
  have ht_abs : |t| < r := by
    have h1 := EuclideanGeometry.abs_headCoord_le_norm (EuclideanGeometry.toFrameCoords V x₀ z_t)
    rw [hz_t_head, EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup hVo] at h1
    rw [mem_ball, dist_eq_norm] at hz_t_ball
    exact h1.trans_lt hz_t_ball
  have ht_gt_0 : φ 0 y' < t := by
    rw [hφ0]
    linarith [(abs_lt.mp ht_abs).1]
  have ht_lt_last : t < φ (Fin.last N_slab) y' := by
    rw [hφlast]
    exact (abs_lt.mp ht_abs).2
  have hd_pos : 0 < d.castSucc.val := by
    by_contra h0
    rw [Fin.val_castSucc] at h0
    have hd0 : d.castSucc = 0 := Fin.ext (by rw [Fin.val_castSucc, Fin.val_zero]; omega)
    rw [hd0] at ht_lt_cast
    linarith
  have hd_succ_lt : d.succ.val < (Fin.last N_slab).val := by
    by_contra hlast
    rw [Fin.val_succ, Fin.val_last] at hlast
    have hdlast : d.succ = Fin.last N_slab := Fin.ext (by rw [Fin.val_succ, Fin.val_last]; omega)
    rw [hdlast] at ht_gt_succ
    linarith
  obtain ⟨d₁, _, hd₁_lt, hd₁_lo, hd₁_hi⟩ :=
    exists_upward_crossing (a := fun m ↦ φ m y') (i₀ := 0) (i₁ := d.castSucc)
      hd_pos ht_gt_0 ht_lt_cast hne
  obtain ⟨d₂, hd₂_ge, _, hd₂_lo, hd₂_hi⟩ :=
    exists_upward_crossing (a := fun m ↦ φ m y') (i₀ := d.succ) (i₁ := Fin.last N_slab)
      hd_succ_lt ht_gt_succ ht_lt_last hne
  have hz1 : z_t ∈ W (idx d₁) :=
    (hslab d₁ ⟨hz_t_ball, by rwa [hz_t_tail, hz_t_head], by rwa [hz_t_tail, hz_t_head]⟩).1
  have hz2 : z_t ∈ W (idx d₂) :=
    (hslab d₂ ⟨hz_t_ball, by rwa [hz_t_tail, hz_t_head], by rwa [hz_t_tail, hz_t_head]⟩).1
  have hd_ne : d₁ ≠ d₂ := by
    intro heq
    subst heq
    dsimp at hd₁_lt hd₂_ge
    omega
  exact (h.pairwise_disjoint (hidx.ne hd_ne)).le_bot ⟨hz1, hz2⟩

end IsLocallyStratifiedC1Gamma

private lemma isLocallyStratified_const_reg {n : ℕ} {γ M r c : ℝ} (hM : 0 ≤ M) :
    ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c) (ball 0 r) ∧
      (∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c) y'‖ ≤ 1) ∧
      IsHolderBoundedOn γ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c)) (ball 0 r) ∧
      holderSeminormOn γ
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c)) (ball 0 r) ≤ M := by
  have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (n - 1)) ↦ c) =
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ) := by
    ext; simp
  refine ⟨contDiffOn_const, fun _ _ ↦ by simp, ?_, by simp [hM]⟩
  rw [hfd]
  exact isHolderBoundedOn_const γ 0 (ball 0 r)

/-- Every open domain `U ⊆ ℝⁿ` (`2 ≤ n`) with a single stratum `W = fun _ : Fin 1 ↦ U` (`K = 0`)
satisfies `IsLocallyStratifiedC1Gamma γ R₀ M U W` for all `γ ∈ (0, 1]`, `0 < R₀`, and `0 ≤ M`. -/
theorem isLocallyStratifiedC1Gamma_single {n : ℕ} (hn : 2 ≤ n) {γ R₀ M : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsLocallyStratifiedC1Gamma γ R₀ M U (fun _ : Fin 1 ↦ U) := by
  refine ⟨hn, hγ, hR₀, hM, hU, fun i j hij ↦ False.elim (hij (Fin.ext (by omega))),
    by ext x; simp, fun x₀ _ r _ hball ↦ ?_⟩
  refine ⟨1, one_mem _, 1, Nat.one_pos, fun _ ↦ 0,
    ![fun _ ↦ -r, fun _ ↦ r], fun i j _ ↦ Fin.ext (by omega), rfl, rfl, ?_, ?_, ?_⟩
  · intro d
    fin_cases d <;> exact isLocallyStratified_const_reg hM
  · ext x
    simp
  · intro d
    fin_cases d
    have h1o : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := one_mem _
    refine ⟨fun z hz ↦ ⟨hball hz.1, hz.1⟩, fun z ⟨_, hzb⟩ ↦ ⟨hzb, ?_, ?_⟩⟩
    · have habs :=
        (EuclideanGeometry.abs_headCoord_le_norm
          (EuclideanGeometry.toFrameCoords 1 x₀ z)).trans_lt
          ((EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup h1o x₀ z).trans_lt
            (by rwa [mem_ball, dist_eq_norm] at hzb))
      simpa using (abs_lt.mp habs).1.le
    · have habs :=
        (EuclideanGeometry.abs_headCoord_le_norm
          (EuclideanGeometry.toFrameCoords 1 x₀ z)).trans_lt
          ((EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup h1o x₀ z).trans_lt
            (by rwa [mem_ball, dist_eq_norm] at hzb))
      simpa using (abs_lt.mp habs).2.le

/-- Two-phase hyperplane partition of `U ⊆ ℝⁿ` along `{x | headCoord x = a}`:
`hyperplaneSplitPiece U a 0 = {x ∈ U | headCoord x ≤ a}` and
`hyperplaneSplitPiece U a 1 = {x ∈ U | a < headCoord x}`. -/
def hyperplaneSplitPiece {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a : ℝ) :
    Fin 2 → Set (EuclideanSpace ℝ (Fin n))
  | 0 => {x ∈ U | EuclideanGeometry.headCoord x ≤ a}
  | 1 => {x ∈ U | a < EuclideanGeometry.headCoord x}

@[simp, grind =]
theorem hyperplaneSplitPiece_zero {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a : ℝ) :
    hyperplaneSplitPiece U a 0 = {x ∈ U | EuclideanGeometry.headCoord x ≤ a} := by
  rfl

@[simp, grind =]
theorem hyperplaneSplitPiece_one {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (a : ℝ) :
    hyperplaneSplitPiece U a 1 = {x ∈ U | a < EuclideanGeometry.headCoord x} := by
  rfl

/-- Every open domain `U ⊆ ℝⁿ` (`2 ≤ n`) split by a flat hyperplane `{headCoord x = a}` into two
pieces (`K = 1`) satisfies `IsLocallyStratifiedC1Gamma γ R₀ M U (hyperplaneSplitPiece U a)` for
all `γ ∈ (0, 1]`, `0 < R₀`, and `0 ≤ M`. -/
theorem isLocallyStratifiedC1Gamma_hyperplaneSplitPiece {n : ℕ} (hn : 2 ≤ n) {γ R₀ M : ℝ}
    (hγ : γ ∈ Ioc 0 1) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (a : ℝ) :
    IsLocallyStratifiedC1Gamma γ R₀ M U (hyperplaneSplitPiece U a) := by
  have hn_pos : 0 < n := by omega
  have h1o : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := one_mem _
  have hhead_one : ∀ x₀ z : EuclideanSpace ℝ (Fin n),
      EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z) =
        EuclideanGeometry.headCoord z - EuclideanGeometry.headCoord x₀ := by
    intro x₀ z
    rw [EuclideanGeometry.headCoord_toFrameCoords, EuclideanGeometry.frameFirstVec_one hn_pos,
      EuclideanGeometry.headCoord_apply_of_pos hn_pos,
      EuclideanGeometry.headCoord_apply_of_pos hn_pos, PiLp.inner_apply]
    simp [PiLp.single_apply]
  have habs_ball : ∀ x₀ z : EuclideanSpace ℝ (Fin n), ∀ r : ℝ, z ∈ ball x₀ r →
      |EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z)| < r := by
    intro x₀ z r hz
    exact (EuclideanGeometry.abs_headCoord_le_norm _).trans_lt
      ((EuclideanGeometry.norm_toFrameCoords_of_mem_orthogonalGroup h1o x₀ z).trans_lt
        (by rwa [mem_ball, dist_eq_norm] at hz))
  refine ⟨hn, hγ, hR₀, hM, hU, ?_, ?_, fun x₀ _ r _ hball ↦ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact Set.disjoint_left.mpr fun x hx0 hx1 ↦ not_lt_of_ge hx0.2 hx1.2
    · exact Set.disjoint_left.mpr fun x hx1 hx0 ↦ not_lt_of_ge hx0.2 hx1.2
    · exact False.elim (hij rfl)
  · ext x
    constructor
    · rw [mem_iUnion]
      rintro ⟨j, hj⟩
      fin_cases j <;> exact hj.1
    · intro hxU
      rw [mem_iUnion]
      rcases le_or_gt (EuclideanGeometry.headCoord x) a with hle | hgt
      · exact ⟨0, hxU, hle⟩
      · exact ⟨1, hxU, hgt⟩
  · let c := a - EuclideanGeometry.headCoord x₀
    by_cases hc_lo : c ≤ -r
    · refine ⟨1, one_mem _, 1, Nat.one_pos, fun _ ↦ 1, ![fun _ ↦ -r, fun _ ↦ r],
        fun i j _ ↦ Fin.ext (by omega), rfl, rfl,
        fun d ↦ by fin_cases d <;> exact isLocallyStratified_const_reg hM,
        ?_, ?_⟩
      · ext z
        constructor
        · rintro ⟨hzU, hzb⟩
          refine ⟨mem_iUnion.mpr ⟨0, hzU, ?_⟩, hzb⟩
          have hlt := (abs_lt.mp (habs_ball x₀ z r hzb)).1
          rw [hhead_one] at hlt
          dsimp [c] at hc_lo
          linarith
        · rintro ⟨hz_un, hzb⟩
          rcases mem_iUnion.mp hz_un with ⟨_, hzU, _⟩
          exact ⟨hzU, hzb⟩
      · intro d
        fin_cases d
        refine ⟨fun z hz ↦ ⟨⟨hball hz.1, ?_⟩, hz.1⟩, fun z hz ↦ ⟨hz.2, ?_, ?_⟩⟩
        · have hlt := (abs_lt.mp (habs_ball x₀ z r hz.1)).1
          rw [hhead_one] at hlt
          dsimp [c] at hc_lo
          linarith
        · simpa using (abs_lt.mp (habs_ball x₀ z r hz.2)).1.le
        · simpa using (abs_lt.mp (habs_ball x₀ z r hz.2)).2.le
    · push Not at hc_lo
      by_cases hc_hi : r ≤ c
      · refine ⟨1, one_mem _, 1, Nat.one_pos, fun _ ↦ 0, ![fun _ ↦ -r, fun _ ↦ r],
          fun i j _ ↦ Fin.ext (by omega), rfl, rfl,
          fun d ↦ by fin_cases d <;> exact isLocallyStratified_const_reg hM,
          ?_, ?_⟩
        · ext z
          constructor
          · rintro ⟨hzU, hzb⟩
            refine ⟨mem_iUnion.mpr ⟨0, hzU, ?_⟩, hzb⟩
            have hlt := (abs_lt.mp (habs_ball x₀ z r hzb)).2
            rw [hhead_one] at hlt
            dsimp [c] at hc_hi
            linarith
          · rintro ⟨hz_un, hzb⟩
            rcases mem_iUnion.mp hz_un with ⟨_, hzU, _⟩
            exact ⟨hzU, hzb⟩
        · intro d
          fin_cases d
          refine ⟨fun z hz ↦ ⟨⟨hball hz.1, ?_⟩, hz.1⟩, fun z hz ↦ ⟨hz.2, ?_, ?_⟩⟩
          · have hlt := (abs_lt.mp (habs_ball x₀ z r hz.1)).2
            rw [hhead_one] at hlt
            dsimp [c] at hc_hi
            linarith
          · simpa using (abs_lt.mp (habs_ball x₀ z r hz.2)).1.le
          · simpa using (abs_lt.mp (habs_ball x₀ z r hz.2)).2.le
      · push Not at hc_hi
        refine ⟨1, one_mem _, 2, by omega, id, ![fun _ ↦ -r, fun _ ↦ c, fun _ ↦ r],
          Function.injective_id, rfl, rfl,
          fun d ↦ by fin_cases d <;> exact isLocallyStratified_const_reg hM,
          ?_, ?_⟩
        · ext z
          constructor
          · rintro ⟨hzU, hzb⟩
            refine ⟨mem_iUnion.mpr ?_, hzb⟩
            rcases le_or_gt (EuclideanGeometry.headCoord z) a with hle | hgt
            · exact ⟨0, hzU, hle⟩
            · exact ⟨1, hzU, hgt⟩
          · rintro ⟨hz_un, hzb⟩
            rcases mem_iUnion.mp hz_un with ⟨j, hj⟩
            fin_cases j <;> exact ⟨hj.1, hzb⟩
        · intro d
          fin_cases d
          · refine ⟨fun z ⟨hzb, _, hlt⟩ ↦ ⟨⟨hball hzb, ?_⟩, hzb⟩,
              fun z ⟨⟨_, hle⟩, hzb⟩ ↦ ⟨hzb, ?_, ?_⟩⟩
            · change EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z) < c at hlt
              rw [hhead_one] at hlt
              dsimp [c] at hlt
              linarith
            · simpa using (abs_lt.mp (habs_ball x₀ z r hzb)).1.le
            · change EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z) ≤ c
              rw [hhead_one]
              dsimp [c]
              linarith
          · refine ⟨fun z ⟨hzb, hgt, _⟩ ↦ ⟨⟨hball hzb, ?_⟩, hzb⟩,
              fun z ⟨⟨_, hgt⟩, hzb⟩ ↦ ⟨hzb, ?_, ?_⟩⟩
            · change c < EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z) at hgt
              rw [hhead_one] at hgt
              dsimp [c] at hgt
              linarith
            · change c ≤ EuclideanGeometry.headCoord (EuclideanGeometry.toFrameCoords 1 x₀ z)
              rw [hhead_one]
              dsimp [c]
              linarith
            · simpa using (abs_lt.mp (habs_ball x₀ z r hzb)).2.le

end StratifiedDomain

/-! ### 4. Legendre vs. Rank-One Legendre–Hadamard Ellipticity and Weak Divergence Systems -/

section EllipticSystems

/-- **Strong Legendre uniform ellipticity** on `U ⊆ ℝⁿ` for a fourth-order coefficient tensor
`A_{ij}^{αβ}(x)` (`1 ≤ i, j ≤ N`, `1 ≤ α, β ≤ n`): coercivity on all full `N × n` matrices `ξ`
together with pointwise upper bound `|A_{ij}^{αβ}(x)| ≤ Lam` on `U`. -/
def IsStronglyLegendreElliptic {n N : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (lam Lam : ℝ)
    (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    (∀ x ∈ U, ∀ ξ : Fin N → Fin n → ℝ,
      lam * (∑ i, ∑ α, ξ i α ^ 2) ≤ ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ i α * ξ j β) ∧
    (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam)

/-- Unfolding equivalence for `IsStronglyLegendreElliptic`. -/
theorem isStronglyLegendreElliptic_def {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyLegendreElliptic U lam Lam A ↔
      0 < lam ∧ lam ≤ Lam ∧
        (∀ x ∈ U, ∀ ξ : Fin N → Fin n → ℝ,
          lam * (∑ i, ∑ α, ξ i α ^ 2) ≤ ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ i α * ξ j β) ∧
        (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam) :=
  Iff.rfl

@[simp, grind =]
theorem isStronglyLegendreElliptic_iff {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyLegendreElliptic U lam Lam A ↔
      0 < lam ∧ lam ≤ Lam ∧
        (∀ x ∈ U, ∀ ξ : Fin N → Fin n → ℝ,
          lam * (∑ i, ∑ α, ξ i α ^ 2) ≤ ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ i α * ξ j β) ∧
        (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam) :=
  Iff.rfl

/-- **Rank-one Legendre–Hadamard ellipticity** on `U ⊆ ℝⁿ`: coercivity restricted to rank-one
tensors `ξ_i^α = η_i ξ_α` (`ξ ∈ ℝⁿ`, `η ∈ ℝᴺ`), together with `|A_{ij}^{αβ}(x)| ≤ Lam` on `U`. -/
def IsRankOneLegendreHadamard {n N : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (lam Lam : ℝ)
    (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    (∀ x ∈ U, ∀ ξ : Fin n → ℝ, ∀ η : Fin N → ℝ,
      lam * (∑ α, ξ α ^ 2) * (∑ i, η i ^ 2) ≤
        ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ α * ξ β * η i * η j) ∧
    (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam)

/-- Unfolding equivalence for `IsRankOneLegendreHadamard`. -/
theorem isRankOneLegendreHadamard_def {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRankOneLegendreHadamard U lam Lam A ↔
      0 < lam ∧ lam ≤ Lam ∧
        (∀ x ∈ U, ∀ ξ : Fin n → ℝ, ∀ η : Fin N → ℝ,
          lam * (∑ α, ξ α ^ 2) * (∑ i, η i ^ 2) ≤
            ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ α * ξ β * η i * η j) ∧
        (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam) :=
  Iff.rfl

@[simp, grind =]
theorem isRankOneLegendreHadamard_iff {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRankOneLegendreHadamard U lam Lam A ↔
      0 < lam ∧ lam ≤ Lam ∧
        (∀ x ∈ U, ∀ ξ : Fin n → ℝ, ∀ η : Fin N → ℝ,
          lam * (∑ α, ξ α ^ 2) * (∑ i, η i ^ 2) ≤
            ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ α * ξ β * η i * η j) ∧
        (∀ i j α β, ∀ x ∈ U, |A i j α β x| ≤ Lam) :=
  Iff.rfl

/-- Subset monotonicity of `IsStronglyLegendreElliptic`. -/
theorem IsStronglyLegendreElliptic.mono_set {n N : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsStronglyLegendreElliptic U lam Lam A) (hVU : V ⊆ U) :
    IsStronglyLegendreElliptic V lam Lam A :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2.1 x (hVU hx), fun i j α β x hx ↦ h.2.2.2 i j α β x (hVU hx)⟩

/-- Subset monotonicity of `IsRankOneLegendreHadamard`. -/
theorem IsRankOneLegendreHadamard.mono_set {n N : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {lam Lam : ℝ} {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRankOneLegendreHadamard U lam Lam A) (hVU : V ⊆ U) :
    IsRankOneLegendreHadamard V lam Lam A :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2.1 x (hVU hx), fun i j α β x hx ↦ h.2.2.2 i j α β x (hVU hx)⟩

/-- Strong Legendre ellipticity always implies rank-one Legendre–Hadamard ellipticity with the
same constants `(lam, Lam)`. -/
theorem IsStronglyLegendreElliptic.toRankOneLegendreHadamard {n N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {lam Lam : ℝ}
    {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsStronglyLegendreElliptic U lam Lam A) :
    IsRankOneLegendreHadamard U lam Lam A := by
  refine ⟨h.1, h.2.1, fun x hx ξ η ↦ ?_, h.2.2.2⟩
  have hspec := h.2.2.1 x hx (fun i α ↦ η i * ξ α)
  have hlhs : lam * (∑ α, ξ α ^ 2) * (∑ i, η i ^ 2) =
      lam * ∑ i, ∑ α, (η i * ξ α) ^ 2 := by
    rw [mul_assoc, mul_comm (∑ α, ξ α ^ 2), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hrhs : (∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * (η i * ξ α) * (η j * ξ β)) =
      ∑ i, ∑ j, ∑ α, ∑ β, A i j α β x * ξ α * ξ β * η i * η j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hlhs, ← hrhs]
  exact hspec

/-- For scalar equations (`N = 1`), strong Legendre ellipticity and rank-one Legendre–Hadamard
ellipticity are equivalent, because every `1 × n` matrix is a rank-one tensor. -/
theorem isStronglyLegendreElliptic_iff_rankOne_of_scalar {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {lam Lam : ℝ}
    {A : Fin 1 → Fin 1 → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyLegendreElliptic U lam Lam A ↔ IsRankOneLegendreHadamard U lam Lam A := by
  refine ⟨IsStronglyLegendreElliptic.toRankOneLegendreHadamard, fun h ↦
    ⟨h.1, h.2.1, fun x hx ξ ↦ ?_, h.2.2.2⟩⟩
  have hspec := h.2.2.1 x hx (ξ 0) (fun _ ↦ 1)
  simpa using hspec

/-- Constant decoupled Laplace identity tensor `A_{ij}^{αβ}(x) = δ_{ij} δ_{αβ}`. -/
def identityEllipticTensor (n N : ℕ) :
    Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun i j α β _ ↦ if i = j ∧ α = β then 1 else 0

@[simp, grind =]
theorem identityEllipticTensor_apply (n N : ℕ) (i j : Fin N) (α β : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    identityEllipticTensor n N i j α β x = if i = j ∧ α = β then 1 else 0 := by
  rfl

/-- The identity tensor `identityEllipticTensor n N` is strongly Legendre elliptic on every subset
`U ⊆ ℝⁿ` with constants `lam = 1` and `Lam = 1`. -/
theorem isStronglyLegendreElliptic_identityEllipticTensor (n N : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsStronglyLegendreElliptic U 1 1 (identityEllipticTensor n N) := by
  refine ⟨zero_lt_one, le_rfl, fun x _ ξ ↦ ?_, fun i j α β x _ ↦ ?_⟩
  · rw [one_mul]
    have hsum : (∑ i, ∑ j, ∑ α, ∑ β,
        identityEllipticTensor n N i j α β x * ξ i α * ξ j β) =
        ∑ i, ∑ α, ξ i α ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single α]
        · simp [sq]
        · intro β _ hβα
          simp [Ne.symm hβα]
        · intro hα
          exact False.elim (hα (Finset.mem_univ α))
      · intro j _ hji
        refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
        simp [Ne.symm hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum]
  · simp only [identityEllipticTensor_apply]
    split_ifs <;> norm_num

/-- **Guarded weak divergence-form elliptic system solution** for
`∂_α (A_{ij}^{αβ} ∂_β u^j) = h_i + ∂_β g_i^β` on an open set `U ⊆ ℝⁿ`, with components
`u : Fin N → TauCeti.W1p volume U 2`. Both pairing integrands are explicitly required to be
Bochner integrable on `U` against every smooth compactly supported test function `φ ∈ 𝓓(U, ℝ)`. -/
def IsWeakDivergenceSystemSolution {n N : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : Fin N → TauCeti.W1p volume U 2) : Prop :=
  ∀ (i : Fin N) (φ : 𝓓(U, ℝ)),
    Integrable
      (fun x ↦ ∑ α : Fin n,
        (∑ j : Fin N, ∑ β : Fin n, A i j α β x * TauCeti.W1p.gradient (u j) x β) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
    Integrable
      (fun x ↦ -(h i x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) +
        ∑ β : Fin n, g i β x *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single β 1))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ α : Fin n,
        (∑ j : Fin N, ∑ β : Fin n, A i j α β x * TauCeti.W1p.gradient (u j) x β) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1) =
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      (-(h i x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) +
        ∑ β : Fin n, g i β x *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single β 1))

/-- Unfolding equivalence for `IsWeakDivergenceSystemSolution`. -/
theorem isWeakDivergenceSystemSolution_def {n N : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : Fin N → TauCeti.W1p volume U 2} :
    IsWeakDivergenceSystemSolution U A h g u ↔
      ∀ (i : Fin N) (φ : 𝓓(U, ℝ)),
        Integrable
          (fun x ↦ ∑ α : Fin n,
            (∑ j : Fin N, ∑ β : Fin n, A i j α β x * TauCeti.W1p.gradient (u j) x β) *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1))
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
        Integrable
          (fun x ↦ -(h i x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) +
            ∑ β : Fin n, g i β x *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single β 1))
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ∑ α : Fin n,
            (∑ j : Fin N, ∑ β : Fin n, A i j α β x * TauCeti.W1p.gradient (u j) x β) *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1) =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          (-(h i x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) +
            ∑ β : Fin n, g i β x *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single β 1)) :=
  Iff.rfl

@[simp]
theorem isWeakDivergenceSystemSolution_zero {n N : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (A : Fin N → Fin N → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeakDivergenceSystemSolution U A 0 0 0 := by
  have hgrad0 :
      ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
        (0 : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) x = 0 :=
    Lp.coeFn_zero _ _ _
  intro i φ
  have hlhs_ae :
      (fun x ↦ ∑ α : Fin n,
        (∑ j : Fin N, ∑ β : Fin n,
          A i j α β x * TauCeti.W1p.gradient ((0 : Fin N → TauCeti.W1p volume U 2) j) x β) *
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single α 1)) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    filter_upwards [hgrad0] with x hx
    simp_rw [Pi.zero_apply, map_zero, hx]
    simp
  refine ⟨integrable_zero _ _ _ |>.congr hlhs_ae.symm, by simp, ?_⟩
  rw [integral_congr_ae hlhs_ae]
  simp

end EllipticSystems

end EllipticPDE

end
