module

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Remote
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.RateDistortion.CodingTheoremExtra
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Disjointed
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Operational Euclidean Rate–Distortion Theory and Coupling Achievability

Operational block codes (`InformationTheory.RateDistortionCode` from
`PaperLib.InformationTheory.RateDistortion.Remote`), normalized mean-squared-error (MSE)
distortion, and operational rate–distortion functions on real inner product spaces $E$, together
with additivity of mutual information for independent product couplings, the Donsker–Varadhan
proof of the scalar Gaussian rate–distortion converse, finite-alphabet coupling-to-block-code
achievability via `PaperLib.InformationTheory.RateDistortion.CodingTheoremExtra` and block
tiling, and finite-cell quantization coupling achievability on finite-dimensional spaces.

## Main declarations

- `InformationTheory.euclideanBlockMSE`, `InformationTheory.euclideanBlockMSE_def`,
  `InformationTheory.euclideanBlockMSE_nonneg`,
  `InformationTheory.integrable_euclideanBlockMSE_coord`,
  `InformationTheory.euclideanBlockMSE_eq_sum`:
  normalized per-dimension expected MSE of measurable deterministic `(m, M)` block codes
  `InformationTheory.RateDistortionCode E E m M` under product laws, and coordinate decomposition.
- `InformationTheory.IsAchievableEuclideanRDRate`,
  `InformationTheory.isAchievableEuclideanRDRate_def`,
  `InformationTheory.isAchievableEuclideanRDRate_iff`,
  `InformationTheory.IsAchievableEuclideanRDRate.mono`,
  `InformationTheory.IsAchievableEuclideanRDRate.of_forall_add`,
  `InformationTheory.operationalEuclideanRD`, `InformationTheory.operationalEuclideanRD_def`,
  `InformationTheory.operationalEuclideanRD_antitone`,
  `InformationTheory.operationalEuclideanRD_le_of_isAchievableEuclideanRDRate`,
  `InformationTheory.le_operationalEuclideanRD`,
  `InformationTheory.operationalEuclideanRD_le_of_forall_add`:
  operational Euclidean rate–distortion function $R_{\mathrm{op}}(P, D)$ and diagonalization
  across $(D + \delta, R + \delta)$ tolerances.
- `InformationTheory.mutualInfo_pi_prod_eq_sum`:
  additivity of mutual information across independent product couplings.
- `InformationTheory.ennreal_ofReal_half_log_div_le_mutualInfo_gaussianReal`,
  `InformationTheory.half_log_div_le_toReal_mutualInfo_gaussianReal`:
  scalar Gaussian rate–distortion converse
  $\frac{1}{2}\max(0, \log(v / d)) \le I(X; Y)$ via
  `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`.
- `InformationTheory.exists_rateDistortionCode_seq_of_finite_coupling`:
  finite-alphabet coupling-to-block-code achievability on `RateDistortionCode` via
  `CodingTheoremExtra` and block tiling.
- `InformationTheory.isAchievableEuclideanRDRate_of_coupling`,
  `InformationTheory.operationalEuclideanRD_le_of_coupling`:
  achievability of $(D, R)$ from any single-letter coupling $\gamma$ with finite second moments,
  per-dimension MSE at most $D$, and mutual information at most $(\dim E)(\ln 2) R$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Operational Euclidean block codes and diagonalization -/

section OperationalDefinitions

variable {E : Type*}

private lemma measurable_comp_rateDistortionCode [MeasurableSpace E] {m M : ℕ}
    (C : RateDistortionCode E E m M) : Measurable (C.decoder ∘ C.encoder) :=
  (Measurable.of_discrete).comp C.measurable_encoder

/-- Expected per-dimension mean-squared error (NMSE) of a block code `C` on an i.i.d. source `P^⊗m`
on `E`:
`∫ x, (∑ t : Fin m, ‖x t - C.decoder (C.encoder x) t‖ ^ 2) / (m * finrank ℝ E) ∂P^⊗m`.
Evaluates to `0` when `m = 0` or `Module.finrank ℝ E = 0`. -/
@[expose] def euclideanBlockMSE [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) {m M : ℕ} (C : RateDistortionCode E E m M) : ℝ :=
  ∫ x : Fin m → E,
    (∑ t : Fin m, ‖x t - C.decoder (C.encoder x) t‖ ^ 2) /
      ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ∂(Measure.pi fun _ : Fin m ↦ P)

/-- Definitional unfolding of `euclideanBlockMSE`. -/
lemma euclideanBlockMSE_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) {m M : ℕ} (C : RateDistortionCode E E m M) :
    euclideanBlockMSE P C =
      ∫ x : Fin m → E,
        (∑ t : Fin m, ‖x t - C.decoder (C.encoder x) t‖ ^ 2) /
          ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ∂(Measure.pi fun _ : Fin m ↦ P) := rfl

/-- Nonnegativity of `euclideanBlockMSE`. -/
theorem euclideanBlockMSE_nonneg [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (P : Measure E) {m M : ℕ} (C : RateDistortionCode E E m M) :
    0 ≤ euclideanBlockMSE P C :=
  integral_nonneg fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Coordinate squared error `x ↦ ‖x t - C.decoder (C.encoder x) t‖ ^ 2` is integrable under the
product measure `P^⊗m` whenever `MemLp id 2 P`. -/
theorem integrable_euclideanBlockMSE_coord [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure E} [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {m M : ℕ}
    (C : RateDistortionCode E E m M) (t : Fin m) :
    Integrable (fun x : Fin m → E ↦ ‖x t - C.decoder (C.encoder x) t‖ ^ 2)
      (Measure.pi fun _ : Fin m ↦ P) := by
  let Pm : Measure (Fin m → E) := Measure.pi fun _ : Fin m ↦ P
  have hm_nonempty : Nonempty (Fin M) := by
    obtain ⟨x₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure Pm
    exact ⟨C.encoder x₀⟩
  let B : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin M ↦ ‖C.decoder k t‖
  have hB_le : ∀ x : Fin m → E, ‖C.decoder (C.encoder x) t‖ ≤ B := fun x ↦
    Finset.le_sup' (fun k : Fin M ↦ ‖C.decoder k t‖) (Finset.mem_univ (C.encoder x))
  have hcoord : MemLp (fun x : Fin m → E ↦ x t) 2 Pm :=
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ P) t)
  have hx2 : Integrable (fun x : Fin m → E ↦ ‖x t‖ ^ 2) Pm :=
    (memLp_two_iff_integrable_sq_norm hcoord.aestronglyMeasurable).mp hcoord
  have hdom : Integrable (fun x : Fin m → E ↦ 2 * ‖x t‖ ^ 2 + 2 * B ^ 2) Pm :=
    (hx2.const_mul 2).add (integrable_const (2 * B ^ 2))
  have hmeas : Measurable fun x : Fin m → E ↦ ‖x t - C.decoder (C.encoder x) t‖ ^ 2 := by
    have h1 : Measurable fun x : Fin m → E ↦ x t := measurable_pi_apply t
    have h2' : Measurable fun x : Fin m → E ↦ C.decoder (C.encoder x) t :=
      (measurable_pi_apply t).comp (measurable_comp_rateDistortionCode C)
    exact ((h1.sub h2').norm).pow_const 2
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have htri : ‖x t - C.decoder (C.encoder x) t‖ ≤ ‖x t‖ + B :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hB_le x))
  have hsq : ‖x t - C.decoder (C.encoder x) t‖ ^ 2 ≤ (‖x t‖ + B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq.trans (by nlinarith [sq_nonneg (‖x t‖ - B)])

/-- Coordinate sum decomposition of `euclideanBlockMSE` when `MemLp id 2 P`. -/
theorem euclideanBlockMSE_eq_sum [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure E} [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {m M : ℕ}
    (C : RateDistortionCode E E m M) :
    euclideanBlockMSE P C =
      ((m : ℝ) * (Module.finrank ℝ E : ℝ))⁻¹ *
        ∑ t : Fin m, ∫ x : Fin m → E, ‖x t - C.decoder (C.encoder x) t‖ ^ 2
          ∂(Measure.pi fun _ : Fin m ↦ P) := by
  rw [euclideanBlockMSE_def]
  simp_rw [div_eq_inv_mul, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_euclideanBlockMSE_coord h2 C t]

/-- A rate `R ≥ 0` (in bits per source dimension) is operationally achievable at normalized MSE
threshold `D` for source `P` on `E` if there exist measurable block codes `(M m, C m)` with
`1 ≤ M m` (`m ≥ 1`), `limsup (log₂ (M m) / (m * finrank ℝ E)) ≤ R`, and
`limsup euclideanBlockMSE P (C m) ≤ D`. -/
@[expose] def IsAchievableEuclideanRDRate [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (D R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ m, RateDistortionCode E E m (M m)),
    (∀ m, 1 ≤ m → 1 ≤ M m) ∧
    (∀ ε > 0, ∀ᶠ m in Filter.atTop,
      Real.logb 2 (M m) / ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ≤ R + ε) ∧
    (∀ ε > 0, ∀ᶠ m in Filter.atTop, euclideanBlockMSE P (C m) ≤ D + ε)

/-- Definitional unfolding of `IsAchievableEuclideanRDRate`. -/
lemma isAchievableEuclideanRDRate_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (D R : ℝ) :
    IsAchievableEuclideanRDRate P D R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ m, RateDistortionCode E E m (M m)),
        (∀ m, 1 ≤ m → 1 ≤ M m) ∧
        (∀ ε > 0, ∀ᶠ m in Filter.atTop,
          Real.logb 2 (M m) / ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ≤ R + ε) ∧
        (∀ ε > 0, ∀ᶠ m in Filter.atTop, euclideanBlockMSE P (C m) ≤ D + ε)) := rfl

/-- Equivalence characterization of `IsAchievableEuclideanRDRate`. -/
@[simp, grind =]
theorem isAchievableEuclideanRDRate_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {P : Measure E} {D R : ℝ} :
    IsAchievableEuclideanRDRate P D R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ m, RateDistortionCode E E m (M m)),
        (∀ m, 1 ≤ m → 1 ≤ M m) ∧
        (∀ ε > 0, ∀ᶠ m in Filter.atTop,
          Real.logb 2 (M m) / ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ≤ R + ε) ∧
        (∀ ε > 0, ∀ᶠ m in Filter.atTop, euclideanBlockMSE P (C m) ≤ D + ε) := Iff.rfl

/-- Monotonicity of `IsAchievableEuclideanRDRate` in `(D, R)`. -/
theorem IsAchievableEuclideanRDRate.mono [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {P : Measure E} {D₁ D₂ R₁ R₂ : ℝ} (hD : D₁ ≤ D₂) (hR : R₁ ≤ R₂)
    (h : IsAchievableEuclideanRDRate P D₁ R₁) :
    IsAchievableEuclideanRDRate P D₂ R₂ := by
  obtain ⟨hR1, M, C, hM, hrate, hdist⟩ := h
  refine ⟨hR1.trans hR, M, C, hM, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (hrate ε hε).mono fun m hm ↦ hm.trans (by linarith)
  · exact (hdist ε hε).mono fun m hm ↦ hm.trans (by linarith)

/-- Diagonalization of a family of achievable `(D + 1/(k+1), R + 1/(k+1))` codes into a single
sequence achieving `(D, R)`. -/
theorem IsAchievableEuclideanRDRate.of_forall_add [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {P : Measure E} {D R : ℝ} (hR0 : 0 ≤ R)
    (h : ∀ k : ℕ,
      IsAchievableEuclideanRDRate P (D + 1 / ((k : ℝ) + 1)) (R + 1 / ((k : ℝ) + 1))) :
    IsAchievableEuclideanRDRate P D R := by
  classical
  have hex : ∀ k : ℕ, ∃ (Mk : ℕ → ℕ) (Ck : ∀ m, RateDistortionCode E E m (Mk m)) (n0 : ℕ),
      (∀ m, 1 ≤ m → 1 ≤ Mk m) ∧ 1 ≤ n0 ∧
      (∀ m, n0 ≤ m →
        Real.logb 2 (Mk m) / ((m : ℝ) * (Module.finrank ℝ E : ℝ)) ≤
          R + 1 / ((k : ℝ) + 1) ∧
        euclideanBlockMSE P (Ck m) ≤ D + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨_, Mk, Ck, hM, hrate, hdist⟩ := h (2 * k + 1)
    have hε_pos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp (hrate _ hε_pos)
    obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.mp (hdist _ hε_pos)
    have heq : 1 / ((↑(2 * k + 1) : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      push_cast; field_simp; ring
    refine ⟨Mk, Ck, max 1 (max n1 n2), hM, le_max_left 1 _, fun m hm ↦ ?_⟩
    have hm1 : n1 ≤ m := (le_max_left n1 n2).trans ((le_max_right 1 _).trans hm)
    have hm2 : n2 ≤ m := (le_max_right n1 n2).trans ((le_max_right 1 _).trans hm)
    exact ⟨(hn1 m hm1).trans_eq (by linarith), (hn2 m hm2).trans_eq (by linarith)⟩
  choose Mk Ck n0 hM hn0 hbound using hex
  let N : ℕ → ℕ := Nat.rec (n0 0) fun k prev ↦ max (prev + 1) (n0 (k + 1))
  have hN_ge_n0 : ∀ k, n0 k ≤ N k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left (N k + 1) (n0 (k + 1)))
  have hle_N : ∀ k, k ≤ N k := fun k ↦ hN_strict.id_le k
  let s : ℕ → Finset ℕ := fun m ↦
    @Finset.filter ℕ (fun k ↦ N k ≤ m) (fun k ↦ Nat.decLe (N k) m) (Finset.range (m + 1))
  let idx : ℕ → ℕ := fun m ↦ if hs : (s m).Nonempty then (s m).max' hs else 0
  have hidx_bound : ∀ m, N 0 ≤ m → N (idx m) ≤ m ∧ ∀ k, N k ≤ m → k ≤ idx m := by
    intro m hm0
    have h0_mem : 0 ∈ s m :=
      @Finset.mem_filter ℕ (fun k ↦ N k ≤ m) (fun k ↦ Nat.decLe (N k) m)
        (Finset.range (m + 1)) 0 |>.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m), hm0⟩
    have hs : (s m).Nonempty := ⟨0, h0_mem⟩
    have hidx_eq : idx m = (s m).max' hs := by dsimp only [idx]; split_ifs; rfl
    have hmem : idx m ∈ s m := hidx_eq ▸ Finset.max'_mem (s m) hs
    have hmem_le :=
      (@Finset.mem_filter ℕ (fun k ↦ N k ≤ m) (fun k ↦ Nat.decLe (N k) m)
        (Finset.range (m + 1)) (idx m)).mp hmem
    refine ⟨hmem_le.2, fun k hk ↦ ?_⟩
    have hk_range : k ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hle_N k).trans hk))
    have hk_mem : k ∈ s m :=
      (@Finset.mem_filter ℕ (fun j ↦ N j ≤ m) (fun j ↦ Nat.decLe (N j) m)
        (Finset.range (m + 1)) k).mpr ⟨hk_range, hk⟩
    exact hidx_eq ▸ Finset.le_max' (s m) k hk_mem
  let M : ℕ → ℕ := fun m ↦ Mk (idx m) m
  let C : ∀ m, RateDistortionCode E E m (M m) := fun m ↦ Ck (idx m) m
  refine ⟨hR0, M, C, fun m hm ↦ hM (idx m) m hm, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max (N 0) (N K), fun m hm ↦ ?_⟩
    have hm0 : N 0 ≤ m := (le_max_left _ _).trans hm
    have hmK : N K ≤ m := (le_max_right _ _).trans hm
    obtain ⟨hN_le, hmax⟩ := hidx_bound m hm0
    have hK_le : K ≤ idx m := hmax K hmK
    have hm_n0 : n0 (idx m) ≤ m := (hN_ge_n0 (idx m)).trans hN_le
    have hinv : (1 : ℝ) / ((idx m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hK_le)
    exact (hbound (idx m) m hm_n0).1.trans (by linarith)
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max (N 0) (N K), fun m hm ↦ ?_⟩
    have hm0 : N 0 ≤ m := (le_max_left _ _).trans hm
    have hmK : N K ≤ m := (le_max_right _ _).trans hm
    obtain ⟨hN_le, hmax⟩ := hidx_bound m hm0
    have hK_le : K ≤ idx m := hmax K hmK
    have hm_n0 : n0 (idx m) ≤ m := (hN_ge_n0 (idx m)).trans hN_le
    have hinv : (1 : ℝ) / ((idx m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hK_le)
    exact (hbound (idx m) m hm_n0).2.trans (by linarith)

/-- Extended-real operational Euclidean rate–distortion function $R_{\mathrm{op}}(P, D)$ (in bits
per source dimension): the infimum of `ENNReal.ofReal R` over all achievable rates `R` at MSE
threshold `D`. -/
@[expose] def operationalEuclideanRD [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (D : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ R : ℝ, IsAchievableEuclideanRDRate P D R ∧ r = ENNReal.ofReal R}

/-- Definitional unfolding of `operationalEuclideanRD`. -/
lemma operationalEuclideanRD_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) (D : ℝ) :
    operationalEuclideanRD P D =
      sInf {r : ℝ≥0∞ | ∃ R : ℝ, IsAchievableEuclideanRDRate P D R ∧ r = ENNReal.ofReal R} := rfl

/-- `operationalEuclideanRD P` is antitone in the distortion threshold `D`. -/
theorem operationalEuclideanRD_antitone [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (P : Measure E) :
    Antitone (operationalEuclideanRD P) := fun _ _ hD ↦
  sInf_le_sInf fun _ ⟨R, hR, hr⟩ ↦ ⟨R, hR.mono hD le_rfl, hr⟩

/-- Any operationally achievable rate `R` upper-bounds `operationalEuclideanRD P D`. -/
theorem operationalEuclideanRD_le_of_isAchievableEuclideanRDRate [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {P : Measure E} {D R : ℝ}
    (h : IsAchievableEuclideanRDRate P D R) :
    operationalEuclideanRD P D ≤ ENNReal.ofReal R :=
  sInf_le ⟨R, h, rfl⟩

/-- Lower-bound criterion for `operationalEuclideanRD P D`. -/
theorem le_operationalEuclideanRD [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {P : Measure E} {D : ℝ} {r : ℝ≥0∞}
    (hr : ∀ R : ℝ, IsAchievableEuclideanRDRate P D R → r ≤ ENNReal.ofReal R) :
    r ≤ operationalEuclideanRD P D :=
  le_sInf fun _ ⟨R, hR, h⟩ ↦ h ▸ hr R hR

/-- Right-continuity criterion: if `operationalEuclideanRD P (D + δ) ≤ ENNReal.ofReal (R + δ)` for
every `δ > 0` (`R ≥ 0`), then `IsAchievableEuclideanRDRate P D R` and
`operationalEuclideanRD P D ≤ ENNReal.ofReal R`. -/
theorem operationalEuclideanRD_le_of_forall_add [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {P : Measure E} {D R : ℝ} (hR0 : 0 ≤ R)
    (h : ∀ δ > 0, operationalEuclideanRD P (D + δ) ≤ ENNReal.ofReal (R + δ)) :
    operationalEuclideanRD P D ≤ ENNReal.ofReal R := by
  have hach : IsAchievableEuclideanRDRate P D R := by
    refine IsAchievableEuclideanRDRate.of_forall_add hR0 fun k ↦ ?_
    set δ : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hlt : operationalEuclideanRD P (D + δ) < ENNReal.ofReal (R + 2 * δ) :=
      (h δ hδ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    obtain ⟨r, ⟨R', hR', rfl⟩, hr_lt⟩ := sInf_lt_iff.mp hlt
    have hR'_lt : R' < R + 2 * δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hr_lt
    have h2δ : 2 * δ = 1 / ((k : ℝ) + 1) := by dsimp [δ]; field_simp
    exact hR'.mono (by linarith) (h2δ ▸ hR'_lt.le)
  exact operationalEuclideanRD_le_of_isAchievableEuclideanRDRate hach

end OperationalDefinitions

/-! ### 2. Additivity of mutual information for product couplings -/

section ProductMutualInfo

/-- Additivity of mutual information across independent product couplings on finite products:
if `γ i` are probability measures on `α i × β i`, pushing `Measure.pi γ` along
`z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)` yields mutual information `∑ i, mutualInfo (γ i)`. -/
theorem mutualInfo_pi_prod_eq_sum {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (γ : ∀ i : ι, Measure (α i × β i)) [∀ i, IsProbabilityMeasure (γ i)] :
    mutualInfo ((Measure.pi γ).map fun z : ∀ i, α i × β i ↦
        (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
      ∑ i : ι, mutualInfo (γ i) := by
  let e : (∀ i : ι, α i × β i) ≃ᵐ (∀ i : ι, α i) × (∀ i : ι, β i) :=
    { toEquiv :=
        { toFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
          invFun := fun p i ↦ (p.1 i, p.2 i)
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      measurable_toFun :=
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun := measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd) }
  let ρ := (Measure.pi γ).map e
  have hfst : ρ.fst = Measure.pi fun i ↦ (γ i).fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    exact Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
  have hsnd : ρ.snd = Measure.pi fun i ↦ (γ i).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd e.measurable]
    exact Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable
  have hprod_symm :
      ((Measure.pi fun i ↦ (γ i).fst).prod (Measure.pi fun i ↦ (γ i).snd)).map e.symm =
        Measure.pi fun i ↦ (γ i).fst.prod (γ i).snd := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hs_prod : MeasurableSet (e.symm ⁻¹' Set.univ.pi s) :=
      e.symm.measurable (MeasurableSet.univ_pi hs)
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), Measure.prod_apply hs_prod]
    have hpre : ∀ x : ∀ i, α i,
        Prod.mk x ⁻¹' (e.symm ⁻¹' Set.univ.pi s) =
          Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i := fun x ↦ by
      ext y; simp [e]
    simp_rw [hpre]
    have hpi : ∀ x : ∀ i, α i,
        (Measure.pi fun i ↦ (γ i).snd) (Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i) =
          ∏ i : ι, (γ i).snd (Prod.mk (x i) ⁻¹' s i) := fun x ↦
      Measure.pi_pi (fun i ↦ (γ i).snd) _
    simp_rw [hpi]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun i ↦ (γ i).fst)
      fun i ↦ measurable_measure_prodMk_left (hs i)]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm
  have hprod_map : ρ.fst.prod ρ.snd = (Measure.pi fun i ↦ (γ i).fst.prod (γ i).snd).map e := by
    rw [hfst, hsnd, ← hprod_symm, Measure.map_map e.measurable e.symm.measurable]
    have hid : (e ∘ e.symm : (∀ i, α i) × (∀ i, β i) → (∀ i, α i) × (∀ i, β i)) = id := by
      ext p <;> rfl
    rw [hid, Measure.map_id]
  rw [mutualInfo_def]
  change klDiv ((Measure.pi γ).map e) (ρ.fst.prod ρ.snd) = _
  rw [hprod_map]
  have hkl_eq : klDiv ((Measure.pi γ).map e)
      ((Measure.pi fun i ↦ (γ i).fst.prod (γ i).snd).map e) =
      klDiv (Measure.pi γ) (Measure.pi fun i ↦ (γ i).fst.prod (γ i).snd) := by
    refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
    have h := klDiv_map_le ((Measure.pi γ).map e)
      ((Measure.pi fun i ↦ (γ i).fst.prod (γ i).snd).map e) e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  rw [hkl_eq, klDiv_pi_eq_multiInfo_add_sum (Measure.pi γ)
      (fun i ↦ (γ i).fst.prod (γ i).snd), multiInfo_pi, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval γ i).map_eq, mutualInfo_def]

end ProductMutualInfo

/-! ### 3. Scalar Gaussian rate–distortion converse via Donsker–Varadhan -/

section ScalarGaussianConverse

private lemma gaussianReal_eq_withDensity_gaussianPDF (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = volume.withDensity (gaussianPDF m v) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [gaussianReal_apply m hv s, withDensity_apply (gaussianPDF m v) hs]

private lemma integrable_sub_const_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m v) ∧
      ∫ x : ℝ, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
  have hmem : MemLp (fun x : ℝ ↦ x - m) 2 (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)
  have hint : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m v) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hvar : ∫ x : ℝ, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    have hm : (gaussianReal m v)[id] = m := integral_id_gaussianReal
    have hv' := variance_eq_integral (μ := gaussianReal m v) measurable_id.aemeasurable
    rw [variance_id_gaussianReal, hm] at hv'
    exact hv'.symm
  exact ⟨hint, hvar⟩

/-- **Scalar Gaussian rate–distortion lower bound** (in nats): for any probability coupling
`γ : Measure (ℝ × ℝ)` with first marginal `gaussianReal m v` (`v ≠ 0`) and finite second-moment
error `∫ z, (z.1 - z.2) ^ 2 ∂γ ≤ d` (`d > 0`),
`ENNReal.ofReal (2⁻¹ * max 0 (Real.log (v / d))) ≤ mutualInfo γ`. -/
theorem ennreal_ofReal_half_log_div_le_mutualInfo_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] (hfst : γ.fst = gaussianReal m v)
    (hint : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) γ) {d : ℝ} (hd : 0 < d)
    (hmse : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂γ ≤ d) :
    ENNReal.ofReal (2⁻¹ * max 0 (Real.log ((v : ℝ) / d))) ≤ mutualInfo γ := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rcases le_or_gt (v : ℝ) d with hle | hlt
  · have hnp : Real.log ((v : ℝ) / d) ≤ 0 :=
      Real.log_nonpos (div_nonneg hv_pos.le hd.le) ((div_le_one hd).mpr hle)
    rw [max_eq_left hnp, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hpos_log : 0 ≤ Real.log ((v : ℝ) / d) :=
      Real.log_nonneg ((one_le_div hd).mpr hlt.le)
    rw [max_eq_right hpos_log]
    let f : ℝ × ℝ → ℝ := fun z ↦
      2⁻¹ * Real.log ((v : ℝ) / d) - (z.1 - z.2) ^ 2 / (2 * d) + (z.1 - m) ^ 2 / (2 * (v : ℝ))
    have hf_meas : Measurable f := by
      refine ((measurable_const.sub (((measurable_fst.sub measurable_snd).pow_const 2).div_const
        (2 * d))).add (((measurable_fst.sub measurable_const).pow_const 2).div_const
        (2 * (v : ℝ))))
    obtain ⟨hgm_int, hgm_val⟩ := integrable_sub_const_sq_gaussianReal m v
    have hfst_sq_int : Integrable (fun z : ℝ × ℝ ↦ (z.1 - m) ^ 2) γ := by
      have hm_eq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) γ.fst := hfst.symm ▸ hgm_int
      exact (integrable_map_measure hm_eq.aestronglyMeasurable
        measurable_fst.aemeasurable).mp hm_eq
    have hf_int : Integrable f γ :=
      ((integrable_const _).sub (hint.div_const (2 * d))).add (hfst_sq_int.div_const (2 * (v : ℝ)))
    have hfst_sq_val : ∫ z : ℝ × ℝ, (z.1 - m) ^ 2 ∂γ = (v : ℝ) := by
      have hgm_aesm : AEStronglyMeasurable (fun x : ℝ ↦ (x - m) ^ 2) γ.fst :=
        hfst.symm ▸ hgm_int.aestronglyMeasurable
      have hmap : ∫ x : ℝ, (x - m) ^ 2 ∂γ.fst = ∫ z : ℝ × ℝ, (z.1 - m) ^ 2 ∂γ :=
        integral_map measurable_fst.aemeasurable hgm_aesm
      rw [← hmap, hfst, hgm_val]
    have hf_integral_ge : 2⁻¹ * Real.log ((v : ℝ) / d) ≤ ∫ z : ℝ × ℝ, f z ∂γ := by
      have hsub : Integrable (fun z : ℝ × ℝ ↦
          2⁻¹ * Real.log ((v : ℝ) / d) - (z.1 - z.2) ^ 2 / (2 * d)) γ :=
        (integrable_const _).sub (hint.div_const (2 * d))
      have hdiv_int := hfst_sq_int.div_const (2 * (v : ℝ))
      dsimp only [f]
      rw [integral_add hsub hdiv_int, integral_sub (integrable_const _) (hint.div_const (2 * d)),
        integral_const, probReal_univ, one_smul, integral_div, integral_div, hfst_sq_val]
      have h1 : (∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂γ) / (2 * d) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : (v : ℝ) / (2 * (v : ℝ)) = 1 / 2 := by field_simp [hv_pos.ne']
      linarith
    have hprod_exp_eq : ∀ x y : ℝ,
        gaussianPDFReal m v x * Real.exp (f (x, y)) = gaussianPDFReal y d.toNNReal x := by
      intro x y
      rw [gaussianPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal d hd.le]
      have hexp_log : Real.exp (2⁻¹ * Real.log ((v : ℝ) / d)) = Real.sqrt ((v : ℝ) / d) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hv_pos hd), Real.sqrt_eq_rpow, one_div]
      have hsqrt_eq : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.sqrt ((v : ℝ) / d) =
          (Real.sqrt (2 * Real.pi * d))⁻¹ := by
        have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        rw [Real.sqrt_div hv_pos.le, Real.sqrt_mul h2pi_nn (v : ℝ), Real.sqrt_mul h2pi_nn d]
        have hv_s : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
        have hd_s : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
        have h2pi_s : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hv_s, hd_s, h2pi_s]
      have hexp_sum :
          -(x - m) ^ 2 / (2 * (v : ℝ)) + f (x, y) =
            2⁻¹ * Real.log ((v : ℝ) / d) + (-(x - y) ^ 2 / (2 * d)) := by
        dsimp only [f]; ring
      calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) *
            Real.exp (f (x, y))
          = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)) + f (x, y)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
              (Real.sqrt ((v : ℝ) / d) * Real.exp (-(x - y) ^ 2 / (2 * d))) := by
            rw [hexp_sum, Real.exp_add, hexp_log]
        _ = (Real.sqrt (2 * Real.pi * d))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * d)) := by
            rw [← mul_assoc, hsqrt_eq]
    have hslice : ∀ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (f (x, y))) ∂γ.fst = 1 := fun y ↦ by
      rw [hfst, gaussianReal_eq_withDensity_gaussianPDF m hv,
        lintegral_withDensity_eq_lintegral_mul₀ (f := gaussianPDF m v)
          (g := fun x ↦ ENNReal.ofReal (Real.exp (f (x, y))))
          (measurable_gaussianPDF m v).aemeasurable
          ((hf_meas.comp (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal.aemeasurable)]
      have hpt : ∀ x : ℝ,
          gaussianPDF m v x * ENNReal.ofReal (Real.exp (f (x, y))) =
            ENNReal.ofReal (gaussianPDFReal y d.toNNReal x) := fun x ↦ by
        rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v x), hprod_exp_eq x y]
      refine (lintegral_congr fun x ↦ hpt x).trans ?_
      exact lintegral_gaussianPDFReal_eq_one y (Real.toNNReal_pos.mpr hd).ne'
    have hlint_prod :
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (f z)) ∂(γ.fst.prod γ.snd) = 1 := by
      rw [lintegral_prod_symm _ hf_meas.exp.ennreal_ofReal.aemeasurable]
      simp_rw [hslice]
      simp
    have hef_int : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) (γ.fst.prod γ.snd) := by
      refine ⟨hf_meas.exp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hnorm : (fun z : ℝ × ℝ ↦ ENNReal.ofReal ‖Real.exp (f z)‖) =
          fun z ↦ ENNReal.ofReal (Real.exp (f z)) := by
        ext z; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hnorm, hlint_prod]
      exact ENNReal.one_lt_top
    have hef_integral : ∫ z : ℝ × ℝ, Real.exp (f z) ∂(γ.fst.prod γ.snd) = 1 := by
      have hof : ENNReal.ofReal (∫ z : ℝ × ℝ, Real.exp (f z) ∂(γ.fst.prod γ.snd)) =
          ENNReal.ofReal 1 := by
        rw [ofReal_integral_eq_lintegral_ofReal hef_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          hlint_prod, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        zero_le_one).mp hof
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf_int hef_int
    rw [hef_integral, Real.log_one, sub_zero, ← mutualInfo_def] at hdv
    exact (ENNReal.ofReal_le_ofReal hf_integral_ge).trans hdv

/-- Real-valued scalar Gaussian rate–distortion lower bound when `mutualInfo γ ≠ ∞`. -/
theorem half_log_div_le_toReal_mutualInfo_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] (hfst : γ.fst = gaussianReal m v)
    (hint : Integrable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) γ) {d : ℝ} (hd : 0 < d)
    (hmse : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂γ ≤ d) (hfin : mutualInfo γ ≠ ∞) :
    2⁻¹ * max 0 (Real.log ((v : ℝ) / d)) ≤ (mutualInfo γ).toReal :=
  ENNReal.ofReal_le_iff_le_toReal hfin |>.mp
    (ennreal_ofReal_half_log_div_le_mutualInfo_gaussianReal hv hfst hint hd hmse)

end ScalarGaussianConverse

/-! ### 4. Finite-alphabet and Euclidean coupling achievability -/

section CouplingAchievability

/-- **Finite-alphabet coupling-to-block-code achievability**: given a probability coupling `γ`
on `A × A` with finite discrete alphabet `A`, first marginal `μ`, expected nonnegative
distortion `∫ z, d z.1 z.2 ∂γ ≤ D`, and mutual information at most `(Real.log 2) * R` nats
(`R ≥ 0`), for every `ε > 0` there exist codebook sizes `M m ≥ 1` and block codes
`C m : RateDistortionCode A A m (M m)` with bit rate at most `R + ε` (`1 ≤ m`) and asymptotic
average block distortion at most `D + ε`. -/
theorem exists_rateDistortionCode_seq_of_finite_coupling
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure A} [IsProbabilityMeasure μ]
    {γ : Measure (A × A)} [IsProbabilityMeasure γ]
    (hfst : γ.fst = μ)
    {d : A → A → ℝ} (hd_nn : ∀ a b, 0 ≤ d a b)
    {D R ε : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hε : 0 < ε)
    (hdist : ∫ z : A × A, d z.1 z.2 ∂γ ≤ D)
    (hmi : mutualInfo γ ≤ ENNReal.ofReal (Real.log 2 * R)) :
    ∃ (M : ℕ → ℕ) (C : ∀ m, RateDistortionCode A A m (M m)),
      (∀ m, 1 ≤ M m) ∧
      (∀ m, 1 ≤ m → Real.logb 2 (M m) / (m : ℝ) ≤ R + ε) ∧
      (∀ᶠ m in Filter.atTop, avgBlockDistortion μ d (C m) ≤ D + ε) := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨y₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have hd_meas : Measurable (Function.uncurry d) := measurable_of_countable _
  have hy₀_int : Integrable (fun x : A ↦ d x y₀) μ := Integrable.of_finite
  have hd_int_γ : Integrable (fun z : A × A ↦ d z.1 z.2) γ := Integrable.of_finite
  have hed_eq :
      RateDistortion.expectedDistortion d γ = ENNReal.ofReal (∫ z : A × A, d z.1 z.2 ∂γ) := by
    rw [RateDistortion.expectedDistortion_def,
      ← ofReal_integral_eq_lintegral_ofReal hd_int_γ (ae_of_all _ fun z ↦ hd_nn z.1 z.2)]
  have hed_le : RateDistortion.expectedDistortion d γ ≤ ENNReal.ofReal D :=
    hed_eq.symm ▸ ENNReal.ofReal_le_ofReal hdist
  have hrd_le : RateDistortion.rateDistortion μ d D ≤ ENNReal.ofReal (Real.log 2 * R) :=
    (RateDistortion.rateDistortion_le_of_coupling γ hfst hed_le).trans hmi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrdBits_le : RateDistortion.rateDistortionBits μ d D ≤ ENNReal.ofReal R := by
    calc
      RateDistortion.rateDistortionBits μ d D
        = RateDistortion.rateDistortion μ d D / ENNReal.ofReal (Real.log 2) :=
          RateDistortion.rateDistortionBits_def μ d D
      _ ≤ ENNReal.ofReal (Real.log 2 * R) / ENNReal.ofReal (Real.log 2) :=
          ENNReal.div_le_div_right hrd_le _
      _ = ENNReal.ofReal ((Real.log 2 * R) / Real.log 2) :=
          (ENNReal.ofReal_div_of_pos hlog2).symm
      _ = ENNReal.ofReal R := by rw [mul_div_cancel_left₀ R hlog2.ne']
  have hrdBits_ne_top : RateDistortion.rateDistortionBits μ d D ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrdBits_le
  have hrdBits_toReal_le : (RateDistortion.rateDistortionBits μ d D).toReal ≤ R := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrdBits_le
    rwa [ENNReal.toReal_ofReal hR] at h
  obtain ⟨M₀, L₀, hM₀, hL₀, C₀, hC₀_rate, hC₀_adm⟩ :=
    RateDistortion.exists_blockSourceCode_rateBits_lt_and_isAdmissible
      μ d hd_meas hd_nn ⟨y₀, hy₀_int⟩ hD (by positivity : 0 < ε / 2) hrdBits_ne_top
  have hL₀_pos : (0 : ℝ) < L₀ := Nat.cast_pos.mpr hL₀
  let μL₀ : Measure (Fin L₀ → A) := Measure.pi fun _ : Fin L₀ ↦ μ
  have hed_i : ∀ i : Fin L₀,
      RateDistortion.expectedDistortion d
          ((Measure.pi fun _ : Fin L₀ ↦ μ).map fun y ↦ (y i, C₀.reconstruct y i)) =
        ENNReal.ofReal (∫ y : Fin L₀ → A, d (y i) (C₀.reconstruct y i) ∂μL₀) := fun i ↦ by
    have hmi_i : Measurable fun y : Fin L₀ → A ↦ (y i, C₀.reconstruct y i) :=
      (measurable_pi_apply i).prodMk ((measurable_pi_apply i).comp C₀.measurable_reconstruct)
    have hmeas_ed : Measurable fun p : A × A ↦ ENNReal.ofReal (d p.1 p.2) :=
      ENNReal.measurable_ofReal.comp hd_meas
    rw [RateDistortion.expectedDistortion_def, lintegral_map hmeas_ed hmi_i]
    exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun y ↦ hd_nn _ _)).symm
  have hC₀_exp_eq : C₀.expectedDistortion μ d =
      ENNReal.ofReal ((L₀ : ℝ)⁻¹ *
        ∑ i : Fin L₀, ∫ y : Fin L₀ → A, d (y i) (C₀.reconstruct y i) ∂μL₀) := by
    rw [RateDistortion.BlockSourceCode.expectedDistortion_def]
    simp_rw [hed_i]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ hd_nn _ _,
      ← ENNReal.ofReal_natCast L₀, ← ENNReal.ofReal_inv_of_pos hL₀_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hL₀_pos.le)]
  have hC₀_avg : (L₀ : ℝ)⁻¹ *
      ∑ i : Fin L₀, ∫ y : Fin L₀ → A, d (y i) (C₀.reconstruct y i) ∂μL₀ ≤ D + ε / 2 := by
    have hadm' := (RateDistortion.BlockSourceCode.isAdmissible_iff C₀ μ d (D + ε / 2)).mp hC₀_adm
    rw [hC₀_exp_eq] at hadm'
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hadm'
  have hC₀_sum_int :
      ∫ y : Fin L₀ → A, (∑ i : Fin L₀, d (y i) (C₀.reconstruct y i)) ∂μL₀ ≤
        (L₀ : ℝ) * (D + ε / 2) := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact (inv_mul_le_iff₀ hL₀_pos).mp hC₀_avg
  let eM (m : ℕ) : (Fin (m / L₀) → Fin M₀) ≃ Fin (M₀ ^ (m / L₀)) :=
    Fintype.equivFinOfCardEq (by simp)
  have hcoord_lt : ∀ (m : ℕ) (b : Fin (m / L₀)) (i : Fin L₀), b.val * L₀ + i.val < m :=
    fun m b i ↦ by
      have h1 : b.val * L₀ + i.val < (b.val + 1) * L₀ := by
        rw [add_mul, one_mul]; exact Nat.add_lt_add_left i.isLt _
      have h2 : (b.val + 1) * L₀ ≤ (m / L₀) * L₀ := Nat.mul_le_mul_right L₀ b.isLt
      exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.div_mul_le_self m L₀)
  let chunk (m : ℕ) (x : Fin m → A) (b : Fin (m / L₀)) : Fin L₀ → A :=
    fun i ↦ x ⟨b.val * L₀ + i.val, hcoord_lt m b i⟩
  let M : ℕ → ℕ := fun m ↦ M₀ ^ (m / L₀)
  let C : ∀ m, RateDistortionCode A A m (M m) := fun m ↦
    { encoder := fun x ↦ eM m (fun b ↦ C₀.encode (chunk m x b))
      decoder := fun idx t ↦
        if ht : t.val < (m / L₀) * L₀ then
          C₀.decode ((eM m).symm idx ⟨t.val / L₀, (Nat.div_lt_iff_lt_mul hL₀).mpr ht⟩)
            ⟨t.val % L₀, Nat.mod_lt t.val hL₀⟩
        else y₀
      measurable_encoder := by
        have hchunk_meas : ∀ b : Fin (m / L₀), Measurable (fun x : Fin m → A ↦ chunk m x b) :=
          fun b ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
        have hfun_meas : Measurable (fun x : Fin m → A ↦ fun b ↦ C₀.encode (chunk m x b)) :=
          measurable_pi_iff.mpr fun b ↦ C₀.measurable_encode.comp (hchunk_meas b)
        exact (measurable_of_countable (eM m)).comp hfun_meas }
  refine ⟨M, C, fun m ↦ Nat.one_le_pow (m / L₀) M₀ hM₀, fun m hm ↦ ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
    have hlogb_nn : 0 ≤ Real.logb 2 (M₀ : ℝ) := Real.logb_nonneg (by norm_num) hM₀_ge1
    have hC₀_rate_le : Real.logb 2 (M₀ : ℝ) / (L₀ : ℝ) ≤ R + ε := by
      rw [← RateDistortion.BlockSourceCode.rateBits_def C₀]
      linarith
    have hpow_cast : ((M m : ℕ) : ℝ) = (M₀ : ℝ) ^ (m / L₀) := by
      dsimp only [M]; push_cast; rfl
    have hlogb_pow :
        Real.logb 2 ((M₀ : ℝ) ^ (m / L₀)) = ((m / L₀ : ℕ) : ℝ) * Real.logb 2 (M₀ : ℝ) :=
      Real.logb_pow 2 (M₀ : ℝ) (m / L₀)
    have hq_le : ((m / L₀ : ℕ) : ℝ) * (L₀ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m L₀
    have hratio_le : ((m / L₀ : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (L₀ : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hL₀_pos, one_mul]
      exact hq_le
    rw [hpow_cast, hlogb_pow, mul_div_right_comm]
    calc
      (((m / L₀ : ℕ) : ℝ) / (m : ℝ)) * Real.logb 2 (M₀ : ℝ)
        ≤ (1 / (L₀ : ℝ)) * Real.logb 2 (M₀ : ℝ) := mul_le_mul_of_nonneg_right hratio_le hlogb_nn
      _ = Real.logb 2 (M₀ : ℝ) / (L₀ : ℝ) := by ring
      _ ≤ R + ε := hC₀_rate_le
  · let B : ℝ :=
      Finset.sup' Finset.univ ⟨(y₀, y₀), Finset.mem_univ _⟩ fun p : A × A ↦ d p.1 p.2
    have hB_nn : 0 ≤ B :=
      (hd_nn y₀ y₀).trans (Finset.le_sup' (fun p : A × A ↦ d p.1 p.2) (Finset.mem_univ (y₀, y₀)))
    have hd_le_B : ∀ a b : A, d a b ≤ B := fun a b ↦
      Finset.le_sup' (fun p : A × A ↦ d p.1 p.2) (Finset.mem_univ (a, b))
    have htend : Tendsto (fun m : ℕ ↦ (L₀ : ℝ) * B / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1,
      htend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with m hm1 hm_tail
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    let q : ℕ := m / L₀
    let μm : Measure (Fin m → A) := Measure.pi fun _ : Fin m ↦ μ
    have hmap_chunk : ∀ b : Fin q, μm.map (fun x : Fin m → A ↦ chunk m x b) = μL₀ := by
      intro b
      have hchunk_meas : Measurable (fun x : Fin m → A ↦ chunk m x b) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hchunk_meas (MeasurableSet.univ_pi hs)]
      let T : Fin m → Set A := fun t ↦
        if h : b.val * L₀ ≤ t.val ∧ t.val - b.val * L₀ < L₀ then
          s ⟨t.val - b.val * L₀, h.2⟩
        else Set.univ
      have hpre : (fun x : Fin m → A ↦ chunk m x b) ⁻¹' Set.univ.pi s = Set.univ.pi T := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, chunk, T]
        constructor
        · intro hx t
          split_ifs with h
          · let i : Fin L₀ := ⟨t.val - b.val * L₀, h.2⟩
            have hi_eq : (⟨b.val * L₀ + i.val, hcoord_lt m b i⟩ : Fin m) = t :=
              Fin.ext (Nat.add_sub_of_le h.1)
            simpa [hi_eq] using hx i
          · exact Set.mem_univ _
        · intro hx i
          have h1 : b.val * L₀ ≤ (⟨b.val * L₀ + i.val, hcoord_lt m b i⟩ : Fin m).val :=
            Nat.le_add_right _ _
          have h2 : (⟨b.val * L₀ + i.val, hcoord_lt m b i⟩ : Fin m).val - b.val * L₀ < L₀ := by
            dsimp only; rw [Nat.add_sub_cancel_left]; exact i.isLt
          have ht := hx ⟨b.val * L₀ + i.val, hcoord_lt m b i⟩
          split_ifs at ht with h_cond
          · have hi_ext : (⟨(b.val * L₀ + i.val) - b.val * L₀, h_cond.2⟩ : Fin L₀) = i :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            simpa [hi_ext] using ht
          · exact absurd ⟨h1, h2⟩ h_cond
      rw [hpre, Measure.pi_pi]
      let p : Fin m → Prop := fun t ↦ b.val * L₀ ≤ t.val ∧ t.val - b.val * L₀ < L₀
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p fun t ↦ μ (T t)]
      have hother : ∏ t ∈ Finset.univ.filter (fun t ↦ ¬ p t), μ (T t) = 1 := by
        refine Finset.prod_eq_one fun t ht ↦ ?_
        have hnp : ¬ p t := (Finset.mem_filter.mp ht).2
        dsimp only [T]
        split_ifs with h_cond
        · exact absurd h_cond hnp
        · exact measure_univ
      rw [hother, mul_one]
      symm
      refine Finset.prod_bij (fun (i : Fin L₀) _ ↦ (⟨b.val * L₀ + i.val, hcoord_lt m b i⟩ : Fin m))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
          dsimp only; rw [Nat.add_sub_cancel_left]; exact i.isLt⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
        (fun t ht ↦ by
          have hp : p t := (Finset.mem_filter.mp ht).2
          refine ⟨⟨t.val - b.val * L₀, hp.2⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hp.1)⟩)
        (fun i _ ↦ ?_)
      have h1 : b.val * L₀ ≤ b.val * L₀ + i.val := Nat.le_add_right _ _
      have h2 : (b.val * L₀ + i.val) - b.val * L₀ < L₀ := by
        rw [Nat.add_sub_cancel_left]; exact i.isLt
      dsimp only [T]
      split_ifs with h_cond
      · have hi_ext : (⟨(b.val * L₀ + i.val) - b.val * L₀, h_cond.2⟩ : Fin L₀) = i :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [hi_ext]
      · exact absurd ⟨h1, h2⟩ h_cond
    have hdec_tile : ∀ (x : Fin m → A) (b : Fin q) (i : Fin L₀),
        (C m).decoder ((C m).encoder x) ⟨b.val * L₀ + i.val, hcoord_lt m b i⟩ =
          C₀.reconstruct (chunk m x b) i := by
      intro x b i
      have hlt : b.val * L₀ + i.val < q * L₀ := by
        have h1 : b.val * L₀ + i.val < (b.val + 1) * L₀ := by
          rw [add_mul, one_mul]; exact Nat.add_lt_add_left i.isLt _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L₀ b.isLt)
      have hdiv : (b.val * L₀ + i.val) / L₀ = b.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL₀,
          Nat.div_eq_of_lt i.isLt, zero_add]
      have hmod : (b.val * L₀ + i.val) % L₀ = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      dsimp only [C]
      split_ifs with h_lt
      · rw [Equiv.symm_apply_apply]
        have hb_eq :
            (⟨(b.val * L₀ + i.val) / L₀, (Nat.div_lt_iff_lt_mul hL₀).mpr h_lt⟩ : Fin q) = b :=
          Fin.ext hdiv
        have hi_eq : (⟨(b.val * L₀ + i.val) % L₀, Nat.mod_lt _ hL₀⟩ : Fin L₀) = i := Fin.ext hmod
        rw [hb_eq, hi_eq, RateDistortion.BlockSourceCode.reconstruct_apply]
      · exact absurd hlt h_lt
    have htail_card : (Finset.univ.filter (fun t : Fin m ↦ ¬ t.val < q * L₀)).card ≤ L₀ := by
      calc
        (Finset.univ.filter (fun t : Fin m ↦ ¬ t.val < q * L₀)).card
          ≤ (Finset.range L₀).card := by
            refine Finset.card_le_card_of_injOn (fun t ↦ t.val - q * L₀) ?_ ?_
            · intro t ht
              have hge : q * L₀ ≤ t.val := not_lt.mp (Finset.mem_filter.mp ht).2
              have hdm : q * L₀ + m % L₀ = m := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod m L₀
              have hm_lt : m < q * L₀ + L₀ := by linarith [hdm, Nat.mod_lt m hL₀]
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr
                (Nat.sub_lt_left_of_lt_add hge (lt_trans t.isLt hm_lt)))
            · intro t₁ ht₁ t₂ ht₂ heq
              have h1 : q * L₀ ≤ t₁.val := not_lt.mp (Finset.mem_filter.mp ht₁).2
              have h2 : q * L₀ ≤ t₂.val := not_lt.mp (Finset.mem_filter.mp ht₂).2
              exact Fin.ext ((Nat.sub_add_cancel h1).symm.trans
                ((congrArg (· + q * L₀) heq).trans (Nat.sub_add_cancel h2)))
        _ = L₀ := Finset.card_range L₀
    have hpt_sum : ∀ x : Fin m → A,
        (∑ t : Fin m, d (x t) ((C m).decoder ((C m).encoder x) t)) ≤
          (∑ b : Fin q, ∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) +
            (L₀ : ℝ) * B := by
      intro x
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m ↦ t.val < q * L₀)]
      refine add_le_add ?_ ?_
      · have hsum_eq :
            (∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < q * L₀),
              d (x t) ((C m).decoder ((C m).encoder x) t)) =
              ∑ p : Fin q × Fin L₀,
                d (chunk m x p.1 p.2) (C₀.reconstruct (chunk m x p.1) p.2) := by
          symm
          refine Finset.sum_bij
            (fun (p : Fin q × Fin L₀) _ ↦ (⟨p.1.val * L₀ + p.2.val, hcoord_lt m p.1 p.2⟩ : Fin m))
            (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h1 : p.1.val * L₀ + p.2.val < (p.1.val + 1) * L₀ := by
                rw [add_mul, one_mul]; exact Nat.add_lt_add_left p.2.isLt _
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right L₀ p.1.isLt)⟩)
            (fun p₁ _ p₂ _ h ↦ by
              have hv : p₁.1.val * L₀ + p₁.2.val = p₂.1.val * L₀ + p₂.2.val := congrArg Fin.val h
              have hdiv1 : (p₁.1.val * L₀ + p₁.2.val) / L₀ = p₁.1.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL₀,
                  Nat.div_eq_of_lt p₁.2.isLt, zero_add]
              have hdiv2 : (p₂.1.val * L₀ + p₂.2.val) / L₀ = p₂.1.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hL₀,
                  Nat.div_eq_of_lt p₂.2.isLt, zero_add]
              have hmod1 : (p₁.1.val * L₀ + p₁.2.val) % L₀ = p₁.2.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt p₁.2.isLt]
              have hmod2 : (p₂.1.val * L₀ + p₂.2.val) % L₀ = p₂.2.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                  Nat.mod_eq_of_lt p₂.2.isLt]
              exact Prod.ext (Fin.ext (hdiv1.symm.trans (hv ▸ hdiv2)))
                (Fin.ext (hmod1.symm.trans (hv ▸ hmod2))))
            (fun t ht ↦ by
              have hlt : t.val < q * L₀ := (Finset.mem_filter.mp ht).2
              refine ⟨(⟨t.val / L₀, (Nat.div_lt_iff_lt_mul hL₀).mpr hlt⟩,
                ⟨t.val % L₀, Nat.mod_lt t.val hL₀⟩), Finset.mem_univ _, Fin.ext ?_⟩
              dsimp only
              rw [Nat.mul_comm]
              exact Nat.div_add_mod t.val L₀)
            (fun p _ ↦ by
              rw [hdec_tile x p.1 p.2])
        rw [hsum_eq, Fintype.sum_prod_type]
      · calc
          ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ ¬ t.val < q * L₀),
              d (x t) ((C m).decoder ((C m).encoder x) t)
            ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin m ↦ ¬ t.val < q * L₀), B :=
              Finset.sum_le_sum fun t _ ↦ hd_le_B _ _
          _ = ((Finset.univ.filter (fun t : Fin m ↦ ¬ t.val < q * L₀)).card : ℝ) * B := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L₀ : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast htail_card) hB_nn
    have hblock_int : ∀ b : Fin q,
        ∫ x : Fin m → A, (∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) ∂μm ≤
          (L₀ : ℝ) * (D + ε / 2) := fun b ↦ by
      have hchunk_meas : Measurable (fun x : Fin m → A ↦ chunk m x b) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hF_meas : Measurable fun y : Fin L₀ → A ↦
          ∑ i : Fin L₀, d (y i) (C₀.reconstruct y i) := measurable_of_countable _
      have heq : ∫ x : Fin m → A,
            (∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) ∂μm =
          ∫ y : Fin L₀ → A, (∑ i : Fin L₀, d (y i) (C₀.reconstruct y i)) ∂μL₀ := by
        rw [← hmap_chunk b, integral_map hchunk_meas.aemeasurable hF_meas.aestronglyMeasurable]
      rw [heq]
      exact hC₀_sum_int
    have hsum_int :
        ∫ x : Fin m → A, (∑ t : Fin m, d (x t) ((C m).decoder ((C m).encoder x) t)) ∂μm ≤
          (q : ℝ) * ((L₀ : ℝ) * (D + ε / 2)) + (L₀ : ℝ) * B := by
      have hm_mono := integral_mono (Integrable.of_finite : Integrable _ μm)
        (Integrable.of_finite : Integrable _ μm) hpt_sum
      have hrhs_eq :
          ∫ x : Fin m → A,
              ((∑ b : Fin q, ∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) +
                (L₀ : ℝ) * B) ∂μm =
            (∑ b : Fin q, ∫ x : Fin m → A,
              (∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) ∂μm) +
              (L₀ : ℝ) * B := by
        rw [integral_add (Integrable.of_finite : Integrable _ μm) (integrable_const _),
          integral_const, probReal_univ, one_smul,
          integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      rw [hrhs_eq] at hm_mono
      have hq_le' :
          ∑ b : Fin q, ∫ x : Fin m → A,
              (∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) ∂μm ≤
            (q : ℝ) * ((L₀ : ℝ) * (D + ε / 2)) := by
        calc
          ∑ b : Fin q, ∫ x : Fin m → A,
              (∑ i : Fin L₀, d (chunk m x b i) (C₀.reconstruct (chunk m x b) i)) ∂μm
            ≤ ∑ _ : Fin q, (L₀ : ℝ) * (D + ε / 2) := Finset.sum_le_sum fun b _ ↦ hblock_int b
          _ = (q : ℝ) * ((L₀ : ℝ) * (D + ε / 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    rw [avgBlockDistortion_def, integral_div]
    have hqL_le : (q : ℝ) * (L₀ : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast Nat.div_mul_le_self m L₀
    calc
      (∫ x : Fin m → A, (∑ t : Fin m, d (x t) ((C m).decoder ((C m).encoder x) t)) ∂μm) /
          (m : ℝ)
        ≤ ((q : ℝ) * ((L₀ : ℝ) * (D + ε / 2)) + (L₀ : ℝ) * B) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsum_int hm_pos.le
      _ = ((q : ℝ) * (L₀ : ℝ) / (m : ℝ)) * (D + ε / 2) + (L₀ : ℝ) * B / (m : ℝ) := by ring
      _ ≤ 1 * (D + ε / 2) + (L₀ : ℝ) * B / (m : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hqL_le (by linarith)) le_rfl
      _ ≤ D + ε := by linarith

variable {E : Type*}

private lemma norm_add_sq_le_one_add {E : Type*} [NormedAddCommGroup E] (u v : E)
    {α : ℝ} (hα : 0 < α) :
    ‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + α⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have h2 : 0 ≤ (Real.sqrt α * ‖u‖ - ‖v‖ / Real.sqrt α) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hmul : 2 * ‖u‖ * ‖v‖ ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖v‖ ^ 2 := by
    have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hexpand : (Real.sqrt α * ‖u‖ - ‖v‖ / Real.sqrt α) ^ 2 =
        α * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + α⁻¹ * ‖v‖ ^ 2 := by
      calc (Real.sqrt α * ‖u‖ - ‖v‖ / Real.sqrt α) ^ 2
          = Real.sqrt α ^ 2 * ‖u‖ ^ 2 - 2 * (Real.sqrt α * (‖v‖ / Real.sqrt α)) * ‖u‖ +
              ‖v‖ ^ 2 / Real.sqrt α ^ 2 := by ring
        _ = α * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + α⁻¹ * ‖v‖ ^ 2 := by
            rw [hsq, mul_div_cancel₀ _ hsqrt_ne, div_eq_mul_inv, mul_comm (‖v‖ ^ 2)]; ring
    linarith
  linarith [show (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring]

private lemma norm_add3_sq_le_one_add {E : Type*} [NormedAddCommGroup E] (u v w : E)
    {α : ℝ} (hα : 0 < α) :
    ‖u + (v + w)‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + 2 * (1 + α⁻¹) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 := norm_add_sq_le_one_add u (v + w) hα
  have h2 : ‖v + w‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    have htri : ‖v + w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2
    nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
  have hpos : 0 ≤ 1 + α⁻¹ := by positivity
  nlinarith

private lemma exists_finite_cell_quantizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h2P : MemLp id 2 P) (h2Q : MemLp id 2 Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (q : E → Fin (k + 1)) (rep : Fin (k + 1) → E),
      Measurable q ∧
      (∀ x : E, rep (q x) = 0 ∨ ‖x - rep (q x)‖ < 1) ∧
      ∫ x, ‖x - rep (q x)‖ ^ 2 ∂P < δ ∧
      ∫ y, ‖y - rep (q y)‖ ^ 2 ∂Q < δ := by
  classical
  have hx2P : Integrable (fun x : E ↦ ‖x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h2P.aestronglyMeasurable).mp h2P
  have hx2Q : Integrable (fun y : E ↦ ‖y‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq_norm h2Q.aestronglyMeasurable).mp h2Q
  let s : ℕ → Set E := fun r ↦ (Metric.closedBall (0 : E) (r : ℝ))ᶜ
  have hs_meas : ∀ r : ℕ, MeasurableSet (s r) := fun r ↦
    measurableSet_closedBall.compl
  have hs_anti : Antitone s := fun a b hab _ hmem hb ↦
    hmem (Metric.closedBall_subset_closedBall (by exact_mod_cast hab) hb)
  have hs_inter : (⋂ r : ℕ, s r) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_forall, not_not, s]
    exact ⟨⌈‖x‖⌉₊, Nat.le_ceil ‖x‖⟩
  have htP : Tendsto (fun r : ℕ ↦ ∫ x in s r, ‖x‖ ^ 2 ∂P) atTop (𝓝 0) := by
    simpa [hs_inter] using
      Antitone.tendsto_setIntegral hs_meas hs_anti hx2P.integrableOn
  have htQ : Tendsto (fun r : ℕ ↦ ∫ y in s r, ‖y‖ ^ 2 ∂Q) atTop (𝓝 0) := by
    simpa [hs_inter] using
      Antitone.tendsto_setIntegral hs_meas hs_anti hx2Q.integrableOn
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨rP, hrP⟩ := (tendsto_order.1 htP).2 (δ / 2) hδ2 |>.exists_forall_of_atTop
  obtain ⟨rQ, hrQ⟩ := (tendsto_order.1 htQ).2 (δ / 2) hδ2 |>.exists_forall_of_atTop
  let B : ℕ := max rP rQ
  have hBP : ∫ x in s B, ‖x‖ ^ 2 ∂P < δ / 2 := hrP B (le_max_left _ _)
  have hBQ : ∫ y in s B, ‖y‖ ^ 2 ∂Q < δ / 2 := hrQ B (le_max_right _ _)
  let rRad : ℝ := min (1 / 2) (Real.sqrt (δ / 2))
  have hrRad_pos : 0 < rRad := lt_min (by norm_num) (Real.sqrt_pos.mpr hδ2)
  have hrRad_lt1 : rRad < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrRad_sq : rRad ^ 2 ≤ δ / 2 := by
    calc rRad ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 :=
          pow_le_pow_left₀ hrRad_pos.le (min_le_right _ _) 2
      _ = δ / 2 := Real.sq_sqrt hδ2.le
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : E) (B : ℝ)).elim_finite_subcover
    (fun c : E ↦ Metric.ball c rRad) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hrRad_pos⟩
  let k : ℕ := t.card
  let e : Fin k ≃ t := t.equivFin.symm
  let Cset : Fin (k + 1) → Set E := Fin.lastCases Set.univ fun j ↦ Metric.ball (e j).val rRad
  let rep : Fin (k + 1) → E := Fin.lastCases 0 fun j ↦ (e j).val
  let A : Fin (k + 1) → Set E := disjointed Cset
  have hC_meas : ∀ a : Fin (k + 1), MeasurableSet (Cset a) := fun a ↦ by
    induction a using Fin.lastCases with
    | last => simp [Cset]
    | cast j => simp [Cset, Metric.isOpen_ball.measurableSet]
  have hA_meas : ∀ a : Fin (k + 1), MeasurableSet (A a) := fun a ↦
    disjointedRec (fun _ j ht' ↦ ht'.diff (hC_meas j)) (hC_meas a)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed Cset
  have hA_union : (⋃ a : Fin (k + 1), A a) = Set.univ := by
    rw [iUnion_disjointed]
    have hlast : Cset (Fin.last k) = Set.univ := by simp [Cset]
    exact Set.eq_univ_of_univ_subset (hlast ▸ Set.subset_iUnion Cset (Fin.last k))
  have hA_last_sub : A (Fin.last k) ⊆ s B := fun x hx hxB ↦ by
    have hxB' : x ∈ Metric.closedBall (0 : E) (B : ℝ) := by simpa [s] using hxB
    rcases Set.mem_iUnion₂.mp (ht_cov hxB') with ⟨c, hct, hxc⟩
    let j : Fin k := e.symm ⟨c, hct⟩
    have hx_not : x ∉ Cset j.castSucc := by
      dsimp only [A] at hx; rw [disjointed_eq_inter_compl] at hx
      simpa using Set.mem_iInter₂.mp hx.2 j.castSucc (Fin.castSucc_lt_last j)
    exact hx_not (by simpa [Cset, j] using hxc)
  let q : E → Fin (k + 1) := fun x ↦
    if hx : ∃ a : Fin (k + 1), x ∈ A a then Classical.choose hx else Fin.last k
  have hq_mem : ∀ x : E, x ∈ A (q x) := fun x ↦ by
    have hex : ∃ a : Fin (k + 1), x ∈ A a := by
      have : x ∈ ⋃ a : Fin (k + 1), A a := hA_union ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp this
    change x ∈ A (if hx : ∃ a : Fin (k + 1), x ∈ A a then Classical.choose hx else Fin.last k)
    split_ifs
    exact Classical.choose_spec hex
  have hq_eq_iff : ∀ (x : E) (a : Fin (k + 1)), q x = a ↔ x ∈ A a := fun x a ↦ by
    constructor
    · rintro rfl; exact hq_mem x
    · intro hxa
      by_contra hne
      exact (hA_disj hne).le_bot ⟨hq_mem x, hxa⟩
  have hq_meas : Measurable q := fun s _ ↦ by
    have hpre : q ⁻¹' s = ⋃ a ∈ s, A a := by
      ext x
      constructor
      · intro hx; exact Set.mem_iUnion.mpr ⟨q x, Set.mem_iUnion.mpr ⟨hx, hq_mem x⟩⟩
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨a, hx'⟩
        rcases Set.mem_iUnion.mp hx' with ⟨has, hxa⟩
        have hqa : q x = a := (hq_eq_iff x a).mpr hxa
        rwa [Set.mem_preimage, hqa]
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ hA_meas a
  have hrep_prop : ∀ x : E, rep (q x) = 0 ∨ ‖x - rep (q x)‖ < 1 := fun x ↦ by
    induction ha : q x using Fin.lastCases with
    | last => left; simp [rep, Fin.lastCases_last]
    | cast j =>
      right
      have hxA : x ∈ A j.castSucc := ha ▸ hq_mem x
      have hxC : x ∈ Cset j.castSucc := disjointed_subset Cset j.castSucc hxA
      have hxball : dist x (e j).val < rRad := by simpa [Cset, Fin.lastCases_castSucc] using hxC
      have hrep_j : rep j.castSucc = (e j).val := by simp [rep, Fin.lastCases_castSucc]
      rw [hrep_j, ← dist_eq_norm]
      exact hxball.trans hrRad_lt1
  have hpt : ∀ x : E, ‖x - rep (q x)‖ ^ 2 ≤ rRad ^ 2 + (s B).indicator (fun z ↦ ‖z‖ ^ 2) x := by
    intro x
    induction ha : q x using Fin.lastCases with
    | last =>
      have hxA : x ∈ A (Fin.last k) := ha ▸ hq_mem x
      have hxs : x ∈ s B := hA_last_sub hxA
      have hrep0 : rep (Fin.last k) = 0 := by simp [rep, Fin.lastCases_last]
      rw [hrep0, sub_zero, Set.indicator_of_mem hxs]
      linarith [sq_nonneg rRad]
    | cast j =>
      have hxA : x ∈ A j.castSucc := ha ▸ hq_mem x
      have hxC : x ∈ Cset j.castSucc := disjointed_subset Cset j.castSucc hxA
      have hxball : ‖x - (e j).val‖ < rRad := by
        simpa [Cset, Fin.lastCases_castSucc, dist_eq_norm] using hxC
      have hrep_j : rep j.castSucc = (e j).val := by simp [rep, Fin.lastCases_castSucc]
      rw [hrep_j]
      have h1 : ‖x - (e j).val‖ ^ 2 ≤ rRad ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxball.le 2
      have h2 : 0 ≤ (s B).indicator (fun z : E ↦ ‖z‖ ^ 2) x := by
        by_cases hxs : x ∈ s B
        · rw [Set.indicator_of_mem hxs]; positivity
        · rw [Set.indicator_of_notMem hxs]
      linarith
  have herr_meas : Measurable fun x : E ↦ ‖x - rep (q x)‖ ^ 2 := by
    have hrep_q : Measurable fun x : E ↦ rep (q x) := (Measurable.of_discrete).comp hq_meas
    exact ((measurable_id.sub hrep_q).norm).pow_const 2
  have hint_err : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      Integrable (fun z : E ↦ ‖z‖ ^ 2) μ →
      ∫ x in s B, ‖x‖ ^ 2 ∂μ < δ / 2 →
      ∫ x, ‖x - rep (q x)‖ ^ 2 ∂μ < δ := fun μ _ hx2 htail ↦ by
    have hdom : Integrable (fun x : E ↦ rRad ^ 2 + (s B).indicator (fun z ↦ ‖z‖ ^ 2) x) μ :=
      (integrable_const _).add (hx2.indicator (hs_meas B))
    have herr_int : Integrable (fun x : E ↦ ‖x - rep (q x)‖ ^ 2) μ :=
      hdom.mono' herr_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    have hmono := integral_mono herr_int hdom hpt
    rw [integral_add (integrable_const _) (hx2.indicator (hs_meas B)), integral_const,
      probReal_univ, one_smul, integral_indicator (hs_meas B)] at hmono
    linarith
  exact ⟨k, q, rep, hq_meas, hrep_prop, hint_err P hx2P hBP, hint_err Q hx2Q hBQ⟩

/-- **Finite-cell quantization coupling achievability**: if `E` is a finite-dimensional real inner
product space (`0 < finrank ℝ E`), `P` has finite second moment, and `γ : Measure (E × E)` is a
coupling with `γ.fst = P`, `MemLp Prod.snd 2 γ`, per-dimension MSE at most `D`, and
`mutualInfo γ ≤ ENNReal.ofReal ((finrank ℝ E) * log 2 * R)` (`R ≥ 0`), then `(D, R)` is
operationally achievable for `P`. -/
theorem isAchievableEuclideanRDRate_of_coupling [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (h2P : MemLp id 2 P)
    (hdim : 0 < Module.finrank ℝ E) {γ : Measure (E × E)} [IsProbabilityMeasure γ]
    (hfst : γ.fst = P) (h2_snd : MemLp Prod.snd 2 γ) {D R : ℝ} (hR0 : 0 ≤ R)
    (hmse : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ ≤ (Module.finrank ℝ E : ℝ) * D)
    (hmi : mutualInfo γ ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.log 2 * R)) :
    IsAchievableEuclideanRDRate P D R := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdim
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_fst : MemLp Prod.fst 2 γ := by
    have hmp : MeasurePreserving Prod.fst γ P := ⟨measurable_fst, by rw [← Measure.fst, hfst]⟩
    exact h2P.comp_measurePreserving hmp
  have hdiff_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (h2_fst.sub h2_snd).aestronglyMeasurable).mp
      (h2_fst.sub h2_snd)
  have hD0 : 0 ≤ D := by
    have hnn : 0 ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have h2_snd_m : MemLp id 2 γ.snd := by
    have hsnd_eq : γ.snd = γ.map Prod.snd := rfl
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable, hsnd_eq]
    rw [integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
    exact (memLp_two_iff_integrable_sq_norm h2_snd.aestronglyMeasurable).mp h2_snd
  refine IsAchievableEuclideanRDRate.of_forall_add hR0 fun k_step ↦ ?_
  set η : ℝ := 1 / ((k_step : ℝ) + 1)
  have hη : 0 < η := by positivity
  let α : ℝ := min (1 / 2) (η / (6 * (D + 1)))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_le_eta : α ≤ η / (6 * (D + 1)) := min_le_right _ _
  let δ : ℝ := η / (20 * (1 + α⁻¹))
  have hδ : 0 < δ := by positivity
  obtain ⟨k, q, rep, hq_meas, hrep_prop, herrP, herrQ⟩ :=
    exists_finite_cell_quantizer h2P h2_snd_m hδ
  let P_disc : Measure (Fin (k + 1)) := P.map q
  have hP_disc_prob : IsProbabilityMeasure P_disc :=
    ⟨by rw [Measure.map_apply hq_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let γ_disc : Measure (Fin (k + 1) × Fin (k + 1)) := γ.map (Prod.map q q)
  have hγ_disc_prob : IsProbabilityMeasure γ_disc :=
    ⟨by rw [Measure.map_apply (hq_meas.prodMap hq_meas) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hγ_disc_fst : γ_disc.fst = P_disc := by
    rw [Measure.fst, Measure.map_map measurable_fst (hq_meas.prodMap hq_meas)]
    change γ.map (q ∘ Prod.fst) = P.map q
    rw [← Measure.map_map hq_meas measurable_fst, ← Measure.fst, hfst]
  let dDisc : Fin (k + 1) → Fin (k + 1) → ℝ := fun a b ↦ ‖rep a - rep b‖ ^ 2 / (n : ℝ)
  have hdDisc_nn : ∀ a b, 0 ≤ dDisc a b := fun a b ↦ div_nonneg (sq_nonneg _) hn_pos.le
  have hqerr_int : ∀ (μ : Measure E) [IsProbabilityMeasure μ], MemLp id 2 μ →
      Integrable (fun x : E ↦ ‖x - rep (q x)‖ ^ 2) μ := fun μ _ h2μ ↦ by
    have hmeas_qerr : Measurable fun x : E ↦ ‖x - rep (q x)‖ ^ 2 :=
      ((measurable_id.sub ((Measurable.of_discrete).comp hq_meas)).norm).pow_const 2
    have hx2μ : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm h2μ.aestronglyMeasurable).mp h2μ
    refine ((integrable_const (1 : ℝ)).add hx2μ).mono' hmeas_qerr.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    rcases hrep_prop x with h0 | hlt
    · rw [h0, sub_zero]; linarith
    · have hle1 : ‖x - rep (q x)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x - rep (q x))]
      linarith [sq_nonneg ‖x‖]
  have hdist_disc :
      ∫ z : Fin (k + 1) × Fin (k + 1), dDisc z.1 z.2 ∂γ_disc ≤ D + (11 / 30 : ℝ) * η := by
    change ∫ z : Fin (k + 1) × Fin (k + 1), dDisc z.1 z.2 ∂γ.map (Prod.map q q) ≤ _
    rw [integral_map (hq_meas.prodMap hq_meas).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
    have hlhs_int : Integrable (fun w : E × E ↦ dDisc (q w.1) (q w.2)) γ := by
      let B : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
        fun p : Fin (k + 1) × Fin (k + 1) ↦ |dDisc p.1 p.2|
      have hdDisc_meas : Measurable (fun w : E × E ↦ dDisc (q w.1) (q w.2)) :=
        (Measurable.of_discrete (α := Fin (k + 1) × Fin (k + 1))
          (f := fun p ↦ dDisc p.1 p.2)).comp (hq_meas.prodMap hq_meas)
      exact Integrable.of_bound hdDisc_meas.aestronglyMeasurable B
        (ae_of_all _ fun w ↦ Finset.le_sup' (fun p : Fin (k + 1) × Fin (k + 1) ↦ |dDisc p.1 p.2|)
          (Finset.mem_univ (q w.1, q w.2)))
    have h1_int : Integrable (fun w : E × E ↦ ‖w.1 - rep (q w.1)‖ ^ 2) γ := by
      have h1P := hqerr_int P h2P
      rw [← hfst] at h1P
      exact (integrable_map_measure h1P.aestronglyMeasurable measurable_fst.aemeasurable).mp h1P
    have h2_int : Integrable (fun w : E × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2) γ := by
      have h2Q := hqerr_int γ.snd h2_snd_m
      exact (integrable_map_measure h2Q.aestronglyMeasurable measurable_snd.aemeasurable).mp h2Q
    have hrhs_int : Integrable (fun w : E × E ↦
        ((1 + α) * ‖w.1 - w.2‖ ^ 2 +
          2 * (1 + α⁻¹) * (‖w.1 - rep (q w.1)‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2)) /
          (n : ℝ)) γ :=
      (((hdiff_int.const_mul _).add ((h1_int.add h2_int).const_mul _)).div_const _)
    have hpt : ∀ w : E × E, dDisc (q w.1) (q w.2) ≤
        ((1 + α) * ‖w.1 - w.2‖ ^ 2 +
          2 * (1 + α⁻¹) * (‖w.1 - rep (q w.1)‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2)) /
          (n : ℝ) := fun w ↦ by
      dsimp only [dDisc]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have heq_vec : rep (q w.1) - rep (q w.2) =
          (w.1 - w.2) + ((rep (q w.1) - w.1) + (w.2 - rep (q w.2))) := by
        abel
      rw [heq_vec]
      calc ‖(w.1 - w.2) + ((rep (q w.1) - w.1) + (w.2 - rep (q w.2)))‖ ^ 2
          ≤ (1 + α) * ‖w.1 - w.2‖ ^ 2 +
              2 * (1 + α⁻¹) * (‖rep (q w.1) - w.1‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2) :=
            norm_add3_sq_le_one_add _ _ _ hα_pos
        _ = (1 + α) * ‖w.1 - w.2‖ ^ 2 +
              2 * (1 + α⁻¹) * (‖w.1 - rep (q w.1)‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2) := by
            rw [norm_sub_rev (rep (q w.1)) w.1]
    have hmono : ∫ w : E × E, dDisc (q w.1) (q w.2) ∂γ ≤
        ((1 + α) * ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ +
          2 * (1 + α⁻¹) * ((∫ w : E × E, ‖w.1 - rep (q w.1)‖ ^ 2 ∂γ) +
            ∫ w : E × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂γ)) / (n : ℝ) := by
      have hm := integral_mono hlhs_int hrhs_int hpt
      have hrhs_eq : ∫ w : E × E,
          ((1 + α) * ‖w.1 - w.2‖ ^ 2 +
            2 * (1 + α⁻¹) * (‖w.1 - rep (q w.1)‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2)) /
            (n : ℝ) ∂γ =
          ((1 + α) * ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ +
            2 * (1 + α⁻¹) * ((∫ w : E × E, ‖w.1 - rep (q w.1)‖ ^ 2 ∂γ) +
              ∫ w : E × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂γ)) / (n : ℝ) := by
        rw [integral_div,
          integral_add (f := fun w : E × E ↦ (1 + α) * ‖w.1 - w.2‖ ^ 2)
            (g := fun w : E × E ↦ 2 * (1 + α⁻¹) *
              (‖w.1 - rep (q w.1)‖ ^ 2 + ‖w.2 - rep (q w.2)‖ ^ 2))
            (hdiff_int.const_mul _) ((h1_int.add h2_int).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_add (f := fun w : E × E ↦ ‖w.1 - rep (q w.1)‖ ^ 2)
            (g := fun w : E × E ↦ ‖w.2 - rep (q w.2)‖ ^ 2) h1_int h2_int]
      exact hm.trans_eq hrhs_eq
    have h1_eq : ∫ w : E × E, ‖w.1 - rep (q w.1)‖ ^ 2 ∂γ = ∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P := by
      have h1_aesm : AEStronglyMeasurable (fun x : E ↦ ‖x - rep (q x)‖ ^ 2) γ.fst :=
        hfst.symm ▸ (hqerr_int P h2P).aestronglyMeasurable
      have hm := integral_map measurable_fst.aemeasurable h1_aesm
      rw [← Measure.fst, hfst] at hm; exact hm.symm
    have h2_eq : ∫ w : E × E, ‖w.2 - rep (q w.2)‖ ^ 2 ∂γ =
        ∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd := by
      have hm := integral_map measurable_snd.aemeasurable
        (hqerr_int γ.snd h2_snd_m).aestronglyMeasurable
      exact hm.symm
    rw [h1_eq, h2_eq] at hmono
    have hterm1 : (1 + α) * (∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ) / (n : ℝ) ≤ (1 + α) * D := by
      rw [div_le_iff₀ hn_pos]
      calc (1 + α) * ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ
          ≤ (1 + α) * ((n : ℝ) * D) :=
            mul_le_mul_of_nonneg_left hmse (by positivity)
        _ = (1 + α) * D * (n : ℝ) := by ring
    have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hdim
    have hterm2 : 2 * (1 + α⁻¹) *
        ((∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P) + (∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd)) /
          (n : ℝ) ≤ η / 5 := by
      have hnum_le : 2 * (1 + α⁻¹) *
          ((∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P) + (∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd)) ≤
          4 * (1 + α⁻¹) * δ := by
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 1 + α⁻¹)]
      have h4_eq : 4 * (1 + α⁻¹) * δ = η / 5 := by
        have hpos : 1 + α⁻¹ ≠ 0 := by positivity
        dsimp [δ]; field_simp [hpos]; ring
      calc 2 * (1 + α⁻¹) *
            ((∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P) + (∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd)) /
              (n : ℝ)
          ≤ (4 * (1 + α⁻¹) * δ) / (n : ℝ) := div_le_div_of_nonneg_right hnum_le hn_pos.le
        _ ≤ (4 * (1 + α⁻¹) * δ) / 1 := by
            refine div_le_div_of_nonneg_left (by positivity) zero_lt_one h1_le_n
        _ = η / 5 := by rw [div_one, h4_eq]
    have hαD : α * D ≤ η / 6 := by
      calc α * D ≤ α * (D + 1) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        _ ≤ (η / (6 * (D + 1))) * (D + 1) :=
            mul_le_mul_of_nonneg_right hα_le_eta (by linarith)
        _ = η / 6 := by field_simp [show D + 1 ≠ 0 by linarith]
    calc ∫ w : E × E, dDisc (q w.1) (q w.2) ∂γ
        ≤ ((1 + α) * ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ +
            2 * (1 + α⁻¹) * ((∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P) +
              ∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd)) / (n : ℝ) := hmono
      _ = ((1 + α) * ∫ w : E × E, ‖w.1 - w.2‖ ^ 2 ∂γ) / (n : ℝ) +
            (2 * (1 + α⁻¹) * ((∫ x : E, ‖x - rep (q x)‖ ^ 2 ∂P) +
              ∫ y : E, ‖y - rep (q y)‖ ^ 2 ∂γ.snd)) / (n : ℝ) := by ring
      _ ≤ (1 + α) * D + η / 5 := add_le_add hterm1 hterm2
      _ = D + α * D + η / 5 := by ring
      _ ≤ D + η / 6 + η / 5 := by linarith
      _ = D + (11 / 30 : ℝ) * η := by ring
  have hmi_disc : mutualInfo γ_disc ≤ ENNReal.ofReal (Real.log 2 * ((n : ℝ) * R)) := by
    have hdpi : mutualInfo γ_disc ≤ mutualInfo γ :=
      mutualInfo_map_prodMap_le γ hq_meas hq_meas
    refine hdpi.trans (hmi.trans_eq ?_)
    congr 1; ring
  obtain ⟨M, Cd, hM_ge1, hCd_rate, hCd_dist⟩ :=
    exists_rateDistortionCode_seq_of_finite_coupling hγ_disc_fst hdDisc_nn
      (show 0 ≤ D + (11 / 30 : ℝ) * η by positivity) (mul_nonneg hn_pos.le hR0)
      (by positivity : 0 < η / 10) hdist_disc hmi_disc
  refine ⟨by linarith, M, fun m ↦
    { encoder := fun x ↦ (Cd m).encoder (fun t ↦ q (x t))
      decoder := fun idx t ↦ rep ((Cd m).decoder idx t)
      measurable_encoder := ((Cd m).measurable_encoder).comp
        (measurable_pi_iff.mpr fun t ↦ hq_meas.comp (measurable_pi_apply t)) },
    fun m _ ↦ hM_ge1 m, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hdim
    filter_upwards [eventually_ge_atTop 1] with m hm1
    have hm := hCd_rate m hm1
    have hm_le : Real.logb 2 (M m) / (m : ℝ) ≤ (n : ℝ) * R + (n : ℝ) * η := by
      have hη_le : η / 10 ≤ (n : ℝ) * η := by nlinarith
      linarith
    have hdiv : Real.logb 2 (M m) / ((m : ℝ) * (n : ℝ)) ≤
        ((n : ℝ) * R + (n : ℝ) * η) / (n : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right hm_le hn_pos.le
    have hrhs : ((n : ℝ) * R + (n : ℝ) * η) / (n : ℝ) = R + η := by
      field_simp [hn_pos.ne']
    linarith
  · have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast hdim
    filter_upwards [eventually_ge_atTop 1, hCd_dist] with m hm1 hm_dist
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    let C_m : RateDistortionCode E E m (M m) :=
      { encoder := fun x ↦ (Cd m).encoder (fun t ↦ q (x t))
        decoder := fun idx t ↦ rep ((Cd m).decoder idx t)
        measurable_encoder := ((Cd m).measurable_encoder).comp
          (measurable_pi_iff.mpr fun t ↦ hq_meas.comp (measurable_pi_apply t)) }
    let Pm : Measure (Fin m → E) := Measure.pi fun _ : Fin m ↦ P
    let qBlock : (Fin m → E) → (Fin m → Fin (k + 1)) := fun x t ↦ q (x t)
    have hqBlock_meas : Measurable qBlock :=
      measurable_pi_iff.mpr fun t ↦ hq_meas.comp (measurable_pi_apply t)
    have hmap_qBlock : Pm.map qBlock = Measure.pi fun _ : Fin m ↦ P_disc :=
      Measure.pi_map_pi fun _ ↦ hq_meas.aemeasurable
    let F_disc : (Fin m → Fin (k + 1)) → ℝ := fun a ↦
      (∑ t : Fin m, dDisc (a t) ((Cd m).decoder ((Cd m).encoder a) t)) / (m : ℝ)
    have hF_int_eq : ∫ x : Fin m → E, F_disc (qBlock x) ∂Pm =
        avgBlockDistortion P_disc dDisc (Cd m) := by
      rw [← integral_map hqBlock_meas.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
        hmap_qBlock, avgBlockDistortion_def]
    have hcoord_err : ∀ t : Fin m,
        Integrable (fun x : Fin m → E ↦ ‖x t - rep (q (x t))‖ ^ 2) Pm ∧
        ∫ x : Fin m → E, ‖x t - rep (q (x t))‖ ^ 2 ∂Pm = ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P :=
      fun t ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin m ↦ P) t
        have hmp_eq : Pm.map (fun x : Fin m → E ↦ x t) = P := hmp.map_eq
        have hint_u := hqerr_int P h2P
        have hint_aesm : AEStronglyMeasurable (fun u : E ↦ ‖u - rep (q u)‖ ^ 2)
            (Pm.map fun x : Fin m → E ↦ x t) := hmp_eq.symm ▸ hint_u.aestronglyMeasurable
        have hint_t : Integrable (fun x : Fin m → E ↦ ‖x t - rep (q (x t))‖ ^ 2) Pm :=
          (integrable_map_measure hint_aesm (measurable_pi_apply t).aemeasurable).mp
            (hmp_eq.symm ▸ hint_u)
        have heq_t : ∫ x : Fin m → E, ‖x t - rep (q (x t))‖ ^ 2 ∂Pm =
            ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P := by
          rw [← hmp_eq, integral_map (measurable_pi_apply t).aemeasurable hint_aesm]
        exact ⟨hint_t, heq_t⟩
    have hcoord_disc : ∀ t : Fin m,
        Integrable
          (fun x : Fin m → E ↦ dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t))
          Pm := fun t ↦ by
      let B : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
        fun p : Fin (k + 1) × Fin (k + 1) ↦ |dDisc p.1 p.2|
      have hmeas_t : Measurable (fun x : Fin m → E ↦
          dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)) :=
        (Measurable.of_discrete (α := Fin m → Fin (k + 1))
          (f := fun a ↦ dDisc (a t) ((Cd m).decoder ((Cd m).encoder a) t))).comp hqBlock_meas
      exact Integrable.of_bound hmeas_t.aestronglyMeasurable B
        (ae_of_all _ fun x ↦ Finset.le_sup' (fun p : Fin (k + 1) × Fin (k + 1) ↦ |dDisc p.1 p.2|)
          (Finset.mem_univ (q (x t), (Cd m).decoder ((Cd m).encoder (qBlock x)) t)))
    have hpt_m : ∀ (t : Fin m) (x : Fin m → E),
        ‖x t - C_m.decoder (C_m.encoder x) t‖ ^ 2 ≤
          (1 + α) * ((n : ℝ) * dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)) +
          (1 + α⁻¹) * ‖x t - rep (q (x t))‖ ^ 2 := fun t x ↦ by
      have heq_vec : x t - C_m.decoder (C_m.encoder x) t =
          (rep (q (x t)) - rep ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)) +
            (x t - rep (q (x t))) := by
        dsimp [C_m, qBlock]; abel
      have hnd : (n : ℝ) * dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t) =
          ‖rep (q (x t)) - rep ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)‖ ^ 2 := by
        dsimp [dDisc]; field_simp [hn_pos.ne']
      rw [heq_vec, hnd]
      exact norm_add_sq_le_one_add _ _ hα_pos
    have hsum_mse : ∀ t : Fin m,
        ∫ x : Fin m → E, ‖x t - C_m.decoder (C_m.encoder x) t‖ ^ 2 ∂Pm ≤
          (1 + α) * ((n : ℝ) *
            ∫ x : Fin m → E, dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t) ∂Pm) +
          (1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P := fun t ↦ by
      have hrhs_t : Integrable (fun x : Fin m → E ↦
          (1 + α) * ((n : ℝ) * dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)) +
          (1 + α⁻¹) * ‖x t - rep (q (x t))‖ ^ 2) Pm :=
        (((hcoord_disc t).const_mul (n : ℝ)).const_mul (1 + α)).add
          ((hcoord_err t).1.const_mul (1 + α⁻¹))
      have hm_t := integral_mono (integrable_euclideanBlockMSE_coord h2P C_m t) hrhs_t (hpt_m t)
      rw [integral_add (((hcoord_disc t).const_mul (n : ℝ)).const_mul (1 + α))
        ((hcoord_err t).1.const_mul (1 + α⁻¹)), integral_const_mul, integral_const_mul,
        integral_const_mul, (hcoord_err t).2] at hm_t
      exact hm_t
    have hsum_total :
        ∑ t : Fin m, ∫ x : Fin m → E, ‖x t - C_m.decoder (C_m.encoder x) t‖ ^ 2 ∂Pm ≤
          (1 + α) * ((n : ℝ) * (m : ℝ) * avgBlockDistortion P_disc dDisc (Cd m)) +
          (m : ℝ) * ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) := by
      have h_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hsum_mse t
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h_le
      have hF_sum : (∑ t : Fin m,
            ∫ x : Fin m → E, dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t) ∂Pm) =
          (m : ℝ) * avgBlockDistortion P_disc dDisc (Cd m) := by
        rw [← integral_finsetSum Finset.univ fun t _ ↦ hcoord_disc t]
        have hrew : (fun x : Fin m → E ↦
            ∑ t : Fin m, dDisc (q (x t)) ((Cd m).decoder ((Cd m).encoder (qBlock x)) t)) =
            fun x ↦ (m : ℝ) * F_disc (qBlock x) := funext fun x ↦ by
          dsimp [F_disc, qBlock]; field_simp [hm_pos.ne']
        rw [hrew, integral_const_mul, hF_int_eq]
      rw [hF_sum] at h_le
      linarith
    have hmse_cm : euclideanBlockMSE P C_m ≤
        (1 + α) * avgBlockDistortion P_disc dDisc (Cd m) +
        ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) / (n : ℝ) := by
      rw [euclideanBlockMSE_eq_sum h2P C_m]
      have hinv_nn : 0 ≤ ((m : ℝ) * (n : ℝ))⁻¹ := by positivity
      calc ((m : ℝ) * (n : ℝ))⁻¹ *
            ∑ t : Fin m, ∫ x : Fin m → E, ‖x t - C_m.decoder (C_m.encoder x) t‖ ^ 2 ∂Pm
          ≤ ((m : ℝ) * (n : ℝ))⁻¹ *
              ((1 + α) * ((n : ℝ) * (m : ℝ) * avgBlockDistortion P_disc dDisc (Cd m)) +
                (m : ℝ) * ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left hsum_total hinv_nn
        _ = (1 + α) * avgBlockDistortion P_disc dDisc (Cd m) +
              ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) / (n : ℝ) := by
            field_simp [hm_pos.ne', hn_pos.ne']
    have herr_term : ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) / (n : ℝ) ≤ η / 20 := by
      have hnn : 0 ≤ ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hnum : (1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P ≤ η / 20 := by
        have h20 : (1 + α⁻¹) * δ = η / 20 := by
          have hpos : 1 + α⁻¹ ≠ 0 := by positivity
          dsimp [δ]; field_simp [hpos]
        nlinarith [mul_pos (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < 1 + α⁻¹)]
      calc ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) / (n : ℝ)
          ≤ ((1 + α⁻¹) * ∫ u : E, ‖u - rep (q u)‖ ^ 2 ∂P) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) hnn) zero_lt_one h1_le_n
        _ ≤ η / 20 := by rw [div_one]; exact hnum
    have hbd_nn : 0 ≤ 1 + α := by positivity
    have hprod_le : (1 + α) * avgBlockDistortion P_disc dDisc (Cd m) ≤
        (1 + α) * (D + (14 / 30 : ℝ) * η) := by
      refine mul_le_mul_of_nonneg_left ?_ hbd_nn
      linarith
    have hαD : α * D ≤ η / 6 := by
      calc α * D ≤ α * (D + 1) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
        _ ≤ (η / (6 * (D + 1))) * (D + 1) :=
            mul_le_mul_of_nonneg_right hα_le_eta (by linarith)
        _ = η / 6 := by field_simp [show D + 1 ≠ 0 by linarith]
    have h14 : (1 + α) * ((14 / 30 : ℝ) * η) ≤ (7 / 10 : ℝ) * η := by
      nlinarith
    linarith

/-- Coupling upper bound for the operational Euclidean rate–distortion function: any single-letter
coupling `γ` with `γ.fst = P`, `MemLp Prod.snd 2 γ`, MSE at most `(finrank ℝ E) * D`, and
`mutualInfo γ ≤ ENNReal.ofReal ((finrank ℝ E) * log 2 * R)` (`R ≥ 0`) yields
`operationalEuclideanRD P D ≤ ENNReal.ofReal R`. -/
theorem operationalEuclideanRD_le_of_coupling [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (h2P : MemLp id 2 P)
    (hdim : 0 < Module.finrank ℝ E) {γ : Measure (E × E)} [IsProbabilityMeasure γ]
    (hfst : γ.fst = P) (h2_snd : MemLp Prod.snd 2 γ) {D R : ℝ} (hR0 : 0 ≤ R)
    (hmse : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ ≤ (Module.finrank ℝ E : ℝ) * D)
    (hmi : mutualInfo γ ≤ ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * Real.log 2 * R)) :
    operationalEuclideanRD P D ≤ ENNReal.ofReal R :=
  operationalEuclideanRD_le_of_isAchievableEuclideanRDRate
    (isAchievableEuclideanRDRate_of_coupling h2P hdim hfst h2_snd hR0 hmse hmi)

end CouplingAchievability

end InformationTheory

end
