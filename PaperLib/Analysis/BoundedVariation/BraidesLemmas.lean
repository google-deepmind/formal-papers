module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Braides–Dal Maso Grid Mean-Value and Braides Measure-Theoretic Supremum Lemmas

This module formalizes two foundational real-analysis and measure-theoretic lemmas used in
one-dimensional variational homogenization and $\Gamma$-convergence:

1. **Braides–Dal Maso periodic mean-value grid lemma** (Braides and Dal Maso 1997, Lemma 4.2):
   for a continuous compactly supported function $\psi : \mathbb{R} \to \mathbb{R}$ and period
   $\eta > 0$, the whole-line integral $\int_{\mathbb{R}} \psi$ equals the integral over $[0, \eta)$
   of the periodized series $x \mapsto \sum_{k \in \mathbb{Z}} \psi(x + k \eta)$, and by the
   intermediate value theorem there exists a grid phase $x_0 \in [0, \eta]$ such that
   $\int_{\mathbb{R}} \psi(x)\,\mathrm{d}x = \eta \sum_{k \in \mathbb{Z}} \psi(x_0 + k \eta)$.
2. **Braides measure-theoretic supremum lemma** (Braides 2002, Lemma 15.2):
   if $\Omega \subseteq \mathbb{R}$ is open, $\alpha : \mathcal{P}(\mathbb{R}) \to [0, \infty]$ is
   monotone and superadditive on disjoint open subsets of $\Omega$, $\kappa$ is a Borel measure on
   $\mathbb{R}$ finite on $\Omega$, and $(\varphi_i)_{i \in \iota}$ is a finite family of
   measurable functions satisfying $\int_A^- \varphi_i\,\mathrm{d}\kappa \le \alpha(A)$ for every
   open $A \subseteq \Omega$, then $\int_A^- (\sup_i \varphi_i)\,\mathrm{d}\kappa \le \alpha(A)$
   for every open $A \subseteq \Omega$. We also provide `open_set_lower_bound_of_Ioo`, transferring
   measure-below-set-function bounds from open intervals to arbitrary open subsets of $\Omega$ via
   connected components.

## Main declarations

* `MeasureTheory.summable_shift_add_mul_of_hasCompactSupport`,
  `MeasureTheory.continuousOn_tsum_add_mul_of_hasCompactSupport`: finite-support summability and
  continuity of the $\eta$-periodization $x \mapsto \sum_{k \in \mathbb{Z}} \psi(x + k \eta)$.
* `MeasureTheory.integral_eq_integral_Ico_finsetSum_add_mul`,
  `MeasureTheory.integral_eq_integral_Ico_tsum_add_mul`: periodization identity on $[0, \eta)$ in
  both `Finset ℤ` and `tsum` forms.
* `MeasureTheory.exists_integral_eq_mul_tsum_shift`,
  `MeasureTheory.exists_integral_eq_mul_finsetSum_shift`: Braides–Dal Maso periodic mean-value grid
  point selection on $[0, \eta]$ in both `tsum` and arbitrary-covering `Finset ℤ` forms, plus
  `MeasureTheory.exists_integral_eq_mul_tsum_shift_tent` (concrete tent-function witness on
  $[0, 2]$).
* `MeasureTheory.open_set_lower_bound_of_Ioo`: transfer of $\lambda(A) \le \alpha(A)$ from open
  intervals to arbitrary open subsets $A \subseteq \Omega$ for monotone superadditive $\alpha$.
* `MeasureTheory.setLIntegral_iSup_le_of_superadditive`: Braides' supremum lemma on open subsets of
  $\mathbb{R}$, plus `MeasureTheory.setLIntegral_iSup_le_of_superadditive_unitInterval_witness` on
  $(0, 1)$ with $\iota = \mathrm{Fin}\,2$ and $\kappa = \mathrm{volume}$.

## References

* Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt, *Eigendamage: an Eigendeformation model for
  the variational approximation of cohesive fracture -- a one-dimensional case study*,
  arXiv:2106.06470 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Braides–Dal Maso periodic mean-value grid lemma -/

section PeriodicGridMeanValue

private lemma exists_finset_cover_shift_support {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ)
    {η : ℝ} (hη : 0 < η) {a b : ℝ} :
    ∃ F : Finset ℤ, ∀ x ∈ Icc a b, ∀ k : ℤ, ψ (x + k * η) ≠ 0 → k ∈ F := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℕ := Nat.ceil ((max R 0 + max |a| |b|) / η) + 1
  refine ⟨Finset.Icc (-(M : ℤ)) (M : ℤ), fun x hx k hk ↦ ?_⟩
  have hmem : x + k * η ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport ψ hk)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hx_abs : |x| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [hx.1, le_abs_self (-a), abs_neg a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hkη : |k * η| ≤ max R 0 + max |a| |b| := by
    have htri : |k * η| ≤ |x + k * η| + |x| := by
      calc |k * η| = |(x + k * η) - x| := by ring_nf
        _ ≤ |x + k * η| + |x| := abs_sub _ _
    linarith [le_max_left R 0]
  rw [abs_mul, abs_of_pos hη] at hkη
  have hk_div : |(k : ℝ)| ≤ (max R 0 + max |a| |b|) / η := (le_div_iff₀ hη).mpr hkη
  have hk_le_M : |(k : ℝ)| ≤ (M : ℝ) := by
    have hceil : (max R 0 + max |a| |b|) / η ≤ (Nat.ceil ((max R 0 + max |a| |b|) / η) : ℝ) :=
      Nat.le_ceil _
    dsimp [M]; push_cast; linarith
  rw [← Int.cast_abs] at hk_le_M
  have hk_int : |k| ≤ (M : ℤ) := by exact_mod_cast hk_le_M
  rw [Finset.mem_Icc]
  exact abs_le.mp hk_int

/-- For a compactly supported function `ψ : ℝ → ℝ` and `η > 0`, the shifted sequence
`k ↦ ψ (x + k * η)` has finite support and is summable at every `x : ℝ`. -/
theorem summable_shift_add_mul_of_hasCompactSupport {ψ : ℝ → ℝ} (hsupp : HasCompactSupport ψ)
    {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (Function.support fun k : ℤ ↦ ψ (x + k * η)).Finite ∧
      Summable (fun k : ℤ ↦ ψ (x + k * η)) := by
  obtain ⟨F, hF⟩ := exists_finset_cover_shift_support hsupp hη (a := x) (b := x)
  have hfin : (Function.support fun k : ℤ ↦ ψ (x + k * η)).Finite :=
    F.finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr (hF x ⟨le_rfl, le_rfl⟩ k hk)
  exact ⟨hfin, summable_of_ne_finset_zero fun k hk ↦ by
    by_contra hne
    exact hk (hF x ⟨le_rfl, le_rfl⟩ k hne)⟩

/-- Continuity of the periodized series `x ↦ ∑' k : ℤ, ψ (x + k * η)` on any compact interval
`Icc a b` when `ψ` is continuous and compactly supported and `0 < η`. -/
theorem continuousOn_tsum_add_mul_of_hasCompactSupport {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    ContinuousOn (fun x ↦ ∑' k : ℤ, ψ (x + k * η)) (Icc a b) := by
  obtain ⟨F, hF⟩ := exists_finset_cover_shift_support hsupp hη (a := a) (b := b)
  have hcont : Continuous (fun x ↦ ∑ k ∈ F, ψ (x + k * η)) := by fun_prop
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  exact tsum_eq_sum fun k hk ↦ by
    by_contra hne
    exact hk (hF x hx k hne)

/-- **Periodization identity (finite-sum form)**: if `ψ : ℝ → ℝ` is continuous with compact support,
`0 < η`, and `F : Finset ℤ` contains all `k : ℤ` for which `ψ` does not vanish identically on
`[k * η, (k + 1) * η)`, then `∫ x, ψ x = ∫ x in Ico 0 η, ∑ k ∈ F, ψ (x + k * η)`. -/
theorem integral_eq_integral_Ico_finsetSum_add_mul {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) {F : Finset ℤ}
    (hF : ∀ x ∈ Ico 0 η, ∀ k : ℤ, ψ (x + k * η) ≠ 0 → k ∈ F) :
    ∫ x, ψ x = ∫ x in Ico 0 η, ∑ k ∈ F, ψ (x + k * η) := by
  have hint : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hsupp
  let S : ℤ → Set ℝ := fun k ↦ Ico (k * η) ((k + 1) * η)
  have hS_meas (k : ℤ) : MeasurableSet (S k) := measurableSet_Ico
  have hS_disj : Pairwise (Disjoint on S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hmul : ((i : ℝ) + 1) * η ≤ (j : ℝ) * η := mul_le_mul_of_nonneg_right hle hη.le
      linarith [hyi.2, hyj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hmul : ((j : ℝ) + 1) * η ≤ (i : ℝ) * η := mul_le_mul_of_nonneg_right hle hη.le
      linarith [hyj.2, hyi.1]
  have hS_union : (⋃ k : ℤ, S k) = univ := by
    ext y
    simp only [mem_iUnion, S, mem_Ico, mem_univ, iff_true]
    refine ⟨⌊y / η⌋, ?_, ?_⟩
    · exact (le_div_iff₀ hη).mp (Int.floor_le (y / η))
    · exact (div_lt_iff₀ hη).mp (Int.lt_floor_add_one (y / η))
  have hsupp_in : Function.support ψ ⊆ ⋃ k ∈ F, S k := by
    intro y hy
    have hy_univ : y ∈ ⋃ k : ℤ, S k := hS_union.symm ▸ mem_univ y
    obtain ⟨k, hkS⟩ := mem_iUnion.mp hy_univ
    refine mem_biUnion ?_ hkS
    have hx_mem : y - k * η ∈ Ico 0 η := ⟨by linarith [hkS.1], by linarith [hkS.2]⟩
    refine hF (y - k * η) hx_mem k ?_
    simpa [sub_add_cancel] using hy
  calc
    ∫ x, ψ x = ∫ x in ⋃ k ∈ F, S k, ψ x := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Function.notMem_support.mp fun hmem ↦ hx (hsupp_in hmem)
    _ = ∑ k ∈ F, ∫ x in S k, ψ x := by
      rw [integral_biUnion_finset F (fun k _ ↦ hS_meas k)
        (fun i _ j _ hij ↦ hS_disj hij) (fun k _ ↦ hint.integrableOn)]
    _ = ∑ k ∈ F, ∫ x in Ico 0 η, ψ (x + k * η) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmp := measurePreserving_add_right volume ((k : ℝ) * η)
      have hemb : MeasurableEmbedding (fun x : ℝ ↦ x + (k : ℝ) * η) :=
        measurableEmbedding_addRight ((k : ℝ) * η)
      have himg : (fun x : ℝ ↦ x + (k : ℝ) * η) '' Ico 0 η = S k := by
        ext y
        simp only [mem_image, mem_Ico, S]
        constructor
        · rintro ⟨x, ⟨hx0, hxη⟩, rfl⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨y - k * η, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩
      rw [← himg, hmp.setIntegral_image_emb hemb]
    _ = ∫ x in Ico 0 η, ∑ k ∈ F, ψ (x + k * η) := by
      symm
      exact integral_finsetSum F fun k _ ↦
        ((hψ.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ico_subset_Icc_self

/-- **Braides–Dal Maso periodization identity** (1997, Lemma 4.2): for every continuous compactly
supported `ψ : ℝ → ℝ` and `0 < η`, `∫ x, ψ x = ∫ x in Ico 0 η, ∑' k : ℤ, ψ (x + k * η)`. -/
theorem integral_eq_integral_Ico_tsum_add_mul {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) :
    ∫ x, ψ x = ∫ x in Ico 0 η, ∑' k : ℤ, ψ (x + k * η) := by
  obtain ⟨F, hF⟩ := exists_finset_cover_shift_support hsupp hη (a := 0) (b := η)
  rw [integral_eq_integral_Ico_finsetSum_add_mul hψ hsupp hη
    (fun x hx ↦ hF x (Ico_subset_Icc_self hx))]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
  symm
  exact tsum_eq_sum fun k hk ↦ by
    by_contra hne
    exact hk (hF x (Ico_subset_Icc_self hx) k hne)

/-- **Braides–Dal Maso periodic mean-value grid lemma** (`tsum` form; Braides–Dal Maso 1997,
Lemma 4.2): for `ψ : ℝ → ℝ` continuous with compact support and `0 < η`, there exists a grid phase
`x₀ ∈ Icc 0 η` at which `k ↦ ψ (x₀ + k * η)` has finite support (hence is summable) and
`∫ x, ψ x = η * ∑' k : ℤ, ψ (x₀ + k * η)`. -/
theorem exists_integral_eq_mul_tsum_shift {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ ∈ Icc 0 η,
      (Function.support fun k : ℤ ↦ ψ (x₀ + k * η)).Finite ∧
      Summable (fun k : ℤ ↦ ψ (x₀ + k * η)) ∧
      ∫ x, ψ x = η * ∑' k : ℤ, ψ (x₀ + k * η) := by
  let Φ : ℝ → ℝ := fun x ↦ ∑' k : ℤ, ψ (x + k * η)
  have hΦ_cont : ContinuousOn Φ (Icc 0 η) :=
    continuousOn_tsum_add_mul_of_hasCompactSupport hψ hsupp hη 0 η
  have hne : (Icc 0 η).Nonempty := nonempty_Icc.mpr hη.le
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hΦ_cont
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hΦ_cont
  have hΦ_int : IntegrableOn Φ (Icc 0 η) volume := hΦ_cont.integrableOn_compact isCompact_Icc
  have hvol_lt : volume (Icc 0 η) < ⊤ := by simp [Real.volume_Icc]
  have hvol : volume.real (Icc 0 η) = η := by simp [Real.volume_real_Icc, hη.le]
  have h_ico_icc : ∫ x in Ico 0 η, Φ x = ∫ x in Icc 0 η, Φ x :=
    setIntegral_congr_set Ico_ae_eq_Icc
  have h_le : η * Φ x_min ≤ ∫ x in Icc 0 η, Φ x := by
    calc
      η * Φ x_min = ∫ _ in Icc 0 η, Φ x_min := by
        rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ x in Icc 0 η, Φ x :=
        setIntegral_mono_on (integrableOn_const hvol_lt.ne) hΦ_int measurableSet_Icc
          fun x hx ↦ hmin hx
  have h_ge : ∫ x in Icc 0 η, Φ x ≤ η * Φ x_max := by
    calc
      ∫ x in Icc 0 η, Φ x ≤ ∫ _ in Icc 0 η, Φ x_max :=
        setIntegral_mono_on hΦ_int (integrableOn_const hvol_lt.ne) measurableSet_Icc
          fun x hx ↦ hmax hx
      _ = η * Φ x_max := by rw [setIntegral_const, smul_eq_mul, hvol]
  let avg : ℝ := (∫ x, ψ x) / η
  have h_eq_int : ∫ x, ψ x = ∫ x in Icc 0 η, Φ x :=
    (integral_eq_integral_Ico_tsum_add_mul hψ hsupp hη).trans h_ico_icc
  have havg_mem : avg ∈ Icc (Φ x_min) (Φ x_max) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hη, mul_comm]; linarith
    · rw [div_le_iff₀ hη, mul_comm]; linarith
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hΦ_cont.surjOn_Icc hx_min hx_max havg_mem
  obtain ⟨hfin, hsum⟩ := summable_shift_add_mul_of_hasCompactSupport hsupp hη x₀
  refine ⟨x₀, hx₀, hfin, hsum, ?_⟩
  have hmul : η * Φ x₀ = ∫ x, ψ x := by
    rw [hx₀_eq]; dsimp [avg]; exact mul_div_cancel₀ _ hη.ne'
  exact hmul.symm

/-- **Braides–Dal Maso periodic mean-value grid lemma** (`Finset ℤ` form): for `ψ : ℝ → ℝ`
continuous with compact support and `0 < η`, there exists `x₀ ∈ Icc 0 η` such that for every
finite set `F : Finset ℤ` covering the nonzero grid evaluations at `x₀`,
`∫ x, ψ x = η * ∑ k ∈ F, ψ (x₀ + k * η)`. -/
theorem exists_integral_eq_mul_finsetSum_shift {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {η : ℝ} (hη : 0 < η) :
    ∃ x₀ ∈ Icc 0 η, ∀ F : Finset ℤ, (∀ k : ℤ, ψ (x₀ + k * η) ≠ 0 → k ∈ F) →
      ∫ x, ψ x = η * ∑ k ∈ F, ψ (x₀ + k * η) := by
  obtain ⟨x₀, hx₀, -, -, heq⟩ := exists_integral_eq_mul_tsum_shift hψ hsupp hη
  refine ⟨x₀, hx₀, fun F hF ↦ ?_⟩
  rw [heq, tsum_eq_sum fun k hk ↦ by
    by_contra hne
    exact hk (hF k hne)]

/-- Non-vacuity witness for `exists_integral_eq_mul_tsum_shift`: the continuous tent function
`x ↦ max 0 (1 - |x - 1|)` supported in `[0, 2]` has positive integral and admits a period-`1` grid
phase `x₀ ∈ [0, 1]` with `∫ x, ψ x = ∑' k : ℤ, ψ (x₀ + k)` and nonzero sum. -/
theorem exists_integral_eq_mul_tsum_shift_tent :
    let ψ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - 1|)
    Continuous ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, ψ x ∧
      ∃ x₀ ∈ Icc (0 : ℝ) 1,
        Summable (fun k : ℤ ↦ ψ (x₀ + k)) ∧
        ∫ x, ψ x = ∑' k : ℤ, ψ (x₀ + k) := by
  let ψ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - 1|)
  have hcont : Continuous ψ :=
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
  have hsupp : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun x hx ↦ ?_
    dsimp [ψ]
    rw [max_eq_left_iff]
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx0 | hx2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hpos : 0 < ∫ x, ψ x := by
    have hint : Integrable ψ volume := hcont.integrable_of_hasCompactSupport hsupp
    have hnn : 0 ≤ᶠ[ae volume] ψ := Eventually.of_forall fun x ↦ le_max_left 0 _
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsub : Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Function.support ψ := fun x hx ↦ by
      rw [Function.mem_support]
      dsimp [ψ]
      have habs : |x - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hgt : 0 < max (0 : ℝ) (1 - |x - 1|) :=
        lt_of_lt_of_le (by linarith) (le_max_right 0 (1 - |x - 1|))
      exact hgt.ne'
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]; norm_num) (measure_mono hsub)
  obtain ⟨x₀, hx₀, -, hsum, heq⟩ := exists_integral_eq_mul_tsum_shift hcont hsupp zero_lt_one
  refine ⟨hcont, hsupp, hpos, x₀, hx₀, ?_, ?_⟩
  · simpa [mul_one] using hsum
  · simpa [mul_one] using heq

end PeriodicGridMeanValue

/-! ### 2. Open-interval-to-open-set transfer and Braides' measure-theoretic supremum lemma -/

section SuperadditiveSupremum

private lemma isOpen_ordConnected_eq_intervals {C : Set ℝ} (hCo : IsOpen C)
    (hCord : OrdConnected C) (hne : C.Nonempty) :
    (∃ a b : ℝ, a < b ∧ C = Ioo a b) ∨ (∃ a : ℝ, C = Ioi a) ∨
      (∃ b : ℝ, C = Iio b) ∨ C = univ := by
  by_cases hB : BddBelow C
  · by_cases hA : BddAbove C
    · left
      have hmem : ∀ y ∈ C, sInf C < y ∧ y < sSup C := fun y hy ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo y hy
        have h1 : y - ε / 2 ∈ C := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y - ε / 2 - y = -(ε / 2) := by ring
          rw [this, abs_neg, abs_of_pos (half_pos hε)]; linarith)
        have h2 : y + ε / 2 ∈ C := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y + ε / 2 - y = ε / 2 := by ring
          rw [this, abs_of_pos (half_pos hε)]; linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hB h1) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hA h2)⟩
      obtain ⟨x₀, hx₀⟩ := hne
      refine ⟨sInf C, sSup C, (hmem x₀ hx₀).1.trans (hmem x₀ hx₀).2,
        ext fun y ↦ ⟨hmem y, fun ⟨hy1, hy2⟩ ↦ ?_⟩⟩
      obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hy1
      obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hy2
      exact hCord.out huC hvC ⟨huy.le, hyv.le⟩
    · right; left
      have hmem : ∀ y ∈ C, sInf C < y := fun y hy ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo y hy
        have h1 : y - ε / 2 ∈ C := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y - ε / 2 - y = -(ε / 2) := by ring
          rw [this, abs_neg, abs_of_pos (half_pos hε)]; linarith)
        exact lt_of_le_of_lt (csInf_le hB h1) (by linarith)
      refine ⟨sInf C, ext fun y ↦ ⟨hmem y, fun hy ↦ ?_⟩⟩
      obtain ⟨u, huC, huy⟩ := exists_lt_of_csInf_lt hne hy
      obtain ⟨v, hvC, hyv⟩ := not_bddAbove_iff.mp hA y
      exact hCord.out huC hvC ⟨huy.le, hyv.le⟩
  · by_cases hA : BddAbove C
    · right; right; left
      have hmem : ∀ y ∈ C, y < sSup C := fun y hy ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hCo y hy
        have h2 : y + ε / 2 ∈ C := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          have : y + ε / 2 - y = ε / 2 := by ring
          rw [this, abs_of_pos (half_pos hε)]; linarith)
        exact lt_of_lt_of_le (by linarith) (le_csSup hA h2)
      refine ⟨sSup C, ext fun y ↦ ⟨hmem y, fun hy ↦ ?_⟩⟩
      obtain ⟨u, huC, huy⟩ := not_bddBelow_iff.mp hB y
      obtain ⟨v, hvC, hyv⟩ := exists_lt_of_lt_csSup hne hy
      exact hCord.out huC hvC ⟨huy.le, hyv.le⟩
    · right; right; right
      refine ext fun y ↦ ⟨fun _ ↦ mem_univ y, fun _ ↦ ?_⟩
      obtain ⟨u, huC, huy⟩ := not_bddBelow_iff.mp hB y
      obtain ⟨v, hvC, hyv⟩ := not_bddAbove_iff.mp hA y
      exact hCord.out huC hvC ⟨huy.le, hyv.le⟩

private lemma alpha_finset_biUnion_le {Ω : Set ℝ} {α : Set ℝ → ℝ≥0∞}
    (hsup : ∀ U V, IsOpen U → IsOpen V → U ⊆ Ω → V ⊆ Ω → Disjoint U V → α U + α V ≤ α (U ∪ V))
    {ι : Type*} (F : Finset ι) {U : ι → Set ℝ}
    (hUo : ∀ i ∈ F, IsOpen (U i)) (hUΩ : ∀ i ∈ F, U i ⊆ Ω)
    (hdisj : (F : Set ι).PairwiseDisjoint U) :
    ∑ i ∈ F, α (U i) ≤ α (⋃ i ∈ F, U i) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_le]
  | insert i₀ s hi₀ ih =>
    have hs_o : ∀ j ∈ s, IsOpen (U j) := fun j hj ↦ hUo j (Finset.mem_insert_of_mem hj)
    have hs_Ω : ∀ j ∈ s, U j ⊆ Ω := fun j hj ↦ hUΩ j (Finset.mem_insert_of_mem hj)
    have hs_disj : (s : Set ι).PairwiseDisjoint U :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s))
    have hdisj₀ : Disjoint (U i₀) (⋃ j ∈ s, U j) := by
      rw [disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (fun heq ↦ hi₀ (heq ▸ hj))
    have hs_union_o : IsOpen (⋃ j ∈ s, U j) := isOpen_biUnion hs_o
    have hs_union_Ω : (⋃ j ∈ s, U j) ⊆ Ω := iUnion₂_subset hs_Ω
    rw [Finset.sum_insert hi₀, Finset.set_biUnion_insert]
    calc
      α (U i₀) + ∑ j ∈ s, α (U j)
          ≤ α (U i₀) + α (⋃ j ∈ s, U j) := add_le_add_right (ih hs_o hs_Ω hs_disj) _
      _ ≤ α (U i₀ ∪ ⋃ j ∈ s, U j) :=
          hsup (U i₀) (⋃ j ∈ s, U j) (hUo i₀ (Finset.mem_insert_self i₀ s)) hs_union_o
            (hUΩ i₀ (Finset.mem_insert_self i₀ s)) hs_union_Ω hdisj₀

/-- **Transfer from open intervals to open sets on `ℝ`**: if `α : Set ℝ → ℝ≥0∞` is monotone and
superadditive on disjoint open subsets of `Ω ⊆ ℝ` (note `Ω` itself need not be bounded), `μ` is a
measure on `ℝ`, and `μ (Ioo a b) ≤ α (Ioo a b)` for every open interval `Ioo a b ⊆ Ω`, then
`μ A ≤ α A` for every open subset `A ⊆ Ω`. -/
theorem open_set_lower_bound_of_Ioo {Ω : Set ℝ} {α : Set ℝ → ℝ≥0∞}
    (hmono : ∀ U V, IsOpen U → IsOpen V → U ⊆ V → V ⊆ Ω → α U ≤ α V)
    (hsup : ∀ U V, IsOpen U → IsOpen V → U ⊆ Ω → V ⊆ Ω → Disjoint U V → α U + α V ≤ α (U ∪ V))
    (μ : Measure ℝ) (hIoo : ∀ a b : ℝ, Ioo a b ⊆ Ω → μ (Ioo a b) ≤ α (Ioo a b))
    {A : Set ℝ} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    μ A ≤ α A := by
  have hcomp_le : ∀ C : Set ℝ, IsOpen C → OrdConnected C → C.Nonempty → C ⊆ A → μ C ≤ α C := by
    intro C hCo hCord hne hCA
    have hCΩ : C ⊆ Ω := hCA.trans hAΩ
    rcases isOpen_ordConnected_eq_intervals hCo hCord hne with
      ⟨a, b, _, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
    · exact hIoo a b hCΩ
    · have hu : Ioi a = ⋃ n : ℕ, Ioo a (a + (n + 1 : ℝ)) := by
        ext x
        simp only [mem_Ioi, mem_iUnion, mem_Ioo]
        refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
        exact ⟨n, hx, by linarith⟩
      have hmono_seq : Monotone (fun n : ℕ ↦ Ioo a (a + (n + 1 : ℝ))) := fun m n hmn x hx ↦
        ⟨hx.1, hx.2.trans_le (by gcongr)⟩
      calc
        μ (Ioi a) = ⨆ n : ℕ, μ (Ioo a (a + (n + 1 : ℝ))) := by
          rw [hu, hmono_seq.measure_iUnion]
        _ ≤ α (Ioi a) := by
          refine iSup_le fun n ↦ (hIoo a (a + (n + 1 : ℝ)) ?_).trans ?_
          · exact (subset_iUnion (fun k : ℕ ↦ Ioo a (a + (k + 1 : ℝ))) n).trans (hu ▸ hCΩ)
          · exact hmono _ (Ioi a) isOpen_Ioo isOpen_Ioi
              ((subset_iUnion (fun k : ℕ ↦ Ioo a (a + (k + 1 : ℝ))) n).trans (hu ▸ Subset.rfl)) hCΩ
    · have hu : Iio b = ⋃ n : ℕ, Ioo (b - (n + 1 : ℝ)) b := by
        ext x
        simp only [mem_Iio, mem_iUnion, mem_Ioo]
        refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (b - x)
        exact ⟨n, by linarith, hx⟩
      have hmono_seq : Monotone (fun n : ℕ ↦ Ioo (b - (n + 1 : ℝ)) b) := fun m n hmn x hx ↦
        ⟨lt_of_le_of_lt (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]) hx.1, hx.2⟩
      calc
        μ (Iio b) = ⨆ n : ℕ, μ (Ioo (b - (n + 1 : ℝ)) b) := by
          rw [hu, hmono_seq.measure_iUnion]
        _ ≤ α (Iio b) := by
          refine iSup_le fun n ↦ (hIoo (b - (n + 1 : ℝ)) b ?_).trans ?_
          · exact (subset_iUnion (fun k : ℕ ↦ Ioo (b - (k + 1 : ℝ)) b) n).trans (hu ▸ hCΩ)
          · exact hmono _ (Iio b) isOpen_Ioo isOpen_Iio
              ((subset_iUnion (fun k : ℕ ↦ Ioo (b - (k + 1 : ℝ)) b) n).trans (hu ▸ Subset.rfl)) hCΩ
    · have hu : (univ : Set ℝ) = ⋃ n : ℕ, Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
        ext x
        simp only [mem_univ, mem_iUnion, mem_Ioo, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        obtain ⟨h1, h2⟩ := abs_lt.mp hn
        exact ⟨n, by linarith, by linarith⟩
      have hmono_seq : Monotone (fun n : ℕ ↦ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) :=
        fun m n hmn x hx ↦
          ⟨lt_of_le_of_lt (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]) hx.1,
            hx.2.trans_le (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn])⟩
      calc
        μ univ = ⨆ n : ℕ, μ (Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) := by
          rw [hu, hmono_seq.measure_iUnion]
        _ ≤ α univ := by
          refine iSup_le fun n ↦ (hIoo (-(n + 1 : ℝ)) (n + 1 : ℝ) ?_).trans ?_
          · exact (subset_iUnion (fun k : ℕ ↦ Ioo (-(k + 1 : ℝ)) (k + 1 : ℝ)) n).trans (hu ▸ hCΩ)
          · exact hmono _ univ isOpen_Ioo isOpen_univ (subset_univ _) hCΩ
  let S : Set (Set ℝ) := connectedComponentIn A '' A
  have hS_open : ∀ C : S, IsOpen C.val := by
    rintro ⟨_, ⟨x, _, rfl⟩⟩; exact hA.connectedComponentIn
  have hS_ne : ∀ C : S, C.val.Nonempty := by
    rintro ⟨_, ⟨x, hxA, rfl⟩⟩; exact ⟨x, mem_connectedComponentIn hxA⟩
  have hS_ord : ∀ C : S, OrdConnected C.val := by
    rintro ⟨_, ⟨x, _, rfl⟩⟩
    exact isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  have hS_sub : ∀ C : S, C.val ⊆ A := by
    rintro ⟨_, ⟨x, _, rfl⟩⟩; exact connectedComponentIn_subset A x
  have hS_disj : S.PairwiseDisjoint id := by
    rintro C₁ ⟨x₁, _, rfl⟩ C₂ ⟨x₂, _, rfl⟩ hne
    rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    exact hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)
  have hS_cnt : S.Countable := by
    have hrat : ∀ C : S, ∃ q : ℚ, (q : ℝ) ∈ C.val := fun C ↦ by
      obtain ⟨x, hx⟩ := hS_ne C
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hS_open C) x hx
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      refine ⟨q, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
      linarith
    choose q hq using hrat
    have hinj : Function.Injective q := fun C₁ C₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne))
        (hq C₁) (heq ▸ hq C₂)
    exact Countable.to_set (Function.Injective.countable hinj)
  have hA_eq : A = ⋃ C : S, C.val := ext fun x ↦ by
    simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun hx ↦ ⟨connectedComponentIn A x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩,
      fun ⟨_, ⟨y, _, rfl⟩, hx⟩ ↦ connectedComponentIn_subset A y hx⟩
  have _ : Countable S := hS_cnt.to_subtype
  have hdisj_sub : Pairwise (Disjoint on fun C : S ↦ C.val) := fun C₁ C₂ hne ↦ by
    simpa [Function.onFun] using hS_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne)
  calc
    μ A = μ (⋃ C : S, C.val) := by rw [← hA_eq]
    _ = ∑' C : S, μ C.val := measure_iUnion hdisj_sub fun C ↦ (hS_open C).measurableSet
    _ ≤ ∑' C : S, α C.val := tsum_le_tsum fun C ↦
        hcomp_le C.val (hS_open C) (hS_ord C) (hS_ne C) (hS_sub C)
    _ = ⨆ F : Finset S, ∑ C ∈ F, α C.val := tsum_eq_iSup_sum
    _ ≤ α A := by
      refine iSup_le fun F ↦ ?_
      have hbi : (⋃ C ∈ F, C.val) ⊆ A := iUnion₂_subset fun C _ ↦ hS_sub C
      exact (alpha_finset_biUnion_le hsup F (fun C _ ↦ hS_open C)
        (fun C _ ↦ (hS_sub C).trans hAΩ) (fun C₁ _ C₂ _ hne ↦ hdisj_sub hne)).trans
          (hmono (⋃ C ∈ F, C.val) A (isOpen_biUnion fun C _ ↦ hS_open C) hA hbi hAΩ)

/-- **Braides' measure-theoretic supremum lemma** (Braides 2002, *$\Gamma$-convergence for
Beginners*, Lemma 15.2): let `Ω ⊆ ℝ` be open, `α : Set ℝ → ℝ≥0∞` be monotone and superadditive on
disjoint open subsets of `Ω`, `κ` be a Borel measure on `ℝ` finite on `Ω`, and `φ : ι → ℝ → ℝ≥0∞`
be a finite family of measurable functions satisfying `∫⁻ x in A, φ i x ∂κ ≤ α A` for every `i`
and every open `A ⊆ Ω`. Then `∫⁻ x in A, (⨆ i, φ i x) ∂κ ≤ α A` for every open `A ⊆ Ω`. -/
theorem setLIntegral_iSup_le_of_superadditive {ι : Type*} [Finite ι] {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {α : Set ℝ → ℝ≥0∞}
    (hmono : ∀ U V, IsOpen U → IsOpen V → U ⊆ V → V ⊆ Ω → α U ≤ α V)
    (hsup : ∀ U V, IsOpen U → IsOpen V → U ⊆ Ω → V ⊆ Ω → Disjoint U V → α U + α V ≤ α (U ∪ V))
    (κ : Measure ℝ) (hκ : κ Ω ≠ ⊤) {φ : ι → ℝ → ℝ≥0∞} (hφ_meas : ∀ i, Measurable (φ i))
    (hφ_le : ∀ i, ∀ A, IsOpen A → A ⊆ Ω → ∫⁻ x in A, φ i x ∂κ ≤ α A)
    {A : Set ℝ} (hA : IsOpen A) (hAΩ : A ⊆ Ω) :
    ∫⁻ x in A, (⨆ i : ι, φ i x) ∂κ ≤ α A := by
  classical
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with h_emp | h_ne
  · simp
  let _ := hΩ
  -- Reduce to pairwise disjoint Borel subsets of `A` on which the supremum equals `φ i`.
  let equiv := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Set ℝ := fun m ↦
    {x ∈ A | φ (equiv.symm m) x = ⨆ i : ι, φ i x} \
      ⋃ k : {k : Fin (Fintype.card ι) // k < m},
        {x ∈ A | φ (equiv.symm k.val) x = ⨆ i : ι, φ i x}
  have hmeas_sup : Measurable (fun x : ℝ ↦ ⨆ i : ι, φ i x) := .iSup hφ_meas
  have hE_meas (m : Fin (Fintype.card ι)) :
      MeasurableSet {x ∈ A | φ (equiv.symm m) x = ⨆ i : ι, φ i x} :=
    hA.measurableSet.inter (measurableSet_eq_fun (hφ_meas _) hmeas_sup)
  have hB_meas (m : Fin (Fintype.card ι)) : MeasurableSet (B m) :=
    (hE_meas m).diff (MeasurableSet.iUnion fun k ↦ hE_meas k.val)
  have hB_sub (m : Fin (Fintype.card ι)) : B m ⊆ A := fun x hx ↦ hx.1.1
  have hB_disj : Pairwise (Disjoint on B) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂.2 (mem_iUnion.mpr ⟨⟨m₁, hlt⟩, hx₁.1⟩)
    · exact hx₁.2 (mem_iUnion.mpr ⟨⟨m₂, hgt⟩, hx₂.1⟩)
  have hB_union : (⋃ m : Fin (Fintype.card ι), B m) = A := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨m, hm⟩ ↦ hB_sub m hm, fun hxA ↦ ?_⟩
    have hex : ∃ m : Fin (Fintype.card ι), φ (equiv.symm m) x = ⨆ i : ι, φ i x := by
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : ι ↦ φ i x)
      exact ⟨equiv i, by simpa using hi⟩
    let m₀ := Nat.find (p := fun n : ℕ ↦ ∃ h : n < Fintype.card ι,
      φ (equiv.symm ⟨n, h⟩) x = ⨆ i : ι, φ i x)
      (let ⟨m, hm⟩ := hex; ⟨m.val, m.isLt, hm⟩)
    have hm₀_spec := Nat.find_spec (p := fun n : ℕ ↦ ∃ h : n < Fintype.card ι,
      φ (equiv.symm ⟨n, h⟩) x = ⨆ i : ι, φ i x)
      (let ⟨m, hm⟩ := hex; ⟨m.val, m.isLt, hm⟩)
    obtain ⟨hm₀_lt, hm₀_eq⟩ := hm₀_spec
    refine ⟨⟨m₀, hm₀_lt⟩, ⟨hxA, hm₀_eq⟩, ?_⟩
    simp only [mem_iUnion, Subtype.exists, not_exists]
    intro k hk_lt hk_mem
    have hmin := Nat.find_min (p := fun n : ℕ ↦ ∃ h : n < Fintype.card ι,
      φ (equiv.symm ⟨n, h⟩) x = ⨆ i : ι, φ i x)
      (let ⟨m, hm⟩ := hex; ⟨m.val, m.isLt, hm⟩) hk_lt
    exact hmin ⟨k.isLt, hk_mem.2⟩
  have hB_eq (m : Fin (Fintype.card ι)) {x : ℝ} (hx : x ∈ B m) :
      (⨆ i : ι, φ i x) = φ (equiv.symm m) x := hx.1.2.symm
  -- Truncate at level `M : ℕ` so each piece is a finite measure on `A` and hence inner regular.
  have htrunc_le (M : ℕ) : ∫⁻ x in A, min (⨆ i : ι, φ i x) M ∂κ ≤ α A := by
    let μM : Fin (Fintype.card ι) → Measure ℝ :=
      fun m ↦ (κ.restrict (B m)).withDensity (fun x ↦ min (φ (equiv.symm m) x) M)
    have hκA_lt : κ A < ⊤ := (measure_mono hAΩ).trans_lt hκ.lt_top
    have hμM_fin (m : Fin (Fintype.card ι)) : μM m (B m) ≠ ⊤ := by
      dsimp [μM]
      rw [withDensity_apply _ (hB_meas m), Measure.restrict_restrict (hB_meas m), inter_self]
      refine ((setLIntegral_mono (measurable_const (a := (M : ℝ≥0∞))) fun x _ ↦
        min_le_right _ _).trans_lt ?_).ne
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ((measure_mono (hB_sub m)).trans_lt hκA_lt)
    have hsplit : ∫⁻ x in A, min (⨆ i : ι, φ i x) M ∂κ =
        ∑ m : Fin (Fintype.card ι), μM m (B m) := by
      conv_lhs => rw [← hB_union]
      rw [lintegral_iUnion hB_meas hB_disj]
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [μM]
      rw [withDensity_apply _ (hB_meas m), Measure.restrict_restrict (hB_meas m), inter_self]
      refine setLIntegral_congr_fun (hB_meas m) fun x hx ↦ ?_
      rw [hB_eq m hx]
    rw [hsplit]
    -- Approximate each `B m` from inside by compact `K m ⊆ B m` within `ε / card ι`.
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ₀ : ℝ≥0∞ := (ε : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞)
    have hδ₀_ne : δ₀ ≠ 0 := by
      have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
      exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε.ne', ENNReal.natCast_ne_top _⟩
    have hexK (m : Fin (Fintype.card ι)) :
        ∃ K : Set ℝ, K ⊆ B m ∧ IsCompact K ∧ μM m (B m) ≤ μM m K + δ₀ := by
      obtain ⟨K, hKB, hKc, hdiff⟩ := (hB_meas m).exists_isCompact_sdiff_lt (hμM_fin m) hδ₀_ne
      refine ⟨K, hKB, hKc, ?_⟩
      calc
        μM m (B m) ≤ μM m (K ∪ (B m \ K)) := measure_mono fun x hx ↦
          (em (x ∈ K)).elim Or.inl fun hxK ↦ Or.inr ⟨hx, hxK⟩
        _ ≤ μM m K + μM m (B m \ K) := measure_union_le _ _
        _ ≤ μM m K + δ₀ := add_le_add_right hdiff.le _
    choose K hKB hKc htK using hexK
    have hK_disj : Pairwise (Disjoint on K) := fun m₁ m₂ hne ↦
      (hB_disj hne).mono (hKB m₁) (hKB m₂)
    -- Separate the pairwise disjoint compact subsets `K m ⊆ A` by pairwise disjoint open sets
    -- `U m ⊆ A`.
    have hexU : ∃ U : Fin (Fintype.card ι) → Set ℝ,
        (∀ m, IsOpen (U m)) ∧ (∀ m, K m ⊆ U m) ∧ (∀ m, U m ⊆ A) ∧
          Pairwise (Disjoint on U) := by
      have hexδ (m : Fin (Fintype.card ι)) :
          ∃ δ > 0, Metric.thickening δ (K m) ⊆ A ∧
            ∀ m' ≠ m, Disjoint (Metric.thickening δ (K m)) (Metric.thickening δ (K m')) := by
        obtain ⟨δA, hδA, hthA⟩ := (hKc m).exists_thickening_subset_open hA
          ((hKB m).trans (hB_sub m))
        have hex_pair (m' : {m' : Fin (Fintype.card ι) // m' ≠ m}) :
            ∃ δ > 0, Disjoint (Metric.thickening δ (K m)) (Metric.thickening δ (K m'.val)) := by
          have hdisj_cl : Disjoint (K m) (K m'.val) := hK_disj m'.property.symm
          obtain ⟨δ₀, hδ₀, hth₀⟩ := (hKc m).exists_thickening_subset_open
            (hKc m'.val).isClosed.isOpen_compl hdisj_cl.subset_compl_right
          refine ⟨δ₀ / 2, half_pos hδ₀, Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
          rw [Metric.mem_thickening_iff] at hz₁ hz₂
          obtain ⟨x₁, hx₁, hd₁⟩ := hz₁
          obtain ⟨x₂, hx₂, hd₂⟩ := hz₂
          have hx₂_th : x₂ ∈ Metric.thickening δ₀ (K m) :=
            Metric.mem_thickening_iff.mpr ⟨x₁, hx₁,
              (dist_triangle_left x₂ x₁ z).trans_lt (by linarith)⟩
          exact hth₀ hx₂_th hx₂
        choose δp hδp_pos hδp_disj using hex_pair
        let Sδ : Finset ℝ := insert δA (Finset.univ.image δp)
        have hSδ_ne : Sδ.Nonempty := Finset.insert_nonempty _ _
        let δ := Sδ.min' hSδ_ne
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_min'_iff]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact hδA
          · obtain ⟨m', -, rfl⟩ := Finset.mem_image.mp hy'
            exact hδp_pos m'
        have hδ_le_A : δ ≤ δA := Finset.min'_le Sδ δA (Finset.mem_insert_self _ _)
        refine ⟨δ, hδ_pos, (Metric.thickening_mono hδ_le_A _).trans hthA, fun m' hm' ↦ ?_⟩
        have hmem_img : δp ⟨m', hm'⟩ ∈ Finset.univ.image δp :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hle_p : δ ≤ δp ⟨m', hm'⟩ :=
          Finset.min'_le Sδ _ (Finset.mem_insert_of_mem hmem_img)
        exact (hδp_disj ⟨m', hm'⟩).mono
          (Metric.thickening_mono hle_p _) (Metric.thickening_mono hle_p _)
      choose δm hδm_pos hδm_A hδm_disj using hexδ
      by_cases hcard : Nonempty (Fin (Fintype.card ι))
      · let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δm
        have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
          fun m _ ↦ hδm_pos m
        refine ⟨fun m ↦ Metric.thickening δ (K m), fun m ↦ Metric.isOpen_thickening,
          fun m ↦ Metric.self_subset_thickening hδ_pos (K m),
          fun m ↦ (Metric.thickening_mono (Finset.inf'_le _ (Finset.mem_univ m)) _).trans (hδm_A m),
          fun m₁ m₂ hne ↦ ?_⟩
        have hle₁ : δ ≤ δm m₁ := Finset.inf'_le _ (Finset.mem_univ m₁)
        exact (hδm_disj m₁ m₂ hne.symm).mono
          (Metric.thickening_mono hle₁ _) (Metric.thickening_mono hle₁ _)
      · have hemp : IsEmpty (Fin (Fintype.card ι)) := not_nonempty_iff.mp hcard
        exact ⟨fun m ↦ False.elim (hemp.false m), fun m ↦ False.elim (hemp.false m),
          fun m ↦ False.elim (hemp.false m), fun m ↦ False.elim (hemp.false m),
          fun m ↦ False.elim (hemp.false m)⟩
    obtain ⟨U, hUo, hKU, hUA, hU_disj⟩ := hexU
    have hμK_le_α (m : Fin (Fintype.card ι)) : μM m (K m) ≤ α (U m) := by
      dsimp [μM]
      rw [withDensity_apply _ (hKc m).measurableSet,
        Measure.restrict_restrict (hKc m).measurableSet,
        inter_eq_left.mpr (hKB m)]
      calc
        ∫⁻ x in K m, min (φ (equiv.symm m) x) M ∂κ
            ≤ ∫⁻ x in K m, φ (equiv.symm m) x ∂κ :=
              setLIntegral_mono (hφ_meas _) fun x _ ↦ min_le_left _ _
        _ ≤ ∫⁻ x in U m, φ (equiv.symm m) x ∂κ := lintegral_mono_set (hKU m)
        _ ≤ α (U m) := hφ_le (equiv.symm m) (U m) (hUo m) ((hUA m).trans hAΩ)
    have hsum_δ₀ : ∑ _m : Fin (Fintype.card ι), δ₀ ≤ (ε : ℝ≥0∞) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ₀]
      have hcard_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      rw [ENNReal.mul_div_cancel hcard_ne (ENNReal.natCast_ne_top _)]
    calc
      ∑ m : Fin (Fintype.card ι), μM m (B m)
          ≤ ∑ m : Fin (Fintype.card ι), (μM m (K m) + δ₀) :=
            Finset.sum_le_sum fun m _ ↦ htK m
      _ = (∑ m : Fin (Fintype.card ι), μM m (K m)) + ∑ _m : Fin (Fintype.card ι), δ₀ :=
            Finset.sum_add_distrib
      _ ≤ (∑ m : Fin (Fintype.card ι), α (U m)) + (ε : ℝ≥0∞) :=
            add_le_add (Finset.sum_le_sum fun m _ ↦ hμK_le_α m) hsum_δ₀
      _ ≤ α (⋃ m ∈ (Finset.univ : Finset (Fin (Fintype.card ι))), U m) + (ε : ℝ≥0∞) :=
            add_le_add_left (alpha_finset_biUnion_le hsup Finset.univ (fun m _ ↦ hUo m)
              (fun m _ ↦ (hUA m).trans hAΩ) (fun m₁ _ m₂ _ hne ↦ hU_disj hne)) _
      _ ≤ α A + (ε : ℝ≥0∞) :=
            add_le_add_left (hmono _ A (isOpen_biUnion fun m _ ↦ hUo m) hA
              (iUnion₂_subset fun m _ ↦ hUA m) hAΩ) _
  have hlim : (fun x : ℝ ↦ ⨆ i : ι, φ i x) = fun x ↦ ⨆ M : ℕ, min (⨆ i : ι, φ i x) M := by
    ext x
    apply le_antisymm
    · rcases eq_or_ne (⨆ i : ι, φ i x) ⊤ with htop | hfin
      · rw [htop]
        refine top_le_iff.mpr (eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_))
        obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
        have hc_lt : c < (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hc.ne_top]
          exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hN)).mpr
            hN).trans_eq (ENNReal.ofReal_natCast N)
        have hminN : (N : ℝ≥0∞) ≤ min ⊤ (N : ℝ≥0∞) := le_min le_top le_rfl
        exact hc_lt.trans_le (hminN.trans (le_iSup (fun M : ℕ ↦ min (⊤ : ℝ≥0∞) M) N))
      · obtain ⟨N, hN⟩ := exists_nat_ge (⨆ i : ι, φ i x).toReal
        have hle : (⨆ i : ι, φ i x) ≤ N := by
          rw [← ENNReal.ofReal_toReal hfin]
          exact (ENNReal.ofReal_le_ofReal hN).trans (by simp)
        exact le_iSup_of_le N (by simp [hle])
    · exact iSup_le fun M ↦ min_le_left _ _
  have hmono_M : Monotone (fun M : ℕ ↦ fun x : ℝ ↦ min (⨆ i : ι, φ i x) M) :=
    fun M₁ M₂ h₁₂ x ↦ min_le_min_left _ (Nat.cast_le.mpr h₁₂)
  rw [hlim, lintegral_iSup (fun M ↦ hmeas_sup.min measurable_const) hmono_M]
  exact iSup_le htrunc_le

/-- Non-vacuity witness for `setLIntegral_iSup_le_of_superadditive` on `(0, 1)` with `ι = Fin 2`
and `κ = volume`: for complementary indicator functions `1_{(0, 1/2)}` and `1_{[1/2, 1)}` bounded
against the Lebesgue measure functional `α(A) = volume A`, their supremum has integral `1 ≤ α(0, 1)`
and actually equals `1`. -/
theorem setLIntegral_iSup_le_of_superadditive_unitInterval_witness :
    let Ω : Set ℝ := Ioo 0 1
    let φ : Fin 2 → ℝ → ℝ≥0∞ :=
      ![(Ioo (0 : ℝ) (1 / 2)).indicator 1, (Ico (1 / 2 : ℝ) 1).indicator 1]
    (∀ i, ∀ A, IsOpen A → A ⊆ Ω → ∫⁻ x in A, φ i x ≤ volume A) ∧
      ∫⁻ x in Ω, (⨆ i : Fin 2, φ i x) ≤ volume Ω ∧
      ∫⁻ x in Ω, (⨆ i : Fin 2, φ i x) = 1 := by
  let Ω : Set ℝ := Ioo 0 1
  let φ : Fin 2 → ℝ → ℝ≥0∞ :=
    ![(Ioo (0 : ℝ) (1 / 2)).indicator 1, (Ico (1 / 2 : ℝ) 1).indicator 1]
  have hφ_meas : ∀ i : Fin 2, Measurable (φ i) := fun i ↦ by
    fin_cases i
    · exact measurable_const.indicator measurableSet_Ioo
    · exact measurable_const.indicator measurableSet_Ico
  have hφ_le : ∀ i : Fin 2, ∀ A, IsOpen A → A ⊆ Ω → ∫⁻ x in A, φ i x ≤ volume A := by
    intro i A _ _
    calc
      ∫⁻ x in A, φ i x ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) := by
        refine lintegral_mono fun x ↦ ?_
        fin_cases i
        · change (Ioo (0 : ℝ) (1 / 2)).indicator 1 x ≤ 1
          by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 2)
          · rw [indicator_of_mem hx]; exact le_rfl
          · rw [indicator_of_notMem hx]; exact zero_le_one
        · change (Ico (1 / 2 : ℝ) 1).indicator 1 x ≤ 1
          by_cases hx : x ∈ Ico (1 / 2 : ℝ) 1
          · rw [indicator_of_mem hx]; exact le_rfl
          · rw [indicator_of_notMem hx]; exact zero_le_one
      _ = volume A := by simp
  have hsup_le : ∫⁻ x in Ω, (⨆ i : Fin 2, φ i x) ≤ volume Ω :=
    setLIntegral_iSup_le_of_superadditive isOpen_Ioo
      (fun _ _ _ _ hUV _ ↦ measure_mono hUV)
      (fun _ _ _ hV _ _ hdisj ↦ (measure_union hdisj hV.measurableSet).ge)
      volume (by simp [Real.volume_Ioo]) hφ_meas hφ_le isOpen_Ioo Subset.rfl
  have hval : ∫⁻ x in Ω, (⨆ i : Fin 2, φ i x) = 1 := by
    have hcongr : EqOn (fun x ↦ ⨆ i : Fin 2, φ i x) 1 Ω := fun x hx ↦ by
      change (⨆ i : Fin 2, φ i x) = 1
      have hiSup : (⨆ i : Fin 2, φ i x) = max (φ 0 x) (φ 1 x) := by
        apply le_antisymm
        · refine iSup_le fun i ↦ ?_
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (le_iSup (fun i : Fin 2 ↦ φ i x) 0) (le_iSup (fun i : Fin 2 ↦ φ i x) 1)
      rw [hiSup]
      have hφ0 : φ 0 x = (Ioo (0 : ℝ) (1 / 2)).indicator 1 x := rfl
      have hφ1 : φ 1 x = (Ico (1 / 2 : ℝ) 1).indicator 1 x := rfl
      rw [hφ0, hφ1]
      rcases lt_or_ge x (1 / 2 : ℝ) with hlt | hge
      · have h0 : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, hlt⟩
        have h1 : x ∉ Ico (1 / 2 : ℝ) 1 := fun h ↦ hlt.not_ge h.1
        rw [indicator_of_mem h0, indicator_of_notMem h1]; simp
      · have h0 : x ∉ Ioo (0 : ℝ) (1 / 2) := fun h ↦ hge.not_gt h.2
        have h1 : x ∈ Ico (1 / 2 : ℝ) 1 := ⟨hge, hx.2⟩
        rw [indicator_of_notMem h0, indicator_of_mem h1]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    simp [Real.volume_Ioo]
  exact ⟨hφ_le, hsup_le, hval⟩

end SuperadditiveSupremum

end MeasureTheory

end
