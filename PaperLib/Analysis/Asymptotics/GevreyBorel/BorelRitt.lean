module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Borel–Ritt Smooth Realization on $(0, \infty)$

This module proves the vector-valued Borel–Ritt smooth realization theorem on $(0, \infty)$:
every formal coefficient sequence $c : \mathbb{N} \to E$ in a real normed space is realized as
the all-orders Poincaré asymptotic expansion at $0^+$ of a $C^\infty$ function constructed from a
locally finite cutoff series (`borelRittSeries`) and its canonical `Real.smoothTransition`
instantiation (`borelRittRealization`).

## Main declarations

- `Asymptotics.borelRittSeries`, `Asymptotics.borelRittSeries_def`,
  `Asymptotics.borelRittSeries_apply`: general cutoff Borel–Ritt series
  $f_{\theta, c}(x) = \sum_{k=0}^\infty \theta(\mu_k x) x^k c_k$.
- `Asymptotics.locallyFinite_support_borelRittSeriesTerm`,
  `Asymptotics.borelRittSeries_eq_sum_of_gt`, `Asymptotics.contDiffOn_borelRittSeries`,
  `Asymptotics.hasAllOrdersPoincareExpansion_borelRittSeries`: local finiteness, $C^n$-smoothness,
  and all-orders Poincaré expansion of `borelRittSeries`.
- `Asymptotics.borelRittRealization`, `Asymptotics.borelRittRealization_def`,
  `Asymptotics.borelRittRealization_apply`, `Asymptotics.locallyFinite_support_borelRittTerm`,
  `Asymptotics.borelRittRealization_eq_sum_of_gt`, `Asymptotics.contDiffOn_borelRittRealization`,
  `Asymptotics.hasAllOrdersPoincareExpansion_borelRittRealization`,
  `Asymptotics.exists_contDiffOn_Ioi_hasAllOrdersPoincareExpansion`: canonical smooth Borel–Ritt
  realization on $(0, \infty)$.

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology BigOperators ContDiff

namespace Asymptotics

/-! ### Borel–Ritt Smooth Realization on $(0, \infty)$ -/

section BorelRittScale

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def borelRittScale (c : ℕ → E) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1)

private lemma two_pow_le_borelRittScale (c : ℕ → E) (k : ℕ) : (2 : ℝ) ^ k ≤ borelRittScale c k :=
  le_mul_of_one_le_right (by positivity)
    (by linarith [sum_nonneg fun j (_ : j ∈ range (k + 1)) ↦ norm_nonneg (c j)])

private lemma borelRittScale_pos (c : ℕ → E) (k : ℕ) : 0 < borelRittScale c k :=
  lt_of_lt_of_le (by positivity) (two_pow_le_borelRittScale c k)

private lemma borelRittScale_mono (c : ℕ → E) : Monotone (borelRittScale c) := by
  intro m n hmn
  have h2 : ∑ j ∈ range (m + 1), ‖c j‖ ≤ ∑ j ∈ range (n + 1), ‖c j‖ :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hmn 1)) fun _ _ _ ↦
      norm_nonneg _
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hmn) (by linarith) (by positivity)
    (by positivity)

private lemma norm_div_borelRittScale_le (c : ℕ → E) (k : ℕ) :
    ‖c k‖ * (borelRittScale c k)⁻¹ ≤ (2⁻¹ : ℝ) ^ k := by
  have hmem : ‖c k‖ ≤ ∑ j ∈ range (k + 1), ‖c j‖ :=
    single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hsum_pos : 0 < ∑ j ∈ range (k + 1), ‖c j‖ + 1 := by linarith [norm_nonneg (c k)]
  dsimp [borelRittScale]
  rw [mul_inv, inv_pow]
  calc ‖c k‖ * (((2 : ℝ) ^ k)⁻¹ * (∑ j ∈ range (k + 1), ‖c j‖ + 1)⁻¹)
      = ((2 : ℝ) ^ k)⁻¹ * (‖c k‖ * (∑ j ∈ range (k + 1), ‖c j‖ + 1)⁻¹) := by ring
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * 1 := by gcongr; exact (mul_inv_le_iff₀ hsum_pos).mpr (by linarith)
    _ = ((2 : ℝ) ^ k)⁻¹ := mul_one _

end BorelRittScale

section BorelRitt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General Borel–Ritt series $f_{\theta, c}(x) = \sum_{k=0}^\infty \theta(\mu_k x) x^k c_k$ for an
arbitrary cutoff function $\theta : \mathbb{R} \to \mathbb{R}$ and scales
$\mu_k = 2^k (\sum_{j \le k} \|c_j\| + 1)$. -/
noncomputable def borelRittSeries (θ : ℝ → ℝ) (c : ℕ → E) (x : ℝ) : E :=
  ∑' k : ℕ, (θ ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x) * x ^ k) • c k

/-- Definitional unfolding of `borelRittSeries` as a function of $(\theta, c, x)$. -/
lemma borelRittSeries_def :
    borelRittSeries (E := E) = fun θ c x ↦
      ∑' k : ℕ, (θ ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x) * x ^ k) • c k := rfl

/-- Evaluation formula for `borelRittSeries θ c x`. -/
@[simp, grind =]
lemma borelRittSeries_apply (θ : ℝ → ℝ) (c : ℕ → E) (x : ℝ) :
    borelRittSeries θ c x =
      ∑' k : ℕ, (θ ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x) * x ^ k) • c k := rfl

private lemma borelRittSeriesTerm_eq_zero_of_one_le {θ : ℝ → ℝ} (hθ_zero : ∀ t ≥ 1, θ t = 0)
    (c : ℕ → E) {k : ℕ} {x : ℝ} (hx : 1 ≤ borelRittScale c k * x) :
    (θ (borelRittScale c k * x) * x ^ k) • c k = 0 := by
  rw [hθ_zero _ hx, zero_mul, zero_smul]

private lemma exists_borelRittSeriesTerm_eq_zero_of_gt {θ : ℝ → ℝ} (hθ_zero : ∀ t ≥ 1, θ t = 0)
    (c : ℕ → E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ x > δ, (θ (borelRittScale c k * x) * x ^ k) • c k = 0 := by
  obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
  refine ⟨K, fun k hkK x hx ↦ borelRittSeriesTerm_eq_zero_of_one_le hθ_zero c ?_⟩
  have hK2 : (K + 1 : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := K))
  have hpow : δ⁻¹ ≤ (2 : ℝ) ^ k :=
    hK.le.trans ((by linarith : (K : ℝ) ≤ K + 1).trans
      (hK2.trans (pow_le_pow_right₀ (by norm_num) hkK)))
  exact (inv_mul_cancel₀ hδ.ne').symm.trans_le
    (mul_le_mul (hpow.trans (two_pow_le_borelRittScale c k)) hx.le hδ.le
      (borelRittScale_pos c k).le)

/-- For any cutoff $\theta$ vanishing on $[1, \infty)$, the supports of the Borel–Ritt summands
restricted to $(0, \infty)$ form a locally finite family. -/
theorem locallyFinite_support_borelRittSeriesTerm {θ : ℝ → ℝ} (hθ_zero : ∀ t ≥ 1, θ t = 0)
    (c : ℕ → E) :
    LocallyFinite (fun k : ℕ ↦ Function.support fun x : Ioi (0 : ℝ) ↦
      (θ ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * (x : ℝ)) * (x : ℝ) ^ k) • c k) := by
  intro x₀
  obtain ⟨K, hK⟩ := exists_borelRittSeriesTerm_eq_zero_of_gt hθ_zero c (half_pos x₀.property)
  refine ⟨Subtype.val ⁻¹' Ioi ((x₀ : ℝ) / 2),
    (continuous_subtypeVal.tendsto x₀).eventually (Ioi_mem_nhds (half_lt_self x₀.property)),
    (range K).finite_toSet.subset fun k ⟨x, hx_supp, hx_gt⟩ ↦ ?_⟩
  by_contra hk_not
  exact hx_supp (hK k (not_lt.mp (Finset.mem_range.not.mp hk_not)) (x : ℝ) hx_gt)

/-- Uniform local finiteness of `borelRittSeries θ c` on $(\delta, \infty)$ ($\delta > 0$) whenever
$\theta(t) = 0$ for all $t \ge 1$. -/
theorem borelRittSeries_eq_sum_of_gt {θ : ℝ → ℝ} (hθ_zero : ∀ t ≥ 1, θ t = 0) (c : ℕ → E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x > δ, borelRittSeries θ c x = ∑ k ∈ range K,
      (θ ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x) * x ^ k) • c k := by
  obtain ⟨K, hK⟩ := exists_borelRittSeriesTerm_eq_zero_of_gt hθ_zero c hδ
  exact ⟨K, fun x hx ↦ (borelRittSeries_apply θ c x).trans
    (tsum_eq_sum fun k hk ↦ hK k (not_lt.mp (Finset.mem_range.not.mp hk)) x hx)⟩

/-- For any $C^n$ cutoff $\theta$ vanishing on $[1, \infty)$, `borelRittSeries θ c` is $C^n$-smooth
on $(0, \infty)$. -/
theorem contDiffOn_borelRittSeries {n : ℕ∞} {θ : ℝ → ℝ} (hθ_smooth : ContDiff ℝ n θ)
    (hθ_zero : ∀ t ≥ 1, θ t = 0) (c : ℕ → E) :
    ContDiffOn ℝ n (borelRittSeries θ c) (Ioi 0) := by
  intro x₀ (hx₀ : 0 < x₀)
  obtain ⟨K, hK⟩ := borelRittSeries_eq_sum_of_gt hθ_zero c (half_pos hx₀)
  have hsmooth : ContDiff ℝ n (fun x : ℝ ↦ ∑ k ∈ range K,
      (θ (borelRittScale c k * x) * x ^ k) • c k) :=
    ContDiff.sum fun k _ ↦ ContDiff.smul
      (ContDiff.mul (hθ_smooth.comp (contDiff_const.mul contDiff_id)) (contDiff_id.pow k))
      contDiff_const
  refine (hsmooth.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Ioi_mem_nhds (half_lt_self hx₀)] with x hx using hK x hx

/-- **Borel–Ritt theorem (general cutoff form)**: for any cutoff
$\theta : \mathbb{R} \to \mathbb{R}$
satisfying $0 \le \theta(t) \le 1$, $\theta(t) = 1$ for $t \le 1/2$, and $\theta(t) = 0$ for
$t \ge 1$, and every formal sequence $c : \mathbb{N} \to E$, `borelRittSeries θ c` admits an
all-orders Poincaré asymptotic expansion with coefficients $c$ along $\mathcal{N}_{>0}(0)$ with
respect to $x^k$. -/
theorem hasAllOrdersPoincareExpansion_borelRittSeries {θ : ℝ → ℝ}
    (hθ_nonneg : ∀ t, 0 ≤ θ t) (hθ_le_one : ∀ t, θ t ≤ 1)
    (hθ_one : ∀ t ≤ 1 / 2, θ t = 1) (hθ_zero : ∀ t ≥ 1, θ t = 0) (c : ℕ → E) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) (borelRittSeries θ c) c := by
  rw [hasAllOrdersPoincareExpansion_iff]
  intro N
  rw [hasPoincareExpansion_iff, isBigO_iff]
  have hμN : 0 < borelRittScale c N := borelRittScale_pos c N
  refine ⟨‖c N‖ + 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr (mul_pos zero_lt_two hμN)))]
    with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.le.trans (min_le_left _ _)
  have hxμ : x ≤ (2 * borelRittScale c N)⁻¹ := hx.2.le.trans (min_le_right _ _)
  obtain ⟨K₀, hK₀⟩ := exists_borelRittSeriesTerm_eq_zero_of_gt hθ_zero c (half_pos hx0)
  let K := max (N + 1) K₀
  have hNK : N + 1 ≤ K := le_max_left _ _
  let T : ℕ → E := fun k ↦ (θ (borelRittScale c k * x) * x ^ k) • c k
  have hfin : borelRittSeries θ c x = ∑ k ∈ range K, T k :=
    (borelRittSeries_apply θ c x).trans <| tsum_eq_sum fun k hk ↦
      hK₀ k ((le_max_right (N + 1) K₀).trans (not_lt.mp (Finset.mem_range.not.mp hk))) x
        (half_lt_self hx0)
  have hlow : ∑ k ∈ range N, T k = ∑ k ∈ range N, x ^ k • c k := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hprod : borelRittScale c k * x ≤ 1 / 2 := by
      have h2 : 2 * (borelRittScale c k * x) ≤ 1 := calc
        2 * (borelRittScale c k * x) ≤ (2 * borelRittScale c N) * x := by
          nlinarith [borelRittScale_mono c (Finset.mem_range.mp hk).le]
        _ ≤ (2 * borelRittScale c N) * (2 * borelRittScale c N)⁻¹ :=
          mul_le_mul_of_nonneg_left hxμ (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
      linarith
    dsimp [T]; rw [hθ_one _ hprod, one_mul]
  have hdecomp : borelRittSeries θ c x - ∑ k ∈ range N, x ^ k • c k =
      T N + ∑ k ∈ Finset.Ico (N + 1) K, T k := by
    rw [hfin, ← sum_range_add_sum_Ico _ (Nat.le_of_succ_le hNK), hlow,
      sum_eq_sum_Ico_succ_bot hNK]; abel
  have hTN : ‖T N‖ ≤ ‖c N‖ * x ^ N := by
    dsimp [T]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hθ_nonneg _) (by positivity))]
    nlinarith [hθ_le_one (borelRittScale c N * x),
      mul_nonneg (pow_nonneg hx0.le N) (norm_nonneg (c N))]
  have hTk : ∀ k ∈ Finset.Ico (N + 1) K, ‖T k‖ ≤ (2⁻¹ : ℝ) ^ k * x ^ N := by
    intro k hk
    have hk_ge : N + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rcases le_or_gt 1 (borelRittScale c k * x) with hge | hlt
    · dsimp [T]; rw [borelRittSeriesTerm_eq_zero_of_one_le hθ_zero c hge, norm_zero]; positivity
    · have hμk : 0 < borelRittScale c k := borelRittScale_pos c k
      have hx_inv : x ≤ (borelRittScale c k)⁻¹ := by
        rw [← mul_le_mul_iff_right₀ hμk, mul_inv_cancel₀ hμk.ne']; linarith
      have hpow_split : x ^ k ≤ x ^ N * (borelRittScale c k)⁻¹ := by
        conv_lhs => rw [show k = N + (k - (N + 1)) + 1 by omega, pow_succ, pow_add]
        exact (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) (by positivity))
          hx_inv hx0.le (by positivity)).trans_eq (by ring)
      dsimp [T]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hθ_nonneg _) (by positivity))]
      exact ((mul_le_mul_of_nonneg_right
        (mul_le_mul (hθ_le_one _) hpow_split (by positivity) zero_le_one)
        (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (norm_div_borelRittScale_le c k) (by positivity))
  have hgeom2 : ∑ k ∈ range K, (2⁻¹ : ℝ) ^ k ≤ 2 := by
    linarith [geom_sum_mul_neg (2⁻¹ : ℝ) K, pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) K]
  have htail : ‖∑ k ∈ Finset.Ico (N + 1) K, T k‖ ≤ 2 * x ^ N := by
    calc ‖∑ k ∈ Finset.Ico (N + 1) K, T k‖
        ≤ (∑ k ∈ Finset.Ico (N + 1) K, (2⁻¹ : ℝ) ^ k) * x ^ N := by
          rw [sum_mul]; exact (norm_sum_le _ _).trans (sum_le_sum hTk)
      _ ≤ (∑ k ∈ range K, (2⁻¹ : ℝ) ^ k) * x ^ N :=
          mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) fun _ _ _ ↦ by positivity)
            (by positivity)
      _ ≤ 2 * x ^ N := mul_le_mul_of_nonneg_right hgeom2 (by positivity)
  rw [hdecomp, Real.norm_of_nonneg (pow_nonneg hx0.le N)]
  linarith [norm_add_le (T N) (∑ k ∈ Finset.Ico (N + 1) K, T k)]

/-- Canonical smooth Borel–Ritt realization of an arbitrary formal sequence $c : \mathbb{N} \to E$
on $(0, \infty)$, instantiating `borelRittSeries` with the smooth cutoff
`fun t ↦ Real.smoothTransition (2 - 2 * t)`. -/
noncomputable def borelRittRealization (c : ℕ → E) (x : ℝ) : E :=
  ∑' k : ℕ, (Real.smoothTransition
      (2 - 2 * ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x)) * x ^ k) • c k

/-- Definitional unfolding of `borelRittRealization` as a function of $(c, x)$. -/
lemma borelRittRealization_def :
    borelRittRealization (E := E) = fun c x ↦ ∑' k : ℕ, (Real.smoothTransition
      (2 - 2 * ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x)) * x ^ k) • c k := rfl

/-- Evaluation formula for `borelRittRealization c x`. -/
@[simp, grind =]
lemma borelRittRealization_apply (c : ℕ → E) (x : ℝ) :
    borelRittRealization c x = ∑' k : ℕ, (Real.smoothTransition
      (2 - 2 * ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x)) * x ^ k) • c k := rfl

/-- The supports of the canonical Borel–Ritt summands restricted to $(0, \infty)$ form a locally
finite family. -/
theorem locallyFinite_support_borelRittTerm (c : ℕ → E) :
    LocallyFinite (fun k : ℕ ↦ Function.support fun x : Ioi (0 : ℝ) ↦
      (Real.smoothTransition
        (2 - 2 * ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * (x : ℝ))) *
          (x : ℝ) ^ k) • c k) :=
  locallyFinite_support_borelRittSeriesTerm
    (θ := fun t ↦ Real.smoothTransition (2 - 2 * t))
    (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) c

/-- Uniform local finiteness of `borelRittRealization` on $(\delta, \infty)$ ($\delta > 0$). -/
theorem borelRittRealization_eq_sum_of_gt (c : ℕ → E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x > δ, borelRittRealization c x = ∑ k ∈ range K,
      (Real.smoothTransition
        (2 - 2 * ((2 : ℝ) ^ k * (∑ j ∈ range (k + 1), ‖c j‖ + 1) * x)) * x ^ k) • c k :=
  borelRittSeries_eq_sum_of_gt
    (θ := fun t ↦ Real.smoothTransition (2 - 2 * t))
    (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) c hδ

/-- The canonical Borel–Ritt realization `borelRittRealization c` is $C^n$-smooth on $(0, \infty)$.
-/
theorem contDiffOn_borelRittRealization {n : ℕ∞} (c : ℕ → E) :
    ContDiffOn ℝ n (borelRittRealization c) (Ioi 0) :=
  contDiffOn_borelRittSeries
    (θ := fun t ↦ Real.smoothTransition (2 - 2 * t))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) c

/-- **Borel–Ritt theorem (canonical realization)**: for every formal sequence $c : \mathbb{N} \to
E$, `borelRittRealization c` admits an all-orders Poincaré asymptotic expansion with coefficients
$c$ along $\mathcal{N}_{>0}(0)$ with respect to $x^k$. -/
theorem hasAllOrdersPoincareExpansion_borelRittRealization (c : ℕ → E) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) (borelRittRealization c) c :=
  hasAllOrdersPoincareExpansion_borelRittSeries
    (θ := fun t ↦ Real.smoothTransition (2 - 2 * t))
    (fun _ ↦ Real.smoothTransition.nonneg _)
    (fun _ ↦ Real.smoothTransition.le_one _)
    (fun _ ht ↦ Real.smoothTransition.one_of_one_le (by linarith))
    (fun _ ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) c

/-- **Borel–Ritt smooth realization corollary**: every formal sequence $c : \mathbb{N} \to E$ is
realized as the all-orders Poincaré asymptotic expansion at $0^+$ of a $C^\infty$ function on
$(0, \infty)$. -/
theorem exists_contDiffOn_Ioi_hasAllOrdersPoincareExpansion (c : ℕ → E) :
    ∃ f : ℝ → E, ContDiffOn ℝ ∞ f (Ioi 0) ∧
      HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) f c :=
  ⟨borelRittRealization c, contDiffOn_borelRittRealization c,
    hasAllOrdersPoincareExpansion_borelRittRealization c⟩

end BorelRitt

end Asymptotics
