module

public import PaperLib.Analysis.SectorialCalculus.AnalyticSemigroup
public import PaperLib.Analysis.SectorialCalculus.DunfordCalculus
public import PaperLib.Analysis.SectorialCalculus.DunfordSemigroup

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Equivalence of Analytic $C_0$-Semigroups and Heat-Monomial Dunford Calculus

Combines the backward Cauchy-rotation theory of `AnalyticSemigroup`, the forward Dunford–Hankel
semigroup construction of `DunfordSemigroup`, and the primary Dunford–Riesz functional calculus of
`DunfordCalculus` to establish two central Layer 3 results:

1. **Goldstein's characterization of bounded analytic $C_0$-semigroups**: a complex-linear
   $C_0$-semigroup $S$ on a complex Banach space $X$ has negative complex generator $-G$ sectorial
   of angle $\omega \in [0, \pi/2)$ if and only if $S$ admits a bounded analytic extension to every
   open sector $\Sigma_\alpha$ with $\alpha \in (0, \pi/2 - \omega)$, and $S$ is a bounded analytic
   semigroup (`IsBoundedAnalyticSemigroup`) if and only if $-G$ is sectorial of some angle
   $\omega \in (0, \pi/2)$.
2. **Heat-monomial Dunford calculus equals iterated semigroup derivatives and generator powers**:
   for every sectorial operator $A$ of angle $\omega \in [0, \pi/2)$, every $k \ge 1$, and
   $z \in \Sigma_\alpha$ ($\alpha < \theta - \omega$, $\theta < \pi/2$), the primary Dunford
   functional calculus of the dilated heat monomial $G_k(z \cdot)$ satisfies
   $G_k(z A) = (-z)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k} e^{-z A}$; for the negative generator
   $A = -G$ of a complex-linear $C_0$-semigroup with bounded analytic extension $T_{\mathrm{ext}}$,
   this yields both
   $G_k(z (-G)) x = (-z)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k}(T_{\mathrm{ext}}(z) x)$
   and $G_k(z (-G)) x = z^k (-G)^k (T_{\mathrm{ext}}(z) x)$.

## Main declarations

- `TauCeti.Semigroups.StronglyContinuousSemigroup.isBoundedAnalyticExtension_dunfordSemigroupOp`:
  the Dunford–Hankel family `(-S.complexGenerator hS).dunfordSemigroupOp γ` is a bounded analytic
  extension of `S` on $\Sigma_\alpha$ for $\omega < \gamma < \pi/2$ and
  $0 < \alpha < \pi/2 - \gamma$.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.isSectorialOfAngle_neg_complexGenerator_iff`:
  full bidirectional sectoriality–analyticity equivalence for $0 \le \omega < \pi/2$.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.IsBoundedAnalyticSemigroup`,
  `isBoundedAnalyticSemigroup_iff`, `isBoundedAnalyticSemigroup_of_isBoundedAnalyticExtension`,
  `isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle`,
  `isBoundedAnalyticSemigroup_of_isSectorialOfAngle`,
  `IsBoundedAnalyticSemigroup.exists_hasGrowthBound_zero`: bounded analytic $C_0$-semigroup
  predicate and its full equivalence with sectoriality of angle $< \pi/2$.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_diagDecaySemigroup`,
  `not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup`: positive and negative non-vacuity
  witnesses.
- `LinearPMap.iteratedDeriv_dunfordSemigroupOp_eq_rayIntegral`: explicit $k$-th complex derivative
  formula for `A.dunfordSemigroupOp γ` along the sector rays $\Gamma_\gamma$ ($k \ge 1$).
- `LinearPMap.sectorCalc_hInftyDilate_heatMonomial_eq`,
  `LinearPMap.sectorCalc_heatMonomial_eq_iteratedDeriv_dunfordSemigroupOp`,
  `LinearPMap.sectorCalc_heatMonomial_apply_eq_iteratedDeriv_dunfordSemigroupOp`,
  `LinearPMap.sectorCalc_heatMonomial_eq_iteratedDeriv`,
  `LinearPMap.sectorCalc_heatMonomial_apply_eq_iteratedDeriv`,
  `LinearPMap.sectorCalc_heatMonomial_apply_eq_pow_neg_complexGenerator`,
  `LinearPMap.sectorCalc_heatMonomial_apply_eq_pow_dunfordSemigroupOp`: heat-monomial Dunford
  calculus identities for general sectorial operators and bounded analytic $C_0$-semigroups.
- `LinearPMap.sectorCalc_heatMonomial_diagDecaySemigroup_apply`: explicit evaluation witness on
  `diagDecaySemigroup`.

## References

* Anna Muranova, *$m$-sectorial discrete Laplacians and recurrence of complex-weighted graphs*,
  arXiv:2606.16554 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Nat NNReal Real

/-! ### Part 1: Goldstein's characterization of bounded analytic $C_0$-semigroups -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section BoundedAnalyticSemigroupDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A complex-linear $C_0$-semigroup `S` is a *bounded analytic semigroup* if there exist an angle
$\alpha \in (0, \pi / 2)$ and a bounded analytic extension of `S` to the open sector
$\Sigma_\alpha$. -/
def IsBoundedAnalyticSemigroup (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
    ∃ T_ext : ℂ → X →L[ℂ] X, S.IsBoundedAnalyticExtension hS α T_ext

@[simp, grind =]
lemma isBoundedAnalyticSemigroup_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    S.IsBoundedAnalyticSemigroup hS ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∃ T_ext : ℂ → X →L[ℂ] X, S.IsBoundedAnalyticExtension hS α T_ext := Iff.rfl

/-- Any bounded analytic extension of `S` on an open sector $\Sigma_\alpha$ ($\alpha > 0$)
witnesses that `S` is a bounded analytic semigroup. -/
theorem isBoundedAnalyticSemigroup_of_isBoundedAnalyticExtension
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext) :
    S.IsBoundedAnalyticSemigroup hS := by
  let β : ℝ := min α (Real.pi / 4)
  have hβ0 : 0 < β := lt_min hT.pos (by positivity)
  have hβπ : β < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  exact ⟨β, ⟨hβ0, hβπ⟩, T_ext, hT.mono hβ0 (min_le_left _ _)⟩

/-- Every bounded analytic $C_0$-semigroup is uniformly bounded on $[0, \infty)$, i.e., admits a
growth bound `(0, M)` with $M \ge 1$. -/
theorem IsBoundedAnalyticSemigroup.exists_hasGrowthBound_zero
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hba : S.IsBoundedAnalyticSemigroup hS) :
    ∃ M : ℝ, 1 ≤ M ∧ S.HasGrowthBound 0 M := by
  obtain ⟨α, _, T_ext, hT⟩ := hba
  obtain ⟨M, _, hbound⟩ := hT.exists_norm_le
  refine ⟨max 1 M, le_max_left 1 M, hasGrowthBound_of_bound (le_max_left 1 M) fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [S.realOperator_zero]; exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 M)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [S.realOperator_def, ← S.complexLinearOperator_apply hS,
      ← hT.eq_complexLinearOperator_of_pos ht_pos]
    exact ((T_ext (t : ℂ)).le_opNorm x).trans <| mul_le_mul_of_nonneg_right
      ((hbound _ (Complex.ofReal_mem_openSector ht_pos hT.pos)).trans (le_max_right 1 M))
      (norm_nonneg x)

end BoundedAnalyticSemigroupDef

section GoldsteinCharacterization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If the negative complex generator $-G$ of a complex-linear $C_0$-semigroup `S` is sectorial of
angle $\omega < \gamma < \pi / 2$, then the Dunford–Hankel semigroup operator
`(-G).dunfordSemigroupOp γ` is a bounded analytic extension of `S` on every open sector
$\Sigma_\alpha$ with $0 < \alpha < \pi / 2 - \gamma$. -/
theorem isBoundedAnalyticExtension_dunfordSemigroupOp
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {ω γ α : ℝ} (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (hα0 : 0 < α) (hαγ : α < Real.pi / 2 - γ) :
    S.IsBoundedAnalyticExtension hS α ((-S.complexGenerator hS).dunfordSemigroupOp γ) := by
  rw [isBoundedAnalyticExtension_iff]
  exact ⟨hα0,
    (LinearPMap.differentiableOn_dunfordSemigroupOp hA hωγ hγπ).mono
      (Complex.openSector_mono hαγ.le),
    fun _ ht ↦ LinearPMap.dunfordSemigroupOp_eq_complexLinearOperator hA hωγ hγπ ht,
    LinearPMap.exists_norm_dunfordSemigroupOp_le hA hωγ hγπ hαγ⟩

/-- **Goldstein's characterization of bounded analytic $C_0$-semigroups**: for a complex-linear
$C_0$-semigroup `S` on a complex Banach space `X` and $0 \le \omega < \pi / 2$, the negative
complex generator $-G$ is sectorial of angle $\omega$ if and only if `S` admits a bounded analytic
extension to $\Sigma_\alpha$ for every $\alpha \in (0, \pi / 2 - \omega)$. -/
theorem isSectorialOfAngle_neg_complexGenerator_iff
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω < Real.pi / 2) :
    (-S.complexGenerator hS).IsSectorialOfAngle ω ↔
      ∀ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2 - ω),
        ∃ T_ext : ℂ → X →L[ℂ] X, S.IsBoundedAnalyticExtension hS α T_ext := by
  refine ⟨fun hA α hα ↦ ?_,
    S.isSectorialOfAngle_neg_complexGenerator_of_forall_isBoundedAnalyticExtension hS hω0 hω⟩
  let γ : ℝ := (ω + (Real.pi / 2 - α)) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith [hα.2]
  have hγπ : γ < Real.pi / 2 := by dsimp only [γ]; linarith [hα.1]
  have hαγ : α < Real.pi / 2 - γ := by dsimp only [γ]; linarith [hα.2]
  exact ⟨(-S.complexGenerator hS).dunfordSemigroupOp γ,
    S.isBoundedAnalyticExtension_dunfordSemigroupOp hS hA hωγ hγπ hα.1 hαγ⟩

/-- A complex-linear $C_0$-semigroup `S` on a complex Banach space `X` is a bounded analytic
semigroup if and only if its negative complex generator $-G$ is sectorial of some angle
$\omega \in (0, \pi / 2)$. -/
theorem isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsBoundedAnalyticSemigroup hS ↔
      ∃ ω ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        (-S.complexGenerator hS).IsSectorialOfAngle ω := by
  constructor
  · rintro ⟨α, ⟨hα0, hαπ⟩, T_ext, hT⟩
    exact ⟨Real.pi / 2 - α, ⟨by linarith, by linarith⟩,
      S.isSectorialOfAngle_neg_complexGenerator_of_isBoundedAnalyticExtension hS hT hαπ⟩
  · rintro ⟨ω, ⟨hω0, hωπ⟩, hA⟩
    let α : ℝ := (Real.pi / 2 - ω) / 2
    obtain ⟨T_ext, hT⟩ :=
      (S.isSectorialOfAngle_neg_complexGenerator_iff hS hω0.le hωπ).mp hA α
        ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩
    exact ⟨α, ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩, T_ext, hT⟩

/-- If the negative complex generator $-G$ of `S` is sectorial of any angle $\omega < \pi / 2$
(including $\omega = 0$), then `S` is a bounded analytic semigroup. -/
theorem isBoundedAnalyticSemigroup_of_isSectorialOfAngle
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω : ℝ} (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω) (hω : ω < Real.pi / 2) :
    S.IsBoundedAnalyticSemigroup hS := by
  let α : ℝ := (Real.pi / 2 - ω) / 2
  obtain ⟨T_ext, hT⟩ :=
    (S.isSectorialOfAngle_neg_complexGenerator_iff hS hA.nonneg hω).mp hA α
      ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith⟩
  exact ⟨α, ⟨by dsimp only [α]; linarith, by dsimp only [α]; linarith [hA.nonneg]⟩, T_ext, hT⟩

end GoldsteinCharacterization

section Witnesses

/-- Positive witness: `diagDecaySemigroup` on `EuclideanSpace ℂ (Fin 2)` is a bounded analytic
semigroup. -/
theorem isBoundedAnalyticSemigroup_diagDecaySemigroup :
    diagDecaySemigroup.IsBoundedAnalyticSemigroup isComplexLinear_diagDecaySemigroup :=
  isBoundedAnalyticSemigroup_of_isSectorialOfAngle isSectorialOfAngle_diagDecaySemigroup
    (by positivity)

/-- Negative witness: `unitaryPhaseSemigroup` on $\mathbb{C}$ is not a bounded analytic
semigroup. -/
theorem not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup :
    ¬ unitaryPhaseSemigroup.IsBoundedAnalyticSemigroup isComplexLinear_unitaryPhaseSemigroup := by
  rintro ⟨_, _, T_ext, hT⟩
  exact not_isBoundedAnalyticExtension_unitaryPhaseSemigroup T_ext hT

end Witnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Part 2: Heat-monomial Dunford calculus and iterated semigroup derivatives -/

namespace LinearPMap

section HeatMonomialPrivateHelpers

private lemma continuous_sectorRay (γ : ℝ) : Continuous (Complex.sectorRay γ) := by
  rw [show Complex.sectorRay γ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) from
    funext (Complex.sectorRay_def γ)]
  fun_prop

private lemma re_mul_sectorRay_eq (z : ℂ) (γ t : ℝ) :
    (z * Complex.sectorRay γ t).re = ‖z‖ * t * Real.cos (z.arg + γ) := by
  have h : z * Complex.sectorRay γ t =
      ((‖z‖ * t : ℝ) : ℂ) * Complex.exp (((z.arg + γ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, Complex.sectorRay_def]
    rw [mul_mul_mul_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

private lemma re_mul_sectorRay_ge {γ : ℝ} {z : ℂ}
    (harg : γ + |z.arg| < Real.pi / 2) {t : ℝ} (ht : 0 ≤ t) {σ : ℝ} (hσ : |σ| ≤ γ) :
    Real.cos (γ + |z.arg|) * ‖z‖ * t ≤ (z * Complex.sectorRay σ t).re := by
  rw [re_mul_sectorRay_eq]
  have hcos : Real.cos (γ + |z.arg|) ≤ Real.cos (z.arg + σ) := by
    rw [← Real.cos_abs (z.arg + σ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      ((abs_add_le _ _).trans (by linarith))
  nlinarith [mul_nonneg (norm_nonneg z) ht]

private lemma cos_mul_norm_pos_of_mem_openSector {γ : ℝ} (hγ0 : 0 ≤ γ) {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    0 < Real.cos (γ + |z.arg|) * ‖z‖ := by
  obtain ⟨hz0, hzarg⟩ := Complex.mem_openSector_iff.mp hz
  exact mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], by linarith⟩)
    (norm_pos_iff.mpr hz0)

private lemma exists_uniform_re_mul_sectorRay_bound {γ : ℝ} (hγ0 : 0 ≤ γ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Complex.openSector (Real.pi / 2 - γ)) :
    ∃ δ > 0, ∃ c > 0, Metric.ball z₀ δ ⊆ Complex.openSector (Real.pi / 2 - γ) ∧
      ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, 0 ≤ t → ∀ σ : ℝ, |σ| = γ →
        c * t ≤ (z * Complex.sectorRay σ t).re := by
  have hc0 := cos_mul_norm_pos_of_mem_openSector hγ0 hz₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (Complex.isOpen_openSector (Real.pi / 2 - γ)) z₀ hz₀
  let c : ℝ := Real.cos (γ + |z₀.arg|) * ‖z₀‖ / 2
  refine ⟨min δ₁ c, lt_min hδ₁ (half_pos hc0), c, half_pos hc0,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, fun z hz t ht σ hσ ↦ ?_⟩
  have hdist : ‖z - z₀‖ < c :=
    lt_of_lt_of_le (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz) (min_le_right _ _)
  have h0 := re_mul_sectorRay_ge (z := z₀) (by linarith [(Complex.mem_openSector_iff.mp hz₀).2])
    ht hσ.le
  have hlb := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_sectorRay σ ht]; exact mul_le_mul_of_nonneg_right hdist.le ht :
    ‖(z - z₀) * Complex.sectorRay σ t‖ ≤ c * t))
  have hsplit : (z * Complex.sectorRay σ t).re =
      (z₀ * Complex.sectorRay σ t).re + ((z - z₀) * Complex.sectorRay σ t).re := by
    rw [← Complex.add_re, ← add_mul, add_sub_cancel]
  dsimp only [c] at hlb ⊢; linarith

private lemma pow_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n * Real.exp (-(c * t)) ≤ ((n ! : ℝ) / (c / 2) ^ n) * Real.exp (-(c / 2) * t) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hfact : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 : (c / 2) ^ n * t ^ n ≤ (n ! : ℝ) * Real.exp ((c / 2) * t) := by
    rw [← mul_pow]
    exact ((div_le_iff₀ hfact).mp
      (Real.pow_div_factorial_le_exp ((c / 2) * t) (mul_nonneg hc2.le ht) n)).trans_eq
        (mul_comm _ _)
  have h2 : t ^ n * Real.exp (-(c / 2) * t) ≤ (n ! : ℝ) / (c / 2) ^ n := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc2 n)]
    linarith
  calc t ^ n * Real.exp (-(c * t))
      = (t ^ n * Real.exp (-(c / 2) * t)) * Real.exp (-(c / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((n ! : ℝ) / (c / 2) ^ n) * Real.exp (-(c / 2) * t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private abbrev rayDerivIntegrand (A : X →ₗ.[ℂ] X) (γ : ℝ) (k : ℕ) (z : ℂ) (t : ℝ) :
    X →L[ℂ] X :=
  ((Complex.sectorRay (-γ) t) ^ k * Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
      Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
    ((Complex.sectorRay γ t) ^ k * Complex.exp (-(z * Complex.sectorRay γ t)) *
      Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)

private abbrev rayDerivOp (A : X →ₗ.[ℂ] X) (γ : ℝ) (k : ℕ) (z : ℂ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ t in Set.Ioi (0 : ℝ), rayDerivIntegrand A γ k z t

private lemma norm_rayDerivIntegrand_le {A : X →ₗ.[ℂ] X} {ω γ K c t : ℝ} {z : ℂ}
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hγ0 : 0 < γ) (hc : 0 < c) (ht : 0 < t) (n : ℕ)
    (hbound : ∀ w, w ∉ Complex.closedSector ((ω + γ) / 2) → ‖w • A.resolvent w‖ ≤ K)
    (hre : ∀ σ : ℝ, |σ| = γ → c * t ≤ (z * Complex.sectorRay σ t).re) :
    ‖rayDerivIntegrand A γ (n + 1) z t‖ ≤
      (2 * K * ((n ! : ℝ) / (c / 2) ^ n)) * Real.exp (-(c / 2) * t) := by
  have hterm : ∀ σ : ℝ, |σ| = γ →
      ‖((Complex.sectorRay σ t) ^ (n + 1) * Complex.exp (-(z * Complex.sectorRay σ t)) *
          Complex.exp ((σ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay σ t)‖ ≤
        K * (t ^ n * Real.exp (-(c * t))) := fun σ hσ ↦ by
    have hnot := Complex.sectorRay_notMem_closedSector (ω := (ω + γ) / 2) ht
      (by rw [hσ]; linarith) (by rw [hσ]; linarith [Real.pi_pos])
    rw [show ((Complex.sectorRay σ t) ^ (n + 1) * Complex.exp (-(z * Complex.sectorRay σ t)) *
          Complex.exp ((σ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay σ t) =
        ((Complex.sectorRay σ t) ^ n * Complex.exp (-(z * Complex.sectorRay σ t)) *
          Complex.exp ((σ : ℂ) * Complex.I)) •
          (Complex.sectorRay σ t • A.resolvent (Complex.sectorRay σ t)) by
        rw [smul_smul, pow_succ]; congr 1; ring,
      norm_smul, norm_mul, norm_mul, norm_pow, Complex.norm_sectorRay σ ht.le, Complex.norm_exp,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.neg_re, mul_comm K]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hre σ hσ])) (pow_nonneg ht.le n))
      (hbound _ hnot) (norm_nonneg _) (mul_nonneg (pow_nonneg ht.le n) (Real.exp_nonneg _))
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbound _ (Complex.sectorRay_notMem_closedSector
    (ω := (ω + γ) / 2) ht (by rw [abs_of_pos hγ0]; linarith)
    (by rw [abs_of_pos hγ0]; linarith [Real.pi_pos])))
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  have h2 := hterm γ (abs_of_pos hγ0)
  calc ‖rayDerivIntegrand A γ (n + 1) z t‖
      ≤ 2 * K * (t ^ n * Real.exp (-(c * t))) := (norm_sub_le _ _).trans (by linarith)
    _ ≤ 2 * K * (((n ! : ℝ) / (c / 2) ^ n) * Real.exp (-(c / 2) * t)) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hc ht.le n) (by positivity)
    _ = (2 * K * ((n ! : ℝ) / (c / 2) ^ n)) * Real.exp (-(c / 2) * t) := by ring

private lemma continuousOn_rayDerivIntegrand {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (k : ℕ) (z : ℂ) :
    ContinuousOn (rayDerivIntegrand A γ k z) (Set.Ioi 0) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hterm : ∀ σ : ℝ, |σ| = γ → ContinuousOn (fun t : ℝ ↦
      ((Complex.sectorRay σ t) ^ k * Complex.exp (-(z * Complex.sectorRay σ t)) *
        Complex.exp ((σ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay σ t)) (Set.Ioi 0) :=
    fun σ hσ ↦
      ((((continuous_sectorRay σ).pow k).mul (Complex.continuous_exp.comp
          ((continuous_const.mul (continuous_sectorRay σ)).neg))).mul
        continuous_const).continuousOn.smul
        (hA.continuousOn_resolvent.comp (continuous_sectorRay σ).continuousOn fun _ ht ↦
          Complex.sectorRay_notMem_closedSector ht (by rw [hσ]; exact hωγ)
            (by rw [hσ]; linarith [Real.pi_pos]))
  have h1 := hterm (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  simp only [Complex.ofReal_neg] at h1
  exact h1.sub (hterm γ (abs_of_pos hγ0))

private lemma integrableOn_rayDerivIntegrand {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (n : ℕ) {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    IntegrableOn (rayDerivIntegrand A γ (n + 1) z) (Set.Ioi 0) := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  let c : ℝ := Real.cos (γ + |z.arg|) * ‖z‖
  have hc : 0 < c := cos_mul_norm_pos_of_mem_openSector hγ0.le hz
  exact ((integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0).const_mul _).mono'
    ((continuousOn_rayDerivIntegrand hA hωγ hγπ (n + 1) z).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        exact norm_rayDerivIntegrand_le hωγ hγπ hγ0 hc ht n hbound fun σ hσ ↦
          re_mul_sectorRay_ge (by linarith [(Complex.mem_openSector_iff.mp hz).2]) ht.le hσ.le)

private lemma hasDerivAt_pow_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w e : ℂ) (k : ℕ) (R : E) (z : ℂ) :
    HasDerivAt (fun u : ℂ ↦ (w ^ k * Complex.exp (-(u * w)) * e) • R)
      (-((w ^ (k + 1) * Complex.exp (-(z * w)) * e) • R)) z := by
  have h1 : HasDerivAt (fun u : ℂ ↦ -(u * w)) (-w) z := by
    simpa only [mul_one, neg_mul] using ((hasDerivAt_id z).const_mul (-w)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only [id_eq]; ring)
  convert (((h1.cexp.const_mul (w ^ k)).mul_const e).smul_const R) using 1
  rw [← _root_.neg_smul, pow_succ]; congr 1; ring

private lemma hasDerivAt_rayDerivOp {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    (n : ℕ) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.openSector (Real.pi / 2 - γ)) :
    HasDerivAt (rayDerivOp A γ (n + 1)) (-rayDerivOp A γ (n + 2) z₀) z₀ := by
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  obtain ⟨K, _, hbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ) / 2)
    (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨δ, hδ, c, hc, _, hre_ball⟩ := exists_uniform_re_mul_sectorRay_bound hγ0.le hz₀
  have hd : HasDerivAt (fun z ↦ ∫ t in Set.Ioi (0 : ℝ), rayDerivIntegrand A γ (n + 1) z t)
      (∫ t in Set.Ioi (0 : ℝ), -rayDerivIntegrand A γ (n + 2) z₀ t) z₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun z t ↦ -rayDerivIntegrand A γ (n + 2) z t)
      (bound := fun t : ℝ ↦
        (2 * K * (((n + 1)! : ℝ) / (c / 2) ^ (n + 1))) * Real.exp (-(c / 2) * t))
      (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun z ↦
        (continuousOn_rayDerivIntegrand hA hωγ hγπ (n + 1) z).aestronglyMeasurable
          measurableSet_Ioi)
      (integrableOn_rayDerivIntegrand hA hωγ hγπ n hz₀)
      ((continuousOn_rayDerivIntegrand hA hωγ hγπ (n + 2) z₀).neg.aestronglyMeasurable
        measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
          rw [norm_neg]
          exact norm_rayDerivIntegrand_le hωγ hγπ hγ0 hc ht (n + 1) hbound
            (fun σ hσ ↦ hre_ball z hz t ht.le σ hσ))
      ((integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0).const_mul _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
          exact ((hasDerivAt_pow_exp_neg_smul (Complex.sectorRay (-γ) t)
              (Complex.exp (-(γ : ℂ) * Complex.I)) (n + 1)
              (A.resolvent (Complex.sectorRay (-γ) t)) z).sub
            (hasDerivAt_pow_exp_neg_smul (Complex.sectorRay γ t)
              (Complex.exp ((γ : ℂ) * Complex.I)) (n + 1)
              (A.resolvent (Complex.sectorRay γ t)) z)).congr_deriv
            (by dsimp only [rayDerivIntegrand]; abel))).2
  refine (hd.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr_deriv ?_
  dsimp only [rayDerivOp]; rw [integral_neg, _root_.smul_neg]

private lemma iteratedDeriv_clm_apply [CompleteSpace X] {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → X →L[ℂ] X} (hF : DifferentiableOn ℂ F U) (k : ℕ) {z : ℂ} (hz : z ∈ U) (x : X) :
    iteratedDeriv k (fun w : ℂ ↦ F w x) z = (iteratedDeriv k F z) x := by
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n F) U := by
    intro n; induction n with
    | zero => simpa only [iteratedDeriv_zero] using hF
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hU
  induction k generalizing z with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      (by filter_upwards [hU.mem_nhds hz] with w hw; exact ih hw :
        iteratedDeriv k (fun w : ℂ ↦ F w x) =ᶠ[𝓝 z] fun w : ℂ ↦ (iteratedDeriv k F w) x).deriv_eq]
    have hclm := ((hdiff k).differentiableAt (hU.mem_nhds hz)).hasDerivAt.clm_apply
      (hasDerivAt_const z x)
    rw [ContinuousLinearMap.map_zero, add_zero] at hclm
    exact hclm.deriv

private lemma dunfordSemigroupOp_eventuallyEq_of_angles [CompleteSpace X] {A : X →ₗ.[ℂ] X}
    {ω γ₁ γ₂ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hωγ₁ : ω < γ₁) (hγ₁π : γ₁ < Real.pi / 2)
    (hωγ₂ : ω < γ₂) (hγ₂π : γ₂ < Real.pi / 2)
    {z : ℂ} (hz₁ : z ∈ Complex.openSector (Real.pi / 2 - γ₁))
    (hz₂ : z ∈ Complex.openSector (Real.pi / 2 - γ₂)) :
    A.dunfordSemigroupOp γ₁ =ᶠ[𝓝 z] A.dunfordSemigroupOp γ₂ := by
  have hz_max : z ∈ Complex.openSector (Real.pi / 2 - max γ₁ γ₂) := by
    rw [Complex.mem_openSector_iff] at hz₁ hz₂ ⊢
    refine ⟨hz₁.1, ?_⟩
    rcases le_total γ₁ γ₂ with h | h
    · rw [max_eq_right h]; exact hz₂.2
    · rw [max_eq_left h]; exact hz₁.2
  filter_upwards [(Complex.isOpen_openSector (Real.pi / 2 - max γ₁ γ₂)).mem_nhds hz_max] with w hw
  rcases le_total γ₁ γ₂ with h | h
  · rw [max_eq_right h] at hw
    exact dunfordSemigroupOp_angle_independent hA hωγ₁ h hγ₂π hw
  · rw [max_eq_left h] at hw
    exact (dunfordSemigroupOp_angle_independent hA hωγ₂ h hγ₁π hw).symm

end HeatMonomialPrivateHelpers

section HeatMonomialCalculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On $\Sigma_{\theta - \alpha}$, the primary Dunford functional calculus of the complex-dilated
heat monomial `Complex.hInftyDilate _ hz (Complex.heatMonomial θ hθ k)` coincides with the Dunford
functional calculus of the explicit function $w \mapsto (z w)^k e^{-z w}$. -/
theorem sectorCalc_hInftyDilate_heatMonomial_eq {A : X →ₗ.[ℂ] X} {ω θ α : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hθ : θ < Real.pi / 2) (hα_sub : α < θ - ω)
    (k : ℕ) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    A.sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz (Complex.heatMonomial θ hθ k)).val) =
      A.sectorCalc ω (θ - α) (fun w : ℂ ↦ (z * w) ^ k * Complex.exp (-(z * w))) :=
  sectorCalc_congr hA.nonneg (by linarith) fun w hw ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.coe_hInftyDilate_apply,
      Complex.coe_heatMonomial_apply]

variable [CompleteSpace X]

/-- Explicit ray-integral formula for the $k$-th complex derivative ($k \ge 1$) of the
Dunford–Hankel semigroup operator `A.dunfordSemigroupOp γ` on $\Sigma_{\pi/2 - \gamma}$. -/
theorem iteratedDeriv_dunfordSemigroupOp_eq_rayIntegral {A : X →ₗ.[ℂ] X} {ω γ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγπ : γ < Real.pi / 2)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector (Real.pi / 2 - γ)) :
    iteratedDeriv k (A.dunfordSemigroupOp γ) z =
      (-1 : ℂ) ^ k • ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          ((Complex.sectorRay (-γ) t) ^ k * Complex.exp (-(z * Complex.sectorRay (-γ) t)) *
              Complex.exp (-(γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay (-γ) t) -
            ((Complex.sectorRay γ t) ^ k * Complex.exp (-(z * Complex.sectorRay γ t)) *
              Complex.exp ((γ : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay γ t)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_comm 1 n]
  change iteratedDeriv (n + 1) (A.dunfordSemigroupOp γ) z =
    (-1 : ℂ) ^ (n + 1) • rayDerivOp A γ (n + 1) z
  induction n generalizing z with
  | zero =>
    rw [zero_add, iteratedDeriv_one, deriv_dunfordSemigroupOp_eq_rayIntegral hA hωγ hγπ hz,
      _root_.pow_one, neg_one_smul]
    congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [rayDerivIntegrand]; simp only [_root_.pow_one]
  | succ n ih =>
    have hd := ((hasDerivAt_rayDerivOp hA hωγ hγπ n hz).const_smul ((-1 : ℂ) ^ (n + 1))).deriv
    rw [iteratedDeriv_succ,
      (by filter_upwards [(Complex.isOpen_openSector (Real.pi / 2 - γ)).mem_nhds hz] with w hw
          exact ih hw : iteratedDeriv (n + 1) (A.dunfordSemigroupOp γ) =ᶠ[𝓝 z]
            fun w ↦ (-1 : ℂ) ^ (n + 1) • rayDerivOp A γ (n + 1) w).deriv_eq,
      show deriv (fun w ↦ (-1 : ℂ) ^ (n + 1) • rayDerivOp A γ (n + 1) w) z =
        (-1 : ℂ) ^ (n + 1) • (-rayDerivOp A γ (n + 2) z) from hd,
      _root_.smul_neg, ← _root_.neg_smul]
    congr 1; ring

/-- **Operator-level heat-monomial Dunford calculus identity**: for a sectorial operator $A$ of
angle $\omega \in [0, \pi / 2)$, $\theta < \pi / 2$, $0 < \alpha < \theta - \omega$, a valid
Dunford–Hankel angle $\gamma \in (\omega, \pi / 2)$ with $\alpha < \pi / 2 - \gamma$, $k \ge 1$,
and $z \in \Sigma_\alpha$,
$$G_k(z A) = (-z)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k} \bigl(e^{-z A}\bigr).$$ -/
theorem sectorCalc_heatMonomial_eq_iteratedDeriv_dunfordSemigroupOp
    {A : X →ₗ.[ℂ] X} {ω θ α γ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hαγ : α < Real.pi / 2 - γ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    A.sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz (Complex.heatMonomial θ hθ k)).val) =
      (-z) ^ k • iteratedDeriv k (A.dunfordSemigroupOp γ) z := by
  let γ₀ : ℝ := (ω + (θ - α)) / 2
  have hωγ₀ : ω < γ₀ := by dsimp only [γ₀]; linarith
  have hγ₀π : γ₀ < Real.pi / 2 := by dsimp only [γ₀]; linarith
  have hαγ₀ : α < Real.pi / 2 - γ₀ := by dsimp only [γ₀]; linarith
  have hz_γ₀ : z ∈ Complex.openSector (Real.pi / 2 - γ₀) := Complex.openSector_mono hαγ₀.le hz
  have hz_γ : z ∈ Complex.openSector (Real.pi / 2 - γ) := Complex.openSector_mono hαγ.le hz
  have hderiv_eq :
      iteratedDeriv k (A.dunfordSemigroupOp γ) z = iteratedDeriv k (A.dunfordSemigroupOp γ₀) z :=
    (dunfordSemigroupOp_eventuallyEq_of_angles hA hωγ hγπ hωγ₀ hγ₀π hz_γ hz_γ₀).iteratedDeriv_eq k
  rw [hderiv_eq, sectorCalc_hInftyDilate_heatMonomial_eq hA hθ hα_sub k hz, sectorCalc_def,
    dunfordSectorIntegral_def, iteratedDeriv_dunfordSemigroupOp_eq_rayIntegral hA hωγ₀ hγ₀π hk
      hz_γ₀,
    smul_smul, ← mul_pow, show (-z) * (-1 : ℂ) = z by ring,
    smul_comm (z ^ k) (2 * Real.pi * Complex.I : ℂ)⁻¹]
  congr 1
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_sub, smul_smul, smul_smul, mul_pow, mul_pow]
  congr 2 <;> ring

/-- **Vector-level heat-monomial Dunford calculus identity for the canonical Dunford–Hankel
semigroup**: $G_k(z A) x = (-z)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k} (e^{-z A} x)$ for any
sectorial operator $A$ of angle $\omega < \pi / 2$. -/
theorem sectorCalc_heatMonomial_apply_eq_iteratedDeriv_dunfordSemigroupOp
    {A : X →ₗ.[ℂ] X} {ω θ α γ : ℝ} (hA : A.IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hαγ : α < Real.pi / 2 - γ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    A.sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz
              (Complex.heatMonomial θ hθ k)).val) x =
      (-z) ^ k • iteratedDeriv k (fun w : ℂ ↦ A.dunfordSemigroupOp γ w x) z := by
  rw [sectorCalc_heatMonomial_eq_iteratedDeriv_dunfordSemigroupOp hA hθ hα0 hα_sub hωγ hγπ hαγ
      hk hz,
    _root_.smul_apply,
    iteratedDeriv_clm_apply (Complex.isOpen_openSector (Real.pi / 2 - γ))
      (differentiableOn_dunfordSemigroupOp hA hωγ hγπ) k (Complex.openSector_mono hαγ.le hz) x]

/-- **Operator-level heat-monomial Dunford calculus identity for a bounded analytic extension
`T_ext` of a $C_0$-semigroup `S`**: $G_k(z (-G)) = (-z)^k T_{\mathrm{ext}}^{(k)}(z)$. -/
theorem sectorCalc_heatMonomial_eq_iteratedDeriv
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω θ α β : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hαβ : α ≤ β) (hT : S.IsBoundedAnalyticExtension hS β T_ext)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) :
    (-S.complexGenerator hS).sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz (Complex.heatMonomial θ hθ k)).val) =
      (-z) ^ k • iteratedDeriv k T_ext z := by
  let γ : ℝ := (ω + (θ - α)) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγπ : γ < Real.pi / 2 := by dsimp only [γ]; linarith
  have hαγ : α < Real.pi / 2 - γ := by dsimp only [γ]; linarith
  have hdun := S.isBoundedAnalyticExtension_dunfordSemigroupOp hS hA hωγ hγπ hα0 hαγ
  have hTα := hT.mono hα0 hαβ
  have hev : (-S.complexGenerator hS).dunfordSemigroupOp γ =ᶠ[𝓝 z] T_ext := by
    filter_upwards [(Complex.isOpen_openSector α).mem_nhds hz] with w hw
    exact hdun.eq_of_mem_openSector hTα hw
  rw [sectorCalc_heatMonomial_eq_iteratedDeriv_dunfordSemigroupOp hA hθ hα0 hα_sub hωγ hγπ hαγ
      hk hz,
    hev.iteratedDeriv_eq k]

/-- **Heat-monomial Dunford calculus equals iterated semigroup derivatives**: for a complex-linear
$C_0$-semigroup `S` with negative generator $-G$ sectorial of angle $\omega$, a bounded analytic
extension `T_ext` on $\Sigma_\beta$, $\theta < \pi / 2$, $0 < \alpha < \theta - \omega$,
$\alpha \le \beta$, $k \ge 1$, $z \in \Sigma_\alpha$, and $x \in X$,
$$G_k(z (-G)) x = (-z)^k \frac{\mathrm{d}^k}{\mathrm{d}z^k} \bigl(T_{\mathrm{ext}}(z) x\bigr).$$ -/
theorem sectorCalc_heatMonomial_apply_eq_iteratedDeriv
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω θ α β : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hαβ : α ≤ β) (hT : S.IsBoundedAnalyticExtension hS β T_ext)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    (-S.complexGenerator hS).sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz
              (Complex.heatMonomial θ hθ k)).val) x =
      (-z) ^ k • iteratedDeriv k (fun w : ℂ ↦ T_ext w x) z := by
  rw [sectorCalc_heatMonomial_eq_iteratedDeriv hA hθ hα0 hα_sub hαβ hT hk hz,
    _root_.smul_apply, (hT.mono hα0 hαβ).iteratedDeriv_T_ext_apply_eq k hz x]

/-- **Heat-monomial Dunford calculus equals scaled generator powers**:
$G_k(z (-G)) x = z^k (-G)^k (T_{\mathrm{ext}}(z) x)$ for any bounded analytic extension `T_ext`
of `S` on $\Sigma_\beta$ ($\alpha \le \beta$). -/
theorem sectorCalc_heatMonomial_apply_eq_pow_neg_complexGenerator
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω θ α β : ℝ} {T_ext : ℂ → X →L[ℂ] X}
    (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hαβ : α ≤ β) (hT : S.IsBoundedAnalyticExtension hS β T_ext)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    (-S.complexGenerator hS).sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz
              (Complex.heatMonomial θ hθ k)).val) x =
      z ^ k • (-S.complexGenerator hS).pow k
        ⟨T_ext z x, (hT.mono hα0 hαβ).apply_mem_neg_complexGenerator_domainPow
          (by linarith [hA.nonneg]) hz k x⟩ := by
  rw [sectorCalc_heatMonomial_apply_eq_iteratedDeriv hA hθ hα0 hα_sub hαβ hT hk hz x,
    (hT.mono hα0 hαβ).pow_neg_complexGenerator_smul_eq_iteratedDeriv (by linarith [hA.nonneg]) hz
      k x]

/-- **Heat-monomial Dunford calculus equals scaled generator powers via the canonical
Dunford–Hankel extension**: no external `T_ext` is required. -/
theorem sectorCalc_heatMonomial_apply_eq_pow_dunfordSemigroupOp
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {ω θ α γ : ℝ} (hA : (-S.complexGenerator hS).IsSectorialOfAngle ω)
    (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ - ω)
    (hωγ : ω < γ) (hγπ : γ < Real.pi / 2) (hαγ : α < Real.pi / 2 - γ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α) (x : X) :
    (-S.complexGenerator hS).sectorCalc ω (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz
              (Complex.heatMonomial θ hθ k)).val) x =
      z ^ k • (-S.complexGenerator hS).pow k
        ⟨(-S.complexGenerator hS).dunfordSemigroupOp γ z x,
          (S.isBoundedAnalyticExtension_dunfordSemigroupOp hS hA hωγ hγπ hα0 hαγ)
            |>.apply_mem_neg_complexGenerator_domainPow (by linarith [hA.nonneg]) hz k x⟩ :=
  sectorCalc_heatMonomial_apply_eq_pow_neg_complexGenerator hA hθ hα0 hα_sub le_rfl
    (S.isBoundedAnalyticExtension_dunfordSemigroupOp hS hA hωγ hγπ hα0 hαγ) hk hz x

end HeatMonomialCalculus

section HeatMonomialWitness

open TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Non-vacuity and sign-verification witness: for the diagonal contraction semigroup
`diagDecaySemigroup` with eigenvalues $1$ and $2$, the primary Dunford functional calculus of the
dilated heat monomial $G_k(z \cdot)$ evaluates coordinatewise to
$G_k(\lambda_i z) x_i = (\lambda_i z)^k e^{-\lambda_i z} x_i$. -/
theorem sectorCalc_heatMonomial_diagDecaySemigroup_apply
    {θ α : ℝ} (hθ : θ < Real.pi / 2) (hα0 : 0 < α) (hα_sub : α < θ)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ Complex.openSector α)
    (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (-diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup).sectorCalc 0 (θ - α)
        (Complex.bcfZeroExtend
          (Complex.hInftyDilate (by linarith [Real.pi_pos]) hz (Complex.heatMonomial θ hθ k)).val)
        x i =
      ((![(1 : ℝ), 2] i : ℝ) * z) ^ k *
        Complex.exp (-(((![(1 : ℝ), 2] i : ℝ) : ℂ) * z)) * x i := by
  have hT := isBoundedAnalyticExtension_diagDecaySemigroup hα0 (by linarith : α ≤ Real.pi / 2)
  rw [sectorCalc_heatMonomial_apply_eq_iteratedDeriv isSectorialOfAngle_diagDecaySemigroup
      hθ hα0 (by linarith) le_rfl hT hk hz x, PiLp.smul_apply, smul_eq_mul]
  let c : ℂ := ((![(1 : ℝ), 2] i : ℝ) : ℂ)
  let ev : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj i
  have hdiff_on : ∀ n : ℕ,
      DifferentiableOn ℂ (iteratedDeriv n (fun ζ : ℂ ↦ diagDecayExt ζ x))
        (Complex.openSector α) := by
    intro n; induction n with
    | zero =>
      simpa only [iteratedDeriv_zero] using hT.differentiableOn.clm_apply (differentiableOn_const x)
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv (Complex.isOpen_openSector α)
  have hev_deriv : ∀ n : ℕ, ∀ w ∈ Complex.openSector α,
      iteratedDeriv n (fun ζ : ℂ ↦ diagDecayExt ζ x) w i =
        iteratedDeriv n (fun ζ : ℂ ↦ Complex.exp (-(c * ζ)) * x i) w := by
    intro n
    induction n with
    | zero =>
      intro w _; simp only [iteratedDeriv_zero, diagDecayExt_apply, c]
    | succ n ih =>
      intro w hw
      have hclm := ev.hasFDerivAt.comp_hasDerivAt w
        ((hdiff_on n).differentiableAt ((Complex.isOpen_openSector α).mem_nhds hw)).hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      change ev (deriv (iteratedDeriv n (fun ζ : ℂ ↦ diagDecayExt ζ x)) w) = _
      rw [← hclm.deriv]
      have hev : (fun ζ ↦ ev (iteratedDeriv n (fun u ↦ diagDecayExt u x) ζ)) =ᶠ[𝓝 w]
          iteratedDeriv n (fun ζ : ℂ ↦ Complex.exp (-(c * ζ)) * x i) := by
        filter_upwards [(Complex.isOpen_openSector α).mem_nhds hw] with ζ hζ
        exact ih ζ hζ
      exact hev.deriv_eq
  have hexp_deriv : ∀ n : ℕ, ∀ w : ℂ,
      iteratedDeriv n (fun ζ : ℂ ↦ Complex.exp (-(c * ζ)) * x i) w =
        (-c) ^ n * Complex.exp (-(c * w)) * x i := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun ζ : ℂ ↦ Complex.exp (-(c * ζ)) * x i) =
        fun ζ ↦ (-c) ^ n * Complex.exp (-(c * ζ)) * x i from funext ih]
      have h1 : HasDerivAt (fun ζ : ℂ ↦ -(c * ζ)) (-c) w := by
        simpa only [mul_one, neg_mul] using ((hasDerivAt_id w).const_mul (-c)).congr_of_eventuallyEq
          (Eventually.of_forall fun ζ ↦ by dsimp only [id_eq]; ring)
      have h2 := ((h1.cexp.const_mul ((-c) ^ n)).mul_const (x i)).deriv
      rw [h2, pow_succ]; ring
  rw [hev_deriv k z hz, hexp_deriv k z, ← mul_assoc, ← mul_assoc, ← mul_pow,
    show (-z) * (-c) = c * z by ring]

end HeatMonomialWitness

end LinearPMap

end
