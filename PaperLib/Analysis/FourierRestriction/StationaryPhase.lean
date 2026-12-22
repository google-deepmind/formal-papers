module

public import PaperLib.Analysis.FourierRestriction.StationaryPhaseJet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.BasisSpan

/-!
# Multidimensional Stationary Phase and Partial-Rank Oscillatory Integrals

This module establishes the parametric multidimensional stationary phase upper bound
$O((1 + |w|)^{-k/2})$ on a finite-dimensional real inner product space $E$ of dimension
$k \ge 1$ via smooth ball cutoff at scale $\delta = |w|^{-1/2}$ and iterated integration by parts
(`Microlocal.nonstationaryPhaseOp`, building on
`PaperLib.Analysis.FourierRestriction.StationaryPhaseJet`) without invoking the Morse lemma, and
extends it by Fubini slicing to graph oscillatory integrals of partially nondegenerate phases whose
Hessian has rank at least $k$.

## Main declarations

- `Microlocal.graphOscillatoryIntegral`: the graph-hypersurface oscillatory integral
  $\int_E e^{i (\langle x', y \rangle + x_N \phi(y))} a(y)\,dy$.
- `Microlocal.exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound`,
  `Microlocal.exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound`: uniform
  non-stationary $O((1 + |w|)^{-m})$ and stationary $O((1 + |w|)^{-k/2})$ decay bounds.
- `Microlocal.isSymmetric_fderiv_gradient`,
  `Microlocal.exists_linear_gradient_lower_bound_of_hessian_lower_bound`: symmetry of the Hessian
  and uniform linear gradient lower bound across all linear tilts of a nondegenerate phase.
- `Microlocal.exists_subspace_hessian_lower_bound_of_finrank_range`,
  `Microlocal.exists_norm_graphOscillatoryIntegral_le_of_subspace_hessian_lower_bound`,
  `Microlocal.exists_norm_graphOscillatoryIntegral_le`,
  `Microlocal.exists_norm_graphOscillatoryIntegral_le_prod_norm`: partial-rank Littman-type decay
  $O((1 + \|x'\| + |x_N|)^{-k/2})$ and $O((1 + \|x\|)^{-k/2})$ for rank-$\ge k$ graph phases.
- `Microlocal.exists_oscillatoryPhaseIntegral_quadratic_decay`,
  `Microlocal.exists_oscillatoryPhaseIntegral_zero_phase_no_decay`: positive quadratic-phase and
  negative zero-phase sharpness witnesses.

## References

* Cristian Rios, Eric T. Sawyer, *Equivalence of linear and trilinear Kakeya conjectures in
  three dimensions*, arXiv:2506.21315 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Microlocal

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Nat Topology

/-! ### Graph oscillatory integral API -/

section GraphOscillatoryIntegral

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The oscillatory integral associated with the graph $(y, \phi(y))$ of a real phase function
$\phi \colon E \to \mathbb{R}$ and a vector-valued amplitude $a \colon E \to V$ at spatial
parameters $(x', x_N) \in E \times \mathbb{R}$:
$I_{\mathrm{graph}}(\phi, a, x', x_N) =
  \int_E e^{i (\langle x', y \rangle + x_N \phi(y))} a(y)\,dy$. -/
noncomputable def graphOscillatoryIntegral (ϕ : E → ℝ) (a : E → V) (x' : E) (xN : ℝ) : V :=
  oscillatoryPhaseIntegral (fun y ↦ ⟪x', y⟫_ℝ + xN * ϕ y) a 1

/-- Definitional expansion of `graphOscillatoryIntegral`. -/
lemma graphOscillatoryIntegral_def (ϕ : E → ℝ) (a : E → V) (x' : E) (xN : ℝ) :
    graphOscillatoryIntegral ϕ a x' xN =
      ∫ y, Complex.exp (Complex.I * ((⟪x', y⟫_ℝ + xN * ϕ y : ℝ) : ℂ)) • a y := by
  simp [graphOscillatoryIntegral, oscillatoryPhaseIntegral_def]

@[simp, grind =]
lemma graphOscillatoryIntegral_zero_params (ϕ : E → ℝ) (a : E → V) :
    graphOscillatoryIntegral ϕ a 0 0 = ∫ y, a y := by
  simp [graphOscillatoryIntegral_def]

@[simp, grind =]
lemma graphOscillatoryIntegral_zero_amp (ϕ : E → ℝ) (x' : E) (xN : ℝ) :
    graphOscillatoryIntegral ϕ (0 : E → V) x' xN = 0 := by
  simp [graphOscillatoryIntegral]

@[simp, grind =]
lemma graphOscillatoryIntegral_const_smul (ϕ : E → ℝ) (c : ℂ) (a : E → V) (x' : E) (xN : ℝ) :
    graphOscillatoryIntegral ϕ (c • a) x' xN = c • graphOscillatoryIntegral ϕ a x' xN := by
  simp [graphOscillatoryIntegral]

lemma graphOscillatoryIntegral_zero_last (ϕ : E → ℝ) (a : E → V) (x' : E) :
    graphOscillatoryIntegral ϕ a x' 0 =
      oscillatoryPhaseIntegral (fun y ↦ ⟪x', y⟫_ℝ) a 1 := by
  simp [graphOscillatoryIntegral]

/-- Factoring out a nonzero frequency $\omega \neq 0$ expresses `graphOscillatoryIntegral` as
`oscillatoryPhaseIntegral` with phase $y \mapsto \langle \omega^{-1} x', y \rangle +
(\omega^{-1} x_N) \phi(y)$ at frequency $\omega$. -/
lemma graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral (ϕ : E → ℝ) (a : E → V) (x' : E)
    (xN : ℝ) {w : ℝ} (hw : w ≠ 0) :
    graphOscillatoryIntegral ϕ a x' xN =
      oscillatoryPhaseIntegral (fun y ↦ ⟪w⁻¹ • x', y⟫_ℝ + (w⁻¹ * xN) * ϕ y) a w := by
  rw [graphOscillatoryIntegral_def, oscillatoryPhaseIntegral_def]
  congr 1; ext y; congr 2
  rw [real_inner_smul_left]
  push_cast
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  field_simp [hwC]

/-- Pointwise triangle inequality for `graphOscillatoryIntegral`:
$\|I_{\mathrm{graph}}(\phi, a, x', x_N)\| \le \int_E \|a(y)\|\,dy$. -/
theorem norm_graphOscillatoryIntegral_le_integral_norm (ϕ : E → ℝ) (a : E → V) (x' : E)
    (xN : ℝ) : ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤ ∫ y, ‖a y‖ :=
  norm_oscillatoryPhaseIntegral_le_integral_norm _ a 1

end GraphOscillatoryIntegral

/-! ### Stationary phase upper bound via smooth ball cutoff -/

section StationaryPhaseUpperBound

private lemma integral_norm_le_of_tsupport_subset {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V]
    {u : E → V} {K : Set E} (hu : Continuous u) (hK : IsCompact K) (hsupp : tsupport u ⊆ K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y ∈ tsupport u, ‖u y‖ ≤ M) :
    ∫ y, ‖u y‖ ≤ M * volume.real K := by
  have hcpt := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport u).trans hsupp)
  have hind_int : Integrable (K.indicator fun _ ↦ M) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc ∫ y, ‖u y‖
      ≤ ∫ y, K.indicator (fun _ ↦ M) y :=
        integral_mono (hu.norm.integrable_of_hasCompactSupport hcpt.norm) hind_int fun y ↦ by
          by_cases hy : y ∈ tsupport u
          · simpa [indicator_of_mem (hsupp hy)] using hM y hy
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
            exact indicator_apply_nonneg fun _ ↦ hM0
    _ = M * volume.real K := by
        rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]

private lemma le_two_rpow_mul_one_add_abs_rpow {s w val L H : ℝ} (hs : 0 ≤ s)
    (hL0 : 0 ≤ L) (hH0 : 0 ≤ H) (hlow : |w| < 1 → val ≤ L)
    (hhigh : 1 ≤ |w| → val ≤ H * |w| ^ (-s)) :
    val ≤ ((2 : ℝ) ^ s * (L + H)) * (1 + |w|) ^ (-s) := by
  by_cases hw : |w| < 1
  · have h2s : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : 1 + |w| ≤ 2)
      (neg_nonpos.mpr hs)
    calc val ≤ L * ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) := by rw [h2s, mul_one]; exact hlow hw
      _ ≤ (L + H) * ((2 : ℝ) ^ s * (1 + |w|) ^ (-s)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hr (by positivity))
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ s * (L + H)) * (1 + |w|) ^ (-s) := by ring
  · push Not at hw
    have hr : |w| ^ (-s) ≤ (2 : ℝ) ^ s * (1 + |w|) ^ (-s) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : (1 + |w|) / 2 ≤ |w|)
        (neg_nonpos.mpr hs)
      rwa [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
        ← Real.rpow_neg zero_le_two, neg_neg, mul_comm] at h1
    have hpos : 0 ≤ (2 : ℝ) ^ s * L * (1 + |w|) ^ (-s) := by positivity
    linarith [(hhigh hw).trans (mul_le_mul_of_nonneg_left hr hH0)]

/-- **Uniform non-stationary phase bound**: on a finite-dimensional real inner product space $E$,
for any $m \in \mathbb{N}$ and $B, c_0, R, A > 0$, there exists $C > 0$ such that whenever
$\Phi \in C^{m+1}(U, \mathbb{R})$ on an open neighborhood $U$ of $\overline{B}_R(0)$ satisfies
$\|D^j \Phi\| \le B$ ($1 \le j \le m + 1$) and $\|\nabla \Phi(y)\| \ge c_0$ on $\overline{B}_R(0)$,
and $a \in C^m(E, \mathbb{C})$ has $\mathrm{supp}(a) \subseteq \overline{B}_R(0)$ with
$\|D^j a\| \le A$ ($j \le m$), for every $w \in \mathbb{R}$,
$\|I(\Phi, a, w)\| \le C (1 + |w|)^{-m}$. -/
theorem exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : ℕ) {B c₀ R A : ℝ}
    (hB : 0 < B) (hc₀ : 0 < c₀) (hR : 0 < R) (hA : 0 < A) :
    ∃ C > 0, ∀ {U : Set E}, IsOpen U → closedBall (0 : E) R ⊆ U →
      ∀ {Φ : E → ℝ} {a : E → ℂ}, ContDiffOn ℝ (m + 1 : ℕ) Φ U →
        (∀ j, 1 ≤ j → j ≤ m + 1 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B) →
        (∀ y ∈ closedBall (0 : E) R, c₀ ≤ ‖∇ Φ y‖) →
        ContDiff ℝ m a → tsupport a ⊆ closedBall (0 : E) R →
        (∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ w : ℝ, ‖oscillatoryPhaseIntegral Φ a w‖ ≤ C * (1 + |w|) ^ (-(m : ℝ)) := by
  let B₁ : ℝ := max 1 B; have hB₁_pos : 0 < B₁ := hB.trans_le (le_max_right 1 B)
  have hB₁_ge : 1 ≤ B₁ := le_max_left 1 B
  let volR : ℝ := volume.real (closedBall (0 : E) R)
  have hCop0 := phaseOpIterConst_nonneg (Module.finrank ℝ E) B m 0
  let M_high : ℝ := phaseOpIterConst (Module.finrank ℝ E) B m 0 *
    (A * B₁ ^ m) * c₀ ^ (-(2 * m : ℤ)) * volR
  let C : ℝ := (2 : ℝ) ^ (m : ℝ) * (A * volR + M_high) + R + B₁
  refine ⟨C, by positivity, fun {U} hU hRU {Φ a} hΦ hΦB hgrad_lb ha ha_supp ha_jet w ↦ ?_⟩
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  refine (le_two_rpow_mul_one_add_abs_rpow (L := A * volR) (H := M_high)
    (Nat.cast_nonneg m) (by positivity) (by positivity)
    (fun _ ↦ (norm_oscillatoryPhaseIntegral_le_integral_norm Φ a w).trans
      (integral_norm_le_of_tsupport_subset ha.continuous hK ha_supp hA.le fun y _ ↦ by
        simpa using ha_jet 0 (Nat.zero_le m) y))
    (fun hw ↦ ?_)).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  have hw_ne : w ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hw)
  have hgn : ContDiffOn ℝ 0 (∇ Φ) U := fun z hz ↦
    ((hΦ.contDiffAt (hU.mem_nhds hz)).gradient_right
      (by exact_mod_cast (Nat.le_add_left 1 m))).contDiffWithinAt
  let W : Set E := U ∩ (∇ Φ) ⁻¹' {0}ᶜ
  have hW_open : IsOpen W := hgn.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hsuppW : tsupport a ⊆ W := fun y hy ↦
    ⟨hRU (ha_supp hy), norm_ne_zero_iff.mp (ne_of_gt (hc₀.trans_le (hgrad_lb y (ha_supp hy))))⟩
  have hgradW : ∀ z ∈ W, ∇ Φ z ≠ 0 := fun _ hz ↦ hz.2
  have hibp := abs_pow_mul_norm_oscillatoryPhaseIntegral_le_nat hW_open hgradW
    (HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport a).trans ha_supp))
    hsuppW m (hΦ.mono inter_subset_left) ha hw_ne
  have hc₀_le : c₀ ≤ B₁ := by
    have h0R : (0 : E) ∈ closedBall (0 : E) R := mem_closedBall_self hR.le
    have h1 := norm_iteratedFDeriv_gradient_eq Φ 0 0; rw [norm_iteratedFDeriv_zero] at h1
    exact (hgrad_lb 0 h0R).trans
      ((h1 ▸ hΦB 1 le_rfl (Nat.le_add_left 1 m) 0 (hRU h0R)).trans (le_max_right 1 B))
  have hiter := norm_iterate_nonstationaryPhaseOp_le (ρ := fun _ ↦ c₀) hU hW_open
    inter_subset_left hgradW hsuppW (fun _ _ ↦ hc₀) (fun y hy ↦ hgrad_lb y (ha_supp hy))
    (by positivity : 0 ≤ A * B₁ ^ m) m 0 0 (by simpa using hΦ) (by simpa using ha)
    (fun j hj1 hj2 y hy ↦ hΦB j hj1 (by omega) y hy) fun z _ j hj ↦ by
      have hpow : 1 ≤ B₁ ^ m * c₀ ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hc₀ j)]
        exact (pow_le_pow_left₀ hc₀.le hc₀_le j).trans (pow_le_pow_right₀ hB₁_ge hj)
      simpa [mul_assoc] using (ha_jet j hj z).trans (le_mul_of_one_le_right hA.le hpow)
  have hint_le : ∫ y, ‖((nonstationaryPhaseOp Φ)^[m] a) y‖ ≤ M_high :=
    integral_norm_le_of_tsupport_subset
      (contDiff_iterate_nonstationaryPhaseOp_nat hW_open hgradW hsuppW m 0
        (by simpa using hΦ.mono inter_subset_left) (by simpa using ha)).continuous hK
      ((tsupport_iterate_nonstationaryPhaseOp_subset Φ a m).trans ha_supp) (by positivity)
      fun y hy ↦ by
        simpa [norm_iteratedFDeriv_zero, M_high] using
          hiter y ((tsupport_iterate_nonstationaryPhaseOp_subset Φ a m) hy)
  rw [Real.rpow_neg (abs_nonneg w), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (zero_lt_one.trans_le hw) m), mul_comm]
  exact hibp.trans hint_le

private lemma norm_iteratedFDeriv_one_sub_cutoff_smul_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : ContDiffBump (0 : E)) (hχ_out : χ.rOut = 2)
    {Mχ : ℝ} (hMχ0 : 0 ≤ Mχ) {k : ℕ} (hχ_jet : ∀ j ≤ k, ∀ z, ‖iteratedFDeriv ℝ j χ z‖ ≤ Mχ)
    (y₁ : E) {δ : ℝ} (hδ : 0 < δ) {y : E} (hy : δ ≤ ‖y - y₁‖) {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (fun z ↦ 1 - (χ : E → ℝ) (δ⁻¹ • (z - y₁))) y‖ ≤
      (Mχ + 1) * 2 ^ j * ‖y - y₁‖ ^ (-(j : ℤ)) := by
  have hy_pos : 0 < ‖y - y₁‖ := hδ.trans_le hy
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, pow_zero, mul_one]
    have hsub : |1 - (χ : E → ℝ) (δ⁻¹ • (y - y₁))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [χ.le_one (x := δ⁻¹ • (y - y₁))],
        by linarith [χ.nonneg' (δ⁻¹ • (y - y₁))]⟩
    simpa [Real.norm_eq_abs] using hsub.trans (by linarith)
  · by_cases hy2 : 2 * δ < ‖y - y₁‖
    · have hev : (fun z ↦ 1 - (χ : E → ℝ) (δ⁻¹ • (z - y₁))) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_id.sub continuous_const).norm).mem_nhds hy2] with z hz
        have hgt : χ.rOut < ‖δ⁻¹ • (z - y₁)‖ := by
          rw [hχ_out, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
          exact (lt_inv_mul_iff₀ hδ).mpr (mul_comm 2 δ ▸ hz)
        have hzero : (χ : E → ℝ) (δ⁻¹ • (z - y₁)) = 0 := image_eq_zero_of_notMem_tsupport <| by
          intro hmem; exact (not_le.mpr hgt) (mem_closedBall_zero_iff.mp (χ.tsupport_eq ▸ hmem))
        simp [hzero]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj0]
      simp only [Pi.zero_apply, norm_zero]; positivity
    · push Not at hy2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj0
      let hfn : E → ℝ := fun w ↦ 1 - (χ : E → ℝ) (δ⁻¹ • w)
      have hconst : iteratedFDeriv ℝ (m + 1) (fun w ↦ (χ : E → ℝ) (δ⁻¹ • w) - 1) (y + -y₁) =
          iteratedFDeriv ℝ (m + 1) (fun w ↦ (χ : E → ℝ) (δ⁻¹ • w)) (y - y₁) := by
        rw [iteratedFDeriv_succ_eq_comp_right, (funext fun v ↦ fderiv_sub_const (1 : ℝ) (x := v)),
          ← iteratedFDeriv_succ_eq_comp_right, ← sub_eq_add_neg]
      rw [show (fun z ↦ 1 - (χ : E → ℝ) (δ⁻¹ • (z - y₁))) = fun z ↦ hfn (z + -y₁) by
          ext z; simp [hfn, sub_eq_add_neg], iteratedFDeriv_comp_add_right (m + 1) (-y₁) y,
        show hfn = -(fun w ↦ (χ : E → ℝ) (δ⁻¹ • w) - 1) by ext w; dsimp [hfn]; ring,
        iteratedFDeriv_neg_apply, norm_neg, hconst]
      have hcomp : ‖iteratedFDeriv ℝ (m + 1) (fun w ↦ (χ : E → ℝ) (δ⁻¹ • w)) (y - y₁)‖ ≤
          Mχ * (δ⁻¹) ^ (m + 1) := by
        rw [congrFun (iteratedFDeriv_comp_const_smul δ⁻¹ (χ.contDiff (n := (m + 1 : ℕ)))) (y - y₁),
          norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_comm]
        exact mul_le_mul_of_nonneg_right (hχ_jet (m + 1) hj _) (by positivity)
      have hinv_le : δ⁻¹ ≤ 2 * ‖y - y₁‖⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hδ, show 2 * ‖y - y₁‖⁻¹ * δ = (2 * δ) / ‖y - y₁‖ by ring,
          one_le_div hy_pos]; exact hy2
      exact (hcomp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hinv_le (m + 1)) hMχ0)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : Mχ ≤ Mχ + 1) (by positivity)).trans_eq
          (by rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, mul_assoc]))

/-- **Multidimensional stationary phase upper bound under a linear gradient lower bound**: on a
finite-dimensional real inner product space $E$ of dimension $k = \dim E \ge 1$, for any
$B, c_1, R, A > 0$, there exists $C > 0$ (uniform in $\Phi$, $y_0$, and $a$) such that whenever
$\Phi \in C^{k+1}(U, \mathbb{R})$ on an open neighborhood $U$ of $\overline{B}_R(0)$ satisfies
$\|D^j \Phi\| \le B$ ($1 \le j \le k + 1$) and $c_1 \|y - y_0\| \le \|\nabla \Phi(y)\|$ for all
$y \in \overline{B}_R(0)$, and $a \in C^k(E, \mathbb{C})$ has
$\mathrm{supp}(a) \subseteq \overline{B}_R(0)$ with $\|D^j a\| \le A$ ($j \le k$), for every
$w \in \mathbb{R}$, $\|I(\Phi, a, w)\| \le C (1 + |w|)^{-k/2}$. -/
theorem exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hk : 1 ≤ Module.finrank ℝ E) {B c₁ R A : ℝ}
    (hB : 0 < B) (hc₁ : 0 < c₁) (hR : 0 < R) (hA : 0 < A) :
    ∃ C > 0, ∀ {U : Set E}, IsOpen U → closedBall (0 : E) R ⊆ U →
      ∀ {Φ : E → ℝ} (y₀ : E) {a : E → ℂ},
        ContDiffOn ℝ (Module.finrank ℝ E + 1 : ℕ) Φ U →
        (∀ j, 1 ≤ j → j ≤ Module.finrank ℝ E + 1 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B) →
        (∀ y ∈ closedBall (0 : E) R, c₁ * ‖y - y₀‖ ≤ ‖∇ Φ y‖) →
        ContDiff ℝ (Module.finrank ℝ E) a → tsupport a ⊆ closedBall (0 : E) R →
        (∀ j ≤ Module.finrank ℝ E, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ w : ℝ,
          ‖oscillatoryPhaseIntegral Φ a w‖ ≤
            C * (1 + |w|) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  set k : ℕ := Module.finrank ℝ E
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Mχ, hMχ0, hχ_jet⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
    (n := k) (χ.contDiff (n := k))
  let B₁ : ℝ := max 1 B; have hB₁_pos : 0 < B₁ := hB.trans_le (le_max_right 1 B)
  let R₁ : ℝ := max 1 (3 * R); have hR₁_ge : 1 ≤ R₁ := le_max_left _ _
  let c₂ : ℝ := max 1 c₁; have hc₂_ge : 1 ≤ c₂ := le_max_left _ _
  let volR : ℝ := volume.real (closedBall (0 : E) R)
  let vol1 : ℝ := volume.real (ball (0 : E) 1)
  let Au₂ : ℝ := 2 ^ k * ((Mχ + 1) * 2 ^ k * R₁ ^ k * A) * c₂ ^ k
  have hAu₂_nonneg : 0 ≤ Au₂ := by positivity
  let C_op : ℝ := phaseOpIterConst k B k 0; have hCop0 := phaseOpIterConst_nonneg k B k 0
  let C_ext : ℝ := (k : ℝ) * vol1 / (2 * k - k : ℝ)
  have hCext0 : 0 ≤ C_ext :=
    div_nonneg (by positivity) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  let C_near : ℝ := A * ((2 : ℝ) ^ k * vol1)
  let C_far : ℝ := C_op * Au₂ * c₁ ^ (-(2 * k : ℤ)) * C_ext
  let C : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2) * (A * volR + (C_near + C_far)) + B₁ + R
  refine ⟨C, by positivity, fun {U} hU hRU {Φ} y₀ {a} hΦ hΦB hgrad_lb ha ha_supp ha_jet w ↦ ?_⟩
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring]
  refine (le_two_rpow_mul_one_add_abs_rpow (L := A * volR) (H := C_near + C_far)
    (by positivity) (by positivity) (by positivity)
    (fun _ ↦ (norm_oscillatoryPhaseIntegral_le_integral_norm Φ a w).trans
      (integral_norm_le_of_tsupport_subset ha.continuous hK ha_supp hA.le fun y _ ↦ by
        simpa using ha_jet 0 (Nat.zero_le k) y))
    (fun hw ↦ ?_)).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
  have hw_pos : 0 < |w| := zero_lt_one.trans_le hw; have hw_ne : w ≠ 0 := abs_pos.mp hw_pos
  let y₁ : E := if ‖y₀‖ ≤ 2 * R then y₀ else 0
  have hy₁_norm : ‖y₁‖ ≤ 2 * R := by dsimp [y₁]; split_ifs with h; exacts [h, by simp [hR.le]]
  have hy₁_lb : ∀ y ∈ closedBall (0 : E) R, c₁ * ‖y - y₁‖ ≤ ‖∇ Φ y‖ := fun y hy ↦ by
    dsimp [y₁]; split_ifs with h
    · exact hgrad_lb y hy
    · push Not at h
      have hy_le : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hy
      have htri : ‖y - 0‖ ≤ ‖y - y₀‖ := by
        have h1 := norm_sub_norm_le y₀ y; rw [norm_sub_rev] at h1; simp only [sub_zero]; linarith
      exact (mul_le_mul_of_nonneg_left htri hc₁.le).trans (hgrad_lb y hy)
  have hy₁_ub : ∀ y ∈ closedBall (0 : E) R, ‖y - y₁‖ ≤ R₁ := fun y hy ↦
    (norm_sub_le y y₁).trans ((add_le_add (by simpa [mem_closedBall_zero_iff] using hy)
      hy₁_norm).trans (by have := le_max_right 1 (3 * R); linarith))
  let δ : ℝ := |w| ^ (-(1 / 2 : ℝ)); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hw_pos _
  let χδ : E → ℝ := fun y ↦ χ (δ⁻¹ • (y - y₁))
  let u₁ : E → ℂ := fun y ↦ χδ y • a y; let u₂ : E → ℂ := fun y ↦ (1 - χδ y) • a y
  have hχδ_smooth : ContDiff ℝ k χδ :=
    (χ.contDiff (n := k)).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hu₁_smooth : ContDiff ℝ k u₁ := hχδ_smooth.smul ha
  have hu₂_smooth : ContDiff ℝ k u₂ := (contDiff_const.sub hχδ_smooth).smul ha
  have ha_cpt :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport a).trans ha_supp)
  have hu₁_supp : tsupport u₁ ⊆ tsupport a := tsupport_smul_subset_right _ _
  have hu₂_supp : tsupport u₂ ⊆ tsupport a := tsupport_smul_subset_right _ _
  have hu₁_cpt := ha_cpt.of_isClosed_subset (isClosed_tsupport _) hu₁_supp
  have hu₂_cpt := ha_cpt.of_isClosed_subset (isClosed_tsupport _) hu₂_supp
  have hψ_on : ContinuousOn (fun y ↦ Complex.exp (Complex.I * w * Φ y)) U :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ.continuousOn)).cexp
  have hexp_int : ∀ v : E → ℂ, Continuous v → HasCompactSupport v → tsupport v ⊆ U →
      Integrable (fun y ↦ Complex.exp (Complex.I * w * Φ y) • v y) := fun v hv hvc hvs ↦
    ((hψ_on.smul hv.continuousOn).continuous_of_tsupport_subset hU
      ((tsupport_smul_subset_right (fun y ↦ Complex.exp (Complex.I * w * Φ y)) v).trans
        hvs)).integrable_of_hasCompactSupport
      (hvc.mono (support_smul_subset_right (fun y ↦ Complex.exp (Complex.I * w * Φ y)) v))
  have hsplit : oscillatoryPhaseIntegral Φ a w =
      oscillatoryPhaseIntegral Φ u₁ w + oscillatoryPhaseIntegral Φ u₂ w := by
    rw [show a = u₁ + u₂ by ext y; simp [u₁, u₂, sub_smul]]
    exact oscillatoryPhaseIntegral_add
      (hexp_int u₁ hu₁_smooth.continuous hu₁_cpt (hu₁_supp.trans (ha_supp.trans hRU)))
      (hexp_int u₂ hu₂_smooth.continuous hu₂_cpt (hu₂_supp.trans (ha_supp.trans hRU)))
  have hu₁_ball : tsupport u₁ ⊆ closedBall y₁ (2 * δ) := by
    refine (tsupport_smul_subset_left _ _).trans
      (closure_minimal (fun y hy ↦ ?_) isClosed_closedBall)
    have hmem : δ⁻¹ • (y - y₁) ∈ ball (0 : E) 2 := χ.support_eq ▸ mem_support.mpr hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)] at hmem
    rw [mem_closedBall, dist_eq_norm]
    exact ((inv_mul_lt_iff₀ hδ_pos).mp hmem).le.trans (by linarith)
  have hδk : δ ^ k = |w| ^ (-((k : ℝ) / 2)) := by
    rw [← Real.rpow_natCast δ k, ← Real.rpow_mul (abs_nonneg w)]; congr 1; ring
  have hI₁ : ‖oscillatoryPhaseIntegral Φ u₁ w‖ ≤ C_near * |w| ^ (-((k : ℝ) / 2)) := by
    have hu₁_pt : ∀ y ∈ tsupport u₁, ‖u₁ y‖ ≤ A := fun y _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg' _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.le_one (x := _))).trans
        (by simpa using ha_jet 0 (Nat.zero_le k) y)
    have hvol2 : volume.real (closedBall y₁ (2 * δ)) = (2 : ℝ) ^ k * vol1 * δ ^ k := by
      rw [Measure.addHaar_real_closedBall volume y₁ (by positivity : 0 ≤ 2 * δ)]
      change (2 * δ) ^ k * vol1 = (2 : ℝ) ^ k * vol1 * δ ^ k; rw [mul_pow]; ring
    exact ((norm_oscillatoryPhaseIntegral_le_integral_norm Φ u₁ w).trans
      (integral_norm_le_of_tsupport_subset hu₁_smooth.continuous
        (isCompact_closedBall y₁ (2 * δ)) hu₁_ball hA.le hu₁_pt)).trans_eq
      (by rw [hvol2, hδk]; dsimp [C_near]; ring)
  have hu₂_ext : ∀ y ∈ tsupport u₂, δ ≤ ‖y - y₁‖ := fun y hy ↦ by
    by_contra hlt; push Not at hlt
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).norm
      continuous_const).mem_nhds hlt] with z hz
    have hmem : δ⁻¹ • (z - y₁) ∈ closedBall (0 : E) χ.rIn := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      refine (inv_mul_le_iff₀ hδ_pos).mpr ?_
      have : ‖z - y₁‖ < δ := hz
      change ‖z - y₁‖ ≤ δ * 1; linarith
    simp [u₂, χδ, χ.one_of_mem_closedBall hmem]
  have hgn : ContDiffOn ℝ 0 (∇ Φ) U := fun z hz ↦
    ((hΦ.contDiffAt (hU.mem_nhds hz)).gradient_right
      (by exact_mod_cast (Nat.le_add_left 1 k))).contDiffWithinAt
  let W : Set E := U ∩ (∇ Φ) ⁻¹' {0}ᶜ
  have hW_open : IsOpen W := hgn.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hρ_pos₂ : ∀ y ∈ tsupport u₂, 0 < c₁ * ‖y - y₁‖ := fun y hy ↦
    mul_pos hc₁ (hδ_pos.trans_le (hu₂_ext y hy))
  have hρ_le₂ : ∀ y ∈ tsupport u₂, c₁ * ‖y - y₁‖ ≤ ‖∇ Φ y‖ := fun y hy ↦
    hy₁_lb y (ha_supp (hu₂_supp hy))
  have hu₂_suppW : tsupport u₂ ⊆ W := fun y hy ↦ ⟨hRU (ha_supp (hu₂_supp hy)),
    norm_ne_zero_iff.mp (ne_of_gt ((hρ_pos₂ y hy).trans_le (hρ_le₂ y hy)))⟩
  have hgradW : ∀ z ∈ W, ∇ Φ z ≠ 0 := fun _ hz ↦ hz.2
  have hibp₂ := abs_pow_mul_norm_oscillatoryPhaseIntegral_le_nat hW_open hgradW hu₂_cpt
    hu₂_suppW k (hΦ.mono inter_subset_left) hu₂_smooth hw_ne
  have hu₂_jet : ∀ z ∈ tsupport u₂, ∀ l ≤ k + 0,
      ‖iteratedFDeriv ℝ l u₂ z‖ ≤ Au₂ * (c₁ * ‖z - y₁‖) ^ (-(0 + l : ℤ)) := fun z hzs l hl ↦ by
    have hδz := hu₂_ext z hzs; have hr_pos := hδ_pos.trans_le hδz
    have hr_ub := hy₁_ub z (ha_supp (hu₂_supp hzs)); have hl' : l ≤ k := by omega
    have hsum : ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j (fun y ↦ 1 - χδ y) z‖ * ‖iteratedFDeriv ℝ (l - j) a z‖ ≤
        2 ^ k * ((Mχ + 1) * 2 ^ k * R₁ ^ k * A) * ‖z - y₁‖ ^ (-(l : ℤ)) := by
      calc ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun y ↦ 1 - χδ y) z‖ * ‖iteratedFDeriv ℝ (l - j) a z‖
          ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
              (((Mχ + 1) * 2 ^ k * R₁ ^ k * A) * ‖z - y₁‖ ^ (-(l : ℤ))) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hj_le := Finset.mem_range_succ_iff.mp hj
              have hcut := norm_iteratedFDeriv_one_sub_cutoff_smul_le χ rfl hMχ0 hχ_jet y₁
                hδ_pos hδz (hj_le.trans hl')
              have haj := ha_jet (l - j) ((Nat.sub_le l j).trans hl') z
              have hr_shift : ‖z - y₁‖ ^ (-(j : ℤ)) ≤ R₁ ^ k * ‖z - y₁‖ ^ (-(l : ℤ)) := by
                rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv,
                  le_div_iff₀ (pow_pos hr_pos l), ← pow_sub_mul_pow ‖z - y₁‖ hj_le,
                  ← mul_assoc, mul_comm _ (‖z - y₁‖ ^ (l - j)), mul_assoc,
                  inv_mul_cancel₀ (pow_ne_zero j hr_pos.ne'), mul_one]
                exact (pow_le_pow_left₀ hr_pos.le hr_ub (l - j)).trans
                  (pow_le_pow_right₀ hR₁_ge ((Nat.sub_le l j).trans hl'))
              have h2j := pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (hj_le.trans hl')
              refine (mul_le_mul (mul_le_mul_of_nonneg_left
                (hcut.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2j (by positivity)) hr_shift
                  (by positivity) (by positivity))) (Nat.cast_nonneg _)) haj
                (norm_nonneg _) (by positivity)).trans_eq (by ring)
        _ = 2 ^ l * (((Mχ + 1) * 2 ^ k * R₁ ^ k * A) * ‖z - y₁‖ ^ (-(l : ℤ))) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; rfl
        _ ≤ 2 ^ k * ((Mχ + 1) * 2 ^ k * R₁ ^ k * A) * ‖z - y₁‖ ^ (-(l : ℤ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl') (by positivity))
              (by positivity)
    have hc_shift : ‖z - y₁‖ ^ (-(l : ℤ)) ≤ c₂ ^ k * (c₁ * ‖z - y₁‖) ^ (-(0 + l : ℤ)) := by
      simp only [zero_add, mul_zpow]
      have h1 : 1 ≤ c₂ ^ k * c₁ ^ (-(l : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hc₁ l)]
        exact (pow_le_pow_left₀ hc₁.le (le_max_right 1 c₁) l).trans (pow_le_pow_right₀ hc₂_ge hl')
      exact (le_mul_of_one_le_left (by positivity) h1).trans_eq (mul_assoc _ _ _)
    exact ((norm_iteratedFDeriv_smul_le (contDiff_const.sub hχδ_smooth) ha z
      (by exact_mod_cast hl')).trans hsum).trans
      ((mul_le_mul_of_nonneg_left hc_shift (by positivity)).trans_eq (by dsimp [Au₂]; ring))
  have hiter₂ := norm_iterate_nonstationaryPhaseOp_le (ρ := fun z ↦ c₁ * ‖z - y₁‖) hU hW_open
    inter_subset_left hgradW hu₂_suppW hρ_pos₂ hρ_le₂ hAu₂_nonneg k 0 0
    (by simpa using hΦ) (by simpa using hu₂_smooth)
    (fun j hj1 hj2 y hy ↦ hΦB j hj1 (by omega) y hy) hu₂_jet
  obtain ⟨hext_int, hext_le⟩ := setIntegral_norm_sub_rpow_le (E := E) (M := k) hk (by omega) y₁
    hδ_pos
  have hI₂_int : ∫ y, ‖((nonstationaryPhaseOp Φ)^[k] u₂) y‖ ≤ C_far * δ ^ ((k : ℝ) - 2 * k) := by
    have hLk_cont := (contDiff_iterate_nonstationaryPhaseOp_nat hW_open hgradW hu₂_suppW k 0
      (by simpa using hΦ.mono inter_subset_left) (by simpa using hu₂_smooth)).continuous
    have hLk_cpt := hasCompactSupport_iterate_nonstationaryPhaseOp Φ hu₂_cpt k
    have hmeas_ext : MeasurableSet {y : E | δ ≤ ‖y - y₁‖} :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
    have hpt : (fun y ↦ ‖((nonstationaryPhaseOp Φ)^[k] u₂) y‖) ≤ {y : E | δ ≤ ‖y - y₁‖}.indicator
        fun y ↦ (C_op * Au₂ * c₁ ^ (-(2 * k : ℤ))) * ‖y - y₁‖ ^ (-(2 * (k : ℝ))) := fun y ↦ by
      dsimp only; by_cases hy : y ∈ tsupport ((nonstationaryPhaseOp Φ)^[k] u₂)
      · have hyu₂ := (tsupport_iterate_nonstationaryPhaseOp_subset Φ u₂ k) hy
        have hy0 := hiter₂ y hyu₂
        rw [norm_iteratedFDeriv_zero] at hy0; rw [indicator_of_mem (hu₂_ext y hyu₂)]
        refine hy0.trans_eq ?_
        simp only [Nat.cast_zero, zero_add, add_zero, mul_zpow]
        rw [← Real.rpow_intCast ‖y - y₁‖ (-(2 * k : ℤ)),
          show ((-(2 * k : ℤ) : ℤ) : ℝ) = -(2 * (k : ℝ)) by push_cast; ring]
        dsimp [C_op, k]; ring
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        exact indicator_apply_nonneg fun _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    have hind_ext : Integrable ({y : E | δ ≤ ‖y - y₁‖}.indicator fun y ↦
        (C_op * Au₂ * c₁ ^ (-(2 * k : ℤ))) * ‖y - y₁‖ ^ (-(2 * (k : ℝ)))) :=
      (integrable_indicator_iff hmeas_ext).mpr (hext_int.const_mul _)
    calc ∫ y, ‖((nonstationaryPhaseOp Φ)^[k] u₂) y‖
        ≤ ∫ y, {y : E | δ ≤ ‖y - y₁‖}.indicator (fun y ↦
            (C_op * Au₂ * c₁ ^ (-(2 * k : ℤ))) * ‖y - y₁‖ ^ (-(2 * (k : ℝ)))) y :=
          integral_mono (hLk_cont.norm.integrable_of_hasCompactSupport hLk_cpt.norm) hind_ext hpt
      _ ≤ (C_op * Au₂ * c₁ ^ (-(2 * k : ℤ))) * (C_ext * δ ^ ((k : ℝ) - 2 * k)) := by
          rw [integral_indicator hmeas_ext, integral_const_mul]
          exact mul_le_mul_of_nonneg_left hext_le (by positivity)
      _ = C_far * δ ^ ((k : ℝ) - 2 * k) := by dsimp [C_far]; ring
  have hI₂ : ‖oscillatoryPhaseIntegral Φ u₂ w‖ ≤ C_far * |w| ^ (-((k : ℝ) / 2)) := by
    have hw_scale : |w| ^ (-(k : ℝ)) * δ ^ ((k : ℝ) - 2 * k) = |w| ^ (-((k : ℝ) / 2)) := by
      rw [← Real.rpow_mul (abs_nonneg w), ← Real.rpow_add hw_pos]; congr 1; ring
    have h1 : ‖oscillatoryPhaseIntegral Φ u₂ w‖ ≤
        |w| ^ (-(k : ℝ)) * (C_far * δ ^ ((k : ℝ) - 2 * k)) := by
      rw [Real.rpow_neg (abs_nonneg w), Real.rpow_natCast, inv_mul_eq_div,
        le_div_iff₀ (pow_pos hw_pos k), mul_comm]
      exact hibp₂.trans hI₂_int
    exact h1.trans_eq (by rw [← mul_assoc, mul_comm (|w| ^ _) C_far, mul_assoc, hw_scale])
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith [hI₁, hI₂])

end StationaryPhaseUpperBound

/-! ### Uniform linear gradient lower bound from Hessian invertibility -/

section HessianLowerBound

/-- Over $\mathbb{R}$, if $\Phi$ is $C^2$ at $x$, its Hessian operator $D(\nabla \Phi)(x)$ is
symmetric. -/
theorem isSymmetric_fderiv_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Φ : E → ℝ} {x : E} (hΦ : ContDiffAt ℝ (2 : ℕ) Φ x) :
    (fderiv ℝ (∇ Φ) x : E →ₗ[ℝ] E).IsSymmetric :=
  TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (((hΦ.of_le (by norm_cast)).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero)
    ((hΦ.gradient_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt

private lemma gradient_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v y : E) : ∇ (fun z : E ↦ ⟪v, z⟫_ℝ) y = v := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, show (fun z : E ↦ ⟪v, z⟫_ℝ) = innerSL ℝ v from rfl,
    ((innerSL ℝ v).hasFDerivAt (x := y)).fderiv]; ext; simp

private lemma norm_fderiv_gradient_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {p z : E} {r r₀ M₃ : ℝ}
    (hr : 0 < r) (hr_lt : r < r₀) (hM₃ : 0 ≤ M₃) (hΦ : ContDiffOn ℝ (3 : ℕ) Φ (ball p r₀))
    (hΦ₃ : ∀ y ∈ ball p r₀, ‖iteratedFDeriv ℝ 3 Φ y‖ ≤ M₃) (hz : z ∈ closedBall p r) :
    ‖fderiv ℝ (∇ Φ) z - fderiv ℝ (∇ Φ) p‖ ≤ M₃ * r := by
  have hsub : closedBall p r ⊆ ball p r₀ := closedBall_subset_ball hr_lt
  have hgc2 : ContDiffOn ℝ (2 : ℕ) (∇ Φ) (ball p r₀) := fun y hy ↦
    ((hΦ.contDiffAt (isOpen_ball.mem_nhds hy)).gradient_right (by norm_cast)).contDiffWithinAt
  have hHd : ∀ y ∈ closedBall p r, DifferentiableAt ℝ (fderiv ℝ (∇ Φ)) y := fun y hy ↦
    ((hgc2.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).fderiv_right
      (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hmvt := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hHd
    (fun w hw ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_gradient_eq]
      exact hΦ₃ w (hsub hw)) (mem_closedBall_self hr.le) hz
  exact hmvt.trans
    (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz) hM₃)

/-- **Uniform linear gradient lower bound for all linear tilts**: if $\Phi \in C^3(B_{r_0}(p))$
has $\|D^3 \Phi\| \le M_3$ on $B_{r_0}(p)$ and $c_0 \|w\| \le \|D(\nabla \Phi)(p)\,w\|$ for all
$w \in E$ ($r_0, c_0 > 0$, $M_3 \ge 0$), then on $\overline{B}_r(p)$ with
$r = \min(r_0 / 2, c_0 / (4 M_3 + 1))$, for every $v \in E$ there exists $y_0 \in \overline{B}_r(p)$
such that $\frac{c_0}{4} \|y - y_0\| \le \|\nabla (\Phi + \langle v, \cdot \rangle)(y)\|$ on
$\overline{B}_r(p)$. -/
theorem exists_linear_gradient_lower_bound_of_hessian_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : E → ℝ} {p : E} {r₀ M₃ c₀ : ℝ} (hr₀ : 0 < r₀) (hM₃ : 0 ≤ M₃) (hc₀ : 0 < c₀)
    (hΦ : ContDiffOn ℝ (3 : ℕ) Φ (ball p r₀))
    (hΦ₃ : ∀ y ∈ ball p r₀, ‖iteratedFDeriv ℝ 3 Φ y‖ ≤ M₃)
    (hHess : ∀ w : E, c₀ * ‖w‖ ≤ ‖fderiv ℝ (∇ Φ) p w‖) :
    let r := min (r₀ / 2) (c₀ / (4 * M₃ + 1))
    0 < r ∧ closedBall p r ⊆ ball p r₀ ∧
      ∀ v : E, ∃ y₀ ∈ closedBall p r, ∀ y ∈ closedBall p r,
        (c₀ / 4) * ‖y - y₀‖ ≤ ‖∇ (fun z ↦ Φ z + ⟪v, z⟫_ℝ) y‖ := by
  dsimp only; set r : ℝ := min (r₀ / 2) (c₀ / (4 * M₃ + 1))
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (div_pos hc₀ (by positivity))
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hsub : closedBall p r ⊆ ball p r₀ := closedBall_subset_ball hr_lt
  refine ⟨hr_pos, hsub, fun v ↦ ?_⟩
  have hgrad_c2 : ContDiffOn ℝ (2 : ℕ) (∇ Φ) (ball p r₀) := fun z hz ↦
    ((hΦ.contDiffAt (isOpen_ball.mem_nhds hz)).gradient_right (by norm_cast)).contDiffWithinAt
  have hH_lip : ∀ z ∈ closedBall p r, ‖fderiv ℝ (∇ Φ) z - fderiv ℝ (∇ Φ) p‖ ≤ c₀ / 2 :=
    fun z hz ↦ (norm_fderiv_gradient_sub_le hr_pos hr_lt hM₃ hΦ hΦ₃ hz).trans <| by
      calc M₃ * r ≤ M₃ * (c₀ / (4 * M₃ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM₃
        _ = (M₃ / (4 * M₃ + 1)) * c₀ := by ring
        _ ≤ (1 / 2) * c₀ := mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)) hc₀.le
        _ = c₀ / 2 := by ring
  let Φv : E → ℝ := fun z ↦ Φ z + ⟪v, z⟫_ℝ
  have hgrad_tilt : ∀ z ∈ closedBall p r, ∇ Φv z = ∇ Φ z + v := fun z hz ↦ by
    change ∇ (Φ + ⇑(innerSL ℝ v)) z = ∇ Φ z + v
    rw [TauCeti.gradient_add ((hΦ.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt
      (by norm_cast)) (innerSL ℝ v).differentiableAt,
      show (⇑(innerSL ℝ v) : E → ℝ) = fun w ↦ ⟪v, w⟫_ℝ from rfl, gradient_inner_left]
  obtain ⟨y₀, hy₀, hy₀_min⟩ := (isCompact_closedBall p r).exists_isMinOn
    (nonempty_closedBall.mpr hr_pos.le)
    (((hgrad_c2.continuousOn.mono hsub).add continuousOn_const).norm.congr fun z hz ↦
      congrArg norm (hgrad_tilt z hz))
  refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
  have herr := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ (hgrad_c2.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt
      (by norm_cast)) hH_lip hy₀ hy
  have h2 : ‖fderiv ℝ (∇ Φ) p (y - y₀)‖ ≤
      ‖∇ Φ y - ∇ Φ y₀ - fderiv ℝ (∇ Φ) p (y - y₀)‖ + ‖∇ Φ y - ∇ Φ y₀‖ := by
    have heq : fderiv ℝ (∇ Φ) p (y - y₀) =
        -(∇ Φ y - ∇ Φ y₀ - fderiv ℝ (∇ Φ) p (y - y₀)) + (∇ Φ y - ∇ Φ y₀) := by abel
    exact (congrArg norm heq).le.trans ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  have htilt_diff : ∇ Φ y - ∇ Φ y₀ = ∇ Φv y - ∇ Φv y₀ := by
    rw [hgrad_tilt y hy, hgrad_tilt y₀ hy₀]; abel
  have hy₀_le : ‖∇ Φv y₀‖ ≤ ‖∇ Φv y‖ := isMinOn_iff.mp hy₀_min y hy
  have htri : ‖∇ Φv y - ∇ Φv y₀‖ ≤ 2 * ‖∇ Φv y‖ := (norm_sub_le _ _).trans (by linarith)
  linarith [hHess (y - y₀), congrArg norm htilt_diff]

end HessianLowerBound

/-! ### Partial-rank splitting and graph oscillatory integral decay -/

section PartialRankGraphOscillatoryIntegral

/-- **Rank-$k$ Hessian subspace extraction**: if $\phi$ is $C^2$ at $p$ and its Hessian
$D(\nabla \phi)(p)$ has rank at least $k \ge 1$, there exist a $k$-dimensional subspace
$W \le E$ and a constant $c_0 > 0$ such that the compressed Hessian along $W$ satisfies
$c_0 \|w\| \le \|W.\mathrm{orthogonalProjectionOnto}(D(\nabla \phi)(p)\,w)\|$ for all $w \in W$. -/
theorem exists_subspace_hessian_lower_bound_of_finrank_range {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ϕ : E → ℝ} {p : E} {k : ℕ} (hk : 1 ≤ k) (hϕ : ContDiffAt ℝ (2 : ℕ) ϕ p)
    (hrank : k ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ ϕ) p : E →ₗ[ℝ] E))) :
    ∃ (W : Submodule ℝ E) (c₀ : ℝ),
      Module.finrank ℝ W = k ∧ 0 < c₀ ∧
        ∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) p w)‖ := by
  classical
  let H : E →L[ℝ] E := fderiv ℝ (∇ ϕ) p
  have hH_symm : (H : E →ₗ[ℝ] E).IsSymmetric := isSymmetric_fderiv_gradient hϕ
  let b := hH_symm.eigenvectorBasis rfl
  let μ := hH_symm.eigenvalues rfl
  let S : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter fun i ↦ μ i ≠ 0
  have hrange_le : LinearMap.range (H : E →ₗ[ℝ] E) ≤ b.spanIndices (S : Set _) := by
    rintro _ ⟨x, rfl⟩
    rw [b.mem_spanIndices_iff]; intro i hi
    have hμ0 : μ i = 0 := by simpa [S] using hi
    have hrepr := hH_symm.eigenvectorBasis_apply_self_apply rfl x i
    simpa [b, μ, hμ0] using hrepr
  have hkS : k ≤ S.card :=
    hrank.trans ((Submodule.finrank_mono hrange_le).trans_eq (b.finrank_spanIndices S))
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hkS
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (hS₀_card ▸ hk)
  let W : Submodule ℝ E := b.spanIndices (S₀ : Set _)
  let c₀ : ℝ := S₀.inf' hS₀_ne fun i ↦ |μ i|
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hS₀_ne).mpr fun i hi ↦
    abs_pos.mpr (Finset.mem_filter.mp (hS₀_sub hi)).2
  refine ⟨W, c₀, b.finrank_spanIndices S₀ |>.trans hS₀_card, hc₀_pos, fun w ↦ ?_⟩
  have hw_mem : H w.val ∈ W := by
    rw [b.mem_spanIndices_iff]; intro i hi
    have hrepr := hH_symm.eigenvectorBasis_apply_self_apply rfl w.val i
    have h0 := b.repr_eq_zero_of_mem_spanIndices w.property hi
    simpa [b, μ, h0] using hrepr
  have hproj : W.orthogonalProjectionOnto (H w.val) = ⟨H w.val, hw_mem⟩ :=
    W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨H w.val, hw_mem⟩
  rw [hproj, ← Submodule.norm_coe]
  have hsq : (c₀ * ‖w‖) ^ 2 ≤ ‖H w.val‖ ^ 2 := by
    rw [mul_pow, ← Submodule.norm_coe w, ← b.repr.norm_map w.val, ← b.repr.norm_map (H w.val),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S₀
    · have hle : c₀ ≤ |μ i| := Finset.inf'_le (fun j ↦ |μ j|) hi
      have hrepr : (b.repr (H w.val)).ofLp i = μ i * (b.repr w.val).ofLp i :=
        hH_symm.eigenvectorBasis_apply_self_apply rfl w.val i
      rw [hrepr, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₀_pos.le hle 2) (sq_nonneg _)
    · rw [b.repr_eq_zero_of_mem_spanIndices w.property (by simpa using hi), norm_zero,
        zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

private lemma norm_iteratedFDeriv_slice_le {E W F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (j : W →L[ℝ] E) (hnorm : ‖j‖ ≤ 1)
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f U) {q : E} {w : W} (hqw : q + j w ∈ U)
    {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) w‖ ≤ ‖iteratedFDeriv ℝ i f (q + j w)‖ := by
  obtain ⟨g, hg, hgev⟩ := exists_contDiff_eq_nhds_of_contDiffOn hU hf hqw
  have hev : (fun z : W ↦ g (q + j z)) =ᶠ[𝓝 w] fun z : W ↦ f (q + j z) := by
    have hcont : Continuous (fun z : W ↦ q + j z) := continuous_const.add j.continuous
    exact (hcont.continuousAt (x := w)).tendsto.eventually hgev
  let gq : E → F := fun y ↦ g (q + y)
  have hgq : ContDiff ℝ n gq := hg.comp (contDiff_const.add contDiff_id)
  rw [← (hev.iteratedFDeriv ℝ i).eq_of_nhds, ← (hgev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (j.norm_iteratedFDeriv_comp_right_le hgq w (by exact_mod_cast hi)).trans ?_
  rw [show gq = fun y ↦ g (q + y) from rfl, iteratedFDeriv_comp_add_left i q (j w)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)

private lemma gradient_slice_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {f : E → ℝ} {q : E} {w : W}
    (hf : DifferentiableAt ℝ f (q + w.val)) :
    ∇ (fun z : W ↦ f (q + z.val)) w = W.orthogonalProjectionOnto (∇ f (q + w.val)) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  have hcomp : HasFDerivAt (fun z : W ↦ f (q + z.val))
      (fderiv ℝ f (q + w.val) ∘L W.subtypeL) w :=
    hf.hasFDerivAt.comp w ((W.subtypeL.hasFDerivAt (x := w)).const_add q)
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact (W.inner_orthogonalProjectionOnto_eq_of_mem_right u (∇ f (q + w.val))).symm

private lemma rpow_neg_le_of_le_mul {s A B c : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hc : 0 < c)
    (hle : A ≤ c * B) : B ^ (-s) ≤ c ^ s * A ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hA hc) ((div_le_iff₀ hc).mpr (by linarith))
    (neg_nonpos.mpr hs)
  rwa [Real.div_rpow hA.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg, mul_comm] at h1

/-- **Rank-$k$ splitting bound for graph oscillatory integrals**: if $W \le E$ is a subspace of
dimension $k \ge 1$ along which the compressed Hessian of $\phi \in C^{k+2}(U, \mathbb{R})$ at
$p \in U$ satisfies $c_0 \|w\| \le \|W.\mathrm{orthogonalProjectionOnto}(D(\nabla \phi)(p)\,w)\|$
($c_0 > 0$), then there exists $r > 0$ with $\overline{B}_r(p) \subseteq U$ such that for every
$A > 0$ there exists $C > 0$ (uniform in $a$, $x'$, and $x_N$) with
$\|I_{\mathrm{graph}}(\phi, a, x', x_N)\| \le C (1 + \|x'\| + |x_N|)^{-k/2}$ for all
$a \in C^k(E, \mathbb{C})$ supported in $\overline{B}_r(p)$ with $\|D^j a\| \le A$ ($j \le k$). -/
theorem exists_norm_graphOscillatoryIntegral_le_of_subspace_hessian_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ} {p : E}
    (hpU : p ∈ U) (W : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k) (hW_dim : Module.finrank ℝ W = k)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hϕ : ContDiffOn ℝ (k + 2 : ℕ) ϕ U)
    (hHess : ∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) p w)‖) :
    ∃ r > 0, closedBall p r ⊆ U ∧
      ∀ A > 0, ∃ C > 0, ∀ a : E → ℂ,
        ContDiff ℝ k a → tsupport a ⊆ closedBall p r →
        (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ (x' : E) (xN : ℝ),
          ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤
            C * (1 + ‖x'‖ + |xN|) ^ (-(k : ℝ) / 2) := by
  obtain ⟨r₁, hr₁_pos, hball_U⟩ := Metric.isOpen_iff.mp hU p hpU
  let r₀ : ℝ := r₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_r₀ : closedBall p r₀ ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr₁_pos)).trans hball_U
  obtain ⟨Bϕ, hBϕ0, hϕB⟩ := hϕ.exists_nonneg_bound_iteratedFDeriv_of_isOpen hU
    (isCompact_closedBall p r₀) hcb_r₀
  let r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2))
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos hc₀ (by positivity))
  have hr_lt_r₀ : 3 * r < r₀ := by have := min_le_left (r₀ / 4) (c₀ / (8 * Bϕ + 2)); linarith
  have hcb_U : closedBall p r ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hcb_r₀
  refine ⟨r, hr_pos, hcb_U, fun A hA ↦ ?_⟩
  let M₁ : ℝ := Bϕ + 1; have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨C_ns, hCns_pos, hCns⟩ := exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound
    (E := E) k (B := Bϕ + 1) (c₀ := 1 / 2) (R := r) (A := A) (by positivity) (by positivity)
    hr_pos hA
  obtain ⟨C_sp, hCsp_pos, hCsp⟩ :=
    exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound (E := W) (hW_dim ▸ hk)
      (B := 2 * M₁ + Bϕ) (c₁ := c₀ / 8) (R := r) (A := A) (by positivity) (by positivity)
      hr_pos hA
  let volEr : ℝ := volume.real (closedBall p r)
  let volWperp : ℝ := volume.real (closedBall (0 : Wᗮ) r)
  let s : ℝ := (k : ℝ) / 2; have hs0 : 0 ≤ s := by positivity
  let C₁ : ℝ := (2 * M₁ + 1) ^ s * (A * volEr + 1)
  let C₂ : ℝ := (3 : ℝ) ^ s * C_ns
  let C₃ : ℝ := (2 * M₁ + 2) ^ s * (C_sp * volWperp + 1)
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, fun a ha ha_supp ha_jet x' xN ↦ ?_⟩
  have hK : IsCompact (closedBall p r) := isCompact_closedBall p r
  have hexp_neg : -(k : ℝ) / 2 = -s := by dsimp [s]; ring
  rw [hexp_neg]
  have hfreq_pos : 0 < 1 + ‖x'‖ + |xN| := by positivity
  by_cases hlow : ‖x'‖ + |xN| ≤ 2 * M₁
  · have hI : ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤ A * volEr :=
      (norm_graphOscillatoryIntegral_le_integral_norm ϕ a x' xN).trans
        (integral_norm_le_of_tsupport_subset ha.continuous hK ha_supp hA.le fun y _ ↦ by
          simpa using ha_jet 0 (Nat.zero_le k) y)
    have hrpow := rpow_neg_le_of_le_mul hs0 hfreq_pos (by positivity : 0 < 2 * M₁ + 1)
      (by linarith : 1 + ‖x'‖ + |xN| ≤ (2 * M₁ + 1) * 1)
    rw [Real.one_rpow] at hrpow
    calc ‖graphOscillatoryIntegral ϕ a x' xN‖
        ≤ (A * volEr + 1) * ((2 * M₁ + 1) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
          (by linarith : _ ≤ (A * volEr + 1) * 1).trans
            (mul_le_mul_of_nonneg_left hrpow (by positivity))
      _ = C₁ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₁]; ring
      _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at hlow
    by_cases hns : 2 * M₁ * |xN| < ‖x'‖
    · have hw1 : 1 < ‖x'‖ := by
        by_contra hc; push Not at hc
        have : 2 * |xN| ≤ 2 * M₁ * |xN| :=
          mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (abs_nonneg _)
        linarith [show 1 ≤ M₁ by dsimp [M₁]; linarith]
      have hw_ne : ‖x'‖ ≠ 0 := (zero_lt_one.trans hw1).ne'
      let u : E := ‖x'‖⁻¹ • x'; let t : ℝ := ‖x'‖⁻¹ * xN
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw_ne]
      have ht_abs : |t| ≤ 1 / (2 * M₁) := by
        rw [abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul,
          div_le_div_iff₀ (zero_lt_one.trans hw1) (by positivity)]; linarith
      let ap : E → ℂ := fun z ↦ a (p + z)
      let Φp : E → ℝ := fun z ↦ ⟪u, p + z⟫_ℝ + t * ϕ (p + z)
      have htrans : graphOscillatoryIntegral ϕ a x' xN = oscillatoryPhaseIntegral Φp ap ‖x'‖ := by
        rw [graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hw_ne,
          oscillatoryPhaseIntegral_def, oscillatoryPhaseIntegral_def]
        exact ((measurePreserving_add_left volume p).integral_comp
          (MeasurableEquiv.addLeft p).measurableEmbedding _).symm
      have hap_supp : tsupport ap ⊆ closedBall 0 r :=
        (tsupport_comp_subset_preimage a (continuous_const.add continuous_id)).trans fun z hz ↦ by
          simpa [mem_closedBall, dist_eq_norm, add_comm p z] using ha_supp hz
      have hap_jet : ∀ j ≤ k, ∀ z, ‖iteratedFDeriv ℝ j ap z‖ ≤ A := fun j hj z ↦ by
        rw [show ap = fun w ↦ a (p + w) from rfl, iteratedFDeriv_comp_add_left j p z]
        exact ha_jet j hj (p + z)
      have hϕ_shift : ContDiffOn ℝ (k + 1 : ℕ) (fun z ↦ ϕ (p + z)) (ball 0 r₀) :=
        ((hϕ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))).comp
          (contDiff_const.add contDiff_id).contDiffOn fun z hz ↦ hcb_r₀
            (ball_subset_closedBall (by simpa [mem_ball, dist_eq_norm, add_comm p z] using hz)))
      have hΦp_smooth : ContDiffOn ℝ (k + 1 : ℕ) Φp (ball 0 r₀) :=
        (((innerSL ℝ u).contDiff.comp (contDiff_const.add contDiff_id)).contDiffOn).add
          (contDiffOn_const.mul hϕ_shift)
      have ht_le_one : |t| ≤ 1 :=
        ht_abs.trans (by rw [div_le_one (by positivity)]; dsimp [M₁]; linarith)
      have hΦp_B : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ z ∈ ball (0 : E) r₀,
          ‖iteratedFDeriv ℝ j Φp z‖ ≤ Bϕ + 1 := fun j hj1 hj2 z hz ↦ by
        have hlin_c : ContDiff ℝ (j : ℕ) (fun w : E ↦ ⟪u, p + w⟫_ℝ) :=
          (innerSL ℝ u).contDiff.comp (contDiff_const.add contDiff_id)
        have hϕz_at : ContDiffAt ℝ (j : ℕ) (fun w : E ↦ ϕ (p + w)) z :=
          (hϕ_shift.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hj2)
        change ‖iteratedFDeriv ℝ j ((fun w ↦ ⟪u, p + w⟫_ℝ) + fun w ↦ t * ϕ (p + w)) z‖ ≤ _
        rw [iteratedFDeriv_add_apply (i := j) (hlin_c.contDiffAt (x := z))
          (contDiffAt_const.mul hϕz_at)]
        have hlin_j : ‖iteratedFDeriv ℝ j (fun w : E ↦ ⟪u, p + w⟫_ℝ) z‖ ≤ 1 := by
          rw [show (fun w : E ↦ ⟪u, p + w⟫_ℝ) = fun w ↦ (innerSL ℝ u) (p + w) from rfl,
            iteratedFDeriv_comp_add_left j p z]
          exact ((innerSL ℝ u).norm_iteratedFDeriv_le_norm hj1 (p + z)).trans
            (((innerSL ℝ).le_opNorm u).trans ((mul_le_of_le_one_left (norm_nonneg u)
              (norm_innerSL_le ℝ)).trans hu_norm.le))
        have hϕ_j : ‖iteratedFDeriv ℝ j (fun w : E ↦ t * ϕ (p + w)) z‖ ≤ Bϕ := by
          change ‖iteratedFDeriv ℝ j (t • fun w : E ↦ ϕ (p + w)) z‖ ≤ Bϕ
          rw [iteratedFDeriv_const_smul_apply hϕz_at, norm_smul, Real.norm_eq_abs,
            iteratedFDeriv_comp_add_left j p z]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans (hϕB j (by omega) (p + z)
            (ball_subset_closedBall (by simpa [mem_ball, dist_eq_norm, add_comm p z] using hz)))
        exact (norm_add_le _ _).trans (by linarith)
      have hΦp_grad : ∀ z ∈ closedBall (0 : E) r, 1 / 2 ≤ ‖∇ Φp z‖ := fun z hz ↦ by
        have hpz_r : p + z ∈ closedBall p r := by
          simpa [mem_closedBall, dist_eq_norm, add_comm p z] using hz
        have hϕd : DifferentiableAt ℝ ϕ (p + z) :=
          (hϕ.contDiffAt (hU.mem_nhds (hcb_U hpz_r))).differentiableAt
            (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0)
        have hgz : ∇ Φp z = u + t • ∇ ϕ (p + z) := (hasGradientAt_iff_hasFDerivAt.mpr <|
          (((innerSL ℝ u).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add p)).add
            ((hϕd.hasGradientAt.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add p)).const_mul t))
              |>.congr_fderiv (by ext w; simp)).gradient
        have hgB : ‖∇ ϕ (p + z)‖ ≤ Bϕ := by
          have h0 := norm_iteratedFDeriv_gradient_eq ϕ 0 (p + z)
          rw [norm_iteratedFDeriv_zero] at h0
          exact h0 ▸ hϕB 1 (by omega) (p + z)
            (closedBall_subset_closedBall (by linarith : r ≤ r₀) hpz_r)
        have hgnorm : ‖t • ∇ ϕ (p + z)‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          refine (mul_le_mul ht_abs hgB (norm_nonneg _) (by positivity)).trans ?_
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; dsimp [M₁]; linarith
        have htri : ‖u‖ - ‖t • ∇ ϕ (p + z)‖ ≤ ‖u + t • ∇ ϕ (p + z)‖ := by
          simpa using norm_sub_norm_le u (-t • ∇ ϕ (p + z))
        rw [hgz]; linarith [hu_norm]
      have hbd := hCns isOpen_ball (closedBall_subset_ball (by linarith)) hΦp_smooth hΦp_B
        hΦp_grad (ha.comp (contDiff_const.add contDiff_id)) hap_supp hap_jet ‖x'‖
      rw [abs_norm] at hbd
      have hrpow1 : (1 + ‖x'‖) ^ (-(k : ℝ)) ≤ (1 + ‖x'‖) ^ (-s) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) k])
      have hfreq3 : 1 + ‖x'‖ + |xN| ≤ 3 * (1 + ‖x'‖) := by
        have : 1 * |xN| ≤ 2 * M₁ * |xN| :=
          mul_le_mul_of_nonneg_right (by dsimp [M₁]; linarith) (abs_nonneg _)
        linarith
      have hrpow2 := rpow_neg_le_of_le_mul hs0 hfreq_pos (by norm_num : (0 : ℝ) < 3) hfreq3
      calc ‖graphOscillatoryIntegral ϕ a x' xN‖
          = ‖oscillatoryPhaseIntegral Φp ap ‖x'‖‖ := congrArg norm htrans
        _ ≤ C_ns * ((3 : ℝ) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
            hbd.trans (mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) hCns_pos.le)
        _ = C₂ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₂]; ring
        _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · push Not at hns
      have hxN_pos : 0 < |xN| := by
        by_contra hc; push Not at hc
        rw [le_antisymm hc (abs_nonneg _), mul_zero] at hns; linarith
      have hxN_ne : xN ≠ 0 := abs_pos.mp hxN_pos
      let v : E := xN⁻¹ • x'
      have hv_norm : ‖v‖ ≤ 2 * M₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv]; exact (inv_mul_le_iff₀ hxN_pos).mpr (by linarith)
      let T : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] E := W.orthogonalDecomposition.symm
      let sliceMap : W × Wᗮ → E := fun q ↦ p + T (WithLp.toLp 2 q)
      let sliceHomeo : W × Wᗮ ≃ₜ E :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ W Wᗮ).symm.toHomeomorph.trans
          (T.toHomeomorph.trans (Homeomorph.addLeft p))
      have hmp : MeasurePreserving sliceMap (volume.prod volume) volume :=
        (measurePreserving_add_left volume p).comp
          (T.measurePreserving.comp (WithLp.volume_preserving_toLp W Wᗮ))
      have hslice_eq : ∀ q : W × Wᗮ, sliceMap q = p + q.2.val + q.1.val := fun q ↦ by
        simp [sliceMap, T, add_assoc, add_comm q.1.val]
      have hslice_mem : ∀ {z₁ : W} {z₂ : Wᗮ}, p + z₂.val + z₁.val ∈ closedBall p r →
          ‖z₁‖ ≤ r ∧ ‖z₂‖ ≤ r := fun {z₁ z₂} hmem ↦ by
        rw [← hslice_eq (z₁, z₂), mem_closedBall, dist_eq_norm] at hmem
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hmem 2
        simp only [sliceMap, add_sub_cancel_left, T.norm_map, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.toLp_fst, WithLp.toLp_snd] at hsq
        exact ⟨(sq_le_sq₀ (norm_nonneg z₁) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₂‖]),
          (sq_le_sq₀ (norm_nonneg z₂) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₁‖])⟩
      let ψE : E → ℂ := fun y ↦ Complex.exp (Complex.I * (xN : ℂ) * ((⟪v, y⟫_ℝ + ϕ y : ℝ) : ℂ))
      let Ψ : E → ℂ := fun y ↦ ψE y • a y
      have hΨ_cont : Continuous Ψ :=
        (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (((innerSL ℝ v).continuous.continuousOn).add hϕ.continuousOn))).cexp).smul
          ha.continuous.continuousOn).continuous_of_tsupport_subset hU
          ((tsupport_smul_subset_right ψE a).trans (ha_supp.trans hcb_U))
      have hΨ_int : Integrable Ψ volume := hΨ_cont.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hK
          ((subset_tsupport a).trans ha_supp)).mono (support_smul_subset_right ψE a))
      let I_slice : Wᗮ → ℂ := fun z₂ ↦ oscillatoryPhaseIntegral
        (fun z₁ : W ↦ ⟪v, p + z₂.val + z₁.val⟫_ℝ + ϕ (p + z₂.val + z₁.val))
        (fun z₁ : W ↦ a (p + z₂.val + z₁.val)) xN
      have hfubini : graphOscillatoryIntegral ϕ a x' xN = ∫ z₂ : Wᗮ, I_slice z₂ := by
        rw [graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hxN_ne,
          oscillatoryPhaseIntegral_def, show (fun y ↦ Complex.exp (Complex.I * (xN : ℂ) *
            ((⟪v, y⟫_ℝ + (xN⁻¹ * xN) * ϕ y : ℝ) : ℂ)) • a y) = Ψ by
            ext y; simp [Ψ, ψE, inv_mul_cancel₀ hxN_ne],
          ← hmp.integral_comp sliceHomeo.measurableEmbedding Ψ,
          integral_prod_symm (fun q : W × Wᗮ ↦ Ψ (sliceMap q))
            (hmp.integrable_comp_of_integrable hΨ_int)]
        congr 1; ext z₂; dsimp only [I_slice]; rw [oscillatoryPhaseIntegral_def]
        congr 1; ext z₁; simp [Ψ, ψE, hslice_eq (z₁, z₂)]
      have hslice_int : Integrable (fun z₂ : Wᗮ ↦ ‖I_slice z₂‖) :=
        (hmp.integrable_comp_of_integrable hΨ_int).swap.integral_prod_left.norm.congr
          (ae_of_all _ fun z₂ ↦ by
            dsimp only [Function.comp_apply, Prod.swap_prod_mk, I_slice]
            rw [oscillatoryPhaseIntegral_def]; congr 1; congr 1; ext z₁
            simp [Ψ, ψE, hslice_eq (z₁, z₂)])
      have hsub_norm : ‖W.subtypeL‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
      have hslice_bound : ∀ z₂ : Wᗮ, ‖I_slice z₂‖ ≤
          (closedBall (0 : Wᗮ) r).indicator (fun _ ↦ C_sp * (1 + |xN|) ^ (-s)) z₂ := fun z₂ ↦ by
        by_cases hz₂ : z₂ ∈ closedBall (0 : Wᗮ) r
        · rw [indicator_of_mem hz₂]
          let q : E := p + z₂.val; let Φ₀ : W → ℝ := fun z₁ ↦ ϕ (q + z₁.val)
          let vw : W := W.orthogonalProjectionOnto v; let cv : ℝ := ⟪v, q⟫_ℝ
          let Φw : W → ℝ := fun z₁ ↦ Φ₀ z₁ + ⟪vw, z₁⟫_ℝ; let aw : W → ℂ := fun z₁ ↦ a (q + z₁.val)
          have hphase_eq : (fun z₁ : W ↦ ⟪v, p + z₂.val + z₁.val⟫_ℝ + ϕ (p + z₂.val + z₁.val)) =
              fun z₁ : W ↦ Φw z₁ + cv := funext fun z₁ ↦ by
            have h0 : ⟪vw, z₁⟫_ℝ = ⟪v, z₁.val⟫_ℝ :=
              W.inner_orthogonalProjectionOnto_eq_of_mem_right z₁ v
            simp only [Φw, Φ₀, q, cv, inner_add_right, h0]; ring
          have hconst_phase : ‖I_slice z₂‖ = ‖oscillatoryPhaseIntegral Φw aw xN‖ := by
            dsimp only [I_slice]
            rw [hphase_eq, oscillatoryPhaseIntegral_def, oscillatoryPhaseIntegral_def]
            have hfac : (fun z₁ : W ↦ Complex.exp
                (Complex.I * (xN : ℂ) * ((Φw z₁ + cv : ℝ) : ℂ)) • aw z₁) =
                fun z₁ ↦ Complex.exp (Complex.I * (xN : ℂ) * (cv : ℂ)) •
                  (Complex.exp (Complex.I * (xN : ℂ) * ((Φw z₁ : ℝ) : ℂ)) • aw z₁) := by
              ext z₁; rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [hfac, integral_smul, norm_smul,
              show Complex.I * (xN : ℂ) * (cv : ℂ) = ((xN * cv : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          rw [hconst_phase]
          have hz₂_norm : ‖z₂‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hz₂
          let rW : ℝ := 2 * r; have hrW_pos : 0 < rW := by positivity
          have hq_ball : ∀ z₁ ∈ ball (0 : W) rW, q + z₁.val ∈ closedBall p r₀ := fun z₁ hz₁ ↦ by
            have hz₁_lt : ‖z₁‖ < 2 * r := by simpa [mem_ball_zero_iff, rW] using hz₁
            have htri : ‖q + z₁.val - p‖ ≤ ‖z₂‖ + ‖z₁‖ := by
              simpa [q, add_assoc] using norm_add_le z₂.val z₁.val
            rw [mem_closedBall, dist_eq_norm]; linarith
          have hΦ₀_c3 : ContDiffOn ℝ (3 : ℕ) Φ₀ (ball 0 rW) :=
            ((hϕ.of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))).comp
              (contDiff_const.add W.subtypeL.contDiff).contDiffOn fun z₁ hz₁ ↦
                hcb_r₀ (hq_ball z₁ hz₁))
          have hΦ₀_3 : ∀ z₁ ∈ ball (0 : W) rW, ‖iteratedFDeriv ℝ 3 Φ₀ z₁‖ ≤ Bϕ := fun z₁ hz₁ ↦
            (norm_iteratedFDeriv_slice_le hU W.subtypeL hsub_norm hϕ
              (hcb_r₀ (hq_ball z₁ hz₁)) (by omega)).trans (hϕB 3 (by omega) _ (hq_ball z₁ hz₁))
          have hHess_q : ∀ w : W, (c₀ / 2) * ‖w‖ ≤ ‖fderiv ℝ (∇ Φ₀) 0 w‖ := fun w ↦ by
            have hgrad_ev : ∇ Φ₀ =ᶠ[𝓝 (0 : W)]
                fun z₁ ↦ W.orthogonalProjectionOnto (∇ ϕ (q + z₁.val)) := by
              filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hrW_pos)] with z₁ hz₁
              exact gradient_slice_eq W ((hϕ.contDiffAt (hU.mem_nhds
                (hcb_r₀ (hq_ball z₁ hz₁)))).differentiableAt
                  (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0))
            have hq_r₀ : q ∈ closedBall p r₀ := by
              simpa [add_zero] using hq_ball 0 (mem_ball_self hrW_pos)
            have hq_gdiff : DifferentiableAt ℝ (∇ ϕ) q :=
              ((hϕ.contDiffAt (hU.mem_nhds (hcb_r₀ hq_r₀))).gradient_right
                (m := 1) (by exact_mod_cast (by omega : 2 ≤ k + 2))).differentiableAt one_ne_zero
            have hfd_eq : fderiv ℝ (∇ Φ₀) 0 =
                W.orthogonalProjectionOnto ∘L fderiv ℝ (∇ ϕ) q ∘L W.subtypeL := by
              rw [hgrad_ev.fderiv.eq_of_nhds]
              have hq_g0 : HasFDerivAt (∇ ϕ) (fderiv ℝ (∇ ϕ) q) (q + W.subtypeL 0) := by
                simpa using hq_gdiff.hasFDerivAt
              exact (W.orthogonalProjectionOnto.hasFDerivAt.comp (0 : W)
                (hq_g0.comp (0 : W) ((W.subtypeL.hasFDerivAt (x := 0)).const_add q))).fderiv
            rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
            have hball_sub : ball p (2 * r) ⊆ closedBall p r₀ := fun y hy ↦
              ball_subset_closedBall (ball_subset_ball (by linarith) hy)
            have hϕ_ball3 : ContDiffOn ℝ (3 : ℕ) ϕ (ball p (2 * r)) :=
              (hϕ.mono (hball_sub.trans hcb_r₀)).of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))
            have hdiff_H : ‖fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) p‖ ≤ c₀ / 2 := by
              refine (norm_fderiv_gradient_sub_le hr_pos (by linarith : r < 2 * r) hBϕ0 hϕ_ball3
                (fun y hy ↦ hϕB 3 (by omega) y (hball_sub hy))
                (by simpa [q, mem_closedBall, dist_eq_norm] using hz₂_norm)).trans ?_
              calc Bϕ * r ≤ Bϕ * (c₀ / (8 * Bϕ + 2)) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) hBϕ0
                _ = (Bϕ / (8 * Bϕ + 2)) * c₀ := by ring
                _ ≤ (1 / 2) * c₀ := mul_le_mul_of_nonneg_right
                    ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)) hc₀.le
                _ = c₀ / 2 := by ring
            have herr_w : ‖W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) p) w)‖ ≤
                (c₀ / 2) * ‖w‖ :=
              (W.norm_orthogonalProjectionOnto_apply_le _).trans
                (((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) p).le_opNorm w.val).trans
                  ((mul_le_mul_of_nonneg_right hdiff_H (norm_nonneg _)).trans_eq (by simp)))
            have htri : ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) p w)‖ ≤
                ‖W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) p) w)‖ +
                  ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w)‖ := by
              have heq : W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) p w) =
                  -W.orthogonalProjectionOnto ((fderiv ℝ (∇ ϕ) q - fderiv ℝ (∇ ϕ) p) w) +
                    W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w) := by simp [map_sub]
              exact (congrArg norm heq).le.trans ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
            have hp_lb := hHess w
            change (c₀ / 2) * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) q w)‖
            linarith
          have ⟨_, _, hlin_all⟩ := exists_linear_gradient_lower_bound_of_hessian_lower_bound
            (E := W) (Φ := Φ₀) (p := 0) (r₀ := rW) (M₃ := Bϕ) (c₀ := c₀ / 2)
            hrW_pos hBϕ0 (half_pos hc₀) hΦ₀_c3 hΦ₀_3 hHess_q
          obtain ⟨z₁_0, _, hgrad_lb_W⟩ := hlin_all vw
          have hr_eq : min (rW / 2) ((c₀ / 2) / (4 * Bϕ + 1)) = r := by
            dsimp [r, rW]; rw [mul_div_cancel_left₀ _ two_ne_zero,
              show (c₀ / 2) / (4 * Bϕ + 1) = c₀ / (8 * Bϕ + 2) by field_simp; ring,
              min_assoc, min_self]
          rw [hr_eq] at hgrad_lb_W
          have hΦw_smooth : ContDiffOn ℝ (Module.finrank ℝ W + 1 : ℕ) Φw (ball 0 rW) := by
            rw [hW_dim]
            exact ((hϕ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))).comp
              (contDiff_const.add W.subtypeL.contDiff).contDiffOn
              (fun z₁ hz₁ ↦ hcb_r₀ (hq_ball z₁ hz₁))).add (innerSL ℝ vw).contDiff.contDiffOn
          have hvw_norm : ‖vw‖ ≤ 2 * M₁ :=
            (W.norm_orthogonalProjectionOnto_apply_le v).trans hv_norm
          have hΦw_B : ∀ j, 1 ≤ j → j ≤ Module.finrank ℝ W + 1 → ∀ z₁ ∈ ball (0 : W) rW,
              ‖iteratedFDeriv ℝ j Φw z₁‖ ≤ 2 * M₁ + Bϕ := fun j hj1 hj2 z₁ hz₁ ↦ by
            rw [hW_dim] at hj2
            have hΦ₀_at : ContDiffAt ℝ (j : ℕ) Φ₀ z₁ :=
              (((hϕ.of_le (by exact_mod_cast (by omega : j ≤ k + 2))).comp
                (contDiff_const.add W.subtypeL.contDiff).contDiffOn
                fun y hy ↦ hcb_r₀ (hq_ball y hy)).contDiffAt (isOpen_ball.mem_nhds hz₁))
            change ‖iteratedFDeriv ℝ j (Φ₀ + ⇑(innerSL ℝ vw)) z₁‖ ≤ _
            rw [iteratedFDeriv_add_apply (i := j) hΦ₀_at
              ((innerSL ℝ vw).contDiff.contDiffAt (x := z₁))]
            have h1 : ‖iteratedFDeriv ℝ j Φ₀ z₁‖ ≤ Bϕ :=
              (norm_iteratedFDeriv_slice_le hU W.subtypeL hsub_norm hϕ
                (hcb_r₀ (hq_ball z₁ hz₁)) (by omega)).trans (hϕB j (by omega) _ (hq_ball z₁ hz₁))
            have h2 := ((innerSL ℝ vw).norm_iteratedFDeriv_le_norm hj1 z₁).trans
              (((innerSL ℝ).le_opNorm vw).trans ((mul_le_of_le_one_left (norm_nonneg vw)
                (norm_innerSL_le ℝ)).trans hvw_norm))
            exact (norm_add_le _ _).trans (by linarith)
          have haw_smooth : ContDiff ℝ (Module.finrank ℝ W) aw := by
            rw [hW_dim]; exact ha.comp (contDiff_const.add W.subtypeL.contDiff)
          have haw_supp : tsupport aw ⊆ closedBall 0 r :=
            (tsupport_comp_subset_preimage a (continuous_const.add W.subtypeL.continuous)).trans
              fun z₁ hz₁ ↦ mem_closedBall_zero_iff.mpr (hslice_mem (ha_supp hz₁)).1
          have haw_jet : ∀ j ≤ Module.finrank ℝ W, ∀ z₁, ‖iteratedFDeriv ℝ j aw z₁‖ ≤ A :=
            fun j hj z₁ ↦ by
              rw [hW_dim] at hj
              exact (norm_iteratedFDeriv_slice_le isOpen_univ W.subtypeL hsub_norm ha.contDiffOn
                (mem_univ _) hj).trans (ha_jet j hj (q + z₁.val))
          have hgrad_W' : ∀ z₁ ∈ closedBall (0 : W) r, c₀ / 8 * ‖z₁ - z₁_0‖ ≤ ‖∇ Φw z₁‖ :=
            fun z₁ hz₁ ↦ by
              have h := hgrad_lb_W z₁ hz₁
              rw [show (c₀ / 2) / 4 = c₀ / 8 by ring] at h
              exact h
          have hres := hCsp isOpen_ball (closedBall_subset_ball (by dsimp [rW]; linarith))
            z₁_0 hΦw_smooth hΦw_B hgrad_W' haw_smooth haw_supp haw_jet xN
          rwa [hW_dim, hexp_neg] at hres
        · rw [indicator_of_notMem hz₂]
          have hz₂_gt : r < ‖z₂‖ := by simpa [mem_closedBall_zero_iff] using hz₂
          have haw_zero : (fun z₁ : W ↦ a (p + z₂.val + z₁.val)) = 0 := by
            ext z₁; by_contra hne
            exact (not_le_of_gt hz₂_gt) (hslice_mem (ha_supp (subset_tsupport a hne))).2
          dsimp [I_slice]; rw [haw_zero, oscillatoryPhaseIntegral_zero_amp, norm_zero]
      have hind_Wp : Integrable ((closedBall (0 : Wᗮ) r).indicator
          fun _ ↦ C_sp * (1 + |xN|) ^ (-s)) :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (integrableOn_const (isCompact_closedBall (0 : Wᗮ) r).measure_lt_top.ne)
      have hint_Wperp : ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤
          (C_sp * volWperp) * (1 + |xN|) ^ (-s) := by
        rw [hfubini]
        refine ((norm_integral_le_integral_norm I_slice).trans
          (integral_mono hslice_int hind_Wp hslice_bound)).trans_eq ?_
        rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
        dsimp [volWperp]; ring
      have hrpow_xN := rpow_neg_le_of_le_mul hs0 hfreq_pos (by positivity : 0 < 2 * M₁ + 2)
        (by nlinarith [hM₁_pos, abs_nonneg xN] : 1 + ‖x'‖ + |xN| ≤ (2 * M₁ + 2) * (1 + |xN|))
      calc ‖graphOscillatoryIntegral ϕ a x' xN‖
          ≤ (C_sp * volWperp + 1) * ((2 * M₁ + 2) ^ s * (1 + ‖x'‖ + |xN|) ^ (-s)) :=
            (hint_Wperp.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans
              (mul_le_mul_of_nonneg_left hrpow_xN (by positivity))
        _ = C₃ * (1 + ‖x'‖ + |xN|) ^ (-s) := by dsimp [C₃]; ring
        _ ≤ (C₁ + C₂ + C₃) * (1 + ‖x'‖ + |xN|) ^ (-s) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Partial-rank graph oscillatory integral theorem (Littman-type decay)**: on a
finite-dimensional real inner product space $E$, if $\phi \in C^{k+2}(U, \mathbb{R})$ on an open
neighborhood $U$ of $p \in E$ has Hessian $D(\nabla \phi)(p)$ of rank at least $k \ge 1$, then
there exists $r > 0$ with $\overline{B}_r(p) \subseteq U$ such that for every $A > 0$ there exists
$C > 0$ (uniform in $a$, $x'$, and $x_N$) with
$\|I_{\mathrm{graph}}(\phi, a, x', x_N)\| \le C (1 + \|x'\| + |x_N|)^{-k/2}$ for all
$a \in C^k(E, \mathbb{C})$ supported in $\overline{B}_r(p)$ with $\|D^j a\| \le A$ ($j \le k$). -/
theorem exists_norm_graphOscillatoryIntegral_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ} {p : E}
    (hpU : p ∈ U) {k : ℕ} (hk : 1 ≤ k) (hϕ : ContDiffOn ℝ (k + 2 : ℕ) ϕ U)
    (hrank : k ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ ϕ) p : E →ₗ[ℝ] E))) :
    ∃ r > 0, closedBall p r ⊆ U ∧
      ∀ A > 0, ∃ C > 0, ∀ a : E → ℂ,
        ContDiff ℝ k a → tsupport a ⊆ closedBall p r →
        (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ (x' : E) (xN : ℝ),
          ‖graphOscillatoryIntegral ϕ a x' xN‖ ≤
            C * (1 + ‖x'‖ + |xN|) ^ (-(k : ℝ) / 2) := by
  obtain ⟨W, c₀, hW_dim, hc₀, hHess⟩ := exists_subspace_hessian_lower_bound_of_finrank_range hk
    ((hϕ.contDiffAt (hU.mem_nhds hpU)).of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))) hrank
  exact exists_norm_graphOscillatoryIntegral_le_of_subspace_hessian_lower_bound hU hpU W hk
    hW_dim hc₀ hϕ hHess

/-- **Euclidean ambient-norm graph oscillatory integral bound**: under the hypotheses of
`exists_norm_graphOscillatoryIntegral_le`, for every ambient vector
$x \in E \times_{L^2} \mathbb{R}$,
$\|I_{\mathrm{graph}}(\phi, a, x_1, x_2)\| \le C (1 + \|x\|)^{-k/2}$. -/
theorem exists_norm_graphOscillatoryIntegral_le_prod_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ} {p : E}
    (hpU : p ∈ U) {k : ℕ} (hk : 1 ≤ k) (hϕ : ContDiffOn ℝ (k + 2 : ℕ) ϕ U)
    (hrank : k ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (∇ ϕ) p : E →ₗ[ℝ] E))) :
    ∃ r > 0, closedBall p r ⊆ U ∧
      ∀ A > 0, ∃ C > 0, ∀ a : E → ℂ,
        ContDiff ℝ k a → tsupport a ⊆ closedBall p r →
        (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ x : WithLp 2 (E × ℝ),
          ‖graphOscillatoryIntegral ϕ a x.fst x.snd‖ ≤
            C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by
  obtain ⟨r, hr_pos, hcb_U, hmain⟩ := exists_norm_graphOscillatoryIntegral_le hU hpU hk hϕ hrank
  refine ⟨r, hr_pos, hcb_U, fun A hA ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hmain A hA
  refine ⟨C, hC_pos, fun a ha ha_supp ha_jet x ↦ (hC a ha ha_supp ha_jet x.fst x.snd).trans ?_⟩
  have hnorm_le : ‖x‖ ≤ ‖x.fst‖ + |x.snd| :=
    (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, add_sq]
      nlinarith [norm_nonneg x.fst, abs_nonneg x.snd]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)) hC_pos.le

end PartialRankGraphOscillatoryIntegral

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Positive quadratic-phase witness on $\mathbb{R}^2$**: for the nondegenerate quadratic phase
$\phi(y) = \frac{1}{2} \|y\|^2$ on `EuclideanSpace ℝ (Fin 2)`, there exist a nonzero nonnegative
smooth compactly supported amplitude $a \in C_c^\infty(\mathbb{R}^2, \mathbb{C})$ and a constant
$C > 0$ such that $\int_{\mathbb{R}^2} \mathrm{Re}\,a(y)\,dy > 0$ and
$\|I(\phi, a, w)\| \le C (1 + |w|)^{-1}$ for all $w \in \mathbb{R}$. -/
theorem exists_oscillatoryPhaseIntegral_quadratic_decay :
    let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    ∃ (a : EuclideanSpace ℝ (Fin 2) → ℂ) (C : ℝ),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      0 < ∫ y, (a y).re ∧ 0 < C ∧
      ∀ w : ℝ, ‖oscillatoryPhaseIntegral ϕ a w‖ ≤ C * (1 + |w|)⁻¹ := by
  intro ϕ
  let E := EuclideanSpace ℝ (Fin 2)
  have hdim : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  obtain ⟨_, a, ha_smooth, ha_cpt, _, _, _, ha_pos, _, _⟩ :=
    exists_wkbFourierTransform_sharpness (0 : E)
  obtain ⟨R₀, hR₀⟩ := ha_cpt.isCompact.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max 1 R₀; have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left 1 R₀)
  have ha_supp : tsupport a ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_right 1 R₀))
  obtain ⟨M_a, hMa0, ha_jet0⟩ := ha_cpt.exists_bound_iteratedFDeriv_of_contDiff
    (n := (2 : ℕ)) (ha_smooth.of_le (by simp))
  have hϕ_smooth : ContDiff ℝ ∞ ϕ := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  obtain ⟨B₀, hB₀0, hϕB0⟩ := ((hϕ_smooth.of_le (by simp)).contDiffOn (n := (3 : ℕ))
    (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (isCompact_closedBall (0 : E) (R + 1)) (subset_univ _)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound
    (E := E) (by omega) (B := B₀ + 1) (c₁ := 1) (R := R) (A := M_a + 1)
    (by positivity) one_pos hR_pos (by positivity)
  have hgrad_ϕ : ∀ y : E, ∇ ϕ y = y := fun y ↦ by
    simpa [ϕ] using TauCeti.gradient_mul_norm_sq_add (E := E) 1 0 y
  refine ⟨a, C, ha_smooth, ha_cpt, ha_pos, hC_pos, fun w ↦ ?_⟩
  have hbd := hC (U := ball (0 : E) (R + 1)) isOpen_ball (closedBall_subset_ball (by linarith)) 0
    (hϕ_smooth.contDiffOn.of_le (by simp))
    (fun j _ hj2 y hy ↦ (hϕB0 j (by omega) y (ball_subset_closedBall hy)).trans (by linarith))
    (fun y _ ↦ by simp [hgrad_ϕ y]) (ha_smooth.of_le (by simp)) ha_supp
    (fun j hj y ↦ (ha_jet0 j (by omega) y).trans (by linarith)) w
  rw [hdim] at hbd; norm_num at hbd; rwa [Real.rpow_neg_one] at hbd

/-- **Negative zero-phase witness (sharpness of Hessian nondegeneracy)**: on any finite-dimensional
real inner product space $E$, for the degenerate zero phase $\phi = 0$, there exists a smooth
compactly supported nonnegative amplitude $a \in C_c^\infty(E, \mathbb{C})$ such that
$\|I(0, a, w)\| = \int_E \mathrm{Re}\,a(y)\,dy > 0$ is constant in $w$, so $I(0, a, w)$ does not
decay to $0$ as $w \to +\infty$. -/
theorem exists_oscillatoryPhaseIntegral_zero_phase_no_decay {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ a : E → ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      0 < ∫ y, (a y).re ∧
      (∀ w : ℝ, ‖oscillatoryPhaseIntegral (0 : E → ℝ) a w‖ = ∫ y, (a y).re) ∧
      ¬ Tendsto (oscillatoryPhaseIntegral (0 : E → ℝ) a) atTop (nhds 0) := by
  obtain ⟨_, a, ha_smooth, ha_cpt, _, _, _, ha_pos, ha_norm, ha_not_tendsto⟩ :=
    exists_wkbFourierTransform_sharpness (0 : E)
  have heq : oscillatoryPhaseIntegral (0 : E → ℝ) a =
      fun w ↦ wkbFourierTransform (fun y : E ↦ ⟪y, (0 : E)⟫_ℝ) a w 0 := by
    ext w; rw [wkbFourierTransform_def]; congr 1; ext y; simp
  exact ⟨a, ha_smooth, ha_cpt, ha_pos, fun w ↦ congrFun heq w ▸ ha_norm w, heq ▸ ha_not_tendsto⟩

end Witnesses

end Microlocal
