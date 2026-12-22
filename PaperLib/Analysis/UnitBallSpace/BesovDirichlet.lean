module

public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import PaperLib.Analysis.UnitBallSpace.Parseval
public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Weighted Bergman and Besov--Dirichlet Hilbert Spaces on the Unit Ball

Constructs the weighted Bergman Hilbert space
$L^2_a(\mathbb{B}_n, (1 - \|z\|^2)^s\,\mathrm{d}v(z))$ (`PaperLib.Complex.WeightedBallBergmanSpace`)
and the higher-order Besov--Dirichlet Hilbert space $\mathcal{H}_{m,s}(\mathbb{B}_n)$
(`PaperLib.Complex.BesovDirichletSpace`) equipped with the norm
$$\|h\|_{m,s}^2 = |h(0)|^2 + \int_{\mathbb{B}_n} |(R^m h)(z)|^2\,(1 - \|z\|^2)^s\,\mathrm{d}v(z)$$
for $m \in \mathbb{N}$ and $s > -1$ on the open Euclidean unit ball `Complex.unitBall n`.
Establishes completeness, canonical holomorphic representatives, exact Taylor-series Parseval
identities, continuous embedding $\mathcal{H}_{m,s}(\mathbb{B}_n) \hookrightarrow L^2_{a,s}$,
reproducing kernel Hilbert space (`RKHS`) structures, and multiplier properties for monomials and
coordinate projections on `unitBall n`.

## Main declarations

* `PaperLib.Complex.weightedBallMeasure_pos_of_isOpen`,
  `PaperLib.Complex.eqOn_unitBall_of_ae_eq_weightedBallMeasure`: positivity of
  `Complex.weightedBallMeasure` on nonempty open subsets of `Complex.unitBall n` and identity
  principle from a.e. equality.
* `PaperLib.Complex.weightedBallBergmanSubmodule`, `PaperLib.Complex.WeightedBallBergmanSpace`,
  `PaperLib.Complex.mem_weightedBallBergmanSubmodule_iff`,
  `PaperLib.Complex.isClosed_weightedBallBergmanSubmodule`: weighted Bergman submodule and
  closedness in `L²(weightedBallMeasure n s)` for `-1 < s`.
* `PaperLib.Complex.WeightedBallBergmanSpace`: `representative`, `differentiableOn_representative`,
  `coeFn_ae_eq_representative`, `memLp_representative`, `eqOn_representative`, `ext`, `of`,
  `coeFn_of`, `norm_of`, `representative_of`, `inner_eq`, `norm_sq_eq`, `norm_sq_eq_tsum`,
  `inner_eq_tsum`, `norm_eval_le`, `evalCLM`, `evalCLM_apply`, `instRKHS`, `coe_apply`.
* `PaperLib.Complex.ballTaylorCoeff_iterate_radialDeriv`,
  `PaperLib.Complex.eqOn_unitBall_of_eq_zero_and_radialDeriv_ae`: radial-derivative Taylor
  multiplier rule and uniqueness on `Complex.unitBall n` from `h 0` and `radialDeriv^[m] h` a.e.
* `PaperLib.Complex.besovDirichletSubmodule`, `PaperLib.Complex.BesovDirichletSpace`,
  `PaperLib.Complex.mem_besovDirichletSubmodule_iff`,
  `PaperLib.Complex.isClosed_besovDirichletSubmodule`: Besov--Dirichlet submodule in
  `WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))` and completeness for `-1 < s`.
* `PaperLib.Complex.BesovDirichletSpace`: `representative`, `differentiableOn_representative`,
  `representative_at_zero`, `ae_eq_radialDeriv_representative`, `memLp_radialDeriv_representative`,
  `eqOn_representative`, `ext`, `of`, `of_fst`, `coeFn_of_snd`, `toRadialDerivBergman`,
  `norm_sq_eq`, `inner_eq`, `norm_zero_le`, `norm_radialDeriv_le`,
  `norm_le_abs_zero_add_norm_radialDeriv`, `norm_sq_eq_tsum`, `memLp_representative`, `toBergman`,
  `norm_toBergman_le`, `toBergman_injective`, `evalCLM`, `evalCLM_apply`, `norm_eval_le`,
  `instRKHS`, `coe_apply`, `constOne`, `norm_constOne_sq`, `monomial`,
  `memLp_iterate_radialDeriv_le`, `isMultiplier_monomial`, `isMultiplier_coord`,
  `exists_nonconst_multiplier`.

## References

* K. Zhu, *Spaces of Holomorphic Functions in the Unit Ball*, Graduate Texts in Mathematics 226,
  Springer, 2005.
* N. Arcozzi, R. Rochberg, and E. Sawyer, *Carleson measures for the Drury–Arveson Hardy space and
  other Besov–Sobolev spaces on complex balls*, Adv. Math. 218 (2008), 1107–1180.
* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace PaperLib.Complex

/-! ### Measure Positivity and Identity Principle on the Unit Ball -/

section MeasurePositivity

/-- Any nonempty open subset `U ⊆ unitBall n` has strictly positive `weightedBallMeasure n s`
measure. -/
public theorem weightedBallMeasure_pos_of_isOpen {n : ℕ} (s : ℝ)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUsub : U ⊆ unitBall n) :
    0 < weightedBallMeasure n s U := by
  let w : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ s)
  have hw_meas : Measurable w :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const s).ennreal_ofReal
  have hUsub_ball : U ⊆ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by rwa [← unitBall_def]
  have hvol_lt : volume (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ≠ ⊤ := by
    rw [volume_euclideanComplex_ball_eq]; exact ENNReal.ofReal_ne_top
  rw [weightedBallMeasure_def, withDensity_apply _ hUo.measurableSet, normalizedBallVolume_def,
    setLIntegral_smul_measure]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol_lt) (ne_of_gt ?_)
  rw [Measure.restrict_restrict hUo.measurableSet, inter_eq_left.mpr hUsub_ball,
    setLIntegral_pos_iff hw_meas]
  have hsupp : Function.support w ∩ U = U := by
    refine inter_eq_right.mpr fun z hz ↦ ?_
    have hz_ball : ‖z‖ < 1 := mem_unitBall_iff.mp (hUsub hz)
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h1z s)).ne'
  rw [hsupp]
  exact hUo.measure_pos volume hUne

/-- Two functions continuous on `unitBall n` that agree almost everywhere with respect to
`weightedBallMeasure n s` agree everywhere on `unitBall n`. -/
public theorem eqOn_unitBall_of_ae_eq_weightedBallMeasure {n : ℕ} {s : ℝ}
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContinuousOn f (unitBall n))
    (hg : ContinuousOn g (unitBall n)) (hfg : f =ᵐ[weightedBallMeasure n s] g) :
    EqOn f g (unitBall n) := by
  let U : Set (EuclideanSpace ℂ (Fin n)) := unitBall n ∩ {z | f z ≠ g z}
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun a ha ↦ inter_mem ((isOpen_unitBall n).mem_nhds ha.1) ?_
    exact (hf.continuousAt ((isOpen_unitBall n).mem_nhds ha.1)).prodMk_nhds
      (hg.continuousAt ((isOpen_unitBall n).mem_nhds ha.1))
      (isClosed_diagonal.isOpen_compl.mem_nhds (ha.2 : (f a, g a) ∈ (Set.diagonal ℂ)ᶜ))
  by_contra hne
  simp only [Set.EqOn, not_forall] at hne
  obtain ⟨z, hz, hne'⟩ := hne
  exact (weightedBallMeasure_pos_of_isOpen s hUo ⟨z, hz, hne'⟩ inter_subset_left).ne'
    (measure_mono_null inter_subset_right hfg)

end MeasurePositivity

/-! ### The Weighted Bergman Space on the Unit Ball -/

section WeightedBergman

/-- The submodule of `Lp ℂ 2 (weightedBallMeasure n s)` consisting of classes admitting a
holomorphic representative on `unitBall n`. -/
public noncomputable def weightedBallBergmanSubmodule (n : ℕ) (s : ℝ) :
    Submodule ℂ (Lp ℂ 2 (weightedBallMeasure n s)) where
  carrier :=
    {u | ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ f (unitBall n) ∧ u =ᵐ[weightedBallMeasure n s] f}
  zero_mem' := ⟨0, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 (weightedBallMeasure n s)⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- The weighted Bergman Hilbert space $L^2_a(\mathbb{B}_n, (1 - \|z\|^2)^s\,\mathrm{d}v(z))$. -/
public noncomputable abbrev WeightedBallBergmanSpace (n : ℕ) (s : ℝ) :=
  weightedBallBergmanSubmodule n s

/-- Membership characterization for `PaperLib.Complex.weightedBallBergmanSubmodule`. -/
@[grind =]
public theorem mem_weightedBallBergmanSubmodule_iff {n : ℕ} {s : ℝ}
    {u : Lp ℂ 2 (weightedBallMeasure n s)} :
    u ∈ weightedBallBergmanSubmodule n s ↔
      ∃ f : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ f (unitBall n) ∧ u =ᵐ[weightedBallMeasure n s] f :=
  Iff.rfl

namespace WeightedBallBergmanSpace

variable {n : ℕ} {s : ℝ}

/-- A holomorphic representative on `unitBall n` for a weighted Bergman class. Its values on
`unitBall n` are uniquely determined. -/
public noncomputable def representative (u : WeightedBallBergmanSpace n s) :
    EuclideanSpace ℂ (Fin n) → ℂ :=
  Exists.choose (mem_weightedBallBergmanSubmodule_iff.mp (SetLike.coe_mem u))

/-- The chosen representative of a weighted Bergman class is holomorphic on `unitBall n`. -/
public theorem differentiableOn_representative (u : WeightedBallBergmanSpace n s) :
    DifferentiableOn ℂ (representative u) (unitBall n) :=
  (Exists.choose_spec (mem_weightedBallBergmanSubmodule_iff.mp (SetLike.coe_mem u))).1

/-- The chosen representative represents the underlying `L²` class almost everywhere. -/
public theorem coeFn_ae_eq_representative (u : WeightedBallBergmanSpace n s) :
    (u : Lp ℂ 2 (weightedBallMeasure n s)) =ᵐ[weightedBallMeasure n s] representative u :=
  (Exists.choose_spec (mem_weightedBallBergmanSubmodule_iff.mp (SetLike.coe_mem u))).2

/-- The chosen representative of a weighted Bergman class belongs to
`L²(weightedBallMeasure n s)`. -/
public theorem memLp_representative (u : WeightedBallBergmanSpace n s) :
    MemLp (representative u) 2 (weightedBallMeasure n s) :=
  (Lp.memLp (u : Lp ℂ 2 (weightedBallMeasure n s))).ae_eq (coeFn_ae_eq_representative u)

/-- Any holomorphic function on `unitBall n` agreeing a.e. with a weighted Bergman class agrees
everywhere on `unitBall n` with `representative u`. -/
public theorem eqOn_representative {u : WeightedBallBergmanSpace n s}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (hu : (u : Lp ℂ 2 (weightedBallMeasure n s)) =ᵐ[weightedBallMeasure n s] f) :
    EqOn (representative u) f (unitBall n) :=
  eqOn_unitBall_of_ae_eq_weightedBallMeasure (differentiableOn_representative u).continuousOn
    hf.continuousOn ((coeFn_ae_eq_representative u).symm.trans hu)

/-- Weighted Bergman classes are determined by the values of their holomorphic representatives on
`unitBall n`. -/
@[ext]
public theorem ext {u v : WeightedBallBergmanSpace n s}
    (h : ∀ z ∈ unitBall n, representative u z = representative v z) : u = v := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_ae_eq_representative u, coeFn_ae_eq_representative v,
    ae_mem_ball_weightedBallMeasure n s] with z h1 h2 hz
  rw [h1, h2, h z (by rwa [unitBall_def])]

/-- Construct a `WeightedBallBergmanSpace n s` element from a holomorphic square-integrable
function on `unitBall n`. -/
public noncomputable def of (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall n)) (hm : MemLp f 2 (weightedBallMeasure n s)) :
    WeightedBallBergmanSpace n s :=
  ⟨hm.toLp f, ⟨f, hf, hm.coeFn_toLp⟩⟩

/-- The `Lp` representative of `WeightedBallBergmanSpace.of f hf hm` agrees a.e. with `f`. -/
public theorem coeFn_of (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall n)) (hm : MemLp f 2 (weightedBallMeasure n s)) :
    (of f hf hm : Lp ℂ 2 (weightedBallMeasure n s)) =ᵐ[weightedBallMeasure n s] f :=
  hm.coeFn_toLp

/-- The norm of `WeightedBallBergmanSpace.of f hf hm` equals the `L²` norm of `f`. -/
public theorem norm_of (f : EuclideanSpace ℂ (Fin n) → ℂ) (hf : DifferentiableOn ℂ f (unitBall n))
    (hm : MemLp f 2 (weightedBallMeasure n s)) :
    ‖of f hf hm‖ = (eLpNorm f 2 (weightedBallMeasure n s)).toReal :=
  Lp.norm_toLp f hm

@[simp]
public theorem representative_of (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (hf : DifferentiableOn ℂ f (unitBall n)) (hm : MemLp f 2 (weightedBallMeasure n s))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (of f hf hm) z = f z :=
  eqOn_representative hf (coeFn_of f hf hm) hz

@[simp]
public theorem representative_zero {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (0 : WeightedBallBergmanSpace n s) z = 0 :=
  eqOn_representative (differentiableOn_const 0) (Lp.coeFn_zero ℂ 2 (weightedBallMeasure n s)) hz

@[simp]
public theorem representative_add (u v : WeightedBallBergmanSpace n s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (u + v) z = representative u z + representative v z :=
  eqOn_representative ((differentiableOn_representative u).add (differentiableOn_representative v))
    ((Lp.coeFn_add (u : Lp ℂ 2 (weightedBallMeasure n s)) v).trans
      ((coeFn_ae_eq_representative u).add (coeFn_ae_eq_representative v))) hz

@[simp]
public theorem representative_sub (u v : WeightedBallBergmanSpace n s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (u - v) z = representative u z - representative v z :=
  eqOn_representative ((differentiableOn_representative u).sub (differentiableOn_representative v))
    ((Lp.coeFn_sub (u : Lp ℂ 2 (weightedBallMeasure n s)) v).trans
      ((coeFn_ae_eq_representative u).sub (coeFn_ae_eq_representative v))) hz

@[simp]
public theorem representative_neg (u : WeightedBallBergmanSpace n s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (-u) z = -representative u z :=
  eqOn_representative (differentiableOn_representative u).neg
    ((Lp.coeFn_neg (u : Lp ℂ 2 (weightedBallMeasure n s))).trans
      (coeFn_ae_eq_representative u).neg) hz

@[simp]
public theorem representative_smul (c : ℂ) (u : WeightedBallBergmanSpace n s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (c • u) z = c * representative u z :=
  eqOn_representative ((differentiableOn_representative u).const_smul c)
    ((Lp.coeFn_smul c (u : Lp ℂ 2 (weightedBallMeasure n s))).trans
      ((coeFn_ae_eq_representative u).const_smul c)) hz

/-- Integral formula for the inner product in `WeightedBallBergmanSpace n s`. -/
public theorem inner_eq (u v : WeightedBallBergmanSpace n s) :
    ⟪u, v⟫_ℂ =
      ∫ z, (starRingEnd ℂ) (representative u z) * representative v z ∂weightedBallMeasure n s := by
  change ⟪(u : Lp ℂ 2 (weightedBallMeasure n s)), (v : Lp ℂ 2 (weightedBallMeasure n s))⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ae_eq_representative u, coeFn_ae_eq_representative v] with z hu hv
  rw [hu, hv, RCLike.inner_apply, mul_comm]

/-- Integral formula for the squared norm in `WeightedBallBergmanSpace n s`. -/
public theorem norm_sq_eq (u : WeightedBallBergmanSpace n s) :
    ‖u‖ ^ 2 = ∫ z, ‖representative u z‖ ^ 2 ∂weightedBallMeasure n s := by
  refine _root_.Complex.ofReal_injective ?_
  have hsq : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
    rw [_root_.Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
  rw [hsq, inner_eq u u, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [_root_.Complex.conj_mul', _root_.Complex.ofReal_pow]

/-- Exact Taylor-series Parseval identity for the squared norm in `WeightedBallBergmanSpace n s`. -/
public theorem norm_sq_eq_tsum (hs : -1 < s) (u : WeightedBallBergmanSpace n s) :
    ‖u‖ ^ 2 =
      ∑' α : Fin n → ℕ, ‖ballTaylorCoeff (representative u) α‖ ^ 2 * monomialWeight n s α := by
  rw [norm_sq_eq]
  have hd : DifferentiableOn ℂ (representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative u
  exact integral_norm_sq_weightedBallMeasure_eq_tsum hs hd (memLp_representative u)

/-- Exact Taylor-series Parseval identity for the inner product in
`WeightedBallBergmanSpace n s`. -/
public theorem inner_eq_tsum (hs : -1 < s) (u v : WeightedBallBergmanSpace n s) :
    ⟪u, v⟫_ℂ =
      ∑' α : Fin n → ℕ,
        (starRingEnd ℂ) (ballTaylorCoeff (representative u) α) *
          ballTaylorCoeff (representative v) α * (monomialWeight n s α : ℂ) := by
  rw [inner_eq]
  have hdu : DifferentiableOn ℂ (representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative u
  have hdv : DifferentiableOn ℂ (representative v) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative v
  exact integral_conj_mul_weightedBallMeasure_eq_tsum hs hdu hdv (memLp_representative u)
    (memLp_representative v)

private lemma summable_norm_ballTaylorCoeff_sq_mul (hs : -1 < s)
    (u : WeightedBallBergmanSpace n s) :
    Summable (fun α : Fin n → ℕ ↦
      ‖ballTaylorCoeff (representative u) α‖ ^ 2 * monomialWeight n s α) := by
  have hd : DifferentiableOn ℂ (representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative u
  exact (memLp_weightedBallMeasure_iff_summable hs hd).mp (memLp_representative u)

private lemma ballTaylorCoeff_sub_representative (u v : WeightedBallBergmanSpace n s)
    (α : Fin n → ℕ) :
    ballTaylorCoeff (representative (u - v)) α =
      ballTaylorCoeff (representative u) α - ballTaylorCoeff (representative v) α := by
  have hcongr : EqOn (representative (u - v)) (representative u - representative v) (ball 0 1) :=
    fun z hz ↦ by rw [← unitBall_def] at hz; simpa using representative_sub u v hz
  have hdu : DifferentiableOn ℂ (representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative u
  have hdv : DifferentiableOn ℂ (representative v) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative v
  rw [ballTaylorCoeff_congr hcongr α, ballTaylorCoeff_sub hdu hdv α]

private lemma dist_ballTaylorCoeff_lt_of_norm_sub_lt (hs : -1 < s)
    (u v : WeightedBallBergmanSpace n s) (α : Fin n → ℕ) {ε : ℝ} (hε : 0 < ε)
    (huv : ‖u - v‖ < ε * Real.sqrt (monomialWeight n s α)) :
    dist (ballTaylorCoeff (representative u) α) (ballTaylorCoeff (representative v) α) < ε := by
  have hw_pos : 0 < monomialWeight n s α := monomialWeight_pos hs α
  have hsum := summable_norm_ballTaylorCoeff_sq_mul hs (u - v)
  have hle :
      ‖ballTaylorCoeff (representative u) α - ballTaylorCoeff (representative v) α‖ ^ 2 *
        monomialWeight n s α ≤ ‖u - v‖ ^ 2 := by
    rw [← ballTaylorCoeff_sub_representative u v α, norm_sq_eq_tsum hs (u - v)]
    exact hsum.le_tsum α fun β _ ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs β).le
  have huv_sq : ‖u - v‖ ^ 2 < (ε * Real.sqrt (monomialWeight n s α)) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (mul_pos hε (Real.sqrt_pos.mpr hw_pos)).le).mpr huv
  rw [mul_pow, Real.sq_sqrt hw_pos.le] at huv_sq
  have hsq :
      ‖ballTaylorCoeff (representative u) α - ballTaylorCoeff (representative v) α‖ ^ 2 <
        ε ^ 2 := by nlinarith
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

end WeightedBallBergmanSpace

private lemma ballTaylorCoeff_representative_tendsto {n : ℕ} {s : ℝ} (hs : -1 < s)
    {u : ℕ → WeightedBallBergmanSpace n s} {v : Lp ℂ 2 (weightedBallMeasure n s)}
    (hlim : Tendsto (fun k ↦ (u k : Lp ℂ 2 (weightedBallMeasure n s))) atTop (𝓝 v))
    (α : Fin n → ℕ) :
    ∃ c : ℂ, Tendsto (fun k ↦ ballTaylorCoeff (WeightedBallBergmanSpace.representative (u k)) α)
      atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  have hsw : 0 < Real.sqrt (monomialWeight n s α) := Real.sqrt_pos.mpr (monomialWeight_pos hs α)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * Real.sqrt (monomialWeight n s α))
    (mul_pos hε hsw)
  refine ⟨N, fun j hj k hk ↦ WeightedBallBergmanSpace.dist_ballTaylorCoeff_lt_of_norm_sub_lt hs
    (u j) (u k) α hε ?_⟩
  change ‖(u j : Lp ℂ 2 (weightedBallMeasure n s)) - (u k : Lp ℂ 2 (weightedBallMeasure n s))‖ < _
  rw [← dist_eq_norm]
  exact hN j hj k hk

/-- For `-1 < s`, `PaperLib.Complex.weightedBallBergmanSubmodule n s` is closed in
`Lp ℂ 2 (weightedBallMeasure n s)`. -/
public theorem isClosed_weightedBallBergmanSubmodule {n : ℕ} {s : ℝ} (hs : -1 < s) :
    IsClosed (weightedBallBergmanSubmodule n s : Set (Lp ℂ 2 (weightedBallMeasure n s))) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  let u_sub : ℕ → WeightedBallBergmanSpace n s := fun k ↦ ⟨u k, hu k⟩
  choose c hc using fun α ↦ ballTaylorCoeff_representative_tendsto hs (u := u_sub) hlim α
  have hsum_le : ∀ F : Finset (Fin n → ℕ),
      ∑ α ∈ F, ‖c α‖ ^ 2 * monomialWeight n s α ≤ ‖v‖ ^ 2 := fun F ↦ by
    have hF_lim : Tendsto (fun k ↦ ∑ α ∈ F,
          ‖ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub k)) α‖ ^ 2 *
            monomialWeight n s α)
        atTop (𝓝 (∑ α ∈ F, ‖c α‖ ^ 2 * monomialWeight n s α)) :=
      tendsto_finsetSum F fun α _ ↦ (((hc α).norm.pow 2).mul_const (monomialWeight n s α))
    refine le_of_tendsto_of_tendsto' hF_lim (((continuous_norm.pow 2).tendsto v).comp hlim)
      fun k ↦ ?_
    change _ ≤ ‖u_sub k‖ ^ 2
    rw [WeightedBallBergmanSpace.norm_sq_eq_tsum hs (u_sub k)]
    exact (WeightedBallBergmanSpace.summable_norm_ballTaylorCoeff_sq_mul hs (u_sub k)).sum_le_tsum
      F fun α _ ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
  have hc_sum : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * monomialWeight n s α) :=
    summable_of_sum_le (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le) hsum_le
  let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∑' α : Fin n → ℕ, c α * ∏ j, z j ^ α j
  obtain ⟨hd_ball, _, hcoeff_eq, hm⟩ :=
    differentiableOn_tsum_of_summable_mul_monomialWeight hs hc_sum
  have hd : DifferentiableOn ℂ h (unitBall n) := by rw [unitBall_def]; exact hd_ball
  let w := WeightedBallBergmanSpace.of h hd hm
  have hw_eq : (w : Lp ℂ 2 (weightedBallMeasure n s)) = v := by
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)
    have hdiff_le : ∀ F : Finset (Fin n → ℕ),
        ∑ α ∈ F, ‖c α - ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub N)) α‖ ^ 2 *
            monomialWeight n s α ≤ (ε / 2) ^ 2 := fun F ↦ by
      have hF_lim : Tendsto (fun k ↦ ∑ α ∈ F,
            ‖ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub k)) α -
              ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub N)) α‖ ^ 2 *
              monomialWeight n s α)
          atTop (𝓝 (∑ α ∈ F,
            ‖c α - ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub N)) α‖ ^ 2 *
              monomialWeight n s α)) :=
        tendsto_finsetSum F fun α _ ↦
          ((((hc α).sub tendsto_const_nhds).norm.pow 2).mul_const (monomialWeight n s α))
      refine le_of_tendsto hF_lim (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hsum_kn : ∑ α ∈ F,
            ‖ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub k)) α -
              ballTaylorCoeff (WeightedBallBergmanSpace.representative (u_sub N)) α‖ ^ 2 *
              monomialWeight n s α ≤ ‖u_sub k - u_sub N‖ ^ 2 := by
        simp_rw [← WeightedBallBergmanSpace.ballTaylorCoeff_sub_representative (u_sub k)
          (u_sub N) _]
        rw [WeightedBallBergmanSpace.norm_sq_eq_tsum hs (u_sub k - u_sub N)]
        exact (WeightedBallBergmanSpace.summable_norm_ballTaylorCoeff_sq_mul hs
          (u_sub k - u_sub N)).sum_le_tsum F
            fun α _ ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
      have hnorm_kn : ‖u_sub k - u_sub N‖ ≤ ε / 2 := by
        change ‖u k - u N‖ ≤ _
        rw [← dist_eq_norm]
        exact (dist_triangle_right (u k) (u N) v).trans_lt (add_lt_add (hN k hk) (hN N le_rfl))
          |>.trans_eq (by ring) |>.le
      exact hsum_kn.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_kn 2)
    have hcoeff_w : ∀ α : Fin n → ℕ,
        ballTaylorCoeff (WeightedBallBergmanSpace.representative w) α = c α := fun α ↦ by
      have hcongr : EqOn (WeightedBallBergmanSpace.representative w) h (ball 0 1) := fun z hz ↦
        WeightedBallBergmanSpace.representative_of h hd hm (by rwa [unitBall_def])
      rw [ballTaylorCoeff_congr hcongr α, hcoeff_eq α]
    have hw_sub : ‖w - u_sub N‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [WeightedBallBergmanSpace.norm_sq_eq_tsum hs (w - u_sub N)]
      simp_rw [WeightedBallBergmanSpace.ballTaylorCoeff_sub_representative w (u_sub N), hcoeff_w]
      exact Real.tsum_le_of_sum_le
        (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le) hdiff_le
    have hw_norm : ‖w - u_sub N‖ ≤ ε / 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hw_sub
    calc dist (w : Lp ℂ 2 (weightedBallMeasure n s)) v
        ≤ dist (w : Lp ℂ 2 (weightedBallMeasure n s)) (u N) + dist (u N) v := dist_triangle _ _ _
      _ = ‖w - u_sub N‖ + dist (u N) v := by rw [dist_eq_norm]; rfl
      _ ≤ ε / 2 + ε / 4 := add_le_add hw_norm (hN N le_rfl).le
      _ ≤ ε := by linarith
  rw [← hw_eq]; exact SetLike.coe_mem w

namespace WeightedBallBergmanSpace

variable {n : ℕ} {s : ℝ}

/-- Completeness of `PaperLib.Complex.WeightedBallBergmanSpace n s` when `Fact (-1 < s)`. -/
public instance instCompleteSpace [Fact (-1 < s)] : CompleteSpace (WeightedBallBergmanSpace n s) :=
  (isClosed_weightedBallBergmanSubmodule Fact.out).completeSpace_coe

/-- Point-evaluation estimate in `PaperLib.Complex.WeightedBallBergmanSpace n s`: for `-1 < s`
and `z ∈ unitBall n`, `‖representative u z‖ ≤ K(z, z)^(1/2) * ‖u‖`. -/
public theorem norm_eval_le (hs : -1 < s) (u : WeightedBallBergmanSpace n s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖representative u z‖ ≤
      (∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α) ^ (1 / 2 : ℝ) * ‖u‖ := by
  have hz_ball : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by rwa [← unitBall_def]
  have hdu : DifferentiableOn ℂ (representative u) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative u
  have hsum_u := summable_norm_ballTaylorCoeff_sq_mul hs u
  have hsum_k := summable_norm_monomial_sq_div_monomialWeight hs (mem_ball_zero_iff.mp hz_ball)
  have hnorm_sum : Summable (fun α : Fin n → ℕ ↦
      ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
      ((hsum_u.add hsum_k).div_const 2)
    have hw := monomialWeight_pos hs α
    have hsw := (Real.sqrt_pos.mpr hw).ne'
    have hsq : 0 ≤ (‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α) -
        ‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) ^ 2 := sq_nonneg _
    have hprod : (‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α)) *
        (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) =
          ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖ := by
      rw [norm_mul]; field_simp [hsw]
    have h1 : (‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α)) ^ 2 =
        ‖ballTaylorCoeff (representative u) α‖ ^ 2 * monomialWeight n s α := by
      rw [mul_pow, Real.sq_sqrt hw.le]
    have h2 : (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) ^ 2 =
        ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α := by
      rw [div_pow, Real.sq_sqrt hw.le]
    nlinarith
  have hcs_fin : ∀ F : Finset (Fin n → ℕ),
      (∑ α ∈ F, ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖) ^ 2 ≤
        (∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α) * ‖u‖ ^ 2 := fun F ↦ by
    have hrew : ∑ α ∈ F, ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖ =
        ∑ α ∈ F, (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) *
          (‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α)) :=
      Finset.sum_congr rfl fun α _ ↦ by
        have hsw := (Real.sqrt_pos.mpr (monomialWeight_pos hs α)).ne'
        rw [norm_mul, mul_comm]; field_simp [hsw]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun α ↦ ‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α))
      (fun α ↦ ‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α))
    have h1 : (∑ α ∈ F, (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) ^ 2) ≤
        ∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α := by
      simp_rw [div_pow, Real.sq_sqrt (monomialWeight_pos hs _).le]
      exact hsum_k.sum_le_tsum F fun α _ ↦ div_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
    have h2 : (∑ α ∈ F,
        (‖ballTaylorCoeff (representative u) α‖ * Real.sqrt (monomialWeight n s α)) ^ 2) ≤
        ‖u‖ ^ 2 := by
      simp_rw [mul_pow, Real.sq_sqrt (monomialWeight_pos hs _).le, norm_sq_eq_tsum hs u]
      exact hsum_u.sum_le_tsum F fun α _ ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
    exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (monomialWeight_pos hs _).le))
  have htsum_sq :
      (∑' α : Fin n → ℕ, ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖) ^ 2 ≤
        (∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α) * ‖u‖ ^ 2 :=
    le_of_tendsto ((hnorm_sum.hasSum).pow 2) (Eventually.of_forall hcs_fin)
  have hnorm_le_tsum : ‖representative u z‖ ≤
      ∑' α : Fin n → ℕ, ‖ballTaylorCoeff (representative u) α * ∏ j, z j ^ α j‖ := by
    rw [(hasSum_ballTaylorCoeff hdu hz_ball).tsum_eq.symm]
    exact norm_tsum_le_tsum_norm hnorm_sum
  have hsqrt := (Real.sqrt_le_sqrt htsum_sq).trans_eq'
    (Real.sqrt_sq (tsum_nonneg fun _ ↦ norm_nonneg _))
  rw [Real.sqrt_mul (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (monomialWeight_pos hs _).le),
    Real.sqrt_sq (norm_nonneg u), Real.sqrt_eq_rpow] at hsqrt
  exact hnorm_le_tsum.trans hsqrt

/-- Bounded linear point-evaluation functional `u ↦ representative u z.1` on
`PaperLib.Complex.WeightedBallBergmanSpace n s` for `-1 < s`. -/
public noncomputable def evalCLM (hs : -1 < s) (z : unitBall n) :
    WeightedBallBergmanSpace n s →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ representative u z.val
      map_add' := fun u v ↦ representative_add u v z.property
      map_smul' := fun c u ↦ by simp [representative_smul c u z.property] }
    ((∑' α : Fin n → ℕ, ‖∏ j, z.val j ^ α j‖ ^ 2 / monomialWeight n s α) ^ (1 / 2 : ℝ))
    (fun u ↦ norm_eval_le hs u z.property)

/-- Evaluation formula for `WeightedBallBergmanSpace.evalCLM`. -/
@[simp, grind =]
public theorem evalCLM_apply (hs : -1 < s) (z : unitBall n) (u : WeightedBallBergmanSpace n s) :
    evalCLM hs z u = representative u z.val := by
  rw [evalCLM]; rfl

/-- Scalar reproducing kernel Hilbert space (`RKHS`) structure on
`PaperLib.Complex.WeightedBallBergmanSpace n s` over `unitBall n`. -/
public noncomputable instance instRKHS [Fact (-1 < s)] :
    RKHS ℂ (WeightedBallBergmanSpace n s) (unitBall n) ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : unitBall n ↦ evalCLM Fact.out z
  coeCLM_injective := fun u v h ↦ ext fun z hz ↦ by
    have hz' := congr_fun h ⟨z, hz⟩
    simpa [evalCLM_apply] using hz'

/-- Function evaluation on `unitBall n` for `PaperLib.Complex.WeightedBallBergmanSpace n s`
equals evaluating `representative`. -/
@[simp, grind =]
public theorem coe_apply [Fact (-1 < s)] (u : WeightedBallBergmanSpace n s) (z : unitBall n) :
    u z = representative u z.val := by
  change (RKHS.coeCLM ℂ u) z = _
  rw [show (RKHS.coeCLM ℂ (H := WeightedBallBergmanSpace n s) u) z = evalCLM Fact.out z u from rfl,
    evalCLM_apply]

end WeightedBallBergmanSpace

end WeightedBergman

/-! ### The Besov--Dirichlet Hilbert Space on the Unit Ball -/

section BesovDirichlet

private lemma iterate_radialDeriv_zero_fun {n : ℕ} (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (radialDeriv^[m] (0 : EuclideanSpace ℂ (Fin n) → ℂ)) z = 0 := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',
      show radialDeriv^[m] (0 : EuclideanSpace ℂ (Fin n) → ℂ) = 0 from funext ih,
      radialDeriv_zero_fun]

/-- Multivariate Taylor coefficient multiplier law for `radialDeriv^[m]` in terms of
`Complex.ballTaylorCoeff`. -/
public theorem ballTaylorCoeff_iterate_radialDeriv {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (unitBall n)) (m : ℕ) (α : Fin n → ℕ) :
    ballTaylorCoeff (radialDeriv^[m] f) α =
      ((∑ j, α j : ℕ) : ℂ) ^ m * ballTaylorCoeff f α := by
  simpa only [ballTaylorCoeff_def] using holomorphicTaylorCoeff_iterate_radialDeriv hf m α

/-- **Besov--Dirichlet uniqueness principle on `unitBall n`.** Two holomorphic functions on
`unitBall n` that agree at `0` and have a.e. equal `m`-th radial derivatives with respect to
`weightedBallMeasure n s` agree everywhere on `unitBall n`. -/
public theorem eqOn_unitBall_of_eq_zero_and_radialDeriv_ae {n m : ℕ} (s : ℝ)
    {h₁ h₂ : EuclideanSpace ℂ (Fin n) → ℂ} (hd₁ : DifferentiableOn ℂ h₁ (unitBall n))
    (hd₂ : DifferentiableOn ℂ h₂ (unitBall n)) (h₀ : h₁ 0 = h₂ 0)
    (hR : radialDeriv^[m] h₁ =ᵐ[weightedBallMeasure n s] radialDeriv^[m] h₂) :
    EqOn h₁ h₂ (unitBall n) := by
  have hR_eq : EqOn (radialDeriv^[m] h₁) (radialDeriv^[m] h₂) (unitBall n) :=
    eqOn_unitBall_of_ae_eq_weightedBallMeasure
      (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hd₁ m).continuousOn
      (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hd₂ m).continuousOn hR
  let g : EuclideanSpace ℂ (Fin n) → ℂ := h₁ - h₂
  have hdg : DifferentiableOn ℂ g (unitBall n) := hd₁.sub hd₂
  have hdg_ball : DifferentiableOn ℂ g (ball 0 1) := by rw [← unitBall_def]; exact hdg
  have hgR : EqOn (radialDeriv^[m] g) 0 (ball 0 1) := fun z hz ↦ by
    rw [← unitBall_def] at hz
    change (radialDeriv^[m] (fun x ↦ h₁ x - h₂ x)) z = 0
    rw [iterate_radialDeriv_sub (isOpen_unitBall n) hd₁ hd₂ m hz, hR_eq hz, sub_self]
  have hcoeff : ∀ α : Fin n → ℕ, ballTaylorCoeff g α = 0 := fun α ↦ by
    by_cases hα : α = 0
    · subst hα; simp [ballTaylorCoeff_zero_index, g, h₀]
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
      have hsum_pos : 0 < ∑ j, α j :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
      have hR_coeff : ballTaylorCoeff (radialDeriv^[m] g) α = 0 := by
        rw [ballTaylorCoeff_congr hgR α, ballTaylorCoeff_zero_fun]
      rw [ballTaylorCoeff_iterate_radialDeriv hdg m α] at hR_coeff
      exact (mul_eq_zero.mp hR_coeff).resolve_left
        (pow_ne_zero m (Nat.cast_ne_zero.mpr hsum_pos.ne'))
  intro z hz
  have hsum := hasSum_ballTaylorCoeff hdg_ball (by rwa [← unitBall_def])
  simp_rw [hcoeff, zero_mul] at hsum
  exact sub_eq_zero.mp (hsum.unique hasSum_zero)

/-- The Besov--Dirichlet submodule of `WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))`,
identifying each holomorphic function `h` on `unitBall n` with `(h 0, radialDeriv^[m] h)`. -/
public noncomputable def besovDirichletSubmodule (n m : ℕ) (s : ℝ) :
    Submodule ℂ (WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))) where
  carrier :=
    {u | ∃ h : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ h (unitBall n) ∧
        h 0 = u.fst ∧ u.snd =ᵐ[weightedBallMeasure n s] radialDeriv^[m] h}
  zero_mem' := ⟨0, differentiableOn_const 0, rfl, by
    filter_upwards [Lp.coeFn_zero ℂ 2 (weightedBallMeasure n s)] with z hz
    change ((0 : Lp ℂ 2 (weightedBallMeasure n s)) : EuclideanSpace ℂ (Fin n) → ℂ) z = _
    rw [hz, Pi.zero_apply, iterate_radialDeriv_zero_fun]⟩
  add_mem' := by
    rintro u v ⟨h₁, hd₁, h0₁, hae₁⟩ ⟨h₂, hd₂, h0₂, hae₂⟩
    refine ⟨h₁ + h₂, hd₁.add hd₂, by simp [h0₁, h0₂], ?_⟩
    filter_upwards [Lp.coeFn_add u.snd v.snd, hae₁, hae₂,
      ae_mem_ball_weightedBallMeasure n s] with z hadd h1 h2 hz
    rw [WithLp.add_snd, hadd, Pi.add_apply, h1, h2]
    exact (iterate_radialDeriv_add (isOpen_unitBall n) hd₁ hd₂ m (by rwa [unitBall_def])).symm
  smul_mem' := by
    rintro c u ⟨h, hd, h0, hae⟩
    refine ⟨c • h, hd.const_smul c, by simp [h0], ?_⟩
    filter_upwards [Lp.coeFn_smul c u.snd, hae] with z hsmul h1
    rw [WithLp.smul_snd, hsmul, Pi.smul_apply, h1]
    exact (iterate_radialDeriv_const_smul c h m z).symm

/-- The Besov--Dirichlet Hilbert space $\mathcal{H}_{m,s}(\mathbb{B}_n)$. -/
public noncomputable abbrev BesovDirichletSpace (n m : ℕ) (s : ℝ) :=
  besovDirichletSubmodule n m s

/-- Membership characterization for `PaperLib.Complex.besovDirichletSubmodule`. -/
@[grind =]
public theorem mem_besovDirichletSubmodule_iff {n m : ℕ} {s : ℝ}
    {u : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))} :
    u ∈ besovDirichletSubmodule n m s ↔
      ∃ h : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ h (unitBall n) ∧
          h 0 = u.fst ∧ u.snd =ᵐ[weightedBallMeasure n s] radialDeriv^[m] h :=
  Iff.rfl

namespace BesovDirichletSpace

variable {n m : ℕ} {s : ℝ}

/-- A holomorphic representative on `unitBall n` for a Besov--Dirichlet class. Its values on
`unitBall n` are uniquely determined. -/
public noncomputable def representative (h : BesovDirichletSpace n m s) :
    EuclideanSpace ℂ (Fin n) → ℂ :=
  Exists.choose (mem_besovDirichletSubmodule_iff.mp (SetLike.coe_mem h))

/-- The chosen representative of a Besov--Dirichlet class is holomorphic on `unitBall n`. -/
public theorem differentiableOn_representative (h : BesovDirichletSpace n m s) :
    DifferentiableOn ℂ (representative h) (unitBall n) :=
  (Exists.choose_spec (mem_besovDirichletSubmodule_iff.mp (SetLike.coe_mem h))).1

/-- Value of `representative h` at `0`: equals the scalar component of `h`. -/
public theorem representative_at_zero (h : BesovDirichletSpace n m s) :
    representative h 0 = (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).fst :=
  (Exists.choose_spec (mem_besovDirichletSubmodule_iff.mp (SetLike.coe_mem h))).2.1

/-- The `Lp` component of `h : BesovDirichletSpace n m s` agrees a.e. with
`radialDeriv^[m] (representative h)`. -/
public theorem ae_eq_radialDeriv_representative (h : BesovDirichletSpace n m s) :
    (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd =ᵐ[weightedBallMeasure n s]
      radialDeriv^[m] (representative h) :=
  (Exists.choose_spec (mem_besovDirichletSubmodule_iff.mp (SetLike.coe_mem h))).2.2

/-- The `m`-th radial derivative of `representative h` belongs to
`L²(weightedBallMeasure n s)`. -/
public theorem memLp_radialDeriv_representative (h : BesovDirichletSpace n m s) :
    MemLp (radialDeriv^[m] (representative h)) 2 (weightedBallMeasure n s) :=
  (Lp.memLp (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd).ae_eq
    (ae_eq_radialDeriv_representative h)

/-- Any holomorphic function `f` on `unitBall n` with `f 0 = h.fst` and
`h.snd =ᵐ radialDeriv^[m] f` agrees everywhere on `unitBall n` with `representative h`. -/
public theorem eqOn_representative {h : BesovDirichletSpace n m s}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (unitBall n))
    (hf0 : f 0 = (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).fst)
    (hfR : (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd =ᵐ[weightedBallMeasure n s]
      radialDeriv^[m] f) :
    EqOn (representative h) f (unitBall n) :=
  eqOn_unitBall_of_eq_zero_and_radialDeriv_ae s (differentiableOn_representative h) hf
    ((representative_at_zero h).trans hf0.symm)
    ((ae_eq_radialDeriv_representative h).symm.trans hfR)

/-- Besov--Dirichlet classes are determined by the values of their holomorphic representatives on
`unitBall n`. -/
@[ext]
public theorem ext {h₁ h₂ : BesovDirichletSpace n m s}
    (h : ∀ z ∈ unitBall n, representative h₁ z = representative h₂ z) : h₁ = h₂ := by
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · change (h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).fst =
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).fst
    rw [← representative_at_zero h₁, ← representative_at_zero h₂]
    exact h 0 (zero_mem_unitBall n)
  · change (h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd =
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd
    refine Lp.ext ?_
    have hR := iterate_radialDeriv_congr (isOpen_unitBall n) (fun z hz ↦ h z hz) m
    filter_upwards [ae_eq_radialDeriv_representative h₁, ae_eq_radialDeriv_representative h₂,
      ae_mem_ball_weightedBallMeasure n s] with z h1 h2 hz
    rw [h1, h2]
    exact hR (by rwa [unitBall_def])

/-- Construct a `BesovDirichletSpace n m s` element from a holomorphic function `h` on `unitBall n`
whose `m`-th radial derivative belongs to `L²(weightedBallMeasure n s)`. -/
public noncomputable def of (h : EuclideanSpace ℂ (Fin n) → ℂ)
    (hd : DifferentiableOn ℂ h (unitBall n))
    (hm : MemLp (radialDeriv^[m] h) 2 (weightedBallMeasure n s)) :
    BesovDirichletSpace n m s :=
  ⟨WithLp.toLp 2 (h 0, hm.toLp (radialDeriv^[m] h)), ⟨h, hd, rfl, hm.coeFn_toLp⟩⟩

/-- Scalar component of `BesovDirichletSpace.of`. -/
public theorem of_fst (h : EuclideanSpace ℂ (Fin n) → ℂ) (hd : DifferentiableOn ℂ h (unitBall n))
    (hm : MemLp (radialDeriv^[m] h) 2 (weightedBallMeasure n s)) :
    ((of h hd hm : BesovDirichletSpace n m s) :
      WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).fst = h 0 := by
  rw [of]; rfl

/-- `L²` radial-derivative component of `BesovDirichletSpace.of`. -/
public theorem coeFn_of_snd (h : EuclideanSpace ℂ (Fin n) → ℂ)
    (hd : DifferentiableOn ℂ h (unitBall n))
    (hm : MemLp (radialDeriv^[m] h) 2 (weightedBallMeasure n s)) :
    ((of h hd hm : BesovDirichletSpace n m s) :
      WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd =ᵐ[weightedBallMeasure n s]
      radialDeriv^[m] h := by
  rw [of]; exact hm.coeFn_toLp

@[simp]
public theorem representative_of (h : EuclideanSpace ℂ (Fin n) → ℂ)
    (hd : DifferentiableOn ℂ h (unitBall n))
    (hm : MemLp (radialDeriv^[m] h) 2 (weightedBallMeasure n s))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (of h hd hm) z = h z :=
  eqOn_representative hd (of_fst h hd hm).symm (coeFn_of_snd h hd hm) hz

@[simp]
public theorem representative_zero {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (0 : BesovDirichletSpace n m s) z = 0 :=
  eqOn_representative (differentiableOn_const 0) rfl (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (weightedBallMeasure n s)] with w hw
    change ((0 : Lp ℂ 2 (weightedBallMeasure n s)) : EuclideanSpace ℂ (Fin n) → ℂ) w = _
    rw [hw, Pi.zero_apply]
    exact (iterate_radialDeriv_zero_fun m w).symm) hz

@[simp]
public theorem representative_add (h₁ h₂ : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (h₁ + h₂) z = representative h₁ z + representative h₂ z := by
  refine eqOn_representative
    ((differentiableOn_representative h₁).add (differentiableOn_representative h₂))
    (by simp [representative_at_zero]) ?_ hz
  filter_upwards [Lp.coeFn_add (h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd,
    ae_eq_radialDeriv_representative h₁, ae_eq_radialDeriv_representative h₂,
    ae_mem_ball_weightedBallMeasure n s] with w hadd hw1 hw2 hw
  change ((h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd +
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd) w = _
  rw [hadd, Pi.add_apply, hw1, hw2]
  exact (iterate_radialDeriv_add (isOpen_unitBall n) (differentiableOn_representative h₁)
    (differentiableOn_representative h₂) m (by rwa [unitBall_def])).symm

@[simp]
public theorem representative_sub (h₁ h₂ : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (h₁ - h₂) z = representative h₁ z - representative h₂ z := by
  refine eqOn_representative
    ((differentiableOn_representative h₁).sub (differentiableOn_representative h₂))
    (by simp [representative_at_zero]) ?_ hz
  filter_upwards [Lp.coeFn_sub (h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd,
    ae_eq_radialDeriv_representative h₁, ae_eq_radialDeriv_representative h₂,
    ae_mem_ball_weightedBallMeasure n s] with w hsub hw1 hw2 hw
  change ((h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd -
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd) w = _
  rw [hsub, Pi.sub_apply, hw1, hw2]
  exact (iterate_radialDeriv_sub (isOpen_unitBall n) (differentiableOn_representative h₁)
    (differentiableOn_representative h₂) m (by rwa [unitBall_def])).symm

@[simp]
public theorem representative_neg (h : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (-h) z = -representative h z := by
  refine eqOn_representative (differentiableOn_representative h).neg
    (by simp [representative_at_zero]) ?_ hz
  filter_upwards [Lp.coeFn_neg (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd,
    ae_eq_radialDeriv_representative h] with w hneg hw1
  change (-(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd) w = _
  rw [hneg, Pi.neg_apply, hw1,
    show (-representative h) = fun x ↦ (-1 : ℂ) • representative h x from funext fun _ ↦ by simp,
    iterate_radialDeriv_const_smul]
  simp

@[simp]
public theorem representative_smul (c : ℂ) (h : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (c • h) z = c * representative h z := by
  refine eqOn_representative ((differentiableOn_representative h).const_smul c)
    (by simp [representative_at_zero]) ?_ hz
  filter_upwards [Lp.coeFn_smul c (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd,
    ae_eq_radialDeriv_representative h] with w hsmul hw1
  change (c • (h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd) w = _
  rw [hsmul, Pi.smul_apply, hw1]
  exact (iterate_radialDeriv_const_smul c (representative h) m w).symm

/-- Continuous linear map sending `h : BesovDirichletSpace n m s` to `R^m h` in
`WeightedBallBergmanSpace n s`. -/
public noncomputable def toRadialDerivBergman (n m : ℕ) (s : ℝ) :
    BesovDirichletSpace n m s →L[ℂ] WeightedBallBergmanSpace n s :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ⟨(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd,
          ⟨radialDeriv^[m] (representative h),
            differentiableOn_iterate_radialDeriv (isOpen_unitBall n)
              (differentiableOn_representative h) m,
            ae_eq_radialDeriv_representative h⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    1
    (fun h ↦ by
      rw [one_mul]
      have hsq : ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        change _ ≤ ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg h)).mp hsq)

/-- Representative of `toRadialDerivBergman n m s h` on `unitBall n`. -/
@[simp]
public theorem representative_toRadialDerivBergman (h : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    WeightedBallBergmanSpace.representative (toRadialDerivBergman n m s h) z =
      radialDeriv^[m] (representative h) z :=
  WeightedBallBergmanSpace.eqOn_representative
    (differentiableOn_iterate_radialDeriv (isOpen_unitBall n) (differentiableOn_representative h) m)
    (ae_eq_radialDeriv_representative h) hz

/-- Norm-squared formula for `BesovDirichletSpace n m s`:
`‖h‖^2 = |h(0)|^2 + ∫ |(R^m h)(z)|^2 dv_s(z)`. -/
public theorem norm_sq_eq (h : BesovDirichletSpace n m s) :
    ‖h‖ ^ 2 =
      ‖representative h 0‖ ^ 2 +
        ∫ z, ‖radialDeriv^[m] (representative h) z‖ ^ 2 ∂weightedBallMeasure n s := by
  change ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, ← representative_at_zero h]
  congr 1
  change ‖toRadialDerivBergman n m s h‖ ^ 2 = _
  rw [WeightedBallBergmanSpace.norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
  rw [representative_toRadialDerivBergman h (by rwa [unitBall_def])]

/-- Inner-product formula for `BesovDirichletSpace n m s`. -/
public theorem inner_eq (h₁ h₂ : BesovDirichletSpace n m s) :
    ⟪h₁, h₂⟫_ℂ =
      (starRingEnd ℂ) (representative h₁ 0) * representative h₂ 0 +
        ∫ z, (starRingEnd ℂ) (radialDeriv^[m] (representative h₁) z) *
          radialDeriv^[m] (representative h₂) z ∂weightedBallMeasure n s := by
  change ⟪(h₁ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))),
      (h₂ : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))⟫_ℂ = _
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
    ← representative_at_zero h₁, ← representative_at_zero h₂, RCLike.inner_apply, mul_comm]
  congr 1
  change ⟪toRadialDerivBergman n m s h₁, toRadialDerivBergman n m s h₂⟫_ℂ = _
  rw [WeightedBallBergmanSpace.inner_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
  have hz' : z ∈ unitBall n := by rwa [unitBall_def]
  rw [representative_toRadialDerivBergman h₁ hz', representative_toRadialDerivBergman h₂ hz']

/-- Evaluation at the origin is bounded by the Besov--Dirichlet norm: `‖h 0‖ ≤ ‖h‖`. -/
public theorem norm_zero_le (h : BesovDirichletSpace n m s) : ‖representative h 0‖ ≤ ‖h‖ := by
  have hsq : ‖representative h 0‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [norm_sq_eq]; exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg h)).mp hsq

/-- The weighted Bergman norm of `R^m h` is bounded by the Besov--Dirichlet norm of `h`. -/
public theorem norm_radialDeriv_le (h : BesovDirichletSpace n m s) :
    ‖toRadialDerivBergman n m s h‖ ≤ ‖h‖ := by
  have hsq : ‖toRadialDerivBergman n m s h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    change ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))).snd‖ ^ 2 ≤
      ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg h)).mp hsq

/-- Triangle-type upper bound on the Besov--Dirichlet norm:
`‖h‖ ≤ ‖h(0)‖ + ‖R^m h‖_s`. -/
public theorem norm_le_abs_zero_add_norm_radialDeriv (h : BesovDirichletSpace n m s) :
    ‖h‖ ≤ ‖representative h 0‖ + ‖toRadialDerivBergman n m s h‖ := by
  have hsq : ‖h‖ ^ 2 ≤ (‖representative h 0‖ + ‖toRadialDerivBergman n m s h‖) ^ 2 := by
    change ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2, ← representative_at_zero h]
    change ‖representative h 0‖ ^ 2 + ‖toRadialDerivBergman n m s h‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (representative h 0), norm_nonneg (toRadialDerivBergman n m s h)]
  exact (sq_le_sq₀ (norm_nonneg h) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma norm_sq_ballTaylorCoeff_toRadialDerivBergman (h : BesovDirichletSpace n m s)
    (α : Fin n → ℕ) :
    ‖ballTaylorCoeff (WeightedBallBergmanSpace.representative (toRadialDerivBergman n m s h)) α‖ ^
        2 * monomialWeight n s α =
      ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * ‖ballTaylorCoeff (representative h) α‖ ^ 2 *
        monomialWeight n s α := by
  have hcongr : EqOn (WeightedBallBergmanSpace.representative (toRadialDerivBergman n m s h))
      (radialDeriv^[m] (representative h)) (ball 0 1) := fun z hz ↦
    representative_toRadialDerivBergman h (by rwa [unitBall_def])
  rw [ballTaylorCoeff_congr hcongr α,
    ballTaylorCoeff_iterate_radialDeriv (differentiableOn_representative h) m α,
    norm_mul, mul_pow, norm_pow, _root_.Complex.norm_natCast, ← pow_mul, mul_comm m 2]

private lemma summable_besov_radialDeriv (hs : -1 < s) (h : BesovDirichletSpace n m s) :
    Summable (fun α : Fin n → ℕ ↦
      ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * ‖ballTaylorCoeff (representative h) α‖ ^ 2 *
        monomialWeight n s α) :=
  (WeightedBallBergmanSpace.summable_norm_ballTaylorCoeff_sq_mul hs
    (toRadialDerivBergman n m s h)).congr (norm_sq_ballTaylorCoeff_toRadialDerivBergman h)

/-- Exact Taylor-series Parseval identity for the squared norm in `BesovDirichletSpace n m s`
when `-1 < s`. -/
public theorem norm_sq_eq_tsum (hs : -1 < s) (h : BesovDirichletSpace n m s) :
    ‖h‖ ^ 2 =
      ‖ballTaylorCoeff (representative h) 0‖ ^ 2 +
        ∑' α : Fin n → ℕ,
          ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * ‖ballTaylorCoeff (representative h) α‖ ^ 2 *
            monomialWeight n s α := by
  have hR_norm : ‖h‖ ^ 2 = ‖representative h 0‖ ^ 2 + ‖toRadialDerivBergman n m s h‖ ^ 2 := by
    change ‖(h : WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, ← representative_at_zero h]; rfl
  rw [hR_norm, ← ballTaylorCoeff_zero_index (representative h),
    WeightedBallBergmanSpace.norm_sq_eq_tsum hs (toRadialDerivBergman n m s h)]
  congr 1
  exact tsum_congr (norm_sq_ballTaylorCoeff_toRadialDerivBergman h)

end BesovDirichletSpace

/-- For `-1 < s`, `PaperLib.Complex.besovDirichletSubmodule n m s` is closed in
`WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s))`. -/
public theorem isClosed_besovDirichletSubmodule {n m : ℕ} {s : ℝ} (hs : -1 < s) :
    IsClosed (besovDirichletSubmodule n m s :
      Set (WithLp 2 (ℂ × Lp ℂ 2 (weightedBallMeasure n s)))) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  let u_sub : ℕ → BesovDirichletSpace n m s := fun k ↦ ⟨u k, hu k⟩
  have hfst_lim : Tendsto (fun k ↦ (u k).fst) atTop (𝓝 v.fst) :=
    ((WithLp.fstL 2 ℂ ℂ (Lp ℂ 2 (weightedBallMeasure n s))).continuous.tendsto v).comp hlim
  have hsnd_lim : Tendsto (fun k ↦ (u k).snd) atTop (𝓝 v.snd) :=
    ((WithLp.sndL 2 ℂ ℂ (Lp ℂ 2 (weightedBallMeasure n s))).continuous.tendsto v).comp hlim
  have hsnd_mem : ∀ k, (u k).snd ∈ weightedBallBergmanSubmodule n s := fun k ↦
    SetLike.coe_mem (BesovDirichletSpace.toRadialDerivBergman n m s (u_sub k))
  have hv_mem : v.snd ∈ weightedBallBergmanSubmodule n s :=
    (isClosed_weightedBallBergmanSubmodule hs).isSeqClosed hsnd_mem hsnd_lim
  let w_lim : WeightedBallBergmanSpace n s := ⟨v.snd, hv_mem⟩
  let g := WeightedBallBergmanSpace.representative w_lim
  have hg_diff : DifferentiableOn ℂ g (unitBall n) :=
    WeightedBallBergmanSpace.differentiableOn_representative w_lim
  have hcoeff_tendsto : ∀ α : Fin n → ℕ,
      Tendsto (fun k ↦ ballTaylorCoeff (WeightedBallBergmanSpace.representative
        (BesovDirichletSpace.toRadialDerivBergman n m s (u_sub k))) α)
        atTop (𝓝 (ballTaylorCoeff g α)) := fun α ↦ by
    have hnorm_lim : Tendsto (fun k ↦
        ‖BesovDirichletSpace.toRadialDerivBergman n m s (u_sub k) - w_lim‖) atTop (𝓝 0) := by
      change Tendsto (fun k ↦ ‖(u k).snd - v.snd‖) atTop (𝓝 0)
      exact tendsto_iff_norm_sub_tendsto_zero.mp hsnd_lim
    rw [Metric.tendsto_atTop]; intro ε hε
    have hsw : 0 < Real.sqrt (monomialWeight n s α) := Real.sqrt_pos.mpr (monomialWeight_pos hs α)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim (ε * Real.sqrt (monomialWeight n s α))
      (mul_pos hε hsw)
    refine ⟨N, fun k hk ↦ WeightedBallBergmanSpace.dist_ballTaylorCoeff_lt_of_norm_sub_lt hs
      _ w_lim α hε (by simpa [dist_zero_right] using hN k hk)⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h0_eq : g 0 = v.fst := by
      have h0_tend : Tendsto (fun k ↦ (u k).fst) atTop (𝓝 (g 0)) := by
        rw [← ballTaylorCoeff_zero_index g]
        refine (hcoeff_tendsto 0).congr fun k ↦ ?_
        rw [ballTaylorCoeff_zero_index,
          BesovDirichletSpace.representative_toRadialDerivBergman (u_sub k) (zero_mem_unitBall n),
          Function.iterate_zero_apply, BesovDirichletSpace.representative_at_zero (u_sub k)]
      exact tendsto_nhds_unique h0_tend hfst_lim
    exact ⟨g, hg_diff, h0_eq, WeightedBallBergmanSpace.coeFn_ae_eq_representative w_lim⟩
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hg0 : ballTaylorCoeff g 0 = 0 := by
      have h0_tend : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (ballTaylorCoeff g 0)) := by
        refine (hcoeff_tendsto 0).congr fun k ↦ ?_
        rw [ballTaylorCoeff_zero_index,
          BesovDirichletSpace.representative_toRadialDerivBergman (u_sub k) (zero_mem_unitBall n),
          iterate_radialDeriv_at_zero _ hm_pos]
      exact tendsto_nhds_unique h0_tend (tendsto_const_nhds : Tendsto _ atTop (𝓝 (0 : ℂ)))
    let c : (Fin n → ℕ) → ℂ := fun α ↦
      if α = 0 then v.fst else (((∑ j, α j : ℕ) : ℂ)⁻¹) ^ m * ballTaylorCoeff g α
    have hc_sum : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * monomialWeight n s α) := by
      have hdom : Summable (fun α : Fin n → ℕ ↦
          (if α = 0 then ‖v.fst‖ ^ 2 * monomialWeight n s 0 else 0) +
            ‖ballTaylorCoeff g α‖ ^ 2 * monomialWeight n s α) :=
        (hasSum_ite_eq 0 (‖v.fst‖ ^ 2 * monomialWeight n s 0)).summable.add
          (WeightedBallBergmanSpace.summable_norm_ballTaylorCoeff_sq_mul hs w_lim)
      refine Summable.of_nonneg_of_le
        (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le) (fun α ↦ ?_) hdom
      by_cases hα : α = 0
      · subst hα; simp only [c, ↓reduceIte]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (monomialWeight_pos hs 0).le)
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
        have hsum_ge : (1 : ℝ) ≤ (∑ j, α j : ℕ) := by
          exact_mod_cast Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
        have hinv_le : ‖(((∑ j, α j : ℕ) : ℂ)⁻¹) ^ m‖ ≤ 1 := by
          rw [norm_pow, norm_inv, _root_.Complex.norm_natCast]
          exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ hsum_ge)
        have hterm_le : ‖c α‖ ^ 2 ≤ ‖ballTaylorCoeff g α‖ ^ 2 := by
          simp only [c, hα, ↓reduceIte, norm_mul]
          calc (‖(((∑ j, α j : ℕ) : ℂ)⁻¹) ^ m‖ * ‖ballTaylorCoeff g α‖) ^ 2
              ≤ (1 * ‖ballTaylorCoeff g α‖) ^ 2 := by gcongr
            _ = ‖ballTaylorCoeff g α‖ ^ 2 := by rw [one_mul]
        simpa [hα] using mul_le_mul_of_nonneg_right hterm_le (monomialWeight_pos hs α).le
    let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∑' α : Fin n → ℕ, c α * ∏ j, z j ^ α j
    obtain ⟨hd_ball, _, hcoeff_h, _⟩ :=
      differentiableOn_tsum_of_summable_mul_monomialWeight hs hc_sum
    have hd_h : DifferentiableOn ℂ h (unitBall n) := by rw [unitBall_def]; exact hd_ball
    have hh0 : h 0 = v.fst := by rw [← ballTaylorCoeff_zero_index h, hcoeff_h 0]; simp [c]
    have hR_eq : EqOn (radialDeriv^[m] h) g (unitBall n) := fun z hz ↦ by
      have hz_ball : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by rwa [← unitBall_def]
      have hRd_ball : DifferentiableOn ℂ (radialDeriv^[m] h) (ball 0 1) := by
        rw [← unitBall_def]; exact differentiableOn_iterate_radialDeriv (isOpen_unitBall n) hd_h m
      have hsum_R := hasSum_ballTaylorCoeff hRd_ball hz_ball
      have hsum_g := hasSum_ballTaylorCoeff (by rw [← unitBall_def]; exact hg_diff) hz_ball
      have hcoeff_eq : ∀ α : Fin n → ℕ,
          ballTaylorCoeff (radialDeriv^[m] h) α = ballTaylorCoeff g α := fun α ↦ by
        rw [ballTaylorCoeff_iterate_radialDeriv hd_h m α, hcoeff_h α]
        by_cases hα : α = 0
        · subst hα; simp [hm0, hg0]
        · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
          have hsum_pos : 0 < ∑ j, α j :=
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
          have hne : ((∑ j, α j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hsum_pos.ne'
          simp only [c, hα, ↓reduceIte, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow,
            one_mul]
      simp_rw [hcoeff_eq] at hsum_R
      exact hsum_R.unique hsum_g
    refine ⟨h, hd_h, hh0, ?_⟩
    filter_upwards [WeightedBallBergmanSpace.coeFn_ae_eq_representative w_lim,
      ae_mem_ball_weightedBallMeasure n s] with z hzg hz
    rw [hzg]; exact (hR_eq (by rwa [unitBall_def])).symm

namespace BesovDirichletSpace

variable {n m : ℕ} {s : ℝ}

/-- Completeness of `PaperLib.Complex.BesovDirichletSpace n m s` when `Fact (-1 < s)`. -/
public instance instCompleteSpace [Fact (-1 < s)] : CompleteSpace (BesovDirichletSpace n m s) :=
  (isClosed_besovDirichletSubmodule Fact.out).completeSpace_coe

private lemma norm_sq_ballTaylorCoeff_le_piecewise (hs : -1 < s) (h : BesovDirichletSpace n m s)
    {C : ℝ} (hC : 1 ≤ C) (α : Fin n → ℕ) :
    ‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α ≤
      (if α = 0 then monomialWeight n s 0 * ‖ballTaylorCoeff (representative h) 0‖ ^ 2 else 0) +
        C * (((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * ‖ballTaylorCoeff (representative h) α‖ ^ 2 *
          monomialWeight n s α) := by
  have hC0 : 0 ≤ C := by linarith
  by_cases hα : α = 0
  · subst hα; simp only [↓reduceIte]; rw [mul_comm (monomialWeight n s 0)]
    exact le_add_of_nonneg_right (mul_nonneg hC0 (mul_nonneg
      (mul_nonneg (by positivity) (sq_nonneg _)) (monomialWeight_pos hs 0).le))
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    have hsum_pos : 1 ≤ ∑ j, α j :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
    have hpow_ge : (1 : ℝ) ≤ ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (2 * m) (∑ j, α j) hsum_pos
    have hnn : 0 ≤ ‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α :=
      mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
    have hle_m : ‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α ≤
        ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) * ‖ballTaylorCoeff (representative h) α‖ ^ 2 *
          monomialWeight n s α := by
      calc ‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α
          = 1 * (‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α) := by ring
        _ ≤ ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) *
              (‖ballTaylorCoeff (representative h) α‖ ^ 2 * monomialWeight n s α) :=
            mul_le_mul_of_nonneg_right hpow_ge hnn
        _ = _ := by ring
    simp only [hα, ↓reduceIte, zero_add]
    exact hle_m.trans (le_mul_of_one_le_left
      (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (monomialWeight_pos hs α).le) hC)

/-- For `-1 < s`, the holomorphic representative of any `h : BesovDirichletSpace n m s` belongs
to `L²(weightedBallMeasure n s)`. -/
public theorem memLp_representative (hs : -1 < s) (h : BesovDirichletSpace n m s) :
    MemLp (representative h) 2 (weightedBallMeasure n s) := by
  have hd_ball : DifferentiableOn ℂ (representative h) (ball 0 1) := by
    rw [← unitBall_def]; exact differentiableOn_representative h
  rw [memLp_weightedBallMeasure_iff_summable hs hd_ball]
  have hdom := (hasSum_ite_eq 0 (monomialWeight n s 0 *
    ‖ballTaylorCoeff (representative h) 0‖ ^ 2)).summable.add
      ((summable_besov_radialDeriv hs h).mul_left (1 : ℝ))
  exact Summable.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le)
    (norm_sq_ballTaylorCoeff_le_piecewise hs h le_rfl) hdom

private lemma norm_toBergman_aux_le (hs : -1 < s) (h : BesovDirichletSpace n m s) :
    ‖WeightedBallBergmanSpace.of (representative h) (differentiableOn_representative h)
        (memLp_representative hs h)‖ ≤
      max (Real.sqrt (monomialWeight n s 0)) 1 * ‖h‖ := by
  let B := WeightedBallBergmanSpace.of (representative h) (differentiableOn_representative h)
    (memLp_representative hs h)
  let C : ℝ := max (monomialWeight n s 0) 1
  have hC_sq : (max (Real.sqrt (monomialWeight n s 0)) 1) ^ 2 = C := by
    dsimp only [C]
    by_cases hle : 1 ≤ Real.sqrt (monomialWeight n s 0)
    · have hw1 : 1 ≤ monomialWeight n s 0 := by
        simpa [Real.sqrt_le_sqrt_iff, Real.sqrt_one] using hle
      rw [max_eq_left hle, max_eq_left hw1, Real.sq_sqrt (monomialWeight_pos (n := n) hs 0).le]
    · have hw1 : monomialWeight n s 0 ≤ 1 := by
        nlinarith [Real.sqrt_nonneg (monomialWeight n s 0),
          Real.sq_sqrt (monomialWeight_pos (n := n) hs 0).le]
      rw [max_eq_right (le_of_not_ge hle), max_eq_right hw1, one_pow]
  have hB_sq : ‖B‖ ^ 2 ≤ C * ‖h‖ ^ 2 := by
    have hB_congr : EqOn (WeightedBallBergmanSpace.representative B) (representative h)
        (ball 0 1) := fun z hz ↦
      WeightedBallBergmanSpace.representative_of _ (differentiableOn_representative h)
        (memLp_representative hs h) (by rwa [unitBall_def])
    rw [WeightedBallBergmanSpace.norm_sq_eq_tsum hs B, norm_sq_eq_tsum hs h, mul_add]
    have hR_sum := summable_besov_radialDeriv hs h
    have h0_sum : Summable (fun α : Fin n → ℕ ↦
        if α = 0 then monomialWeight n s 0 * ‖ballTaylorCoeff (representative h) 0‖ ^ 2
        else 0) :=
      (hasSum_ite_eq 0 _).summable
    have htsum_le :=
      (WeightedBallBergmanSpace.summable_norm_ballTaylorCoeff_sq_mul hs B).tsum_le_tsum
      (fun α ↦ by
        rw [ballTaylorCoeff_congr hB_congr α]
        exact norm_sq_ballTaylorCoeff_le_piecewise hs h (le_max_right _ _) α)
      (h0_sum.add (hR_sum.mul_left C))
    rw [h0_sum.tsum_add (hR_sum.mul_left C), (hasSum_ite_eq 0 _).tsum_eq, tsum_mul_left] at htsum_le
    exact htsum_le.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      le_rfl)
  rw [← hC_sq, ← mul_pow] at hB_sq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_right zero_le_one)
    (norm_nonneg h))).mp hB_sq

/-- Continuous linear embedding `BesovDirichletSpace n m s →L[ℂ] WeightedBallBergmanSpace n s`
for `-1 < s`. -/
public noncomputable def toBergman (hs : -1 < s) :
    BesovDirichletSpace n m s →L[ℂ] WeightedBallBergmanSpace n s :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        WeightedBallBergmanSpace.of (representative h) (differentiableOn_representative h)
          (memLp_representative hs h)
      map_add' := fun h₁ h₂ ↦ WeightedBallBergmanSpace.ext fun z hz ↦ by
        simp [WeightedBallBergmanSpace.representative_of,
          WeightedBallBergmanSpace.representative_add, hz]
      map_smul' := fun c h ↦ WeightedBallBergmanSpace.ext fun z hz ↦ by
        simp [WeightedBallBergmanSpace.representative_of,
          WeightedBallBergmanSpace.representative_smul, hz] }
    (max (Real.sqrt (monomialWeight n s 0)) 1)
    (norm_toBergman_aux_le hs)

/-- On `unitBall n`, the Bergman representative of `toBergman hs h` agrees with
`representative h`. -/
@[simp]
public theorem representative_toBergman (hs : -1 < s) (h : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    WeightedBallBergmanSpace.representative (toBergman hs h) z = representative h z := by
  change WeightedBallBergmanSpace.representative
      (WeightedBallBergmanSpace.of (representative h) (differentiableOn_representative h)
        (memLp_representative hs h)) z = representative h z
  exact WeightedBallBergmanSpace.representative_of _ _ _ hz

/-- Injectivity of the embedding `BesovDirichletSpace.toBergman`. -/
public theorem toBergman_injective (hs : -1 < s) :
    Function.Injective (toBergman (n := n) (m := m) hs) :=
  fun h₁ h₂ heq ↦ ext fun z hz ↦ by
    have := congr_arg (fun u ↦ WeightedBallBergmanSpace.representative u z) heq
    simpa [representative_toBergman hs _ hz] using this

/-- Operator norm bound for `BesovDirichletSpace.toBergman`:
`‖toBergman hs h‖ ≤ max √(monomialWeight n s 0) 1 * ‖h‖`. -/
public theorem norm_toBergman_le (hs : -1 < s) (h : BesovDirichletSpace n m s) :
    ‖toBergman hs h‖ ≤ max (Real.sqrt (monomialWeight n s 0)) 1 * ‖h‖ :=
  norm_toBergman_aux_le hs h

/-- Bounded linear point-evaluation functional `h ↦ representative h z.1` on
`PaperLib.Complex.BesovDirichletSpace n m s` for `-1 < s`. -/
public noncomputable def evalCLM (n m : ℕ) {s : ℝ} (hs : -1 < s) (z : unitBall n) :
    BesovDirichletSpace n m s →L[ℂ] ℂ :=
  (WeightedBallBergmanSpace.evalCLM hs z).comp (toBergman hs)

/-- Evaluation formula for `BesovDirichletSpace.evalCLM`. -/
@[simp, grind =]
public theorem evalCLM_apply (n m : ℕ) {s : ℝ} (hs : -1 < s) (z : unitBall n)
    (h : BesovDirichletSpace n m s) :
    evalCLM n m hs z h = representative h z.val := by
  rw [evalCLM, ContinuousLinearMap.comp_apply, WeightedBallBergmanSpace.evalCLM_apply,
    representative_toBergman hs h z.property]

/-- Point-evaluation estimate in `PaperLib.Complex.BesovDirichletSpace n m s` for `-1 < s`. -/
public theorem norm_eval_le (hs : -1 < s) (h : BesovDirichletSpace n m s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    ‖representative h z‖ ≤
      (∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α) ^ (1 / 2 : ℝ) *
        max (Real.sqrt (monomialWeight n s 0)) 1 * ‖h‖ := by
  have h1 := WeightedBallBergmanSpace.norm_eval_le hs (toBergman hs h) hz
  rw [representative_toBergman hs h hz] at h1
  have hK_nn : 0 ≤
      (∑' α : Fin n → ℕ, ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (monomialWeight_pos hs _).le) _
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_toBergman_le hs h) hK_nn)

/-- Scalar reproducing kernel Hilbert space (`RKHS`) structure on
`PaperLib.Complex.BesovDirichletSpace n m s` over `unitBall n` for `Fact (-1 < s)`. -/
public noncomputable instance instRKHS [Fact (-1 < s)] :
    RKHS ℂ (BesovDirichletSpace n m s) (unitBall n) ℂ where
  coeCLM := (RKHS.coeCLM ℂ (H := WeightedBallBergmanSpace n s)).comp (toBergman Fact.out)
  coeCLM_injective := RKHS.coeCLM_injective.comp (toBergman_injective Fact.out)

/-- Function evaluation on `unitBall n` for `PaperLib.Complex.BesovDirichletSpace n m s` equals
evaluating `representative`. -/
@[simp, grind =]
public theorem coe_apply [Fact (-1 < s)] (h : BesovDirichletSpace n m s) (z : unitBall n) :
    h z = representative h z.val := by
  change (RKHS.coeCLM ℂ (toBergman (Fact.out : -1 < s) h)) z = _
  rw [RKHS.coeCLM_apply, WeightedBallBergmanSpace.coe_apply,
    representative_toBergman Fact.out h z.property]

private lemma memLp_iterate_radialDeriv_constOne {n m : ℕ} {s : ℝ} (hs : -1 < s) :
    MemLp (radialDeriv^[m] (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ))) 2
      (weightedBallMeasure n s) := by
  by_cases hm : m = 0
  · subst hm; simpa using memLp_monomial_weightedBallMeasure hs (0 : Fin n → ℕ)
  · rw [show radialDeriv^[m] (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) = 0 from
      funext fun z ↦ iterate_radialDeriv_const 1 (Nat.one_le_iff_ne_zero.mpr hm) z]
    exact MemLp.zero

/-- The constant function `1` as an element of `PaperLib.Complex.BesovDirichletSpace n m s`
for `-1 < s`. -/
public noncomputable def constOne (n m : ℕ) {s : ℝ} (hs : -1 < s) : BesovDirichletSpace n m s :=
  of (fun _ ↦ (1 : ℂ)) (differentiableOn_const 1) (memLp_iterate_radialDeriv_constOne hs)

/-- Representative of `BesovDirichletSpace.constOne` on `unitBall n`. -/
@[simp]
public theorem representative_constOne (n m : ℕ) {s : ℝ} (hs : -1 < s)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (constOne n m hs) z = 1 :=
  representative_of _ _ _ hz

/-- Point evaluation of `BesovDirichletSpace.constOne` on `unitBall n`. -/
@[grind =]
public theorem constOne_apply (n m : ℕ) [Fact (-1 < s)] (z : unitBall n) :
    constOne n m (Fact.out : -1 < s) z = 1 := by
  rw [coe_apply, representative_constOne n m Fact.out z.property]

/-- Squared Besov--Dirichlet norm of `BesovDirichletSpace.constOne`:
`1 + monomialWeight n s 0` when `m = 0` and `1` when `1 ≤ m`. -/
public theorem norm_constOne_sq (n m : ℕ) {s : ℝ} (hs : -1 < s) :
    ‖constOne n m hs‖ ^ 2 = 1 + if m = 0 then monomialWeight n s 0 else 0 := by
  rw [norm_sq_eq, representative_constOne n m hs (zero_mem_unitBall n), norm_one, one_pow]
  congr 1
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte]
    have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦
        ‖radialDeriv^[0] (representative (constOne n 0 hs)) z‖ ^ 2) =ᵐ[weightedBallMeasure n s]
        fun z ↦ ‖∏ j, z j ^ (0 : Fin n → ℕ) j‖ ^ 2 := by
      filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
      simp [representative_constOne n 0 hs (by rwa [unitBall_def])]
    rw [integral_congr_ae hfun, integral_norm_monomial_sq_weightedBallMeasure n hs 0]
  · simp only [hm, ↓reduceIte]
    have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦
        ‖radialDeriv^[m] (representative (constOne n m hs)) z‖ ^ 2) =ᵐ[weightedBallMeasure n s]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
      have hcongr : EqOn (representative (constOne n m hs)) (fun _ ↦ (1 : ℂ)) (unitBall n) :=
        fun w hw ↦ representative_constOne n m hs hw
      rw [iterate_radialDeriv_congr (isOpen_unitBall n) hcongr m (by rwa [unitBall_def]),
        iterate_radialDeriv_const 1 (Nat.one_le_iff_ne_zero.mpr hm) z, norm_zero, sq, mul_zero]
    rw [integral_congr_ae hfun, integral_zero]

private lemma differentiable_ball_monomial {n : ℕ} (α : Fin n → ℕ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ α j) := by
  have hprod : ∀ s : Finset (Fin n),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j ∈ s, z j ^ α j) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ i ∈ insert j s, z i ^ α i) =
          fun z ↦ z j ^ α j * ∏ i ∈ s, z i ^ α i := funext fun z ↦ Finset.prod_insert hj
      rw [hfun]
      exact (((EuclideanSpace.proj (𝕜 := ℂ) j).differentiable).pow (α j)).fun_mul ih
  exact hprod Finset.univ

private lemma memLp_iterate_radialDeriv_monomial {n m : ℕ} {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    MemLp (radialDeriv^[m] (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ α j)) 2
      (weightedBallMeasure n s) := by
  have hfun : radialDeriv^[m] (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ α j) =
      fun z ↦ (((∑ j, α j : ℕ) : ℂ) ^ m) • ∏ j, z j ^ α j :=
    funext fun z ↦ by simpa [smul_eq_mul] using iterate_radialDeriv_monomial α m z
  rw [hfun]
  exact (memLp_monomial_weightedBallMeasure hs α).const_smul (((∑ j, α j : ℕ) : ℂ) ^ m)

/-- Every monomial `z ↦ ∏ j, z j ^ α j` as an element of
`PaperLib.Complex.BesovDirichletSpace n m s` for `-1 < s`. -/
public noncomputable def monomial (n m : ℕ) {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    BesovDirichletSpace n m s :=
  of (fun z ↦ ∏ j, z j ^ α j) (differentiable_ball_monomial α).differentiableOn
    (memLp_iterate_radialDeriv_monomial hs α)

/-- Representative of `BesovDirichletSpace.monomial` on `unitBall n`. -/
@[simp]
public theorem representative_monomial (n m : ℕ) {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ unitBall n) :
    representative (monomial n m hs α) z = ∏ j, z j ^ α j :=
  representative_of _ _ _ hz

/-- Point evaluation of `BesovDirichletSpace.monomial` on `unitBall n`. -/
@[grind =]
public theorem monomial_apply (n m : ℕ) [Fact (-1 < s)] (α : Fin n → ℕ) (z : unitBall n) :
    monomial n m (Fact.out : -1 < s) α z = ∏ j, z.val j ^ α j := by
  rw [coe_apply, representative_monomial n m Fact.out α z.property]

/-- Lower-order radial derivatives of any element of `BesovDirichletSpace n m s` belong to
`L²(weightedBallMeasure n s)` when `-1 < s` and `k ≤ m`. -/
public theorem memLp_iterate_radialDeriv_le (hs : -1 < s) (h : BesovDirichletSpace n m s)
    {k : ℕ} (hk : k ≤ m) :
    MemLp (radialDeriv^[k] (representative h)) 2 (weightedBallMeasure n s) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using memLp_representative hs h
  · have hd_k : DifferentiableOn ℂ (radialDeriv^[k] (representative h)) (ball 0 1) := by
      rw [← unitBall_def]
      exact differentiableOn_iterate_radialDeriv (isOpen_unitBall n)
        (differentiableOn_representative h) k
    rw [memLp_weightedBallMeasure_iff_summable hs hd_k]
    refine Summable.of_nonneg_of_le
      (fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le)
      (fun α ↦ ?_) (summable_besov_radialDeriv hs h)
    rw [ballTaylorCoeff_iterate_radialDeriv (differentiableOn_representative h) k α, norm_mul,
      mul_pow, norm_pow, _root_.Complex.norm_natCast, ← pow_mul, mul_comm k 2]
    by_cases hα : α = 0
    · subst hα
      simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero,
        zero_pow (show 2 * k ≠ 0 by omega), zero_mul]
      exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (monomialWeight_pos hs 0).le
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
      have hsum_pos : 1 ≤ ∑ j, α j :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j₀, Finset.mem_univ _, Nat.pos_of_ne_zero hj₀⟩
      have hpow_le : ((∑ j, α j : ℕ) ^ (2 * k) : ℝ) ≤ ((∑ j, α j : ℕ) ^ (2 * m) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right hsum_pos (by omega : 2 * k ≤ 2 * m)
      nlinarith [mul_nonneg (sq_nonneg ‖ballTaylorCoeff (representative h) α‖)
        (monomialWeight_pos hs α).le]

/-- Every monomial `z ↦ ∏ j, z.1 j ^ α j` is a multiplier of `BesovDirichletSpace n m s`
for arbitrary `n m : ℕ` and `-1 < s`. -/
public theorem isMultiplier_monomial (n m : ℕ) [Fact (-1 < s)] (α : Fin n → ℕ) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ ∏ j, z.val j ^ α j) := by
  have hs : -1 < s := Fact.out
  rw [RKHS.isMultiplier_iff]
  intro h
  let p : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∏ j, z j ^ α j
  have hp_diff : Differentiable ℂ p := differentiable_ball_monomial α
  let H := representative h
  have hH_diff := differentiableOn_representative h
  let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ p z * H z
  have hg_diff : DifferentiableOn ℂ g (unitBall n) := hp_diff.differentiableOn.mul hH_diff
  let T : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun ν z ↦
    (m.choose ν : ℂ) * (radialDeriv^[ν] p z) * (radialDeriv^[m - ν] H z)
  have hT_Lp : ∀ ν ∈ Finset.range (m + 1), MemLp (T ν) 2 (weightedBallMeasure n s) := by
    intro ν _
    have hR_Lp := memLp_iterate_radialDeriv_le hs h (Nat.sub_le m ν)
    have hT_cont : ContinuousOn (T ν) (ball 0 1) := by
      have h1 := (differentiableOn_iterate_radialDeriv (isOpen_unitBall n)
        hp_diff.differentiableOn ν).continuousOn
      have h2 := (differentiableOn_iterate_radialDeriv (isOpen_unitBall n)
        hH_diff (m - ν)).continuousOn
      rw [unitBall_def] at h1 h2
      exact (continuousOn_const.mul h1).mul h2
    refine hR_Lp.of_le_mul (c := (m.choose ν : ℝ) * ((∑ j, α j : ℕ) : ℝ) ^ ν)
      (aestronglyMeasurable_weightedBallMeasure_of_continuousOn hT_cont) ?_
    filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
    have hp_le : ‖p z‖ ≤ 1 := by
      rw [show p z = ∏ j, z j ^ α j from rfl, norm_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _)
          ((PiLp.norm_apply_le z j).trans (mem_ball_zero_iff.mp hz).le)
    dsimp only [T]
    rw [iterate_radialDeriv_monomial α ν z, norm_mul, norm_mul, norm_mul, norm_pow,
      _root_.Complex.norm_natCast, _root_.Complex.norm_natCast]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (m.choose ν : ℝ) * ((∑ j, α j : ℕ) : ℝ) ^ ν)
      (norm_nonneg (radialDeriv^[m - ν] H z))]
  have hsum_Lp : ∀ F : Finset ℕ, (∀ ν ∈ F, MemLp (T ν) 2 (weightedBallMeasure n s)) →
      MemLp (fun z ↦ ∑ ν ∈ F, T ν z) 2 (weightedBallMeasure n s) := by
    intro F
    induction F using Finset.induction with
    | empty => intro _; simp
    | @insert ν F hν ih =>
      intro hF
      have h1 := hF ν (Finset.mem_insert_self ν F)
      have h2 := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
      have heq : (fun z ↦ ∑ k ∈ insert ν F, T k z) = T ν + fun z ↦ ∑ k ∈ F, T k z :=
        funext fun z ↦ Finset.sum_insert hν
      rw [heq]; exact h1.add h2
  have hgR_Lp : MemLp (radialDeriv^[m] g) 2 (weightedBallMeasure n s) := by
    refine (hsum_Lp (Finset.range (m + 1)) hT_Lp).ae_eq ?_
    filter_upwards [ae_mem_ball_weightedBallMeasure n s] with z hz
    have hz' : z ∈ unitBall n := by rwa [unitBall_def]
    simpa only [T, g] using
      (iterate_radialDeriv_mul (isOpen_unitBall n) hp_diff.differentiableOn hH_diff hz' m).symm
  refine ⟨of g hg_diff hgR_Lp, fun z ↦ ?_⟩
  rw [coe_apply, representative_of g hg_diff hgR_Lp z.property, coe_apply]

/-- Every coordinate projection `z ↦ z.1 j` is a multiplier of `BesovDirichletSpace n m s`
for arbitrary `n m : ℕ` and `-1 < s`. -/
public theorem isMultiplier_coord (n m : ℕ) [Fact (-1 < s)] (j : Fin n) :
    RKHS.IsMultiplier (BesovDirichletSpace n m s) (fun z : unitBall n ↦ z.val j) := by
  have hfun : (fun z : unitBall n ↦ z.val j) =
      fun z : unitBall n ↦ ∏ i : Fin n, z.val i ^ (Pi.single j 1 : Fin n → ℕ) i := by
    ext z; rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hfun]; exact isMultiplier_monomial n m (Pi.single j 1)

/-- For every dimension `0 < n`, derivative order `m : ℕ`, and weight `-1 < s`,
`BesovDirichletSpace n m s` admits a non-constant multiplier lying in the space and obeying the
RKHS pointwise and uniform multiplier norm bounds. -/
public theorem exists_nonconst_multiplier (n m : ℕ) (hn : 0 < n) [Fact (-1 < s)] :
    ∃ (u : BesovDirichletSpace n m s) (f : unitBall n → ℂ)
      (hf : RKHS.IsMultiplier (BesovDirichletSpace n m s) f),
      (∀ z : unitBall n, u z = f z) ∧
        (∃ z₁ z₂ : unitBall n, f z₁ ≠ f z₂) ∧
        (∀ z : unitBall n, ‖f z‖ ≤ ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖) ∧
        sSup (Set.range fun z : unitBall n ↦ ‖f z‖) ≤
          ‖RKHS.multiplierOp (BesovDirichletSpace n m s) hf‖ := by
  let j₀ : Fin n := ⟨0, hn⟩
  let f : unitBall n → ℂ := fun z ↦ z.val j₀
  let u : BesovDirichletSpace n m s := monomial n m Fact.out (Pi.single j₀ 1)
  have hu_eval : ∀ z : unitBall n, u z = f z := fun z ↦ by
    dsimp only [u, f]; rw [monomial_apply, Finset.prod_eq_single j₀]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j₀)).elim
  have hf_mult : RKHS.IsMultiplier (BesovDirichletSpace n m s) f := isMultiplier_coord n m j₀
  have hne : ∃ z₁ z₂ : unitBall n, f z₁ ≠ f z₂ := by
    refine ⟨⟨0, zero_mem_unitBall n⟩, ⟨(1 / 2 : ℂ) • EuclideanSpace.single j₀ (1 : ℂ), ?_⟩, ?_⟩
    · rw [mem_unitBall_iff, norm_smul, PiLp.norm_single]; norm_num
    · simp [f]
  have hH_ne : ∀ w : unitBall n, ∃ v : BesovDirichletSpace n m s, v w ≠ 0 := fun _ ↦
    ⟨constOne n m Fact.out, by simp⟩
  have _ : Nonempty (unitBall n) := ⟨⟨0, zero_mem_unitBall n⟩⟩
  exact ⟨u, f, hf_mult, hu_eval, hne,
    fun z ↦ RKHS.norm_le_opNorm_multiplierOp_of_exists_ne_zero hf_mult (hH_ne z),
    RKHS.sSup_range_norm_le_opNorm_multiplierOp hf_mult hH_ne⟩

end BesovDirichletSpace

end BesovDirichlet

/-! ### Non-Vacuity Example -/

example :
    let _ : Fact (-1 < (1 : ℝ)) := ⟨by norm_num⟩
    ∃ (u : BesovDirichletSpace 2 1 1),
      RKHS.IsMultiplier (BesovDirichletSpace 2 1 1) (fun z : unitBall 2 ↦ 2 + z.val 0) ∧
      (∀ z : unitBall 2, u z = 2 + z.val 0) := by
  intro _
  refine ⟨(2 : ℂ) • BesovDirichletSpace.constOne 2 1 Fact.out +
      BesovDirichletSpace.monomial 2 1 Fact.out (Pi.single 0 1),
    (RKHS.isMultiplier_const (BesovDirichletSpace 2 1 1) 2).add
      (BesovDirichletSpace.isMultiplier_coord 2 1 0), fun z ↦ ?_⟩
  rw [RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, Pi.smul_apply,
    BesovDirichletSpace.constOne_apply, BesovDirichletSpace.monomial_apply, smul_eq_mul, mul_one]
  simp [Fin.prod_univ_two]

end PaperLib.Complex
