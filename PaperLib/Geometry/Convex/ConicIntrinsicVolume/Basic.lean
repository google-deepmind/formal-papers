module

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Hausdorff
public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Polyhedral

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# General Conic Intrinsic Volumes and the Master Steiner Formula

This module extends conic intrinsic volumes from finitely generated cones
(`PointedCone.FG.polyhedralIntrinsicVolume`) to arbitrary proper cones `C : ProperCone ℝ E` in
a finite-dimensional real inner product space `E`:

1. **Chi-squared Laplace transform and bivariate determinacy**: computes the Laplace transform of
   `chiSquaredMeasure d`, proves bivariate Laplace uniqueness on `[0, ∞) × [0, ∞)` via
   Stone–Weierstrass, and deduces uniqueness of finite chi-squared mixture weights.
2. **Existence, uniqueness, and definition**: proves existence and uniqueness of the probability
   weights `ProperCone.conicIntrinsicVolume C : ℕ → ℝ` characterizing the bivariate Laplace
   transform of `(‖C.proj z‖², ‖C.polar.proj z‖²)` under `stdGaussian E`.
3. **Structural properties**: proves agreement with `PointedCone.FG.polyhedralIntrinsicVolume`,
   orthogonal invariance, continuity in `conicDist`, Gauss–Bonnet polarity duality, linear subspace
   evaluation (`ProperCone.ofSubmodule`, `⊥`, `⊤`), and `prodLp` convolution.
4. **General Master Steiner formula**: proves the joint pushforward law
   `(stdGaussian E).map (fun z ↦ (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2))` and its bounded
   measurable expectation form `ProperCone.conic_master_steiner`.
5. **Concrete witnesses**: evaluates `conicIntrinsicVolume` on `nonnegOrthant (Fin n)`,
   `nonnegOrthant (Fin 2)`, `planarHalfspace`, `planarRay`, and `planarHalfspace.polar`.

## Main declarations

- `ProbabilityTheory.integrable_exp_neg_mul_chiSquaredMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure`,
  `MeasureTheory.Measure.eq_of_laplace_eq_nonneg_sq`,
  `ProbabilityTheory.eq_of_sum_laplace_chiSq_eq`.
- `ProperCone.existsUnique_conicIntrinsicVolume_weights`, `ProperCone.conicIntrinsicVolume`,
  `ProperCone.conicIntrinsicVolume_def`, `ProperCone.conicIntrinsicVolume_nonneg`,
  `ProperCone.conicIntrinsicVolume_eq_zero_of_lt`, `ProperCone.sum_conicIntrinsicVolume`,
  `ProperCone.conicIntrinsicVolume_le_one`, `ProperCone.integral_exp_proj_polar_proj_stdGaussian`,
  `ProperCone.eq_conicIntrinsicVolume_of_laplace_eq`.
- `PointedCone.FG.conicIntrinsicVolume_ofFG`, `ProperCone.conicIntrinsicVolume_fgSpan`,
  `ProperCone.conicIntrinsicVolume_map_linearIsometryEquiv`,
  `ProperCone.conicIntrinsicVolume_comap_linearIsometryEquiv`,
  `ProperCone.tendsto_conicIntrinsicVolume_of_tendsto_conicDist`,
  `ProperCone.conicIntrinsicVolume_polar`, `ProperCone.ofSubmodule`, `ProperCone.ofSubmodule_def`,
  `ProperCone.coe_ofSubmodule`, `ProperCone.mem_ofSubmodule_iff`, `ProperCone.polar_ofSubmodule`,
  `ProperCone.ofSubmodule_proj`, `ProperCone.conicIntrinsicVolume_ofSubmodule`,
  `ProperCone.conicIntrinsicVolume_bot`, `ProperCone.conicIntrinsicVolume_top`,
  `ProperCone.polar_prodLp`, `ProperCone.prodLp_proj`, `ProperCone.conicIntrinsicVolume_prodLp`.
- `ProperCone.map_norm_sq_proj_prod_polar_proj_stdGaussian`, `ProperCone.conic_master_steiner`.
- `ProperCone.conicIntrinsicVolume_nonnegOrthant`,
  `ProperCone.conicIntrinsicVolume_nonnegOrthant_fin2`,
  `ProperCone.conicIntrinsicVolume_planarHalfspace`, `ProperCone.conicIntrinsicVolume_planarRay`,
  `ProperCone.conicIntrinsicVolume_polar_planarHalfspace`.

## References

* Houshan Fu, Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes*, arXiv:2607.17278 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### 1. Chi-squared Laplace transform and bivariate Laplace determinacy -/

namespace ProbabilityTheory

/-- For every `d : ℕ` and `s ≥ 0`, `x ↦ exp (-s * x)` is integrable with respect to
`TauCeti.Probability.chiSquaredMeasure d`. -/
theorem integrable_exp_neg_mul_chiSquaredMeasure (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x))
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  have hmem : -s ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure_zero]
      trivial
    · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hd)]
      exact mem_Iio.mpr (by linarith)
  exact integrable_of_mem_integrableExpSet hmem

/-- Closed-form Laplace transform of the chi-squared distribution with `d : ℕ` degrees of freedom:
for every `s ≥ 0`, `∫ x, exp (-s * x) ∂chiSquaredMeasure d = (1 + 2 * s) ^ (-(d : ℝ) / 2)`. -/
theorem integral_exp_neg_mul_chiSquaredMeasure (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : ℝ, Real.exp (-s * x) ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)) =
      (1 + 2 * s) ^ (-(d : ℝ) / 2) := by
  have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) (t := -s)
    (by linarith)
  simpa only [mgf, id_eq, mul_neg, sub_neg_eq_add, neg_div] using hmgf

/-- **Weight uniqueness for finite chi-squared Laplace mixtures**: if two sequences
`w₁, w₂ : ℕ → ℝ` produce identical `(n + 1)`-term chi-squared Laplace sums for all `s, t ≥ 0`,
then `w₁ k = w₂ k` for all `k ≤ n`. -/
theorem eq_of_sum_laplace_chiSq_eq {n : ℕ} {w₁ w₂ : ℕ → ℝ}
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∑ k ∈ Finset.range (n + 1),
          w₁ k * (1 + 2 * s) ^ (-(k : ℝ) / 2) * (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2) =
        ∑ k ∈ Finset.range (n + 1),
          w₂ k * (1 + 2 * s) ^ (-(k : ℝ) / 2) * (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2)) :
    ∀ k ≤ n, w₁ k = w₂ k := by
  let p₁ : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (w₁ k) * Polynomial.X ^ k
  let p₂ : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (w₂ k) * Polynomial.X ^ k
  have hp_eval : ∀ (w : ℕ → ℝ) (u : ℝ),
      (∑ k ∈ Finset.range (n + 1), Polynomial.C (w k) * Polynomial.X ^ k).eval u =
        ∑ k ∈ Finset.range (n + 1), w k * u ^ k := fun w u ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp
  have heval : ∀ u ∈ Set.Ioc (0 : ℝ) 1, p₁.eval u = p₂.eval u := fun u ⟨hu_pos, hu_le⟩ ↦ by
    let s : ℝ := (u⁻¹ ^ 2 - 1) / 2
    have hs : 0 ≤ s := by
      have hsq : 1 ≤ u⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hu_pos).mpr hu_le); dsimp [s]; linarith
    have h12s : 1 + 2 * s = u ^ (-2 : ℝ) := by
      rw [show 1 + 2 * s = u⁻¹ ^ 2 by dsimp [s]; ring, Real.rpow_neg hu_pos.le,
        Real.rpow_two, inv_pow]
    have hpow : ∀ k : ℕ, (1 + 2 * s) ^ (-(k : ℝ) / 2) = u ^ k := fun k ↦ by
      rw [h12s, ← Real.rpow_mul hu_pos.le,
        show (-2 : ℝ) * (-(k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
    have hst := h s 0 hs le_rfl
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one, hpow] at hst
    simpa only [p₁, p₂, hp_eval] using hst
  have hp : p₁ = p₂ := Polynomial.eq_of_infinite_eval_eq p₁ p₂
    ((Set.Ioc_infinite zero_lt_one).mono fun _ hu ↦ heval _ hu)
  intro k hk
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  simpa [p₁, p₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hmem] using
    congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hp

end ProbabilityTheory

private lemma bdd_exp_neg_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ M : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖Real.exp (-s * a - t * b)‖ ≤ M :=
  ⟨1, fun a b ha hb ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith⟩

private lemma integral_exp_neg_chiSquared_prod (d₁ d₂ : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ p : ℝ × ℝ, Real.exp (-s * p.1 - t * p.2)
        ∂((TauCeti.Probability.chiSquaredMeasure (d₁ : ℝ)).prod
          (TauCeti.Probability.chiSquaredMeasure (d₂ : ℝ))) =
      (1 + 2 * s) ^ (-(d₁ : ℝ) / 2) * (1 + 2 * t) ^ (-(d₂ : ℝ) / 2) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d₁)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d₂)
  rw [show (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1 - t * p.2)) =
      fun p : ℝ × ℝ ↦ (fun x ↦ Real.exp (-s * x)) p.1 * (fun y ↦ Real.exp (-t * y)) p.2 by
    ext p; rw [sub_eq_add_neg, ← neg_mul, Real.exp_add]]
  exact (integral_prod_mul (fun x ↦ Real.exp (-s * x)) (fun y ↦ Real.exp (-t * y))).trans (by
    rw [ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure d₁ hs,
      ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure d₂ ht])

namespace MeasureTheory.Measure

private lemma integrable_continuousMap_on_compact {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] (g : C(K, ℝ)) : Integrable g ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  exact Integrable.of_bound g.continuous.aestronglyMeasurable C (ae_of_all _ fun z ↦ hC z trivial)

private lemma eq_of_subalgebra_integral_eq {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {ν₁ ν₂ : Measure K} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (A : Subalgebra ℝ C(K, ℝ)) (hsep : A.SeparatesPoints)
    (hA : ∀ g ∈ A, ∫ z : K, g z ∂ν₁ = ∫ z : K, g z ∂ν₂) : ν₁ = ν₂ := by
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hdiff_le : ∀ ε : ℝ, 0 < ε →
      |∫ z : K, f z ∂ν₁ - ∫ z : K, f z ∂ν₂| ≤ ε * (ν₁.real Set.univ + ν₂.real Set.univ) :=
    fun ε hε ↦ by
      obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
        A hsep f f.continuous ε hε
      have hbound : ∀ (ν : Measure K) [IsFiniteMeasure ν],
          |∫ z : K, (f z - (g : C(K, ℝ)) z) ∂ν| ≤ ε * ν.real Set.univ := fun ν _ ↦ by
        have hle : ∫ z : K, ‖f z - (g : C(K, ℝ)) z‖ ∂ν ≤ ∫ _ : K, ε ∂ν :=
          integral_mono ((f.integrable ν).sub (integrable_continuousMap_on_compact ν g.val)).norm
            (integrable_const ε) fun z ↦ by
              simpa only [Real.norm_eq_abs, abs_sub_comm] using (hg z).le
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans
          (hle.trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
      rw [show ∫ z : K, f z ∂ν₁ - ∫ z : K, f z ∂ν₂ =
          (∫ z : K, (f z - (g : C(K, ℝ)) z) ∂ν₁) - (∫ z : K, (f z - (g : C(K, ℝ)) z) ∂ν₂) by
        rw [integral_sub (f.integrable ν₁) (integrable_continuousMap_on_compact ν₁ g.val),
            integral_sub (f.integrable ν₂) (integrable_continuousMap_on_compact ν₂ g.val),
            hA g.val g.property]; ring]
      exact (abs_sub _ _).trans ((add_le_add (hbound ν₁) (hbound ν₂)).trans_eq (by ring))
  have hzero : |∫ z : K, f z ∂ν₁ - ∫ z : K, f z ∂ν₂| ≤ 0 := by
    let c : ℝ := ν₁.real Set.univ + ν₂.real Set.univ
    by_cases hc0 : c = 0
    · have h1 := hdiff_le 1 zero_lt_one
      rwa [show ν₁.real Set.univ + ν₂.real Set.univ = c from rfl, hc0, mul_zero] at h1
    · have hc_pos : 0 < c :=
        lt_of_le_of_ne (add_nonneg measureReal_nonneg measureReal_nonneg) (Ne.symm hc0)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      have hstep := hdiff_le (δ / c) (div_pos hδ hc_pos)
      rwa [show δ / c * (ν₁.real Set.univ + ν₂.real Set.univ) = δ by
        change δ / c * c = δ; exact div_mul_cancel₀ δ hc_pos.ne'] at hstep
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- **Bivariate Laplace transform uniqueness on `[0, ∞) × [0, ∞)`**: two finite Borel measures on
`ℝ × ℝ` supported on the nonnegative quadrant whose bivariate Laplace transforms agree for all
`s, t ≥ 0` are equal. -/
theorem eq_of_laplace_eq_nonneg_sq {μ₁ μ₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (h₁ : ∀ᵐ p ∂μ₁, 0 ≤ p.1 ∧ 0 ≤ p.2) (h₂ : ∀ᵐ p ∂μ₂, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hlap : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ p : ℝ × ℝ, Real.exp (-s * p.1 - t * p.2) ∂μ₁ =
        ∫ p : ℝ × ℝ, Real.exp (-s * p.1 - t * p.2) ∂μ₂) :
    μ₁ = μ₂ := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hKspace : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let ψ : ℝ × ℝ → K := fun p ↦
    ⟨(max 0 (min 1 (Real.exp (-p.1))), max 0 (min 1 (Real.exp (-p.2)))),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
       ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩⟩
  have hψ_meas : Measurable ψ := (by fun_prop : Continuous ψ).measurable
  have hψ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 →
      (ψ p : ℝ × ℝ) = (Real.exp (-p.1), Real.exp (-p.2)) := fun p hp ↦ by
    have h1 : Real.exp (-p.1) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.1)
    have h2 : Real.exp (-p.2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.2)
    ext <;> simp [ψ, min_eq_right h1, min_eq_right h2, (Real.exp_pos _).le]
  let ν₁ : Measure K := μ₁.map ψ; let ν₂ : Measure K := μ₂.map ψ
  let monom : ℕ → ℕ → C(K, ℝ) := fun p q ↦ ⟨fun z ↦ z.val.1 ^ p * z.val.2 ^ q, by fun_prop⟩
  let S : Submodule ℝ C(K, ℝ) := Submodule.span ℝ (Set.range fun pq : ℕ × ℕ ↦ monom pq.1 pq.2)
  have hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := fun f hf g hg ↦ by
    induction hf using Submodule.span_induction generalizing g with
    | mem _ hx =>
      obtain ⟨⟨p₁, q₁⟩, rfl⟩ := hx
      induction hg using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨⟨p₂, q₂⟩, rfl⟩ := hy
        exact Submodule.subset_span ⟨(p₁ + p₂, q₁ + q₂), by ext z; simp [monom, pow_add]; ring⟩
      | zero => simp [S.zero_mem]
      | add _ _ _ _ iha ihb => rw [mul_add]; exact S.add_mem iha ihb
      | smul r _ _ iha => rw [mul_smul_comm]; exact S.smul_mem r iha
    | zero => simp [S.zero_mem]
    | add _ _ _ _ iha ihb => rw [add_mul]; exact S.add_mem (iha g hg) (ihb g hg)
    | smul r _ _ iha => rw [smul_mul_assoc]; exact S.smul_mem r (iha g hg)
  let A : Subalgebra ℝ C(K, ℝ) :=
    { S with
      one_mem' := Submodule.subset_span ⟨(0, 0), by ext; simp [monom]⟩
      mul_mem' := fun hf hg ↦ hmul _ hf _ hg
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r (Submodule.subset_span ⟨(0, 0), by ext; simp [monom]⟩) }
  have hsep : A.SeparatesPoints := fun z₁ z₂ hne ↦ by
    have hne' : (z₁ : ℝ × ℝ) ≠ (z₂ : ℝ × ℝ) := fun h ↦ hne (Subtype.ext h)
    by_cases h1 : z₁.val.1 = z₂.val.1
    · exact ⟨monom 0 1, ⟨monom 0 1, Submodule.subset_span ⟨(0, 1), rfl⟩, rfl⟩,
        by simpa [monom] using fun h ↦ hne' (Prod.ext h1 h)⟩
    · exact ⟨monom 1 0, ⟨monom 1 0, Submodule.subset_span ⟨(1, 0), rfl⟩, rfl⟩,
        by simpa [monom] using h1⟩
  have hmonom_eq : ∀ p q : ℕ, ∫ z : K, monom p q z ∂ν₁ = ∫ z : K, monom p q z ∂ν₂ := fun p q ↦ by
    have hmap : ∀ (μ : Measure (ℝ × ℝ)), (∀ᵐ u ∂μ, 0 ≤ u.1 ∧ 0 ≤ u.2) →
        ∫ z : K, monom p q z ∂(μ.map ψ) =
          ∫ u : ℝ × ℝ, Real.exp (-(p : ℝ) * u.1 - (q : ℝ) * u.2) ∂μ := fun μ hμ ↦ by
      rw [integral_map hψ_meas.aemeasurable (monom p q).continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hμ] with u hu
      have hψu := hψ_nonneg u hu
      simp only [monom, ContinuousMap.coe_mk, congrArg Prod.fst hψu, congrArg Prod.snd hψu,
        ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hmap μ₁ h₁, hmap μ₂ h₂]; exact hlap p q (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hν_eq : ν₁ = ν₂ := eq_of_subalgebra_integral_eq A hsep fun g hg ↦ by
    change g ∈ S at hg
    induction hg using Submodule.span_induction with
    | mem _ hy => obtain ⟨⟨p, q⟩, rfl⟩ := hy; exact hmonom_eq p q
    | zero => simp
    | add a b _ _ iha ihb =>
      simp only [add_apply]
      rw [integral_add (integrable_continuousMap_on_compact ν₁ a)
            (integrable_continuousMap_on_compact ν₁ b),
          integral_add (integrable_continuousMap_on_compact ν₂ a)
            (integrable_continuousMap_on_compact ν₂ b), iha, ihb]
    | smul r a _ iha =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, iha]
  let θ : K → ℝ × ℝ := fun z ↦ (-Real.log z.val.1, -Real.log z.val.2)
  have hθ_meas : Measurable θ := (Real.measurable_log.comp (by fun_prop)).neg.prodMk
    (Real.measurable_log.comp (by fun_prop)).neg
  have hθψ : ∀ (μ : Measure (ℝ × ℝ)), (∀ᵐ u ∂μ, 0 ≤ u.1 ∧ 0 ≤ u.2) → θ ∘ ψ =ᵐ[μ] id :=
    fun μ hμ ↦ by
      filter_upwards [hμ] with u hu; have hψu := hψ_nonneg u hu
      simp [θ, congrArg Prod.fst hψu, congrArg Prod.snd hψu, Real.log_exp]
  rw [← Measure.map_id (μ := μ₁), ← Measure.map_congr (hθψ μ₁ h₁),
    ← Measure.map_map hθ_meas hψ_meas, show μ₁.map ψ = μ₂.map ψ from hν_eq,
    Measure.map_map hθ_meas hψ_meas, Measure.map_congr (hθψ μ₂ h₂), Measure.map_id]

end MeasureTheory.Measure

/-! ### 2. Existence, uniqueness, and definition of conic intrinsic volumes -/

namespace ProperCone

section ConicIntrinsicVolumeDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isCompact_simplex (m : ℕ) :
    IsCompact {w : Fin (m + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  let box : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hsub : {w : Fin (m + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ⊆ box := fun w ⟨hnn, hs⟩ i _ ↦
    ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans_eq hs⟩
  have hclosed : IsClosed {w : Fin (m + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [show {w : Fin (m + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} =
        (⋂ i : Fin (m + 1), {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} by ext w; simp]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma tendsto_laplace_of_tendsto_conicDist {C : ℕ → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun m ↦ conicDist (C m) C₀) atTop (nhds 0)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto
      (fun m ↦ ∫ z : E, Real.exp (-s * ‖(C m).proj z‖ ^ 2 - t * ‖(C m).polar.proj z‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E))
      atTop
      (nhds (∫ z : E, Real.exp (-s * ‖C₀.proj z‖ ^ 2 - t * ‖C₀.polar.proj z‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Eventually.of_forall fun i ↦ (Real.continuous_exp.comp
      ((continuous_const.mul ((C i).continuous_proj.norm.pow 2)).sub
        (continuous_const.mul ((C i).polar.continuous_proj.norm.pow 2)))).aestronglyMeasurable
  · refine Eventually.of_forall fun i ↦ ae_of_all _ fun z ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖(C i).proj z‖, sq_nonneg ‖(C i).polar.proj z‖]
  · refine ae_of_all _ fun z ↦ ?_
    have h1 := tendsto_proj_of_tendsto_conicDist h z
    have h2 := tendsto_polar_proj_of_tendsto_conicDist h z
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((h1.norm.pow 2).const_mul (-s)).sub ((h2.norm.pow 2).const_mul t))

private lemma laplace_poly_subseq_eq {C₀ : ProperCone ℝ E} {D : ℕ → ProperCone ℝ E}
    (hdist : Tendsto (fun m ↦ conicDist (D m) C₀) atTop (nhds 0))
    {v : ℕ → Fin (Module.finrank ℝ E + 1) → ℝ}
    (hlap_D : ∀ (m : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      ∫ z : E, Real.exp (-s * ‖(D m).proj z‖ ^ 2 - t * ‖(D m).polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∑ k : Fin (Module.finrank ℝ E + 1),
          v m k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
            (1 + 2 * t) ^ (-((Module.finrank ℝ E - (k : ℕ) : ℕ) : ℝ) / 2))
    {w : Fin (Module.finrank ℝ E + 1) → ℝ} (hw_lim : Tendsto v atTop (nhds w)) :
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ z : E, Real.exp (-s * ‖C₀.proj z‖ ^ 2 - t * ‖C₀.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∑ k : Fin (Module.finrank ℝ E + 1),
          w k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
            (1 + 2 * t) ^ (-((Module.finrank ℝ E - (k : ℕ) : ℕ) : ℝ) / 2) := fun s t hs ht ↦ by
  have hrhs : Tendsto
      (fun m ↦ ∑ k : Fin (Module.finrank ℝ E + 1), v m k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
        (1 + 2 * t) ^ (-((Module.finrank ℝ E - (k : ℕ) : ℕ) : ℝ) / 2)) atTop
      (nhds (∑ k : Fin (Module.finrank ℝ E + 1), w k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
        (1 + 2 * t) ^ (-((Module.finrank ℝ E - (k : ℕ) : ℕ) : ℝ) / 2))) :=
    tendsto_finsetSum Finset.univ fun k _ ↦
      (((tendsto_pi_nhds.mp hw_lim k).mul_const _).mul_const _)
  exact tendsto_nhds_unique (tendsto_laplace_of_tendsto_conicDist hdist hs ht)
    (hrhs.congr fun m ↦ (hlap_D m s t hs ht).symm)

/-- **Existence and uniqueness of conic intrinsic volume weights**: for every proper cone
`C : ProperCone ℝ E` in an `n`-dimensional real inner product space, there exists a unique
probability vector `w : Fin (n + 1) → ℝ` satisfying the bivariate chi-squared Laplace identity
for `‖C.proj z‖²` and `‖C.polar.proj z‖²` under `stdGaussian E`. -/
theorem existsUnique_conicIntrinsicVolume_weights (C : ProperCone ℝ E) :
    ∃! w : Fin (Module.finrank ℝ E + 1) → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ∫ z : E, Real.exp (-s * ‖C.proj z‖ ^ 2 - t * ‖C.polar.proj z‖ ^ 2)
            ∂(ProbabilityTheory.stdGaussian E) =
          ∑ k : Fin (Module.finrank ℝ E + 1),
            w k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
              (1 + 2 * t) ^ (-((Module.finrank ℝ E - (k : ℕ) : ℕ) : ℝ) / 2) := by
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨m, g, _, hdist⟩ := C.exists_seq_fgSpan_tendsto
  let hP : ∀ r : ℕ, (fgSpan (g r)).toPointedCone.FG := fun r ↦ fg_toPointedCone_fgSpan (g r)
  let v : ℕ → Fin (n + 1) → ℝ := fun r i ↦ PointedCone.FG.polyhedralIntrinsicVolume (hP r) i.val
  have hv_mem : ∀ r : ℕ, v r ∈ {w : Fin (n + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} :=
    fun r ↦ ⟨fun i ↦ PointedCone.FG.polyhedralIntrinsicVolume_nonneg (hP r) i.val, by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ PointedCone.FG.polyhedralIntrinsicVolume (hP r) k)]
      exact PointedCone.FG.sum_polyhedralIntrinsicVolume (hP r)⟩
  obtain ⟨w, ⟨hw_nn, hw_sum⟩, φ, hφ_mono, hw_lim⟩ := (isCompact_simplex n).tendsto_subseq hv_mem
  have hpoly : ∀ (r : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      ∫ z : E, Real.exp (-s * ‖(fgSpan (g (φ r))).proj z‖ ^ 2 -
          t * ‖(fgSpan (g (φ r))).polar.proj z‖ ^ 2) ∂(ProbabilityTheory.stdGaussian E) =
        ∑ k : Fin (n + 1), v (φ r) k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
          (1 + 2 * t) ^ (-((n - (k : ℕ) : ℕ) : ℝ) / 2) := fun r s t hs ht ↦ by
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1 - t * p.2)
    have hms := PointedCone.FG.polyhedral_master_steiner (hP (φ r)) (f := f) (by fun_prop)
      (bdd_exp_neg_sub hs ht)
    have hfg : ofFG (fgSpan (g (φ r))).toPointedCone (hP (φ r)) = fgSpan (g (φ r)) := by ext; rfl
    rw [hfg] at hms
    rw [hms, ← Fin.sum_univ_eq_sum_range (fun k ↦
      PointedCone.FG.polyhedralIntrinsicVolume (hP (φ r)) k *
        ∫ p : ℝ × ℝ, f p ∂((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
          (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ))))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_exp_neg_chiSquared_prod k.val (n - k.val) hs ht, mul_assoc]
  have hw_lap := laplace_poly_subseq_eq (hdist.comp hφ_mono.tendsto_atTop) hpoly hw_lim
  refine ⟨w, ⟨hw_nn, hw_sum, hw_lap⟩, ?_⟩
  rintro w' ⟨_, _, hw'_lap⟩
  let e₁ : ℕ → ℝ := fun k ↦ if h : k < n + 1 then w' ⟨k, h⟩ else 0
  let e₂ : ℕ → ℝ := fun k ↦ if h : k < n + 1 then w ⟨k, h⟩ else 0
  have heq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∑ k ∈ Finset.range (n + 1),
          e₁ k * (1 + 2 * s) ^ (-(k : ℝ) / 2) * (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2) =
        ∑ k ∈ Finset.range (n + 1),
          e₂ k * (1 + 2 * s) ^ (-(k : ℝ) / 2) * (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2) := by
    intro s t hs ht
    have hsum_e : ∀ (u : Fin (n + 1) → ℝ),
        (∑ k : Fin (n + 1), u k * (1 + 2 * s) ^ (-((k : ℕ) : ℝ) / 2) *
          (1 + 2 * t) ^ (-((n - (k : ℕ) : ℕ) : ℝ) / 2)) =
        ∑ k ∈ Finset.range (n + 1),
          (if h : k < n + 1 then u ⟨k, h⟩ else 0) * (1 + 2 * s) ^ (-(k : ℝ) / 2) *
            (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2) := fun u ↦ by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [← hsum_e w', ← hsum_e w, ← hw'_lap s t hs ht, ← hw_lap s t hs ht]
  have hcoeff := ProbabilityTheory.eq_of_sum_laplace_chiSq_eq heq
  funext i; have hi := hcoeff i.val (Nat.lt_succ_iff.mp i.isLt)
  dsimp [e₁, e₂] at hi; split_ifs at hi with h <;> [exact hi; exact absurd i.isLt h]

/-- The `k`-th **conic intrinsic volume** `v_k(C)` of a proper cone `C : ProperCone ℝ E` in a
finite-dimensional real inner product space, defined for `k ≤ Module.finrank ℝ E` as the unique
chi-squared mixture weight realizing the bivariate Laplace transform of
`(‖C.proj z‖², ‖C.polar.proj z‖²)` under `stdGaussian E`, and `0` for `k > Module.finrank ℝ E`. -/
noncomputable def conicIntrinsicVolume (C : ProperCone ℝ E) (k : ℕ) : ℝ :=
  if h : k ≤ Module.finrank ℝ E then
    C.existsUnique_conicIntrinsicVolume_weights.choose ⟨k, Nat.lt_succ_of_le h⟩
  else 0

/-- Definitional formula for `ProperCone.conicIntrinsicVolume`. -/
lemma conicIntrinsicVolume_def (C : ProperCone ℝ E) (k : ℕ) :
    C.conicIntrinsicVolume k = if h : k ≤ Module.finrank ℝ E then
      C.existsUnique_conicIntrinsicVolume_weights.choose ⟨k, Nat.lt_succ_of_le h⟩ else 0 := rfl

/-- Every conic intrinsic volume is nonnegative. -/
theorem conicIntrinsicVolume_nonneg (C : ProperCone ℝ E) (k : ℕ) :
    0 ≤ C.conicIntrinsicVolume k := by
  rw [conicIntrinsicVolume_def]; split_ifs with hk
  · exact C.existsUnique_conicIntrinsicVolume_weights.choose_spec.1.1 ⟨k, Nat.lt_succ_of_le hk⟩
  · exact le_rfl

/-- Above the ambient dimension `Module.finrank ℝ E`, every conic intrinsic volume vanishes. -/
theorem conicIntrinsicVolume_eq_zero_of_lt {C : ProperCone ℝ E} {k : ℕ}
    (hk : Module.finrank ℝ E < k) : C.conicIntrinsicVolume k = 0 := by
  rw [conicIntrinsicVolume_def, dite_eq_right (not_le_of_gt hk)]

/-- The conic intrinsic volumes of any proper cone `C : ProperCone ℝ E` sum to `1`. -/
theorem sum_conicIntrinsicVolume (C : ProperCone ℝ E) :
    ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), C.conicIntrinsicVolume k = 1 := by
  rw [← Fin.sum_univ_eq_sum_range, show ∑ k : Fin (Module.finrank ℝ E + 1),
      C.conicIntrinsicVolume k = ∑ k : Fin (Module.finrank ℝ E + 1),
        C.existsUnique_conicIntrinsicVolume_weights.choose k from Finset.sum_congr rfl fun k _ ↦
      by rw [conicIntrinsicVolume_def, dite_eq_left (Nat.lt_succ_iff.mp k.isLt)]]
  exact C.existsUnique_conicIntrinsicVolume_weights.choose_spec.1.2.1

/-- Every conic intrinsic volume is at most `1`. -/
theorem conicIntrinsicVolume_le_one (C : ProperCone ℝ E) (k : ℕ) :
    C.conicIntrinsicVolume k ≤ 1 := by
  by_cases hk : k ≤ Module.finrank ℝ E
  · exact (Finset.single_le_sum (fun j _ ↦ C.conicIntrinsicVolume_nonneg j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq C.sum_conicIntrinsicVolume
  · rw [conicIntrinsicVolume_eq_zero_of_lt (not_le.mp hk)]; exact zero_le_one

/-- Bivariate Laplace transform formula for `(‖C.proj z‖², ‖C.polar.proj z‖²)` under
`stdGaussian E` in terms of `ProperCone.conicIntrinsicVolume`. -/
theorem integral_exp_proj_polar_proj_stdGaussian (C : ProperCone ℝ E)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z : E, Real.exp (-s * ‖C.proj z‖ ^ 2 - t * ‖C.polar.proj z‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        C.conicIntrinsicVolume k * (1 + 2 * s) ^ (-(k : ℝ) / 2) *
          (1 + 2 * t) ^ (-((Module.finrank ℝ E - k : ℕ) : ℝ) / 2) := by
  rw [C.existsUnique_conicIntrinsicVolume_weights.choose_spec.1.2.2 s t hs ht,
    ← Fin.sum_univ_eq_sum_range (fun k ↦
      C.conicIntrinsicVolume k * (1 + 2 * s) ^ (-(k : ℝ) / 2) *
        (1 + 2 * t) ^ (-((Module.finrank ℝ E - k : ℕ) : ℝ) / 2))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [conicIntrinsicVolume_def, dite_eq_left (Nat.lt_succ_iff.mp k.isLt)]

/-- **Laplace uniqueness characterization** of `ProperCone.conicIntrinsicVolume`: any sequence
`w : ℕ → ℝ` matching the bivariate Laplace transform of `(‖C.proj z‖², ‖C.polar.proj z‖²)` under
`stdGaussian E` for all `s, t ≥ 0` agrees with `C.conicIntrinsicVolume` on `0, …, finrank ℝ E`. -/
theorem eq_conicIntrinsicVolume_of_laplace_eq (C : ProperCone ℝ E) {w : ℕ → ℝ}
    (hlap : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ z : E, Real.exp (-s * ‖C.proj z‖ ^ 2 - t * ‖C.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
          w k * (1 + 2 * s) ^ (-(k : ℝ) / 2) *
            (1 + 2 * t) ^ (-((Module.finrank ℝ E - k : ℕ) : ℝ) / 2)) :
    ∀ k ≤ Module.finrank ℝ E, w k = C.conicIntrinsicVolume k := by
  refine ProbabilityTheory.eq_of_sum_laplace_chiSq_eq fun s t hs ht ↦ ?_
  rw [← hlap s t hs ht, C.integral_exp_proj_polar_proj_stdGaussian hs ht]

end ConicIntrinsicVolumeDef

end ProperCone

/-! ### 3. Polyhedral agreement, invariance, continuity, polarity, subspaces, and products -/

namespace PointedCone

section PolyhedralAgreement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On every finitely generated pointed cone `P` with witness `hP : P.FG`, the general conic
intrinsic volume of `ProperCone.ofFG P hP` equals `PointedCone.FG.polyhedralIntrinsicVolume hP`. -/
theorem FG.conicIntrinsicVolume_ofFG {P : PointedCone ℝ E} (hP : P.FG) (k : ℕ) :
    (ProperCone.ofFG P hP).conicIntrinsicVolume k = FG.polyhedralIntrinsicVolume hP k := by
  by_cases hk : k ≤ Module.finrank ℝ E
  · symm
    refine (ProperCone.ofFG P hP).eq_conicIntrinsicVolume_of_laplace_eq (fun s t hs ht ↦ ?_) k hk
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1 - t * p.2)
    rw [FG.polyhedral_master_steiner hP (f := f) (by fun_prop) (bdd_exp_neg_sub hs ht)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_exp_neg_chiSquared_prod j (Module.finrank ℝ E - j) hs ht, mul_assoc]
  · rw [ProperCone.conicIntrinsicVolume_eq_zero_of_lt (not_le.mp hk),
      FG.polyhedralIntrinsicVolume_eq_zero_of_lt hP (not_le.mp hk)]

end PolyhedralAgreement

end PointedCone

namespace ProperCone

section FgSpanAgreement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any finite generator family `g : ι → E`, the general conic intrinsic volume of
`ProperCone.fgSpan g` agrees with `PointedCone.FG.polyhedralIntrinsicVolume`. -/
theorem conicIntrinsicVolume_fgSpan {ι : Type*} [Fintype ι] (g : ι → E) (k : ℕ) :
    (fgSpan g).conicIntrinsicVolume k =
      PointedCone.FG.polyhedralIntrinsicVolume (fg_toPointedCone_fgSpan g) k := by
  have hfg : ofFG (fgSpan g).toPointedCone (fg_toPointedCone_fgSpan g) = fgSpan g := by ext; rfl
  simpa [hfg] using PointedCone.FG.conicIntrinsicVolume_ofFG (fg_toPointedCone_fgSpan g) k

end FgSpanAgreement

section LinearIsometryEquivInvariance

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma mem_map_linearIsometryEquiv_iff (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) (y : F) :
    y ∈ C.map (e : E →L[ℝ] F) ↔ e.symm y ∈ C := by
  have hcl : IsClosed (e '' (C : Set E)) :=
    e.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp C.isClosed
  have himg : (C.toPointedCone.map ((e : E →L[ℝ] F) : E →ₗ[ℝ] F) : Set F) = e '' (C : Set E) := rfl
  rw [mem_map, PointedCone.mem_closure, himg, hcl.closure_eq]
  exact ⟨fun ⟨x, hx, hxw⟩ ↦ by simpa [← hxw] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma polar_map_linearIsometryEquiv [CompleteSpace E] [CompleteSpace F]
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) :
    (C.map (e : E →L[ℝ] F)).polar = C.polar.map (e : E →L[ℝ] F) := by
  ext w; rw [mem_polar_iff, mem_map_linearIsometryEquiv_iff, mem_polar_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have h1 := h (e x) (by rw [mem_map_linearIsometryEquiv_iff, e.symm_apply_apply]; exact hx)
    rwa [← e.apply_symm_apply w, e.inner_map_map] at h1
  · rw [mem_map_linearIsometryEquiv_iff] at hy
    have h1 := h (e.symm y) hy; rwa [e.symm.inner_map_map] at h1

private lemma proj_map_linearIsometryEquiv [CompleteSpace E] [CompleteSpace F]
    (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F) (z : E) :
    (C.map (e : E →L[ℝ] F)).proj (e z) = e (C.proj z) := by
  symm; rw [eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_map_linearIsometryEquiv_iff, e.symm_apply_apply]; exact C.proj_mem z
  · rw [← e.map_sub, e.inner_map_map, C.inner_sub_proj_self z]
  · rw [polar_map_linearIsometryEquiv, mem_map_linearIsometryEquiv_iff, ← e.map_sub,
      e.symm_apply_apply]
    exact C.sub_proj_mem_polar z

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Orthogonal invariance**: pushing a proper cone forward along a linear isometric equivalence
`e : E ≃ₗᵢ[ℝ] F` preserves all conic intrinsic volumes. -/
theorem conicIntrinsicVolume_map_linearIsometryEquiv (C : ProperCone ℝ E) (e : E ≃ₗᵢ[ℝ] F)
    (k : ℕ) : (C.map (e : E →L[ℝ] F)).conicIntrinsicVolume k = C.conicIntrinsicVolume k := by
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := e.toLinearEquiv.finrank_eq.symm
  by_cases hk : k ≤ Module.finrank ℝ E
  · symm
    refine (C.map (e : E →L[ℝ] F)).eq_conicIntrinsicVolume_of_laplace_eq
      (fun s t hs ht ↦ ?_) k (hdim ▸ hk)
    rw [← ProbabilityTheory.stdGaussian_map e,
      integral_map e.continuous.measurable.aemeasurable (f := fun z : F ↦
        Real.exp (-s * ‖(C.map (e : E →L[ℝ] F)).proj z‖ ^ 2 -
          t * ‖(C.map (e : E →L[ℝ] F)).polar.proj z‖ ^ 2))
        (by exact (Real.continuous_exp.comp
          (((continuous_const (y := -s)).mul
              ((C.map (e : E →L[ℝ] F)).continuous_proj.norm.pow 2)).sub
            ((continuous_const (y := t)).mul
              ((C.map (e : E →L[ℝ] F)).polar.continuous_proj.norm.pow 2)))).aestronglyMeasurable)]
    have hint : ∫ z : E, Real.exp (-s * ‖(C.map (e : E →L[ℝ] F)).proj (e z)‖ ^ 2 -
          t * ‖(C.map (e : E →L[ℝ] F)).polar.proj (e z)‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∫ z : E, Real.exp (-s * ‖C.proj z‖ ^ 2 - t * ‖C.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        rw [proj_map_linearIsometryEquiv, polar_map_linearIsometryEquiv,
          proj_map_linearIsometryEquiv, e.norm_map, e.norm_map])
    rw [hint, C.integral_exp_proj_polar_proj_stdGaussian hs ht, hdim]
  · have hlt := not_le.mp hk
    rw [conicIntrinsicVolume_eq_zero_of_lt (hdim ▸ hlt), conicIntrinsicVolume_eq_zero_of_lt hlt]

/-- Pulling a proper cone back along a linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` preserves
all conic intrinsic volumes. -/
theorem conicIntrinsicVolume_comap_linearIsometryEquiv (C : ProperCone ℝ F) (e : E ≃ₗᵢ[ℝ] F)
    (k : ℕ) : (C.comap (e : E →L[ℝ] F)).conicIntrinsicVolume k = C.conicIntrinsicVolume k := by
  have hmap : C.comap (e : E →L[ℝ] F) = C.map (e.symm : F →L[ℝ] E) := by
    ext x; rw [mem_map_linearIsometryEquiv_iff, e.symm_symm, mem_comap]; rfl
  rw [hmap]; exact conicIntrinsicVolume_map_linearIsometryEquiv C e.symm k

end LinearIsometryEquivInvariance

section ContinuityAndPolarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def coneOfBall (K : Set.range (ballBody (E := E))) : ProperCone ℝ E :=
  K.property.choose

private lemma ballBody_coneOfBall (K : Set.range (ballBody (E := E))) :
    (coneOfBall K).ballBody = K.val := K.property.choose_spec

private lemma coneOfBall_ballBody (C : ProperCone ℝ E) :
    coneOfBall ⟨C.ballBody, C, rfl⟩ = C :=
  ballBody_injective (ballBody_coneOfBall ⟨C.ballBody, C, rfl⟩)

variable [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_seq_conicIntrinsicVolume_of_tendsto_conicDist
    {D : ℕ → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun m ↦ conicDist (D m) C₀) atTop (nhds 0)) (k : ℕ) :
    Tendsto (fun m ↦ (D m).conicIntrinsicVolume k) atTop (nhds (C₀.conicIntrinsicVolume k)) := by
  let n : ℕ := Module.finrank ℝ E
  by_cases hk : k ≤ n
  · refine Filter.tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    let v : ℕ → Fin (n + 1) → ℝ := fun m j ↦ (D (φ m)).conicIntrinsicVolume j.val
    have hv_mem : ∀ m : ℕ, v m ∈ {w : Fin (n + 1) → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1} :=
      fun m ↦ ⟨fun j ↦ (D (φ m)).conicIntrinsicVolume_nonneg j.val, by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (D (φ m)).conicIntrinsicVolume j)]
        exact (D (φ m)).sum_conicIntrinsicVolume⟩
    obtain ⟨w, ⟨_, _⟩, ψ, hψ_mono, hψ_lim⟩ := (isCompact_simplex n).tendsto_subseq hv_mem
    let ew : ℕ → ℝ := fun j ↦ if hj : j < n + 1 then w ⟨j, hj⟩ else 0
    have hD_lap : ∀ (m : ℕ) (s t : ℝ), 0 ≤ s → 0 ≤ t →
        ∫ z : E, Real.exp (-s * ‖(D (φ (ψ m))).proj z‖ ^ 2 -
            t * ‖(D (φ (ψ m))).polar.proj z‖ ^ 2) ∂(ProbabilityTheory.stdGaussian E) =
          ∑ j : Fin (n + 1), (v ∘ ψ) m j * (1 + 2 * s) ^ (-((j : ℕ) : ℝ) / 2) *
            (1 + 2 * t) ^ (-((n - (j : ℕ) : ℕ) : ℝ) / 2) := fun m s t hs ht ↦ by
      rw [(D (φ (ψ m))).integral_exp_proj_polar_proj_stdGaussian hs ht, ← Fin.sum_univ_eq_sum_range]
      rfl
    have hlap_w_fin := laplace_poly_subseq_eq ((h.comp hφ).comp hψ_mono.tendsto_atTop)
      hD_lap hψ_lim
    have hlap_w : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ∫ z : E, Real.exp (-s * ‖C₀.proj z‖ ^ 2 - t * ‖C₀.polar.proj z‖ ^ 2)
            ∂(ProbabilityTheory.stdGaussian E) =
          ∑ j ∈ Finset.range (n + 1), ew j * (1 + 2 * s) ^ (-(j : ℝ) / 2) *
            (1 + 2 * t) ^ (-((n - j : ℕ) : ℝ) / 2) := fun s t hs ht ↦ by
      rw [hlap_w_fin s t hs ht, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [ew]; split_ifs with hlt <;> [rfl; exact absurd j.isLt hlt]
    have hw_eq := C₀.eq_conicIntrinsicVolume_of_laplace_eq hlap_w k hk
    have hewk : ew k = w ⟨k, Nat.lt_succ_of_le hk⟩ := dite_eq_left (Nat.lt_succ_of_le hk)
    have hk_lim := tendsto_pi_nhds.mp hψ_lim ⟨k, Nat.lt_succ_of_le hk⟩
    exact ⟨ψ, by rwa [← hewk, hw_eq] at hk_lim⟩
  · simp only [conicIntrinsicVolume_eq_zero_of_lt (not_le.mp hk)]; exact tendsto_const_nhds

/-- **Continuity in the conic Hausdorff metric**: along any filter `l` where
`conicDist (C i) C₀ → 0`, each conic intrinsic volume `(C i).conicIntrinsicVolume k` converges
to `C₀.conicIntrinsicVolume k`. -/
theorem tendsto_conicIntrinsicVolume_of_tendsto_conicDist {ι : Type*} {l : Filter ι}
    {C : ι → ProperCone ℝ E} {C₀ : ProperCone ℝ E}
    (h : Tendsto (fun i ↦ conicDist (C i) C₀) l (nhds 0)) (k : ℕ) :
    Tendsto (fun i ↦ (C i).conicIntrinsicVolume k) l (nhds (C₀.conicIntrinsicVolume k)) := by
  let S := Set.range (ballBody (E := E))
  let g : S → ℝ := fun K ↦ (coneOfBall K).conicIntrinsicVolume k
  let K₀ : S := ⟨C₀.ballBody, C₀, rfl⟩
  have hcont : ContinuousAt g K₀ := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hns_val : Tendsto (fun m ↦ (ns m).val) atTop (nhds C₀.ballBody) :=
      (continuous_subtypeVal.tendsto K₀).comp hns
    have hns_dist : Tendsto (fun m ↦ conicDist (coneOfBall (ns m)) C₀) atTop (nhds 0) := by
      rw [conicDist_tendsto_iff_tendsto_ballBody]; simpa [ballBody_coneOfBall] using hns_val
    exact ⟨id, by simpa [g, K₀, coneOfBall_ballBody] using
      tendsto_seq_conicIntrinsicVolume_of_tendsto_conicDist hns_dist k⟩
  have hball : Tendsto (fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) l (nhds K₀) :=
    tendsto_subtype_rng.mpr (conicDist_tendsto_iff_tendsto_ballBody.mp h)
  have hcomp :
      (g ∘ fun i ↦ (⟨(C i).ballBody, C i, rfl⟩ : S)) = fun i ↦ (C i).conicIntrinsicVolume k :=
    funext fun i ↦ by dsimp [g]; rw [coneOfBall_ballBody]
  simpa only [hcomp, g, K₀, coneOfBall_ballBody] using hcont.tendsto.comp hball

/-- **Gauss–Bonnet / polarity duality**: for every proper cone `C : ProperCone ℝ E` and
`k ≤ Module.finrank ℝ E`,
`C.polar.conicIntrinsicVolume k = C.conicIntrinsicVolume (Module.finrank ℝ E - k)`. -/
theorem conicIntrinsicVolume_polar (C : ProperCone ℝ E) {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    C.polar.conicIntrinsicVolume k = C.conicIntrinsicVolume (Module.finrank ℝ E - k) := by
  let n : ℕ := Module.finrank ℝ E
  let w : ℕ → ℝ := fun j ↦ if j ≤ n then C.conicIntrinsicVolume (n - j) else 0
  have hlap : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∫ z : E, Real.exp (-s * ‖C.polar.proj z‖ ^ 2 - t * ‖C.polar.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∑ j ∈ Finset.range (n + 1),
          w j * (1 + 2 * s) ^ (-(j : ℝ) / 2) * (1 + 2 * t) ^ (-((n - j : ℕ) : ℝ) / 2) := by
    intro s t hs ht
    have heq : ∫ z : E, Real.exp (-s * ‖C.polar.proj z‖ ^ 2 - t * ‖C.polar.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) =
        ∫ z : E, Real.exp (-t * ‖C.proj z‖ ^ 2 - s * ‖C.polar.proj z‖ ^ 2)
          ∂(ProbabilityTheory.stdGaussian E) :=
      integral_congr_ae (ae_of_all _ fun z ↦ by rw [C.polar_polar, Real.exp_eq_exp]; ring)
    rw [heq, C.integral_exp_proj_polar_proj_stdGaussian ht hs, ← Finset.sum_range_reflect (fun j ↦
      w j * (1 + 2 * s) ^ (-(j : ℝ) / 2) * (1 + 2 * t) ^ (-((n - j : ℕ) : ℝ) / 2)) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hj_le,
      show w (n - j) = C.conicIntrinsicVolume j by simp [w, Nat.sub_sub_self hj_le]]; ring
  have hres := C.polar.eq_conicIntrinsicVolume_of_laplace_eq hlap k hk
  dsimp [w] at hres; rw [ite_eq_left hk] at hres; exact hres.symm

end ContinuityAndPolarity

section SubspaceAndProdLp

section SubmoduleDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Promotes a linear subspace `L : Submodule ℝ E` in a finite-dimensional real normed space to a
`ProperCone ℝ E`. -/
def ofSubmodule (L : Submodule ℝ E) : ProperCone ℝ E where
  toSubmodule := PointedCone.ofSubmodule L
  isClosed' := by simpa using L.isClosed_of_finiteDimensional

/-- Definitional equality for `ProperCone.ofSubmodule`. -/
lemma ofSubmodule_def (L : Submodule ℝ E) :
    ofSubmodule L = ⟨PointedCone.ofSubmodule L, by simpa using L.isClosed_of_finiteDimensional⟩ :=
  rfl

/-- Underlying set coercion of `ProperCone.ofSubmodule L` equals `(L : Set E)`. -/
@[simp, grind =] lemma coe_ofSubmodule (L : Submodule ℝ E) :
    (ofSubmodule L : Set E) = (L : Set E) := rfl

/-- Membership in `ProperCone.ofSubmodule L` agrees with membership in `L`. -/
@[simp, grind =] lemma mem_ofSubmodule_iff {L : Submodule ℝ E} {x : E} :
    x ∈ ofSubmodule L ↔ x ∈ L := .rfl

end SubmoduleDef

section SubmoduleDualProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polar cone of a linear subspace `ofSubmodule L` is `ofSubmodule Lᗮ`. -/
@[simp] theorem polar_ofSubmodule (L : Submodule ℝ E) :
    (ofSubmodule L).polar = ofSubmodule Lᗮ := by
  ext y; rw [mem_polar_iff, mem_ofSubmodule_iff, Submodule.mem_orthogonal']
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ by rw [real_inner_comm]; exact (h x hx).le⟩
  have h1 := h x hx; have h2 := h (-x) (L.neg_mem hx)
  rw [inner_neg_left] at h2; rw [real_inner_comm]; linarith

/-- Metric projection onto `ofSubmodule L` coincides with orthogonal projection
`L.starProjection`. -/
@[simp] theorem ofSubmodule_proj (L : Submodule ℝ E) :
    (ofSubmodule L).proj = L.starProjection := by
  ext z; rw [eq_comm, eq_proj_iff]
  refine ⟨mem_ofSubmodule_iff.mpr (L.starProjection_apply_mem z),
    L.starProjection_inner_eq_zero z _ (L.starProjection_apply_mem z), ?_⟩
  rw [polar_ofSubmodule, mem_ofSubmodule_iff]; exact L.sub_starProjection_mem_orthogonal z

end SubmoduleDualProj

section SubmoduleIntrinsicVolume

private lemma stdGaussian_integral_exp_neg_norm_sq (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ x : V, Real.exp (-u * ‖x‖ ^ 2) ∂(ProbabilityTheory.stdGaussian V) =
      (1 + 2 * u) ^ (-(Module.finrank ℝ V : ℝ) / 2) := by
  rw [← ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure (Module.finrank ℝ V) hu,
    ← TauCeti.Probability.stdGaussian_map_norm_sq V, integral_map (by fun_prop) (by fun_prop)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Conic intrinsic volumes of a linear subspace `L : Submodule ℝ E`: `v_k(L) = 1` if
`k = Module.finrank ℝ L` and `0` otherwise. -/
theorem conicIntrinsicVolume_ofSubmodule (L : Submodule ℝ E) (k : ℕ) :
    (ofSubmodule L).conicIntrinsicVolume k = if k = Module.finrank ℝ L then 1 else 0 := by
  let d : ℕ := Module.finrank ℝ L; let n : ℕ := Module.finrank ℝ E
  have hd_le : d ≤ n := Submodule.finrank_le L
  by_cases hk : k ≤ n
  · symm
    refine (ofSubmodule L).eq_conicIntrinsicVolume_of_laplace_eq
      (w := fun j ↦ if j = d then 1 else 0) (fun s t hs ht ↦ ?_) k hk
    have hint_rewrite :
        ∫ z : E, Real.exp (-s * ‖(ofSubmodule L).proj z‖ ^ 2 -
            t * ‖(ofSubmodule L).polar.proj z‖ ^ 2) ∂(ProbabilityTheory.stdGaussian E) =
          ∫ p : ↥L × ↥Lᗮ, (fun x : ↥L ↦ Real.exp (-s * ‖x‖ ^ 2)) p.1 *
              (fun y : ↥Lᗮ ↦ Real.exp (-t * ‖y‖ ^ 2)) p.2
            ∂((ProbabilityTheory.stdGaussian ↥L).prod (ProbabilityTheory.stdGaussian ↥Lᗮ)) := by
      rw [← Submodule.map_orthogonalProjectionOnto_pair_stdGaussian L,
        integral_map (L.orthogonalProjectionOnto.continuous.prodMk
          Lᗮ.orthogonalProjectionOnto.continuous).measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [ofSubmodule_proj, polar_ofSubmodule, sub_eq_add_neg, ← neg_mul, Real.exp_add]
      rw [← Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe, Submodule.norm_coe]
    have hsum_d : ∑ j ∈ Finset.range (n + 1), (if j = d then (1 : ℝ) else 0) *
        (1 + 2 * s) ^ (-(j : ℝ) / 2) * (1 + 2 * t) ^ (-((n - j : ℕ) : ℝ) / 2) =
        (1 + 2 * s) ^ (-(d : ℝ) / 2) * (1 + 2 * t) ^ (-((n - d : ℕ) : ℝ) / 2) := by
      rw [Finset.sum_eq_single d (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le))))]; simp
    have hdim_orth : Module.finrank ℝ ↥Lᗮ = n - d := by
      have hadd := L.finrank_add_finrank_orthogonal; omega
    rw [hint_rewrite]
    exact (integral_prod_mul (fun x : ↥L ↦ Real.exp (-s * ‖x‖ ^ 2))
      (fun y : ↥Lᗮ ↦ Real.exp (-t * ‖y‖ ^ 2))).trans (by
        rw [stdGaussian_integral_exp_neg_norm_sq ↥L hs,
          stdGaussian_integral_exp_neg_norm_sq ↥Lᗮ ht, hsum_d, hdim_orth])
  · rw [conicIntrinsicVolume_eq_zero_of_lt (not_le.mp hk), ite_eq_right (by omega)]

/-- The zero cone `⊥` has conic intrinsic volumes `v_0(⊥) = 1` and `v_k(⊥) = 0` for `k ≠ 0`. -/
@[simp] theorem conicIntrinsicVolume_bot (k : ℕ) :
    (⊥ : ProperCone ℝ E).conicIntrinsicVolume k = if k = 0 then 1 else 0 := by
  have hbot : (⊥ : ProperCone ℝ E) = ofSubmodule ⊥ := by ext x; rfl
  rw [hbot, conicIntrinsicVolume_ofSubmodule, finrank_bot]

/-- The total cone `⊤` has conic intrinsic volumes `v_n(⊤) = 1` (for `n = Module.finrank ℝ E`)
and `v_k(⊤) = 0` for `k ≠ n`. -/
@[simp] theorem conicIntrinsicVolume_top (k : ℕ) :
    (⊤ : ProperCone ℝ E).conicIntrinsicVolume k = if k = Module.finrank ℝ E then 1 else 0 := by
  have htop : (⊤ : ProperCone ℝ E) = ofSubmodule ⊤ := by ext x; rfl
  rw [htop, conicIntrinsicVolume_ofSubmodule, finrank_top]

end SubmoduleIntrinsicVolume

section ProdLp

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The polar cone of an $L^2$ direct product `C₁.prodLp C₂` is `C₁.polar.prodLp C₂.polar`. -/
@[simp] theorem polar_prodLp [CompleteSpace E₁] [CompleteSpace E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂) :
    (C₁.prodLp C₂).polar = C₁.polar.prodLp C₂.polar := by
  ext z; simp only [mem_polar_iff, mem_prodLp_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h₁, h₂⟩ w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  · simpa [WithLp.prod_inner_apply] using h (WithLp.toLp 2 (x, (0 : E₂))) ⟨hx, C₂.zero_mem⟩
  · simpa [WithLp.prod_inner_apply] using h (WithLp.toLp 2 ((0 : E₁), y)) ⟨C₁.zero_mem, hy⟩
  · rw [WithLp.prod_inner_apply]; exact add_nonpos (h₁ _ hw₁) (h₂ _ hw₂)

/-- Metric projection onto `C₁.prodLp C₂` splits coordinatewise as
`WithLp.toLp 2 (C₁.proj z.fst, C₂.proj z.snd)`. -/
theorem prodLp_proj [CompleteSpace E₁] [CompleteSpace E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂) (z : WithLp 2 (E₁ × E₂)) :
    (C₁.prodLp C₂).proj z = WithLp.toLp 2 (C₁.proj z.fst, C₂.proj z.snd) := by
  symm; rw [eq_proj_iff]
  refine ⟨⟨C₁.proj_mem z.fst, C₂.proj_mem z.snd⟩, ?_, ?_⟩
  · rw [WithLp.prod_inner_apply]; simp [C₁.inner_sub_proj_self z.fst, C₂.inner_sub_proj_self z.snd]
  · rw [polar_prodLp, mem_prodLp_iff]
    exact ⟨C₁.sub_proj_mem_polar z.fst, C₂.sub_proj_mem_polar z.snd⟩

end ProdLp

section ProdLpIntrinsicVolume

private lemma prod_chiSq_laplace_sum (n₁ n₂ : ℕ) (v₁ v₂ : ℕ → ℝ)
    (hv₁ : ∀ i, n₁ < i → v₁ i = 0) (hv₂ : ∀ j, n₂ < j → v₂ j = 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∑ i ∈ Finset.range (n₁ + 1),
        v₁ i * (1 + 2 * s) ^ (-(i : ℝ) / 2) * (1 + 2 * t) ^ (-((n₁ - i : ℕ) : ℝ) / 2)) *
      (∑ j ∈ Finset.range (n₂ + 1),
        v₂ j * (1 + 2 * s) ^ (-(j : ℝ) / 2) * (1 + 2 * t) ^ (-((n₂ - j : ℕ) : ℝ) / 2)) =
      ∑ m ∈ Finset.range (n₁ + n₂ + 1),
        (∑ i ∈ Finset.range (m + 1), v₁ i * v₂ (m - i)) *
          (1 + 2 * s) ^ (-(m : ℝ) / 2) * (1 + 2 * t) ^ (-((n₁ + n₂ - m : ℕ) : ℝ) / 2) := by
  let A : ℕ → ℕ → ℝ := fun d k ↦
    (1 + 2 * s) ^ (-(k : ℝ) / 2) * (1 + 2 * t) ^ (-((d - k : ℕ) : ℝ) / 2)
  have hfactor : ∀ (a b : ℕ), a ≤ n₁ → b ≤ n₂ → A n₁ a * A n₂ b = A (n₁ + n₂) (a + b) :=
    fun a b ha hb ↦ by
      have hsub : ((n₁ - a : ℕ) : ℝ) + ((n₂ - b : ℕ) : ℝ) = ((n₁ + n₂ - (a + b) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n₁ - a) + (n₂ - b) = n₁ + n₂ - (a + b))
      calc A n₁ a * A n₂ b
          = ((1 + 2 * s) ^ (-(a : ℝ) / 2) * (1 + 2 * s) ^ (-(b : ℝ) / 2)) *
              ((1 + 2 * t) ^ (-((n₁ - a : ℕ) : ℝ) / 2) *
                (1 + 2 * t) ^ (-((n₂ - b : ℕ) : ℝ) / 2)) := by dsimp [A]; ring
        _ = (1 + 2 * s) ^ (-(a : ℝ) / 2 + -(b : ℝ) / 2) *
              (1 + 2 * t) ^ (-((n₁ - a : ℕ) : ℝ) / 2 + -((n₂ - b : ℕ) : ℝ) / 2) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        _ = A (n₁ + n₂) (a + b) := by
              dsimp [A]; congr 2 <;> [push_cast; rw [← hsub]] <;> ring
  simp only [mul_assoc]
  change (∑ i ∈ Finset.range (n₁ + 1), v₁ i * A n₁ i) *
      (∑ j ∈ Finset.range (n₂ + 1), v₂ j * A n₂ j) =
    ∑ m ∈ Finset.range (n₁ + n₂ + 1),
      (∑ i ∈ Finset.range (m + 1), v₁ i * v₂ (m - i)) * A (n₁ + n₂) m
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    show ∑ p ∈ Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1),
        (v₁ p.1 * A n₁ p.1) * (v₂ p.2 * A n₂ p.2) =
      ∑ p ∈ Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1),
        (v₁ p.1 * v₂ p.2) * (A n₁ p.1 * A n₂ p.2) from Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1))
      (t := Finset.range (n₁ + n₂ + 1)) (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
      (fun p hp ↦ Finset.mem_range.mpr (by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        have hi := Finset.mem_range.mp h1; have hj := Finset.mem_range.mp h2; omega))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm :
      ∑ p ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter (fun p ↦ p.1 + p.2 = m),
          (v₁ p.1 * v₂ p.2) * (A n₁ p.1 * A n₂ p.2) =
        (∑ p ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter (fun p ↦ p.1 + p.2 = m),
          v₁ p.1 * v₂ p.2) * A (n₁ + n₂) m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    rw [hfactor p.1 p.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)), hp_sum]
  have hbij :
      ∑ p ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).filter (fun p ↦ p.1 + p.2 = m),
          v₁ p.1 * v₂ p.2 =
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ i ≤ n₁ ∧ m - i ≤ n₂), v₁ i * v₂ (m - i) := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        obtain ⟨hp_prod, hp_sum⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
        have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
        have hs₁ := (Finset.mem_filter.mp hp₁).2; have hs₂ := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h12 (by omega))
      (fun i hi ↦ by
        obtain ⟨hi_r, hi1, hi2⟩ := Finset.mem_filter.mp hi
        have him := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
        exact ⟨(i, m - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi1),
           Finset.mem_range.mpr (Nat.lt_succ_of_le hi2)⟩, by omega⟩, rfl⟩)
      (fun p hp ↦ by have hp_sum := (Finset.mem_filter.mp hp).2; rw [show m - p.1 = p.2 by omega])
  have hrest :
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬(i ≤ n₁ ∧ m - i ≤ n₂)),
          v₁ i * v₂ (m - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with hi1 | hi2 <;> [rw [hv₁ i hi1, zero_mul]; rw [hv₂ (m - i) hi2, mul_zero]]
  rw [hterm, hbij, ← add_zero (∑ i ∈ (Finset.range (m + 1)).filter
      (fun i ↦ i ≤ n₁ ∧ m - i ≤ n₂), v₁ i * v₂ (m - i)), ← hrest,
    Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i ↦ i ≤ n₁ ∧ m - i ≤ n₂)]

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [MeasurableSpace (WithLp 2 (E₁ × E₂))] [BorelSpace (WithLp 2 (E₁ × E₂))]

private lemma map_pair_stdGaussian_withLp :
    (ProbabilityTheory.stdGaussian (WithLp 2 (E₁ × E₂))).map (fun z ↦ (z.fst, z.snd)) =
      (ProbabilityTheory.stdGaussian E₁).prod (ProbabilityTheory.stdGaussian E₂) := by
  let E := WithLp 2 (E₁ × E₂)
  let K : Submodule ℝ E := LinearMap.ker (WithLp.sndₗ 2 ℝ E₁ E₂)
  have hmem_K : ∀ z : E, z ∈ K ↔ z.snd = 0 := fun z ↦ by simp [K, LinearMap.mem_ker]; rfl
  have hmem_Korth : ∀ z : E, z ∈ Kᗮ ↔ z.fst = 0 := fun z ↦ by
    rw [Submodule.mem_orthogonal']
    refine ⟨fun h ↦ ?_, fun hz0 w hw ↦ ?_⟩
    · have h0 := h (WithLp.toLp 2 (z.fst, 0)) ((hmem_K _).mpr rfl)
      rw [WithLp.prod_inner_apply] at h0
      simp only [inner_zero_right, add_zero, WithLp.ofLp_fst, real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, hz0, (hmem_K w).mp hw, inner_zero_left,
        inner_zero_right, add_zero]
  have hproj_K : ∀ z : E, (K.orthogonalProjectionOnto z : E) = WithLp.toLp 2 (z.fst, 0) :=
    fun z ↦ (Submodule.coe_orthogonalProjectionOnto_apply K z).trans
      (K.eq_starProjection_of_mem_orthogonal' ((hmem_K _).mpr rfl)
        ((hmem_Korth (WithLp.toLp 2 (0, z.snd))).mpr rfl)
        ((WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext (add_zero _).symm (zero_add _).symm)))
  have hproj_Korth : ∀ z : E, (Kᗮ.orthogonalProjectionOnto z : E) = WithLp.toLp 2 (0, z.snd) :=
    fun z ↦ by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, K.starProjection_orthogonal_val,
        ← Submodule.coe_orthogonalProjectionOnto_apply, hproj_K z]
      exact (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext (sub_self _) (sub_zero _))
  let e₁ : ↥K ≃ₗᵢ[ℝ] E₁ :=
    { toFun := fun x ↦ x.val.fst, invFun := fun u ↦ ⟨WithLp.toLp 2 (u, 0), (hmem_K _).mpr rfl⟩
      left_inv := fun x ↦ Subtype.ext ((WithLp.equiv 2 (E₁ × E₂)).injective
        (Prod.ext rfl ((hmem_K x.val).mp x.property).symm))
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        change ‖x.val.fst‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe x,
          WithLp.prod_norm_sq_eq_of_L2,
              (hmem_K x.val).mp x.property, norm_zero, zero_pow two_ne_zero,
          add_zero] }
  let e₂ : ↥Kᗮ ≃ₗᵢ[ℝ] E₂ :=
    { toFun := fun y ↦ y.val.snd, invFun := fun v ↦ ⟨WithLp.toLp 2 (0, v), (hmem_Korth _).mpr rfl⟩
      left_inv := fun y ↦ Subtype.ext ((WithLp.equiv 2 (E₁ × E₂)).injective
        (Prod.ext ((hmem_Korth y.val).mp y.property).symm rfl))
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      norm_map' := fun y ↦ by
        change ‖y.val.snd‖ = ‖y‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe y,
          WithLp.prod_norm_sq_eq_of_L2,
              (hmem_Korth y.val).mp y.property, norm_zero, zero_pow two_ne_zero,
          zero_add] }
  have hcomp : (fun z : E ↦ (z.fst, z.snd)) = Prod.map e₁ e₂ ∘
      (fun z : E ↦ (K.orthogonalProjectionOnto z, Kᗮ.orthogonalProjectionOnto z)) :=
    funext fun z ↦ Prod.ext (congrArg WithLp.fst (hproj_K z)).symm
      (congrArg WithLp.snd (hproj_Korth z)).symm
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    Submodule.map_orthogonalProjectionOnto_pair_stdGaussian K,
    ← Measure.map_prod_map _ _ e₁.continuous.measurable e₂.continuous.measurable,
    ProbabilityTheory.stdGaussian_map e₁, ProbabilityTheory.stdGaussian_map e₂]

/-- **Product / convolution rule**: the conic intrinsic volumes of an $L^2$ direct product
`C₁.prodLp C₂` equal the discrete convolution of the intrinsic volumes of `C₁` and `C₂`. -/
theorem conicIntrinsicVolume_prodLp (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂) (k : ℕ) :
    (C₁.prodLp C₂).conicIntrinsicVolume k =
      ∑ i ∈ Finset.range (k + 1), C₁.conicIntrinsicVolume i * C₂.conicIntrinsicVolume (k - i) := by
  let E := WithLp 2 (E₁ × E₂)
  let n₁ : ℕ := Module.finrank ℝ E₁; let n₂ : ℕ := Module.finrank ℝ E₂
  let n : ℕ := Module.finrank ℝ E
  have hn : n = n₁ + n₂ := by
    dsimp [n, n₁, n₂, E]; rw [(WithLp.linearEquiv 2 ℝ (E₁ × E₂)).finrank_eq, Module.finrank_prod]
  by_cases hk : k ≤ n
  · let w : ℕ → ℝ := fun m ↦
      ∑ i ∈ Finset.range (m + 1), C₁.conicIntrinsicVolume i * C₂.conicIntrinsicVolume (m - i)
    symm
    refine (C₁.prodLp C₂).eq_conicIntrinsicVolume_of_laplace_eq (w := w) (fun s t hs ht ↦ ?_) k hk
    let f₁ : E₁ → ℝ := fun x ↦ Real.exp (-s * ‖C₁.proj x‖ ^ 2 - t * ‖C₁.polar.proj x‖ ^ 2)
    let f₂ : E₂ → ℝ := fun y ↦ Real.exp (-s * ‖C₂.proj y‖ ^ 2 - t * ‖C₂.polar.proj y‖ ^ 2)
    have hf₁_cont : Continuous f₁ := Real.continuous_exp.comp
      ((continuous_const.mul (C₁.continuous_proj.norm.pow 2)).sub
        (continuous_const.mul (C₁.polar.continuous_proj.norm.pow 2)))
    have hf₂_cont : Continuous f₂ := Real.continuous_exp.comp
      ((continuous_const.mul (C₂.continuous_proj.norm.pow 2)).sub
        (continuous_const.mul (C₂.polar.continuous_proj.norm.pow 2)))
    have hpair_meas : Measurable (fun z : E ↦ (z.fst, z.snd)) :=
      (WithLp.continuous_fst 2 E₁ E₂).measurable.prodMk
        (WithLp.continuous_snd 2 E₁ E₂).measurable
    have hprod_meas : AEStronglyMeasurable (fun p : E₁ × E₂ ↦ f₁ p.1 * f₂ p.2)
        ((ProbabilityTheory.stdGaussian E).map (fun z : E ↦ (z.fst, z.snd))) :=
      ((hf₁_cont.comp continuous_fst).mul (hf₂_cont.comp continuous_snd)).aestronglyMeasurable
    have hsplit_int :
        ∫ z : E, Real.exp (-s * ‖(C₁.prodLp C₂).proj z‖ ^ 2 -
            t * ‖(C₁.prodLp C₂).polar.proj z‖ ^ 2) ∂(ProbabilityTheory.stdGaussian E) =
          (∫ x : E₁, f₁ x ∂(ProbabilityTheory.stdGaussian E₁)) *
            (∫ y : E₂, f₂ y ∂(ProbabilityTheory.stdGaussian E₂)) := by
      have hfn : (fun z : E ↦ Real.exp (-s * ‖(C₁.prodLp C₂).proj z‖ ^ 2 -
            t * ‖(C₁.prodLp C₂).polar.proj z‖ ^ 2)) = fun z : E ↦ f₁ z.fst * f₂ z.snd := by
        funext z
        simp only [f₁, f₂, polar_prodLp, prodLp_proj, WithLp.prod_norm_sq_eq_of_L2,
          WithLp.toLp_fst, WithLp.toLp_snd, ← Real.exp_add]
        congr 1; ring
      rw [hfn, ← integral_map hpair_meas.aemeasurable hprod_meas, map_pair_stdGaussian_withLp,
        integral_prod_mul]
    rw [hsplit_int]
    change (∫ x : E₁, Real.exp (-s * ‖C₁.proj x‖ ^ 2 - t * ‖C₁.polar.proj x‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E₁)) *
      (∫ y : E₂, Real.exp (-s * ‖C₂.proj y‖ ^ 2 - t * ‖C₂.polar.proj y‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian E₂)) = _
    rw [C₁.integral_exp_proj_polar_proj_stdGaussian hs ht,
      C₂.integral_exp_proj_polar_proj_stdGaussian hs ht]
    simpa only [← hn, w] using prod_chiSq_laplace_sum n₁ n₂ C₁.conicIntrinsicVolume
      C₂.conicIntrinsicVolume (fun _ hi ↦ conicIntrinsicVolume_eq_zero_of_lt hi)
      (fun _ hj ↦ conicIntrinsicVolume_eq_zero_of_lt hj) hs ht
  · rw [conicIntrinsicVolume_eq_zero_of_lt (not_le.mp hk)]; symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : n₁ < i
    · rw [conicIntrinsicVolume_eq_zero_of_lt h1, zero_mul]
    · rw [conicIntrinsicVolume_eq_zero_of_lt (by omega : n₂ < k - i), mul_zero]

end ProdLpIntrinsicVolume

end SubspaceAndProdLp

end ProperCone

/-! ### 4. General Master Steiner formula -/

namespace ProperCone

section MasterSteiner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_on_chiSquared_prod_of_bdd (d₁ d₂ : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖f (a, b)‖ ≤ M) :
    Integrable f ((TauCeti.Probability.chiSquaredMeasure (d₁ : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure (d₂ : ℝ))) := by
  obtain ⟨M, hM⟩ := hf_bdd
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d₁)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d₂)
  have hae1 : ∀ᵐ p ∂((TauCeti.Probability.chiSquaredMeasure (d₁ : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure (d₂ : ℝ))), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_nonneg_chiSquaredMeasure d₁)
  have hae2 : ∀ᵐ p ∂((TauCeti.Probability.chiSquaredMeasure (d₁ : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure (d₂ : ℝ))), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_nonneg_chiSquaredMeasure d₂)
  refine Integrable.of_mem_Icc (a := -M) (b := M) hf_meas.aemeasurable ?_
  filter_upwards [hae1, hae2] with p hp1 hp2
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM p.1 p.2 hp1 hp2)

/-- **Conic Master Steiner formula (measure-pushforward form)**: for every proper cone
`C : ProperCone ℝ E`, the pushforward of `stdGaussian E` under
`z ↦ (‖C.proj z‖², ‖C.polar.proj z‖²)` equals the `C.conicIntrinsicVolume`-weighted mixture
of `chiSquaredMeasure k ×ˢ chiSquaredMeasure (finrank ℝ E - k)`. -/
theorem map_norm_sq_proj_prod_polar_proj_stdGaussian (C : ProperCone ℝ E) :
    (ProbabilityTheory.stdGaussian E).map
        (fun z : E ↦ (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        ENNReal.ofReal (C.conicIntrinsicVolume k) •
          ((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
            (TauCeti.Probability.chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ))) := by
  let n : ℕ := Module.finrank ℝ E
  let Φ : E → ℝ × ℝ := fun z ↦ (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)
  have hΦ_meas : Measurable Φ := ((C.continuous_proj.norm.pow 2).measurable).prodMk
    ((C.polar.continuous_proj.norm.pow 2).measurable)
  let ν : ℕ → Measure (ℝ × ℝ) := fun k ↦
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ))
  let μ₁ : Measure (ℝ × ℝ) := (ProbabilityTheory.stdGaussian E).map Φ
  let μ₂ : Measure (ℝ × ℝ) :=
    ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k
  have hfin₁ : IsFiniteMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have hfin₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩; dsimp [μ₂]; simp only [sum_apply, smul_apply, smul_eq_mul]
    refine ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - k))
    exact measure_lt_top _ Set.univ
  have hae₁ : ∀ᵐ p ∂μ₁, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    rw [ae_map_iff hΦ_meas.aemeasurable]
    · exact ae_of_all _ fun _ ↦ ⟨sq_nonneg _, sq_nonneg _⟩
    · exact (measurableSet_Ici.preimage measurable_fst).inter
        (measurableSet_Ici.preimage measurable_snd)
  have hae₂ : ∀ᵐ p ∂μ₂, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    rw [ae_iff]; dsimp [μ₂]; simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - k))
    rw [ae_iff.mp ((Measure.quasiMeasurePreserving_fst.ae
        (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (k : ℝ))).and
      (Measure.quasiMeasurePreserving_snd.ae
        (TauCeti.Probability.ae_nonneg_chiSquaredMeasure ((n - k : ℕ) : ℝ)))), mul_zero]
  refine Measure.eq_of_laplace_eq_nonneg_sq hae₁ hae₂ fun s t hs ht ↦ ?_
  let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1 - t * p.2)
  have hsum_int : ∀ k ∈ Finset.range (n + 1),
      Integrable f (ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) := fun k _ ↦
    (integrable_on_chiSquared_prod_of_bdd k (n - k) (by fun_prop)
      (bdd_exp_neg_sub hs ht)).smul_measure ENNReal.ofReal_ne_top
  calc ∫ p : ℝ × ℝ, f p ∂μ₁
      = ∫ z : E, f (Φ z) ∂(ProbabilityTheory.stdGaussian E) :=
          integral_map hΦ_meas.aemeasurable (by fun_prop)
    _ = ∑ k ∈ Finset.range (n + 1), C.conicIntrinsicVolume k * (1 + 2 * s) ^ (-(k : ℝ) / 2) *
          (1 + 2 * t) ^ (-((n - k : ℕ) : ℝ) / 2) := C.integral_exp_proj_polar_proj_stdGaussian hs ht
    _ = ∑ k ∈ Finset.range (n + 1), C.conicIntrinsicVolume k * ∫ p : ℝ × ℝ, f p ∂(ν k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [integral_exp_neg_chiSquared_prod k (n - k) hs ht, mul_assoc]
    _ = ∑ k ∈ Finset.range (n + 1),
          ∫ p : ℝ × ℝ, f p ∂(ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [integral_smul_measure, smul_eq_mul,
              ENNReal.toReal_ofReal (C.conicIntrinsicVolume_nonneg k)]
    _ = ∫ p : ℝ × ℝ, f p ∂μ₂ := (MeasureTheory.integral_finsetSum_measure hsum_int).symm

/-- **Conic Master Steiner formula (expectation form)**: for every proper cone `C : ProperCone ℝ E`
and every bounded measurable function `f : ℝ × ℝ → ℝ` on `[0, ∞) × [0, ∞)`,
`𝔼[f(‖Π_C(g)‖², ‖Π_{C°}(g)‖²)] = ∑_{k=0}^n v_k(C) 𝔼[f(X_k, X'_{n - k})]`. -/
theorem conic_master_steiner (C : ProperCone ℝ E)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖f (a, b)‖ ≤ M) :
    ∫ z : E, f (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2) ∂(ProbabilityTheory.stdGaussian E) =
      ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
        C.conicIntrinsicVolume k *
          ∫ p : ℝ × ℝ, f p ∂((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
            (TauCeti.Probability.chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ))) := by
  let Φ : E → ℝ × ℝ := fun z ↦ (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)
  have hΦ_meas : Measurable Φ := ((C.continuous_proj.norm.pow 2).measurable).prodMk
    ((C.polar.continuous_proj.norm.pow 2).measurable)
  let ν : ℕ → Measure (ℝ × ℝ) := fun k ↦
    (TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
      (TauCeti.Probability.chiSquaredMeasure ((Module.finrank ℝ E - k : ℕ) : ℝ))
  have hsum_int : ∀ k ∈ Finset.range (Module.finrank ℝ E + 1),
      Integrable f (ENNReal.ofReal (C.conicIntrinsicVolume k) • ν k) := fun k _ ↦
    (integrable_on_chiSquared_prod_of_bdd k (Module.finrank ℝ E - k) hf_meas hf_bdd).smul_measure
      ENNReal.ofReal_ne_top
  rw [← integral_map hΦ_meas.aemeasurable hf_meas.aestronglyMeasurable,
    C.map_norm_sq_proj_prod_polar_proj_stdGaussian,
    MeasureTheory.integral_finsetSum_measure hsum_int]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (C.conicIntrinsicVolume_nonneg k)]

end MasterSteiner

end ProperCone

/-! ### 5. Concrete witnesses -/

namespace ProperCone

section Witnesses

private lemma stdGaussian_real_eq_gaussianReal :
    ProbabilityTheory.stdGaussian ℝ = ProbabilityTheory.gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [ProbabilityTheory.charFun_stdGaussian, ProbabilityTheory.charFun_gaussianReal]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, NNReal.coe_one, zero_sub, Real.norm_eq_abs]
  congr 2; norm_cast; rw [sq_abs]; ring

private lemma half_gaussian_exp {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
        1 / 2 * (1 + 2 * u) ^ (-(1 : ℝ) / 2)) ∧
      (∫ x in Set.Iic (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
        1 / 2 * (1 + 2 * u) ^ (-(1 : ℝ) / 2)) := by
  have hneg : (ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ -x) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hio : ∫ x in Set.Iio (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) := by
    conv_lhs => rw [← hneg]
    rw [setIntegral_map measurableSet_Iio (by fun_prop) (by fun_prop),
      show (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 by ext x; simp]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
  let _ : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hzero : ∫ x in ({0} : Set ℝ), Real.exp (-u * x ^ 2)
      ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by simp [measure_singleton]
  have hfull : ∫ x : ℝ, Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (1 + 2 * u) ^ (-(1 : ℝ) / 2) := by
    have h1 := ProbabilityTheory.integral_exp_neg_mul_chiSquaredMeasure 1 hu
    simp only [Nat.cast_one] at h1
    rw [← h1, ← TauCeti.Probability.gaussianReal_map_sq, integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-u * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [sq_nonneg x])
  have hpart : ∫ x : ℝ, Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (∫ x in Set.Iio (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) +
      (∫ x in ({0} : Set ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) +
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) := by
    rw [← setIntegral_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0) hint.integrableOn hint.integrableOn,
      ← setIntegral_union (by
        rw [Set.disjoint_iff_forall_ne]; rintro x (hx | hx) y hy rfl
        · exact absurd hx (notMem_Iio.mpr (le_of_lt hy))
        · simp_all) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      show (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ by ext x; simp, setIntegral_univ]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-u * x ^ 2)
      ∂(ProbabilityTheory.gaussianReal 0 1) = 1 / 2 * (1 + 2 * u) ^ (-(1 : ℝ) / 2) := by linarith
  exact ⟨hIoi, by rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, hio, hIoi]⟩

private lemma conicIntrinsicVolume_nonnegOrthant_fin1 (k : ℕ) :
    (nonnegOrthant (Fin 1)).conicIntrinsicVolume k = if k ≤ 1 then 1 / 2 else 0 := by
  by_cases hk : k ≤ 1
  · rw [ite_eq_left hk]; symm
    have hfin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    refine (nonnegOrthant (Fin 1)).eq_conicIntrinsicVolume_of_laplace_eq (w := fun _ ↦ 1 / 2)
      (fun s t hs ht ↦ ?_) k (hk.trans_eq hfin1.symm)
    let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
        left_inv := fun x ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by
          change |x.ofLp 0| = ‖x‖
          rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] }
    have hpol : ∀ z : EuclideanSpace ℝ (Fin 1),
        ‖(nonnegOrthant (Fin 1)).polar.proj z‖ ^ 2 = (min (z.ofLp 0) 0) ^ 2 := fun z ↦ by
      have hcoord : ((nonnegOrthant (Fin 1)).polar.proj z).ofLp 0 = min (z.ofLp 0) 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
          ((nonnegOrthant (Fin 1)).add_polar_proj_eq_self z)
        rw [WithLp.ofLp_add, Pi.add_apply, nonnegOrthant_proj_apply] at h0
        linarith [max_add_min (z.ofLp 0) 0]
      rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hcoord]
    have hpr : ∀ z : EuclideanSpace ℝ (Fin 1),
        ‖(nonnegOrthant (Fin 1)).proj z‖ ^ 2 = (max (z.ofLp 0) 0) ^ 2 := fun z ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, nonnegOrthant_proj_apply]
    have hint_e :
        ∫ z : EuclideanSpace ℝ (Fin 1), Real.exp (-s * ‖(nonnegOrthant (Fin 1)).proj z‖ ^ 2 -
              t * ‖(nonnegOrthant (Fin 1)).polar.proj z‖ ^ 2)
            ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))) =
          ∫ x : ℝ, Real.exp (-s * (max x 0) ^ 2 - t * (min x 0) ^ 2)
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
      rw [← stdGaussian_real_eq_gaussianReal, ← ProbabilityTheory.stdGaussian_map e,
        integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        change Real.exp (-s * ‖(nonnegOrthant (Fin 1)).proj z‖ ^ 2 -
            t * ‖(nonnegOrthant (Fin 1)).polar.proj z‖ ^ 2) =
          Real.exp (-s * (max (z.ofLp 0) 0) ^ 2 - t * (min (z.ofLp 0) 0) ^ 2)
        rw [hpr, hpol])
    have hsplit : ∫ x : ℝ, Real.exp (-s * (max x 0) ^ 2 - t * (min x 0) ^ 2)
            ∂(ProbabilityTheory.gaussianReal 0 1) =
          (∫ x in Set.Iic (0 : ℝ), Real.exp (-t * x ^ 2)
            ∂(ProbabilityTheory.gaussianReal 0 1)) +
          (∫ x in Set.Ioi (0 : ℝ), Real.exp (-s * x ^ 2)
            ∂(ProbabilityTheory.gaussianReal 0 1)) := by
      have hint : Integrable (fun x : ℝ ↦ Real.exp (-s * (max x 0) ^ 2 - t * (min x 0) ^ 2))
          (ProbabilityTheory.gaussianReal 0 1) :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          nlinarith [sq_nonneg (max x 0), sq_nonneg (min x 0)])
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint.integrableOn hint.integrableOn]
      exact congrArg₂ (· + ·)
        (setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
          simp [max_eq_right hx, min_eq_left hx])
        (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          simp [max_eq_left hx.le, min_eq_right hx.le])
    rw [hint_e, hsplit, (half_gaussian_exp ht).2, (half_gaussian_exp hs).1, hfin1,
      Finset.sum_range_succ, Finset.sum_range_one]; simp
  · rw [ite_eq_right hk]
    exact conicIntrinsicVolume_eq_zero_of_lt
      (by simpa [finrank_euclideanSpace_fin] using not_le.mp hk)

private lemma conicIntrinsicVolume_nonnegOrthant_all (n k : ℕ) :
    (nonnegOrthant (Fin n)).conicIntrinsicVolume k = (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ n := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hbot : nonnegOrthant (Fin 0) = ⊥ := by
        ext x; simp only [mem_nonnegOrthant_iff, ProperCone.mem_bot]
        exact ⟨fun _ ↦ by ext i; exact Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
      rw [hbot, conicIntrinsicVolume_bot, ite_eq_left rfl]; norm_num
    · rw [conicIntrinsicVolume_eq_zero_of_lt (by simpa [finrank_euclideanSpace_fin] using hk),
        Nat.choose_eq_zero_of_lt hk]; simp
  | succ n ih =>
    let E₁ := EuclideanSpace ℝ (Fin n); let E₂ := EuclideanSpace ℝ (Fin 1)
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) :=
      { toFun := fun x ↦ WithLp.toLp 2
          (WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp i.castSucc),
           WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp (Fin.last n)))
        invFun := fun z ↦ WithLp.toLp 2 (Fin.snoc z.fst.ofLp (z.snd.ofLp 0))
        left_inv := fun x ↦ by ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
        right_inv := fun z ↦ (WithLp.equiv 2 (E₁ × E₂)).injective (Prod.ext
          (by ext i; simp) (by ext i; fin_cases i; simp))
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        norm_map' := fun x ↦ by
          change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n ↦ x.ofLp i.castSucc),
              WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp (Fin.last n)))‖ = ‖x‖
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
            EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq]
          simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, Fin.sum_univ_one]
          rw [Fin.sum_univ_castSucc] }
    have he_symm : ∀ w : WithLp 2 (E₁ × E₂),
        (e.symm w).ofLp = Fin.snoc w.fst.ofLp (w.snd.ofLp 0) := fun _ ↦ rfl
    have hmap : (nonnegOrthant (Fin (n + 1))).map (e : _ →L[ℝ] _) =
        (nonnegOrthant (Fin n)).prodLp (nonnegOrthant (Fin 1)) := by
      ext z
      rw [mem_map_linearIsometryEquiv_iff, mem_prodLp_iff, mem_nonnegOrthant_iff,
        mem_nonnegOrthant_iff, mem_nonnegOrthant_iff, he_symm]
      refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc,
        fun i ↦ by fin_cases i; simpa using h (Fin.last n)⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simpa using h2 0; simpa using h1 i]
    rw [show (nonnegOrthant (Fin (n + 1))).conicIntrinsicVolume k =
        ((nonnegOrthant (Fin n)).prodLp (nonnegOrthant (Fin 1))).conicIntrinsicVolume k by
      rw [← hmap, conicIntrinsicVolume_map_linearIsometryEquiv], conicIntrinsicVolume_prodLp]
    rcases k with _ | m
    · rw [Finset.sum_range_one, Nat.sub_zero, conicIntrinsicVolume_nonnegOrthant_fin1,
        ite_eq_left (by omega), ih 0, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.choose_zero_right, Nat.cast_one, one_mul, pow_succ]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero (fun i hi ↦ by
          have him := Finset.mem_range.mp hi
          rw [conicIntrinsicVolume_nonnegOrthant_fin1, ite_eq_right (by omega), mul_zero]),
        zero_add, Nat.sub_self, show m + 1 - m = 1 by omega,
        conicIntrinsicVolume_nonnegOrthant_fin1, conicIntrinsicVolume_nonnegOrthant_fin1,
        ite_eq_left (by omega), ite_eq_left (by omega), ih m, ih (m + 1),
        Nat.choose_succ_succ n m]
      push_cast; rw [pow_succ]; ring

/-- Exact binomial formula for the conic intrinsic volumes of the nonnegative orthant:
`v_k(ℝ₊ⁿ) = Nat.choose n k * (1 / 2) ^ n` for all `k ≤ n`. -/
theorem conicIntrinsicVolume_nonnegOrthant (n k : ℕ) :
    k ≤ n → (nonnegOrthant (Fin n)).conicIntrinsicVolume k =
      (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ n := fun _ ↦ conicIntrinsicVolume_nonnegOrthant_all n k

/-- Exact witness: the conic intrinsic volumes of `ProperCone.nonnegOrthant (Fin 2)` are
`v₀ = 1 / 4`, `v₁ = 1 / 2`, and `v₂ = 1 / 4`. -/
theorem conicIntrinsicVolume_nonnegOrthant_fin2 :
    (nonnegOrthant (Fin 2)).conicIntrinsicVolume 0 = 1 / 4 ∧
      (nonnegOrthant (Fin 2)).conicIntrinsicVolume 1 = 1 / 2 ∧
      (nonnegOrthant (Fin 2)).conicIntrinsicVolume 2 = 1 / 4 :=
  ⟨by rw [conicIntrinsicVolume_nonnegOrthant 2 0 (by omega)]; norm_num,
   by rw [conicIntrinsicVolume_nonnegOrthant 2 1 (by omega)]; norm_num,
   by rw [conicIntrinsicVolume_nonnegOrthant 2 2 (by omega)]; norm_num⟩

private def fin2ProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
    WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  { toFun := fun x ↦ WithLp.toLp 2
      (WithLp.toLp 2 (fun _ ↦ x.ofLp 0), WithLp.toLp 2 (fun _ ↦ x.ofLp 1))
    invFun := fun z ↦ !₂[z.fst.ofLp 0, z.snd.ofLp 0]
    left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
    right_inv := fun z ↦
      (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).injective
        (Prod.ext (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl))
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    norm_map' := fun x ↦ by
      change ‖WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 0),
          WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 1))‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp }

private lemma fin2ProdEquiv_symm
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    fin2ProdEquiv.symm w = !₂[w.fst.ofLp 0, w.snd.ofLp 0] := rfl

/-- Exact witness: the conic intrinsic volumes of `ProperCone.planarHalfspace` are
`v₀ = 0`, `v₁ = 1 / 2`, and `v₂ = 1 / 2`. -/
theorem conicIntrinsicVolume_planarHalfspace : planarHalfspace.conicIntrinsicVolume 0 = 0 ∧
    planarHalfspace.conicIntrinsicVolume 1 = 1 / 2 ∧
    planarHalfspace.conicIntrinsicVolume 2 = 1 / 2 := by
  have hmap : planarHalfspace.map (fin2ProdEquiv : _ →L[ℝ] _) =
      (nonnegOrthant (Fin 1)).prodLp (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))) := by
    ext z
    rw [mem_map_linearIsometryEquiv_iff, mem_prodLp_iff, mem_planarHalfspace_iff,
      mem_nonnegOrthant_iff, fin2ProdEquiv_symm]
    exact ⟨fun hz ↦ ⟨fun i ↦ by fin_cases i; simpa using hz, trivial⟩,
      fun ⟨hz, _⟩ ↦ by simpa using hz 0⟩
  have heq : ∀ k : ℕ, planarHalfspace.conicIntrinsicVolume k =
      ((nonnegOrthant (Fin 1)).prodLp
        (⊤ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))).conicIntrinsicVolume k := fun k ↦ by
    rw [← hmap, conicIntrinsicVolume_map_linearIsometryEquiv]
  refine ⟨?_, ?_, ?_⟩ <;> simp [heq, conicIntrinsicVolume_prodLp, conicIntrinsicVolume_top,
    conicIntrinsicVolume_nonnegOrthant_fin1, Finset.sum_range_succ]

/-- Exact witness: the conic intrinsic volumes of `ProperCone.planarRay` are
`v₀ = 1 / 2`, `v₁ = 1 / 2`, and `v₂ = 0`. -/
theorem conicIntrinsicVolume_planarRay : planarRay.conicIntrinsicVolume 0 = 1 / 2 ∧
    planarRay.conicIntrinsicVolume 1 = 1 / 2 ∧
    planarRay.conicIntrinsicVolume 2 = 0 := by
  have hmap : planarRay.map (fin2ProdEquiv : _ →L[ℝ] _) =
      (nonnegOrthant (Fin 1)).prodLp (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))) := by
    ext z
    rw [mem_map_linearIsometryEquiv_iff, mem_prodLp_iff, mem_planarRay_iff,
      mem_nonnegOrthant_iff, ProperCone.mem_bot, fin2ProdEquiv_symm]
    refine ⟨fun ⟨hz0, hz1⟩ ↦ ⟨fun i ↦ by fin_cases i; simpa using hz0,
        by ext i; fin_cases i; simpa using hz1⟩,
      fun ⟨hz0, hz1⟩ ↦ ⟨by simpa using hz0 0,
        by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hz1⟩⟩
  have heq : ∀ k : ℕ, planarRay.conicIntrinsicVolume k =
      ((nonnegOrthant (Fin 1)).prodLp
        (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))).conicIntrinsicVolume k := fun k ↦ by
    rw [← hmap, conicIntrinsicVolume_map_linearIsometryEquiv]
  refine ⟨?_, ?_, ?_⟩ <;> simp [heq, conicIntrinsicVolume_prodLp, conicIntrinsicVolume_bot,
    conicIntrinsicVolume_nonnegOrthant_fin1, Finset.sum_range_succ]

/-- Polarity and orthogonal-reflection witness: `planarHalfspace.polar` has the same conic
intrinsic volumes as `planarRay` for every `k : ℕ`. -/
theorem conicIntrinsicVolume_polar_planarHalfspace (k : ℕ) :
    planarHalfspace.polar.conicIntrinsicVolume k = planarRay.conicIntrinsicVolume k := by
  let u : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[-x.ofLp 0, x.ofLp 1], invFun := fun x ↦ !₂[-x.ofLp 0, x.ofLp 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun x ↦ by
        change ‖!₂[-x.ofLp 0, x.ofLp 1]‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp }
  have hu_symm : ∀ w : EuclideanSpace ℝ (Fin 2), u.symm w = !₂[-w.ofLp 0, w.ofLp 1] := fun _ ↦ rfl
  have hpol : planarHalfspace.polar = planarRay.map (u : _ →L[ℝ] _) := by
    ext y; rw [mem_polar_iff_neg_mem_innerDual, innerDual_planarHalfspace, mem_planarRay_iff,
      mem_map_linearIsometryEquiv_iff, mem_planarRay_iff, hu_symm]; simp
  rw [hpol]; exact conicIntrinsicVolume_map_linearIsometryEquiv planarRay u k

end Witnesses

end ProperCone

end
