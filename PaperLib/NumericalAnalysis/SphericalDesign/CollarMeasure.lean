module

public import PaperLib.NumericalAnalysis.SphericalDesign.AreaRegularPartition

/-!
# Polar Collar Parametrization and Spherical Product-Measure Factorization

Polar collar map $\Psi_m : S^m \times \mathbb{R} \to S^{m+1}$, geodesic collar-cell diameter
estimates, colatitude cumulative distribution function $F_{m+1}$, and product-measure factorization
$\mu_{m+1}(\Psi_m(A \times [\alpha, \beta])) = \mu_m(A)(F_{m+1}(\beta) - F_{m+1}(\alpha))$.

## Main declarations

* `Quadrature.collarMap`, `Quadrature.collarCell`, `Quadrature.isClosed_collarCell`,
  `Quadrature.cellGeodesicDiam_collarCell_le`.
* `Quadrature.colatitudeCDF`, `Quadrature.strictMonoOn_colatitudeCDF`,
  `Quadrature.exists_colatitude_quantile`, `Quadrature.measureReal_collarCell`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

namespace Quadrature

/-! ### 1. Polar Collar Parametrization and Geodesic Diameter Bounds -/

/-- Polar collar parametrization $\Psi(u, \theta) = (\sin\theta \cdot u, \cos\theta) \in S^{m+1}$
for $u \in S^m$ and $\theta \in \mathbb{R}$. -/
def collarMap {m : ℕ} (p : UnitSphere m × ℝ) : UnitSphere (m + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc (fun j : Fin (m + 1) ↦ Real.sin p.2 * p.1.val j) (Real.cos p.2)),
    mem_sphere_zero_iff_norm.mpr <| by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
      dsimp only
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_sum]
      have hu : ∑ j : Fin (m + 1), p.1.val j ^ 2 = 1 := by
        have hn := mem_sphere_zero_iff_norm.mp p.1.property
        rw [EuclideanSpace.norm_eq] at hn
        simp only [Real.norm_eq_abs, sq_abs] at hn
        have hnn : 0 ≤ ∑ j : Fin (m + 1), p.1.val j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [Real.sq_sqrt hnn]
      rw [hu, mul_one, Real.sin_sq_add_cos_sq, Real.sqrt_one]⟩

/-- Definitional unfolding of `Quadrature.collarMap`. -/
theorem collarMap_def {m : ℕ} (p : UnitSphere m × ℝ) :
    (collarMap p : EuclideanSpace ℝ (Fin (m + 2))) =
      WithLp.toLp 2 (Fin.snoc (fun j : Fin (m + 1) ↦ Real.sin p.2 * p.1.val j) (Real.cos p.2)) := by
  rfl

/-- Continuity of the spherical collar parameterization
$(u, \theta) \mapsto (\sin\theta\,u, \cos\theta)$. -/
theorem continuous_collarMap (m : ℕ) : Continuous (collarMap (m := m)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact Real.continuous_cos.comp continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (Real.continuous_sin.comp continuous_snd).mul
      (((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).comp continuous_fst)

/-- Closed spherical collar cell $\Psi(A \times [\alpha, \beta]) \subseteq S^{m+1}$ over a subset
$A \subseteq S^m$ and colatitude interval $[\alpha, \beta]$. -/
def collarCell {m : ℕ} (A : Set (UnitSphere m)) (α β : ℝ) : Set (UnitSphere (m + 1)) :=
  collarMap '' (A ×ˢ Set.Icc α β)

/-- Definitional unfolding of `Quadrature.collarCell`. -/
theorem collarCell_def {m : ℕ} (A : Set (UnitSphere m)) (α β : ℝ) :
    collarCell A α β = collarMap '' (A ×ˢ Set.Icc α β) := by
  rfl

/-- Closedness of `collarCell A α β` whenever $A \subseteq S^m$ is closed. -/
theorem isClosed_collarCell {m : ℕ} {A : Set (UnitSphere m)} (hA : IsClosed A) (α β : ℝ) :
    IsClosed (collarCell A α β) := by
  rw [collarCell_def]
  exact ((hA.isCompact.prod isCompact_Icc).image (continuous_collarMap m)).isClosed

/-- Geodesic diameter bound for a spherical collar cell:
$\mathrm{diam}(\Psi(A \times [\alpha, \beta])) \le (\beta - \alpha) +
\frac{\pi}{2} \bigl(\sup_{\theta \in [\alpha, \beta]} \sin\theta\bigr) \mathrm{diam}(A)$. -/
theorem cellGeodesicDiam_collarCell_le {m : ℕ} (A : Set (UnitSphere m)) {α β S : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Real.pi) (hS_nn : 0 ≤ S)
    (hS : ∀ θ ∈ Set.Icc α β, Real.sin θ ≤ S) :
    cellGeodesicDiam (collarCell A α β) ≤
      (β - α) + (Real.pi / 2) * S * cellGeodesicDiam A := by
  have hB_nn : 0 ≤ (β - α) + (Real.pi / 2) * S * cellGeodesicDiam A :=
    add_nonneg (sub_nonneg.mpr hαβ)
      (mul_nonneg (mul_nonneg (by positivity) hS_nn) (cellGeodesicDiam_nonneg A))
  rw [collarCell_def]
  refine cellGeodesicDiam_le_of_forall_le hB_nn ?_
  rintro _ ⟨⟨u₁, θ₁⟩, ⟨hu₁, hθ₁⟩, rfl⟩ _ ⟨⟨u₂, θ₂⟩, ⟨hu₂, hθ₂⟩, rfl⟩
  have hmerid : sphericalDist (collarMap (u₁, θ₁)) (collarMap (u₁, θ₂)) ≤ β - α := by
    rw [sphericalDist_eq_angle, InnerProductGeometry.angle,
      mem_sphere_zero_iff_norm.mp (collarMap (u₁, θ₁)).property,
      mem_sphere_zero_iff_norm.mp (collarMap (u₁, θ₂)).property, mul_one, div_one]
    have hin : ⟪(collarMap (u₁, θ₁)).val, (collarMap (u₁, θ₂)).val⟫ = Real.cos (|θ₁ - θ₂|) := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, collarMap_def, collarMap_def]
      dsimp only
      simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
      have hsum_u : ∑ j : Fin (m + 1), (Real.sin θ₂ * u₁.val j) * (Real.sin θ₁ * u₁.val j) =
          Real.sin θ₁ * Real.sin θ₂ * ∑ j : Fin (m + 1), u₁.val j ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hu1_sq : ∑ j : Fin (m + 1), u₁.val j ^ 2 = 1 := by
        have hn := mem_sphere_zero_iff_norm.mp u₁.property
        rw [EuclideanSpace.norm_eq] at hn
        simp only [Real.norm_eq_abs, sq_abs] at hn
        have hnn : 0 ≤ ∑ j : Fin (m + 1), u₁.val j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        nlinarith [Real.sq_sqrt hnn]
      rw [hsum_u, hu1_sq, mul_one, Real.cos_abs, Real.cos_sub]
      ring
    rw [hin, Real.arccos_cos (abs_nonneg _)
      (by rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hα, hβ])]
    rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  have hlat : sphericalDist (collarMap (u₁, θ₂)) (collarMap (u₂, θ₂)) ≤
      (Real.pi / 2) * S * cellGeodesicDiam A := by
    have hsin_nn : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_mem_Icc ⟨hα.trans hθ₂.1, hθ₂.2.trans hβ⟩
    have hchord_eq : ‖(collarMap (u₁, θ₂)).val - (collarMap (u₂, θ₂)).val‖ =
        Real.sin θ₂ * ‖u₁.val - u₂.val‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc,
        collarMap_def, collarMap_def]
      simp only [PiLp.sub_apply, Fin.snoc_castSucc, Fin.snoc_last, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
      have hsub_sum : ∑ j : Fin (m + 1), (Real.sin θ₂ * u₁.val j - Real.sin θ₂ * u₂.val j) ^ 2 =
          Real.sin θ₂ ^ 2 * ∑ j : Fin (m + 1), (u₁.val j - u₂.val j) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsub_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin_nn]
    have h1 := sphericalDist_le_pi_div_two_mul_norm_sub (collarMap (u₁, θ₂)) (collarMap (u₂, θ₂))
    rw [hchord_eq] at h1
    have h2 : ‖u₁.val - u₂.val‖ ≤ cellGeodesicDiam A :=
      (norm_sub_le_sphericalDist u₁ u₂).trans (sphericalDist_le_cellGeodesicDiam hu₁ hu₂)
    calc sphericalDist (collarMap (u₁, θ₂)) (collarMap (u₂, θ₂))
        ≤ (Real.pi / 2) * (Real.sin θ₂ * ‖u₁.val - u₂.val‖) := h1
      _ ≤ (Real.pi / 2) * (S * cellGeodesicDiam A) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hS θ₂ hθ₂) h2 (norm_nonneg _) hS_nn) (by positivity)
      _ = (Real.pi / 2) * S * cellGeodesicDiam A := by ring
  exact (sphericalDist_triangle _ _ _).trans (add_le_add hmerid hlat)

/-! ### 2. Colatitude CDF and Gaussian Radial-Directional Collar Measure Factorization -/

/-- Full-sphere collar slab characterization: $\Psi(S^m \times [\alpha, \beta]) =
\{y \in S^{m+1} \mid y_{\mathrm{last}} \in [\cos\beta, \cos\alpha]\}$ for $0 \le \alpha \le \beta
\le \pi$. -/
theorem collarCell_univ_eq_slab {m : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ Real.pi) :
    collarCell (m := m) Set.univ α β =
      {y : UnitSphere (m + 1) |
        Real.cos β ≤ y.val (Fin.last (m + 1)) ∧ y.val (Fin.last (m + 1)) ≤ Real.cos α} := by
  ext y
  rw [collarCell_def]
  constructor
  · rintro ⟨⟨u, θ⟩, ⟨_, hθ⟩, rfl⟩
    change Real.cos β ≤ (collarMap (u, θ)).val (Fin.last (m + 1)) ∧
      (collarMap (u, θ)).val (Fin.last (m + 1)) ≤ Real.cos α
    rw [collarMap_def]
    simp only [Fin.snoc_last]
    exact ⟨Real.strictAntiOn_cos.antitoneOn ⟨hα.trans hθ.1, hθ.2.trans hβ⟩
        ⟨hα.trans hαβ, hβ⟩ hθ.2,
      Real.strictAntiOn_cos.antitoneOn ⟨hα, hαβ.trans hβ⟩
        ⟨hα.trans hθ.1, hθ.2.trans hβ⟩ hθ.1⟩
  · rintro ⟨hge, hle⟩
    have hy_norm : ‖y.val‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc] at hy_norm
    simp only [Real.norm_eq_abs, sq_abs] at hy_norm
    have hsum_sq : (∑ j : Fin (m + 1), y.val j.castSucc ^ 2) + y.val (Fin.last (m + 1)) ^ 2 =
        1 := by
      have hnn : 0 ≤ (∑ j : Fin (m + 1), y.val j.castSucc ^ 2) + y.val (Fin.last (m + 1)) ^ 2 :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      nlinarith [Real.sq_sqrt hnn]
    have hlast_le : -1 ≤ y.val (Fin.last (m + 1)) ∧ y.val (Fin.last (m + 1)) ≤ 1 := by
      have hnn : 0 ≤ ∑ j : Fin (m + 1), y.val j.castSucc ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      constructor <;> nlinarith
    set θ := Real.arccos (y.val (Fin.last (m + 1)))
    have hcos_θ : Real.cos θ = y.val (Fin.last (m + 1)) := Real.cos_arccos hlast_le.1 hlast_le.2
    have hθ_Icc : θ ∈ Set.Icc α β := by
      have hθ0 : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      constructor
      · by_contra hlt; push Not at hlt
        exact not_lt_of_ge hle (hcos_θ ▸ Real.strictAntiOn_cos hθ0 ⟨hα, hαβ.trans hβ⟩ hlt)
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge hge (hcos_θ ▸ Real.strictAntiOn_cos ⟨hα.trans hαβ, hβ⟩ hθ0 hgt)
    have hsin_sq : Real.sin θ ^ 2 = ∑ j : Fin (m + 1), y.val j.castSucc ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    by_cases hsin0 : Real.sin θ = 0
    · let e₁ : UnitSphere m := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      refine ⟨(e₁, θ), ⟨trivial, hθ_Icc⟩, Subtype.ext ?_⟩
      have hall0 : ∀ j : Fin (m + 1), y.val j.castSucc = 0 := by
        intro j
        have hsum0 : ∑ k : Fin (m + 1), y.val k.castSucc ^ 2 = 0 := by
          nlinarith [pow_two (0 : ℝ)]
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (y.val k.castSucc)).mp
          hsum0 j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj0
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [collarMap_def, hcos_θ]
      · simp [collarMap_def, hsin0, hall0 j]
    · let u_vec : EuclideanSpace ℝ (Fin (m + 1)) :=
        WithLp.toLp 2 fun j ↦ (Real.sin θ)⁻¹ * y.val j.castSucc
      have hu_sphere : u_vec ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        dsimp only [u_vec]
        simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← mul_sum, ← hsin_sq]
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hsin0), Real.sqrt_one]
      refine ⟨(⟨u_vec, hu_sphere⟩, θ), ⟨trivial, hθ_Icc⟩, Subtype.ext ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [collarMap_def, hcos_θ]
      · simp [collarMap_def, u_vec, mul_inv_cancel_left₀ hsin0]

/-- Colatitude cumulative distribution function
$F_{m+1}(r) = c_{m+2} \int_0^r (\sin\theta)^m\,d\theta$ on $[0, \pi]$. -/
def colatitudeCDF (m : ℕ) (r : ℝ) : ℝ :=
  sphereZonalNormConst (m + 2) * ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ m

/-- Definitional unfolding of `Quadrature.colatitudeCDF`. -/
theorem colatitudeCDF_def (m : ℕ) (r : ℝ) :
    colatitudeCDF m r = sphereZonalNormConst (m + 2) * ∫ θ in (0 : ℝ)..r, (Real.sin θ) ^ m := by
  rfl

/-- The colatitude cumulative distribution vanishes at $r = 0$. -/
@[simp]
theorem colatitudeCDF_zero (m : ℕ) : colatitudeCDF m 0 = 0 := by
  simp [colatitudeCDF_def]

/-- Continuity of `Quadrature.colatitudeCDF`. -/
theorem continuous_colatitudeCDF (m : ℕ) : Continuous (colatitudeCDF m) := by
  rw [funext (colatitudeCDF_def m)]
  exact continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ (by fun_prop : Continuous fun θ : ℝ ↦
      (Real.sin θ) ^ m).intervalIntegrable (μ := volume) a b) 0)

/-- Normalization `colatitudeCDF m π = 1` over the full colatitude range $[0, \pi]$. -/
theorem colatitudeCDF_pi (m : ℕ) : colatitudeCDF m Real.pi = 1 := by
  let e_last : UnitSphere (m + 1) :=
    ⟨EuclideanSpace.single (Fin.last (m + 1)) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hcap := uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last
    (r := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
  have hcap_univ : closedSphericalCap e_last.val (Real.cos Real.pi) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, mem_closedSphericalCap, Real.cos_pi]
    have hcs := abs_real_inner_le_norm y.val e_last.val
    rw [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp e_last.property,
        mul_one] at hcs
    exact (abs_le.mp hcs).1
  rw [hcap_univ] at hcap
  rw [colatitudeCDF_def]
  simpa using hcap.symm

/-- Strict monotonicity of `colatitudeCDF m` on $[0, \pi]$. -/
theorem strictMonoOn_colatitudeCDF (m : ℕ) :
    StrictMonoOn (colatitudeCDF m) (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  rw [colatitudeCDF_def, colatitudeCDF_def]
  have hc_pos : 0 < sphereZonalNormConst (m + 2) := sphereZonalNormConst_pos (by omega)
  have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  rw [← hsplit, mul_add, lt_add_iff_pos_right]
  refine mul_pos hc_pos (intervalIntegral.integral_pos hab hcont.continuousOn ?_ ?_)
  · intro θ hθ
    exact pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.trans hθ.1.le, hθ.2.trans hb.2⟩) m
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [hb.2])) m

/-- Increment formula expressing `colatitudeCDF m b - colatitudeCDF m a` as an interval integral. -/
theorem colatitudeCDF_sub_eq {m : ℕ} (a b : ℝ) :
    colatitudeCDF m b - colatitudeCDF m a =
      sphereZonalNormConst (m + 2) * ∫ θ in a..b, (Real.sin θ) ^ m := by
  rw [colatitudeCDF_def, colatitudeCDF_def]
  have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a b)
  rw [← hsplit]
  ring

/-- Existence of a colatitude quantile $\beta \in [0, \pi]$ with `colatitudeCDF m β = u`. -/
theorem exists_colatitude_quantile (m : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ∃ β ∈ Set.Icc 0 Real.pi, colatitudeCDF m β = u := by
  have hivt := intermediate_value_Icc Real.pi_pos.le (continuous_colatitudeCDF m).continuousOn
  rw [colatitudeCDF_zero, colatitudeCDF_pi] at hivt
  exact hivt hu

private lemma parallelSlice_measure_zero (m : ℕ) {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi) :
    sphereProbMeasure (m + 1)
      {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α} = 0 := by
  let e_last : UnitSphere (m + 1) :=
    ⟨EuclideanSpace.single (Fin.last (m + 1)) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hinner_last : ∀ y : UnitSphere (m + 1), ⟪y.val, e_last.val⟫ = y.val (Fin.last (m + 1)) := by
    intro y; rw [PiLp.inner_apply]; simp [e_last]
  have hreal0 : (sphereProbMeasure (m + 1)).real
      {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    rw [zero_add]
    have hc_pos : 0 < sphereZonalNormConst (m + 2) := sphereZonalNormConst_pos (by omega)
    set δ := ε / (4 * sphereZonalNormConst (m + 2))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    set b := min Real.pi (α + δ)
    have hb_mem : b ∈ Set.Icc 0 Real.pi :=
      ⟨hα.1.trans (le_min hα.2 (by linarith)), min_le_left _ _⟩
    have hα_le_b : α ≤ b := le_min hα.2 (by linarith)
    by_cases hα_small : α ≤ δ
    · have hsub0 : {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α} ⊆
          closedSphericalCap e_last.val (Real.cos b) := by
        intro y hy
        rw [mem_closedSphericalCap, hinner_last, hy]
        exact Real.strictAntiOn_cos.antitoneOn hα hb_mem hα_le_b
      have hb_le : b ≤ 2 * δ := (min_le_right _ _).trans (by linarith)
      have hint_le : ∫ θ in (0 : ℝ)..b, (Real.sin θ) ^ m ≤ 2 * δ := by
        have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
        have hle1 : ∫ θ in (0 : ℝ)..b, (Real.sin θ) ^ m ≤ ∫ _ in (0 : ℝ)..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hb_mem.1 (hcont.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ pow_le_one₀
              (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans hb_mem.2⟩) (Real.sin_le_one θ)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle1
        exact hle1.trans hb_le
      rw [sphereProbMeasure_def]
      calc (uniformSphereMeasure _).real
            {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α}
          ≤ (uniformSphereMeasure _).real (closedSphericalCap e_last.val (Real.cos b)) :=
            measureReal_mono hsub0
        _ = sphereZonalNormConst (m + 2) * ∫ θ in (0 : ℝ)..b, (Real.sin θ) ^ m :=
            uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last hb_mem
        _ ≤ sphereZonalNormConst (m + 2) * (2 * δ) :=
            mul_le_mul_of_nonneg_left hint_le hc_pos.le
        _ ≤ ε := by
            have h1 : sphereZonalNormConst (m + 2) * (2 * δ) = ε / 2 := by
              dsimp only [δ]; field_simp [hc_pos.ne']; ring
            linarith
    · push Not at hα_small
      set a := max 0 (α - δ)
      have ha_mem : a ∈ Set.Icc 0 Real.pi :=
        ⟨le_max_left _ _, (max_le hα.1 (by linarith)).trans hα.2⟩
      have ha_lt_α : a < α := max_lt (hδ_pos.trans hα_small) (by linarith)
      have hab : a ≤ b := ha_lt_α.le.trans hα_le_b
      have hsub : {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α} ⊆
          closedSphericalCap e_last.val (Real.cos b) \
            closedSphericalCap e_last.val (Real.cos a) := by
        intro y hy
        refine ⟨?_, ?_⟩
        · rw [mem_closedSphericalCap, hinner_last, hy]
          exact Real.strictAntiOn_cos.antitoneOn hα hb_mem hα_le_b
        · rw [mem_closedSphericalCap, hinner_last, hy]
          exact not_le.mpr (Real.strictAntiOn_cos ha_mem hα ha_lt_α)
      have hcap_sub : closedSphericalCap e_last.val (Real.cos a) ⊆
          closedSphericalCap e_last.val (Real.cos b) := by
        intro y hy
        rw [mem_closedSphericalCap] at hy ⊢
        exact (Real.strictAntiOn_cos.antitoneOn ha_mem hb_mem hab).trans hy
      have hb_a : b - a ≤ 2 * δ := by
        have hb1 : b ≤ α + δ := min_le_right _ _
        have ha1 : α - δ ≤ a := le_max_right _ _
        linarith
      have hint_le : ∫ θ in a..b, (Real.sin θ) ^ m ≤ 2 * δ := by
        have hcont : Continuous (fun θ : ℝ ↦ (Real.sin θ) ^ m) := by fun_prop
        have hle1 : ∫ θ in a..b, (Real.sin θ) ^ m ≤ ∫ _ in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ pow_le_one₀
              (Real.sin_nonneg_of_mem_Icc ⟨ha_mem.1.trans hθ.1, hθ.2.trans hb_mem.2⟩)
              (Real.sin_le_one θ)
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle1
        exact hle1.trans hb_a
      rw [sphereProbMeasure_def]
      calc (uniformSphereMeasure _).real
            {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α}
          ≤ (uniformSphereMeasure _).real
              (closedSphericalCap e_last.val (Real.cos b) \
                closedSphericalCap e_last.val (Real.cos a)) := measureReal_mono hsub
        _ = colatitudeCDF m b - colatitudeCDF m a := by
            rw [measureReal_sdiff hcap_sub (isClosed_closedSphericalCap _ _).measurableSet,
              uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last hb_mem,
              uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last ha_mem]
            simp only [Nat.add_sub_cancel, ← colatitudeCDF_def]
        _ = sphereZonalNormConst (m + 2) * ∫ θ in a..b, (Real.sin θ) ^ m :=
            colatitudeCDF_sub_eq a b
        _ ≤ sphereZonalNormConst (m + 2) * (2 * δ) :=
            mul_le_mul_of_nonneg_left hint_le hc_pos.le
        _ ≤ ε := by
            have h1 : sphereZonalNormConst (m + 2) * (2 * δ) = ε / 2 := by
              dsimp only [δ]; field_simp [hc_pos.ne']; ring
            linarith
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0

/-- Normalized spherical measure of the zonal slab `collarCell Set.univ α β`. -/
theorem measureReal_collarSlab {m : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ Real.pi) :
    (sphereProbMeasure (m + 1)).real (collarCell (m := m) Set.univ α β) =
      colatitudeCDF m β - colatitudeCDF m α := by
  let e_last : UnitSphere (m + 1) :=
    ⟨EuclideanSpace.single (Fin.last (m + 1)) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hinner_last : ∀ y : UnitSphere (m + 1), ⟪y.val, e_last.val⟫ = y.val (Fin.last (m + 1)) := by
    intro y; rw [PiLp.inner_apply]; simp [e_last]
  have hα_mem : α ∈ Set.Icc 0 Real.pi := ⟨hα, hαβ.trans hβ⟩
  have hβ_mem : β ∈ Set.Icc 0 Real.pi := ⟨hα.trans hαβ, hβ⟩
  have hcap_sub : closedSphericalCap e_last.val (Real.cos α) ⊆
      closedSphericalCap e_last.val (Real.cos β) := by
    intro y hy
    rw [mem_closedSphericalCap] at hy ⊢
    exact (Real.strictAntiOn_cos.antitoneOn hα_mem hβ_mem hαβ).trans hy
  let S_diff := closedSphericalCap e_last.val (Real.cos β) \
    closedSphericalCap e_last.val (Real.cos α)
  let S_slab := collarCell (m := m) Set.univ α β
  let S_par := {y : UnitSphere (m + 1) | y.val (Fin.last (m + 1)) = Real.cos α}
  have hslab_eq : S_slab = S_diff ∪ S_par := by
    ext y
    change y ∈ collarCell (m := m) Set.univ α β ↔
      (y ∈ closedSphericalCap e_last.val (Real.cos β) ∧
        y ∉ closedSphericalCap e_last.val (Real.cos α)) ∨
        y.val (Fin.last (m + 1)) = Real.cos α
    rw [collarCell_univ_eq_slab hα hαβ hβ, mem_closedSphericalCap, mem_closedSphericalCap,
      hinner_last]
    change (Real.cos β ≤ y.val (Fin.last (m + 1)) ∧ y.val (Fin.last (m + 1)) ≤ Real.cos α) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inl ⟨h1, not_le.mpr hlt⟩
      · exact Or.inr heq
    · rintro (⟨h1, h2⟩ | heq)
      · exact ⟨h1, le_of_not_ge h2⟩
      · rw [heq]
        exact ⟨Real.strictAntiOn_cos.antitoneOn hα_mem hβ_mem hαβ, le_rfl⟩
  have hpar0 : (sphereProbMeasure (m + 1)).real S_par = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (parallelSlice_measure_zero m hα_mem)
  have hle1 : (sphereProbMeasure (m + 1)).real S_diff ≤
      (sphereProbMeasure (m + 1)).real S_slab := by
    rw [hslab_eq]; exact measureReal_mono Set.subset_union_left
  have hle2 : (sphereProbMeasure (m + 1)).real S_slab ≤
      (sphereProbMeasure (m + 1)).real S_diff := by
    rw [hslab_eq]
    exact (measureReal_union_le _ _).trans (by rw [hpar0, add_zero])
  change (sphereProbMeasure (m + 1)).real S_slab = _
  rw [le_antisymm hle2 hle1]
  dsimp only [S_diff]
  rw [sphereProbMeasure_def,
    measureReal_sdiff hcap_sub (isClosed_closedSphericalCap _ _).measurableSet,
    uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last hβ_mem,
    uniformSphereMeasure_real_closedSphericalCap (d := m + 2) (by omega) e_last hα_mem]
  simp only [Nat.add_sub_cancel, ← colatitudeCDF_def]

private lemma collarSlice_symmDiff_zero {m : ℕ} (B : Set (UnitSphere m)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ Real.pi) (z : ℝ) :
    let E₁ := EuclideanSpace ℝ (Fin (m + 1))
    let E₂ := EuclideanSpace ℝ (Fin (m + 2))
    let e₁ : UnitSphere m := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let e₂ : UnitSphere (m + 1) :=
      ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    let snocE : ℝ × E₁ → E₂ := fun p ↦ WithLp.toLp 2 (Fin.snoc p.2.ofLp p.1)
    let Φ₁ : E₁ → UnitSphere m × ℝ := fun x ↦ (sphereDirection e₁ x, ‖x‖)
    let R_rad : Set ℝ :=
      {r : ℝ | 0 < r ∧ Real.arccos (z / Real.sqrt (r ^ 2 + z ^ 2)) ∈ Set.Icc α β}
    (Prod.mk z ⁻¹' ((sphereDirection e₂ ∘ snocE) ⁻¹' collarCell B α β)) \ {0} =
      (Φ₁ ⁻¹' (B ×ˢ R_rad)) \ {0} := by
  intro E₁ E₂ e₁ e₂ snocE Φ₁ R_rad
  have hsnoc_norm : ∀ x : E₁, ‖snocE (z, x)‖ = Real.sqrt (‖x‖ ^ 2 + z ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    dsimp only [snocE]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply,
    collarCell_def, Set.mem_image, Set.mem_prod, Φ₁, R_rad, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨u', θ'⟩, ⟨hu', hθ'⟩, hdir_eq⟩, hx0⟩
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hρ_pos : 0 < Real.sqrt (‖x‖ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsnoc_ne0 : snocE (z, x) ≠ 0 := by rw [← norm_pos_iff, hsnoc_norm]; exact hρ_pos
    have hdir_val : (collarMap (u', θ')).val = (sphereDirection e₂ (snocE (z, x))).val :=
      congrArg Subtype.val hdir_eq
    rw [coe_sphereDirection_of_ne_zero e₂ hsnoc_ne0, NormedSpace.normalize,
      hsnoc_norm, collarMap_def] at hdir_val
    have hlast := congrArg (fun v : E₂ ↦ v (Fin.last (m + 1))) hdir_val
    dsimp only [snocE] at hlast
    simp only [PiLp.smul_apply, Fin.snoc_last, smul_eq_mul] at hlast
    have hcos_eq : Real.cos θ' = z / Real.sqrt (‖x‖ ^ 2 + z ^ 2) := by
      linarith [div_eq_inv_mul z (Real.sqrt (‖x‖ ^ 2 + z ^ 2))]
    have hθ'_0pi : θ' ∈ Set.Icc 0 Real.pi := ⟨hα.trans hθ'.1, hθ'.2.trans hβ⟩
    have hθ'_arccos : θ' = Real.arccos (z / Real.sqrt (‖x‖ ^ 2 + z ^ 2)) := by
      rw [← hcos_eq, Real.arccos_cos hθ'_0pi.1 hθ'_0pi.2]
    have hsin_pos : 0 < Real.sin θ' := by
      have habs_lt1 : |Real.cos θ'| < 1 := by
        rw [hcos_eq, abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos]
        exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith)
      have hsin_sq_pos : 0 < Real.sin θ' ^ 2 := by
        have hcs_lt : Real.cos θ' ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (Real.cos θ')]
        linarith [Real.sin_sq_add_cos_sq θ']
      exact lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc hθ'_0pi)
        (Ne.symm fun h0s ↦ by rw [h0s] at hsin_sq_pos; norm_num at hsin_sq_pos)
    have hu_eq : sphereDirection e₁ x = u' := by
      ext j
      have hj := congrArg (fun v : E₂ ↦ v j.castSucc) hdir_val
      dsimp only [snocE] at hj
      simp only [PiLp.smul_apply, Fin.snoc_castSucc, smul_eq_mul] at hj
      have hsin_val : Real.sin θ' = ‖x‖ / Real.sqrt (‖x‖ ^ 2 + z ^ 2) := by
        have hsq1 : Real.sin θ' ^ 2 = (‖x‖ / Real.sqrt (‖x‖ ^ 2 + z ^ 2)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          have hcs := Real.sin_sq_add_cos_sq θ'
          rw [hcos_eq, div_pow, Real.sq_sqrt (by positivity)] at hcs
          field_simp [hρ_pos.ne'] at hcs ⊢
          linarith
        have hnn1 : 0 ≤ ‖x‖ / Real.sqrt (‖x‖ ^ 2 + z ^ 2) := div_nonneg hr_pos.le hρ_pos.le
        nlinarith [hsin_pos]
      rw [coe_sphereDirection_of_ne_zero e₁ hx0, NormedSpace.normalize, PiLp.smul_apply,
        smul_eq_mul]
      rw [hsin_val, div_eq_mul_inv] at hj
      have h_inv_ne : (Real.sqrt (‖x‖ ^ 2 + z ^ 2))⁻¹ ≠ 0 := inv_ne_zero hρ_pos.ne'
      have h_ux : ‖x‖ * u'.val j = x j :=
        mul_right_cancel₀ h_inv_ne (by linear_combination hj)
      calc ‖x‖⁻¹ * x j = ‖x‖⁻¹ * (‖x‖ * u'.val j) := by rw [h_ux]
        _ = u'.val j := inv_mul_cancel_left₀ hr_pos.ne' _
    exact ⟨⟨hu_eq ▸ hu', hr_pos, hθ'_arccos ▸ hθ'⟩, hx0⟩
  · rintro ⟨⟨huB, hr_pos, hθ_Icc⟩, hx0⟩
    refine ⟨⟨(sphereDirection e₁ x, Real.arccos (z / Real.sqrt (‖x‖ ^ 2 + z ^ 2))),
      ⟨huB, hθ_Icc⟩, ?_⟩, hx0⟩
    have hρ_pos : 0 < Real.sqrt (‖x‖ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsnoc_ne0 : snocE (z, x) ≠ 0 := by rw [← norm_pos_iff, hsnoc_norm]; exact hρ_pos
    set θ := Real.arccos (z / Real.sqrt (‖x‖ ^ 2 + z ^ 2))
    have hquot_le : -1 ≤ z / Real.sqrt (‖x‖ ^ 2 + z ^ 2) ∧
        z / Real.sqrt (‖x‖ ^ 2 + z ^ 2) ≤ 1 := by
      rw [← abs_le, abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg ‖x‖])
    have hcos_θ : Real.cos θ = z / Real.sqrt (‖x‖ ^ 2 + z ^ 2) :=
      Real.cos_arccos hquot_le.1 hquot_le.2
    have hsin_θ : Real.sin θ = ‖x‖ / Real.sqrt (‖x‖ ^ 2 + z ^ 2) := by
      rw [Real.sin_arccos]
      have h1 : 1 - (z / Real.sqrt (‖x‖ ^ 2 + z ^ 2)) ^ 2 =
          (‖x‖ / Real.sqrt (‖x‖ ^ 2 + z ^ 2)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hρ_pos.ne']; ring
      rw [h1, Real.sqrt_sq (div_nonneg hr_pos.le hρ_pos.le)]
    ext i
    change (collarMap (sphereDirection e₁ x, θ)).val i = (sphereDirection e₂ (snocE (z, x))).val i
    rw [coe_sphereDirection_of_ne_zero e₂ hsnoc_ne0, NormedSpace.normalize,
      hsnoc_norm, collarMap_def]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [snocE]
      simp only [PiLp.smul_apply, Fin.snoc_last, smul_eq_mul, hcos_θ, div_eq_mul_inv, mul_comm]
    · dsimp only [snocE]
      simp only [PiLp.smul_apply, Fin.snoc_castSucc, smul_eq_mul, hsin_θ,
        coe_sphereDirection_of_ne_zero e₁ hx0, NormedSpace.normalize]
      field_simp [hr_pos.ne', hρ_pos.ne']

private lemma measure_collarCell_eq_mul_lintegral {m : ℕ} {B : Set (UnitSphere m)}
    (hB : IsClosed B) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ Real.pi) :
    sphereProbMeasure (m + 1) (collarCell B α β) =
      sphereProbMeasure m B *
        ∫⁻ z, chiMeasure (m + 1) 1
          {r : ℝ | 0 < r ∧ Real.arccos (z / Real.sqrt (r ^ 2 + z ^ 2)) ∈ Set.Icc α β}
          ∂(gaussianReal 0 1) := by
  let R_rad (z : ℝ) : Set ℝ :=
    {r : ℝ | 0 < r ∧ Real.arccos (z / Real.sqrt (r ^ 2 + z ^ 2)) ∈ Set.Icc α β}
  let E₁ := EuclideanSpace ℝ (Fin (m + 1))
  let E₂ := EuclideanSpace ℝ (Fin (m + 2))
  let e₁ : UnitSphere m := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let e₂ : UnitSphere (m + 1) :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let snocE : ℝ × E₁ → E₂ := fun p ↦ WithLp.toLp 2 (Fin.snoc p.2.ofLp p.1)
  have hsnoc_cont : Continuous snocE := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact continuous_fst
    · simp only [Fin.snoc_castSucc]
      exact ((EuclideanSpace.proj j).continuous).comp continuous_snd
  have hsnoc_gauss : ((gaussianReal 0 1).prod (stdGaussian E₁)).map snocE = stdGaussian E₂ := by
    have hpi1 : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map (WithLp.toLp 2) =
        stdGaussian E₁ := map_pi_eq_stdGaussian
    have hpi2 : (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 1).map (WithLp.toLp 2) =
        stdGaussian E₂ := map_pi_eq_stdGaussian
    have hpres := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 2) ↦ (gaussianReal 0 1 : Measure ℝ)) (Fin.last (m + 1))).symm.map_eq
    rw [← hpi1, ← hpi2, ← hpres]
    have hprod_map := Measure.map_prod_map (gaussianReal 0 1)
      (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
      (f := id) (g := (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → E₁))
      measurable_id (PiLp.continuous_toLp 2 _).measurable
    rw [Measure.map_id] at hprod_map
    rw [hprod_map, Measure.map_map hsnoc_cont.measurable (by fun_prop),
      Measure.map_map (PiLp.continuous_toLp 2 _).measurable
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last (m + 1))).symm.measurable]
    congr 1
    ext ⟨z, x⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocE, MeasurableEquiv.piFinSuccAbove]
    · simp [snocE, MeasurableEquiv.piFinSuccAbove]
  have h0_null : stdGaussian E₁ ({0} : Set E₁) = 0 := by
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [← (map_pi_eq_stdGaussian : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1).map
      (WithLp.toLp 2) = stdGaussian E₁),
      Measure.map_apply (PiLp.continuous_toLp 2 _).measurable (measurableSet_singleton 0)]
    have hpre : (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → E₁) ⁻¹' {0} = {0} := by
      ext x; simp [WithLp.toLp_eq_zero]
    rw [hpre]
    exact measure_singleton 0
  have hR_joint_meas : MeasurableSet
      {p : ℝ × ℝ | 0 < p.2 ∧ Real.arccos (p.1 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)) ∈ Set.Icc α β} :=
    (measurable_snd measurableSet_Ioi).inter
      ((by fun_prop :
        Measurable fun p : ℝ × ℝ ↦ Real.arccos (p.1 / Real.sqrt (p.2 ^ 2 + p.1 ^ 2)))
        measurableSet_Icc)
  have hR_rad_meas : ∀ z : ℝ, MeasurableSet (R_rad z) := fun z ↦
    measurable_prodMk_left hR_joint_meas
  have hcell_meas : MeasurableSet (collarCell B α β) := (isClosed_collarCell hB α β).measurableSet
  have hdir2_meas : Measurable (sphereDirection e₂) := measurable_sphereDirection e₂
  rw [sphereProbMeasure_def, ← stdGaussian_map_sphereDirection e₂, ← hsnoc_gauss,
    Measure.map_map hdir2_meas hsnoc_cont.measurable,
    Measure.map_apply (hdir2_meas.comp hsnoc_cont.measurable) hcell_meas,
    Measure.prod_apply ((hdir2_meas.comp hsnoc_cont.measurable) hcell_meas)]
  have : IsProbabilityMeasure (chiMeasure (m + 1) 1) :=
    isProbabilityMeasure_chiMeasure (by positivity) one_pos
  have hslice_eq : ∀ z : ℝ,
      stdGaussian E₁ (Prod.mk z ⁻¹' ((sphereDirection e₂ ∘ snocE) ⁻¹' collarCell B α β)) =
        sphereProbMeasure m B * chiMeasure (m + 1) 1 (R_rad z) := by
    intro z
    let Φ₁ : E₁ → UnitSphere m × ℝ := fun x ↦ (sphereDirection e₁ x, ‖x‖)
    have hΦ₁_meas : Measurable Φ₁ := (measurable_sphereDirection e₁).prodMk measurable_norm
    have hΦ₁_law : (stdGaussian E₁).map Φ₁ =
        (sphereProbMeasure m).prod (chiMeasure (m + 1) 1) := by
      rw [sphereProbMeasure_def]
      simpa [E₁, finrank_euclideanSpace_fin] using stdGaussian_map_sphereDirection_prod_norm e₁
    have hS₁_eq : stdGaussian E₁
        (Prod.mk z ⁻¹' ((sphereDirection e₂ ∘ snocE) ⁻¹' collarCell B α β)) =
        stdGaussian E₁
          ((Prod.mk z ⁻¹' ((sphereDirection e₂ ∘ snocE) ⁻¹' collarCell B α β)) \ {0}) :=
      (measure_sdiff_null h0_null).symm
    have hS₂_eq : stdGaussian E₁ (Φ₁ ⁻¹' (B ×ˢ R_rad z)) =
        stdGaussian E₁ ((Φ₁ ⁻¹' (B ×ˢ R_rad z)) \ {0}) :=
      (measure_sdiff_null h0_null).symm
    have hS₂_prod : stdGaussian E₁ (Φ₁ ⁻¹' (B ×ˢ R_rad z)) =
        sphereProbMeasure m B * chiMeasure (m + 1) 1 (R_rad z) := by
      have hmap_S₂ := Measure.map_apply (μ := stdGaussian E₁) hΦ₁_meas
        (hB.measurableSet.prod (hR_rad_meas z))
      rw [hΦ₁_law, Measure.prod_prod] at hmap_S₂
      exact hmap_S₂.symm
    rw [hS₁_eq, collarSlice_symmDiff_zero B hα hβ z, ← hS₂_eq, hS₂_prod]
  simp_rw [hslice_eq]
  exact lintegral_const_mul _ (measurable_measure_prodMk_left hR_joint_meas)

/-- **Product-Measure Factorization of Spherical Collar Cells**: for every closed subset
$A \subseteq S^m$ and $0 \le \alpha \le \beta \le \pi$,
$\mu_{m+1}(\Psi(A \times [\alpha, \beta])) = \mu_m(A) \cdot (F_{m+1}(\beta) - F_{m+1}(\alpha))$. -/
theorem measureReal_collarCell {m : ℕ} {A : Set (UnitSphere m)} (hA : IsClosed A)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Real.pi) :
    (sphereProbMeasure (m + 1)).real (collarCell A α β) =
      (sphereProbMeasure m).real A * (colatitudeCDF m β - colatitudeCDF m α) := by
  have h_A := measure_collarCell_eq_mul_lintegral hA hα hβ
  have h_univ := measure_collarCell_eq_mul_lintegral (m := m) isClosed_univ hα hβ
  rw [measure_univ, one_mul] at h_univ
  rw [← h_univ] at h_A
  rw [Measure.real, h_A, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    measureReal_collarSlab hα hαβ hβ]

end Quadrature

end
