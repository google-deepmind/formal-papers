module

public import PaperLib.Analysis.NonlinearKineticDecoupling.StrictlyHyperbolic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-$C^1$ Shock Geometry, Rankine–Hugoniot Jump Balance, and Oleinik Admissibility

Formalizes piecewise-$C^1$ shock profiles (`IsPiecewiseC1ShockOn`) on open space-time domains
$D \subseteq (0, \infty) \times \mathbb{R}$ partitioned by a $C^1$ shock curve
$\Gamma = \{(t, \gamma(t)) : t \in I\}$, unconditional left/right spatial trace limits, system
Rankine–Hugoniot jump balance, Lax shock entropy dissipation, $1\mathrm{D}$ scalar Kružkov
Rankine–Hugoniot and Oleinik chord admissibility via shock-aligned affine-shear blow-up, exact
traveling-step characterizations, and concrete Burgers shock, rarefaction, and non-entropy-shock
witnesses.

## Main declarations

- **1D identification & piecewise-$C^1$ shocks**: `euclid1Equiv`, `IsPiecewiseC1ShockOn`,
  `IsPiecewiseC1ShockOn.tendsto_left`, `IsPiecewiseC1ShockOn.tendsto_right`,
  `shockBlowupHomeomorph`, `rescaledShockTest`.
- **Rankine–Hugoniot & Oleinik admissibility**:
  `shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1`,
  `rankineHugoniot_of_weakConservationSolutionOn_piecewiseC1`,
  `oleinikChord_iff_kruzkovShockEntropyDissipation`,
  `rankineHugoniot_of_satisfiesKruzkovEntropyOn_piecewiseC1`,
  `oleinikChord_of_satisfiesKruzkovEntropyOn_piecewiseC1`.
- **Traveling step characterizations & Burgers witnesses**: `travelingStep`,
  `isWeakConservationSolutionOn_travelingStep_iff`, `satisfiesLaxEntropyIneqOn_travelingStep_iff`,
  `satisfiesKruzkovEntropyOn_travelingStep_iff`, `burgersFlux1D`,
  `burgersCompressiveShock_kruzkovEntropy`, `burgersExpansiveShock_weak_not_kruzkovEntropy`,
  `burgersRarefaction`, `burgersRarefaction_continuous_and_classical`.

## References

* Zhiqiang Cai, Brooke Hejnal, *Evolving Neural Network (ENN) Method for One-Dimensional Scalar
  Hyperbolic Conservation Laws: I Linear and Quadratic Fluxes*, arXiv:2312.06919 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace ENNReal ContDiff

namespace MeasureTheory

/-! ### Section 1: One-Dimensional Euclidean Identification and Piecewise-$C^1$ Shock Geometry -/

section Euclid1AndShockDefs

/-- Canonical linear isometry equivalence identifying $\mathbb{R}$ with one-dimensional
`EuclideanSpace`. -/
noncomputable def euclid1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single 0 r
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv _ := by simp
  right_inv _ := by ext i; fin_cases i; simp
  norm_map' _ := by simp [PiLp.norm_single]

/-- Evaluation formula for `euclid1Equiv`. -/
@[simp, grind =] lemma euclid1Equiv_apply (r : ℝ) :
    euclid1Equiv r = EuclideanSpace.single 0 r := rfl

/-- Evaluation formula for the inverse of `euclid1Equiv`. -/
@[simp, grind =] lemma euclid1Equiv_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclid1Equiv.symm v = v 0 := rfl

/-- Piecewise-$C^1$ profile $u : \mathbb{R}^2 \to E$ on an open space-time domain
$D \subseteq (0, \infty) \times \mathbb{R}$ partitioned by a $C^1$ shock curve
$\Gamma = \{(t, \gamma(t)) : t \in I\}$ with $C^1(\overline{D_\pm}; \Omega)$ extensions. -/
structure IsPiecewiseC1ShockOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × ℝ)) (I : Set ℝ) (Ω : Set E) (γ : ℝ → ℝ)
    (uMinusField uPlusField u : ℝ × ℝ → E) : Prop where
  isOpen_domain : IsOpen D
  domain_subset : D ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ
  isOpen_timeInterval : IsOpen I
  isOpen_stateDomain : IsOpen Ω
  contDiffOn_curve : ContDiffOn ℝ 1 γ I
  curve_mem_domain : ∀ {t : ℝ}, t ∈ I → (t, γ t) ∈ D
  contDiffOn_left :
    ContDiffOn ℝ 1 uMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1})
  contDiffOn_right :
    ContDiffOn ℝ 1 uPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2})
  mapsTo_left : Set.MapsTo uMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}) Ω
  mapsTo_right : Set.MapsTo uPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}) Ω
  eqOn_left : Set.EqOn u uMinusField {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}
  eqOn_right : Set.EqOn u uPlusField {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}

private lemma tendsto_on_closure_of_eventually_mem {X Y F : Type*} [TopologicalSpace Y]
    [TopologicalSpace F] {l : Filter X} {f : X → Y} {p₀ : Y}
    (hf : Filter.Tendsto f l (nhds p₀)) {S : Set Y} {A aField : Y → F}
    (hc : ContinuousOn aField (closure S)) (heq : Set.EqOn A aField S)
    (hev : ∀ᶠ x in l, f x ∈ S) [l.NeBot] :
    Filter.Tendsto (fun x ↦ A (f x)) l (nhds (aField p₀)) :=
  ((hc p₀ (mem_closure_of_tendsto hf hev)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf
      (hev.mono fun _ h ↦ subset_closure h))).congr' (hev.mono fun _ h ↦ (heq h).symm)

section ShockTraces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set (ℝ × ℝ)} {I : Set ℝ} {Ω : Set E} {γ : ℝ → ℝ}
  {uMinusField uPlusField u : ℝ × ℝ → E}

/-- Left spatial trace $\lim_{x \to \gamma(t)^-} u(t, x) = u_-(t, \gamma(t))$ across $\Gamma$. -/
theorem IsPiecewiseC1ShockOn.tendsto_left
    (h : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) {t : ℝ} (ht : t ∈ I) :
    Filter.Tendsto (fun x ↦ u (t, x)) (nhdsWithin (γ t) (Set.Iio (γ t)))
      (nhds (uMinusField (t, γ t))) := by
  have hf := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (γ t))
    ((continuous_const (y := t).prodMk continuous_id).tendsto (γ t))
  exact tendsto_on_closure_of_eventually_mem hf h.contDiffOn_left.continuousOn h.eqOn_left
    ((hf.eventually (h.isOpen_domain.mem_nhds (h.curve_mem_domain ht))).and self_mem_nhdsWithin)

/-- Right spatial trace $\lim_{x \to \gamma(t)^+} u(t, x) = u_+(t, \gamma(t))$ across $\Gamma$. -/
theorem IsPiecewiseC1ShockOn.tendsto_right
    (h : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) {t : ℝ} (ht : t ∈ I) :
    Filter.Tendsto (fun x ↦ u (t, x)) (nhdsWithin (γ t) (Set.Ioi (γ t)))
      (nhds (uPlusField (t, γ t))) := by
  have hf := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (γ t))
    ((continuous_const (y := t).prodMk continuous_id).tendsto (γ t))
  exact tendsto_on_closure_of_eventually_mem hf h.contDiffOn_right.continuousOn h.eqOn_right
    ((hf.eventually (h.isOpen_domain.mem_nhds (h.curve_mem_domain ht))).and self_mem_nhdsWithin)
end ShockTraces

/-- Positive non-degenerate witness for `IsPiecewiseC1ShockOn` in $\mathbb{R}^2$. -/
theorem exists_isPiecewiseC1ShockOn :
    ∃ (D : Set (ℝ × ℝ)) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → ℝ) (uMinusField uPlusField : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (u : {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) // u (1, -1) ≠ u (1, 1)}),
      IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u.val := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p.2 < 0 then 0 else e0
  refine ⟨Set.Ioi 0 ×ˢ Set.univ, Set.Ioi 0, Set.univ, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ e0,
    ⟨u, fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
                   norm_num [u, e0] at h0⟩,
    isOpen_Ioi.prod isOpen_univ, Set.Subset.rfl, isOpen_Ioi, isOpen_univ, contDiffOn_const,
    fun ht ↦ ⟨ht, trivial⟩, contDiffOn_const, contDiffOn_const, fun _ _ ↦ trivial,
    fun _ _ ↦ trivial, fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim,
    fun _ hp ↦ ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hp.2.le h).elim⟩

/-- Non-tautology witness refuting `IsPiecewiseC1ShockOn` in $\mathbb{R}^2$. -/
theorem exists_not_isPiecewiseC1ShockOn :
    ∃ (D : Set (ℝ × ℝ)) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → ℝ) (uMinusField uPlusField u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u :=
  ⟨Set.univ, Set.univ, Set.univ, 0, 0, 0, 0, fun h ↦
    lt_irrefl (0 : ℝ) (h.domain_subset (Set.mem_univ ((0 : ℝ), (0 : ℝ)))).1⟩

end Euclid1AndShockDefs

/-! ### Section 2: Shock-Aligned Affine-Shear Blow-Up and Test-Function Asymptotics -/

section ShockBlowup

/-- Shock-aligned affine-shear blow-up homeomorphism
$q \mapsto (t_0 + r q_1, x_0 + r (q_2 + \sigma q_1))$ on $\mathbb{R}^2$ for $r \ne 0$. -/
noncomputable def shockBlowupHomeomorph (t₀ x₀ σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (t₀ + r * q.1, x₀ + r * (q.2 + σ * q.1))
  invFun p := ((p.1 - t₀) / r, (p.2 - x₀) / r - σ * ((p.1 - t₀) / r))
  left_inv q := Prod.ext (by dsimp; field_simp; ring) (by dsimp; field_simp; ring)
  right_inv p := Prod.ext (by dsimp; field_simp; ring) (by dsimp; field_simp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Forward evaluation formula for `shockBlowupHomeomorph`. -/
@[simp, grind =] lemma shockBlowupHomeomorph_apply (t₀ x₀ σ : ℝ) {r : ℝ} (hr : r ≠ 0)
    (q : ℝ × ℝ) :
    shockBlowupHomeomorph t₀ x₀ σ hr q = (t₀ + r * q.1, x₀ + r * (q.2 + σ * q.1)) := rfl

/-- Inverse evaluation formula for `shockBlowupHomeomorph`. -/
@[simp, grind =] lemma shockBlowupHomeomorph_symm_apply (t₀ x₀ σ : ℝ) {r : ℝ}
    (hr : r ≠ 0) (p : ℝ × ℝ) : (shockBlowupHomeomorph t₀ x₀ σ hr).symm p =
      ((p.1 - t₀) / r, (p.2 - x₀) / r - σ * ((p.1 - t₀) / r)) := rfl

/-- Pushforward of $2\mathrm{D}$ Lebesgue measure under `shockBlowupHomeomorph` scales by
$r^{-2}$ for $r > 0$. -/
lemma measure_map_shockBlowupHomeomorph (t₀ x₀ σ : ℝ) {r : ℝ} (hr : 0 < r) :
    Measure.map (shockBlowupHomeomorph t₀ x₀ σ hr.ne') volume =
      ENNReal.ofReal (r⁻¹ ^ 2) • (volume : Measure (ℝ × ℝ)) := by
  let sh : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 + σ * q.1)
  have hsh : MeasurePreserving sh volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product (g := fun τ y ↦ y + σ * τ) (by fun_prop)
      (Filter.Eventually.of_forall fun τ ↦ (measurePreserving_add_right volume (σ * τ)).map_eq)
  have h1 : ∀ c : ℝ, Measure.map (fun s ↦ c + r * s) (volume : Measure ℝ) =
      ENNReal.ofReal r⁻¹ • volume := fun c ↦ by
    change Measure.map ((fun y ↦ c + y) ∘ fun s ↦ r * s) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hr.ne',
      abs_inv, abs_of_pos hr, Measure.map_smul, (measurePreserving_add_left volume c).map_eq]
    exact (by fun_prop : Continuous fun y : ℝ ↦ c + y).aemeasurable
  change Measure.map (Prod.map (fun s ↦ t₀ + r * s) (fun s ↦ x₀ + r * s) ∘ sh) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hsh.map_eq, Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h1 t₀, h1 x₀,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity), sq, ← Measure.volume_eq_prod]

/-- Points with $\|q\| \le 3$ map into $\overline{B}((t_0, x_0), \delta)$ under
`shockBlowupHomeomorph` whenever $0 < r < \delta / (3(1 + |\sigma|))$. -/
lemma shockBlowup_mem_closedBall {t₀ x₀ σ r δ : ℝ} (hr : 0 < r)
    (hrk : r < δ / (3 * (1 + |σ|))) {q : ℝ × ℝ} (hq : ‖q‖ ≤ 3) :
    shockBlowupHomeomorph t₀ x₀ σ hr.ne' q ∈ Metric.closedBall (t₀, x₀) δ := by
  have hR : 0 < 3 * (1 + |σ|) := by positivity
  have hqn : ‖(q.1, q.2 + σ * q.1)‖ ≤ 3 * (1 + |σ|) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |q.1| ≤ 3 := (Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans hq
    have h2 : |q.2| ≤ 3 := (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans hq
    exact max_le (by nlinarith [abs_nonneg σ])
      ((abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg σ]))
  rw [Metric.mem_closedBall, dist_eq_norm,
    show shockBlowupHomeomorph t₀ x₀ σ hr.ne' q - (t₀, x₀) = r • (q.1, q.2 + σ * q.1) from
      Prod.ext (by simp) (by simp), norm_smul, Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left hqn hr.le).trans
    ((mul_le_mul_of_nonneg_right hrk.le hR.le).trans_eq (div_mul_cancel₀ δ hR.ne'))

private lemma mul_prod_eq_zero_of_norm_ge {g₁ g₂ : ℝ → ℝ}
    (hs₁ : ∀ s : ℝ, 2 < |s| → g₁ s = 0) (hs₂ : ∀ s : ℝ, 2 < |s| → g₂ s = 0)
    {q : ℝ × ℝ} (hq : 3 ≤ ‖q‖) : g₁ q.1 * g₂ q.2 = 0 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  rcases le_max_iff.mp hq with h1 | h2
  · rw [hs₁ _ (by linarith), zero_mul]
  · rw [hs₂ _ (by linarith), mul_zero]

section BlowupKernel
variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ → ℝ} {g₁ g₂ : ℝ → ℝ} {t₀ x₀ σ r : ℝ}

/-- Integrability of a locally integrable field $A$ against a rescaled tensor-product bump kernel
supported inside $D$. -/
lemma integrable_shockBlowup (hA : LocallyIntegrableOn A D volume) (hg₁ : Continuous g₁)
    (hs₁ : ∀ s : ℝ, 2 < |s| → g₁ s = 0) (hg₂ : Continuous g₂)
    (hs₂ : ∀ s : ℝ, 2 < |s| → g₂ s = 0) (hr : 0 < r)
    (hsub : ∀ q : ℝ × ℝ, ‖q‖ ≤ 3 → shockBlowupHomeomorph t₀ x₀ σ hr.ne' q ∈ D) :
    Integrable (fun p ↦ A p * (r⁻¹ ^ 2 *
      (g₁ ((shockBlowupHomeomorph t₀ x₀ σ hr.ne').symm p).1 *
        g₂ ((shockBlowupHomeomorph t₀ x₀ σ hr.ne').symm p).2))) volume := by
  let Φ := shockBlowupHomeomorph t₀ x₀ σ hr.ne'
  let G : ℝ × ℝ → ℝ := fun q ↦ g₁ q.1 * g₂ q.2
  have hK := (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) 3).image Φ.continuous
  have hKD : Φ '' Metric.closedBall 0 3 ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩; exact hsub q (by simpa using hq)
  have hi : Integrable (fun p ↦ A p * G (Φ.symm p)) volume :=
    (integrableOn_iff_integrable_of_support_subset fun p hp ↦
      Classical.byContradiction fun hn ↦ hp (by
        dsimp only [G]
        rw [mul_prod_eq_zero_of_norm_ge hs₁ hs₂ (le_of_not_gt fun hlt ↦ hn ⟨Φ.symm p,
          by simpa using hlt.le, Φ.apply_symm_apply p⟩), mul_zero])).mp
      (((hA.mono_set hKD).integrableOn_isCompact hK).mul_continuousOn
        (((hg₁.comp continuous_fst).mul (hg₂.comp continuous_snd)).comp
          Φ.symm.continuous).continuousOn hK)
  exact (hi.const_mul (r⁻¹ ^ 2)).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only [G]; ring)

/-- Change of variables along `shockBlowupHomeomorph` for a rescaled tensor-product bump kernel
supported inside $D$. -/
lemma setIntegral_shockBlowup_eq (hs₁ : ∀ s : ℝ, 2 < |s| → g₁ s = 0)
    (hs₂ : ∀ s : ℝ, 2 < |s| → g₂ s = 0) (hr : 0 < r)
    (hsub : ∀ q : ℝ × ℝ, ‖q‖ ≤ 3 → shockBlowupHomeomorph t₀ x₀ σ hr.ne' q ∈ D) :
    ∫ p in D, A p * (r⁻¹ ^ 2 * (g₁ ((shockBlowupHomeomorph t₀ x₀ σ hr.ne').symm p).1 *
        g₂ ((shockBlowupHomeomorph t₀ x₀ σ hr.ne').symm p).2)) =
      ∫ q : ℝ × ℝ, A (shockBlowupHomeomorph t₀ x₀ σ hr.ne' q) * (g₁ q.1 * g₂ q.2) := by
  let Φ := shockBlowupHomeomorph t₀ x₀ σ hr.ne'
  let G : ℝ × ℝ → ℝ := fun q ↦ g₁ q.1 * g₂ q.2
  have hmap := Φ.measurableEmbedding.integral_map (μ := volume) (fun p ↦ A p * G (Φ.symm p))
  rw [measure_map_shockBlowupHomeomorph t₀ x₀ σ hr, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hmap
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [mul_prod_eq_zero_of_norm_ge hs₁ hs₂ (le_of_not_gt fun hlt ↦ hp
        (Φ.apply_symm_apply p ▸ hsub _ hlt.le)), mul_zero, mul_zero],
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      mul_left_comm (A p) (r⁻¹ ^ 2) (G (Φ.symm p))), integral_const_mul, hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [G, Φ]; rw [(shockBlowupHomeomorph t₀ x₀ σ hr.ne').symm_apply_apply])

/-- Strong measurability of $q \mapsto A(\Phi_r(q)) g_1(q_1) g_2(q_2)$ on $\mathbb{R}^2$ under
local integrability of $A$ on $D$. -/
theorem aestronglyMeasurable_shockBlowup_mul (hA : LocallyIntegrableOn A D volume)
    (hg₁ : Continuous g₁) (hs₁ : ∀ s : ℝ, 2 < |s| → g₁ s = 0)
    (hg₂ : Continuous g₂) (hs₂ : ∀ s : ℝ, 2 < |s| → g₂ s = 0) (hr : 0 < r)
    (hsub : ∀ q : ℝ × ℝ, ‖q‖ ≤ 3 → shockBlowupHomeomorph t₀ x₀ σ hr.ne' q ∈ D) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦
      A (shockBlowupHomeomorph t₀ x₀ σ hr.ne' q) * (g₁ q.1 * g₂ q.2)) volume := by
  let Φ := shockBlowupHomeomorph t₀ x₀ σ hr.ne'
  have hmap : AEStronglyMeasurable
      (fun p ↦ A p * (r⁻¹ ^ 2 * (g₁ (Φ.symm p).1 * g₂ (Φ.symm p).2)))
      (Measure.map Φ volume) := by
    rw [measure_map_shockBlowupHomeomorph t₀ x₀ σ hr]
    exact (integrable_shockBlowup hA hg₁ hs₁ hg₂ hs₂ hr hsub).aestronglyMeasurable.mono_ac
      Measure.smul_absolutelyContinuous
  exact ((Φ.measurableEmbedding.aestronglyMeasurable_map_iff.mp hmap).const_mul (r ^ 2)).congr
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.comp_apply]; rw [Φ.symm_apply_apply]; field_simp [hr.ne']; ring)
end BlowupKernel

/-- Almost-everywhere avoidance of the rescaled shock graph under `shockBlowupHomeomorph`. -/
theorem ae_shockBlowup_off_graph {γ : ℝ → ℝ} {I : Set ℝ} (hγ : ContinuousOn γ I)
    {t₀ σ r δ : ℝ} (hr : 0 < r) (hsub : Metric.closedBall t₀ δ ⊆ I) :
    ∀ᵐ q : ℝ × ℝ ∂volume, |q.1| ≤ δ / r →
      (shockBlowupHomeomorph t₀ (γ t₀) σ hr.ne' q).2 ≠ γ (t₀ + r * q.1) := by
  classical
  let g : ℝ → ℝ := Set.piecewise (Set.Icc (-(δ / r)) (δ / r))
    (fun τ ↦ r⁻¹ * (γ (t₀ + r * τ) - γ t₀) - σ * τ) 0
  have hg : Measurable g := ContinuousOn.measurable_piecewise
    ((continuousOn_const.mul ((hγ.comp
      (by fun_prop : Continuous fun τ : ℝ ↦ t₀ + r * τ).continuousOn fun τ hτ ↦ hsub (by
        rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) hr.le).trans_eq
          (mul_div_cancel₀ δ hr.ne'))).sub continuousOn_const)).sub
      (continuousOn_const.mul continuousOn_id)) continuousOn_const isClosed_Icc.measurableSet
  have hae : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ g q.1 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)).compl).mpr
      (Filter.Eventually.of_forall fun x ↦
        (compl_mem_ae_iff.mpr Real.volume_singleton : ∀ᵐ y : ℝ ∂volume, y ≠ g x))
  filter_upwards [hae] with q hq hq1 heq
  change γ t₀ + r * (q.2 + σ * q.1) = _ at heq
  exact hq (by
    dsimp only [g]; rw [Set.piecewise_eq_of_mem _ _ _ (abs_le.mp hq1), ← heq]
    field_simp [hr.ne']; ring)

private lemma eventually_inv_add_one_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, ((k : ℝ) + 1)⁻¹ < c := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) c hc
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have h := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h

private lemma exists_bound_on_inter_closure {K S : Set (ℝ × ℝ)} (hK : IsCompact K)
    {aField : ℝ × ℝ → ℝ} (hc : ContinuousOn aField (closure S)) :
    ∃ C ≥ 0, ∀ p ∈ K, p ∈ S → ‖aField p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.inter_right isClosed_closure).exists_bound_of_continuousOn
    (hc.mono Set.inter_subset_right)
  exact ⟨max C 0, le_max_right C 0, fun p hpK hpS ↦
    (hC p ⟨hpK, subset_closure hpS⟩).trans (le_max_left C 0)⟩

private lemma ae_snd_ne_zero : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).mpr
    (Filter.Eventually.of_forall fun _ ↦ compl_mem_ae_iff.mpr Real.volume_singleton)

section BlowupLimit
variable {D : Set (ℝ × ℝ)} {I : Set ℝ} {γ : ℝ → ℝ} {t₀ : ℝ}
  {A aMinusField aPlusField : ℝ × ℝ → ℝ}

/-- Pointwise blow-up limit off the tangent shock line $\{q_2 = 0\}$ across a $C^1$ curve
$\gamma$. -/
theorem tendsto_shockBlowup_off_graph (hD : IsOpen D) (hI : IsOpen I) (hγ : ContDiffOn ℝ 1 γ I)
    (ht₀ : t₀ ∈ I) (htD : (t₀, γ t₀) ∈ D)
    (hcM : ContinuousOn aMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}))
    (hcP : ContinuousOn aPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}))
    (heqM : Set.EqOn A aMinusField {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1})
    (heqP : Set.EqOn A aPlusField {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2})
    {q : ℝ × ℝ} (hq : q.2 ≠ 0) :
    Filter.Tendsto (fun s : ℝ ↦ A (t₀ + s * q.1, γ t₀ + s * (q.2 + deriv γ t₀ * q.1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if q.2 < 0 then aMinusField (t₀, γ t₀) else aPlusField (t₀, γ t₀))) := by
  have hp_tend : Filter.Tendsto
      (fun s : ℝ ↦ (t₀ + s * q.1, γ t₀ + s * (q.2 + deriv γ t₀ * q.1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (t₀, γ t₀)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun s : ℝ ↦
        (t₀ + s * q.1, γ t₀ + s * (q.2 + deriv γ t₀ * q.1))).tendsto 0)
  have hquot : Filter.Tendsto (fun s : ℝ ↦ (γ (t₀ + s * q.1) - γ t₀) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv γ t₀ * q.1)) := by
    have hγ0 : HasDerivAt γ (deriv γ t₀) (t₀ + (0 : ℝ) * q.1) := by
      simpa using ((hγ.contDiffAt (hI.mem_nhds ht₀)).differentiableAt one_ne_zero).hasDerivAt
    simpa [zero_mul, add_zero, smul_eq_mul, div_eq_inv_mul, mul_comm] using (hγ0.comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).mul_const q.1).const_add t₀)).tendsto_slope_zero_right
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    refine tendsto_on_closure_of_eventually_mem hp_tend hcM heqM ?_
    filter_upwards [hp_tend.eventually (hD.mem_nhds htD),
      hquot.eventually (Ioi_mem_nhds (by linarith : q.2 + deriv γ t₀ * q.1 < deriv γ t₀ * q.1)),
      self_mem_nhdsWithin] with s hsD hsq (hs_pos : 0 < s)
    exact ⟨hsD, by linarith [(lt_div_iff₀ hs_pos).mp hsq]⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
    refine tendsto_on_closure_of_eventually_mem hp_tend hcP heqP ?_
    filter_upwards [hp_tend.eventually (hD.mem_nhds htD),
      hquot.eventually (Iio_mem_nhds (by linarith : deriv γ t₀ * q.1 < q.2 + deriv γ t₀ * q.1)),
      self_mem_nhdsWithin] with s hsD hsq (hs_pos : 0 < s)
    exact ⟨hsD, by linarith [(div_lt_iff₀ hs_pos).mp hsq]⟩

/-- Dominated-convergence blow-up limit of $\int_{\mathbb{R}^2} A(\Phi_{r_k}(q)) g_1(q_1) g_2(q_2)$
along $r_k = (k + 1)^{-1}$ across a $C^1$ curve $\gamma$. -/
lemma tendsto_integral_shockBlowup (hD : IsOpen D) (hI : IsOpen I) (hγ : ContDiffOn ℝ 1 γ I)
    (ht₀ : t₀ ∈ I) (htD : (t₀, γ t₀) ∈ D) (hA : LocallyIntegrableOn A D volume)
    (hcM : ContinuousOn aMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}))
    (hcP : ContinuousOn aPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}))
    (heqM : Set.EqOn A aMinusField {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1})
    (heqP : Set.EqOn A aPlusField {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2})
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁) (hs₁ : ∀ s : ℝ, 2 < |s| → g₁ s = 0)
    (hg₂ : Continuous g₂) (hs₂ : ∀ s : ℝ, 2 < |s| → g₂ s = 0) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ q : ℝ × ℝ,
      A (shockBlowupHomeomorph t₀ (γ t₀) (deriv γ t₀)
        (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0) q) * (g₁ q.1 * g₂ q.2)) Filter.atTop
      (nhds ((∫ τ : ℝ, g₁ τ) * ∫ y : ℝ,
        (if y < 0 then aMinusField (t₀, γ t₀) else aPlusField (t₀, γ t₀)) * g₂ y)) := by
  let σ := deriv γ t₀; have hR : 0 < 3 * (1 + |σ|) := by positivity
  let G : ℝ × ℝ → ℝ := fun q ↦ g₁ q.1 * g₂ q.2
  let r : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < r k := fun _ ↦ by positivity
  obtain ⟨δ₁, hδ₁, hsubD⟩ := Metric.isOpen_iff.mp hD (t₀, γ t₀) htD
  obtain ⟨δ₂, hδ₂, hsubI⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  let δ := min (δ₁ / 2) (δ₂ / 2)
  have hKD : Metric.closedBall (t₀, γ t₀) δ ⊆ D :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ₁))).trans hsubD
  have hsubI' : Metric.closedBall t₀ δ ⊆ I :=
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ₂))).trans hsubI
  obtain ⟨CM, _, hCM⟩ := exists_bound_on_inter_closure (ProperSpace.isCompact_closedBall _ _) hcM
  obtain ⟨CP, _, hCP⟩ := exists_bound_on_inter_closure (ProperSpace.isCompact_closedBall _ _) hcP
  obtain ⟨N, hrk_lt⟩ := Filter.eventually_atTop.mp (eventually_inv_add_one_lt
    (div_pos (lt_min (half_pos hδ₁) (half_pos hδ₂)) hR))
  rw [show (∫ τ : ℝ, g₁ τ) * ∫ y : ℝ,
      (if y < 0 then aMinusField (t₀, γ t₀) else aPlusField (t₀, γ t₀)) * g₂ y =
      ∫ q : ℝ × ℝ, (if q.2 < 0 then aMinusField (t₀, γ t₀) else aPlusField (t₀, γ t₀)) * G q by
    rw [Measure.volume_eq_prod, ← integral_prod_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [G]; ring)]
  refine (Filter.tendsto_add_atTop_iff_nat N).mp
    (tendsto_integral_of_dominated_convergence (F := fun k q ↦
      A (shockBlowupHomeomorph t₀ (γ t₀) σ (hr_pos (k + N)).ne' q) * G q) _
      (fun k ↦ aestronglyMeasurable_shockBlowup_mul hA hg₁ hs₁ hg₂ hs₂ (hr_pos (k + N))
        fun _ hq ↦ hKD (shockBlowup_mem_closedBall (hr_pos _)
          (hrk_lt _ (Nat.le_add_left N k)) hq))
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        ((((hg₁.comp continuous_fst).mul (hg₂.comp continuous_snd)).norm.const_mul
          (max CM CP)).continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall 0 3)))
      (fun k ↦ ?_) ?_)
  · filter_upwards [ae_shockBlowup_off_graph hγ.continuousOn (hr_pos (k + N)) hsubI'] with q hq
    by_cases hqR : q ∈ Metric.closedBall (0 : ℝ × ℝ) 3
    · rw [Set.indicator_of_mem hqR, norm_mul]; have hqn : ‖q‖ ≤ 3 := by simpa using hqR
      have hq1 : |q.1| ≤ δ / r (k + N) :=
        (((Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans hqn).trans
          (by nlinarith [abs_nonneg σ])).trans ((le_div_iff₀ (hr_pos _)).mpr
            ((mul_le_mul_of_nonneg_left (hrk_lt _ (Nat.le_add_left N k)).le hR.le).trans_eq
              (by rw [mul_comm]; exact div_mul_cancel₀ δ hR.ne')))
      have hpK := shockBlowup_mem_closedBall (t₀ := t₀) (x₀ := γ t₀) (hr_pos _)
        (hrk_lt _ (Nat.le_add_left N k)) hqn
      rcases lt_or_gt_of_ne (hq hq1) with hlt | hgt
      · rw [heqM ⟨hKD hpK, hlt⟩]
        exact mul_le_mul_of_nonneg_right
          ((hCM _ hpK ⟨hKD hpK, hlt⟩).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [heqP ⟨hKD hpK, hgt⟩]
        exact mul_le_mul_of_nonneg_right
          ((hCP _ hpK ⟨hKD hpK, hgt⟩).trans (le_max_right _ _)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hqR]; dsimp only [G]
      rw [mul_prod_eq_zero_of_norm_ge hs₁ hs₂
        (le_of_not_gt fun hlt ↦ hqR (by simpa using hlt.le)), mul_zero, norm_zero]
  · exact ae_snd_ne_zero.mono fun q hq ↦
      ((tendsto_shockBlowup_off_graph hD hI hγ ht₀ htD hcM hcP heqM heqP hq).comp
        ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Filter.Eventually.of_forall hr_pos)).comp (Filter.tendsto_add_atTop_nat N))).mul_const _
end BlowupLimit

/-- Standard smooth bump function on $\mathbb{R}$ equal to $1$ on $[-1, 1]$ and supported in
$[-2, 2]$. -/
noncomputable def stdShockBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Inner plateau radius of `stdShockBump` equals $1$. -/
@[simp, grind =] lemma stdShockBump_rIn : stdShockBump.rIn = 1 := rfl

/-- Outer support radius of `stdShockBump` equals $2$. -/
@[simp, grind =] lemma stdShockBump_rOut : stdShockBump.rOut = 2 := rfl

/-- Value $\beta(0) = 1$ of `stdShockBump` at the origin. -/
lemma stdShockBump_zero : stdShockBump 0 = 1 :=
  stdShockBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

private lemma continuous_stdShockBump : Continuous (stdShockBump : ℝ → ℝ) :=
  (stdShockBump.contDiff (n := (1 : ℕ∞))).continuous

private lemma continuous_deriv_stdShockBump : Continuous (deriv (stdShockBump : ℝ → ℝ)) :=
  (stdShockBump.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl

/-- `stdShockBump` vanishes outside $[-2, 2]$. -/
lemma stdShockBump_eq_zero {s : ℝ} (hs : 2 < |s|) : stdShockBump s = 0 :=
  stdShockBump.zero_of_le_dist (by simpa [Real.dist_eq] using hs.le)

/-- The derivative of `stdShockBump` vanishes strictly outside $[-2, 2]$. -/
lemma deriv_stdShockBump_eq_zero {s : ℝ} (hs : 2 < |s|) : deriv stdShockBump s = 0 := by
  simpa using Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
    ((isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_abs).mem_nhds hs)
    fun _ hz ↦ stdShockBump_eq_zero hz)

/-- Strict positivity of $\int_{\mathbb{R}} \beta(\tau)\,d\tau > 0$ for `stdShockBump`. -/
theorem integral_stdShockBump_pos : 0 < ∫ τ : ℝ, stdShockBump τ :=
  integral_pos_of_integrable_nonneg_ne_zero continuous_stdShockBump
    (continuous_stdShockBump.integrable_of_hasCompactSupport stdShockBump.hasCompactSupport)
    (fun _ ↦ stdShockBump.nonneg) (by rw [stdShockBump_zero]; exact one_ne_zero)

private lemma integral_step_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (c a b : ℝ) :
    ∫ y : ℝ, (if y < c then a else b) * deriv f y = (a - b) * f c := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hsupp.isCompact.isBounded
  let R : ℝ := max |c| (max R₀ 0) + 1
  have hR : R₀ < R ∧ -R ≤ c ∧ c ≤ R ∧ 0 ≤ R :=
    ⟨by linarith [le_max_left R₀ 0, le_max_right |c| (max R₀ 0)],
     by linarith [neg_abs_le c, le_max_left |c| (max R₀ 0)],
     by linarith [le_abs_self c, le_max_left |c| (max R₀ 0)],
     by linarith [le_max_right R₀ 0, le_max_right |c| (max R₀ 0)]⟩
  have hf0 : ∀ y, R₀ < |y| → f y = 0 := fun y hy ↦ Classical.byContradiction fun hne ↦ by
    have hm := hR₀ (subset_tsupport f hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm; linarith
  have hae1 : ∀ᵐ y : ℝ, y ∈ Set.uIoc (-R) c →
      (if y < c then a else b) * deriv f y = a * deriv f y :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr Real.volume_singleton : ∀ᵐ y : ℝ, y ≠ c)
      fun y hyc hy ↦ by
        rw [Set.uIoc_of_le hR.2.1] at hy
        rw [ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hy.2 hyc)).elim]
  have hae2 : ∀ᵐ y : ℝ, y ∈ Set.uIoc c R →
      (if y < c then a else b) * deriv f y = b * deriv f y :=
    Filter.Eventually.of_forall fun y hy ↦ by
      rw [Set.uIoc_of_le hR.2.2.1] at hy
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.1.le h).elim]
  have hci := hf.continuous_deriv le_rfl; have hd := fun x ↦ hf.differentiable one_ne_zero x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun y hy ↦ by
      have hgt : R₀ < |y| := by
        rcases not_and_or.mp hy with h1 | h2
        · exact hR.1.trans_le ((by linarith [not_lt.mp h1] : R ≤ -y).trans (neg_le_abs y))
        · exact hR.1.trans ((not_le.mp h2).trans_le (le_abs_self y))
      simp [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun z hz ↦ hf0 z hz)],
    ← intervalIntegral.integral_of_le (hR.2.1.trans hR.2.2.1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (((continuous_const.mul hci).intervalIntegrable (-R) c).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ h hy ↦ (h hy).symm)))
      (((continuous_const.mul hci).intervalIntegrable c R).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae2.mono fun _ h hy ↦ (h hy).symm))),
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hd x) (hci.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hd x) (hci.intervalIntegrable _ _),
    hf0 R (by rw [abs_of_nonneg hR.2.2.2]; exact hR.1),
    hf0 (-R) (by rw [abs_neg, abs_of_nonneg hR.2.2.2]; exact hR.1)]
  ring

/-- Pairing a step function jumping from `aMinus` to `aPlus` at $0$ against `deriv stdShockBump`
evaluates to `aMinus - aPlus`. -/
lemma integral_step_deriv_stdShockBump (aMinus aPlus : ℝ) :
    ∫ y : ℝ, (if y < 0 then aMinus else aPlus) * deriv stdShockBump y = aMinus - aPlus := by
  rw [integral_step_mul_deriv stdShockBump.contDiff stdShockBump.hasCompactSupport 0 aMinus aPlus,
    stdShockBump_zero, mul_one]

/-- Shock-aligned blow-up test function
$\varphi_r(t, x) = r^{-1} b((t - t_0)/r) b((x - x_0)/r - \sigma (t - t_0)/r)$. -/
noncomputable def rescaledShockTest (t₀ x₀ σ r : ℝ) (p : ℝ × ℝ) : ℝ :=
  r⁻¹ * (stdShockBump ((p.1 - t₀) / r) *
    stdShockBump ((p.2 - x₀) / r - σ * ((p.1 - t₀) / r)))

/-- Pointwise evaluation formula for `rescaledShockTest`. -/
@[simp, grind =] lemma rescaledShockTest_apply (t₀ x₀ σ r : ℝ) (p : ℝ × ℝ) :
    rescaledShockTest t₀ x₀ σ r p = r⁻¹ * (stdShockBump ((p.1 - t₀) / r) *
      stdShockBump ((p.2 - x₀) / r - σ * ((p.1 - t₀) / r))) := rfl

/-- For large $k \in \mathbb{N}$, `rescaledShockTest` at scale $(k + 1)^{-1}$ around
$(t_0, x_0) \in D$ is a nonnegative $C_c^\infty(D)$ test function. -/
theorem eventually_isNonnegSmoothCompactTestOn_rescaledShockTest {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {t₀ x₀ : ℝ} (htD : (t₀, x₀) ∈ D) (σ : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      IsNonnegSmoothCompactTestOn D (rescaledShockTest t₀ x₀ σ ((k : ℝ) + 1)⁻¹) := by
  have hb_cd : ContDiff ℝ ∞ (stdShockBump : ℝ → ℝ) := stdShockBump.contDiff
  obtain ⟨δ, hδ, hsubD⟩ := Metric.isOpen_iff.mp hD (t₀, x₀) htD
  obtain ⟨N, hrk_lt⟩ := Filter.eventually_atTop.mp (eventually_inv_add_one_lt
    (div_pos (half_pos hδ) (by positivity : 0 < 3 * (1 + |σ|))))
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  let rk : ℝ := ((k : ℝ) + 1)⁻¹; have hrk_pos : 0 < rk := by positivity
  let Φ := shockBlowupHomeomorph t₀ x₀ σ hrk_pos.ne'
  have hts : tsupport (rescaledShockTest t₀ x₀ σ rk) ⊆ Metric.closedBall (t₀, x₀) (δ / 2) :=
    closure_minimal (fun p hp ↦ Classical.byContradiction fun hnp ↦ hp (by
      have h3 : 3 ≤ ‖Φ.symm p‖ := le_of_not_gt fun hlt ↦ hnp
        (Φ.apply_symm_apply p ▸ shockBlowup_mem_closedBall hrk_pos (hrk_lt k hk) hlt.le)
      exact (congrArg (rk⁻¹ * ·) (mul_prod_eq_zero_of_norm_ge (q := Φ.symm p)
        (fun _ ↦ stdShockBump_eq_zero) (fun _ ↦ stdShockBump_eq_zero) h3)).trans (mul_zero _)))
      Metric.isClosed_closedBall
  have hcd1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 - t₀) / rk) :=
    (contDiff_fst.sub contDiff_const).div_const rk
  exact ⟨⟨contDiff_const.mul ((hb_cd.comp hcd1).mul
      (hb_cd.comp (((contDiff_snd.sub contDiff_const).div_const rk).sub
        (contDiff_const.mul hcd1)))),
    HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall _ _)
      fun _ hp ↦ hts (subset_tsupport _ hp),
    hts.trans ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsubD)⟩,
    fun _ ↦ mul_nonneg (inv_nonneg.mpr hrk_pos.le)
      (mul_nonneg stdShockBump.nonneg stdShockBump.nonneg)⟩

private lemma hasDerivAt_stdShockBump_div_sub (c₀ d₀ c₁ r τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ stdShockBump (d₀ + c₁ * ((s - c₀) / r)))
      (deriv stdShockBump (d₀ + c₁ * ((τ - c₀) / r)) * (c₁ * r⁻¹)) τ := by
  have hb1 : ContDiff ℝ 1 (stdShockBump : ℝ → ℝ) := stdShockBump.contDiff
  have hlin : HasDerivAt (fun s : ℝ ↦ d₀ + c₁ * ((s - c₀) / r)) (c₁ * r⁻¹) τ := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm] using
      (((hasDerivAt_id τ).sub_const c₀).div_const r).const_mul c₁ |>.const_add d₀
  exact ((hb1.differentiable one_ne_zero _).hasDerivAt.comp τ hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Blow-up change-of-variables identity decomposing the space-time pairing against
`rescaledShockTest` into rescaled bump-kernel integrals. -/
theorem setIntegral_rescaledShockTest_eq {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {A B : ℝ × ℝ → ℝ} (hA : LocallyIntegrableOn A D volume)
    (hB : LocallyIntegrableOn B D volume) {t₀ x₀ σ r : ℝ} (hr : 0 < r)
    (hsub : ∀ q : ℝ × ℝ, ‖q‖ ≤ 3 → shockBlowupHomeomorph t₀ x₀ σ hr.ne' q ∈ D) :
    ∫ p in D, (A p * deriv (fun t ↦ rescaledShockTest t₀ x₀ σ r (t, p.2)) p.1 +
        B p * deriv (fun x ↦ rescaledShockTest t₀ x₀ σ r (p.1, x)) p.2) =
      ((∫ q : ℝ × ℝ, A (shockBlowupHomeomorph t₀ x₀ σ hr.ne' q) *
          (deriv stdShockBump q.1 * stdShockBump q.2)) +
        ∫ q : ℝ × ℝ, A (shockBlowupHomeomorph t₀ x₀ σ hr.ne' q) *
          ((-σ * stdShockBump q.1) * deriv stdShockBump q.2)) +
      ∫ q : ℝ × ℝ, B (shockBlowupHomeomorph t₀ x₀ σ hr.ne' q) *
        (stdShockBump q.1 * deriv stdShockBump q.2) := by
  have hbc := continuous_stdShockBump; have hbdc := continuous_deriv_stdShockBump
  have h0b : ∀ s : ℝ, 2 < |s| → stdShockBump s = 0 := fun _ ↦ stdShockBump_eq_zero
  have h0d : ∀ s : ℝ, 2 < |s| → deriv stdShockBump s = 0 := fun _ ↦ deriv_stdShockBump_eq_zero
  have h0s : ∀ s : ℝ, 2 < |s| → -σ * stdShockBump s = 0 := fun _ hs ↦ by rw [h0b _ hs, mul_zero]
  let Φ := shockBlowupHomeomorph t₀ x₀ σ hr.ne'; let b : ℝ → ℝ := stdShockBump
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ A p * (r⁻¹ ^ 2 * (deriv b (Φ.symm p).1 * b (Φ.symm p).2))
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ A p * (r⁻¹ ^ 2 * ((-σ * b (Φ.symm p).1) * deriv b (Φ.symm p).2))
  let f₃ : ℝ × ℝ → ℝ := fun p ↦ B p * (r⁻¹ ^ 2 * (b (Φ.symm p).1 * deriv b (Φ.symm p).2))
  have hdt : ∀ p : ℝ × ℝ, deriv (fun t ↦ rescaledShockTest t₀ x₀ σ r (t, p.2)) p.1 =
      r⁻¹ ^ 2 * (deriv b (Φ.symm p).1 * b (Φ.symm p).2) +
        r⁻¹ ^ 2 * ((-σ * b (Φ.symm p).1) * deriv b (Φ.symm p).2) := fun p ↦ by
    have hd1 := hasDerivAt_stdShockBump_div_sub t₀ 0 1 r p.1
    have hd2 := hasDerivAt_stdShockBump_div_sub t₀ ((p.2 - x₀) / r) (-σ) r p.1
    simp only [zero_add, one_mul, neg_mul, ← sub_eq_add_neg] at hd1 hd2
    change deriv (fun t ↦ r⁻¹ * ((fun s ↦ b ((s - t₀) / r)) *
      fun s ↦ b ((p.2 - x₀) / r - σ * ((s - t₀) / r))) t) p.1 = _
    rw [((hd1.mul hd2).const_mul r⁻¹).deriv]; dsimp only [Φ, b, shockBlowupHomeomorph_symm_apply]
    ring
  have hdx : ∀ p : ℝ × ℝ, deriv (fun x ↦ rescaledShockTest t₀ x₀ σ r (p.1, x)) p.2 =
      r⁻¹ ^ 2 * (b (Φ.symm p).1 * deriv b (Φ.symm p).2) := fun p ↦ by
    have hdx0 := (hasDerivAt_stdShockBump_div_sub x₀ (-(σ * ((p.1 - t₀) / r))) 1 r
      p.2).const_mul (b ((p.1 - t₀) / r)) |>.const_mul r⁻¹
    rw [show (fun x ↦ rescaledShockTest t₀ x₀ σ r (p.1, x)) = fun x ↦ r⁻¹ *
        (b ((p.1 - t₀) / r) * b (-(σ * ((p.1 - t₀) / r)) + 1 * ((x - x₀) / r))) from
      funext fun _ ↦ by rw [rescaledShockTest_apply]; congr 2; congr 1; ring, hdx0.deriv]
    dsimp only [Φ, b, shockBlowupHomeomorph_symm_apply]; simp only [one_mul, neg_add_eq_sub]; ring
  have hi1 : IntegrableOn f₁ D volume :=
    (integrable_shockBlowup hA hbdc h0d hbc h0b hr hsub).integrableOn
  have hi2 : IntegrableOn f₂ D volume :=
    (integrable_shockBlowup hA (continuous_const.mul hbc) h0s hbdc h0d hr hsub).integrableOn
  have hi3 : IntegrableOn f₃ D volume :=
    (integrable_shockBlowup hB hbc h0b hbdc h0d hr hsub).integrableOn
  have hi12 : Integrable (fun p ↦ f₁ p + f₂ p) (volume.restrict D) := hi1.add hi2
  rw [setIntegral_congr_fun hD.measurableSet (g := fun p ↦ (f₁ p + f₂ p) + f₃ p)
      (fun p _ ↦ by dsimp only [f₁, f₂, f₃]; rw [hdt, mul_add, hdx]),
    integral_add hi12 hi3.integrable, integral_add hi1.integrable hi2.integrable]
  dsimp only [f₁, f₂, f₃, Φ, b]
  rw [setIntegral_shockBlowup_eq h0d h0b hr hsub, setIntegral_shockBlowup_eq h0s h0d hr hsub,
    setIntegral_shockBlowup_eq h0b h0d hr hsub]

/-- Asymptotic limit of the space-time pairing against `rescaledShockTest` as $k \to \infty$
across a $C^1$ shock curve $\gamma$. -/
theorem tendsto_integral_rescaledShockTest {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {I : Set ℝ} (hI : IsOpen I) {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (htD : (t₀, γ t₀) ∈ D)
    {A aMinusField aPlusField B bMinusField bPlusField : ℝ × ℝ → ℝ}
    (hA : LocallyIntegrableOn A D volume) (hB : LocallyIntegrableOn B D volume)
    (hcAM : ContinuousOn aMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}))
    (hcAP : ContinuousOn aPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}))
    (heqAM : Set.EqOn A aMinusField {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1})
    (heqAP : Set.EqOn A aPlusField {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2})
    (hcBM : ContinuousOn bMinusField (closure {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1}))
    (hcBP : ContinuousOn bPlusField (closure {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}))
    (heqBM : Set.EqOn B bMinusField {p : ℝ × ℝ | p ∈ D ∧ p.2 < γ p.1})
    (heqBP : Set.EqOn B bPlusField {p : ℝ × ℝ | p ∈ D ∧ γ p.1 < p.2}) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ p in D,
      (A p * deriv (fun t ↦
          rescaledShockTest t₀ (γ t₀) (deriv γ t₀) ((k : ℝ) + 1)⁻¹ (t, p.2)) p.1 +
        B p * deriv (fun x ↦
          rescaledShockTest t₀ (γ t₀) (deriv γ t₀) ((k : ℝ) + 1)⁻¹ (p.1, x)) p.2))
      Filter.atTop
      (nhds ((∫ τ : ℝ, stdShockBump τ) *
        (deriv γ t₀ * (aPlusField (t₀, γ t₀) - aMinusField (t₀, γ t₀)) -
          (bPlusField (t₀, γ t₀) - bMinusField (t₀, γ t₀))))) := by
  have hbc := continuous_stdShockBump; have hbdc := continuous_deriv_stdShockBump
  let σ := deriv γ t₀; let Iβ := ∫ τ : ℝ, stdShockBump τ
  have h0b : ∀ s : ℝ, 2 < |s| → stdShockBump s = 0 := fun _ ↦ stdShockBump_eq_zero
  have h0d : ∀ s : ℝ, 2 < |s| → deriv stdShockBump s = 0 := fun _ ↦ deriv_stdShockBump_eq_zero
  have hsum := ((tendsto_integral_shockBlowup hD hI hγ ht₀ htD hA hcAM hcAP heqAM heqAP
      hbdc h0d hbc h0b).add
    (tendsto_integral_shockBlowup hD hI hγ ht₀ htD hA hcAM hcAP heqAM heqAP
      (g₁ := fun s ↦ -σ * stdShockBump s) (continuous_const.mul hbc)
      (fun _ hs ↦ by rw [h0b _ hs, mul_zero]) hbdc h0d)).add
    (tendsto_integral_shockBlowup hD hI hγ ht₀ htD hB hcBM hcBP heqBM heqBP hbc h0b hbdc h0d)
  obtain ⟨δ, hδ, hsubD⟩ := Metric.isOpen_iff.mp hD (t₀, γ t₀) htD
  obtain ⟨N, hrk_lt⟩ := Filter.eventually_atTop.mp (eventually_inv_add_one_lt
    (div_pos (half_pos hδ) (by positivity : 0 < 3 * (1 + |σ|))))
  rw [integral_deriv_eq_zero_of_hasCompactSupport stdShockBump.contDiff
      stdShockBump.hasCompactSupport, zero_mul, zero_add, integral_step_deriv_stdShockBump,
    integral_step_deriv_stdShockBump, integral_const_mul,
    show (-σ * Iβ) * (aMinusField (t₀, γ t₀) - aPlusField (t₀, γ t₀)) +
        Iβ * (bMinusField (t₀, γ t₀) - bPlusField (t₀, γ t₀)) =
      Iβ * (σ * (aPlusField (t₀, γ t₀) - aMinusField (t₀, γ t₀)) -
        (bPlusField (t₀, γ t₀) - bMinusField (t₀, γ t₀))) by ring] at hsum
  exact hsum.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦
    (setIntegral_rescaledShockTest_eq hD hA hB (by positivity : 0 < ((k : ℝ) + 1)⁻¹)
      fun _ hq ↦ ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsubD)
        (shockBlowup_mem_closedBall (by positivity) (hrk_lt k hk) hq)).symm⟩)

end ShockBlowup

/-! ### Section 3: Rankine–Hugoniot Jump Balance, Lax Dissipation, and Oleinik Admissibility -/

section RankineHugoniotAndOleinik

/-- Lax shock entropy dissipation $q(u_+(t)) - q(u_-(t)) \le \dot{\gamma}(t)(\eta(u_+(t)) -
\eta(u_-(t)))$ across any piecewise-$C^1$ shock curve for a distributional entropy subsolution. -/
theorem shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {Ω : Set E} {γ : ℝ → ℝ} {uMinusField uPlusField u : ℝ × ℝ → E} {η q : E → ℝ}
    (hu_shock : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) (hη : ContinuousOn η Ω)
    (hq : ContinuousOn q Ω) (hent : SatisfiesLaxEntropyIneqOn D η q u) {t : ℝ} (ht : t ∈ I) :
    SatisfiesShockEntropyDissipation η q (deriv γ t)
      (uMinusField (t, γ t)) (uPlusField (t, γ t)) := by
  have hlim := ge_of_tendsto (tendsto_integral_rescaledShockTest hu_shock.isOpen_domain
    hu_shock.isOpen_timeInterval hu_shock.contDiffOn_curve ht (hu_shock.curve_mem_domain ht)
    hent.locallyIntegrableOn_entropy hent.locallyIntegrableOn_entropyFlux
    (hη.comp hu_shock.contDiffOn_left.continuousOn hu_shock.mapsTo_left)
    (hη.comp hu_shock.contDiffOn_right.continuousOn hu_shock.mapsTo_right)
    (fun _ hp ↦ congrArg η (hu_shock.eqOn_left hp))
    (fun _ hp ↦ congrArg η (hu_shock.eqOn_right hp))
    (hq.comp hu_shock.contDiffOn_left.continuousOn hu_shock.mapsTo_left)
    (hq.comp hu_shock.contDiffOn_right.continuousOn hu_shock.mapsTo_right)
    (fun _ hp ↦ congrArg q (hu_shock.eqOn_left hp))
    (fun _ hp ↦ congrArg q (hu_shock.eqOn_right hp)))
    ((eventually_isNonnegSmoothCompactTestOn_rescaledShockTest hu_shock.isOpen_domain
      (hu_shock.curve_mem_domain ht) (deriv γ t)).mono fun _ hk ↦ hent.entropy_ineq hk)
  dsimp only [Function.comp_apply] at hlim
  rw [satisfiesShockEntropyDissipation_iff]; nlinarith [integral_stdShockBump_pos]

private lemma locallyIntegrableOn_clm_comp {X E F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {D : Set X} {μ : Measure X} {g : X → E}
    (hg : LocallyIntegrableOn g D μ) : LocallyIntegrableOn (fun p ↦ L (g p)) D μ :=
  fun p hp ↦ by obtain ⟨U, hU, hi⟩ := hg p hp; exact ⟨U, hU, L.integrable_comp hi⟩

private lemma deriv_fst_eq_fderiv_prod {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
  ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma deriv_snd_eq_fderiv_prod {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma eq_zero_and_derivs_of_notMem_tsupport {φ : ℝ × ℝ → ℝ}
    (h1 : ContDiff ℝ 1 φ) {p : ℝ × ℝ} (hnp : p ∉ tsupport φ) : φ p = 0 ∧
      deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h0 : φ =ᶠ[nhds p] 0 := Filter.eventually_of_mem
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnp)
    fun _ hq ↦ Classical.byContradiction fun hne ↦ hq (subset_tsupport φ hne)
  exact ⟨Classical.byContradiction fun hne ↦ hnp (subset_tsupport φ hne),
    by rw [deriv_fst_eq_fderiv_prod h1 p, h0.fderiv_eq]; simp,
    by rw [deriv_snd_eq_fderiv_prod h1 p, h0.fderiv_eq]; simp⟩

/-- Applying any continuous linear functional $L$ to a weak conservation-law solution produces a
distributional Lax entropy subsolution for the linear entropy pair $(L, L \circ F)$. -/
lemma satisfiesLaxEntropyIneqOn_clm_of_weakConservation {n : ℕ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsWeakConservationSolutionOn D F u)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    SatisfiesLaxEntropyIneqOn D L (fun v ↦ L (F v)) u := by
  refine ⟨locallyIntegrableOn_clm_comp L hu.locallyIntegrableOn_state,
    locallyIntegrableOn_clm_comp L hu.locallyIntegrableOn_flux, fun φ hk ↦ ?_⟩
  have hφ := hk.isSmoothCompactTestOn; have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hK := hφ.hasCompactSupport.isCompact; have hKD := hφ.tsupport_subset
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1 • u p +
      deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) D volume :=
    (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        have h0 := eq_zero_and_derivs_of_notMem_tsupport h1 hnp
        dsimp only [Pi.add_apply]; rw [h0.2.1, h0.2.2]; simp)).mp
      ((((hu.locallyIntegrableOn_state.mono_set hKD).integrableOn_isCompact hK).continuousOn_smul
        (by simp_rw [deriv_fst_eq_fderiv_prod h1]; exact Continuous.continuousOn (by fun_prop))
        hK).add
        (((hu.locallyIntegrableOn_flux.mono_set hKD).integrableOn_isCompact hK).continuousOn_smul
          (by simp_rw [deriv_snd_eq_fderiv_prod h1]; exact Continuous.continuousOn (by fun_prop))
          hK)) |>.integrableOn
  exact ((setIntegral_congr_fun hD.measurableSet fun p _ ↦ by
    dsimp only; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring).trans
      (((L.integral_comp_comm hint).trans (congrArg L (hu.weak_eq hφ))).trans (map_zero L))).ge

/-- Rankine–Hugoniot jump balance $F(u_+(t)) - F(u_-(t)) = \dot{\gamma}(t)(u_+(t) - u_-(t))$
across any piecewise-$C^1$ shock curve for a distributional weak conservation-law solution. -/
theorem rankineHugoniot_of_weakConservationSolutionOn_piecewiseC1 {n : ℕ} {D : Set (ℝ × ℝ)}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ → ℝ}
    {uMinusField uPlusField u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu_shock : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) (hF : ContinuousOn F Ω)
    (hu : IsWeakConservationSolutionOn D F u) {t : ℝ} (ht : t ∈ I) :
    SatisfiesRankineHugoniot F (deriv γ t) (uMinusField (t, γ t)) (uPlusField (t, γ t)) := by
  have hL : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      L (F (uPlusField (t, γ t))) - L (F (uMinusField (t, γ t))) ≤
        deriv γ t * (L (uPlusField (t, γ t)) - L (uMinusField (t, γ t))) := fun L ↦
    (satisfiesShockEntropyDissipation_iff ..).mp
      (shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1 hu_shock
        L.continuous.continuousOn (L.continuous.comp_continuousOn hF)
        (satisfiesLaxEntropyIneqOn_clm_of_weakConservation hu_shock.isOpen_domain hu L) ht)
  rw [satisfiesRankineHugoniot_iff]; ext i
  have h1 := hL (EuclideanSpace.proj i); have h2 := hL (-EuclideanSpace.proj i)
  simp only [neg_apply, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Equivalence between Oleinik's scalar chord condition and Kružkov's shock entropy dissipation
inequalities across all levels $k \in \mathbb{R}$ when Rankine–Hugoniot holds. -/
theorem oleinikChord_iff_kruzkovShockEntropyDissipation {F : ℝ → ℝ} {σ uMinus uPlus : ℝ}
    (hrh : SatisfiesRankineHugoniot F σ uMinus uPlus) :
    SatisfiesOleinikChordCondition F σ uMinus uPlus ↔
      ∀ k : ℝ, SatisfiesShockEntropyDissipation (fun s ↦ |s - k|)
        (fun s ↦ Real.sign (s - k) * (F s - F k)) σ uMinus uPlus := by
  have hrh' : F uPlus - F uMinus = σ * (uPlus - uMinus) := by
    simpa [satisfiesRankineHugoniot_iff] using hrh
  have hsign_abs : ∀ r : ℝ, Real.sign r * r = |r| := fun r ↦ by
    rcases lt_trichotomy r 0 with h | rfl | h <;>
      simp [*, Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos]
  have hkey : ∀ k : ℝ, SatisfiesShockEntropyDissipation (fun s ↦ |s - k|)
      (fun s ↦ Real.sign (s - k) * (F s - F k)) σ uMinus uPlus ↔
      (Real.sign (uPlus - k) - Real.sign (uMinus - k)) *
        (F uPlus - F k - σ * (uPlus - k)) ≤ 0 := fun k ↦ by
    rw [satisfiesShockEntropyDissipation_iff, ← hsign_abs (uPlus - k), ← hsign_abs (uMinus - k)]
    have heq : F uMinus - F k - σ * (uMinus - k) = F uPlus - F k - σ * (uPlus - k) := by linarith
    constructor <;> intro h <;> linarith [congrArg (Real.sign (uMinus - k) * ·) heq]
  refine ⟨fun hol k ↦ (hkey k).mpr ?_, fun hkr k hk ↦ ?_⟩
  · rcases eq_or_ne k uPlus with rfl | hneP; · simp
    rcases eq_or_ne k uMinus with rfl | hneM
    · rw [show F uPlus - F k - σ * (uPlus - k) = 0 by linarith, mul_zero]
    rcases lt_or_gt_of_ne hneM with hkM | hMk <;> rcases lt_or_gt_of_ne hneP with hkP | hPk
    · rw [Real.sign_of_pos (sub_pos.mpr hkP), Real.sign_of_pos (sub_pos.mpr hkM)]; simp
    · have h1 := (div_le_iff_of_neg (sub_neg.mpr hPk)).mp (hol.le_sigma (Or.inr ⟨hPk, hkM⟩))
      rw [Real.sign_of_neg (sub_neg.mpr hPk), Real.sign_of_pos (sub_pos.mpr hkM)]; linarith
    · have h1 := (div_le_iff₀ (sub_pos.mpr hkP)).mp (hol.le_sigma (Or.inl ⟨hMk, hkP⟩))
      rw [Real.sign_of_pos (sub_pos.mpr hkP), Real.sign_of_neg (sub_neg.mpr hMk)]; linarith
    · rw [Real.sign_of_neg (sub_neg.mpr hPk), Real.sign_of_neg (sub_neg.mpr hMk)]; simp
  · have h := (hkey k).mp (hkr k)
    have heq : F uMinus - F k - σ * (uMinus - k) = F uPlus - F k - σ * (uPlus - k) := by linarith
    rcases hk with ⟨hMk, hkP⟩ | ⟨hPk, hkM⟩
    · rw [Real.sign_of_pos (sub_pos.mpr hkP), Real.sign_of_neg (sub_neg.mpr hMk)] at h
      exact ⟨(div_le_iff₀ (sub_pos.mpr hkP)).mpr (by linarith),
        (le_div_iff_of_neg (sub_neg.mpr hMk)).mpr (by linarith)⟩
    · rw [Real.sign_of_neg (sub_neg.mpr hPk), Real.sign_of_pos (sub_pos.mpr hkM)] at h
      exact ⟨(div_le_iff_of_neg (sub_neg.mpr hPk)).mpr (by linarith),
        (le_div_iff₀ (sub_pos.mpr hkM)).mpr (by linarith)⟩

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h <;> simp [*, Real.sign_of_neg, Real.sign_of_pos]

private lemma measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 from
    funext fun r ↦ by rcases lt_trichotomy r 0 with h | rfl | h
                      · simp [Real.sign_of_neg h, h]
                      · simp
                      · simp [Real.sign_of_pos h, h, not_lt.mpr h.le]]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private lemma continuousOn_kruzkovScalarFlux {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin 1)} (hF : ContinuousOn F Ω) (k : ℝ) :
    ContinuousOn (fun s : ℝ ↦ Real.sign (s - k) * (F s 0 - F k 0)) Ω := fun s₀ hs₀ ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hfs₀ : ContinuousAt (fun s ↦ F s 0) s₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn hF).continuousAt
      (hΩ.mem_nhds hs₀)
  rcases lt_trichotomy s₀ k with hlt | rfl | hgt
  · exact ((hfs₀.sub (continuousAt_const (y := F k 0))).const_mul (-1)).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < k) ↦ by
        dsimp only; rw [Real.sign_of_neg (sub_neg.mpr hs)]; rfl)
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦
      ((Metric.tendsto_nhds.mp hfs₀.tendsto) ε hε).mono fun s hs ↦ ?_
    simpa [Real.dist_eq, abs_mul] using
      (mul_le_of_le_one_left (abs_nonneg _) (abs_real_sign_le_one (s - s₀))).trans_lt hs
  · exact ((hfs₀.sub (continuousAt_const (y := F k 0))).const_mul 1).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : k < s) ↦ by
        dsimp only; rw [Real.sign_of_pos (sub_pos.mpr hs)]; rfl)

private lemma locallyIntegrableOn_sign_mul_sub {D : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : LocallyIntegrableOn u D volume) (hv : LocallyIntegrableOn v D volume) (k c : ℝ) :
    LocallyIntegrableOn (fun p ↦ Real.sign (u p - k) * (v p - c)) D volume := fun p hp ↦ by
  obtain ⟨U, hU, hvi⟩ := (hv.sub (locallyIntegrableOn_const c)) p hp
  obtain ⟨V, hV, hui⟩ := (hu.sub (locallyIntegrableOn_const k)) p hp
  have hs_asm := (measurable_real_sign.comp_aemeasurable
    (hui.mono_set
      (Set.inter_subset_right (s := U))).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact ⟨U ∩ V, Filter.inter_mem hU hV, Integrable.mono (hvi.mono_set Set.inter_subset_left)
    (hs_asm.mul (hvi.mono_set Set.inter_subset_left).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Function.comp_apply, Pi.sub_apply]; rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_real_sign_le_one _))⟩

private noncomputable def euclid1SpaceTimeHomeomorph : ℝ × ℝ ≃ₜ ℝ × EuclideanSpace ℝ (Fin 1) :=
  (Homeomorph.refl ℝ).prodCongr euclid1Equiv.toHomeomorph

private lemma measurePreserving_euclid1SpaceTimeHomeomorph :
    MeasurePreserving euclid1SpaceTimeHomeomorph volume volume := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod euclid1Equiv.measurePreserving

private lemma isOpen_preimage_euclid1 {D : Set (ℝ × ℝ)} (hD : IsOpen D) :
    IsOpen (Prod.map id euclid1Equiv.symm ⁻¹' D) :=
  hD.preimage (continuous_fst.prodMk (euclid1Equiv.symm.continuous.comp continuous_snd))

private lemma preimage_euclid1SpaceTimeHomeomorph (D : Set (ℝ × ℝ)) :
    euclid1SpaceTimeHomeomorph ⁻¹' (Prod.map id euclid1Equiv.symm ⁻¹' D) = D := by
  ext ⟨s, x⟩; simp [euclid1SpaceTimeHomeomorph]

/-- One-dimensional distributional Kružkov entropy inequality bridged from `EuclideanSpace` on
$\mathbb{R}^1$ to a Lax scalar entropy inequality on $D \subseteq \mathbb{R}^2$. -/
theorem satisfiesLaxEntropyIneqOn_of_satisfiesKruzkovEntropyOn_euclid1
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u : ℝ × ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hent : SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹' D) F
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2))) (k : ℝ) :
    SatisfiesLaxEntropyIneqOn D (fun s ↦ |s - k|)
      (fun s ↦ Real.sign (s - k) * (F s 0 - F k 0)) u := by
  let e := euclid1SpaceTimeHomeomorph; have hmp := measurePreserving_euclid1SpaceTimeHomeomorph
  have hmaps : Set.MapsTo e D (Prod.map id euclid1Equiv.symm ⁻¹' D) := fun _ hp ↦ by
    rwa [← Set.mem_preimage, preimage_euclid1SpaceTimeHomeomorph]
  have hlu : LocallyIntegrableOn u D volume := by
    have h := locallyIntegrableOn_comp_homeomorph e hmp hD (isOpen_preimage_euclid1 hD) hmaps
      hent.locallyIntegrableOn
    rwa [show (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ u (p.1, euclid1Equiv.symm p.2)) ∘ e = u
      from funext fun _ ↦ by simp [e, euclid1SpaceTimeHomeomorph]] at h
  have hlF : LocallyIntegrableOn (fun p ↦ F (u p) 0) D volume := by
    have h := locallyIntegrableOn_clm_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (locallyIntegrableOn_comp_homeomorph (g := fun p ↦ F (u (p.1, euclid1Equiv.symm p.2)))
        e hmp hD (isOpen_preimage_euclid1 hD) hmaps hent.locallyIntegrableOn_flux)
    rwa [show (fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (((fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
          F (u (p.1, euclid1Equiv.symm p.2))) ∘ e) p)) = fun p ↦ F (u p) 0
      from funext fun _ ↦ by simp [e, euclid1SpaceTimeHomeomorph]] at h
  refine ⟨by simpa only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs] using
      (hlu.sub (locallyIntegrableOn_const k)).norm,
    locallyIntegrableOn_sign_mul_sub hlu hlF k (F k 0), fun φ hφ ↦ ?_⟩
  let ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := φ ∘ e.symm
  have hin := hent.entropy_ineq k (isNonnegSmoothCompactTestOn_comp_symm (D₁ := D)
    (D₂ := Prod.map id euclid1Equiv.symm ⁻¹' D) e
    (contDiff_fst.prodMk (euclid1Equiv.symm.contDiff.comp contDiff_snd)) (fun _ hp hm ↦ hp hm) hφ)
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding,
    preimage_euclid1SpaceTimeHomeomorph] at hin
  refine hin.trans_eq (setIntegral_congr_fun hD.measurableSet fun p _ ↦ ?_)
  have h1 : ContDiff ℝ 1 (fun r ↦ φ (p.1, r)) :=
    (hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)).comp (by fun_prop)
  have hf := ((h1.differentiable one_ne_zero p.2).hasDerivAt.hasFDerivAt.comp (euclid1Equiv p.2)
    euclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change _ = _
  rw [show e p = (p.1, euclid1Equiv p.2) from rfl]; dsimp only
  rw [euclid1Equiv.symm_apply_apply,
    show deriv (fun s ↦ ψ (s, euclid1Equiv p.2)) p.1 = deriv (fun s ↦ φ (s, p.2)) p.1 from
      congrArg (fun g ↦ deriv g p.1) (funext fun _ ↦ by simp [ψ, e, euclid1SpaceTimeHomeomorph]),
    show (fun x ↦ ψ (p.1, x)) =
      (fun r ↦ φ (p.1, r)) ∘ euclid1Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      from rfl, hf]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, euclid1Equiv_symm_apply,
    ContinuousLinearMap.toSpanSingleton_apply, kruzkovVectorFlux_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, Prod.mk.eta]

/-- Converse bridge: if a locally integrable scalar field $u$ and flux $F \circ u$ satisfy the
Lax scalar entropy inequality for every Kružkov pair $(|s - k|, \mathrm{sgn}(s - k)(F(s)_0 -
F(k)_0))$ on an open domain $D \subseteq \mathbb{R}^2$, then $u$ satisfies
`SatisfiesKruzkovEntropyOn` on $\mathbb{R} \times \mathbb{R}^1$. -/
theorem satisfiesKruzkovEntropyOn_euclid1_of_forall_lax {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {u : ℝ × ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : LocallyIntegrableOn u D volume) (hFu : LocallyIntegrableOn (F ∘ u) D volume)
    (hlax : ∀ k : ℝ, SatisfiesLaxEntropyIneqOn D (fun s ↦ |s - k|)
      (fun s ↦ Real.sign (s - k) * (F s 0 - F k 0)) u) :
    SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹' D) F
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2)) := by
  let e := euclid1SpaceTimeHomeomorph; have hmp := measurePreserving_euclid1SpaceTimeHomeomorph
  have hmp_symm : MeasurePreserving e.symm volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod euclid1Equiv.symm.measurePreserving
  have hDe := isOpen_preimage_euclid1 hD
  refine ⟨locallyIntegrableOn_comp_homeomorph e.symm hmp_symm hDe hD (fun _ hp ↦ hp) hu,
    locallyIntegrableOn_comp_homeomorph e.symm hmp_symm hDe hD (fun _ hp ↦ hp) hFu,
    fun k ψ hψ ↦ ?_⟩
  have hin := (hlax k).entropy_ineq (isNonnegSmoothCompactTestOn_comp_symm
    (D₁ := Prod.map id euclid1Equiv.symm ⁻¹' D) (D₂ := D) e.symm
    (contDiff_fst.prodMk (euclid1Equiv.contDiff.comp contDiff_snd))
    (fun p hp hm ↦ hp ((Prod.ext rfl (euclid1Equiv.symm_apply_apply p.2) :
      Prod.map id euclid1Equiv.symm (e.symm.symm p) = p) ▸ hm)) hψ)
  simp only [Homeomorph.symm_symm] at hin
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, preimage_euclid1SpaceTimeHomeomorph]
  refine hin.trans_eq (setIntegral_congr_fun hD.measurableSet fun p _ ↦ ?_)
  have h1 : ContDiff ℝ 1 (fun x ↦ ψ (p.1, x)) :=
    (hψ.isSmoothCompactTestOn.contDiff.of_le (by simp)).comp (by fun_prop)
  have hdx : deriv (fun r ↦ (ψ ∘ e) (p.1, r)) p.2 =
      fderiv ℝ (fun x ↦ ψ (p.1, x)) (euclid1Equiv p.2) (euclid1Equiv 1) :=
    ((h1.differentiable one_ne_zero (euclid1Equiv p.2)).hasFDerivAt.comp_hasDerivAt p.2
      (euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2
        (hasDerivAt_id p.2))).deriv
  have hvec : kruzkovVectorFlux F k (u p) =
      (Real.sign (u p - k) * (F (u p) 0 - F k 0)) • euclid1Equiv 1 := by
    ext i; fin_cases i; simp [kruzkovVectorFlux_apply]
  rw [show e p = (p.1, euclid1Equiv p.2) from rfl]; dsimp only
  rw [euclid1Equiv.symm_apply_apply, hdx, hvec, map_smul, smul_eq_mul, Prod.mk.eta]; rfl

section ScalarPiecewiseC1
variable {D : Set (ℝ × ℝ)} {I Ω : Set ℝ} {γ : ℝ → ℝ}
  {uMinusField uPlusField u : ℝ × ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin 1)}

/-- Kružkov shock entropy dissipation across any $1\mathrm{D}$ piecewise-$C^1$ shock curve for a
distributional Kružkov scalar entropy solution on $D$. -/
theorem kruzkovShockEntropyDissipation_of_satisfiesKruzkovEntropyOn_piecewiseC1
    (hu_shock : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) (hF : ContinuousOn F Ω)
    (hent : SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹' D) F
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2))) (k : ℝ) {t : ℝ} (ht : t ∈ I) :
    SatisfiesShockEntropyDissipation (fun s ↦ |s - k|)
      (fun s ↦ Real.sign (s - k) * (F s 0 - F k 0)) (deriv γ t)
      (uMinusField (t, γ t)) (uPlusField (t, γ t)) :=
  shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1 hu_shock
    (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
    (continuousOn_kruzkovScalarFlux hu_shock.isOpen_stateDomain hF k)
    (satisfiesLaxEntropyIneqOn_of_satisfiesKruzkovEntropyOn_euclid1 hu_shock.isOpen_domain hent k)
    ht

/-- Rankine–Hugoniot jump balance deduced unconditionally from Kružkov's scalar entropy
inequalities across a $1\mathrm{D}$ piecewise-$C^1$ shock curve. -/
theorem rankineHugoniot_of_satisfiesKruzkovEntropyOn_piecewiseC1
    (hu_shock : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) (hF : ContinuousOn F Ω)
    (hent : SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹' D) F
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2))) {t : ℝ} (ht : t ∈ I) :
    SatisfiesRankineHugoniot (fun s ↦ F s 0) (deriv γ t)
      (uMinusField (t, γ t)) (uPlusField (t, γ t)) := by
  let uM := uMinusField (t, γ t); let uP := uPlusField (t, γ t)
  have hlo := (satisfiesShockEntropyDissipation_iff ..).mp
    (kruzkovShockEntropyDissipation_of_satisfiesKruzkovEntropyOn_piecewiseC1 hu_shock hF
      hent (min uM uP - 1) ht)
  have hhi := (satisfiesShockEntropyDissipation_iff ..).mp
    (kruzkovShockEntropyDissipation_of_satisfiesKruzkovEntropyOn_piecewiseC1 hu_shock hF
      hent (max uM uP + 1) ht)
  have hposP : 0 < uP - (min uM uP - 1) := by linarith [min_le_right uM uP]
  have hposM : 0 < uM - (min uM uP - 1) := by linarith [min_le_left uM uP]
  have hnegP : uP - (max uM uP + 1) < 0 := by linarith [le_max_right uM uP]
  have hnegM : uM - (max uM uP + 1) < 0 := by linarith [le_max_left uM uP]
  rw [Real.sign_of_pos hposP, Real.sign_of_pos hposM, abs_of_pos hposP, abs_of_pos hposM] at hlo
  rw [Real.sign_of_neg hnegP, Real.sign_of_neg hnegM, abs_of_neg hnegP, abs_of_neg hnegM] at hhi
  rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; linarith

/-- Oleinik's scalar chord admissibility criterion across any $1\mathrm{D}$ piecewise-$C^1$ shock
curve for a distributional Kružkov scalar entropy solution on $D$. -/
theorem oleinikChord_of_satisfiesKruzkovEntropyOn_piecewiseC1
    (hu_shock : IsPiecewiseC1ShockOn D I Ω γ uMinusField uPlusField u) (hF : ContinuousOn F Ω)
    (hent : SatisfiesKruzkovEntropyOn (Prod.map id euclid1Equiv.symm ⁻¹' D) F
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2))) {t : ℝ} (ht : t ∈ I) :
    SatisfiesOleinikChordCondition (fun s ↦ F s 0) (deriv γ t)
      (uMinusField (t, γ t)) (uPlusField (t, γ t)) :=
  (oleinikChord_iff_kruzkovShockEntropyDissipation
    (rankineHugoniot_of_satisfiesKruzkovEntropyOn_piecewiseC1 hu_shock hF hent ht)).mpr fun k ↦
      kruzkovShockEntropyDissipation_of_satisfiesKruzkovEntropyOn_piecewiseC1 hu_shock hF hent k ht
end ScalarPiecewiseC1

end RankineHugoniotAndOleinik

/-! ### Section 4: Traveling Step Characterizations and Concrete Burgers Witnesses -/

section TravelingStepAndBurgers

/-- Space-time traveling step wave $u(t, x) = u_-$ for $x < \sigma t$ and $u_+$ for
$x \ge \sigma t$. -/
noncomputable def travelingStep {E : Type*} (σ : ℝ) (uMinus uPlus : E) (p : ℝ × ℝ) : E :=
  if p.2 < σ * p.1 then uMinus else uPlus

/-- Pointwise evaluation formula for `travelingStep`. -/
@[simp, grind =] lemma travelingStep_apply {E : Type*} (σ : ℝ) (uMinus uPlus : E)
    (p : ℝ × ℝ) :
    travelingStep σ uMinus uPlus p = if p.2 < σ * p.1 then uMinus else uPlus := rfl

/-- Any traveling step wave is a piecewise-$C^1$ shock on $(0, \infty) \times \mathbb{R}$ along
the linear shock curve $\gamma(t) = \sigma t$. -/
theorem isPiecewiseC1ShockOn_travelingStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (uMinus uPlus : E) :
    IsPiecewiseC1ShockOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Set.Ioi 0) Set.univ
      (fun t ↦ σ * t) (fun _ ↦ uMinus) (fun _ ↦ uPlus) (travelingStep σ uMinus uPlus) :=
  ⟨isOpen_Ioi.prod isOpen_univ, Set.Subset.rfl, isOpen_Ioi, isOpen_univ,
    (contDiff_const.mul contDiff_id).contDiffOn, fun ht ↦ ⟨ht, trivial⟩,
    contDiffOn_const, contDiffOn_const, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ (h hp.2).elim,
    fun _ hp ↦ ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hp.2.le h).elim⟩

private lemma locallyIntegrableOn_comp_travelingStep {E F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (g : E → F) (σ : ℝ) (uMinus uPlus : E) (D : Set (ℝ × ℝ)) :
    LocallyIntegrableOn (g ∘ travelingStep σ uMinus uPlus) D volume := by
  have heq : g ∘ travelingStep σ uMinus uPlus =
      fun p : ℝ × ℝ ↦ if p.2 < σ * p.1 then g uMinus else g uPlus :=
    funext fun p ↦ by dsimp only [Function.comp_apply, travelingStep_apply]; split_ifs <;> rfl
  have hm : Measurable (g ∘ travelingStep σ uMinus uPlus) :=
    heq ▸ Measurable.ite (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
      measurable_const measurable_const
  exact ((memLp_top_of_bound hm.aestronglyMeasurable (max ‖g uMinus‖ ‖g uPlus‖)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [heq]; dsimp only; split_ifs
      exacts [le_max_left _ _, le_max_right _ _])).locallyIntegrable le_top).locallyIntegrableOn D

private lemma integrableOn_traveling_step_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    (σ : ℝ) (a b : E) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + σ * deriv (fun x ↦ φ (p.1, x)) p.2) •
        (if p.2 - σ * p.1 < 0 then a else b)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
  (((integrable_deriv_t_smoothCompactTest hφ).add
    ((integrable_deriv_x_smoothCompactTest hφ).const_mul σ)).smul_of_top_left
    (memLp_top_of_bound
      ((Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
        |>.comp_quasiMeasurePreserving (quasiMeasurePreserving_characteristicShear σ))
      (max ‖a‖ ‖b‖) (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; split_ifs
        exacts [le_max_left _ _, le_max_right _ _]))).integrableOn

private lemma integrable_leftStep_deriv_x {φ : ℝ × ℝ → ℝ} (σ : ℝ)
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    Integrable (fun p : ℝ × ℝ ↦
      (if p.2 < σ * p.1 then (1 : ℝ) else 0) * deriv (fun x ↦ φ (p.1, x)) p.2) volume :=
  Integrable.mono' (integrable_deriv_x_smoothCompactTest hφ).norm
    ((Measurable.ite (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
      measurable_const measurable_const).aestronglyMeasurable.mul
      (integrable_deriv_x_smoothCompactTest hφ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by rw [norm_mul]; split_ifs <;> simp)

private lemma setIntegral_leftStep_deriv_x_nonneg {φ : ℝ × ℝ → ℝ} (σ : ℝ)
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (if p.2 < σ * p.1 then (1 : ℝ) else 0) * deriv (fun x ↦ φ (p.1, x)) p.2 := by
  have hφs := hφ.isSmoothCompactTestOn; have h1 : ContDiff ℝ 1 φ := hφs.contDiff.of_le (by simp)
  have hi := integrable_leftStep_deriv_x σ hφs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [(eq_zero_and_derivs_of_notMem_tsupport h1 fun hm ↦ hp (hφs.tsupport_subset hm)).2.2,
        mul_zero],
    Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_nonneg fun t ↦ ?_; dsimp only
  rw [integral_step_mul_deriv (f := fun y ↦ φ (t, y)) (h1.comp (contDiff_const.prodMk contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact
        (hφs.hasCompactSupport.isCompact.image continuous_snd) fun y hy ↦
          ⟨(t, y), subset_tsupport φ hy, rfl⟩) (σ * t) 1 0, sub_zero, one_mul]
  exact hφ.nonneg (t, σ * t)

/-- Exact characterization of weak conservation solutions for traveling step waves on
$(0, \infty) \times \mathbb{R}$: a traveling step wave is a weak solution if and only if it
satisfies the Rankine–Hugoniot jump condition. -/
theorem isWeakConservationSolutionOn_travelingStep_iff {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Continuous F)
    (σ : ℝ) (uMinus uPlus : EuclideanSpace ℝ (Fin n)) :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
        (travelingStep σ uMinus uPlus) ↔
      SatisfiesRankineHugoniot F σ uMinus uPlus := by
  refine ⟨fun hu ↦ ?_, fun hrh ↦ ?_⟩
  · simpa using rankineHugoniot_of_weakConservationSolutionOn_piecewiseC1
      (isPiecewiseC1ShockOn_travelingStep σ uMinus uPlus) hF.continuousOn hu
      (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
  · let w : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ if s < 0 then uMinus else uPlus
    have hFw : ∀ s, F (w s) = σ • w s + (F uMinus - σ • uMinus) := fun s ↦ by
      dsimp only [w]; split_ifs
      · abel
      · rw [satisfiesRankineHugoniot_iff, smul_sub] at hrh
        exact eq_add_of_sub_eq' (sub_eq_sub_iff_sub_eq_sub.mp hrh)
    refine ⟨locallyIntegrableOn_comp_travelingStep id σ uMinus uPlus _,
      locallyIntegrableOn_comp_travelingStep F σ uMinus uPlus _, fun φ hφ ↦ ?_⟩
    simp_rw [show ∀ p : ℝ × ℝ,
        deriv (fun t ↦ φ (t, p.2)) p.1 • travelingStep σ uMinus uPlus p +
          deriv (fun x ↦ φ (p.1, x)) p.2 • F (travelingStep σ uMinus uPlus p) =
        (deriv (fun t ↦ φ (t, p.2)) p.1 + σ * deriv (fun x ↦ φ (p.1, x)) p.2) •
            w (p.2 - σ * p.1) +
          deriv (fun x ↦ φ (p.1, x)) p.2 • (F uMinus - σ • uMinus) from fun p ↦ by
      rw [show travelingStep σ uMinus uPlus p = w (p.2 - σ * p.1) by simp [travelingStep, w],
        hFw, smul_add, smul_smul, mul_comm _ σ, add_smul, add_assoc]]
    rw [integral_add (integrableOn_traveling_step_deriv hφ σ uMinus uPlus)
        ((integrable_deriv_x_smoothCompactTest hφ).smul_const _).integrableOn,
      integral_traveling_weak_zero σ hφ
        (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
        (C := max ‖uMinus‖ ‖uPlus‖) (Filter.Eventually.of_forall fun _ ↦ by
          split_ifs; exacts [le_max_left _ _, le_max_right _ _]),
      integral_smul_const, integral_deriv_x_smoothCompactTest_eq_zero hφ, zero_smul, add_zero]

/-- Exact characterization of distributional Lax entropy inequalities for traveling step waves on
$(0, \infty) \times \mathbb{R}$: a traveling step wave satisfies `SatisfiesLaxEntropyIneqOn` if
and only if it satisfies `SatisfiesShockEntropyDissipation`. -/
theorem satisfiesLaxEntropyIneqOn_travelingStep_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η q : E → ℝ} (hη : Continuous η) (hq : Continuous q)
    (σ : ℝ) (uMinus uPlus : E) :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q
        (travelingStep σ uMinus uPlus) ↔
      SatisfiesShockEntropyDissipation η q σ uMinus uPlus := by
  refine ⟨fun hent ↦ ?_, fun hdiss ↦ ?_⟩
  · simpa using shockEntropyDissipation_of_satisfiesLaxEntropyIneqOn_piecewiseC1
      (isPiecewiseC1ShockOn_travelingStep σ uMinus uPlus) hη.continuousOn hq.continuousOn hent
      (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
  · let wη : ℝ → ℝ := fun s ↦ if s < 0 then η uMinus else η uPlus
    let cP : ℝ := q uPlus - σ * η uPlus; let Δ : ℝ := (q uMinus - σ * η uMinus) - cP
    have hΔ : 0 ≤ Δ := by
      rw [satisfiesShockEntropyDissipation_iff] at hdiss; dsimp only [Δ, cP]; linarith
    refine ⟨locallyIntegrableOn_comp_travelingStep η σ uMinus uPlus _,
      locallyIntegrableOn_comp_travelingStep q σ uMinus uPlus _, fun φ hφ ↦ ?_⟩
    have hφs := hφ.isSmoothCompactTestOn
    let g₁ : ℝ × ℝ → ℝ := fun p ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + σ * deriv (fun x ↦ φ (p.1, x)) p.2) • wη (p.2 - σ * p.1)
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ cP * deriv (fun x ↦ φ (p.1, x)) p.2
    let g₃ : ℝ × ℝ → ℝ := fun p ↦
      Δ * ((if p.2 < σ * p.1 then (1 : ℝ) else 0) * deriv (fun x ↦ φ (p.1, x)) p.2)
    have hi1 : IntegrableOn g₁ _ volume := integrableOn_traveling_step_deriv hφs σ (η uMinus) _
    have hi2 : IntegrableOn g₂ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
      ((integrable_deriv_x_smoothCompactTest hφs).const_mul cP).integrableOn
    have hi3 : IntegrableOn g₃ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume :=
      ((integrable_leftStep_deriv_x σ hφs).const_mul Δ).integrableOn
    have hi12 : Integrable (fun p ↦ g₁ p + g₂ p)
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) := hi1.integrable.add hi2.integrable
    simp_rw [show ∀ p : ℝ × ℝ,
        η (travelingStep σ uMinus uPlus p) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          q (travelingStep σ uMinus uPlus p) * deriv (fun x ↦ φ (p.1, x)) p.2 =
        (g₁ p + g₂ p) + g₃ p from fun p ↦ by
      simp only [travelingStep_apply, g₁, g₂, g₃, wη, sub_lt_zero, smul_eq_mul, cP, Δ]
      split_ifs <;> ring]
    rw [integral_add hi12 hi3.integrable, integral_add hi1.integrable hi2.integrable]
    dsimp only [g₁, g₂, g₃]
    rw [integral_traveling_weak_zero σ hφs
        (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
        (C := max ‖η uMinus‖ ‖η uPlus‖) (Filter.Eventually.of_forall fun _ ↦ by
          split_ifs; exacts [le_max_left _ _, le_max_right _ _]),
      integral_const_mul, integral_deriv_x_smoothCompactTest_eq_zero hφs, mul_zero, add_zero,
      zero_add, integral_const_mul]
    exact mul_nonneg hΔ (setIntegral_leftStep_deriv_x_nonneg σ hφ)

/-- Exact characterization of Kružkov entropy solutions for $1\mathrm{D}$ traveling step waves on
$(0, \infty) \times \mathbb{R}^1$: a traveling step wave satisfies `SatisfiesKruzkovEntropyOn` if
and only if it satisfies both Rankine–Hugoniot and Oleinik's chord condition. -/
theorem satisfiesKruzkovEntropyOn_travelingStep_iff {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : Continuous F) (σ uMinus uPlus : ℝ) :
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F
        (fun p ↦ travelingStep σ uMinus uPlus (p.1, euclid1Equiv.symm p.2)) ↔
      SatisfiesRankineHugoniot (fun s ↦ F s 0) σ uMinus uPlus ∧
        SatisfiesOleinikChordCondition (fun s ↦ F s 0) σ uMinus uPlus := by
  rw [← show Prod.map id euclid1Equiv.symm ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) =
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) by ext ⟨t, x⟩; simp]
  refine ⟨fun hent ↦ ⟨(by
      simpa using rankineHugoniot_of_satisfiesKruzkovEntropyOn_piecewiseC1
        (isPiecewiseC1ShockOn_travelingStep σ uMinus uPlus) hF.continuousOn hent
        (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)),
    (by
      simpa using oleinikChord_of_satisfiesKruzkovEntropyOn_piecewiseC1
        (isPiecewiseC1ShockOn_travelingStep σ uMinus uPlus) hF.continuousOn hent
        (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one))⟩,
    fun ⟨hrh, hol⟩ ↦ satisfiesKruzkovEntropyOn_euclid1_of_forall_lax (isOpen_Ioi.prod isOpen_univ)
      (locallyIntegrableOn_comp_travelingStep id σ uMinus uPlus _)
      (locallyIntegrableOn_comp_travelingStep F σ uMinus uPlus _) fun k ↦
      (satisfiesLaxEntropyIneqOn_travelingStep_iff
        (continuous_abs.comp (continuous_id.sub continuous_const))
        (continuousOn_univ.mp (continuousOn_kruzkovScalarFlux isOpen_univ hF.continuousOn k))
        σ uMinus uPlus).mpr ((oleinikChord_iff_kruzkovShockEntropyDissipation hrh).mp hol k)⟩

/-- One-dimensional inviscid Burgers flux $F(s) = \frac{1}{2} s^2 e_0 \in \mathbb{R}^1$. -/
noncomputable def burgersFlux1D (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (s ^ 2 / 2)

/-- Pointwise evaluation formula for `burgersFlux1D`. -/
@[simp, grind =] lemma burgersFlux1D_apply (s : ℝ) :
    burgersFlux1D s = EuclideanSpace.single 0 (s ^ 2 / 2) := rfl

private lemma continuous_burgersFlux1D : Continuous burgersFlux1D := by
  rw [show burgersFlux1D = fun s : ℝ ↦ (s ^ 2 / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    from funext fun s ↦ by ext i; fin_cases i; simp [burgersFlux1D]]; fun_prop

private lemma isWeakConservationSolutionOn_burgersStep {σ uMinus uPlus : ℝ}
    (hrh : uPlus ^ 2 / 2 - uMinus ^ 2 / 2 = σ * (uPlus - uMinus)) :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ burgersFlux1D (v 0))
      (fun p ↦ euclid1Equiv (travelingStep σ uMinus uPlus p)) := by
  rw [show (fun p : ℝ × ℝ ↦ euclid1Equiv (travelingStep σ uMinus uPlus p)) =
      travelingStep σ (euclid1Equiv uMinus) (euclid1Equiv uPlus) from
    funext fun p ↦ by simp only [travelingStep_apply]; split_ifs <;> rfl]
  exact (isWeakConservationSolutionOn_travelingStep_iff
    (continuous_burgersFlux1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
    σ (euclid1Equiv uMinus) (euclid1Equiv uPlus)).mpr (by
      rw [satisfiesRankineHugoniot_iff]; ext i; fin_cases i; simpa)

/-- **Concrete Burgers compressive shock witness**: the shock wave separating left state $u_- = 1$
from right state $u_+ = 0$ at speed $\sigma = 1/2$ is a piecewise-$C^1$ shock, is a weak
conservation solution, and satisfies Kružkov's distributional scalar entropy inequalities. -/
theorem burgersCompressiveShock_kruzkovEntropy :
    let u := travelingStep (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ)
    IsPiecewiseC1ShockOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Set.Ioi 0) Set.univ
      (fun t ↦ (1 / 2 : ℝ) * t) (fun _ ↦ 1) (fun _ ↦ 0) u ∧
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ burgersFlux1D (v 0))
      (fun p ↦ euclid1Equiv (u p)) ∧
    SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) burgersFlux1D
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2)) := by
  refine ⟨isPiecewiseC1ShockOn_travelingStep (1 / 2) 1 0,
    isWeakConservationSolutionOn_burgersStep (by norm_num),
    (satisfiesKruzkovEntropyOn_travelingStep_iff continuous_burgersFlux1D (1 / 2) 1 0).mpr
      ⟨by rw [satisfiesRankineHugoniot_iff, smul_eq_mul]; simp, fun k hk ↦ ?_⟩⟩
  rcases hk with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · linarith
  · have hk0 : (0 : ℝ) - k ≠ 0 := sub_ne_zero.mpr h0.ne
    have hk1 : (1 : ℝ) - k ≠ 0 := sub_ne_zero.mpr h1.ne'
    simp only [burgersFlux1D_apply, PiLp.single_apply, ite_true]
    rw [show ((0 : ℝ) ^ 2 / 2 - k ^ 2 / 2) / (0 - k) = k / 2 by field_simp; ring,
      show ((1 : ℝ) ^ 2 / 2 - k ^ 2 / 2) / (1 - k) = (1 + k) / 2 by field_simp; ring]
    exact ⟨by linarith, by linarith⟩

/-- **Negative non-entropy-shock counterexample**: the expansive Burgers jump separating left
state $u_- = 0$ from right state $u_+ = 1$ at speed $\sigma = 1/2$ is a genuine piecewise-$C^1$
weak conservation solution satisfying Rankine–Hugoniot, yet fails Oleinik's chord condition, fails
the quadratic Lax entropy inequality $(\eta(s) = s^2/2, q(s) = s^3/3)$, and fails Kružkov's
distributional scalar entropy inequalities. -/
theorem burgersExpansiveShock_weak_not_kruzkovEntropy :
    let u := travelingStep (1 / 2 : ℝ) (0 : ℝ) (1 : ℝ)
    IsPiecewiseC1ShockOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (Set.Ioi 0) Set.univ
      (fun t ↦ (1 / 2 : ℝ) * t) (fun _ ↦ 0) (fun _ ↦ 1) u ∧
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ burgersFlux1D (v 0))
      (fun p ↦ euclid1Equiv (u p)) ∧
    ¬ SatisfiesOleinikChordCondition (fun s : ℝ ↦ burgersFlux1D s 0) (1 / 2) 0 1 ∧
    ¬ SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun s : ℝ ↦ s ^ 2 / 2) (fun s : ℝ ↦ s ^ 3 / 3) u ∧
    ¬ SatisfiesKruzkovEntropyOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) burgersFlux1D
      (fun p ↦ u (p.1, euclid1Equiv.symm p.2)) := by
  have hnot_ol : ¬ SatisfiesOleinikChordCondition
      (fun s : ℝ ↦ burgersFlux1D s 0) (1 / 2) 0 1 := fun h ↦ by
    have hmid := h (1 / 2) (Or.inl ⟨by norm_num, by norm_num⟩)
    simp only [burgersFlux1D_apply, PiLp.single_apply, ite_true] at hmid; norm_num at hmid
  refine ⟨isPiecewiseC1ShockOn_travelingStep (1 / 2) 0 1,
    isWeakConservationSolutionOn_burgersStep (by norm_num), hnot_ol, fun hlax ↦ by
      have hdiss := (satisfiesLaxEntropyIneqOn_travelingStep_iff
        (by fun_prop) (by fun_prop) (1 / 2) (0 : ℝ) (1 : ℝ)).mp hlax
      rw [satisfiesShockEntropyDissipation_iff] at hdiss; norm_num at hdiss,
    fun hent ↦ hnot_ol ((satisfiesKruzkovEntropyOn_travelingStep_iff continuous_burgersFlux1D
      (1 / 2) 0 1).mp hent).2⟩

/-- Centered inviscid Burgers rarefaction wave $u(t, x) = \max(0, \min(1, x / t))$ connecting
left state $u_- = 0$ to right state $u_+ = 1$ on $(0, \infty) \times \mathbb{R}$. -/
noncomputable def burgersRarefaction (p : ℝ × ℝ) : ℝ := max 0 (min 1 (p.2 / p.1))

/-- Pointwise evaluation formula for `burgersRarefaction`. -/
@[simp, grind =] lemma burgersRarefaction_apply (p : ℝ × ℝ) :
    burgersRarefaction p = max 0 (min 1 (p.2 / p.1)) := rfl

/-- On $\{x \le 0, t > 0\}$, `burgersRarefaction` vanishes identically. -/
lemma burgersRarefaction_of_nonpos {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    burgersRarefaction (t, x) = 0 := by
  have hle : x / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx ht.le
  simp [burgersRarefaction, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Inside the rarefaction fan $\{0 < x < t\}$, `burgersRarefaction` equals $x / t$. -/
lemma burgersRarefaction_of_mem_Ioo {t x : ℝ} (hx0 : 0 < x) (hxt : x < t) :
    burgersRarefaction (t, x) = x / t := by
  have ht : 0 < t := hx0.trans hxt
  simp [burgersRarefaction, min_eq_right ((div_le_one ht).mpr hxt.le),
    max_eq_right (div_nonneg hx0.le ht.le)]

/-- On $\{t \le x, t > 0\}$, `burgersRarefaction` equals $1$. -/
lemma burgersRarefaction_of_le {t x : ℝ} (ht : 0 < t) (htx : t ≤ x) :
    burgersRarefaction (t, x) = 1 := by
  simp [burgersRarefaction, min_eq_left ((one_le_div ht).mpr htx)]

/-- **Concrete Burgers centered rarefaction witness**: for the expansive Riemann datum
$(u_-, u_+) = (0, 1)$, the rarefaction wave `burgersRarefaction` is continuous on
$(0, \infty) \times \mathbb{R}$ and satisfies both the classical inviscid Burgers conservation law
$\partial_t u + \partial_x (u^2 / 2) = 0$ and the classical Kružkov entropy conservation law
$\partial_t |u - k| + \partial_x (\mathrm{sgn}(u - k)(u^2 / 2 - k^2 / 2)) = 0$ off the fan
boundaries $\{x = 0, x = t\}$ (and $\{u = k\}$), contrasting with the non-entropy expansive shock
`burgersExpansiveShock_weak_not_kruzkovEntropy`. -/
theorem burgersRarefaction_continuous_and_classical :
    ContinuousOn burgersRarefaction (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ t x : ℝ, 0 < t → x ≠ 0 → x ≠ t →
      deriv (fun s ↦ burgersRarefaction (s, x)) t +
        deriv (fun y ↦ burgersFlux1D (burgersRarefaction (t, y)) 0) x = 0) ∧
    (∀ k t x : ℝ, 0 < t → x ≠ 0 → x ≠ t → burgersRarefaction (t, x) ≠ k →
      deriv (fun s ↦ |burgersRarefaction (s, x) - k|) t +
        deriv (fun y ↦ Real.sign (burgersRarefaction (t, y) - k) *
          (burgersFlux1D (burgersRarefaction (t, y)) 0 - burgersFlux1D k 0)) x = 0) := by
  have hpair : ∀ (f g : ℝ → ℝ) {t x : ℝ}, 0 < t → x ≠ 0 → x ≠ t →
      (0 < x → x < t → ∃ a : ℝ, HasDerivAt f a (x / t) ∧ HasDerivAt g (a * (x / t)) (x / t)) →
      deriv (fun s ↦ f (burgersRarefaction (s, x))) t +
        deriv (fun y ↦ g (burgersRarefaction (t, y))) x = 0 := fun f g {t x} ht hx0 hxt hfg ↦ by
    have hconst : ∀ c : ℝ, (fun s ↦ burgersRarefaction (s, x)) =ᶠ[nhds t] (fun _ ↦ c) →
        (fun y ↦ burgersRarefaction (t, y)) =ᶠ[nhds x] (fun _ ↦ c) →
        deriv (fun s ↦ f (burgersRarefaction (s, x))) t +
          deriv (fun y ↦ g (burgersRarefaction (t, y))) x = 0 := fun c h1 h2 ↦ by
      rw [Filter.EventuallyEq.deriv_eq (h1.mono fun _ hs ↦ congrArg f hs),
        Filter.EventuallyEq.deriv_eq (h2.mono fun _ hy ↦ congrArg g hy)]; simp
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · have h0 := @burgersRarefaction_of_nonpos
      exact hconst 0 (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ h0 hs hxn.le)
        (Filter.eventually_of_mem (Iio_mem_nhds hxn) fun _ hy ↦ h0 ht hy.le)
    · rcases lt_or_gt_of_ne hxt with hxlt | hxgt
      · obtain ⟨a, hf, hg⟩ := hfg hxp hxlt
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hxlt) fun _ hs ↦
              congrArg f (burgersRarefaction_of_mem_Ioo hxp hs)),
          Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
            (Filter.inter_mem (Ioi_mem_nhds hxp) (Iio_mem_nhds hxlt)) fun _ ⟨hy0, hyt⟩ ↦
              congrArg g (burgersRarefaction_of_mem_Ioo hy0 hyt))]
        change deriv (f ∘ fun s ↦ x / s) t + deriv (g ∘ fun y ↦ id y / t) x = 0
        rw [(hf.comp t (HasDerivAt.div (hasDerivAt_const t x) (hasDerivAt_id t) ht.ne')).deriv,
          (hg.comp x ((hasDerivAt_id x).div_const t)).deriv]
        field_simp [ht.ne']; ring
      · have h1 := @burgersRarefaction_of_le
        exact hconst 1 (Filter.eventually_of_mem
            (Filter.inter_mem (Ioi_mem_nhds ht) (Iio_mem_nhds hxgt)) fun _ ⟨h0, h2⟩ ↦ h1 h0 h2.le)
          (Filter.eventually_of_mem (Ioi_mem_nhds hxgt) fun _ hy ↦ h1 ht hy.le)
  have hsq : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ burgersFlux1D u 0) s s := fun s ↦ by
    simpa [burgersFlux1D_apply] using (((hasDerivAt_id s).pow 2).div_const 2).congr_deriv
      (by simp only [id_eq]; ring)
  refine ⟨continuous_max.comp_continuousOn (continuousOn_const.prodMk
    (continuous_min.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_snd.div continuousOn_fst
        fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ↦ hp.1.ne')))),
    fun t x ht hx0 hxt ↦ hpair id (fun s ↦ burgersFlux1D s 0) ht hx0 hxt fun _ _ ↦
      ⟨1, hasDerivAt_id _, by simpa using hsq (x / t)⟩,
    fun k t x ht hx0 hxt hneq ↦ hpair (fun s ↦ |s - k|)
      (fun s ↦ Real.sign (s - k) * (burgersFlux1D s 0 - burgersFlux1D k 0)) ht hx0 hxt
      fun hxp hxlt ↦ ?_⟩
  rw [burgersRarefaction_of_mem_Ioo hxp hxlt] at hneq
  have hmk : ∀ (c : ℝ) (S : Set ℝ), S ∈ nhds (x / t) →
      (∀ s ∈ S, |s - k| = c * (s - k) ∧ Real.sign (s - k) = c) →
      ∃ a : ℝ, HasDerivAt (fun s ↦ |s - k|) a (x / t) ∧
        HasDerivAt (fun s ↦ Real.sign (s - k) * (burgersFlux1D s 0 - burgersFlux1D k 0))
          (a * (x / t)) (x / t) := fun c S hS hce ↦
    ⟨c, ((((hasDerivAt_id (x / t)).sub_const k).const_mul c).congr_of_eventuallyEq
      (Filter.eventually_of_mem hS fun s hs ↦ (hce s hs).1)).congr_deriv (by ring),
     (((hsq (x / t)).sub_const (burgersFlux1D k 0)).const_mul c).congr_of_eventuallyEq
      (Filter.eventually_of_mem hS fun s hs ↦ by dsimp only; rw [(hce s hs).2])⟩
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact hmk (-1) _ (Iio_mem_nhds hlt) fun s hs ↦
      ⟨by rw [abs_of_neg (sub_neg.mpr hs)]; ring, Real.sign_of_neg (sub_neg.mpr hs)⟩
  · exact hmk 1 _ (Ioi_mem_nhds hgt) fun s hs ↦
      ⟨by rw [abs_of_pos (sub_pos.mpr hs), one_mul], Real.sign_of_pos (sub_pos.mpr hs)⟩

end TravelingStepAndBurgers

end MeasureTheory
