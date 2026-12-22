module

public import PaperLib.Analysis.HarmonicAnalysis.LocalField.UnramifiedCoordinates

import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Nonarchimedean Inversion Jacobian and Unramified Kelvin Inversion

This module establishes the additive-to-multiplicative Haar measure comparison on the unit group
$L^\times$ of a nonarchimedean local field $L$, proves the nonarchimedean inversion Jacobian
$d\mu_L(y^{-1}) = |y|_L^{-2}\,d\mu_L(y)$ for Lebesgue and Bochner integrals, develops the
unramified coordinate Kelvin inversion
$\mathcal{K}_B(x) = \mathcal{U}_B^{-1}((\mathcal{U}_B x)^{-1})$ on $K^n$ with its Ptolemaic
distance law and degree-$2n$ inversion Jacobian, and verifies concrete witnesses on
`TauCeti.UnramifiedQuadratic` over $\mathbb{Q}_2$, all under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.localAddHaar_image_unitsVal`,
  `LocalFieldAnalysis.localAddHaar_eq_map_unitsVal_withDensity`,
  `LocalFieldAnalysis.lintegral_inv_localAddHaar`, `LocalFieldAnalysis.localAddHaar_map_inv`,
  `LocalFieldAnalysis.integrable_inv_iff_localAddHaar`,
  `LocalFieldAnalysis.integral_inv_localAddHaar`: Haar comparison and field inversion Jacobian
  $|z|_L^{-2}$ on $L^\times$ and $L$.
* `LocalFieldAnalysis.Unramified.kelvinInversion`,
  `LocalFieldAnalysis.Unramified.kelvinInversion_def`,
  `LocalFieldAnalysis.Unramified.kelvinInversion_apply`,
  `LocalFieldAnalysis.Unramified.kelvinInversion_zero`,
  `LocalFieldAnalysis.Unramified.kelvinInversion_kelvinInversion`,
  `LocalFieldAnalysis.Unramified.kelvinInversion_ne_zero`,
  `LocalFieldAnalysis.Unramified.localVecNorm_kelvinInversion`,
  `LocalFieldAnalysis.Unramified.localVecNorm_sub_kelvinInversion`,
  `LocalFieldAnalysis.Unramified.lintegral_kelvinInversion`,
  `LocalFieldAnalysis.Unramified.integrable_kelvinInversion_iff`,
  `LocalFieldAnalysis.Unramified.integral_kelvinInversion`: Kelvin inversion on $K^n$ via an
  integral basis $B$ of an unramified extension $L / K$.
* `LocalFieldAnalysis.Unramified.unramifiedQuadratic_coordEquiv_witness`,
  `LocalFieldAnalysis.Unramified.unramifiedQuadratic_kelvinInversion_witness`: concrete
  witnesses on $\mathbb{Q}_2(\zeta_3)$ over $\mathbb{Q}_2$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Multiplicative Set TauCeti Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise

/-! ### Nonarchimedean Inversion Jacobian on a Local Field -/

section InversionJacobian

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

private lemma continuous_normalizedAbsoluteValue_nnreal :
    Continuous (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ≥0)) := by
  let _ := normalizedNormedField L
  have htop : normalizedNormedFieldTopology L = ‹TopologicalSpace L› :=
    normalizedNormedField_topology_eq L
  have hfn : (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ≥0)) = fun z : L ↦ ‖z‖₊ := by
    ext z; push_cast; exact (normalizedNormedField_norm_def (K := L) z).symm
  have hcont : @Continuous L ℝ≥0 (normalizedNormedFieldTopology L) _ (fun z : L ↦ ‖z‖₊) :=
    continuous_nnNorm
  rw [htop] at hcont; rwa [hfn]

private lemma measurable_inv_sq_normalizedAbsoluteValue [MeasurableSpace L] [BorelSpace L] :
    Measurable (fun z : L ↦ (normalizedAbsoluteValue L z : ℝ≥0)⁻¹ ^ 2) :=
  continuous_normalizedAbsoluteValue_nnreal.measurable.inv.pow_const 2

private lemma isOpen_setOf_toAdd_eq_aux (m : ℤ) :
    IsOpen {u : Lˣ | (normalizedValuation L u).toAdd = m} := by
  have hpre : {u : Lˣ | (normalizedValuation L u).toAdd = m} =
      normalizedValuation L ⁻¹' {ofAdd m} := by
    ext u; simp only [Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ toAdd.injective (h.trans (toAdd_ofAdd m).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage (continuous_normalizedValuation L)

private lemma localAddHaar_image_unitsVal_shell [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace Lˣ] [BorelSpace Lˣ] {E : Set Lˣ} (m : ℤ) (hE : MeasurableSet E)
    (hE_sub : E ⊆ {u : Lˣ | (normalizedValuation L u).toAdd = m}) :
    localAddHaar L (Units.val '' E) =
      (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) *
        ∫⁻ u in E, (normalizedAbsoluteValue L (u : L) : ℝ≥0∞) ∂(localMulHaar L) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := L) (.ofAdd 1)
  let E₀ : Set Lˣ := (ϖ ^ (-m)) • E
  have hE₀_sub : E₀ ⊆ (unitFiltration L 0 : Set Lˣ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, ← ker_normalizedValuation, MonoidHom.mem_ker]
    dsimp only; rw [smul_eq_mul, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ]
    have hu_eq : normalizedValuation L u = .ofAdd m := by
      rw [← ofAdd_toAdd (normalizedValuation L u), hE_sub hu]
    rw [hu_eq, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
  have himg : Units.val '' E = ((ϖ ^ m : Lˣ) : L) • (Units.val '' E₀) := by
    ext z; simp only [mem_image, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨u, hu, hzu⟩ ↦
        ⟨((ϖ ^ (-m) * u : Lˣ) : L), ⟨ϖ ^ (-m) * u, ⟨u, hu, rfl⟩, rfl⟩,
          hzu ▸ congrArg Units.val (show ϖ ^ m * (ϖ ^ (-m) * u) = u by group)⟩,
      fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hzu⟩ ↦
        ⟨u, hu, hzu ▸ congrArg Units.val (show ϖ ^ m * (ϖ ^ (-m) * u) = u by group).symm⟩⟩
  have hc_eq : ∀ u ∈ E, (normalizedAbsoluteValue L (u : L) : ℝ≥0∞) =
      (normalizedAbsoluteValue L ((ϖ ^ m : Lˣ) : L) : ℝ≥0∞) := fun u hu ↦ by
    congr 1; rw [normalizedAbsoluteValue_coe, normalizedAbsoluteValue_coe,
      normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
      show (normalizedValuation L u).toAdd = m from hE_sub hu]
  rw [himg, addHaar_smul_units (localAddHaar L) (ϖ ^ m),
    localAddHaar_image_eq_mul_localMulHaar hE₀_sub,
    show localMulHaar L E₀ = localMulHaar L E from measure_smul _ _ _,
    setLIntegral_congr_fun hE hc_eq, setLIntegral_const, mul_left_comm]

/-- **Additive-to-multiplicative Haar comparison on `Lˣ`**: for measurable
$E \subseteq L^\times$,
$\mu_L(\mathrm{val}(E)) = (1 - q_L^{-1}) \int_E |u|_L \, d\mu_L^\times(u)$. -/
theorem localAddHaar_image_unitsVal [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace Lˣ] [BorelSpace Lˣ] {E : Set Lˣ} (hE : MeasurableSet E) :
    localAddHaar L (Units.val '' E) =
      (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) *
        ∫⁻ u in E, (normalizedAbsoluteValue L (u : L) : ℝ≥0∞) ∂(localMulHaar L) := by
  let V : ℤ → Set Lˣ := fun m ↦ {u : Lˣ | (normalizedValuation L u).toAdd = m}
  have hV_meas (m : ℤ) : MeasurableSet (V m) := (isOpen_setOf_toAdd_eq_aux m).measurableSet
  have hEV_eq : E = ⋃ m : ℤ, (E ∩ V m) := by
    ext u; simp only [mem_iUnion, mem_inter_iff, V, Set.mem_ofPred_eq]
    exact ⟨fun hu ↦ ⟨(normalizedValuation L u).toAdd, hu, rfl⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
  have hEV_meas (m : ℤ) : MeasurableSet (E ∩ V m) := hE.inter (hV_meas m)
  have hEV_disj : Pairwise (Function.onFun Disjoint fun m : ℤ ↦ E ∩ V m) :=
    fun _ _ hne ↦ disjoint_left.mpr fun _ hu₁ hu₂ ↦ hne (hu₁.2.symm.trans hu₂.2)
  have hj : MeasurableEmbedding (Units.val : Lˣ → L) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := L)).measurableEmbedding
  conv_lhs => rw [hEV_eq, image_iUnion]
  rw [measure_iUnion (fun _ _ hne ↦ (Set.disjoint_image_iff Units.val_injective).mpr
      (hEV_disj hne)) fun m ↦ hj.measurableSet_image.mpr (hEV_meas m)]
  simp_rw [fun m ↦ localAddHaar_image_unitsVal_shell m (hEV_meas m) inter_subset_right]
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hEV_meas hEV_disj, ← hEV_eq]

/-- Measure-level identification of `localAddHaar L` as the pushforward along `Units.val` of
`localMulHaar L` weighted by $(1 - q_L^{-1}) |u|_L$. -/
theorem localAddHaar_eq_map_unitsVal_withDensity [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace Lˣ] [BorelSpace Lˣ] :
    localAddHaar L =
      Measure.map (Units.val : Lˣ → L)
        ((localMulHaar L).withDensity fun u : Lˣ ↦
          (1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹) *
            (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)) := by
  have hj : MeasurableEmbedding (Units.val : Lˣ → L) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := L)).measurableEmbedding
  have habs_meas : Measurable (fun u : Lˣ ↦ (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)) :=
    (continuous_normalizedAbsoluteValue_nnreal.comp
      Units.continuous_val).measurable.coe_nnreal_ennreal
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hj.measurable hS, withDensity_apply _ (hj.measurable hS)]
  have h0 : localAddHaar L ({0} : Set L) = 0 :=
    addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (localAddHaar L) 0
  have himg : Units.val '' (Units.val ⁻¹' S) = S \ {0} := by
    ext z; simp only [mem_image, mem_preimage, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨hzu ▸ hu, hzu ▸ u.ne_zero⟩,
      fun ⟨hzS, hz0⟩ ↦ ⟨Units.mk0 z hz0, by simpa using hzS, Units.val_mk0 hz0⟩⟩
  rw [← measure_sdiff_null h0, ← himg, localAddHaar_image_unitsVal (hj.measurable hS),
    ← lintegral_const_mul _ habs_meas]

/-- **Nonarchimedean inversion Jacobian on $L$ (Lebesgue integral)**: for every
$f : L \to [0, \infty]$,
$\int_L f(y^{-1})\,d\mu_L(y) = \int_L |z|_L^{-2} f(z)\,d\mu_L(z)$. -/
theorem lintegral_inv_localAddHaar [MeasurableSpace L] [BorelSpace L] (f : L → ℝ≥0∞) :
    ∫⁻ y : L, f y⁻¹ ∂(localAddHaar L) =
      ∫⁻ z : L, ((normalizedAbsoluteValue L z : ℝ≥0∞)⁻¹ ^ 2) * f z ∂(localAddHaar L) := by
  let _ : MeasurableSpace Lˣ := borel Lˣ; have _ : BorelSpace Lˣ := ⟨rfl⟩
  have hj : MeasurableEmbedding (Units.val : Lˣ → L) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := L)).measurableEmbedding
  let c : ℝ≥0∞ := 1 - (Nat.card 𝓀[L] : ℝ≥0∞)⁻¹
  let ρ : Lˣ → ℝ≥0∞ := fun u ↦ c * (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)
  have hρ_meas : Measurable ρ := measurable_const.mul
    (continuous_normalizedAbsoluteValue_nnreal.comp
      Units.continuous_val).measurable.coe_nnreal_ennreal
  have hρ_lt : ∀ u : Lˣ, ρ u < ∞ := fun u ↦
    ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top) ENNReal.coe_lt_top
  have hfwd (g : L → ℝ≥0∞) :
      ∫⁻ y : L, g y ∂(localAddHaar L) = ∫⁻ u : Lˣ, ρ u * g (u : L) ∂(localMulHaar L) := by
    conv_lhs => rw [localAddHaar_eq_map_unitsVal_withDensity]
    rw [hj.lintegral_map g,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ_meas (.of_forall hρ_lt)]; rfl
  rw [hfwd (fun y ↦ f y⁻¹)]; simp_rw [fun u : Lˣ ↦ (Units.val_inv_eq_inv_val u).symm]
  have hinv_sym : ∫⁻ u : Lˣ, ρ u * f ((u⁻¹ : Lˣ) : L) ∂(localMulHaar L) =
      ∫⁻ u : Lˣ, ρ u⁻¹ * f (u : L) ∂(localMulHaar L) := by
    simpa only [inv_inv] using
      lintegral_inv_eq_self (μ := localMulHaar L) (fun u : Lˣ ↦ ρ u⁻¹ * f (u : L))
  rw [hinv_sym]
  have hjac : ∫⁻ u : Lˣ, ρ u⁻¹ * f (u : L) ∂(localMulHaar L) =
      ∫⁻ u : Lˣ,
        ρ u * (((normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹ ^ 2) * f (u : L))
        ∂(localMulHaar L) := by
    refine lintegral_congr fun u ↦ ?_
    have h0_nn : (normalizedAbsoluteValue L (u : L) : ℝ≥0) ≠ 0 := by
      exact_mod_cast ((normalizedAbsoluteValue L).pos u.ne_zero).ne'
    have h0 : (normalizedAbsoluteValue L (u : L) : ℝ≥0∞) ≠ 0 := by
      change ((normalizedAbsoluteValue L (u : L) : ℝ≥0) : ℝ≥0∞) ≠ 0; simpa using h0_nn
    have habs_inv : (normalizedAbsoluteValue L ((u⁻¹ : Lˣ) : L) : ℝ≥0∞) =
        (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact (congrArg ENNReal.ofNNReal
        (NNRat.cast_inv (normalizedAbsoluteValue L (u : L)))).trans (ENNReal.coe_inv h0_nn)
    dsimp only [ρ]; rw [habs_inv, pow_two]
    calc (c * (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹) * f (u : L)
      _ = (c * ((normalizedAbsoluteValue L (u : L) : ℝ≥0∞) *
            ((normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹ *
              (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹))) * f (u : L) := by
          congr 2; rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.coe_lt_top.ne, one_mul]
      _ = (c * (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)) *
            (((normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹ *
              (normalizedAbsoluteValue L (u : L) : ℝ≥0∞)⁻¹) * f (u : L)) := by ring
  rw [hjac, ← hfwd (fun z : L ↦ ((normalizedAbsoluteValue L z : ℝ≥0∞)⁻¹ ^ 2) * f z)]

/-- Pushforward of `localAddHaar L` under field inversion $y \mapsto y^{-1}$ equals
`localAddHaar L` weighted by the density $|z|_L^{-2}$. -/
theorem localAddHaar_map_inv [MeasurableSpace L] [BorelSpace L] :
    Measure.map Inv.inv (localAddHaar L) =
      (localAddHaar L).withDensity fun z : L ↦
        (((normalizedAbsoluteValue L z : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have hne0 : ∀ᵐ z ∂(localAddHaar L), z ≠ 0 := by
    rw [ae_iff]
    simp
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_inv hS, withDensity_apply _ hS]
  have hind : (Inv.inv ⁻¹' S : Set L).indicator (1 : L → ℝ≥0∞) =
      fun y ↦ S.indicator (1 : L → ℝ≥0∞) y⁻¹ := by
    ext y; by_cases hy : y⁻¹ ∈ S <;> simp [hy]
  rw [← lintegral_indicator_one (measurable_inv hS), hind, lintegral_inv_localAddHaar]
  have hae : (fun z : L ↦ ((normalizedAbsoluteValue L z : ℝ≥0∞)⁻¹ ^ 2) *
      S.indicator (1 : L → ℝ≥0∞) z) =ᵐ[localAddHaar L] fun z : L ↦ S.indicator
        (fun z ↦ (((normalizedAbsoluteValue L z : ℝ≥0)⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞)) z := by
    filter_upwards [hne0] with z hz
    have hinv : (normalizedAbsoluteValue L z : ℝ≥0∞)⁻¹ =
        (((normalizedAbsoluteValue L z : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [show (normalizedAbsoluteValue L z : ℝ≥0∞) =
        ((normalizedAbsoluteValue L z : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_inv (by simp [hz])]
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, Pi.one_apply, mul_one, hinv,
        ENNReal.coe_pow]
    · simp [hzS]
  rw [lintegral_congr_ae hae, lintegral_indicator hS]

/-- **Integrability under field inversion**: $y \mapsto f(y^{-1})$ is $\mu_L$-integrable if and
only if $z \mapsto |z|_L^{-2} f(z)$ is $\mu_L$-integrable. -/
theorem integrable_inv_iff_localAddHaar {E : Type*} [MeasurableSpace L] [BorelSpace L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : L → E) :
    Integrable (fun y : L ↦ f y⁻¹) (localAddHaar L) ↔
      Integrable (fun z : L ↦ ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) • f z)
        (localAddHaar L) := by
  let eInv : L ≃ᵐ L := MeasurableEquiv.inv L
  change Integrable (f ∘ eInv) (localAddHaar L) ↔ _
  rw [← integrable_map_equiv eInv f, show Measure.map (eInv : L → L) (localAddHaar L) =
      Measure.map Inv.inv (localAddHaar L) from rfl, localAddHaar_map_inv,
    integrable_withDensity_iff_integrable_smul measurable_inv_sq_normalizedAbsoluteValue]
  refine integrable_congr (.of_forall fun z ↦ ?_)
  dsimp only; rw [NNReal.smul_def]; push_cast; rfl

/-- **Nonarchimedean inversion Jacobian on $L$ (Bochner integral)**: for any normed space $E$
over $\mathbb{R}$ and any $f : L \to E$,
$\int_L f(y^{-1})\,d\mu_L(y) = \int_L |z|_L^{-2} f(z)\,d\mu_L(z)$. -/
theorem integral_inv_localAddHaar {E : Type*} [MeasurableSpace L] [BorelSpace L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : L → E) :
    ∫ y : L, f y⁻¹ ∂(localAddHaar L) =
      ∫ z : L, ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) • f z ∂(localAddHaar L) := by
  let eInv : L ≃ᵐ L := MeasurableEquiv.inv L
  change ∫ y : L, f (eInv y) ∂(localAddHaar L) = _
  rw [← integral_map_equiv eInv f, show Measure.map (eInv : L → L) (localAddHaar L) =
      Measure.map Inv.inv (localAddHaar L) from rfl, localAddHaar_map_inv,
    integral_withDensity_eq_integral_smul measurable_inv_sq_normalizedAbsoluteValue f]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [NNReal.smul_def]; push_cast; rfl

end InversionJacobian

/-! ### Unramified Coordinate Kelvin Inversion on $K^n$ -/

namespace Unramified

section KelvinInversion

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- The unramified Kelvin inversion
$\mathcal{K}_B(x) = \mathcal{U}_B^{-1}((\mathcal{U}_B x)^{-1})$ on $K^n$, mapping $0$ to $0$
and $x \ne 0$ to $\mathcal{U}_B^{-1}((\mathcal{U}_B x)^{-1})$. -/
noncomputable def kelvinInversion {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (x : Fin n → K) : Fin n → K :=
  (coordEquiv B).symm ((coordEquiv B x)⁻¹)

/-- Defining formula for `kelvinInversion`. -/
theorem kelvinInversion_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    kelvinInversion B = fun x : Fin n → K ↦ (coordEquiv B).symm ((coordEquiv B x)⁻¹) := by rfl

/-- Evaluation formula for `kelvinInversion B` at $x \in K^n$. -/
theorem kelvinInversion_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    kelvinInversion B x = (coordEquiv B).symm ((coordEquiv B x)⁻¹) := by rfl

/-- `kelvinInversion B` fixes $0 \in K^n$. -/
@[simp, grind =] theorem kelvinInversion_zero {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    kelvinInversion B (0 : Fin n → K) = 0 := by
  rw [kelvinInversion_apply, map_zero, inv_zero, map_zero]

/-- `kelvinInversion B` is an involution on $K^n$. -/
@[simp, grind =] theorem kelvinInversion_kelvinInversion {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    kelvinInversion B (kelvinInversion B x) = x := by
  rw [kelvinInversion_apply, kelvinInversion_apply, LinearEquiv.apply_symm_apply, inv_inv,
    LinearEquiv.symm_apply_apply]

/-- `kelvinInversion B` maps nonzero vectors to nonzero vectors. -/
theorem kelvinInversion_ne_zero {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    {x : Fin n → K} (hx : x ≠ 0) : kelvinInversion B x ≠ 0 := by
  rw [kelvinInversion_apply, ne_eq,
    map_eq_zero_iff (coordEquiv B).symm (coordEquiv B).symm.injective,
    inv_eq_zero, map_eq_zero_iff (coordEquiv B) (coordEquiv B).injective]
  exact hx

section UnramifiedMetricAndHaar

variable [IsUnramified K L]

/-- Norm inversion law for `kelvinInversion`: $\|\mathcal{K}_B(x)\|_K = \|x\|_K^{-1}$ for all
$x \in K^n$. -/
@[simp, grind =] theorem localVecNorm_kelvinInversion {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    localVecNorm K (kelvinInversion B x) = (localVecNorm K x)⁻¹ := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (one_le_of_integerBasis B)
  refine (pow_left_inj₀ zero_le zero_le hn0).mp ?_
  rw [kelvinInversion_apply, localVecNorm_coordEquiv_symm, map_inv₀,
    normalizedAbsoluteValue_coordEquiv, inv_pow]

/-- Ptolemaic / ultrametric distance formula under `kelvinInversion`: for $x, y \ne 0$ in $K^n$,
$\|\mathcal{K}_B(x) - \mathcal{K}_B(y)\|_K = \|x - y\|_K / (\|x\|_K \|y\|_K)$. -/
theorem localVecNorm_sub_kelvinInversion {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) {x y : Fin n → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    localVecNorm K (kelvinInversion B x - kelvinInversion B y) =
      localVecNorm K (x - y) / (localVecNorm K x * localVecNorm K y) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (one_le_of_integerBasis B)
  have hxL : coordEquiv B x ≠ 0 := (map_ne_zero_iff _ (coordEquiv B).injective).mpr hx
  have hyL : coordEquiv B y ≠ 0 := (map_ne_zero_iff _ (coordEquiv B).injective).mpr hy
  refine (pow_left_inj₀ zero_le zero_le hn0).mp ?_
  rw [kelvinInversion_apply, kelvinInversion_apply, ← map_sub, localVecNorm_coordEquiv_symm,
    inv_sub_inv hxL hyL, map_div₀, map_mul, ← map_sub, normalizedAbsoluteValue_coordEquiv,
    normalizedAbsoluteValue_coordEquiv, normalizedAbsoluteValue_coordEquiv,
    ← neg_sub x y, localVecNorm_neg, div_pow, mul_pow]

/-- **Degree-$2n$ Kelvin inversion Jacobian on $K^n$ (Lebesgue integral)**: for every
$f : K^n \to [0, \infty]$,
$\int_{K^n} f(\mathcal{K}_B(y))\,d\mu_{K^n}(y) = \int_{K^n} \|z\|_K^{-2n} f(z)\,d\mu_{K^n}(z)$. -/
theorem lintegral_kelvinInversion {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : (Fin n → K) → ℝ≥0∞) :
    ∫⁻ y : Fin n → K, f (kelvinInversion B y) ∂(localVecHaar K n) =
      ∫⁻ z : Fin n → K,
        ((localVecNorm K z : ℝ≥0∞)⁻¹ ^ (2 * n)) * f z ∂(localVecHaar K n) := by
  let _ : MeasurableSpace L := borel L; have _ : BorelSpace L := ⟨rfl⟩
  rw [show (fun y : Fin n → K ↦ f (kelvinInversion B y)) =
      fun y ↦ (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)) (coordEquiv B y) from rfl,
    ← lintegral_coordEquiv B (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)),
    lintegral_inv_localAddHaar (fun w : L ↦ f ((coordEquiv B).symm w)),
    lintegral_coordEquiv B (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ≥0∞)⁻¹ ^ 2) * f ((coordEquiv B).symm z))]
  refine lintegral_congr fun x ↦ ?_
  rw [LinearEquiv.symm_apply_apply, normalizedAbsoluteValue_coordEquiv]
  congr 1
  change (((localVecNorm K x ^ n : ℚ≥0) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ 2 = _
  rw [NNRat.cast_pow, ENNReal.coe_pow, ENNReal.inv_pow, ← pow_mul, mul_comm n 2]; rfl

/-- **Integrability under Kelvin inversion on $K^n$**: $y \mapsto f(\mathcal{K}_B(y))$ is
$\mu_{K^n}$-integrable iff $z \mapsto \|z\|_K^{-2n} f(z)$ is $\mu_{K^n}$-integrable. -/
theorem integrable_kelvinInversion_iff {n : ℕ} {E : Type*}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : (Fin n → K) → E) :
    Integrable (fun y : Fin n → K ↦ f (kelvinInversion B y)) (localVecHaar K n) ↔
      Integrable (fun z : Fin n → K ↦
        ((localVecNorm K z : ℝ)⁻¹ ^ (2 * n)) • f z) (localVecHaar K n) := by
  let _ : MeasurableSpace L := borel L; have _ : BorelSpace L := ⟨rfl⟩
  rw [show (fun y : Fin n → K ↦ f (kelvinInversion B y)) =
      fun y ↦ (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)) (coordEquiv B y) from rfl,
    integrable_coordEquiv_iff B (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)),
    integrable_inv_iff_localAddHaar (fun w : L ↦ f ((coordEquiv B).symm w)),
    ← integrable_coordEquiv_iff B (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) • f ((coordEquiv B).symm z))]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [LinearEquiv.symm_apply_apply, normalizedAbsoluteValue_coordEquiv, NNRat.cast_pow,
    ← inv_pow, ← pow_mul, mul_comm n 2]

/-- **Degree-$2n$ Kelvin inversion Jacobian on $K^n$ (Bochner integral)**: for any normed
space $E$ over $\mathbb{R}$ and any $f : K^n \to E$,
$\int_{K^n} f(\mathcal{K}_B(y))\,d\mu_{K^n}(y) = \int_{K^n} \|z\|_K^{-2n} f(z)\,d\mu_{K^n}(z)$. -/
theorem integral_kelvinInversion {n : ℕ} {E : Type*}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (f : (Fin n → K) → E) :
    ∫ y : Fin n → K, f (kelvinInversion B y) ∂(localVecHaar K n) =
      ∫ z : Fin n → K,
        ((localVecNorm K z : ℝ)⁻¹ ^ (2 * n)) • f z ∂(localVecHaar K n) := by
  let _ : MeasurableSpace L := borel L; have _ : BorelSpace L := ⟨rfl⟩
  rw [show (fun y : Fin n → K ↦ f (kelvinInversion B y)) =
      fun y ↦ (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)) (coordEquiv B y) from rfl,
    ← integral_coordEquiv B (fun w : L ↦ f ((coordEquiv B).symm w⁻¹)),
    integral_inv_localAddHaar (fun w : L ↦ f ((coordEquiv B).symm w)),
    integral_coordEquiv B (fun z : L ↦
      ((normalizedAbsoluteValue L z : ℝ)⁻¹ ^ 2) • f ((coordEquiv B).symm z))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [LinearEquiv.symm_apply_apply, normalizedAbsoluteValue_coordEquiv, NNRat.cast_pow,
    ← inv_pow, ← pow_mul, mul_comm n 2]

end UnramifiedMetricAndHaar

end KelvinInversion

/-! ### Concrete Non-Vacuity Witnesses on $\mathbb{Q}_2(\zeta_3)$ over $\mathbb{Q}_2$ -/

section ConcreteWitness

private lemma isOpen_valuationBall_aux {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (k : ℤ) :
    IsOpen (valuationBall F k) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := F) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ k ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ k : Fˣ).ne_zero)

/-- Concrete non-vacuity and integral witness on $K = \mathbb{Q}_2$, $n = 2$, and
$L = \mathbb{Q}_2(\zeta_3)$ (`TauCeti.UnramifiedQuadratic`): verifies the norm identity, Haar
pushforward, and explicit inversion Jacobian integral of $\mathbf{1}_{S_L(1)}$. -/
theorem unramifiedQuadratic_coordEquiv_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
    have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
    Nontrivial UnramifiedQuadratic ∧ IsUnramified ℚ_[2] UnramifiedQuadratic ∧
      Module.finrank ℚ_[2] UnramifiedQuadratic = 2 ∧ Nat.card 𝓀[UnramifiedQuadratic] = 4 ∧
      (∃ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
        (∀ x : Fin 2 → ℚ_[2],
          normalizedAbsoluteValue UnramifiedQuadratic (coordEquiv B x) =
            localVecNorm ℚ_[2] x ^ 2) ∧
        normalizedAbsoluteValue UnramifiedQuadratic
          (coordEquiv B ![(2 : ℚ_[2]), (1 : ℚ_[2])]) = 1 ∧
        normalizedAbsoluteValue UnramifiedQuadratic
          (coordEquiv B ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]) = 4 ∧
        Measure.map (coordHomeomorph B) (localVecHaar ℚ_[2] 2) =
          localAddHaar UnramifiedQuadratic ∧
        Measure.map (coordHomeomorph B) (localVecHaar ℚ_[2] 2)
          (𝒪[UnramifiedQuadratic] : Set UnramifiedQuadratic) = 1 ∧
        localAddHaar UnramifiedQuadratic
          (coordEquiv B '' integerBox ℚ_[2] (Fin 2)) = 1) ∧
      (let f : UnramifiedQuadratic → ℝ :=
        (valuationSphere UnramifiedQuadratic 1).indicator fun _ ↦ 1
       Integrable (fun y ↦ f y⁻¹) (localAddHaar UnramifiedQuadratic) ∧
       ∫ y, f y⁻¹ ∂(localAddHaar UnramifiedQuadratic) =
         ∫ z, ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ)⁻¹ ^ 2) • f z
           ∂(localAddHaar UnramifiedQuadratic) ∧
       ∫ y, f y⁻¹ ∂(localAddHaar UnramifiedQuadratic) = 3) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
  have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
  obtain ⟨hnt, hunr, hdeg, hcard, hB⟩ := unramifiedQuadratic_basis_witness
  refine ⟨hnt, hunr, hdeg, hcard, hB, ?_⟩
  dsimp only
  let S : Set UnramifiedQuadratic := valuationSphere UnramifiedQuadratic 1
  let f : UnramifiedQuadratic → ℝ := S.indicator fun _ ↦ 1
  have hS_open : IsOpen S := by
    rw [show S = valuationBall UnramifiedQuadratic 1 \ valuationBall UnramifiedQuadratic 2 from
      valuationSphere_eq_sdiff 1]
    refine (isOpen_valuationBall_aux 1).sdiff ?_
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := UnramifiedQuadratic) (.ofAdd 1)
    rw [valuationBall_eq_smul_integer hϖ 2]
    exact ((IsNonarchimedeanLocalField.isCompact_closedBall UnramifiedQuadratic 1).image
      (continuous_const_smul _)).isClosed
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hf_const : ∀ z ∈ S,
      ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ)⁻¹ ^ 2) • f z = (16 : ℝ) :=
    fun z hz ↦ by
      have hz_abs : normalizedAbsoluteValue UnramifiedQuadratic z = 4⁻¹ := by
        simpa [hcard] using mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hz
      dsimp only [f]; rw [Set.indicator_of_mem hz, smul_eq_mul, mul_one, hz_abs]; norm_num
  have hS_real : (localAddHaar UnramifiedQuadratic).real S = 3 / 16 := by
    rw [Measure.real, localAddHaar_valuationSphere, hcard, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr (by norm_num)) ENNReal.one_ne_top,
      ENNReal.zpow_neg, zpow_one, ENNReal.toReal_inv]; norm_num
  have hS_fin : localAddHaar UnramifiedQuadratic S ≠ ∞ := by
    rw [localAddHaar_valuationSphere, hcard]
    exact (ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
      (ENNReal.zpow_ne_top (by norm_num) (by norm_num) _).lt_top).ne
  have hfun : (fun z ↦ ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ)⁻¹ ^ 2) • f z) =
      S.indicator (fun _ ↦ (16 : ℝ)) := funext fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hf_const z hz
    · simp [f, Set.indicator_of_notMem hz]
  have hint_rhs : Integrable (fun z ↦
      ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ)⁻¹ ^ 2) • f z)
      (localAddHaar UnramifiedQuadratic) := by
    rw [hfun]; exact (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)
  have heq : ∫ y, f y⁻¹ ∂(localAddHaar UnramifiedQuadratic) =
      ∫ z, ((normalizedAbsoluteValue UnramifiedQuadratic z : ℝ)⁻¹ ^ 2) • f z
        ∂(localAddHaar UnramifiedQuadratic) := integral_inv_localAddHaar f
  exact ⟨(integrable_inv_iff_localAddHaar f).mpr hint_rhs, heq,
    by rw [heq, hfun, integral_indicator_const _ hS_meas, smul_eq_mul, hS_real]; norm_num⟩

/-- Concrete non-vacuity witness for `kelvinInversion` on $\mathbb{Q}_2^2$ via
$\mathbb{Q}_2(\zeta_3)$: verifies involutivity, norm inversion, the Ptolemaic distance formula,
and the degree-$4$ inversion Jacobian integral of $\mathbf{1}_{S_{\mathbb{Q}_2}^2(1)}$. -/
theorem unramifiedQuadratic_kelvinInversion_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    ∃ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
      let x : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (1 : ℚ_[2])]
      let y : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
      let g : (Fin 2 → ℚ_[2]) → ℝ := (localVecSphere ℚ_[2] 2 1).indicator fun _ ↦ 1
      kelvinInversion B (kelvinInversion B y) = y ∧
      localVecNorm ℚ_[2] (kelvinInversion B y) = 2⁻¹ ∧
      localVecNorm ℚ_[2] (kelvinInversion B x - kelvinInversion B y) =
        localVecNorm ℚ_[2] (x - y) / 2 ∧
      Integrable (fun z ↦ g (kelvinInversion B z)) (localVecHaar ℚ_[2] 2) ∧
      ∫ z, g (kelvinInversion B z) ∂(localVecHaar ℚ_[2] 2) = 3 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  obtain ⟨_, B, _⟩ := exists_integerRing_basis_fin (K := ℚ_[2]) (L := UnramifiedQuadratic)
    UnramifiedQuadratic.finrank_eq_two
  obtain ⟨_, hv1, _, _, _, hv2, _⟩ := localVecNorm_padic_two_witness
  let x : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (1 : ℚ_[2])]
  let y : Fin 2 → ℚ_[2] := ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]
  let S : Set (Fin 2 → ℚ_[2]) := localVecSphere ℚ_[2] 2 1
  let g : (Fin 2 → ℚ_[2]) → ℝ := S.indicator fun _ ↦ 1
  have hx0 : x ≠ 0 := fun h0 ↦ by
    dsimp only [x] at h0; rw [h0, localVecNorm_zero] at hv1; norm_num at hv1
  have hy0 : y ≠ 0 := fun h0 ↦ by
    dsimp only [y] at h0; rw [h0, localVecNorm_zero] at hv2; norm_num at hv2
  have hS_meas : MeasurableSet S := measurableSet_localVecSphere 2 1
  have hS_fin : localVecHaar ℚ_[2] 2 S ≠ ∞ := by
    rw [localVecHaar_localVecSphere, _root_.Padic.natCard_residueField 2]
    exact (ENNReal.mul_lt_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
      (ENNReal.zpow_ne_top (by norm_num) (by norm_num) _).lt_top).ne
  have hS_real : (localVecHaar ℚ_[2] 2).real S = 3 / 16 := by
    rw [localVecHaar_real_localVecSphere, _root_.Padic.natCard_residueField 2]; norm_num
  have hfun : (fun z ↦ ((localVecNorm ℚ_[2] z : ℝ)⁻¹ ^ (2 * 2)) • g z) =
      S.indicator (fun _ ↦ (16 : ℝ)) := funext fun z ↦ by
    by_cases hz : z ∈ S
    · have hzn : localVecNorm ℚ_[2] z = 2⁻¹ := by
        simpa [S, _root_.Padic.natCard_residueField 2] using mem_localVecSphere_iff.mp hz
      rw [Set.indicator_of_mem hz]
      dsimp only [g]; rw [Set.indicator_of_mem hz, smul_eq_mul, mul_one, hzn]; norm_num
    · simp [g, Set.indicator_of_notMem hz]
  have hint_rhs : Integrable (fun z ↦ ((localVecNorm ℚ_[2] z : ℝ)⁻¹ ^ (2 * 2)) • g z)
      (localVecHaar ℚ_[2] 2) := by
    rw [hfun]; exact (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)
  refine ⟨B, kelvinInversion_kelvinInversion B y, by rw [localVecNorm_kelvinInversion, hv2],
    ?_, (integrable_kelvinInversion_iff B g).mpr hint_rhs, ?_⟩
  · rw [localVecNorm_sub_kelvinInversion B hx0 hy0, hv1, hv2, one_mul]
  · rw [integral_kelvinInversion B g, hfun, integral_indicator_const _ hS_meas, smul_eq_mul,
      hS_real]
    norm_num

end ConcreteWitness

end Unramified

end LocalFieldAnalysis
