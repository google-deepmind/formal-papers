module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Moyal Orthogonality, Formal Dimension, and Canonical Plancherel–Weyl Dual Measure

For a strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U : G \to \mathcal{U}(H)$ of a locally compact abelian topological group $G$ with
Haar measure $\mu$ on a complete complex Hilbert space $H$ (without second-countability on $G$ or
separability on $H$), every matrix coefficient $x \mapsto \langle U_x \phi, \psi \rangle$ belongs
to $L^2(G, \mu)$ and satisfies Moyal's sesquilinear orthogonality relation with respect to a unique
positive formal dimension $d_U > 0$:
$$
  \int_G \overline{\langle U_x \phi_1, \psi_1 \rangle}\,
    \langle U_x \phi_2, \psi_2 \rangle\,d\mu(x)
  = d_U^{-1}\,\langle \phi_2, \phi_1 \rangle\,\langle \psi_1, \psi_2 \rangle.
$$
The proof combines the closed-graph resolvent $R = J J^*$ on the closed graph of the coefficient
map in $H \oplus_2 L^2(G, \mu)$, Topological Schur's Lemma for self-adjoint operators, open-set
Haar inversion invariance via Cavalieri's layer-cake formula, and complex polarization. When $m$ is
a Heisenberg multiplier inducing $\Phi_\sigma : G \xrightarrow{\sim} \widehat{G}$, pushing forward
$d_U \mu$ along $\Phi_\sigma$ yields the canonical Plancherel–Weyl dual Haar measure $\nu_U$ on
$\widehat{G}$ (regular whenever $\mu$ is regular) with unit-constant dual Moyal orthogonality.

## Main declarations

* `QuantumHarmonic.instMeasurableSpacePontryaginDual`,
  `QuantumHarmonic.instBorelSpacePontryaginDual`,
  `QuantumHarmonic.instIsHaarMeasureCount`, `QuantumHarmonic.instRegularCount`: scoped Borel
  measurable space on `PontryaginDual A` and regular Haar counting measure on discrete groups.
* `QuantumHarmonic.measure_inv_eq_of_isOpen`,
  `QuantumHarmonic.lintegral_ofReal_inv_eq_of_continuous`,
  `QuantumHarmonic.integral_inv_eq_of_continuous_nonneg`: open-set and continuous-integrand Haar
  inversion invariance on locally compact abelian groups without requiring regularity of `μ`.
* `QuantumHarmonic.IsContUnitaryProjectiveRep.memLp_inner_map_two`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.existsUnique_formalDim`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.formalDim`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.formalDim_pos`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.integral_conj_inner_mul_inner`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.integral_norm_inner_sq`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.formalDim_eq_of_integral`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.formalDim_eq_inv_integral_norm_sq`: formal dimension
  $d_U > 0$ and Moyal orthogonality on $G$.
* `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.plancherelMeasure`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.`
  `isHaarMeasure_plancherelMeasure`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.regular_plancherelMeasure`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.memLp_inner_dualOp_two`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.`
  `integral_conj_inner_dualOp_mul`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.integral_norm_inner_dualOp_sq`,
  `QuantumHarmonic.formalDim_punit_complex`: canonical Plancherel–Weyl dual Haar measure $\nu_U$,
  unit-norm dual Moyal orthogonality, and concrete sanity check on `PUnit` and `ℂ`.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise

namespace QuantumHarmonic

/-! ### Borel Measurable Space on the Pontryagin Dual and Discrete Counting Haar Measure -/

section PontryaginDualAndDiscreteHaar

/-- Borel measurable space on `PontryaginDual A` induced by its compact-open topology. -/
scoped instance instMeasurableSpacePontryaginDual
    {A : Type*} [Monoid A] [TopologicalSpace A] :
    MeasurableSpace (PontryaginDual A) :=
  borel (PontryaginDual A)

/-- `PontryaginDual A` is a `BorelSpace` with respect to its compact-open topology. -/
scoped instance instBorelSpacePontryaginDual
    {A : Type*} [Monoid A] [TopologicalSpace A] :
    BorelSpace (PontryaginDual A) where
  measurable_eq := rfl

/-- Counting measure on any discrete topological space equipped with its Borel $\sigma$-algebra is a
regular Borel measure. -/
scoped instance instRegularCount
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] : (Measure.count : Measure X).Regular where
  lt_top_of_isCompact _ hK := Measure.count_apply_lt_top.mpr hK.finite_of_discrete
  outerRegular A _ _ hr := ⟨A, Subset.rfl, isOpen_discrete A, hr⟩
  innerRegular U _ r hr := by
    by_cases hfin : U.Finite
    · exact ⟨U, Subset.rfl, hfin.isCompact, hr⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hr.ne_top
      obtain ⟨t, ht, rfl⟩ := Set.Infinite.exists_subset_card_eq hfin n
      exact ⟨(t : Set X), ht, t.finite_toSet.isCompact, by simpa [Measure.count_apply_finset]⟩

/-- Counting measure on any discrete topological group equipped with its Borel $\sigma$-algebra is a
Haar measure. -/
scoped instance instIsHaarMeasureCount
    {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G] : (Measure.count : Measure G).IsHaarMeasure where
  lt_top_of_isCompact _ hK := Measure.count_apply_lt_top.mpr hK.finite_of_discrete
  open_pos _ _ hU := Measure.count_ne_zero hU

end PontryaginDualAndDiscreteHaar

/-! ### Inversion Invariance of Haar Measure on Locally Compact Abelian Groups -/

section LCAInversionHaar

private lemma isHaarMeasure_inv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] : μ.inv.IsHaarMeasure where

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Every Haar measure `μ` on a locally compact abelian topological group assigns equal measure to
any open set `s` and its pointwise inverse `s⁻¹`, without requiring regularity of `μ`. -/
theorem measure_inv_eq_of_isOpen {s : Set G} (hs : IsOpen s) : μ s⁻¹ = μ s := by
  have : μ.inv.IsHaarMeasure := isHaarMeasure_inv μ
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := interior K ∩ (interior K)⁻¹
  have hV_open : IsOpen V := isOpen_interior.inter (isOpen_interior.preimage continuous_inv)
  have h1_int : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨1, h1_int, by simpa using h1_int⟩
  have hV_lt_top : μ V < ∞ :=
    (measure_mono (inter_subset_left.trans interior_subset)).trans_lt hK_comp.measure_lt_top
  have hV_inv : V⁻¹ = V := by ext x; simp [V, and_comm]
  have hV_scale : (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) * μ V = 1 * μ V := by
    have h := Measure.measure_isHaarMeasure_eq_smul_of_isOpen μ.inv μ hV_open
    rw [Measure.inv_apply, hV_inv, ENNReal.smul_def, smul_eq_mul] at h
    simpa using h.symm
  have hc : (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hV_pos.ne' hV_lt_top.ne).mp hV_scale
  have hs_scale := Measure.measure_isHaarMeasure_eq_smul_of_isOpen μ.inv μ hs
  rwa [Measure.inv_apply, ENNReal.smul_def, smul_eq_mul, hc, one_mul] at hs_scale

/-- For any Haar measure `μ` on a locally compact abelian topological group and any continuous
nonnegative function `f : G → ℝ`, the lower Lebesgue integral of `x ↦ ENNReal.ofReal (f x⁻¹)`
equals that of `x ↦ ENNReal.ofReal (f x)`. -/
theorem lintegral_ofReal_inv_eq_of_continuous {f : G → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x⁻¹) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall fun x ↦ hnn x⁻¹)
      (hf.comp continuous_inv).aemeasurable,
    lintegral_eq_lintegral_meas_lt μ (.of_forall hnn) hf.aemeasurable]
  congr 1 with t
  change μ ({x : G | t < f x})⁻¹ = μ {x : G | t < f x}
  exact measure_inv_eq_of_isOpen μ (isOpen_lt continuous_const hf)

/-- For any Haar measure `μ` on a locally compact abelian topological group and any continuous
nonnegative function `f : G → ℝ`, `∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ`. -/
theorem integral_inv_eq_of_continuous_nonneg {f : G → ℝ} (hf : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) :
    ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ hnn x⁻¹)
      (hf.comp continuous_inv).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hf.aestronglyMeasurable,
    lintegral_ofReal_inv_eq_of_continuous μ hf hnn]

private lemma memLp_two_inv_iff_of_continuous {f : G → ℂ} (hf : Continuous f) :
    MemLp (fun x ↦ f x⁻¹) 2 μ ↔ MemLp f 2 μ := by
  have hcont_inv : Continuous fun x ↦ f x⁻¹ := hf.comp continuous_inv
  rw [memLp_two_iff_integrable_sq_norm hcont_inv.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  have hg_cont : Continuous fun x ↦ ‖f x‖ ^ 2 := hf.norm.pow 2
  have hg_cont_inv : Continuous fun x ↦ ‖f x⁻¹‖ ^ 2 := hcont_inv.norm.pow 2
  have hlint : (∫⁻ x, ‖‖f x⁻¹‖ ^ 2‖ₑ ∂μ) = ∫⁻ x, ‖‖f x‖ ^ 2‖ₑ ∂μ := by
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact lintegral_ofReal_inv_eq_of_continuous μ hg_cont fun _ ↦ sq_nonneg _
  refine ⟨fun h ↦ ⟨hg_cont.aestronglyMeasurable, ?_⟩,
    fun h ↦ ⟨hg_cont_inv.aestronglyMeasurable, ?_⟩⟩
  · have hfin : (∫⁻ x, ‖‖f x⁻¹‖ ^ 2‖ₑ ∂μ) < ∞ := h.2; rwa [hlint] at hfin
  · have hfin : (∫⁻ x, ‖‖f x‖ ^ 2‖ₑ ∂μ) < ∞ := h.2; rwa [← hlint] at hfin

end LCAInversionHaar

/-! ### Moyal Orthogonality and Formal Dimension -/

section MoyalHelpers

private lemma norm_toLp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (hf.toLp f) (hf.toLp f))]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, inner_self_eq_norm_sq (𝕜 := ℂ)]

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma eq_const_mul_inner_of_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E → E → ℂ) (α : ℂ)
    (ha_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (ha_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hs_l : ∀ (c : ℂ) x y, B (c • x) y = star c * B x y)
    (hs_r : ∀ (c : ℂ) x y, B x (c • y) = c * B x y)
    (hdiag : ∀ x, B x x = α * ⟪x, x⟫_ℂ) (x y : E) : B x y = α * ⟪x, y⟫_ℂ := by
  have expand (F : E → E → ℂ) (fl : ∀ a b c, F (a + b) c = F a c + F b c)
      (fr : ∀ a b c, F a (b + c) = F a b + F a c)
      (sl : ∀ (c : ℂ) a b, F (c • a) b = star c * F a b)
      (sr : ∀ (c : ℂ) a b, F a (c • b) = c * F a b) :
      4 * F x y = F (x + y) (x + y) - F (x - y) (x - y) +
        (-Complex.I) * F (x + Complex.I • y) (x + Complex.I • y) -
        (-Complex.I) * F (x - Complex.I • y) (x - Complex.I • y) := by
    have dl (a b c : E) : F (a - b) c = F a c - F b c := by
      rw [sub_eq_add_neg, fl, ← neg_one_smul ℂ b, sl]; simp [sub_eq_add_neg]
    have dr (a b c : E) : F a (b - c) = F a b - F a c := by
      rw [sub_eq_add_neg, fr, ← neg_one_smul ℂ c, sr]; simp [sub_eq_add_neg]
    simp only [fl, fr, dl, dr, sl, sr, Complex.star_def, Complex.conj_I]
    linear_combination (2 * F x y - 2 * F y x) * Complex.I_sq
  have h1 := expand B ha_l ha_r hs_l hs_r
  have h2 := expand (fun u v ↦ α * ⟪u, v⟫_ℂ)
    (fun _ _ _ ↦ by simp [inner_add_left, mul_add])
    (fun _ _ _ ↦ by simp [inner_add_right, mul_add])
    (fun _ _ _ ↦ by simp [inner_smul_left]; ring)
    (fun _ _ _ ↦ by simp [inner_smul_right]; ring)
  rw [hdiag, hdiag, hdiag, hdiag] at h1
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h1.trans h2.symm)

private def prodL2LinearIsometryEquiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] E₂) (e₂ : F₁ ≃ₗᵢ[ℂ] F₂) :
    WithLp 2 (E₁ × F₁) ≃ₗᵢ[ℂ] WithLp 2 (E₂ × F₂) where
  toFun p := WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
  invFun p := WithLp.toLp 2 (e₁.symm p.fst, e₂.symm p.snd)
  map_add' p q := (WithLp.equiv 2 _).injective (Prod.ext (map_add e₁ _ _) (map_add e₂ _ _))
  map_smul' c p := (WithLp.equiv 2 _).injective (Prod.ext (map_smul e₁ c _) (map_smul e₂ c _))
  left_inv p :=
    (WithLp.equiv 2 _).injective (Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _))
  right_inv p :=
    (WithLp.equiv 2 _).injective (Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _))
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private lemma isSelfAdjoint_comp_adjoint
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (J : K →L[ℂ] H) :
    IsSelfAdjoint (J.comp J.adjoint) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪J (J.adjoint u), v⟫_ℂ = ⟪u, J (J.adjoint v)⟫_ℂ
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]

private lemma commute_comp_adjoint_of_intertwine
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : K →L[ℂ] H) (V : K ≃ₗᵢ[ℂ] K) (W : H →L[ℂ] H)
    (hW : ∀ u v : H, ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ) (hJV : ∀ z : K, J (V z) = W (J z)) :
    Commute W (J.comp J.adjoint) := by
  have hJadj (u : H) : J.adjoint (W u) = V (J.adjoint u) := by
    refine ext_inner_right ℂ fun z ↦ ?_
    calc
      ⟪J.adjoint (W u), z⟫_ℂ = ⟪W u, J z⟫_ℂ := J.adjoint_inner_left z (W u)
      _ = ⟪W u, J (V (V.symm z))⟫_ℂ := by rw [V.apply_symm_apply]
      _ = ⟪W u, W (J (V.symm z))⟫_ℂ := by rw [hJV]
      _ = ⟪u, J (V.symm z)⟫_ℂ := hW u (J (V.symm z))
      _ = ⟪J.adjoint u, V.symm z⟫_ℂ := (J.adjoint_inner_left (V.symm z) u).symm
      _ = ⟪V (J.adjoint u), z⟫_ℂ := (V.inner_map_eq_flip (J.adjoint u) z).symm
  ext u
  change W (J (J.adjoint u)) = J (J.adjoint (W u))
  rw [hJadj u, hJV]

private def graphSubmodule {G H : Type*} [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H →L[ℂ] H) (φ : H) (μ : Measure G) :
    Submodule ℂ (WithLp 2 (H × Lp ℂ 2 μ)) where
  carrier := {p | (fun x ↦ ⟪U x φ, p.fst⟫_ℂ) =ᵐ[μ] p.snd}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [WithLp.zero_fst, inner_zero_right, WithLp.zero_snd, hx, Pi.zero_apply]
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq, Lp.coeFn_add p.snd q.snd] with x hpx hqx hadd
    rw [WithLp.add_fst, inner_add_right, hpx, hqx, WithLp.add_snd, hadd, Pi.add_apply]
  smul_mem' c {p} hp := by
    filter_upwards [hp, Lp.coeFn_smul c p.snd] with x hpx hsmul
    rw [WithLp.smul_fst, inner_smul_right, hpx, WithLp.smul_snd, hsmul, Pi.smul_apply,
      smul_eq_mul]

private lemma isClosed_graphSubmodule {G H : Type*} [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H →L[ℂ] H) (φ : H) (μ : Measure G) :
    IsClosed (graphSubmodule U φ μ : Set (WithLp 2 (H × Lp ℂ 2 μ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu_mem hu_lim
  have h1_lim : Tendsto (fun n ↦ (u n).fst) atTop (𝓝 p.fst) :=
    ((WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hu_lim
  have h2_lim : Tendsto (fun n ↦ (u n).snd) atTop (𝓝 p.snd) :=
    ((WithLp.sndL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hu_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h2_lim).exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hu_mem (ns k)] with x hx_lim hx_eq
  have hx_inner : Tendsto (fun k ↦ ⟪U x φ, (u (ns k)).fst⟫_ℂ) atTop (𝓝 ⟪U x φ, p.fst⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (h1_lim.comp hns_mono.tendsto_atTop)
  exact tendsto_nhds_unique (hx_inner.congr hx_eq) hx_lim

private def twistPhase {G : Type*} [Group G] (m : G → G → Circle) (y x : G) : ℂ :=
  (m y y⁻¹ : ℂ) * star (m y⁻¹ x : ℂ)

private lemma norm_twistPhase {G : Type*} [Group G] (m : G → G → Circle) (y x : G) :
    ‖twistPhase m y x‖ = 1 := by simp [twistPhase]

private lemma twistPhase_ne_zero {G : Type*} [Group G] (m : G → G → Circle) (y x : G) :
    twistPhase m y x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_twistPhase]; exact one_ne_zero)

private lemma star_mul_twistPhase {G : Type*} [Group G] (m : G → G → Circle) (y x : G) :
    star (twistPhase m y x) * twistPhase m y x = 1 := by
  rw [star_mul_self_eq_ofReal_norm_sq, norm_twistPhase, one_pow, Complex.ofReal_one]

private lemma mul_star_twistPhase {G : Type*} [Group G] (m : G → G → Circle) (y x : G) :
    twistPhase m y x * star (twistPhase m y x) = 1 := by
  rw [mul_comm, star_mul_twistPhase]

end MoyalHelpers

section GroupCoefficientSymmetry

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsContUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Norm symmetry of matrix coefficients under group inversion:
`‖⟪U x φ, ψ⟫_ℂ‖ = ‖⟪U x⁻¹ ψ, φ⟫_ℂ‖`. -/
theorem norm_inner_map_eq_inv (hU : IsContUnitaryProjectiveRep U m) (x : G) (φ ψ : H) :
    ‖⟪U x φ, ψ⟫_ℂ‖ = ‖⟪U x⁻¹ ψ, φ⟫_ℂ‖ := by
  have h1 : ⟪U x φ, ψ⟫_ℂ = ⟪φ, star (U x) ψ⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h1, hU.star_eq_inv x, smul_apply, inner_smul_right,
    ← inner_conj_symm (U x⁻¹ ψ) φ, norm_mul, norm_star, Circle.norm_coe, one_mul,
    RCLike.norm_conj]

private lemma inner_map_map_right_eq_twistPhase (hU : IsContUnitaryProjectiveRep U m)
    (x y : G) (φ ψ : H) :
    ⟪U x φ, U y ψ⟫_ℂ = twistPhase m y x * ⟪U (y⁻¹ * x) φ, ψ⟫_ℂ := by
  have hadj : ⟪U x φ, U y ψ⟫_ℂ = ⟪star (U y) (U x φ), ψ⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  let a : ℂ := m y y⁻¹
  let b : ℂ := m y⁻¹ x
  have hstar_apply : star (U y) (U x φ) = star a • (b • U (y⁻¹ * x) φ) := by
    rw [hU.star_eq_inv y, FunLike.coe_smul, Pi.smul_apply, hU.map_mul_apply y⁻¹ x φ]
  rw [hadj, hstar_apply, inner_smul_left, inner_smul_left, ← RCLike.star_def, star_star,
    ← mul_assoc]
  rfl

private lemma continuous_twistPhase [IsTopologicalGroup G] [Nontrivial H]
    (hU : IsContUnitaryProjectiveRep U m) (y : G) : Continuous (twistPhase m y) :=
  continuous_const.mul <| continuous_star.comp <| continuous_subtypeVal.comp <|
    hU.continuous_uncurry_multiplier.comp (continuous_const.prodMk continuous_id)

end IsContUnitaryProjectiveRep

end GroupCoefficientSymmetry

section ClosedGraphSingleVector

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsContUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma memLp_twistPhase_mul_inv [Nontrivial H] (hU : IsContUnitaryProjectiveRep U m)
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ twistPhase m y x * g (y⁻¹ * x)) 2 μ := by
  have hcomp : MemLp (fun x ↦ g (y⁻¹ * x)) 2 μ :=
    (Lp.memLp g).comp_measurePreserving (measurePreserving_mul_left μ y⁻¹)
  refine hcomp.of_le_mul (c := 1)
    ((hU.continuous_twistPhase y).aestronglyMeasurable.mul hcomp.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_twistPhase, one_mul]

private lemma memLp_star_twistPhase_mul [Nontrivial H] (hU : IsContUnitaryProjectiveRep U m)
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ star (twistPhase m y (y * x)) * g (y * x)) 2 μ := by
  have hcomp : MemLp (fun x ↦ g (y * x)) 2 μ :=
    (Lp.memLp g).comp_measurePreserving (measurePreserving_mul_left μ y)
  have hc : Continuous fun x ↦ star (twistPhase m y (y * x)) :=
    continuous_star.comp ((hU.continuous_twistPhase y).comp (continuous_const_mul y))
  refine hcomp.of_le_mul (c := 1) (hc.aestronglyMeasurable.mul hcomp.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_star, norm_twistPhase, one_mul]

private def twistedLeftTrans [Nontrivial H] (hU : IsContUnitaryProjectiveRep U m)
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun g := (hU.memLp_twistPhase_mul_inv μ y g).toLp (fun x ↦ twistPhase m y x * g (y⁻¹ * x))
  invFun g := (hU.memLp_star_twistPhase_mul μ y g).toLp
    (fun x ↦ star (twistPhase m y (y * x)) * g (y * x))
  map_add' g₁ g₂ := Lp.ext <| by
    have hg_add : ∀ᵐ x ∂μ, (g₁ + g₂ : Lp ℂ 2 μ) x = g₁ x + g₂ x := Lp.coeFn_add g₁ g₂
    filter_upwards [(hU.memLp_twistPhase_mul_inv μ y (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((hU.memLp_twistPhase_mul_inv μ y g₁).toLp _)
        ((hU.memLp_twistPhase_mul_inv μ y g₂).toLp _),
      (hU.memLp_twistPhase_mul_inv μ y g₁).coeFn_toLp,
      (hU.memLp_twistPhase_mul_inv μ y g₂).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr hg_add] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
  map_smul' c g := Lp.ext <| by
    have hg_smul : ∀ᵐ x ∂μ, (c • g : Lp ℂ 2 μ) x = c * g x := Lp.coeFn_smul c g
    filter_upwards [(hU.memLp_twistPhase_mul_inv μ y (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((hU.memLp_twistPhase_mul_inv μ y g).toLp _),
      (hU.memLp_twistPhase_mul_inv μ y g).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr hg_smul] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, mul_left_comm]
  left_inv g := Lp.ext <| by
    let fg := (hU.memLp_twistPhase_mul_inv μ y g).toLp (fun x ↦ twistPhase m y x * g (y⁻¹ * x))
    have hfwd_ae : ∀ᵐ x ∂μ, fg x = twistPhase m y x * g (y⁻¹ * x) :=
      (hU.memLp_twistPhase_mul_inv μ y g).coeFn_toLp
    filter_upwards [(hU.memLp_star_twistPhase_mul μ y fg).coeFn_toLp,
      (eventually_mul_left_iff μ y).mpr hfwd_ae] with x h1 h2
    rw [h1, h2, inv_mul_cancel_left, ← mul_assoc, star_mul_twistPhase, one_mul]
  right_inv g := Lp.ext <| by
    let ig := (hU.memLp_star_twistPhase_mul μ y g).toLp
      (fun x ↦ star (twistPhase m y (y * x)) * g (y * x))
    have hinv_ae : ∀ᵐ x ∂μ, ig x = star (twistPhase m y (y * x)) * g (y * x) :=
      (hU.memLp_star_twistPhase_mul μ y g).coeFn_toLp
    filter_upwards [(hU.memLp_twistPhase_mul_inv μ y ig).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr hinv_ae] with x h1 h2
    rw [h1, h2, mul_inv_cancel_left, ← mul_assoc, mul_star_twistPhase, one_mul]
  norm_map' g := by
    change ‖(hU.memLp_twistPhase_mul_inv μ y g).toLp _‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    rw [eLpNorm_congr_ae (hU.memLp_twistPhase_mul_inv μ y g).coeFn_toLp]
    have hnorm (x : G) : ‖twistPhase m y x * g (y⁻¹ * x)‖ = ‖g (y⁻¹ * x)‖ := by
      rw [norm_mul, norm_twistPhase, one_mul]
    rw [eLpNorm_congr_norm_ae (hU.memLp_twistPhase_mul_inv μ y g).aestronglyMeasurable
        ((Lp.memLp g).comp_measurePreserving
          (measurePreserving_mul_left μ y⁻¹)).aestronglyMeasurable
        (Eventually.of_forall hnorm),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g)
        (measurePreserving_mul_left μ y⁻¹)]

private lemma prodL2_mem_graphSubmodule_iff [Nontrivial H] (hU : IsContUnitaryProjectiveRep U m)
    (φ : H) (y : G) (p : WithLp 2 (H × Lp ℂ 2 μ)) :
    prodL2LinearIsometryEquiv (hU.toLinearIsometryEquiv y) (twistedLeftTrans hU μ y) p ∈
        graphSubmodule U φ μ ↔ p ∈ graphSubmodule U φ μ := by
  let diagE := prodL2LinearIsometryEquiv (hU.toLinearIsometryEquiv y) (twistedLeftTrans hU μ y)
  have hfst : (diagE p).fst = U y p.fst := hU.toLinearIsometryEquiv_apply y p.fst
  have hsnd : (diagE p).snd = twistedLeftTrans hU μ y p.snd := rfl
  change (fun x ↦ ⟪U x φ, (diagE p).fst⟫_ℂ) =ᵐ[μ] (diagE p).snd ↔
    (fun x ↦ ⟪U x φ, p.fst⟫_ℂ) =ᵐ[μ] p.snd
  rw [hfst, hsnd]
  have htrans : (twistedLeftTrans hU μ y p.snd : G → ℂ) =ᵐ[μ]
      fun x ↦ twistPhase m y x * p.snd (y⁻¹ * x) :=
    (hU.memLp_twistPhase_mul_inv μ y p.snd).coeFn_toLp
  refine ⟨fun h ↦ (eventually_mul_left_iff μ y⁻¹).mp ?_, fun h ↦ ?_⟩
  · filter_upwards [h, htrans] with x hx1 hx2
    rw [hU.inner_map_map_right_eq_twistPhase x y φ, hx2] at hx1
    exact mul_left_cancel₀ (twistPhase_ne_zero m y x) hx1
  · filter_upwards [(eventually_mul_left_iff μ y⁻¹).mpr h, htrans] with x hx1 hx2
    rw [hU.inner_map_map_right_eq_twistPhase x y φ, hx1, hx2]

private def graphEquiv [Nontrivial H] (hU : IsContUnitaryProjectiveRep U m) (φ : H) (y : G) :
    graphSubmodule U φ μ ≃ₗᵢ[ℂ] graphSubmodule U φ μ := by
  let diagE := prodL2LinearIsometryEquiv (hU.toLinearIsometryEquiv y) (twistedLeftTrans hU μ y)
  exact
    { toFun := fun z ↦ ⟨diagE z.val, (hU.prodL2_mem_graphSubmodule_iff φ y z.val).mpr z.property⟩
      invFun := fun z ↦ ⟨diagE.symm z.val, by
        have hz := z.property; rw [← diagE.apply_symm_apply z.val] at hz
        exact (hU.prodL2_mem_graphSubmodule_iff φ y (diagE.symm z.val)).mp hz⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add diagE z₁.val z₂.val)
      map_smul' := fun c z ↦ Subtype.ext (map_smul diagE c z.val)
      left_inv := fun z ↦ Subtype.ext (diagE.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (diagE.apply_symm_apply z.val)
      norm_map' := fun z ↦ diagE.norm_map z.val }

private theorem exists_pos_forall_memLp_and_integral_sq_of_witness
    (hU : IsContUnitaryProjectiveRep U m) (hirr : IsTopIrreducible U) {φ : H} (hφ : φ ≠ 0)
    (hwit : ∃ ψ₀ : H, ψ₀ ≠ 0 ∧ MemLp (fun x ↦ ⟪U x φ, ψ₀⟫_ℂ) 2 μ) :
    ∃ α : ℝ, 0 < α ∧ ∀ ψ : H,
      MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ ∧ ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = α * ‖ψ‖ ^ 2 := by
  have : Nontrivial H := hirr.nontrivial
  have : CompleteSpace (graphSubmodule U φ μ) :=
    (isClosed_graphSubmodule U φ μ).completeSpace_coe
  let J : graphSubmodule U φ μ →L[ℂ] H :=
    (WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).comp (graphSubmodule U φ μ).subtypeL
  let R : H →L[ℂ] H := J.comp J.adjoint
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_comp_adjoint J
  have hR_comm : ∀ y : G, Commute (U y) R := fun y ↦
    commute_comp_adjoint_of_intertwine J (hU.graphEquiv φ y) (U y) (hU.inner_map_map y)
      fun z ↦ hU.toLinearIsometryEquiv_apply y z.val.fst
  obtain ⟨c, hc⟩ := hirr.exists_real_eq_smul_id_of_isSelfAdjoint hR_sa hR_comm
  have hnorm_Jadj (η : H) : ‖J.adjoint η‖ ^ 2 = c * ‖η‖ ^ 2 := by
    have h1 : ⟪J.adjoint η, J.adjoint η⟫_ℂ = (c : ℂ) * ⟪η, η⟫_ℂ := by
      calc
        ⟪J.adjoint η, J.adjoint η⟫_ℂ = ⟪η, R η⟫_ℂ := J.adjoint_inner_left (J.adjoint η) η
        _ = ⟪η, (c : ℂ) • η⟫_ℂ := by rw [hc]; rfl
        _ = (c : ℂ) * ⟪η, η⟫_ℂ := inner_smul_right _ _ _
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    refine Complex.ofReal_injective ?_
    calc
      ((‖J.adjoint η‖ ^ 2 : ℝ) : ℂ) = ((‖J.adjoint η‖ : ℂ) ^ 2) := by push_cast; ring
      _ = (c : ℂ) * ((‖η‖ : ℂ) ^ 2) := h1
      _ = ((c * ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨ψ₀, hψ₀_ne, hψ₀_mem⟩ := hwit
  have hc_pos : 0 < c := by
    have hψ₀_sq : 0 < ‖ψ₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ₀_ne) 2
    have hc_nonneg : 0 ≤ c := by
      have hnn : 0 ≤ c * ‖ψ₀‖ ^ 2 := by rw [← hnorm_Jadj ψ₀]; exact sq_nonneg _
      nlinarith
    refine lt_of_le_of_ne hc_nonneg fun hc0 ↦ ?_
    have hJadj0 : J.adjoint ψ₀ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hnorm_Jadj ψ₀, ← hc0, zero_mul]))
    let z₀ : graphSubmodule U φ μ :=
      ⟨WithLp.toLp 2 (ψ₀, hψ₀_mem.toLp _), hψ₀_mem.coeFn_toLp.symm⟩
    have hinner0 : ⟪ψ₀, ψ₀⟫_ℂ = 0 := by
      calc
        ⟪ψ₀, ψ₀⟫_ℂ = ⟪J z₀, ψ₀⟫_ℂ := rfl
        _ = ⟪z₀, J.adjoint ψ₀⟫_ℂ := (J.adjoint_inner_right z₀ ψ₀).symm
        _ = 0 := by rw [hJadj0, inner_zero_right]
    exact inner_self_ne_zero.mpr hψ₀_ne hinner0
  have hmem_and_norm (ψ : H) :
      MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ ∧
        ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = (c⁻¹ - 1) * ‖ψ‖ ^ 2 := by
    have hcC_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let z : graphSubmodule U φ μ := (c : ℂ)⁻¹ • J.adjoint ψ
    have hfst : z.val.fst = ψ := by
      change J ((c : ℂ)⁻¹ • J.adjoint ψ) = ψ
      rw [map_smul]
      change (c : ℂ)⁻¹ • R ψ = ψ
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hcC_ne,
        one_smul]
    have hae : (fun x ↦ ⟪U x φ, ψ⟫_ℂ) =ᵐ[μ] z.val.snd := hfst ▸ z.property
    have hψ_mem : MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ := (Lp.memLp z.val.snd).ae_eq hae.symm
    have htoLp : hψ_mem.toLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) = z.val.snd :=
      Lp.ext (hψ_mem.coeFn_toLp.trans hae)
    have hz_norm1 : ‖z.val‖ ^ 2 = ‖ψ‖ ^ 2 + ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst, ← htoLp, norm_toLp_two_sq]
    have hz_norm2 : ‖z.val‖ ^ 2 = c⁻¹ * ‖ψ‖ ^ 2 := by
      change ‖z‖ ^ 2 = c⁻¹ * ‖ψ‖ ^ 2
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        hnorm_Jadj ψ]
      field_simp [hc_pos.ne']
    exact ⟨hψ_mem, by linarith⟩
  refine ⟨c⁻¹ - 1, ?_, hmem_and_norm⟩
  have hf_cont : Continuous fun x ↦ ‖⟪U x φ, φ⟫_ℂ‖ ^ 2 :=
    (hU.continuous_inner_map φ φ).norm.pow 2
  have hf_int : Integrable (fun x ↦ ‖⟪U x φ, φ⟫_ℂ‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hU.stronglyMeasurable_inner_map φ φ).aestronglyMeasurable).mp
      (hmem_and_norm φ).1
  have hf1_ne : ‖⟪U 1 φ, φ⟫_ℂ‖ ^ 2 ≠ 0 := by
    rw [hU.map_one_apply]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inner_self_ne_zero.mpr hφ))
  have hint_pos : 0 < ∫ x, ‖⟪U x φ, φ⟫_ℂ‖ ^ 2 ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hf_int).mpr
      (hf_cont.isOpen_support.measure_pos μ ⟨1, hf1_ne⟩)
  rw [(hmem_and_norm φ).2] at hint_pos
  have hφ_sq : 0 < ‖φ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ) 2
  nlinarith

end IsContUnitaryProjectiveRep

end ClosedGraphSingleVector

section MoyalOrthogonality

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsContUnitaryProjectiveRep

variable {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- For a strongly continuous, topologically irreducible, square-integrable unitary projective
representation of a locally compact abelian group, **every** matrix coefficient
`x ↦ ⟪U x φ, ψ⟫_ℂ` belongs to `L²(G, μ)`. -/
theorem memLp_inner_map_two (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 μ := by
  by_cases hφ : φ = 0
  · subst hφ; simp
  · obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hmem₀⟩ := isSquareIntegrableProjRep_iff.mp hsq
    obtain ⟨_, _, hφ₀_all⟩ :=
      hU.exists_pos_forall_memLp_and_integral_sq_of_witness hirr hφ₀ ⟨ψ₀, hψ₀, hmem₀⟩
    have hmem_inv : MemLp (fun x ↦ ⟪U x⁻¹ φ₀, φ⟫_ℂ) 2 μ :=
      (memLp_two_inv_iff_of_continuous μ (hU.continuous_inner_map φ₀ φ)).mpr (hφ₀_all φ).1
    have hmem_φ_φ₀ : MemLp (fun x ↦ ⟪U x φ, φ₀⟫_ℂ) 2 μ :=
      hmem_inv.of_le_mul (c := 1) (hU.stronglyMeasurable_inner_map φ φ₀).aestronglyMeasurable
        (.of_forall fun x ↦ by rw [one_mul, hU.norm_inner_map_eq_inv])
    exact (hU.exists_pos_forall_memLp_and_integral_sq_of_witness hirr hφ
      ⟨φ₀, hφ₀, hmem_φ_φ₀⟩).choose_spec.2 ψ |>.1

/-- For a strongly continuous, topologically irreducible, square-integrable unitary projective
representation of a locally compact abelian group, every right matrix coefficient
`x ↦ ⟪ψ, U x φ⟫_ℂ` belongs to `L²(G, μ)`. -/
theorem memLp_inner_map_right_two (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    MemLp (fun x ↦ ⟪ψ, U x φ⟫_ℂ) 2 μ :=
  (memLp_inner_map_right_iff φ ψ).mpr (hU.memLp_inner_map_two hirr hsq φ ψ)

/-- Pairwise products of conjugate and ordinary matrix coefficients
`x ↦ star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ` are `μ`-integrable for all `φ₁ ψ₁ φ₂ ψ₂ : H`. -/
theorem integrable_conj_inner_mul_inner (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ₁ ψ₁ φ₂ ψ₂ : H) :
    Integrable (fun x ↦ star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ) μ :=
  (hU.memLp_inner_map_two hirr hsq φ₁ ψ₁).star.integrable_mul
    (hU.memLp_inner_map_two hirr hsq φ₂ ψ₂)

/-- Existence and uniqueness of the positive **formal dimension** `d > 0` in Moyal's orthogonality
relation on a locally compact abelian group. -/
theorem existsUnique_formalDim (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    ∃! d : ℝ, 0 < d ∧ ∀ φ₁ ψ₁ φ₂ ψ₂ : H,
      ∫ x, star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ ∂μ =
        (d⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  have : Nontrivial H := hirr.nontrivial
  obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hmem₀⟩ := isSquareIntegrableProjRep_iff.mp hsq
  obtain ⟨α₀, hα₀_pos, hφ₀_all⟩ :=
    hU.exists_pos_forall_memLp_and_integral_sq_of_witness hirr hφ₀ ⟨ψ₀, hψ₀, hmem₀⟩
  have hφ₀_sq_pos : 0 < ‖φ₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφ₀) 2
  let d : ℝ := ‖φ₀‖ ^ 2 / α₀
  have hd_pos : 0 < d := div_pos hφ₀_sq_pos hα₀_pos
  have hnorm_symm (φ ψ : H) : ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = ∫ x, ‖⟪U x ψ, φ⟫_ℂ‖ ^ 2 ∂μ := by
    have hpt : (fun x ↦ ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2) = fun x ↦ ‖⟪U x⁻¹ ψ, φ⟫_ℂ‖ ^ 2 :=
      funext fun x ↦ by rw [hU.norm_inner_map_eq_inv]
    rw [hpt]
    exact integral_inv_eq_of_continuous_nonneg μ
      ((hU.continuous_inner_map ψ φ).norm.pow 2) fun _ ↦ sq_nonneg _
  have hdiag_norm (φ ψ : H) : ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = d⁻¹ * ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
    by_cases hφ : φ = 0
    · subst hφ; simp
    · obtain ⟨α, _, hφ_all⟩ := hU.exists_pos_forall_memLp_and_integral_sq_of_witness hirr hφ
        ⟨φ₀, hφ₀, hU.memLp_inner_map_two hirr hsq φ φ₀⟩
      have hrel : α * ‖φ₀‖ ^ 2 = α₀ * ‖φ‖ ^ 2 := by
        rw [← (hφ_all φ₀).2, hnorm_symm φ φ₀, (hφ₀_all φ).2]
      have hα_eq : α = d⁻¹ * ‖φ‖ ^ 2 := by
        rw [inv_div, div_mul_eq_mul_div, eq_div_iff hφ₀_sq_pos.ne', hrel]
      rw [(hφ_all ψ).2, hα_eq, mul_assoc]
  have hdiag_complex (φ ψ : H) :
      ∫ x, star ⟪U x φ, ψ⟫_ℂ * ⟪U x φ, ψ⟫_ℂ ∂μ = (d⁻¹ : ℂ) * ⟪φ, φ⟫_ℂ * ⟪ψ, ψ⟫_ℂ := by
    have hpt : (fun x ↦ star ⟪U x φ, ψ⟫_ℂ * ⟪U x φ, ψ⟫_ℂ) =
        fun x ↦ ((‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
      funext fun _ ↦ star_mul_self_eq_ofReal_norm_sq _
    rw [hpt, integral_complex_ofReal, hdiag_norm φ ψ, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_mul, Complex.ofReal_pow]
  have hpolar_ψ (φ ψ₁ ψ₂ : H) :
      ∫ x, star ⟪U x φ, ψ₁⟫_ℂ * ⟪U x φ, ψ₂⟫_ℂ ∂μ = (d⁻¹ : ℂ) * ⟪φ, φ⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
    refine eq_const_mul_inner_of_diag
      (fun u v ↦ ∫ x, star ⟪U x φ, u⟫_ℂ * ⟪U x φ, v⟫_ℂ ∂μ) ((d⁻¹ : ℂ) * ⟪φ, φ⟫_ℂ)
      (fun u v w ↦ ?_) (fun u v w ↦ ?_) (fun c u v ↦ ?_) (fun c u v ↦ ?_)
      (fun u ↦ hdiag_complex φ u) ψ₁ ψ₂
    · simp_rw [inner_add_right, star_add, add_mul]
      exact integral_add (hU.integrable_conj_inner_mul_inner hirr hsq φ u φ w)
        (hU.integrable_conj_inner_mul_inner hirr hsq φ v φ w)
    · simp_rw [inner_add_right, mul_add]
      exact integral_add (hU.integrable_conj_inner_mul_inner hirr hsq φ u φ v)
        (hU.integrable_conj_inner_mul_inner hirr hsq φ u φ w)
    · simp_rw [inner_smul_right, star_mul', mul_assoc]; exact integral_const_mul (star c) _
    · simp_rw [inner_smul_right, mul_left_comm _ c]; exact integral_const_mul c _
  have hmoyal (φ₁ ψ₁ φ₂ ψ₂ : H) :
      ∫ x, star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ ∂μ = (d⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
    rw [mul_right_comm]
    refine eq_const_mul_inner_of_diag
      (fun u v ↦ ∫ x, star ⟪U x v, ψ₁⟫_ℂ * ⟪U x u, ψ₂⟫_ℂ ∂μ) ((d⁻¹ : ℂ) * ⟪ψ₁, ψ₂⟫_ℂ)
      (fun u v w ↦ ?_) (fun u v w ↦ ?_) (fun c u v ↦ ?_) (fun c u v ↦ ?_)
      (fun u ↦ by rw [hpolar_ψ u ψ₁ ψ₂, mul_right_comm]) φ₂ φ₁
    · simp_rw [map_add, inner_add_left, mul_add]
      exact integral_add (hU.integrable_conj_inner_mul_inner hirr hsq w ψ₁ u ψ₂)
        (hU.integrable_conj_inner_mul_inner hirr hsq w ψ₁ v ψ₂)
    · simp_rw [map_add, inner_add_left, star_add, add_mul]
      exact integral_add (hU.integrable_conj_inner_mul_inner hirr hsq v ψ₁ u ψ₂)
        (hU.integrable_conj_inner_mul_inner hirr hsq w ψ₁ u ψ₂)
    · have hpt (x : G) : star ⟪U x v, ψ₁⟫_ℂ * ⟪U x (c • u), ψ₂⟫_ℂ =
          star c * (star ⟪U x v, ψ₁⟫_ℂ * ⟪U x u, ψ₂⟫_ℂ) := by
        rw [map_smul, inner_smul_left, ← RCLike.star_def, mul_left_comm]
      simp_rw [hpt]; exact integral_const_mul (star c) _
    · have hpt (x : G) : star ⟪U x (c • v), ψ₁⟫_ℂ * ⟪U x u, ψ₂⟫_ℂ =
          c * (star ⟪U x v, ψ₁⟫_ℂ * ⟪U x u, ψ₂⟫_ℂ) := by
        rw [map_smul, inner_smul_left, ← RCLike.star_def, star_mul', star_star, mul_assoc]
      simp_rw [hpt]; exact integral_const_mul c _
  refine ⟨d, ⟨hd_pos, hmoyal⟩, fun d' ⟨_, hmoyal'⟩ ↦ ?_⟩
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : H)
  have hu_inner_ne : ⟪u, u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu_ne
  have heq := (hmoyal' u u u u).symm.trans (hmoyal u u u u)
  rw [mul_assoc, mul_assoc] at heq
  have hinv_C : (d' : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    simpa [Complex.ofReal_inv] using mul_right_cancel₀ (mul_ne_zero hu_inner_ne hu_inner_ne) heq
  exact Complex.ofReal_injective (inv_injective hinv_C)

/-- The **formal dimension** `d_U > 0` of a strongly continuous, topologically irreducible,
square-integrable unitary projective representation `U` relative to the Haar measure `μ`. -/
noncomputable def formalDim (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) : ℝ :=
  (hU.existsUnique_formalDim hirr hsq).choose

/-- Definitional unfolding of `formalDim`. -/
theorem formalDim_def (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    hU.formalDim hirr hsq = (hU.existsUnique_formalDim hirr hsq).choose := by rfl

/-- Strict positivity of the formal dimension `hU.formalDim hirr hsq > 0`. -/
theorem formalDim_pos (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    0 < hU.formalDim hirr hsq :=
  (hU.existsUnique_formalDim hirr hsq).choose_spec.1.1

/-- **Moyal orthogonality relation**: for all `φ₁ ψ₁ φ₂ ψ₂ : H`,
`∫ x, star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ ∂μ = (d_U⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ`. -/
theorem integral_conj_inner_mul_inner (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ₁ ψ₁ φ₂ ψ₂ : H) :
    ∫ x, star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ ∂μ =
      ((hU.formalDim hirr hsq)⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ :=
  (hU.existsUnique_formalDim hirr hsq).choose_spec.1.2 φ₁ ψ₁ φ₂ ψ₂

/-- Diagonal `L²` Moyal norm identity: for all `φ ψ : H`,
`∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = (hU.formalDim hirr hsq)⁻¹ * ‖φ‖ ^ 2 * ‖ψ‖ ^ 2`. -/
theorem integral_norm_inner_sq (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    ∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ = (hU.formalDim hirr hsq)⁻¹ * ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h := hU.integral_conj_inner_mul_inner hirr hsq φ ψ φ ψ
  have hpt : (fun x ↦ star ⟪U x φ, ψ⟫_ℂ * ⟪U x φ, ψ⟫_ℂ) =
      fun x ↦ ((‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    funext fun _ ↦ star_mul_self_eq_ofReal_norm_sq _
  rw [hpt, integral_complex_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  calc
    ((∫ x, ‖⟪U x φ, ψ⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ)
        = ((hU.formalDim hirr hsq)⁻¹ : ℂ) * ((‖φ‖ : ℂ) ^ 2) * ((‖ψ‖ : ℂ) ^ 2) := h
    _ = (((hU.formalDim hirr hsq)⁻¹ * ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          simp [Complex.ofReal_mul, Complex.ofReal_pow]

/-- Uniqueness characterization of `formalDim` from the full Moyal orthogonality relation. -/
theorem formalDim_eq_of_integral (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) {d : ℝ} (hd : 0 < d)
    (h : ∀ φ₁ ψ₁ φ₂ ψ₂ : H,
      ∫ x, star ⟪U x φ₁, ψ₁⟫_ℂ * ⟪U x φ₂, ψ₂⟫_ℂ ∂μ =
        (d⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ) :
    hU.formalDim hirr hsq = d :=
  ((hU.existsUnique_formalDim hirr hsq).choose_spec.2 d ⟨hd, h⟩).symm

/-- Explicit evaluation of `formalDim` from the `L²` norm of the diagonal matrix coefficient of any
unit vector `u : H` (`‖u‖ = 1`): `hU.formalDim hirr hsq = (∫ x, ‖⟪U x u, u⟫_ℂ‖ ^ 2 ∂μ)⁻¹`. -/
theorem formalDim_eq_inv_integral_norm_sq (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) {u : H} (hu : ‖u‖ = 1) :
    hU.formalDim hirr hsq = (∫ x, ‖⟪U x u, u⟫_ℂ‖ ^ 2 ∂μ)⁻¹ := by
  have h := hU.integral_norm_inner_sq hirr hsq u u
  rw [hu, one_pow, mul_one, mul_one] at h
  rw [h, inv_inv]

end IsContUnitaryProjectiveRep

end MoyalOrthogonality

/-! ### Canonical Plancherel–Weyl Dual Haar Measure -/

section PlancherelMeasure

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

namespace IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

variable {U : G → H →L[ℂ] H} {m : G → G → Circle} {hU : IsContUnitaryProjectiveRep U m}

/-- The canonical **Plancherel–Weyl dual Haar measure** `ν_U = (Φ_σ)_* (d_U • μ)` on
`PontryaginDual G`, pushing forward the formal-dimension-scaled Haar measure along the symplectic
topological group isomorphism `hm.symplecticEquiv`. -/
noncomputable def plancherelMeasure (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    Measure (PontryaginDual G) :=
  Measure.map hm.symplecticEquiv (ENNReal.ofReal (hU.formalDim hirr hsq) • μ)

/-- Definitional unfolding of `plancherelMeasure`. -/
theorem plancherelMeasure_def (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    hm.plancherelMeasure hirr hsq =
      Measure.map hm.symplecticEquiv (ENNReal.ofReal (hU.formalDim hirr hsq) • μ) := by rfl

/-- Evaluation of `plancherelMeasure` on any set `s : Set (PontryaginDual G)` via the measurable
embedding `hm.symplecticEquiv.toHomeomorph`. -/
@[simp, grind =]
theorem plancherelMeasure_apply (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (s : Set (PontryaginDual G)) :
    hm.plancherelMeasure hirr hsq s =
      ENNReal.ofReal (hU.formalDim hirr hsq) * μ (hm.symplecticEquiv ⁻¹' s) := by
  have hme : MeasurableEmbedding (hm.symplecticEquiv : G → PontryaginDual G) :=
    hm.symplecticEquiv.toHomeomorph.measurableEmbedding
  rw [plancherelMeasure_def, hme.map_apply, smul_apply, smul_eq_mul]

/-- The Plancherel–Weyl dual measure `hm.plancherelMeasure hirr hsq` is a Haar measure on
`PontryaginDual G`. -/
instance isHaarMeasure_plancherelMeasure (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    (hm.plancherelMeasure hirr hsq).IsHaarMeasure := by
  rw [plancherelMeasure_def]
  have : Measure.IsHaarMeasure (ENNReal.ofReal (hU.formalDim hirr hsq) • μ) :=
    Measure.IsHaarMeasure.smul μ
      (ENNReal.ofReal_pos.mpr (hU.formalDim_pos hirr hsq)).ne' ENNReal.ofReal_ne_top
  exact hm.symplecticEquiv.isHaarMeasure_map (μ := ENNReal.ofReal (hU.formalDim hirr hsq) • μ)

/-- When `μ` is a regular Haar measure on `G`, the Plancherel–Weyl dual measure
`hm.plancherelMeasure hirr hsq` is a regular Haar measure on `PontryaginDual G`. -/
instance regular_plancherelMeasure [μ.Regular] (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    (hm.plancherelMeasure hirr hsq).Regular := by
  rw [plancherelMeasure_def]
  have : (ENNReal.ofReal (hU.formalDim hirr hsq) • μ).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  exact Measure.Regular.map hm.symplecticEquiv.toHomeomorph

/-- `hm.symplecticEquiv` is measure-preserving from `d_U • μ` to `hm.plancherelMeasure hirr hsq`. -/
theorem measurePreserving_symplecticEquiv (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    MeasurePreserving hm.symplecticEquiv
      (ENNReal.ofReal (hU.formalDim hirr hsq) • μ)
      (hm.plancherelMeasure hirr hsq) :=
  ⟨(map_continuous hm.symplecticEquiv).measurable, rfl⟩

/-- `hm.symplecticEquiv.symm` is measure-preserving from `hm.plancherelMeasure hirr hsq` to
`d_U • μ`. -/
theorem measurePreserving_symplecticEquiv_symm (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    MeasurePreserving hm.symplecticEquiv.symm
      (hm.plancherelMeasure hirr hsq)
      (ENNReal.ofReal (hU.formalDim hirr hsq) • μ) := by
  refine ⟨(map_continuous hm.symplecticEquiv.symm).measurable, ?_⟩
  rw [plancherelMeasure_def, Measure.map_map (map_continuous hm.symplecticEquiv.symm).measurable
    (map_continuous hm.symplecticEquiv).measurable]
  have hcomp : (hm.symplecticEquiv.symm : PontryaginDual G → G) ∘ hm.symplecticEquiv = id :=
    funext fun x ↦ hm.symplecticEquiv.symm_apply_apply x
  rw [hcomp, Measure.map_id]

/-- Every dual matrix coefficient `ξ ↦ ⟪hm.dualOp ξ φ, ψ⟫_ℂ` belongs to
`L²(PontryaginDual G, hm.plancherelMeasure hirr hsq)`. -/
theorem memLp_inner_dualOp_two (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    MemLp (fun ξ ↦ ⟪hm.dualOp ξ φ, ψ⟫_ℂ) 2 (hm.plancherelMeasure hirr hsq) := by
  have hsmul : MemLp (fun x ↦ ⟪U x φ, ψ⟫_ℂ) 2 (ENNReal.ofReal (hU.formalDim hirr hsq) • μ) :=
    (hU.memLp_inner_map_two hirr hsq φ ψ).smul_measure ENNReal.ofReal_ne_top
  simpa [hm.dualOp_def, Function.comp_def] using
    hsmul.comp_measurePreserving (hm.measurePreserving_symplecticEquiv_symm hirr hsq)

/-- Every right dual matrix coefficient `ξ ↦ ⟪ψ, hm.dualOp ξ φ⟫_ℂ` belongs to
`L²(PontryaginDual G, hm.plancherelMeasure hirr hsq)`. -/
theorem memLp_inner_dualOp_right_two (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    MemLp (fun ξ ↦ ⟪ψ, hm.dualOp ξ φ⟫_ℂ) 2 (hm.plancherelMeasure hirr hsq) :=
  (memLp_inner_map_right_iff φ ψ).mpr (hm.memLp_inner_dualOp_two hirr hsq φ ψ)

/-- Pairwise products of conjugate and ordinary dual matrix coefficients are integrable with respect
to `hm.plancherelMeasure hirr hsq`. -/
theorem integrable_conj_inner_dualOp_mul (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ₁ ψ₁ φ₂ ψ₂ : H) :
    Integrable (fun ξ ↦ star ⟪hm.dualOp ξ φ₁, ψ₁⟫_ℂ * ⟪hm.dualOp ξ φ₂, ψ₂⟫_ℂ)
      (hm.plancherelMeasure hirr hsq) :=
  (hm.memLp_inner_dualOp_two hirr hsq φ₁ ψ₁).star.integrable_mul
    (hm.memLp_inner_dualOp_two hirr hsq φ₂ ψ₂)

/-- **Unit-constant dual Moyal orthogonality** on `PontryaginDual G` under
`hm.plancherelMeasure hirr hsq`:
`∫ ξ, star ⟪hm.dualOp ξ φ₁, ψ₁⟫_ℂ * ⟪hm.dualOp ξ φ₂, ψ₂⟫_ℂ ∂ν_U = ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ`. -/
theorem integral_conj_inner_dualOp_mul (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ₁ ψ₁ φ₂ ψ₂ : H) :
    ∫ ξ, star ⟪hm.dualOp ξ φ₁, ψ₁⟫_ℂ * ⟪hm.dualOp ξ φ₂, ψ₂⟫_ℂ
        ∂(hm.plancherelMeasure hirr hsq) = ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  have hd_pos : 0 < hU.formalDim hirr hsq := hU.formalDim_pos hirr hsq
  have hcont : Continuous fun ξ : PontryaginDual G ↦
      star ⟪hm.dualOp ξ φ₁, ψ₁⟫_ℂ * ⟪hm.dualOp ξ φ₂, ψ₂⟫_ℂ :=
    (continuous_star.comp ((hm.continuous_dualOp_apply φ₁).inner continuous_const)).mul
      ((hm.continuous_dualOp_apply φ₂).inner continuous_const)
  rw [plancherelMeasure_def,
    integral_map (map_continuous hm.symplecticEquiv).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hm.dualOp_symplecticEquiv]
  rw [integral_smul_measure, ENNReal.toReal_ofReal hd_pos.le,
    hU.integral_conj_inner_mul_inner hirr hsq φ₁ ψ₁ φ₂ ψ₂, Complex.real_smul]
  have hcancel : (hU.formalDim hirr hsq : ℂ) * ((hU.formalDim hirr hsq)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one]
  calc
    (hU.formalDim hirr hsq : ℂ) * (((hU.formalDim hirr hsq)⁻¹ : ℂ) * ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ)
        = ((hU.formalDim hirr hsq : ℂ) * ((hU.formalDim hirr hsq)⁻¹ : ℂ)) *
            (⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ) := by ring
    _ = ⟪φ₂, φ₁⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by rw [hcancel, one_mul]

/-- **Unit-constant dual Moyal norm identity** on `PontryaginDual G` under
`hm.plancherelMeasure hirr hsq`:
`∫ ξ, ‖⟪hm.dualOp ξ φ, ψ⟫_ℂ‖ ^ 2 ∂ν_U = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2`. -/
theorem integral_norm_inner_dualOp_sq (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (φ ψ : H) :
    ∫ ξ, ‖⟪hm.dualOp ξ φ, ψ⟫_ℂ‖ ^ 2 ∂(hm.plancherelMeasure hirr hsq) = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have h := hm.integral_conj_inner_dualOp_mul hirr hsq φ ψ φ ψ
  have hpt : (fun ξ ↦ star ⟪hm.dualOp ξ φ, ψ⟫_ℂ * ⟪hm.dualOp ξ φ, ψ⟫_ℂ) =
      fun ξ ↦ ((‖⟪hm.dualOp ξ φ, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    funext fun _ ↦ star_mul_self_eq_ofReal_norm_sq _
  rw [hpt, integral_complex_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h)

end IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

end PlancherelMeasure

/-! ### Concrete Sanity Check on `PUnit` and `ℂ` -/

section SanityCheck

/-- Sanity check: the formal dimension of the trivial representation of `PUnit` on `ℂ` with respect
to counting measure equals `1`. -/
@[simp]
theorem formalDim_punit_complex :
    isContUnitaryProjectiveRep_punit_complex.formalDim
      isTopIrreducible_punit_complex isSquareIntegrableProjRep_punit_complex = 1 := by
  rw [isContUnitaryProjectiveRep_punit_complex.formalDim_eq_inv_integral_norm_sq
    isTopIrreducible_punit_complex isSquareIntegrableProjRep_punit_complex
    (u := (1 : ℂ)) norm_one]
  simp

end SanityCheck

end QuantumHarmonic
