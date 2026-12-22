module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Basic
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Count.Topology

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Canonical Weyl Phase-Space Models and Irreducibility Sharpness

Concrete infinite-dimensional and finite-dimensional locally compact abelian Weyl phase-space
models instantiating the projective representation and Heisenberg-multiplier hypotheses of quantum
harmonic analysis, together with a reducible direct-sum counterexample demonstrating the sharpness
of topological irreducibility for the operator Plancherel theorem and strong operator
reconstruction.

1. **Infinite-dimensional discrete-torus Weyl model (`DiscreteTorusPhase`, `DiscreteTorusHilbert`,
   `discreteTorusWeylOp`)**: on $\mathbb{Z} \times \mathbb{T}$ (`Multiplicative ℤ × Circle`) with
   counting measure times normalized Haar probability measure (`discreteTorusHaar`), the Weyl
   operators $(U_{(n, z)} f)(k) = z^k f(k + n)$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ form a strongly
   continuous, topologically irreducible, integrable, and square-integrable unitary projective
   representation with inversion-even Heisenberg multiplier $m((n_1, z_1), (n_2, z_2)) = z_2^{n_1}$
   and formal dimension $d_U = 1$ witnessed on $\delta_0$. The Pontryagin-dual isomorphism
   $\Phi_\sigma : \mathbb{Z} \times \mathbb{T} \xrightarrow{\sim}
   \widehat{\mathbb{Z} \times \mathbb{T}}$ has explicit inverse
   $\chi \mapsto (n_1(\chi), \chi(1, 1)^{-1})$, where $n_1(\chi) \in \mathbb{Z}$ is the unique
   Fourier index of $z \mapsto \chi(0, z)$.
2. **Finite clock-and-shift Weyl model and irreducibility sharpness (`FiniteWeylPhase`,
   `clockShiftOp`, `reducibleClockShiftOp`, `reducibleOffDiagCLM`)**: on
   $(\mathbb{Z}/3\mathbb{Z})^2$ with counting Haar measure and primitive cube root
   $\omega = e^{2\pi i / 3}$, the clock-and-shift operators $(W_{(a, b)} v)(k) = \omega^{b k}
   v(k + a)$ on $\mathbb{C}^3$ satisfy all standing hypotheses of quantum harmonic analysis. Their
   diagonal direct sum $U = W \oplus W$ on $H_{\mathrm{red}} = \mathbb{C}^3 \oplus \mathbb{C}^3$
   satisfies every hypothesis except topological irreducibility, while the unit-norm off-diagonal
   $T_0 = |(e_0, 0)\rangle\langle(0, e_0)| \in S_1(H_{\mathrm{red}}) \cap S_2(H_{\mathrm{red}})$
   has identically vanishing quantum Fourier transform $\mathrm{tr}(T_0 U_\xi^*) = 0$ for all
   $\xi \in \widehat{G}$.

## Main declarations

* `QuantumHarmonic.circleHaar`, `QuantumHarmonic.DiscreteTorusPhase`,
  `QuantumHarmonic.discreteTorusHaar`, `QuantumHarmonic.DiscreteTorusHilbert`,
  `QuantumHarmonic.not_finiteDimensional_discreteTorusHilbert`,
  `QuantumHarmonic.separableSpace_discreteTorusHilbert`: normalized circle Haar probability measure,
  the discrete-torus phase space $\mathbb{Z} \times \mathbb{T}$ with product Haar measure, and the
  infinite-dimensional separable Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `QuantumHarmonic.discreteTorusMultiplier`, `QuantumHarmonic.discreteTorusWeylOp`,
  `QuantumHarmonic.isContUnitaryProjectiveRep_discreteTorusWeyl`,
  `QuantumHarmonic.isEvenMultiplier_discreteTorusMultiplier`,
  `QuantumHarmonic.symplecticBicharacter_discreteTorusMultiplier`,
  `QuantumHarmonic.circleCharIndex`, `QuantumHarmonic.discreteTorusInrCircle`,
  `QuantumHarmonic.discreteTorusDualInv`, `QuantumHarmonic.discreteTorusSymplecticEquiv`,
  `QuantumHarmonic.isHeisenbergMultiplier_discreteTorusWeyl`,
  `QuantumHarmonic.isTopIrreducible_discreteTorusWeyl`,
  `QuantumHarmonic.isIntegrableProjRep_discreteTorusWeyl`,
  `QuantumHarmonic.isSquareIntegrableProjRep_discreteTorusWeyl`,
  `QuantumHarmonic.inner_discreteTorusWeylOp_single_zero`,
  `QuantumHarmonic.integral_norm_sq_inner_discreteTorusWeylOp_single_zero`: Weyl projective
  representation, explicit Pontryagin-dual isomorphism, topological irreducibility, and
  matrix-coefficient integrability on $\ell^2(\mathbb{Z}, \mathbb{C})$.
* `QuantumHarmonic.FiniteWeylPhase`, `QuantumHarmonic.cubeRootUnity`,
  `QuantumHarmonic.clockShiftMultiplier`, `QuantumHarmonic.clockShiftOp`,
  `QuantumHarmonic.isContUnitaryProjectiveRep_clockShift`,
  `QuantumHarmonic.isEvenMultiplier_clockShiftMultiplier`,
  `QuantumHarmonic.symplecticBicharacter_clockShiftMultiplier`,
  `QuantumHarmonic.isHeisenbergMultiplier_clockShift`,
  `QuantumHarmonic.isTopIrreducible_clockShift`,
  `QuantumHarmonic.isIntegrableProjRep_clockShift`,
  `QuantumHarmonic.isSquareIntegrableProjRep_clockShift`: finite clock-and-shift Weyl model on
  $(\mathbb{Z}/3\mathbb{Z})^2$ and $\mathbb{C}^3$.
* `QuantumHarmonic.ReducibleClockShiftHilbert`, `QuantumHarmonic.reducibleClockShiftOp`,
  `QuantumHarmonic.isContUnitaryProjectiveRep_reducibleClockShift`,
  `QuantumHarmonic.isHeisenbergMultiplier_reducibleClockShift`,
  `QuantumHarmonic.isIntegrableProjRep_reducibleClockShift`,
  `QuantumHarmonic.isSquareIntegrableProjRep_reducibleClockShift`,
  `QuantumHarmonic.not_isTopIrreducible_reducibleClockShift`,
  `QuantumHarmonic.reducibleOffDiagCLM`, `QuantumHarmonic.reducibleOffDiagS1`,
  `QuantumHarmonic.reducibleOffDiagS2`,
  `QuantumHarmonic.operatorTrace_reducibleOffDiagCLM_comp_star_dualOp`: reducible direct-sum Weyl
  model and rank-one trace-class/Hilbert–Schmidt counterexample with identically zero quantum
  Fourier transform.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace Topology
open TauCeti (SchattenEnd SchattenSpace)
open scoped BigOperators ENNReal InnerProductSpace QuantumHarmonic

namespace QuantumHarmonic

/-! ### Shared Unitarity Criterion for Group Actions -/

private lemma isUnitaryProjectiveRep_of_norm_map {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    (hnorm : ∀ x : G, ∀ v : H, ‖U x v‖ = ‖v‖) (hone : U 1 = 1)
    (hmul : ∀ x y : G, U x * U y = (m x y : ℂ) • U (x * y)) :
    IsUnitaryProjectiveRep U m where
  unitary_mem x := by
    have hl : ((m x⁻¹ x : ℂ)⁻¹ • U x⁻¹) * U x = 1 := by
      rw [smul_mul_assoc, hmul, inv_mul_cancel, hone, smul_smul,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
    have hr : U x * ((m x x⁻¹ : ℂ)⁻¹ • U x⁻¹) = 1 := by
      rw [mul_smul_comm, hmul, mul_inv_cancel, hone, smul_smul,
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
    let u : (H →L[ℂ] H)ˣ :=
      { val := U x
        inv := (m x x⁻¹ : ℂ)⁻¹ • U x⁻¹
        val_inv := hr
        inv_val := by
          calc
            ((m x x⁻¹ : ℂ)⁻¹ • U x⁻¹) * U x
                = (((m x⁻¹ x : ℂ)⁻¹ • U x⁻¹) * U x) * (((m x x⁻¹ : ℂ)⁻¹ • U x⁻¹) * U x) := by
                  rw [hl, one_mul]
            _ = ((m x⁻¹ x : ℂ)⁻¹ • U x⁻¹) * (U x * ((m x x⁻¹ : ℂ)⁻¹ • U x⁻¹)) * U x := by
                  simp only [mul_assoc]
            _ = 1 := by rw [hr, mul_one, hl] }
    exact IsUnit.mem_unitary_of_star_mul_self ⟨u, rfl⟩
      ((U x).norm_map_iff_adjoint_comp_self.mp (hnorm x))
  map_one := hone
  map_mul_eq := hmul

/-! ### Infinite-Dimensional Discrete-Torus Weyl Phase Space -/

/-- Normalized Haar probability measure on `Circle`, normalized so `circleHaar Set.univ = 1`. -/
def circleHaar : Measure Circle := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Definitional unfolding of `circleHaar`. -/
theorem circleHaar_def :
    circleHaar = Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ := by rfl

/-- `circleHaar` is a left-invariant Borel Haar measure on `Circle`. -/
instance isHaarMeasure_circleHaar : circleHaar.IsHaarMeasure := by
  rw [circleHaar_def]; infer_instance

/-- Total mass normalization `circleHaar Set.univ = 1`. -/
theorem circleHaar_univ : circleHaar Set.univ = 1 := by
  rw [circleHaar_def]; exact Measure.haarMeasure_self

/-- `circleHaar` is a probability measure on `Circle`. -/
instance isProbabilityMeasure_circleHaar : IsProbabilityMeasure circleHaar := ⟨circleHaar_univ⟩

/-- Character orthogonality on `Circle`: $\int_{\mathbb{T}} z^k\,dm_{\mathbb{T}}(z) = \delta_{k, 0}$
for all $k \in \mathbb{Z}$. -/
theorem integral_circleHaar_zpow (k : ℤ) :
    ∫ z : Circle, (z ^ k : ℂ) ∂circleHaar = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    let w : Circle := Circle.exp (Real.pi / (k : ℝ))
    have hw_pow : (w ^ k : ℂ) = -1 := by
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      calc
        (w ^ k : ℂ) = ↑(Circle.exp (k • (Real.pi / (k : ℝ)))) := by
          rw [← Circle.coe_zpow, Circle.exp_zsmul]
        _ = ↑(Circle.exp Real.pi) := by rw [zsmul_eq_mul, mul_div_cancel₀ Real.pi hkR]
        _ = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    have hinv : ∫ z : Circle, ((w * z) ^ k : ℂ) ∂circleHaar =
        ∫ z : Circle, (z ^ k : ℂ) ∂circleHaar :=
      integral_mul_left_eq_self (fun z : Circle ↦ (z ^ k : ℂ)) w
    have hpull : ∫ z : Circle, ((w * z) ^ k : ℂ) ∂circleHaar =
        (w ^ k : ℂ) * ∫ z : Circle, (z ^ k : ℂ) ∂circleHaar := by
      rw [show (fun z : Circle ↦ ((w * z) ^ k : ℂ)) =
          fun z : Circle ↦ (w ^ k : ℂ) * (z ^ k : ℂ) by ext z; simp [← Circle.coe_zpow, mul_zpow],
        integral_const_mul]
    rw [hpull, hw_pow] at hinv
    linear_combination -hinv / 2

/-- The locally compact Hausdorff abelian discrete-torus Weyl phase space
$\mathbb{Z} \times \mathbb{T}$, realized multiplicatively as `Multiplicative ℤ × Circle`. -/
abbrev DiscreteTorusPhase : Type := Multiplicative ℤ × Circle

/-- Product Haar measure $\mu_{\mathbb{Z}} \otimes m_{\mathbb{T}}$ on `DiscreteTorusPhase`. -/
def discreteTorusHaar : Measure DiscreteTorusPhase :=
  (Measure.count : Measure (Multiplicative ℤ)).prod circleHaar

/-- Definitional unfolding of `discreteTorusHaar`. -/
theorem discreteTorusHaar_def :
    discreteTorusHaar = (Measure.count : Measure (Multiplicative ℤ)).prod circleHaar := by rfl

/-- `discreteTorusHaar` is a Borel Haar measure on `DiscreteTorusPhase`. -/
instance isHaarMeasure_discreteTorusHaar : discreteTorusHaar.IsHaarMeasure := by
  rw [discreteTorusHaar_def]; infer_instance

/-- `discreteTorusHaar` is $\sigma$-finite. -/
instance sigmaFinite_discreteTorusHaar : SigmaFinite discreteTorusHaar := by
  rw [discreteTorusHaar_def]; infer_instance

/-- `discreteTorusHaar` is regular on `DiscreteTorusPhase`. -/
instance regular_discreteTorusHaar : discreteTorusHaar.Regular := inferInstance

/-- The infinite-dimensional complex Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$ carrying the
discrete-torus Weyl representation. -/
abbrev DiscreteTorusHilbert : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- `DiscreteTorusHilbert` is nontrivial (witnessed by $\delta_0 \ne 0$). -/
instance nontrivial_discreteTorusHilbert : Nontrivial DiscreteTorusHilbert := by
  refine ⟨0, lp.single 2 (0 : ℤ) (1 : ℂ), fun h ↦ ?_⟩
  have h1 : (lp.single 2 (0 : ℤ) (1 : ℂ) : DiscreteTorusHilbert) 0 = 0 := by rw [← h]; rfl
  simp at h1

/-- `DiscreteTorusHilbert` ($\ell^2(\mathbb{Z}, \mathbb{C})$) is a separable topological space. -/
instance separableSpace_discreteTorusHilbert : SeparableSpace DiscreteTorusHilbert :=
  lp.separableSpace (p := 2) ENNReal.ofNat_ne_top

/-- `DiscreteTorusHilbert` ($\ell^2(\mathbb{Z}, \mathbb{C})$) is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_discreteTorusHilbert :
    ¬ FiniteDimensional ℂ DiscreteTorusHilbert := fun _ ↦ by
  have : Finite ℤ :=
    LinearIndependent.finite (lp.linearIndependent_single_one (𝕜 := ℂ) (ι := ℤ) (p := 2))
  exact _root_.not_finite ℤ

/-- The circle-valued Weyl multiplier $m((n_1, z_1), (n_2, z_2)) = z_2^{n_1}$ on
`DiscreteTorusPhase`. -/
def discreteTorusMultiplier (g₁ g₂ : DiscreteTorusPhase) : Circle :=
  g₂.2 ^ Multiplicative.toAdd g₁.1

/-- Definitional unfolding of `discreteTorusMultiplier`. -/
theorem discreteTorusMultiplier_def (g₁ g₂ : DiscreteTorusPhase) :
    discreteTorusMultiplier g₁ g₂ = g₂.2 ^ Multiplicative.toAdd g₁.1 := by rfl

/-- Pointwise evaluation of `discreteTorusMultiplier`. -/
@[simp, grind =]
theorem discreteTorusMultiplier_apply (g₁ g₂ : DiscreteTorusPhase) :
    discreteTorusMultiplier g₁ g₂ = g₂.2 ^ Multiplicative.toAdd g₁.1 := by rfl

private lemma discreteTorusWeyl_memℓp (g : DiscreteTorusPhase) (f : DiscreteTorusHilbert) :
    Memℓp (fun k : ℤ ↦ (g.2 ^ k : ℂ) * f (k + Multiplicative.toAdd g.1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hf : Summable fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp f).summable (by norm_num)
  refine ((Equiv.addRight (Multiplicative.toAdd g.1)).summable_iff.mpr hf).congr fun k ↦ ?_
  simp [← Circle.coe_zpow]

private def discreteTorusWeylVec (g : DiscreteTorusPhase) (f : DiscreteTorusHilbert) :
    DiscreteTorusHilbert :=
  ⟨fun k ↦ (g.2 ^ k : ℂ) * f (k + Multiplicative.toAdd g.1), discreteTorusWeyl_memℓp g f⟩

private def discreteTorusWeylLinearIsometry (g : DiscreteTorusPhase) :
    DiscreteTorusHilbert →ₗᵢ[ℂ] DiscreteTorusHilbert where
  toFun := discreteTorusWeylVec g
  map_add' _ _ := by ext k; exact mul_add _ _ _
  map_smul' _ _ := by ext k; exact mul_left_comm _ _ _
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
    change ‖discreteTorusWeylVec g f‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    refine (tsum_congr fun k ↦ ?_).trans ((Equiv.addRight (Multiplicative.toAdd g.1)).tsum_eq
      (fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal))
    change ‖(g.2 ^ k : ℂ) * f (k + Multiplicative.toAdd g.1)‖ ^ (2 : ℝ≥0∞).toReal = _
    simp [← Circle.coe_zpow]

/-- The modulation-translation Weyl unitary operator $U_{(n, z)}$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$, given coordinatewise by $(U_{(n, z)} f)(k) = z^k f(k + n)$. -/
def discreteTorusWeylOp (g : DiscreteTorusPhase) :
    DiscreteTorusHilbert →L[ℂ] DiscreteTorusHilbert :=
  (discreteTorusWeylLinearIsometry g).toContinuousLinearMap

/-- Coordinatewise evaluation of `discreteTorusWeylOp`. -/
@[simp, grind =]
theorem discreteTorusWeylOp_apply (g : DiscreteTorusPhase) (f : DiscreteTorusHilbert) (k : ℤ) :
    discreteTorusWeylOp g f k = (g.2 ^ k : ℂ) * f (k + Multiplicative.toAdd g.1) := by rfl

private lemma discreteTorusWeylOp_single (g : DiscreteTorusPhase) (i : ℤ) (c : ℂ) :
    discreteTorusWeylOp g (lp.single 2 i c) =
      (g.2 ^ (i - Multiplicative.toAdd g.1) : ℂ) •
        lp.single 2 (i - Multiplicative.toAdd g.1) c := by
  ext k
  rw [discreteTorusWeylOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    lp.single_apply]
  by_cases hk : k = i - Multiplicative.toAdd g.1
  · subst hk; simp
  · simp [hk, show k + Multiplicative.toAdd g.1 ≠ i from fun h ↦ hk (eq_sub_of_add_eq h)]

/-- `discreteTorusWeylOp` is a normalized unitary projective representation of `DiscreteTorusPhase`
on `DiscreteTorusHilbert` with multiplier `discreteTorusMultiplier`. -/
theorem isUnitaryProjectiveRep_discreteTorusWeyl :
    IsUnitaryProjectiveRep discreteTorusWeylOp discreteTorusMultiplier := by
  refine isUnitaryProjectiveRep_of_norm_map
    (fun g f ↦ (discreteTorusWeylLinearIsometry g).norm_map f) (by ext f k; simp) ?_
  intro g₁ g₂; ext f k
  simp only [mul_apply_eq_comp, discreteTorusWeylOp_apply, smul_apply, smul_eq_mul,
    discreteTorusMultiplier_apply, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← Circle.coe_zpow]
  rw [zpow_add, mul_zpow]; simp only [Circle.coe_mul]; ring_nf

private lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun z : Circle ↦ (z ^ k : ℂ) :=
  (continuous_induced_dom : Continuous fun z : Circle ↦ (z : ℂ)).zpow₀ k fun z ↦
    Or.inl (Circle.coe_ne_zero z)

/-- `discreteTorusWeylOp` is a strongly continuous unitary projective representation of
`DiscreteTorusPhase` on `DiscreteTorusHilbert` with multiplier `discreteTorusMultiplier`. -/
theorem isContUnitaryProjectiveRep_discreteTorusWeyl :
    IsContUnitaryProjectiveRep discreteTorusWeylOp discreteTorusMultiplier where
  __ := isUnitaryProjectiveRep_discreteTorusWeyl
  continuous_apply ψ := by
    rw [continuous_iff_continuousAt]; rintro ⟨n₀, z₀⟩
    refine lp.tendsto_apply_of_tendsto_apply_single ENNReal.ofNat_ne_top (C := 1)
      (Eventually.of_forall fun g ↦ isUnitaryProjectiveRep_discreteTorusWeyl.opNorm_le_one g)
      (fun i c ↦ ?_) ψ
    have hev : (fun g : DiscreteTorusPhase ↦ discreteTorusWeylOp g (lp.single 2 i c)) =ᶠ[𝓝 (n₀, z₀)]
        fun g : DiscreteTorusPhase ↦
          (g.2 ^ (i - Multiplicative.toAdd n₀) : ℂ) •
            lp.single 2 (i - Multiplicative.toAdd n₀) c := by
      filter_upwards [((isOpen_discrete {n₀}).prod isOpen_univ).mem_nhds
        ⟨mem_singleton n₀, mem_univ z₀⟩] with g hg
      rw [discreteTorusWeylOp_single, mem_singleton_iff.mp hg.1]
    refine Tendsto.congr' hev.symm ?_
    rw [discreteTorusWeylOp_single]
    exact (Continuous.smul ((continuous_circle_coe_zpow _).comp continuous_snd)
      continuous_const).continuousAt

/-- `discreteTorusMultiplier` is even under group inversion on `DiscreteTorusPhase`. -/
theorem isEvenMultiplier_discreteTorusMultiplier : IsEvenMultiplier discreteTorusMultiplier := by
  rw [isEvenMultiplier_iff]; intro g₁ g₂; simp [discreteTorusMultiplier_apply]

/-- Explicit symplectic bicharacter formula on `DiscreteTorusPhase`:
$\sigma((n_1, z_1), (n_2, z_2)) = z_2^{n_1} z_1^{-n_2}$. -/
theorem symplecticBicharacter_discreteTorusMultiplier (g₁ g₂ : DiscreteTorusPhase) :
    symplecticBicharacter discreteTorusMultiplier g₁ g₂ =
      g₂.2 ^ Multiplicative.toAdd g₁.1 * g₁.2 ^ (-Multiplicative.toAdd g₂.1) := by
  rw [symplecticBicharacter_apply, discreteTorusMultiplier_apply, discreteTorusMultiplier_apply,
    div_eq_mul_inv, zpow_neg]

/-- The unique integer winding/Fourier index $n \in \mathbb{Z}$ attached to a continuous character
$\gamma \in \widehat{\mathbb{T}}$ satisfying $\gamma(z) = z^n$ for all $z \in \mathbb{T}$. -/
def circleCharIndex (γ : PontryaginDual Circle) : ℤ :=
  (ContinuousMonoidHom.existsUnique_circle_eq_zpow γ).choose

/-- Pointwise power identity `γ z = z ^ circleCharIndex γ` for every character of `Circle`. -/
theorem circleCharIndex_spec (γ : PontryaginDual Circle) (z : Circle) :
    γ z = z ^ circleCharIndex γ :=
  (ContinuousMonoidHom.existsUnique_circle_eq_zpow γ).choose_spec.1 z

/-- Uniqueness characterization of `circleCharIndex`: `circleCharIndex γ = n` iff
`∀ z : Circle, γ z = z ^ n`. -/
theorem circleCharIndex_eq_iff {γ : PontryaginDual Circle} {n : ℤ} :
    circleCharIndex γ = n ↔ ∀ z : Circle, γ z = z ^ n :=
  ⟨fun h z ↦ h ▸ circleCharIndex_spec γ z, fun hn ↦
    ((ContinuousMonoidHom.existsUnique_circle_eq_zpow γ).choose_spec.2 n hn).symm⟩

/-- Continuous group embedding $z \mapsto (1, z)$ of `Circle` into `DiscreteTorusPhase`. -/
def discreteTorusInrCircle : Circle →ₜ* DiscreteTorusPhase where
  toFun z := (1, z)
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  continuous_toFun := continuous_const.prodMk continuous_id

/-- Pointwise evaluation of `discreteTorusInrCircle`. -/
@[simp, grind =]
theorem discreteTorusInrCircle_apply (z : Circle) : discreteTorusInrCircle z = (1, z) := by rfl

/-- Explicit inverse map $\widehat{\mathbb{Z} \times \mathbb{T}} \to \mathbb{Z} \times \mathbb{T}$
of the discrete-torus symplectic homomorphism, sending $\chi$ to
$(n_1(\chi), \chi(1, 1)^{-1})$ where $n_1(\chi)$ is the Fourier index of $z \mapsto \chi(0, z)$. -/
def discreteTorusDualInv (χ : PontryaginDual DiscreteTorusPhase) : DiscreteTorusPhase :=
  (Multiplicative.ofAdd (circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ)),
    (χ (Multiplicative.ofAdd 1, 1))⁻¹)

/-- Definitional unfolding of `discreteTorusDualInv`. -/
theorem discreteTorusDualInv_def (χ : PontryaginDual DiscreteTorusPhase) :
    discreteTorusDualInv χ =
      (Multiplicative.ofAdd (circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ)),
        (χ (Multiplicative.ofAdd 1, 1))⁻¹) := by rfl

/-- First coordinate of `discreteTorusDualInv χ`: the Fourier index of `z ↦ χ (1, z)`. -/
@[simp]
theorem discreteTorusDualInv_fst (χ : PontryaginDual DiscreteTorusPhase) :
    (discreteTorusDualInv χ).1 =
      Multiplicative.ofAdd (circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ)) := by rfl

/-- Second coordinate of `discreteTorusDualInv χ`: `(χ (Multiplicative.ofAdd 1, 1))⁻¹`. -/
@[simp]
theorem discreteTorusDualInv_snd (χ : PontryaginDual DiscreteTorusPhase) :
    (discreteTorusDualInv χ).2 = (χ (Multiplicative.ofAdd 1, 1))⁻¹ := by rfl

/-- Explicit topological group isomorphism
$\Phi_\sigma : \mathbb{Z} \times \mathbb{T} \simeq_{\mathrm{top}} \widehat{\mathbb{Z} \times
\mathbb{T}}$ induced by `discreteTorusMultiplier`, with inverse `discreteTorusDualInv`. -/
def discreteTorusSymplecticEquiv : DiscreteTorusPhase ≃ₜ* PontryaginDual DiscreteTorusPhase where
  toFun := isContUnitaryProjectiveRep_discreteTorusWeyl.symplecticHom
  invFun := discreteTorusDualInv
  left_inv := by
    rintro ⟨n₁, z₁⟩; refine Prod.ext ?_ (by simp [discreteTorusDualInv_snd])
    rw [discreteTorusDualInv_fst, ← ofAdd_toAdd n₁]
    exact congrArg Multiplicative.ofAdd
      (circleCharIndex_eq_iff.mpr fun z ↦ by simp [PontryaginDual.map_apply])
  right_inv χ := PontryaginDual.ext fun ⟨n₂, z₂⟩ ↦ by
    simp only [IsContUnitaryProjectiveRep.symplecticHom_apply_apply,
      symplecticBicharacter_discreteTorusMultiplier, discreteTorusDualInv_fst,
      discreteTorusDualInv_snd, toAdd_ofAdd]
    have hz : z₂ ^ circleCharIndex (PontryaginDual.map discreteTorusInrCircle χ) = χ (1, z₂) :=
      (circleCharIndex_spec (PontryaginDual.map discreteTorusInrCircle χ) z₂).symm
    have hpow : (Multiplicative.ofAdd (1 : ℤ), (1 : Circle)) ^ Multiplicative.toAdd n₂ =
        (n₂, 1) := by
      refine Prod.ext (Multiplicative.toAdd.injective ?_) (one_zpow _)
      change Multiplicative.toAdd
        (Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd n₂) = Multiplicative.toAdd n₂
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
    rw [hz, inv_zpow, zpow_neg, inv_inv, ← map_zpow χ, hpow, ← map_mul χ]; simp
  map_mul' := map_mul isContUnitaryProjectiveRep_discreteTorusWeyl.symplecticHom
  continuous_toFun := map_continuous isContUnitaryProjectiveRep_discreteTorusWeyl.symplecticHom
  continuous_invFun :=
    ((continuous_of_discreteTopology : Continuous fun γ : PontryaginDual Circle ↦
        Multiplicative.ofAdd (circleCharIndex γ)).comp
      (map_continuous (PontryaginDual.map discreteTorusInrCircle))).prodMk
      (continuous_eval_const (F := DiscreteTorusPhase →ₜ* Circle) (Multiplicative.ofAdd 1, 1)).inv

/-- Evaluation of `discreteTorusSymplecticEquiv` agrees with `symplecticBicharacter`. -/
@[simp]
theorem discreteTorusSymplecticEquiv_apply (g₁ g₂ : DiscreteTorusPhase) :
    discreteTorusSymplecticEquiv g₁ g₂ =
      symplecticBicharacter discreteTorusMultiplier g₁ g₂ := by
  change isContUnitaryProjectiveRep_discreteTorusWeyl.symplecticHom g₁ g₂ = _
  rw [IsContUnitaryProjectiveRep.symplecticHom_apply_apply]

/-- Evaluation of `discreteTorusSymplecticEquiv.symm` is `discreteTorusDualInv`. -/
@[simp]
theorem discreteTorusSymplecticEquiv_symm_apply (χ : PontryaginDual DiscreteTorusPhase) :
    discreteTorusSymplecticEquiv.symm χ = discreteTorusDualInv χ := by rfl

/-- `discreteTorusMultiplier` is a Heisenberg multiplier on `DiscreteTorusPhase`. -/
theorem isHeisenbergMultiplier_discreteTorusWeyl :
    isContUnitaryProjectiveRep_discreteTorusWeyl.IsHeisenbergMultiplier :=
  isContUnitaryProjectiveRep_discreteTorusWeyl.isHeisenbergMultiplier_of_continuousMulEquiv
    discreteTorusSymplecticEquiv discreteTorusSymplecticEquiv_apply

/-- The canonical inverse `isHeisenbergMultiplier_discreteTorusWeyl.symplecticEquiv.symm` coincides
with the explicit formula `discreteTorusDualInv`. -/
@[simp]
theorem symplecticEquiv_symm_discreteTorusWeyl (χ : PontryaginDual DiscreteTorusPhase) :
    isHeisenbergMultiplier_discreteTorusWeyl.symplecticEquiv.symm χ = discreteTorusDualInv χ := by
  refine discreteTorusSymplecticEquiv.injective (PontryaginDual.ext fun g ↦ ?_)
  have h1 := discreteTorusSymplecticEquiv.apply_symm_apply χ
  rw [discreteTorusSymplecticEquiv_symm_apply] at h1
  rw [DFunLike.congr_fun h1 g, discreteTorusSymplecticEquiv_apply,
    isHeisenbergMultiplier_discreteTorusWeyl.symplecticBicharacter_symplecticEquiv_symm]

/-- `discreteTorusWeylOp` is topologically irreducible on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem isTopIrreducible_discreteTorusWeyl : IsTopIrreducible discreteTorusWeylOp := by
  rw [isTopIrreducible_iff]
  refine ⟨inferInstance, fun K hK hinv ↦ ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have : CompleteSpace K := hK.completeSpace_coe
    obtain ⟨f, hfK, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have ⟨k₀, hfk₀⟩ : ∃ k₀ : ℤ, f k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hfne (lp.ext (funext hall))
    let v : DiscreteTorusHilbert := discreteTorusWeylOp (Multiplicative.ofAdd k₀, 1) f
    have hvK : v ∈ K := hinv (Multiplicative.ofAdd k₀, 1) f hfK
    have hv0 : v 0 ≠ 0 := by simpa [v, discreteTorusWeylOp_apply] using hfk₀
    have horth_zero : ∀ h ∈ Kᗮ, h 0 = 0 := fun h hh ↦ by
      let F : ℤ → Circle → ℂ := fun k z ↦ (star (h k) * v k) * (z ^ k : ℂ)
      have hF_int : ∀ k : ℤ, Integrable (F k) circleHaar := fun k ↦
        (Continuous.mul continuous_const
          (continuous_circle_coe_zpow k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hF_sum : Summable fun k : ℤ ↦ ∫ z : Circle, ‖F k z‖ ∂circleHaar :=
        (lp.summable_mul (by simpa using Real.HolderConjugate.two_two) h v).congr fun k ↦ by
          simp [F, ← Circle.coe_zpow]
      have hzero_z : ∀ z : Circle, (∑' k : ℤ, F k z) = 0 := fun z ↦ by
        have hinner : ⟪h, discreteTorusWeylOp (1, z) v⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hinv (1, z) v hvK) hh
        rw [lp.inner_eq_tsum] at hinner
        refine (tsum_congr fun k ↦ ?_).trans hinner
        simp only [F, discreteTorusWeylOp_apply, toAdd_one, add_zero, RCLike.inner_apply,
          RCLike.star_def]
        ring
      have hint_eq := (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
      have hterm : ∀ k : ℤ,
          ∫ z : Circle, F k z ∂circleHaar = if k = 0 then star (h 0) * v 0 else 0 := fun k ↦ by
        dsimp only [F]; rw [integral_const_mul, integral_circleHaar_zpow]
        by_cases hk : k = 0 <;> simp [hk]
      simp only [hzero_z, integral_zero, hterm, tsum_ite_eq] at hint_eq
      exact star_eq_zero.mp ((mul_eq_zero.mp hint_eq.symm).resolve_right hv0)
    have hKorth : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro h hh; refine lp.ext (funext fun m ↦ ?_)
      have hm_orth : discreteTorusWeylOp (Multiplicative.ofAdd m, 1) h ∈ Kᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        have hunit := isUnitaryProjectiveRep_discreteTorusWeyl
        calc
          ⟪u, discreteTorusWeylOp (Multiplicative.ofAdd m, 1) h⟫_ℂ
              = ⟪discreteTorusWeylOp (Multiplicative.ofAdd (-m), 1) u,
                  discreteTorusWeylOp (Multiplicative.ofAdd (-m), 1)
                    (discreteTorusWeylOp (Multiplicative.ofAdd m, 1) h)⟫_ℂ :=
                (hunit.inner_map_map (Multiplicative.ofAdd (-m), 1) _ _).symm
          _ = ⟪discreteTorusWeylOp (Multiplicative.ofAdd (-m), 1) u, h⟫_ℂ := by
                rw [hunit.map_mul_apply, show (Multiplicative.ofAdd (-m), (1 : Circle)) *
                    (Multiplicative.ofAdd m, (1 : Circle)) = 1 by ext <;> simp, hunit.map_one_apply]
                simp [discreteTorusMultiplier_apply]
          _ = 0 := Submodule.inner_right_of_mem_orthogonal
                (hinv (Multiplicative.ofAdd (-m), 1) u hu) hh
      simpa [discreteTorusWeylOp_apply] using horth_zero _ hm_orth
    have hsup := K.isCompl_orthogonal.sup_eq_top
    rwa [hKorth, sup_bot_eq] at hsup

/-- Diagonal matrix coefficient of `discreteTorusWeylOp` on the unit basis vector
$\delta_0 = \mathrm{lp.single}\;2\;0\;1$:
$\langle U_{(n, z)} \delta_0, \delta_0 \rangle = \mathbf{1}_{\{1\}}(n)$. -/
theorem inner_discreteTorusWeylOp_single_zero (g : DiscreteTorusPhase) :
    ⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)), lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ =
      if g.1 = 1 then 1 else 0 := by
  rw [lp.inner_single_right]
  have hval : discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)) 0 =
      (lp.single 2 (0 : ℤ) (1 : ℂ) : DiscreteTorusHilbert) (Multiplicative.toAdd g.1) := by
    rw [discreteTorusWeylOp_apply, zpow_zero, one_mul, zero_add]
  rw [hval, lp.single_apply]
  by_cases hg : g.1 = 1
  · rw [hg, toAdd_one]; simp
  · simp [hg, show Multiplicative.toAdd g.1 ≠ 0 from fun h ↦ hg (Multiplicative.toAdd.injective h)]

private lemma discreteTorusHaar_singleton_prod_univ :
    discreteTorusHaar ({(1 : Multiplicative ℤ)} ×ˢ (Set.univ : Set Circle)) = 1 := by
  rw [discreteTorusHaar_def, Measure.prod_prod, Measure.count_singleton, circleHaar_univ, mul_one]

/-- Exact $L^1$ integral of the matrix coefficient on $\delta_0$:
$\int_{\mathbb{Z} \times \mathbb{T}} |\langle U_g \delta_0, \delta_0 \rangle|\,d\mu(g) = 1$. -/
theorem integral_norm_inner_discreteTorusWeylOp_single_zero :
    ∫ g : DiscreteTorusPhase,
      ‖⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)),
        lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ‖ ∂discreteTorusHaar = 1 := by
  let S : Set DiscreteTorusPhase := {(1 : Multiplicative ℤ)} ×ˢ Set.univ
  have hfun : (fun g : DiscreteTorusPhase ↦
      ‖⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)),
        lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ‖) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext g; rw [inner_discreteTorusWeylOp_single_zero]
    by_cases hg : g.1 = 1
    · simp [hg, S.indicator_of_mem ⟨hg, mem_univ g.2⟩]
    · simp [hg, S.indicator_of_notMem fun h ↦ hg h.1]
  rw [hfun, integral_indicator_const _ ((measurableSet_singleton _).prod MeasurableSet.univ),
    Measure.real, discreteTorusHaar_singleton_prod_univ]; simp

/-- Exact $L^2$ norm-square integral (formal dimension $d_U = 1$) on $\delta_0$:
$\int_{\mathbb{Z} \times \mathbb{T}} |\langle U_g \delta_0, \delta_0 \rangle|^2\,d\mu(g) = 1$. -/
theorem integral_norm_sq_inner_discreteTorusWeylOp_single_zero :
    ∫ g : DiscreteTorusPhase,
      ‖⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)),
        lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ‖ ^ 2 ∂discreteTorusHaar = 1 := by
  rw [show (fun g : DiscreteTorusPhase ↦
      ‖⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)),
        lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ‖ ^ 2) =
      fun g ↦ ‖⟪discreteTorusWeylOp g (lp.single 2 (0 : ℤ) (1 : ℂ)),
        lp.single 2 (0 : ℤ) (1 : ℂ)⟫_ℂ‖ by
    ext g; rw [inner_discreteTorusWeylOp_single_zero]; by_cases hg : g.1 = 1 <;> simp [hg],
    integral_norm_inner_discreteTorusWeylOp_single_zero]

/-- `discreteTorusWeylOp` is an integrable projective representation with respect to
`discreteTorusHaar`, witnessed by $\delta_0 = \mathrm{lp.single}\;2\;0\;1$. -/
theorem isIntegrableProjRep_discreteTorusWeyl :
    IsIntegrableProjRep discreteTorusWeylOp discreteTorusHaar := by
  rw [isIntegrableProjRep_iff]
  let δ₀ : DiscreteTorusHilbert := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hδ₀_ne : δ₀ ≠ 0 := fun h0 ↦ by
    have h1 : δ₀ 0 = 0 := by rw [h0]; rfl
    simp [δ₀] at h1
  refine ⟨δ₀, hδ₀_ne, ?_⟩
  let S : Set DiscreteTorusPhase := {(1 : Multiplicative ℤ)} ×ˢ Set.univ
  have hfun : (fun g : DiscreteTorusPhase ↦ ⟪discreteTorusWeylOp g δ₀, δ₀⟫_ℂ) =
      S.indicator (fun _ ↦ (1 : ℂ)) := by
    ext g; rw [inner_discreteTorusWeylOp_single_zero]
    by_cases hg : g.1 = 1
    · rw [S.indicator_of_mem ⟨hg, mem_univ g.2⟩, ite_eq_left_iff.mpr fun h ↦ (h hg).elim]
    · rw [S.indicator_of_notMem fun h ↦ hg h.1, ite_eq_right_iff.mpr fun h ↦ (hg h).elim]
  rw [hfun, integrable_indicator_iff ((measurableSet_singleton _).prod MeasurableSet.univ)]
  exact integrableOn_const (by rw [discreteTorusHaar_singleton_prod_univ]; exact ENNReal.one_ne_top)

/-- `discreteTorusWeylOp` is square-integrable with respect to `discreteTorusHaar`. -/
theorem isSquareIntegrableProjRep_discreteTorusWeyl :
    IsSquareIntegrableProjRep discreteTorusWeylOp discreteTorusHaar :=
  isIntegrableProjRep_discreteTorusWeyl.isSquareIntegrableProjRep
    isContUnitaryProjectiveRep_discreteTorusWeyl

/-! ### Finite Clock-and-Shift Weyl Model on `(ZMod 3)²` -/

/-- The finite discrete abelian Weyl phase space $(\mathbb{Z}/3\mathbb{Z})^2$ of order $9$,
realized multiplicatively as `Multiplicative (ZMod 3 × ZMod 3)`. -/
abbrev FiniteWeylPhase : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- `FiniteWeylPhase` has cardinality $9$. -/
theorem card_finiteWeylPhase : Fintype.card FiniteWeylPhase = 9 := by decide

/-- The primitive cube root of unity $\omega = e^{2\pi i / 3} \in \mathbb{T}$. -/
def cubeRootUnity : Circle := Circle.exp (2 * Real.pi / 3)

/-- Definitional unfolding of `cubeRootUnity`. -/
theorem cubeRootUnity_def : cubeRootUnity = Circle.exp (2 * Real.pi / 3) := by rfl

/-- Coercion of `cubeRootUnity` to `ℂ` is `Complex.exp (2 * Real.pi * Complex.I / 3)`. -/
@[simp]
theorem coe_cubeRootUnity : (cubeRootUnity : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [cubeRootUnity_def, Circle.coe_exp]; congr 1; push_cast; ring

/-- `cubeRootUnity` has order dividing $3$: $\omega^3 = 1$. -/
@[simp]
theorem cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  apply Circle.ext
  rw [Circle.coe_pow, coe_cubeRootUnity, ← Complex.exp_natCast_mul,
    show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, Circle.coe_one]

/-- `cubeRootUnity` is nontrivial: $\omega \ne 1$. -/
theorem cubeRootUnity_ne_one : cubeRootUnity ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (by simpa [coe_cubeRootUnity] using congrArg (fun z : Circle ↦ (z : ℂ)) h1)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : (3 : ℂ) * n = 1 := mul_right_cancel₀ hpi (by linear_combination -3 * hn)
  have hZ : 3 * n = 1 := by exact_mod_cast h3
  omega

/-- Cyclotomic sum identity $1 + \omega + \omega^2 = 0$ in `ℂ`. -/
theorem one_add_cubeRootUnity_add_sq :
    1 + (cubeRootUnity : ℂ) + (cubeRootUnity : ℂ) ^ 2 = 0 := by
  have hne : (cubeRootUnity : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ cubeRootUnity_ne_one (Circle.ext h)
  have hmul : ((cubeRootUnity : ℂ) - 1) * (1 + (cubeRootUnity : ℂ) + (cubeRootUnity : ℂ) ^ 2) =
      0 := by
    calc
      ((cubeRootUnity : ℂ) - 1) * (1 + (cubeRootUnity : ℂ) + (cubeRootUnity : ℂ) ^ 2)
          = ↑(cubeRootUnity ^ 3) - 1 := by rw [Circle.coe_pow]; ring
      _ = 0 := by rw [cubeRootUnity_pow_three, Circle.coe_one, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma cubeRootUnity_pow_mod_three (n : ℕ) :
    cubeRootUnity ^ (n % 3) = cubeRootUnity ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, cubeRootUnity_pow_three, one_pow, one_mul]

private lemma cubeRootUnity_pow_val_add (a b : ZMod 3) :
    cubeRootUnity ^ (a + b).val = cubeRootUnity ^ a.val * cubeRootUnity ^ b.val := by
  rw [ZMod.val_add, cubeRootUnity_pow_mod_three, pow_add]

private lemma cubeRootUnity_pow_val_mul (a b : ZMod 3) :
    cubeRootUnity ^ (a.val * b.val) = cubeRootUnity ^ (a * b).val := by
  rw [ZMod.val_mul, cubeRootUnity_pow_mod_three]

private lemma cubeRootUnity_pow_val_neg (a : ZMod 3) :
    cubeRootUnity ^ (-a).val = (cubeRootUnity ^ a.val)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← cubeRootUnity_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma cubeRootUnity_pow_val_eq_one_iff (a : ZMod 3) :
    cubeRootUnity ^ a.val = 1 ↔ a = 0 := by
  have hlt : a.val < 3 := ZMod.val_lt a
  interval_cases hval : a.val
  · rw [pow_zero]; exact ⟨fun _ ↦ (ZMod.val_eq_zero a).mp hval, fun _ ↦ rfl⟩
  · rw [pow_one]
    exact ⟨fun h ↦ (cubeRootUnity_ne_one h).elim, fun h0 ↦ by rw [h0, ZMod.val_zero] at hval; omega⟩
  · refine ⟨fun h2 ↦ False.elim (cubeRootUnity_ne_one ?_),
      fun h0 ↦ by rw [h0, ZMod.val_zero] at hval; omega⟩
    calc
      cubeRootUnity = cubeRootUnity ^ 3 * (cubeRootUnity ^ 2)⁻¹ := by group
      _ = 1 := by rw [cubeRootUnity_pow_three, h2, inv_one, mul_one]

private lemma exists_zmod_three_of_pow_three_eq_one {z : Circle} (hz : z ^ 3 = 1) :
    ∃ a : ZMod 3, z = cubeRootUnity ^ a.val := by
  have hz3 : (z : ℂ) ^ 3 = 1 := by rw [← Circle.coe_pow, hz, Circle.coe_one]
  have hw3 : (cubeRootUnity : ℂ) ^ 3 = 1 := by
    rw [← Circle.coe_pow, cubeRootUnity_pow_three, Circle.coe_one]
  have hpoly : ((z : ℂ) - 1) * ((z : ℂ) - (cubeRootUnity : ℂ)) *
      ((z : ℂ) - (cubeRootUnity : ℂ) ^ 2) = 0 := by
    linear_combination hz3 - hw3 -
      ((z : ℂ) ^ 2 - (cubeRootUnity : ℂ) * (z : ℂ)) * one_add_cubeRootUnity_add_sq
  rcases mul_eq_zero.mp hpoly with h12 | h2
  · rcases mul_eq_zero.mp h12 with h0 | h1
    · exact ⟨0, Circle.ext (by
        rw [ZMod.val_zero, pow_zero, Circle.coe_one]; exact sub_eq_zero.mp h0)⟩
    · exact ⟨1, Circle.ext (by
        rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]; exact sub_eq_zero.mp h1)⟩
  · exact ⟨2, Circle.ext (by
      rw [show (2 : ZMod 3).val = 2 from rfl, Circle.coe_pow]; exact sub_eq_zero.mp h2)⟩

/-- Multiplier $m((a_1, b_1), (a_2, b_2)) = \omega^{a_1 b_2}$ of the finite clock-and-shift Weyl
representation on `FiniteWeylPhase`. -/
def clockShiftMultiplier (g₁ g₂ : FiniteWeylPhase) : Circle :=
  cubeRootUnity ^ ((Multiplicative.toAdd g₁).1.val * (Multiplicative.toAdd g₂).2.val)

/-- Definitional unfolding of `clockShiftMultiplier`. -/
theorem clockShiftMultiplier_def (g₁ g₂ : FiniteWeylPhase) :
    clockShiftMultiplier g₁ g₂ =
      cubeRootUnity ^ ((Multiplicative.toAdd g₁).1.val * (Multiplicative.toAdd g₂).2.val) := by rfl

/-- Pointwise evaluation of `clockShiftMultiplier`. -/
@[simp, grind =]
theorem clockShiftMultiplier_apply (g₁ g₂ : FiniteWeylPhase) :
    clockShiftMultiplier g₁ g₂ =
      cubeRootUnity ^ ((Multiplicative.toAdd g₁).1.val * (Multiplicative.toAdd g₂).2.val) := by rfl

/-- The finite-dimensional clock-and-shift Weyl operator $W_{(a, b)}$ on
$\mathbb{C}^3 = \mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathbb{Z}/3\mathbb{Z})$, defined by
$(W_{(a, b)} v)(k) = \omega^{b k} v(k + a)$. -/
def clockShiftOp (g : FiniteWeylPhase) :
    EuclideanSpace ℂ (ZMod 3) →L[ℂ] EuclideanSpace ℂ (ZMod 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k : ZMod 3 ↦
        (cubeRootUnity ^ ((Multiplicative.toAdd g).2.val * k.val) : ℂ) *
          v (k + (Multiplicative.toAdd g).1)
      map_add' := fun _ _ ↦ by ext k; exact mul_add _ _ _
      map_smul' := fun _ _ ↦ by ext k; exact mul_left_comm _ _ _ }

/-- Coordinatewise evaluation of `clockShiftOp`. -/
@[simp, grind =]
theorem clockShiftOp_apply (g : FiniteWeylPhase) (v : EuclideanSpace ℂ (ZMod 3)) (k : ZMod 3) :
    clockShiftOp g v k =
      (cubeRootUnity ^ ((Multiplicative.toAdd g).2.val * k.val) : ℂ) *
        v (k + (Multiplicative.toAdd g).1) := by rfl

private lemma norm_clockShiftOp_apply (g : FiniteWeylPhase) (v : EuclideanSpace ℂ (ZMod 3)) :
    ‖clockShiftOp g v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.addRight (Multiplicative.toAdd g).1) (fun k ↦ ‖v k‖ ^ 2))
  have hunit : ‖(cubeRootUnity ^ ((Multiplicative.toAdd g).2.val * k.val) : ℂ)‖ = 1 := by
    rw [← Circle.coe_pow]; exact Circle.norm_coe _
  rw [clockShiftOp_apply, norm_mul, hunit, one_mul]; rfl

/-- `clockShiftOp` is a normalized unitary projective representation of `FiniteWeylPhase` on
`EuclideanSpace ℂ (ZMod 3)` with multiplier `clockShiftMultiplier`. -/
theorem isUnitaryProjectiveRep_clockShift :
    IsUnitaryProjectiveRep clockShiftOp clockShiftMultiplier := by
  refine isUnitaryProjectiveRep_of_norm_map norm_clockShiftOp_apply (by ext v k; simp) ?_
  intro g₁ g₂; ext v k
  simp only [mul_apply_eq_comp, clockShiftOp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
    clockShiftMultiplier_apply, toAdd_mul, Prod.fst_add, Prod.snd_add, cubeRootUnity_pow_val_mul,
    ← Circle.coe_pow]
  have hexp : (Multiplicative.toAdd g₁).2 * k +
      (Multiplicative.toAdd g₂).2 * (k + (Multiplicative.toAdd g₁).1) =
      (Multiplicative.toAdd g₁).1 * (Multiplicative.toAdd g₂).2 +
        ((Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2) * k := by ring
  rw [← mul_assoc, ← Circle.coe_mul, ← cubeRootUnity_pow_val_add, hexp,
    cubeRootUnity_pow_val_add, Circle.coe_mul, mul_assoc, add_assoc]

/-- `clockShiftOp` is a strongly continuous unitary projective representation of `FiniteWeylPhase`
on `EuclideanSpace ℂ (ZMod 3)` with multiplier `clockShiftMultiplier`. -/
theorem isContUnitaryProjectiveRep_clockShift :
    IsContUnitaryProjectiveRep clockShiftOp clockShiftMultiplier where
  __ := isUnitaryProjectiveRep_clockShift
  continuous_apply _ := continuous_of_discreteTopology

/-- `clockShiftMultiplier` is even under group inversion on `FiniteWeylPhase`. -/
theorem isEvenMultiplier_clockShiftMultiplier : IsEvenMultiplier clockShiftMultiplier := by
  rw [isEvenMultiplier_iff]; intro g₁ g₂
  simp only [clockShiftMultiplier_apply, toAdd_inv, Prod.fst_neg, Prod.snd_neg,
    cubeRootUnity_pow_val_mul, neg_mul_neg]

/-- Explicit symplectic bicharacter formula for `clockShiftMultiplier`:
$\sigma((a_1, b_1), (a_2, b_2)) = \omega^{a_1 b_2 - a_2 b_1}$. -/
theorem symplecticBicharacter_clockShiftMultiplier (g₁ g₂ : FiniteWeylPhase) :
    symplecticBicharacter clockShiftMultiplier g₁ g₂ =
      cubeRootUnity ^ ((Multiplicative.toAdd g₁).1 * (Multiplicative.toAdd g₂).2 -
        (Multiplicative.toAdd g₂).1 * (Multiplicative.toAdd g₁).2).val := by
  rw [symplecticBicharacter_apply, clockShiftMultiplier_apply, clockShiftMultiplier_apply,
    cubeRootUnity_pow_val_mul, cubeRootUnity_pow_val_mul, div_eq_mul_inv,
    ← cubeRootUnity_pow_val_neg, ← cubeRootUnity_pow_val_add, sub_eq_add_neg]

/-- `clockShiftMultiplier` is a Heisenberg multiplier on `FiniteWeylPhase`. -/
theorem isHeisenbergMultiplier_clockShift :
    isContUnitaryProjectiveRep_clockShift.IsHeisenbergMultiplier := by
  rw [IsContUnitaryProjectiveRep.isHeisenbergMultiplier_iff]
  let Φ := isContUnitaryProjectiveRep_clockShift.symplecticHom
  have hinj : Function.Injective Φ := by
    change Function.Injective Φ.toMonoidHom
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro g hg
    have hg1 : Φ g = 1 := hg
    have ha : (Multiplicative.toAdd g).1 = 0 := by
      have heval := DFunLike.congr_fun hg1 (Multiplicative.ofAdd (0, 1))
      simp only [Φ, IsContUnitaryProjectiveRep.symplecticHom_apply_apply,
        symplecticBicharacter_clockShiftMultiplier, toAdd_ofAdd, mul_one, zero_mul, sub_zero,
        PontryaginDual.one_apply] at heval
      exact (cubeRootUnity_pow_val_eq_one_iff _).mp heval
    have hb : (Multiplicative.toAdd g).2 = 0 := by
      have heval := DFunLike.congr_fun hg1 (Multiplicative.ofAdd (1, 0))
      simp only [Φ, IsContUnitaryProjectiveRep.symplecticHom_apply_apply,
        symplecticBicharacter_clockShiftMultiplier, toAdd_ofAdd, mul_zero, one_mul, zero_sub,
        PontryaginDual.one_apply] at heval
      exact neg_eq_zero.mp ((cubeRootUnity_pow_val_eq_one_iff _).mp heval)
    exact Multiplicative.toAdd.injective (Prod.ext ha hb)
  have hsurj : Function.Surjective Φ := fun χ ↦ by
    have h01 : χ (Multiplicative.ofAdd (0, 1)) ^ 3 = 1 := by
      rw [← map_pow, show Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)) ^ 3 = 1 by
        rw [← ofAdd_nsmul]; decide, map_one]
    have h10 : (χ (Multiplicative.ofAdd (1, 0)))⁻¹ ^ 3 = 1 := by
      rw [inv_pow, ← map_pow, show Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)) ^ 3 = 1 by
        rw [← ofAdd_nsmul]; decide, map_one, inv_one]
    obtain ⟨a₁, ha₁⟩ := exists_zmod_three_of_pow_three_eq_one h01
    obtain ⟨b₁, hb₁⟩ := exists_zmod_three_of_pow_three_eq_one h10
    refine ⟨Multiplicative.ofAdd (a₁, b₁), PontryaginDual.ext fun g₂ ↦ ?_⟩
    set a₂ : ZMod 3 := (Multiplicative.toAdd g₂).1
    set b₂ : ZMod 3 := (Multiplicative.toAdd g₂).2
    have hg₂ : g₂ = Multiplicative.ofAdd (1, 0) ^ a₂.val *
        Multiplicative.ofAdd (0, 1) ^ b₂.val :=
      Multiplicative.toAdd.injective (by
        rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]; ext <;> simp [a₂, b₂])
    have hχ10 : χ (Multiplicative.ofAdd (1, 0)) = cubeRootUnity ^ (-b₁).val := by
      rw [cubeRootUnity_pow_val_neg, ← hb₁, inv_inv]
    calc
      Φ (Multiplicative.ofAdd (a₁, b₁)) g₂
          = cubeRootUnity ^ (a₁ * b₂ - a₂ * b₁).val := by
            rw [IsContUnitaryProjectiveRep.symplecticHom_apply_apply,
              symplecticBicharacter_clockShiftMultiplier, toAdd_ofAdd]
      _ = (cubeRootUnity ^ (-b₁).val) ^ a₂.val * (cubeRootUnity ^ a₁.val) ^ b₂.val := by
            rw [← pow_mul, ← pow_mul, cubeRootUnity_pow_val_mul, cubeRootUnity_pow_val_mul,
              ← cubeRootUnity_pow_val_add]
            congr 2; ring
      _ = χ g₂ := by conv_rhs => rw [hg₂, map_mul, map_pow, map_pow, hχ10, ha₁]
  exact ({ Equiv.ofBijective Φ ⟨hinj, hsurj⟩ with
    continuous_toFun := map_continuous Φ
    continuous_invFun := continuous_of_discreteTopology } :
      FiniteWeylPhase ≃ₜ PontryaginDual FiniteWeylPhase).isHomeomorph

/-- `clockShiftOp` is topologically irreducible on $\mathbb{C}^3$. -/
theorem isTopIrreducible_clockShift : IsTopIrreducible clockShiftOp := by
  rw [isTopIrreducible_iff]
  refine ⟨inferInstance, fun K _ hinv ↦ ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
    obtain ⟨v, hvK, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have ⟨k₀, hvk₀⟩ : ∃ k₀ : ZMod 3, v k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hvne (PiLp.ext hall)
    let w : EuclideanSpace ℂ (ZMod 3) :=
      (v k₀)⁻¹ • clockShiftOp (Multiplicative.ofAdd (k₀, 0)) v
    have hwK : w ∈ K := K.smul_mem (v k₀)⁻¹ (hinv (Multiplicative.ofAdd (k₀, 0)) v hvK)
    have hw0 : w 0 = 1 := by simp [w, clockShiftOp_apply, inv_mul_cancel₀ hvk₀]
    let e₀ : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)
    have he₀_eq : (3⁻¹ : ℂ) • (w + clockShiftOp (Multiplicative.ofAdd (0, 1)) w +
        clockShiftOp (Multiplicative.ofAdd (0, 2)) w) = e₀ := by
      ext k
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, clockShiftOp_apply, toAdd_ofAdd,
        add_zero, e₀, PiLp.single_apply]
      fin_cases k
      · change (3⁻¹ : ℂ) * (w 0 + ↑(cubeRootUnity ^ (1 * 0)) * w 0 +
          ↑(cubeRootUnity ^ (2 * 0)) * w 0) = if (0 : ZMod 3) = 0 then 1 else 0
        rw [hw0]; norm_num
      · change (3⁻¹ : ℂ) * (w 1 + ↑(cubeRootUnity ^ ((1 : ZMod 3).val * (1 : ZMod 3).val)) * w 1 +
          ↑(cubeRootUnity ^ ((2 : ZMod 3).val * (1 : ZMod 3).val)) * w 1) =
          if (1 : ZMod 3) = 0 then 1 else 0
        rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl,
          mul_one, mul_one, pow_one, Circle.coe_pow,
          ite_eq_right_iff.mpr fun h ↦ ((by decide : (1 : ZMod 3) ≠ 0) h).elim]
        linear_combination (3⁻¹ : ℂ) * w 1 * one_add_cubeRootUnity_add_sq
      · change (3⁻¹ : ℂ) * (w 2 + ↑(cubeRootUnity ^ ((1 : ZMod 3).val * (2 : ZMod 3).val)) * w 2 +
          ↑(cubeRootUnity ^ ((2 : ZMod 3).val * (2 : ZMod 3).val)) * w 2) =
          if (2 : ZMod 3) = 0 then 1 else 0
        have hp4 : cubeRootUnity ^ (2 * 2) = cubeRootUnity := by
          rw [← cubeRootUnity_pow_mod_three (2 * 2), show 2 * 2 % 3 = 1 by decide, pow_one]
        rw [show (1 : ZMod 3).val = 1 from rfl, show (2 : ZMod 3).val = 2 from rfl,
          one_mul, hp4, Circle.coe_pow,
          ite_eq_right_iff.mpr fun h ↦ ((by decide : (2 : ZMod 3) ≠ 0) h).elim]
        linear_combination (3⁻¹ : ℂ) * w 2 * one_add_cubeRootUnity_add_sq
    have he₀_mem : e₀ ∈ K := he₀_eq ▸ K.smul_mem (3⁻¹ : ℂ)
      (K.add_mem (K.add_mem hwK (hinv _ w hwK)) (hinv _ w hwK))
    have hbasis_mem : ∀ j : ZMod 3, EuclideanSpace.single j (1 : ℂ) ∈ K := fun j ↦ by
      have hj : clockShiftOp (Multiplicative.ofAdd (-j, 0)) e₀ =
          EuclideanSpace.single j (1 : ℂ) := by
        ext k; simp only [clockShiftOp_apply, toAdd_ofAdd, ZMod.val_zero, zero_mul, pow_zero,
          one_mul, e₀, PiLp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, show k + -j ≠ 0 from
            fun h ↦ hkj (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h))]
      exact hj ▸ hinv (Multiplicative.ofAdd (-j, 0)) e₀ he₀_mem
    exact (show (∑ j : ZMod 3, x j • EuclideanSpace.single j (1 : ℂ)) = x by
      ext k; simp [Pi.single_apply]) ▸ K.sum_mem fun j _ ↦ K.smul_mem (x j) (hbasis_mem j)

/-- `clockShiftOp` is integrable with respect to counting Haar measure on `FiniteWeylPhase`. -/
theorem isIntegrableProjRep_clockShift :
    IsIntegrableProjRep clockShiftOp (Measure.count : Measure FiniteWeylPhase) := by
  rw [isIntegrableProjRep_iff]
  refine ⟨EuclideanSpace.single (0 : ZMod 3) (1 : ℂ), fun h0 ↦ ?_, Integrable.of_finite⟩
  have h1 : (EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)) 0 = 0 := by rw [h0]; rfl
  simp at h1

/-- `clockShiftOp` is square-integrable with respect to counting Haar measure on
`FiniteWeylPhase`. -/
theorem isSquareIntegrableProjRep_clockShift :
    IsSquareIntegrableProjRep clockShiftOp (Measure.count : Measure FiniteWeylPhase) :=
  isIntegrableProjRep_clockShift.isSquareIntegrableProjRep isContUnitaryProjectiveRep_clockShift

/-! ### Reducible Direct-Sum Weyl Model and Sharpness of Topological Irreducibility -/

/-- The $6$-dimensional reducible complex Hilbert space
$H_{\mathrm{red}} = \mathbb{C}^3 \oplus_2 \mathbb{C}^3$, realized as
`WithLp 2 (EuclideanSpace ℂ (ZMod 3) × EuclideanSpace ℂ (ZMod 3))`. -/
abbrev ReducibleClockShiftHilbert : Type :=
  WithLp 2 (EuclideanSpace ℂ (ZMod 3) × EuclideanSpace ℂ (ZMod 3))

/-- Diagonal direct-sum Weyl action $U_g(u, v) = (W_g u, W_g v)$ on
`ReducibleClockShiftHilbert`. -/
def reducibleClockShiftOp (g : FiniteWeylPhase) :
    ReducibleClockShiftHilbert →L[ℂ] ReducibleClockShiftHilbert :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ
    (EuclideanSpace ℂ (ZMod 3)) (EuclideanSpace ℂ (ZMod 3))
  (e.symm : (EuclideanSpace ℂ (ZMod 3) × EuclideanSpace ℂ (ZMod 3)) →L[ℂ]
    ReducibleClockShiftHilbert).comp
    (((clockShiftOp g).prodMap (clockShiftOp g)).comp
      (e : ReducibleClockShiftHilbert →L[ℂ]
        EuclideanSpace ℂ (ZMod 3) × EuclideanSpace ℂ (ZMod 3)))

/-- First component of `reducibleClockShiftOp g x`. -/
@[simp, grind =]
theorem reducibleClockShiftOp_fst (g : FiniteWeylPhase) (x : ReducibleClockShiftHilbert) :
    (reducibleClockShiftOp g x).fst = clockShiftOp g x.fst := by rfl

/-- Second component of `reducibleClockShiftOp g x`. -/
@[simp, grind =]
theorem reducibleClockShiftOp_snd (g : FiniteWeylPhase) (x : ReducibleClockShiftHilbert) :
    (reducibleClockShiftOp g x).snd = clockShiftOp g x.snd := by rfl

/-- Evaluation of `reducibleClockShiftOp` on `WithLp.toLp 2 (u, v)`. -/
@[simp, grind =]
theorem reducibleClockShiftOp_toLp (g : FiniteWeylPhase) (u v : EuclideanSpace ℂ (ZMod 3)) :
    reducibleClockShiftOp g (WithLp.toLp 2 (u, v)) =
      WithLp.toLp 2 (clockShiftOp g u, clockShiftOp g v) := by rfl

/-- `reducibleClockShiftOp` is a normalized unitary projective representation of `FiniteWeylPhase`
on `ReducibleClockShiftHilbert` with multiplier `clockShiftMultiplier`. -/
theorem isUnitaryProjectiveRep_reducibleClockShift :
    IsUnitaryProjectiveRep reducibleClockShiftOp clockShiftMultiplier := by
  refine isUnitaryProjectiveRep_of_norm_map (fun g x ↦ (sq_eq_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mp (by rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      reducibleClockShiftOp_fst, reducibleClockShiftOp_snd, norm_clockShiftOp_apply,
      norm_clockShiftOp_apply])) ?_ ?_
  · refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [isUnitaryProjectiveRep_clockShift.map_one_apply]
  · intro g₁ g₂
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simpa using isUnitaryProjectiveRep_clockShift.map_mul_apply g₁ g₂ _

/-- `reducibleClockShiftOp` is a strongly continuous unitary projective representation of
`FiniteWeylPhase` on `ReducibleClockShiftHilbert` with multiplier `clockShiftMultiplier`. -/
theorem isContUnitaryProjectiveRep_reducibleClockShift :
    IsContUnitaryProjectiveRep reducibleClockShiftOp clockShiftMultiplier where
  __ := isUnitaryProjectiveRep_reducibleClockShift
  continuous_apply _ := continuous_of_discreteTopology

/-- `clockShiftMultiplier` remains a Heisenberg multiplier for `reducibleClockShiftOp`. -/
theorem isHeisenbergMultiplier_reducibleClockShift :
    isContUnitaryProjectiveRep_reducibleClockShift.IsHeisenbergMultiplier := by
  rw [IsContUnitaryProjectiveRep.isHeisenbergMultiplier_iff]
  rw [show (isContUnitaryProjectiveRep_reducibleClockShift.symplecticHom :
      FiniteWeylPhase → PontryaginDual FiniteWeylPhase) =
      isContUnitaryProjectiveRep_clockShift.symplecticHom from
    funext fun _ ↦ PontryaginDual.ext fun _ ↦ by simp]
  exact isContUnitaryProjectiveRep_clockShift.isHeisenbergMultiplier_iff.mp
    isHeisenbergMultiplier_clockShift

/-- `reducibleClockShiftOp` is integrable with respect to counting Haar measure on
`FiniteWeylPhase`. -/
theorem isIntegrableProjRep_reducibleClockShift :
    IsIntegrableProjRep reducibleClockShiftOp (Measure.count : Measure FiniteWeylPhase) := by
  rw [isIntegrableProjRep_iff]
  refine ⟨WithLp.toLp 2 (EuclideanSpace.single (0 : ZMod 3) (1 : ℂ), 0), fun h0 ↦ ?_,
    Integrable.of_finite⟩
  have h1 : (EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)) 0 = 0 :=
    congrFun (congrArg (fun x : ReducibleClockShiftHilbert ↦ x.fst.ofLp) h0) 0
  simp at h1

/-- `reducibleClockShiftOp` is square-integrable with respect to counting Haar measure on
`FiniteWeylPhase`. -/
theorem isSquareIntegrableProjRep_reducibleClockShift :
    IsSquareIntegrableProjRep reducibleClockShiftOp (Measure.count : Measure FiniteWeylPhase) :=
  isIntegrableProjRep_reducibleClockShift.isSquareIntegrableProjRep
    isContUnitaryProjectiveRep_reducibleClockShift

/-- `reducibleClockShiftOp` is **not** topologically irreducible on
`ReducibleClockShiftHilbert`, since $\mathbb{C}^3 \oplus \{0\}$ is a proper nonzero closed
invariant subspace. -/
theorem not_isTopIrreducible_reducibleClockShift : ¬ IsTopIrreducible reducibleClockShiftOp := by
  rw [isTopIrreducible_iff]; rintro ⟨-, hirr⟩
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ
    (EuclideanSpace ℂ (ZMod 3)) (EuclideanSpace ℂ (ZMod 3))
  let sndCLM : ReducibleClockShiftHilbert →L[ℂ] EuclideanSpace ℂ (ZMod 3) :=
    (ContinuousLinearMap.snd ℂ (EuclideanSpace ℂ (ZMod 3)) (EuclideanSpace ℂ (ZMod 3))).comp
      (e : ReducibleClockShiftHilbert →L[ℂ]
        EuclideanSpace ℂ (ZMod 3) × EuclideanSpace ℂ (ZMod 3))
  let K : Submodule ℂ ReducibleClockShiftHilbert := LinearMap.ker sndCLM.toLinearMap
  have hK_inv : ∀ g : FiniteWeylPhase, ∀ x ∈ K, reducibleClockShiftOp g x ∈ K := fun g x hx ↦ by
    change (reducibleClockShiftOp g x).snd = 0
    rw [reducibleClockShiftOp_snd, show x.snd = 0 from hx, map_zero]
  let e₀ : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h1 : e₀ 0 = 0 := by rw [h0]; rfl
    simp [e₀] at h1
  rcases hirr K (isClosed_singleton.preimage sndCLM.continuous) hK_inv with hbot | htop
  · have hmem : WithLp.toLp 2 (e₀, 0) ∈ K := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact he₀ (congrArg (fun x : ReducibleClockShiftHilbert ↦ x.fst) hmem)
  · exact he₀ (htop ▸ Submodule.mem_top : WithLp.toLp 2 (0, e₀) ∈ K)

/-- Unit vector $(e_0, 0) \in H_{\mathrm{red}}$ in the first summand. -/
def reducibleOffDiagLeftVec : ReducibleClockShiftHilbert :=
  WithLp.toLp 2 (EuclideanSpace.single (0 : ZMod 3) (1 : ℂ), 0)

/-- Unit vector $(0, e_0) \in H_{\mathrm{red}}$ in the second summand. -/
def reducibleOffDiagRightVec : ReducibleClockShiftHilbert :=
  WithLp.toLp 2 (0, EuclideanSpace.single (0 : ZMod 3) (1 : ℂ))

private lemma norm_single_zero_zmod3 : ‖EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ZMod 3)).1 0

/-- `reducibleOffDiagLeftVec` has norm $1$. -/
@[simp]
theorem norm_reducibleOffDiagLeftVec : ‖reducibleOffDiagLeftVec‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)‖ ^ 2 +
    ‖(0 : EuclideanSpace ℂ (ZMod 3))‖ ^ 2 = 1 ^ 2
  rw [norm_single_zero_zmod3, norm_zero]; norm_num

/-- `reducibleOffDiagRightVec` has norm $1$. -/
@[simp]
theorem norm_reducibleOffDiagRightVec : ‖reducibleOffDiagRightVec‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : EuclideanSpace ℂ (ZMod 3))‖ ^ 2 +
    ‖EuclideanSpace.single (0 : ZMod 3) (1 : ℂ)‖ ^ 2 = 1 ^ 2
  rw [norm_single_zero_zmod3, norm_zero]; norm_num

/-- Off-diagonal rank-one bounded operator
$T_0 = |(e_0, 0)\rangle\langle(0, e_0)|$ on `ReducibleClockShiftHilbert`. -/
def reducibleOffDiagCLM : ReducibleClockShiftHilbert →L[ℂ] ReducibleClockShiftHilbert :=
  rankOne ℂ reducibleOffDiagLeftVec reducibleOffDiagRightVec

/-- Definitional unfolding of `reducibleOffDiagCLM`. -/
theorem reducibleOffDiagCLM_def :
    reducibleOffDiagCLM = rankOne ℂ reducibleOffDiagLeftVec reducibleOffDiagRightVec := by rfl

/-- Pointwise evaluation of `reducibleOffDiagCLM`. -/
@[simp, grind =]
theorem reducibleOffDiagCLM_apply (x : ReducibleClockShiftHilbert) :
    reducibleOffDiagCLM x = ⟪reducibleOffDiagRightVec, x⟫_ℂ • reducibleOffDiagLeftVec := by
  rw [reducibleOffDiagCLM_def, rankOne_apply]

/-- `reducibleOffDiagCLM` maps $(0, e_0)$ to $(e_0, 0)$. -/
theorem reducibleOffDiagCLM_apply_rightVec :
    reducibleOffDiagCLM reducibleOffDiagRightVec = reducibleOffDiagLeftVec := by
  rw [reducibleOffDiagCLM_apply, inner_self_eq_norm_sq_to_K, norm_reducibleOffDiagRightVec]; simp

/-- `reducibleOffDiagCLM` annihilates every vector $(u, 0)$ in the first summand. -/
theorem reducibleOffDiagCLM_apply_inl (u : EuclideanSpace ℂ (ZMod 3)) :
    reducibleOffDiagCLM (WithLp.toLp 2 (u, 0)) = 0 := by
  rw [reducibleOffDiagCLM_apply, WithLp.prod_inner_apply]
  change (⟪(0 : EuclideanSpace ℂ (ZMod 3)), u⟫_ℂ +
    ⟪EuclideanSpace.single (0 : ZMod 3) (1 : ℂ), (0 : EuclideanSpace ℂ (ZMod 3))⟫_ℂ) •
    reducibleOffDiagLeftVec = 0
  simp

/-- Off-diagonal rank-one operator $T_0$ bundled in `SchattenEnd ℂ ReducibleClockShiftHilbert 1`. -/
def reducibleOffDiagS1 : SchattenEnd ℂ ReducibleClockShiftHilbert 1 le_rfl :=
  SchattenSpace.rankOne 1 le_rfl reducibleOffDiagRightVec reducibleOffDiagLeftVec

/-- Definitional unfolding of `reducibleOffDiagS1`. -/
theorem reducibleOffDiagS1_def :
    reducibleOffDiagS1 =
      SchattenSpace.rankOne 1 le_rfl reducibleOffDiagRightVec reducibleOffDiagLeftVec := by rfl

/-- Underlying continuous linear map of `reducibleOffDiagS1` is `reducibleOffDiagCLM`. -/
@[simp, grind =]
theorem toContinuousLinearMap_reducibleOffDiagS1 :
    reducibleOffDiagS1.toContinuousLinearMap = reducibleOffDiagCLM := by
  rw [reducibleOffDiagS1_def, SchattenSpace.toContinuousLinearMap_rankOne,
    reducibleOffDiagCLM_def, rankOne_def]

/-- Off-diagonal rank-one operator $T_0$ bundled in `SchattenEnd ℂ ReducibleClockShiftHilbert 2`. -/
def reducibleOffDiagS2 : SchattenEnd ℂ ReducibleClockShiftHilbert 2 one_le_two :=
  SchattenSpace.rankOne 2 one_le_two reducibleOffDiagRightVec reducibleOffDiagLeftVec

/-- Definitional unfolding of `reducibleOffDiagS2`. -/
theorem reducibleOffDiagS2_def :
    reducibleOffDiagS2 =
      SchattenSpace.rankOne 2 one_le_two reducibleOffDiagRightVec reducibleOffDiagLeftVec := by rfl

/-- Underlying continuous linear map of `reducibleOffDiagS2` is `reducibleOffDiagCLM`. -/
@[simp, grind =]
theorem toContinuousLinearMap_reducibleOffDiagS2 :
    reducibleOffDiagS2.toContinuousLinearMap = reducibleOffDiagCLM := by
  rw [reducibleOffDiagS2_def, SchattenSpace.toContinuousLinearMap_rankOne,
    reducibleOffDiagCLM_def, rankOne_def]

/-- Operator norm $\|T_0\|_{\mathrm{op}} = 1$. -/
@[simp]
theorem norm_reducibleOffDiagCLM : ‖reducibleOffDiagCLM‖ = 1 := by
  rw [reducibleOffDiagCLM_def, norm_rankOne, norm_reducibleOffDiagLeftVec,
    norm_reducibleOffDiagRightVec, mul_one]

/-- The off-diagonal rank-one operator $T_0$ is nonzero. -/
theorem reducibleOffDiagCLM_ne_zero : reducibleOffDiagCLM ≠ 0 := fun h0 ↦ by
  have h1 := norm_reducibleOffDiagCLM; rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Trace-class Schatten $1$-norm $\|T_0\|_{S_1(H_{\mathrm{red}})} = 1$. -/
@[simp]
theorem norm_reducibleOffDiagS1 : ‖reducibleOffDiagS1‖ = 1 := by
  rw [reducibleOffDiagS1_def, SchattenSpace.norm_rankOne, norm_reducibleOffDiagRightVec,
    norm_reducibleOffDiagLeftVec, mul_one]

/-- Hilbert–Schmidt Schatten $2$-norm $\|T_0\|_{S_2(H_{\mathrm{red}})} = 1$. -/
@[simp]
theorem norm_reducibleOffDiagS2 : ‖reducibleOffDiagS2‖ = 1 := by
  rw [reducibleOffDiagS2_def, SchattenSpace.norm_rankOne, norm_reducibleOffDiagRightVec,
    norm_reducibleOffDiagLeftVec, mul_one]

/-- **Identical vanishing of the quantum Fourier transform without topological irreducibility**:
for every dual character $\xi \in \widehat{G}$, $\mathrm{tr}(T_0 U_\xi^*) = 0$. -/
@[simp]
theorem operatorTrace_reducibleOffDiagCLM_comp_star_dualOp
    (ξ : PontryaginDual FiniteWeylPhase) :
    (reducibleOffDiagCLM.comp
      (star (isHeisenbergMultiplier_reducibleClockShift.dualOp ξ))).operatorTrace = 0 := by
  let Uξ := isHeisenbergMultiplier_reducibleClockShift.dualOp ξ
  have hcomp : reducibleOffDiagCLM.comp (star Uξ) =
      rankOne ℂ reducibleOffDiagLeftVec (Uξ reducibleOffDiagRightVec) := by
    ext x; simp only [ContinuousLinearMap.comp_apply, reducibleOffDiagCLM_apply, rankOne_apply]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne]; dsimp only [Uξ]
  rw [IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualOp_def, WithLp.prod_inner_apply]
  change ⟪(reducibleClockShiftOp
        (isHeisenbergMultiplier_reducibleClockShift.symplecticEquiv.symm ξ)
        reducibleOffDiagRightVec).fst, reducibleOffDiagLeftVec.fst⟫_ℂ +
    ⟪(reducibleClockShiftOp
        (isHeisenbergMultiplier_reducibleClockShift.symplecticEquiv.symm ξ)
        reducibleOffDiagRightVec).snd, reducibleOffDiagLeftVec.snd⟫_ℂ = 0
  rw [reducibleClockShiftOp_fst, reducibleClockShiftOp_snd]
  have hr_fst : reducibleOffDiagRightVec.fst = 0 := rfl
  have hl_snd : reducibleOffDiagLeftVec.snd = 0 := rfl
  rw [hr_fst, hl_snd, map_zero, inner_zero_left, inner_zero_right, add_zero]

/-- For any measurable space structure and measure $\nu$ on $\widehat{G}$, the $L^2(\widehat{G},
\nu)$ extended norm of $\xi \mapsto \mathrm{tr}(T_0 U_\xi^*)$ vanishes identically, failing
Plancherel isometry against $\|T_0\|_{S_2(H_{\mathrm{red}})} = 1$. -/
theorem eLpNorm_operatorTrace_reducibleOffDiagCLM_dualOp
    {mDual : MeasurableSpace (PontryaginDual FiniteWeylPhase)}
    (ν : @Measure (PontryaginDual FiniteWeylPhase) mDual) :
    @eLpNorm (PontryaginDual FiniteWeylPhase) ℂ _ _ mDual (fun ξ ↦ (reducibleOffDiagCLM.comp
      (star (isHeisenbergMultiplier_reducibleClockShift.dualOp ξ))).operatorTrace) 2 ν = 0 := by
  let _ := mDual; simp

/-- For any measurable space structure and measure $\nu$ on $\widehat{G}$ and vector
$\eta \in H_{\mathrm{red}}$, the inverse operator integral
$\int_{\widehat{G}} \mathrm{tr}(T_0 U_\xi^*) U_\xi \eta\,d\nu(\xi)$ vanishes, so strong operator
reconstruction fails on $T_0 \ne 0$. -/
theorem integral_operatorTrace_reducibleOffDiagCLM_dualOp
    {mDual : MeasurableSpace (PontryaginDual FiniteWeylPhase)}
    (ν : @Measure (PontryaginDual FiniteWeylPhase) mDual) (eta : ReducibleClockShiftHilbert) :
    (∫ ξ : PontryaginDual FiniteWeylPhase,
      ((reducibleOffDiagCLM.comp
        (star (isHeisenbergMultiplier_reducibleClockShift.dualOp ξ))).operatorTrace) •
        (isHeisenbergMultiplier_reducibleClockShift.dualOp ξ eta) ∂ν) = 0 := by
  let _ := mDual; simp

end QuantumHarmonic
