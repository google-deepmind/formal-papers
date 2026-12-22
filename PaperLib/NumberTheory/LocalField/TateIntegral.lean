module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.RingTheory.LaurentSeries.LocalField

import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationRing.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.NoetherianQuotient
import TauCeti.RingTheory.Valuation.ValuationRing.Overring

/-!
# Haar Measure Normalization, Modular Scaling, and Tate's Local Zeta Integral

On a nonarchimedean local field $K$ with its Borel $\sigma$-algebra, normalizing on
$\mathcal{O}_K \subseteq K$ and $\mathcal{O}_K^\times \subseteq K^\times$ fixes unique regular Haar
measures $\mu_K$ (`TauCeti.localAddHaar`) and $\mu_K^\times$ (`TauCeti.localMulHaar`).
Multiplication by $u \in K^\times$ scales additive Haar measures by $\lvert u \rvert_K$
($q = \lvert \kappa_K \rvert$), yielding exact volumes for valuation balls, spheres, ideal powers,
and shells in $K^\times$, plus the $(1 - q^{-1})$ measure comparison on $\mathcal{O}_K^\times$.
Summing over shells gives Tate's $\mathrm{Re}(s) > 0$ convergence criterion and closed-form
evaluations of the multiplicative zeta and additive Igusa--Tate integrals via
$\zeta_K(s) = (1 - q^{-s})^{-1}$ (`TauCeti.localEulerFactor`), instantiated on $\mathbb{Q}_p$ and
$(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$.

## Main declarations

* `TauCeti.localAddHaar`, `TauCeti.localMulHaar`, `TauCeti.localEulerFactor`: normalized regular
  Haar measures on $K$ and $K^\times$ and unramified local Euler factor $(1 - q^{-s})^{-1}$.
* `TauCeti.distribHaarChar_eq_normalizedAbsoluteValue`, `TauCeti.addHaar_smul_units`,
  `TauCeti.addHaar_smul_of_isNonarchimedeanLocalField`: modular scaling law on $K$.
* `TauCeti.valuationBall`, `TauCeti.valuationSphere`, `TauCeti.localAddHaar_valuationBall`,
  `TauCeti.localAddHaar_valuationSphere`, `TauCeti.localMulHaar_setOf_toAdd_eq`,
  `TauCeti.localAddHaar_image_eq_mul_localMulHaar`: ball/sphere/shell volumes and $(1 - q^{-1})$
  comparison on $\mathcal{O}_K^\times$.
* `TauCeti.integralUnitsLocus`, `TauCeti.integrableOn_cpow_normalizedAbsoluteValue_iff`,
  `TauCeti.setIntegral_cpow_normalizedAbsoluteValue`,
  `TauCeti.integrableOn_cpow_sub_one_normalizedAbsoluteValue`,
  `TauCeti.setIntegral_cpow_sub_one_normalizedAbsoluteValue`: Tate's local zeta and Igusa--Tate
  integrals, with $\mathbb{Q}_p$ and $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$ evaluations.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal LaurentSeries NNRat NNReal Pointwise WithZero

namespace TauCeti

/-! ### Normalized Additive and Multiplicative Haar Measures and Local Euler Factor -/

section NormalizedHaarAndEulerFactor
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The valuation ring $\mathcal{O}_K \subseteq K$, bundled in `PositiveCompacts K`. -/
@[expose] noncomputable def integerPositiveCompacts : TopologicalSpace.PositiveCompacts K :=
  ⟨⟨(𝒪[K] : Set K), IsNonarchimedeanLocalField.isCompact_closedBall K 1⟩, by
    rw [Valuation.isOpen_integer.interior_eq]; exact ⟨0, zero_mem _⟩⟩

/-- Defining formula for `integerPositiveCompacts`. -/
theorem integerPositiveCompacts_def : integerPositiveCompacts K =
    ⟨⟨(𝒪[K] : Set K), IsNonarchimedeanLocalField.isCompact_closedBall K 1⟩, by
      rw [Valuation.isOpen_integer.interior_eq]; exact ⟨0, zero_mem _⟩⟩ := rfl

/-- The underlying set of `integerPositiveCompacts K` is the valuation ring $\mathcal{O}_K$. -/
@[simp, grind =]
theorem coe_integerPositiveCompacts : (integerPositiveCompacts K : Set K) = (𝒪[K] : Set K) := rfl

/-- The multiplicative group $K^\times$ of a nonarchimedean local field is second countable. -/
instance instSecondCountableTopologyUnits : SecondCountableTopology Kˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- The unit group $U_K^{(0)} \subseteq K^\times$, bundled in `PositiveCompacts Kˣ`. -/
@[expose]
noncomputable def unitFiltrationZeroPositiveCompacts : TopologicalSpace.PositiveCompacts Kˣ :=
  ⟨⟨(unitFiltration K 0 : Set Kˣ), isCompact_unitFiltration 0⟩, by
    rw [(isOpen_unitFiltration 0).interior_eq]; exact ⟨1, one_mem _⟩⟩

/-- Defining formula for `unitFiltrationZeroPositiveCompacts`. -/
theorem unitFiltrationZeroPositiveCompacts_def : unitFiltrationZeroPositiveCompacts K =
    ⟨⟨(unitFiltration K 0 : Set Kˣ), isCompact_unitFiltration 0⟩, by
      rw [(isOpen_unitFiltration 0).interior_eq]; exact ⟨1, one_mem _⟩⟩ := rfl

/-- The underlying set of `unitFiltrationZeroPositiveCompacts K` is `unitFiltration K 0`. -/
@[simp, grind =] theorem coe_unitFiltrationZeroPositiveCompacts :
    (unitFiltrationZeroPositiveCompacts K : Set Kˣ) = (unitFiltration K 0 : Set Kˣ) := rfl

section AdditiveHaar
variable [MeasurableSpace K] [BorelSpace K]

/-- The canonical regular additive Haar measure $\mu_K$ on $K$ with $\mu_K(\mathcal{O}_K) = 1$. -/
@[expose] noncomputable def localAddHaar : Measure K := addHaarMeasure (integerPositiveCompacts K)

/-- Defining formula for `localAddHaar`. -/
theorem localAddHaar_def : localAddHaar K = addHaarMeasure (integerPositiveCompacts K) := rfl

/-- `localAddHaar K` is an additive Haar measure on $K$. -/
instance instIsAddHaarMeasureLocalAddHaar : IsAddHaarMeasure (localAddHaar K) :=
  isAddHaarMeasure_addHaarMeasure (integerPositiveCompacts K)

/-- `localAddHaar K` is a regular Borel measure on $K$. -/
instance instRegularLocalAddHaar : Regular (localAddHaar K) := regular_addHaarMeasure

/-- `localAddHaar K` is $\sigma$-finite on $K$. -/
instance instSigmaFiniteLocalAddHaar : SigmaFinite (localAddHaar K) := sigmaFinite_addHaarMeasure

/-- `localAddHaar K` gives mass $1$ to $\mathcal{O}_K$. -/
@[simp, grind =]
theorem localAddHaar_integer : localAddHaar K (𝒪[K] : Set K) = 1 := addHaarMeasure_self

/-- A $\sigma$-finite left-invariant measure $\mu$ on $K$ equals `localAddHaar K` iff
$\mu(\mathcal{O}_K) = 1$. -/
theorem localAddHaar_eq_iff (μ : Measure K) [SigmaFinite μ] [IsAddLeftInvariant μ] :
    localAddHaar K = μ ↔ μ (𝒪[K] : Set K) = 1 :=
  addHaarMeasure_eq_iff (integerPositiveCompacts K) μ

/-- Uniqueness of `localAddHaar K` among additive Haar measures with $\mu(\mathcal{O}_K) = 1$. -/
theorem eq_localAddHaar_of_measure_integer_eq_one (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ (𝒪[K] : Set K) = 1) : μ = localAddHaar K :=
  ((localAddHaar_eq_iff K μ).mpr hμ).symm
end AdditiveHaar

section MultiplicativeHaar
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- The canonical regular multiplicative Haar measure $\mu_K^\times$ on $K^\times$, normalized by
$\mu_K^\times(U_K^{(0)}) = 1$. -/
@[expose]
noncomputable def localMulHaar : Measure Kˣ := haarMeasure (unitFiltrationZeroPositiveCompacts K)

/-- Defining formula for `localMulHaar`. -/
theorem localMulHaar_def :
    localMulHaar K = haarMeasure (unitFiltrationZeroPositiveCompacts K) := rfl

/-- `localMulHaar K` is a multiplicative Haar measure on $K^\times$. -/
instance instIsHaarMeasureLocalMulHaar : IsHaarMeasure (localMulHaar K) :=
  isHaarMeasure_haarMeasure (unitFiltrationZeroPositiveCompacts K)

/-- `localMulHaar K` is a regular Borel measure on $K^\times$. -/
instance instRegularLocalMulHaar : Regular (localMulHaar K) := regular_haarMeasure

/-- `localMulHaar K` is $\sigma$-finite on $K^\times$. -/
instance instSigmaFiniteLocalMulHaar : SigmaFinite (localMulHaar K) := sigmaFinite_haarMeasure

/-- `localMulHaar K` gives mass $1$ to `unitFiltration K 0`. -/
theorem localMulHaar_unitFiltration_zero_raw :
    localMulHaar K (unitFiltration K 0 : Set Kˣ) = 1 := haarMeasure_self

/-- `localMulHaar K` gives mass $1$ to the valuation unit group $\mathcal{O}_K^\times$. -/
@[simp, grind =] theorem localMulHaar_unitFiltration_zero :
    localMulHaar K ((valuation K).valuationSubring.unitGroup : Set Kˣ) = 1 := by
  rw [← unitFiltration_zero]; exact haarMeasure_self

/-- A $\sigma$-finite left-invariant measure $\mu$ on $K^\times$ equals `localMulHaar K` iff
$\mu(U_K^{(0)}) = 1$. -/
theorem localMulHaar_eq_iff (μ : Measure Kˣ) [SigmaFinite μ] [IsMulLeftInvariant μ] :
    localMulHaar K = μ ↔ μ (unitFiltration K 0 : Set Kˣ) = 1 :=
  haarMeasure_eq_iff (unitFiltrationZeroPositiveCompacts K) μ

/-- Uniqueness of `localMulHaar K` among Haar measures with $\mu(U_K^{(0)}) = 1$. -/
theorem eq_localMulHaar_of_measure_unitFiltration_zero_eq_one (μ : Measure Kˣ) [μ.IsHaarMeasure]
    (hμ : μ (unitFiltration K 0 : Set Kˣ) = 1) : μ = localMulHaar K :=
  ((localMulHaar_eq_iff K μ).mpr hμ).symm
end MultiplicativeHaar

section LocalEulerFactor
/-- The unramified local Euler factor $\zeta_K(s) = (1 - q^{-s})^{-1} \in \mathbb{C}$ of $K$. -/
@[expose] noncomputable def localEulerFactor (s : ℂ) : ℂ := (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹

/-- Defining formula for `localEulerFactor`. -/
theorem localEulerFactor_def (s : ℂ) :
    localEulerFactor K s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := rfl

/-- At $s = 0$, the denominator $1 - q^{-0}$ vanishes, so the totalized inverse evaluates to $0$. -/
@[simp, grind =]
theorem localEulerFactor_zero : localEulerFactor K 0 = 0 := by simp [localEulerFactor]

private lemma log_residueCard_ne_zero : Complex.log (Nat.card 𝓀[K]) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  exact Complex.ofReal_ne_zero.mpr
    (Real.log_pos (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))).ne'

private lemma norm_residueCard_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖(Nat.card 𝓀[K] : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (neg_lt_zero.mpr hs)

/-- Zeros of $1 - q^{-s}$: $1 - q^{-s} = 0$ iff $s = -2\pi i k / \log q$ ($k \in \mathbb{Z}$). -/
theorem one_sub_residueCard_cpow_neg_eq_zero_iff (s : ℂ) :
    1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) = 0 ↔
      ∃ k : ℤ, s = -(2 * Real.pi * k : ℝ) * Complex.I / Complex.log (Nat.card 𝓀[K]) := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hlog := log_residueCard_ne_zero K
  rw [sub_eq_zero, eq_comm, Complex.cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ hlog ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [mul_div_cancel₀ _ hlog]; push_cast at hk ⊢; linear_combination -hk
  · subst hk; rw [neg_mul, neg_div, neg_neg, mul_div_cancel₀ _ hlog]; push_cast; ring

/-- The local Euler factor $\zeta_K(s)$ is nonzero whenever $\mathrm{Re}(s) > 0$. -/
theorem localEulerFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : localEulerFactor K s ≠ 0 :=
  inv_ne_zero (sub_ne_zero.mpr fun h ↦
    lt_irrefl (1 : ℝ) (by simpa [← h] using norm_residueCard_cpow_neg_lt_one K hs))

/-- Simple-pole residue at $s = 0$: $\lim_{s \to 0,\, s \ne 0} s\,\zeta_K(s) = (\log q)^{-1}$. -/
theorem tendsto_mul_localEulerFactor_nhdsNE_zero :
    Tendsto (fun s : ℂ ↦ s * localEulerFactor K s) (𝓝[≠] 0)
      (𝓝 ((Complex.log (Nat.card 𝓀[K]))⁻¹)) := by
  have hq_ne : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hlog_ne := log_residueCard_ne_zero K
  have hderiv :
      HasDerivAt (fun s : ℂ ↦ 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) (Complex.log (Nat.card 𝓀[K])) 0 := by
    simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
      (HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg (Or.inl hq_ne))
  have hslope : Tendsto (fun s : ℂ ↦ s⁻¹ * (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))) (𝓝[≠] 0)
      (𝓝 (Complex.log (Nat.card 𝓀[K]))) := by simpa [smul_eq_mul] using hderiv.tendsto_slope_zero
  refine (hslope.inv₀ hlog_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : s ≠ 0)
  rw [localEulerFactor_def, mul_inv, inv_inv, mul_comm]

/-- For $\mathrm{Re}(s) > 0$, $\sum_{n=0}^\infty (q^{-s})^n$ converges to $\zeta_K(s)$. -/
theorem hasSum_geometric_localEulerFactor {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) (localEulerFactor K s) :=
  hasSum_geometric_of_norm_lt_one (norm_residueCard_cpow_neg_lt_one K hs)

/-- For $\mathrm{Re}(s) > 0$, $\sum_{n=0}^\infty (q^{-s})^n = \zeta_K(s)$. -/
theorem tsum_geometric_localEulerFactor {s : ℂ} (hs : 0 < s.re) :
    (∑' n : ℕ, ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) = localEulerFactor K s :=
  (hasSum_geometric_localEulerFactor K hs).tsum_eq
end LocalEulerFactor
end NormalizedHaarAndEulerFactor

/-! ### Modular Scaling Law on Nonarchimedean Local Fields -/

section ModularScaling
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem addHaar_smul_irreducible_aux [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ) :
    μ ((ϖ : K) • (𝒪[K] : Set K)) = (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * μ (𝒪[K] : Set K) := by
  let _ : MeasurableSpace (Fin 1 → K) := borel (Fin 1 → K)
  have _ : BorelSpace (Fin 1 → K) := ⟨rfl⟩
  let e : K ≃L[K] (Fin 1 → K) := (ContinuousLinearEquiv.funUnique (Fin 1) K K).symm
  have he_map (S : Set (Fin 1 → K)) : μ.map e S = μ (e.symm '' S) := by
    change μ.map e.toHomeomorph S = μ (e.toHomeomorph.symm '' S)
    rw [← e.toHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
      e.toHomeomorph.toMeasurableEquiv_coe, ← e.toHomeomorph.image_symm]
  have he_box : e '' (𝒪[K] : Set K) = integerBox K (Fin 1) := by
    ext x
    simp only [mem_image, SetLike.mem_coe, mem_integerBox]
    refine ⟨?_, fun hx ↦ ⟨x 0, hx 0, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ _; exact hy
    · ext i; rw [Subsingleton.elim i 0]; rfl
  let A : Matrix (Fin 1) (Fin 1) 𝒪[K] := Matrix.diagonal fun _ ↦ ϖ
  have hscale := measure_image_mulVec_integerBox (μ.map e) hϖ (A := A) (k := 1) (by simp [A])
  rw [← he_box, he_map, he_map, pow_one, one_div] at hscale
  have himg1 : e.symm '' (e '' (𝒪[K] : Set K)) = (𝒪[K] : Set K) := by ext x; simp [e]
  have himg2 :
      e.symm '' ((A.map (algebraMap 𝒪[K] K)).mulVec '' (e '' (𝒪[K] : Set K))) =
        (ϖ : K) • (𝒪[K] : Set K) := by
    have hmul (y : K) : e.symm ((A.map (algebraMap 𝒪[K] K)).mulVec (e y)) = (ϖ : K) * y := by
      change ((Matrix.diagonal fun _ : Fin 1 ↦ algebraMap 𝒪[K] K ϖ)).mulVec (fun _ ↦ y) 0 = _
      rw [Matrix.mulVec_diagonal]; rfl
    ext x; simp only [mem_image, mem_smul_set, smul_eq_mul]
    exact ⟨by rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, (hmul y).symm⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hmul y⟩⟩
  rwa [himg1, himg2] at hscale

/-- The multiplicative group $K^\times$ is unimodular: `modularCharacter u = 1`. -/
@[simp, grind =] theorem modularCharacter_units_eq_one (u : Kˣ) : modularCharacter u = 1 := by
  borelize Kˣ; let μ : Measure Kˣ := haar; apply NNReal.coe_injective
  obtain ⟨⟨f, hf⟩, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : Kˣ)
  have hfi : ∫ x, f x ∂μ ≠ 0 :=
    (hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  rw [show (modularCharacter u : ℝ) = modularCharacterFun u from rfl,
    modularCharacterFun_eq_haarScalarFactor μ u,
    haarScalarFactor_eq_integral_div _ _ hf hfc hfi,
    integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp_rw [mul_comm _ u]; rw [integral_mul_left_eq_self, div_self hfi, NNReal.coe_one]

/-- **Identification of the modular scaling character with the normalized absolute value.** For
every $u \in K^\times$, `distribHaarChar K u = normalizedAbsoluteValue K u`. -/
@[simp, grind =] theorem distribHaarChar_eq_normalizedAbsoluteValue (u : Kˣ) :
    distribHaarChar K u = (normalizedAbsoluteValue K u : ℝ≥0) := by
  borelize K; let μ : Measure K := addHaar
  have hO0 : μ (𝒪[K] : Set K) ≠ 0 := Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩
  have hOtop : μ (𝒪[K] : Set K) ≠ ∞ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨v, n, hv, rfl⟩ := exists_eq_mul_zpow_of_irreducible hϖ u
  set π : Kˣ := Units.mk0 (ϖ : K) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  have hv1 : normalizedAbsoluteValue K (v : K) = 1 := (normalizedAbsoluteValue_eq_one_iff _).mpr hv
  have hv_char : distribHaarChar K v = 1 := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hO0 hOtop ?_
    have hv1_inv : normalizedAbsoluteValue K ((v⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one]
    have hstab : v • (𝒪[K] : Set K) = (𝒪[K] : Set K) := by
      ext x
      simp only [mem_smul_set, SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
      refine ⟨?_, fun hx ↦ ⟨((v⁻¹ : Kˣ) : K) * x, ?_, by simp [Units.smul_def]⟩⟩
      · rintro ⟨y, hy, rfl⟩; rwa [Units.smul_def, smul_eq_mul, map_mul, hv1, one_mul]
      · rwa [map_mul, hv1_inv, one_mul]
    rw [hstab, ENNReal.coe_one, one_mul]
  have hπ_char : distribHaarChar K π = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hO0 hOtop ?_
    change μ ((ϖ : K) • (𝒪[K] : Set K)) = _
    rw [addHaar_smul_irreducible_aux μ hϖ,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]
  rw [map_mul, map_zpow, hv_char, one_mul, hπ_char, Units.val_mul, map_mul, hv1, one_mul,
    Units.val_zpow_eq_zpow_val, map_zpow₀,
    show normalizedAbsoluteValue K (π : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ from
      normalizedAbsoluteValue_irreducible hϖ,
    NNRat.cast_zpow, NNRat.cast_inv, NNRat.cast_natCast]
end ModularScaling

section GeneralAddHaarScaling
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- **Modular scaling law on $K$ for units:** $\mu(u \cdot E) = \lvert u \rvert_K\,\mu(E)$ for any
additive Haar measure $\mu$ on $K$, $u \in K^\times$, and $E \subseteq K$. -/
theorem addHaar_smul_units (μ : Measure K) [μ.IsAddHaarMeasure] (u : Kˣ) (E : Set K) :
    μ ((u : K) • E) = (normalizedAbsoluteValue K u : ℝ≥0∞) * μ E := by
  change μ (u • E) = _
  rw [← distribHaarChar_mul μ u E, distribHaarChar_eq_normalizedAbsoluteValue u]; rfl

/-- Singletons have measure zero under any additive Haar measure on $K$. -/
theorem addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
    (μ : Measure K) [μ.IsAddHaarMeasure] (x : K) : μ ({x} : Set K) = 0 := by
  suffices h0 : μ ({0} : Set K) = 0 by
    rw [show ({x} : Set K) = x +ᵥ ({0} : Set K) by simp, measure_vadd, h0]
  have hq : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))
  have hOtop : μ (𝒪[K] : Set K) ≠ ∞ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let π : Kˣ := Units.mk0 (ϖ : K) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  refine ENNReal.eq_zero_of_le_mul_pow (ε := (μ (𝒪[K] : Set K)).toNNReal) hq fun k ↦ ?_
  have hsub : ({0} : Set K) ⊆ ((π ^ k : Kˣ) : K) • (𝒪[K] : Set K) := by
    rw [singleton_subset_iff]; exact ⟨0, zero_mem _, by simp⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [addHaar_smul_units μ (π ^ k), Units.val_pow_eq_pow_val, map_pow,
    show (π : K) = (ϖ : K) from rfl, normalizedAbsoluteValue_irreducible hϖ,
    ENNReal.coe_toNNReal hOtop, mul_comm]
  congr 1
  change (((((Nat.card 𝓀[K] : ℚ≥0)⁻¹) ^ k : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
  rw [NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_natCast, ENNReal.coe_pow,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]

/-- **General field-element scaling law on $K$:** $\mu(a \cdot E) = \lvert a \rvert_K\,\mu(E)$ for
every $a \in K$ and every subset $E \subseteq K$. -/
theorem addHaar_smul_of_isNonarchimedeanLocalField
    (μ : Measure K) [μ.IsAddHaarMeasure] (a : K) (E : Set K) :
    μ (a • E) = (normalizedAbsoluteValue K a : ℝ≥0∞) * μ E := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases E.eq_empty_or_nonempty with rfl | hE
    · simp
    · have hcast : ((normalizedAbsoluteValue K (0 : K) : ℚ≥0) : ℝ≥0∞) = 0 := by
        change (((normalizedAbsoluteValue K (0 : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 0
        rw [map_zero, NNRat.cast_zero, ENNReal.coe_zero]
      have h0 : (0 : K) • E = ({0} : Set K) := zero_smul_set hE
      rw [h0, addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField μ 0, hcast, zero_mul]
  · simpa using addHaar_smul_units μ (Units.mk0 a ha) E
end GeneralAddHaarScaling

/-! ### Valuation Balls, Valuation Spheres, and Exact Haar Volumes -/

section ValuationBallsAndSpheres
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
private lemma normalizedValuationWithZero_eq_exp_of_ne_zero {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x =
      WithZero.exp (normalizedValuation K (Units.mk0 x hx)).toAdd := by
  have h := normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at h; rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma cast_nnrat_zpow_residueCard (n : ℤ) :
    (((Nat.card 𝓀[K] : ℚ≥0) ^ n : ℚ≥0) : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ n := by
  change (((((Nat.card 𝓀[K] : ℚ≥0) ^ n) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
  rw [NNRat.cast_zpow, NNRat.cast_natCast,
    ENNReal.coe_zpow (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]

variable (K) in
/-- The fractional valuation ball $B_K(n) = \{x \in K \mid x = 0 \text{ or } v_K(x) \ge n\}$ of
depth $n \in \mathbb{Z}$, equivalently $\{x \in K \mid \lvert x \rvert_K \le q^{-n}\}$. -/
@[expose] def valuationBall (n : ℤ) : Set K :=
  {x : K | x = 0 ∨ WithZero.exp n ≤ normalizedValuationWithZero K x}

/-- Defining formula for `valuationBall`. -/
theorem valuationBall_def (n : ℤ) :
    valuationBall K n = {x : K | x = 0 ∨ WithZero.exp n ≤ normalizedValuationWithZero K x} := rfl

/-- Membership characterization of the fractional valuation ball `valuationBall K n`. -/
@[simp, grind =] theorem mem_valuationBall_iff {n : ℤ} {x : K} :
    x ∈ valuationBall K n ↔ x = 0 ∨ WithZero.exp n ≤ normalizedValuationWithZero K x := Iff.rfl

/-- Zero belongs to every fractional valuation ball `valuationBall K n`. -/
theorem zero_mem_valuationBall (n : ℤ) : (0 : K) ∈ valuationBall K n := Or.inl rfl

/-- $x \in B_K(n) \iff \lvert x \rvert_K \le q^{-n}$. -/
theorem mem_valuationBall_iff_normalizedAbsoluteValue_le {n : ℤ} {x : K} :
    x ∈ valuationBall K n ↔ normalizedAbsoluteValue K x ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
  have hq : (1 : ℚ≥0) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuationBall]
  · simp only [mem_valuationBall_iff, hx, false_or]
    rw [normalizedAbsoluteValue_apply_ne_zero x hx, zpow_le_zpow_iff_right₀ hq, neg_le_neg_iff,
      normalizedValuationWithZero_eq_exp_of_ne_zero hx, WithZero.exp_le_exp]

/-- $x \in B_K(n) \iff (\mathrm{normalizedValuationWithZero}\ K\ x)^{-1} \le \exp(-n)$. -/
theorem mem_valuationBall_iff_inv_normalizedValuationWithZero_le {n : ℤ} {x : K} :
    x ∈ valuationBall K n ↔ (normalizedValuationWithZero K x)⁻¹ ≤ WithZero.exp (-n) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuationBall]
  · simp only [mem_valuationBall_iff, hx, false_or]
    rw [normalizedValuationWithZero_eq_exp_of_ne_zero hx, ← WithZero.exp_neg,
      WithZero.exp_le_exp, WithZero.exp_le_exp, neg_le_neg_iff]

/-- At depth $0$, $B_K(0) = \mathcal{O}_K$. -/
@[simp, grind =] theorem valuationBall_zero : valuationBall K 0 = (𝒪[K] : Set K) := by
  ext x; rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
    SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]

/-- For any uniformizer $\varpi \in K^\times$ ($v_K(\varpi) = 1$) and $n \in \mathbb{Z}$,
$B_K(n) = \varpi^n \cdot \mathcal{O}_K$. -/
theorem valuationBall_eq_smul_integer {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℤ) :
    valuationBall K n = ((ϖ ^ n : Kˣ) : K) • (𝒪[K] : Set K) := by
  have hq : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hϖ_abs : normalizedAbsoluteValue K ((ϖ ^ n : Kˣ) : K) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
    rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
  ext x; rw [mem_valuationBall_iff_normalizedAbsoluteValue_le]
  simp only [mem_smul_set, SetLike.mem_coe, mem_integer_iff_normalizedAbsoluteValue_le_one]
  refine ⟨fun hx ↦ ⟨((ϖ ^ (-n) : Kˣ) : K) * x, ?_, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · rw [map_mul, normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
      toAdd_ofAdd, neg_neg]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq
      (by rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero])
  · rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]
  · subst hxy; rw [smul_eq_mul, map_mul, hϖ_abs]; exact mul_le_of_le_one_right (by positivity) hy

private lemma valuationBall_antitone : Antitone (valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private lemma isOpen_valuationBall (n : ℤ) : IsOpen (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  exact valuationBall_eq_smul_integer hϖ n ▸ Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

private lemma isCompact_valuationBall (n : ℤ) : IsCompact (valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma measurableSet_valuationBall [MeasurableSpace K] [OpensMeasurableSpace K] (n : ℤ) :
    MeasurableSet (valuationBall K n) := (isOpen_valuationBall n).measurableSet

variable (K) in
/-- The valuation sphere $S_K(n) = \{x \in K \setminus \{0\} \mid v_K(x) = n\}$ of valuation
$n \in \mathbb{Z}$, equivalently $\{x \in K \mid \lvert x \rvert_K = q^{-n}\}$. -/
@[expose] def valuationSphere (n : ℤ) : Set K :=
  {x : K | normalizedValuationWithZero K x = WithZero.exp n}

/-- Defining formula for `valuationSphere`. -/
theorem valuationSphere_def (n : ℤ) :
    valuationSphere K n = {x : K | normalizedValuationWithZero K x = WithZero.exp n} := rfl

/-- Membership characterization of the valuation sphere `valuationSphere K n`. -/
@[simp, grind =] theorem mem_valuationSphere_iff {n : ℤ} {x : K} :
    x ∈ valuationSphere K n ↔ normalizedValuationWithZero K x = WithZero.exp n := Iff.rfl

/-- Zero does not belong to any valuation sphere `valuationSphere K n`. -/
theorem zero_notMem_valuationSphere (n : ℤ) : (0 : K) ∉ valuationSphere K n := by
  rw [mem_valuationSphere_iff, map_zero]; exact WithZero.exp_ne_zero.symm

private lemma ne_zero_of_mem_valuationSphere {n : ℤ} {x : K} (hx : x ∈ valuationSphere K n) :
    x ≠ 0 := by rintro rfl; exact zero_notMem_valuationSphere n hx

/-- $x \in S_K(n) \iff \lvert x \rvert_K = q^{-n}$. -/
theorem mem_valuationSphere_iff_normalizedAbsoluteValue_eq {n : ℤ} {x : K} :
    x ∈ valuationSphere K n ↔ normalizedAbsoluteValue K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-n) := by
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq1 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 1 := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).ne'
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mem_valuationSphere_iff, map_zero]
    exact ⟨fun h ↦ (WithZero.exp_ne_zero h.symm).elim,
      fun h ↦ (zpow_ne_zero (-n) hq0 h.symm).elim⟩
  · rw [mem_valuationSphere_iff, normalizedAbsoluteValue_apply_ne_zero x hx,
      zpow_right_inj₀ (Nat.cast_pos.mpr Nat.card_pos) hq1, neg_inj,
      normalizedValuationWithZero_eq_exp_of_ne_zero hx, WithZero.exp_inj]

private lemma coe_units_mem_valuationSphere_iff {n : ℤ} {u : Kˣ} :
    (u : K) ∈ valuationSphere K n ↔ (normalizedValuation K u).toAdd = n := by
  rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp_of_ne_zero u.ne_zero,
    WithZero.exp_inj]; simp

/-- $S_K(n) = B_K(n) \setminus B_K(n + 1)$. -/
theorem valuationSphere_eq_sdiff (n : ℤ) :
    valuationSphere K n = valuationBall K n \ valuationBall K (n + 1) := by
  ext x; rw [Set.mem_sdiff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_notMem_valuationSphere, zero_mem_valuationBall, not_true_eq_false, and_false]
  · rw [mem_valuationSphere_iff, mem_valuationBall_iff, mem_valuationBall_iff,
      or_iff_right hx, or_iff_right hx, normalizedValuationWithZero_eq_exp_of_ne_zero hx,
      WithZero.exp_inj, WithZero.exp_le_exp, WithZero.exp_le_exp]; omega

private lemma isOpen_valuationSphere (n : ℤ) : IsOpen (valuationSphere K n) := by
  rw [valuationSphere_eq_sdiff]
  exact (isOpen_valuationBall n).sdiff (isCompact_valuationBall (n + 1)).isClosed

private lemma measurableSet_valuationSphere [MeasurableSpace K] [OpensMeasurableSpace K] (n : ℤ) :
    MeasurableSet (valuationSphere K n) := (isOpen_valuationSphere n).measurableSet

private lemma pairwiseDisjoint_valuationSphere :
    Pairwise (Function.onFun Disjoint (valuationSphere K)) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (WithZero.exp_injective (hm.symm.trans hn))

/-- For every $k \in \mathbb{N}$, the image in $K$ of $\mathfrak{m}_K^k$ equals $B_K(k)$. -/
theorem image_maximalIdeal_pow_eq_valuationBall (k : ℕ) :
    ((↑) : 𝒪[K] → K) '' ↑(𝓂[K] ^ k) = valuationBall K k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [hϖ.image_maximalIdeal_pow_eq_smul k,
    valuationBall_eq_smul_integer (normalizedValuation_irreducible hϖ) k, zpow_natCast,
    Units.val_pow_eq_pow_val]; rfl

/-- The image in $K$ of $U_K^{(0)} = \mathcal{O}_K^\times$ equals $S_K(0)$. -/
theorem image_unitFiltration_zero_eq_valuationSphere_zero :
    Units.val '' (unitFiltration K 0 : Set Kˣ) = valuationSphere K 0 := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact coe_units_mem_valuationSphere_iff.mpr
      (toAdd_eq_zero.mpr ((ker_normalizedValuation K).ge hu))
  · have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hx
    refine ⟨Units.mk0 x hx0, ?_, Units.val_mk0 hx0⟩
    rw [SetLike.mem_coe, ← ker_normalizedValuation, MonoidHom.mem_ker, ← toAdd_eq_zero]
    exact (coe_units_mem_valuationSphere_iff (u := Units.mk0 x hx0)).mp (by simpa using hx)

section AdditiveVolumes
variable [MeasurableSpace K] [BorelSpace K]

/-- **Volume of a valuation ball:** $\mu_K(B_K(n)) = q^{-n}$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =] theorem localAddHaar_valuationBall (n : ℤ) :
    localAddHaar K (valuationBall K n) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [valuationBall_eq_smul_integer hϖ n, addHaar_smul_units (localAddHaar K), localAddHaar_integer,
    mul_one,
    normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
    cast_nnrat_zpow_residueCard]

/-- **Volume of a valuation sphere:** $\mu_K(S_K(n)) = (1 - q^{-1})\,q^{-n}$ for all
$n \in \mathbb{Z}$. -/
@[simp, grind =] theorem localAddHaar_valuationSphere (n : ℤ) :
    localAddHaar K (valuationSphere K n) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hfin : localAddHaar K (valuationBall K (n + 1)) ≠ ∞ := by
    rw [localAddHaar_valuationBall]; exact ENNReal.zpow_ne_top hq0 hq_top _
  rw [valuationSphere_eq_sdiff,
    measure_sdiff (valuationBall_antitone (by omega))
      (measurableSet_valuationBall _).nullMeasurableSet hfin,
    localAddHaar_valuationBall, localAddHaar_valuationBall]
  have hsplit : (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(n + 1) : ℤ) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-n : ℤ) := by
    rw [show (-(n + 1) : ℤ) = -1 + -n by ring, ENNReal.zpow_add hq0 hq_top,
      ENNReal.zpow_neg, zpow_one]
  rw [hsplit, ENNReal.sub_mul (fun _ _ ↦ ENNReal.zpow_ne_top hq0 hq_top _), one_mul]

/-- **Volume of powers of the maximal ideal:** $\mu_K(\mathfrak{m}_K^k) = (q^k)^{-1}$. -/
theorem localAddHaar_image_maximalIdeal_pow (k : ℕ) :
    localAddHaar K (((↑) : 𝒪[K] → K) '' ↑(𝓂[K] ^ k)) = ((Nat.card 𝓀[K] : ℝ≥0∞) ^ k)⁻¹ := by
  rw [image_maximalIdeal_pow_eq_valuationBall, localAddHaar_valuationBall, ENNReal.zpow_neg,
    zpow_natCast]

/-- **Additive volume of the unit group:** $\mu_K(\mathcal{O}_K^\times) = 1 - q^{-1}$. -/
theorem localAddHaar_image_unitFiltration_zero :
    localAddHaar K (Units.val '' (unitFiltration K 0 : Set Kˣ)) =
      1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
  rw [image_unitFiltration_zero_eq_valuationSphere_zero, localAddHaar_valuationSphere, neg_zero,
    zpow_zero, mul_one]
end AdditiveVolumes

section MultiplicativeVolumesAndComparison
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- **Volume of a multiplicative valuation shell:**
$\mu_K^\times(\{u \in K^\times \mid v_K(u) = n\}) = 1$ for every $n \in \mathbb{Z}$. -/
theorem localMulHaar_setOf_toAdd_eq (n : ℤ) :
    localMulHaar K {u : Kˣ | (normalizedValuation K u).toAdd = n} = 1 := by
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hcoset : {u : Kˣ | (normalizedValuation K u).toAdd = n} =
      (ϖ ^ n) • (unitFiltration K 0 : Set Kˣ) := by
    ext u
    simp only [mem_ofPred_eq, mem_smul_set, SetLike.mem_coe, ← ker_normalizedValuation,
      MonoidHom.mem_ker]
    refine ⟨fun hu ↦ ⟨(ϖ ^ n)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩, fun ⟨v, hv, hvu⟩ ↦ ?_⟩
    · rw [map_mul, map_inv, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, ← ofAdd_neg,
        ← ofAdd_toAdd (normalizedValuation K u), hu, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
    · subst hvu
      rw [smul_eq_mul, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, hv, mul_one,
        toAdd_ofAdd]
  rw [hcoset, measure_smul, localMulHaar_unitFiltration_zero_raw]

/-- **Comparison between additive and multiplicative Haar measures on $\mathcal{O}_K^\times$:**
$\mu_K(\mathrm{val}(E)) = (1 - q^{-1})\,\mu_K^\times(E)$ for every $E \subseteq U_K^{(0)}$. -/
theorem localAddHaar_image_eq_mul_localMulHaar [MeasurableSpace K] [BorelSpace K]
    {E : Set Kˣ} (hE : E ⊆ (unitFiltration K 0 : Set Kˣ)) :
    localAddHaar K (Units.val '' E) =
      (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * localMulHaar K E := by
  let U := unitFiltration K 0
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_unitFiltration 0)
  have _ : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hU_emb : MeasurableEmbedding (U.subtype : U → Kˣ) :=
    MeasurableEmbedding.subtypeVal (isOpen_unitFiltration 0).measurableSet
  have hj_emb : MeasurableEmbedding (fun u : U ↦ ((u : Kˣ) : K)) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding.comp hU_emb
  let μU : Measure U := (localMulHaar K).comap U.subtype
  let νU : Measure U := (localAddHaar K).comap (fun u : U ↦ ((u : Kˣ) : K))
  have _ : μU.IsMulLeftInvariant := IsMulLeftInvariant.comap (localMulHaar K) hU_emb
  have hμU_univ : μU univ = 1 := by
    rw [hU_emb.comap_apply, image_univ, Subgroup.coe_subtype, Subtype.range_coe]
    exact localMulHaar_unitFiltration_zero_raw K
  have _ : IsFiniteMeasure μU := ⟨by rw [hμU_univ]; exact ENNReal.one_lt_top⟩
  have hνU_univ : νU univ = 1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := by
    rw [hj_emb.comap_apply, image_univ,
      show range (fun u : U ↦ ((u : Kˣ) : K)) = Units.val '' (U : Set Kˣ) by ext; simp [U]]
    exact localAddHaar_image_unitFiltration_zero
  have _ : IsFiniteMeasure νU := ⟨hνU_univ ▸ lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  have _ : νU.IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]; intro g S _
    rw [hj_emb.comap_apply, hj_emb.comap_apply]
    have himg : (fun u : U ↦ ((u : Kˣ) : K)) '' ((g * ·) ⁻¹' S) =
        (((g⁻¹ : U) : Kˣ) : K) • ((fun u : U ↦ ((u : Kˣ) : K)) '' S) := by
      ext x; simp only [mem_image, mem_preimage, mem_smul_set]; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(((g * u : U) : Kˣ) : K), ⟨g * u, hu, rfl⟩, by simp [smul_eq_mul]⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨g⁻¹ * u, by simpa using hu, by simp [smul_eq_mul]⟩
    have hg1 : (normalizedAbsoluteValue K (((g⁻¹ : U) : Kˣ) : K) : ℝ≥0∞) = 1 := by
      have h1 : normalizedAbsoluteValue K (((g⁻¹ : U) : Kˣ) : K) = 1 :=
        (normalizedAbsoluteValue_eq_one_iff _).mpr ((mem_unitFiltration_zero _).mp
            (g⁻¹ : U).property)
      change (((normalizedAbsoluteValue K (((g⁻¹ : U) : Kˣ) : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 1
      rw [h1, NNRat.cast_one, ENNReal.coe_one]
    rw [himg, addHaar_smul_units (localAddHaar K), hg1, one_mul]
  have huniq := haarMeasure_unique νU (⊤ : TopologicalSpace.PositiveCompacts U)
  have huniqμ := haarMeasure_unique μU (⊤ : TopologicalSpace.PositiveCompacts U)
  simp only [TopologicalSpace.PositiveCompacts.coe_top, hμU_univ, one_smul] at huniqμ
  rw [TopologicalSpace.PositiveCompacts.coe_top, hνU_univ, ← huniqμ] at huniq
  let S : Set U := U.subtype ⁻¹' E
  have hES : U.subtype '' S = E := by
    rw [Subgroup.coe_subtype]; exact image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  rw [← show νU S = localAddHaar K (Units.val '' E) by
        rw [hj_emb.comap_apply,
          show (fun u : U ↦ ((u : Kˣ) : K)) '' S = Units.val '' (U.subtype '' S)
            by rw [← image_comp]; rfl, hES],
    ← show μU S = localMulHaar K E by rw [hU_emb.comap_apply, hES],
    huniq, _root_.smul_apply, smul_eq_mul]
end MultiplicativeVolumesAndComparison
end ValuationBallsAndSpheres

/-! ### Tate's Unramified Local Zeta Integral and Additive Igusa--Tate Integral -/

section TateZetaIntegral
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The integral locus $\mathcal{O}_K^\bullet = \{u \in K^\times \mid v_K(u) \ge 0\}$ in $K^\times$.
-/
@[expose] def integralUnitsLocus : Set Kˣ := {u : Kˣ | 0 ≤ (normalizedValuation K u).toAdd}

/-- Defining formula for `integralUnitsLocus`. -/
theorem integralUnitsLocus_def :
    integralUnitsLocus K = {u : Kˣ | 0 ≤ (normalizedValuation K u).toAdd} := rfl

/-- Membership characterization of the integral multiplicative locus `integralUnitsLocus K`. -/
@[simp, grind =] theorem mem_integralUnitsLocus_iff {u : Kˣ} :
    u ∈ integralUnitsLocus K ↔ 0 ≤ (normalizedValuation K u).toAdd := Iff.rfl

/-- $u \in \mathcal{O}_K^\bullet \iff (u : K) \in \mathcal{O}_K$. -/
theorem mem_integralUnitsLocus_iff_coe_mem_integer {u : Kˣ} :
    u ∈ integralUnitsLocus K ↔ (u : K) ∈ 𝒪[K] :=
  (mem_integer_iff_toAdd_normalizedValuation_nonneg u).symm

/-- `Units.val` maps $\mathcal{O}_K^\bullet$ onto $\mathcal{O}_K \setminus \{0\}$. -/
theorem image_integralUnitsLocus_eq_integer_sdiff_zero :
    Units.val '' integralUnitsLocus K = (𝒪[K] : Set K) \ {0} := by
  ext x; rw [mem_image, Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff]; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨mem_integralUnitsLocus_iff_coe_mem_integer.mp hu, u.ne_zero⟩
  · rintro ⟨hx, hx0⟩
    exact ⟨Units.mk0 x hx0,
      mem_integralUnitsLocus_iff_coe_mem_integer.mpr (by rwa [Units.val_mk0]), Units.val_mk0 hx0⟩

private lemma isOpen_setOf_toAdd_eq (n : ℤ) :
    IsOpen {u : Kˣ | (normalizedValuation K u).toAdd = n} := by
  have hpre : {u : Kˣ | (normalizedValuation K u).toAdd = n} =
      (normalizedValuation K) ⁻¹' {Multiplicative.ofAdd n} := by
    ext u; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage (continuous_normalizedValuation K)

private lemma integralUnitsLocus_eq_iUnion :
    integralUnitsLocus K = ⋃ n : ℕ, {u : Kˣ | (normalizedValuation K u).toAdd = (n : ℤ)} := by
  ext u; simp only [mem_integralUnitsLocus_iff, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨(normalizedValuation K u).toAdd.toNat, (Int.toNat_of_nonneg h).symm⟩,
    fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩

private lemma pairwiseDisjoint_setOf_toAdd_eq_nat :
    Pairwise (Function.onFun Disjoint
      fun n : ℕ ↦ {u : Kˣ | (normalizedValuation K u).toAdd = (n : ℤ)}) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (Int.ofNat.inj (hm.symm.trans hn))

private lemma cpow_normalizedAbsoluteValue_eq_of_toAdd_eq {n : ℕ} {u : Kˣ}
    (hu : (normalizedValuation K u).toAdd = (n : ℤ)) (w : ℂ) :
    ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ w = ((Nat.card 𝓀[K] : ℂ) ^ (-w)) ^ n := by
  have hval : (normalizedAbsoluteValue K u : ℝ) = ((Nat.card 𝓀[K] : ℝ) ^ n)⁻¹ := by
    rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast, hu, zpow_neg,
      zpow_natCast]
  rw [hval, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg (pow_nonneg (Nat.cast_nonneg _) n), Complex.ofReal_pow,
    Complex.ofReal_natCast, ← Complex.cpow_neg, ← Complex.natCast_cpow_natCast_mul,
    ← Complex.cpow_nat_mul]

private lemma integer_sdiff_zero_eq_iUnion :
    (𝒪[K] : Set K) \ {0} = ⋃ n : ℕ, valuationSphere K n := by
  ext x; rw [Set.mem_sdiff, SetLike.mem_coe, mem_singleton_iff, mem_iUnion]; constructor
  · rintro ⟨hx, hx0⟩
    have hnonneg : 0 ≤ (normalizedValuation K (Units.mk0 x hx0)).toAdd :=
      (mem_integer_iff_toAdd_normalizedValuation_nonneg _).mp (by rwa [Units.val_mk0])
    exact ⟨(normalizedValuation K (Units.mk0 x hx0)).toAdd.toNat, by
      rw [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp_of_ne_zero hx0,
        Int.toNat_of_nonneg hnonneg]⟩
  · rintro ⟨n, hn⟩
    have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hn
    have hv : (normalizedValuation K (Units.mk0 x hx0)).toAdd = n := by
      rwa [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp_of_ne_zero hx0,
        WithZero.exp_inj] at hn
    have hx_mem := (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx0)).mpr
      (hv ▸ Int.natCast_nonneg n)
    exact ⟨by rwa [Units.val_mk0] at hx_mem, hx0⟩

private lemma continuous_cpow_normalizedAbsoluteValue_units (w : ℂ) :
    Continuous (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ w) := by
  have hfn : (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ w) =
      (fun m : Multiplicative ℤ ↦
        ((((Nat.card 𝓀[K] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ) : ℂ) ^ w) ∘ normalizedValuation K := by
    ext u; simp
  exact hfn ▸ continuous_of_discreteTopology.comp (continuous_normalizedValuation K)

private lemma continuousOn_cpow_normalizedAbsoluteValue (w : ℂ) :
    ContinuousOn (fun x : K ↦ ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ w) ({0}ᶜ) := by
  intro x (hx : x ≠ 0); apply ContinuousAt.continuousWithinAt
  let u : Kˣ := Units.mk0 x hx
  have himg : Units.val '' {v : Kˣ | normalizedValuation K v = normalizedValuation K u} ∈ 𝓝 x := by
    rw [show x = (u : K) from (Units.val_mk0 hx).symm]
    exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap.image_mem_nhds
      (((isOpen_discrete {normalizedValuation K u}).preimage
        (continuous_normalizedValuation K)).mem_nhds rfl)
  refine (continuousAt_const (y := ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ w)).congr
    (mem_of_superset himg ?_)
  rintro _ ⟨v, hv, rfl⟩
  have hv' : normalizedValuation K v = normalizedValuation K u := hv
  change ((normalizedAbsoluteValue K (u : K) : ℝ) : ℂ) ^ w =
    ((normalizedAbsoluteValue K (v : K) : ℝ) : ℂ) ^ w
  rw [normalizedAbsoluteValue_coe, normalizedAbsoluteValue_coe, hv']

private lemma cpow_normalizedAbsoluteValue_on_sphere {n : ℕ} {x : K}
    (hx : x ∈ valuationSphere K n) (w : ℂ) :
    ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ w = ((Nat.card 𝓀[K] : ℂ) ^ (-w)) ^ n := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_valuationSphere hx
  have hu : (normalizedValuation K (Units.mk0 x hx0)).toAdd = (n : ℤ) := by
    have hx' := hx
    rwa [mem_valuationSphere_iff, normalizedValuationWithZero_eq_exp_of_ne_zero hx0,
      WithZero.exp_inj] at hx'
  have h := cpow_normalizedAbsoluteValue_eq_of_toAdd_eq hu w
  rwa [Units.val_mk0] at h

section MultiplicativeZeta
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- **Convergence criterion for Tate's unramified local zeta integral:**
$u \mapsto \lvert u \rvert_K^s$ is integrable on $\mathcal{O}_K^\bullet$ wrt $\mu_K^\times$ iff
$\mathrm{Re}(s) > 0$. -/
theorem integrableOn_cpow_normalizedAbsoluteValue_iff (s : ℂ) :
    IntegrableOn (fun u : Kˣ ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s)
      (integralUnitsLocus K) (localMulHaar K) ↔ 0 < s.re := by
  let V : ℕ → Set Kˣ := fun n ↦ {u : Kˣ | (normalizedValuation K u).toAdd = (n : ℤ)}
  have hV_meas (n : ℕ) : MeasurableSet (V n) := (isOpen_setOf_toAdd_eq (n : ℤ)).measurableSet
  let g : Kˣ → ℂ := fun u ↦ ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
  have hg_cont : Continuous g := continuous_cpow_normalizedAbsoluteValue_units s
  have hnorm_shell (n : ℕ) {u : Kˣ} (hu : u ∈ V n) :
      ‖g u‖ = ((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ n := by
    change ‖((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s‖ = _
    rw [cpow_normalizedAbsoluteValue_eq_of_toAdd_eq hu s, norm_pow,
      Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]
  have hlintegral_shell (n : ℕ) :
      ∫⁻ u in V n, ‖g u‖ₑ ∂(localMulHaar K) =
        ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ n) := by
    rw [setLIntegral_congr_fun (hV_meas n) fun u hu ↦ by rw [← ofReal_norm, hnorm_shell n hu],
      setLIntegral_const, localMulHaar_setOf_toAdd_eq, mul_one]
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  constructor
  · intro hint
    have hlt : ∫⁻ u in ⋃ n : ℕ, V n, ‖g u‖ₑ ∂(localMulHaar K) < ∞ :=
      integralUnitsLocus_eq_iUnion (K := K) ▸ hint.2
    rw [lintegral_iUnion hV_meas pairwiseDisjoint_setOf_toAdd_eq_nat] at hlt
    simp_rw [hlintegral_shell] at hlt
    by_contra! hs
    have hge1 : 1 ≤ (Nat.card 𝓀[K] : ℝ) ^ (-s.re) := Real.one_le_rpow hq1.le (neg_nonneg.mpr hs)
    have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) ≤
        ∑' n : ℕ, ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ n) :=
      tsum_le_tsum fun n ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hge1)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, top_le_iff] at htop
    exact hlt.ne htop
  · intro hs
    change IntegrableOn g (integralUnitsLocus K) (localMulHaar K)
    rw [integralUnitsLocus_eq_iUnion]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun n ↦ ⟨hg_cont.aestronglyMeasurable, ?_⟩) ?_
    · rw [HasFiniteIntegral, hlintegral_shell]; exact ENNReal.ofReal_lt_top
    · have hint_n : (fun n : ℕ ↦ ∫ u in V n, ‖g u‖ ∂(localMulHaar K)) =
          fun n : ℕ ↦ ((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ n := by
        ext n
        rw [setIntegral_congr_fun (hV_meas n) (fun u hu ↦ hnorm_shell n hu),
          setIntegral_const, Measure.real, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one,
          one_smul]
      rw [hint_n]
      exact summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hs))

/-- **Tate's unramified local zeta integral:** for $\mathrm{Re}(s) > 0$,
$\int_{u \in \mathcal{O}_K^\bullet} \lvert u \rvert_K^s\,d\mu_K^\times(u) = \zeta_K(s)$. -/
theorem setIntegral_cpow_normalizedAbsoluteValue {s : ℂ} (hs : 0 < s.re) :
    ∫ u in integralUnitsLocus K, ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(localMulHaar K) =
      localEulerFactor K s := by
  have hint := (integrableOn_cpow_normalizedAbsoluteValue_iff (K := K) s).mpr hs
  let V : ℕ → Set Kˣ := fun n ↦ {u : Kˣ | (normalizedValuation K u).toAdd = (n : ℤ)}
  have hV_meas (n : ℕ) : MeasurableSet (V n) := (isOpen_setOf_toAdd_eq (n : ℤ)).measurableSet
  rw [integralUnitsLocus_eq_iUnion,
    integral_iUnion hV_meas pairwiseDisjoint_setOf_toAdd_eq_nat
      (integralUnitsLocus_eq_iUnion (K := K) ▸ hint)]
  have hterm (n : ℕ) :
      ∫ u in V n, ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(localMulHaar K) =
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n := by
    rw [setIntegral_congr_fun (hV_meas n)
        (fun u hu ↦ cpow_normalizedAbsoluteValue_eq_of_toAdd_eq hu s),
      setIntegral_const, Measure.real, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one, one_smul]
  simp_rw [hterm]
  exact tsum_geometric_localEulerFactor K hs
end MultiplicativeZeta

section AdditiveIgusaTate
variable [MeasurableSpace K] [BorelSpace K]
private lemma localAddHaar_real_valuationSphere_nat (n : ℕ) :
    (localAddHaar K).real (valuationSphere K n) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * ((Nat.card 𝓀[K] : ℝ) ^ n)⁻¹ := by
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, localAddHaar_valuationSphere, ENNReal.zpow_neg, zpow_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]

/-- **Integrability of the additive Igusa--Tate integrand:** for $\mathrm{Re}(s) > 0$,
$x \mapsto \lvert x \rvert_K^{s - 1}$ is integrable on $\mathcal{O}_K \setminus \{0\}$ wrt
`localAddHaar K`. -/
theorem integrableOn_cpow_sub_one_normalizedAbsoluteValue {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : K ↦ ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ (s - 1))
      ((𝒪[K] : Set K) \ {0}) (localAddHaar K) := by
  let S : ℕ → Set K := fun n ↦ valuationSphere K n
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_valuationSphere n
  have hS_sub (n : ℕ) : S n ⊆ (𝒪[K] : Set K) \ {0} :=
    integer_sdiff_zero_eq_iUnion (K := K) ▸ subset_iUnion S n
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hnorm_S (n : ℕ) {x : K} (hx : x ∈ S n) :
      ‖((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ (s - 1)‖ =
        ((Nat.card 𝓀[K] : ℝ) ^ (-(s.re - 1))) ^ n := by
    rw [cpow_normalizedAbsoluteValue_on_sphere hx (s - 1), norm_pow,
      Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re, Complex.sub_re, Complex.one_re]
  rw [integer_sdiff_zero_eq_iUnion]
  refine integrableOn_iUnion_of_summable_integral_norm (fun n ↦ ?_) ?_
  · refine ⟨((continuousOn_cpow_normalizedAbsoluteValue (K := K) (s - 1)).mono
        ((hS_sub n).trans fun _ hx ↦ hx.2)).aestronglyMeasurable (hS_meas n), ?_⟩
    rw [HasFiniteIntegral,
      setLIntegral_congr_fun (hS_meas n) fun x hx ↦ by rw [← ofReal_norm, hnorm_S n hx],
      setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top <|
      lt_of_le_of_lt (measure_mono ((hS_sub n).trans sdiff_subset))
        (localAddHaar_integer K ▸ ENNReal.one_lt_top)
  · have hnorm_int :
        (fun n : ℕ ↦
          ∫ x in S n, ‖((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ (s - 1)‖ ∂(localAddHaar K)) =
        fun n : ℕ ↦ (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ n) := by
      ext n
      rw [setIntegral_congr_fun (hS_meas n) (fun x hx ↦ hnorm_S n hx),
        setIntegral_const, localAddHaar_real_valuationSphere_nat n, smul_eq_mul, mul_assoc]
      congr 1; rw [← inv_pow, ← mul_pow]; congr 1
      rw [show -(s.re - 1) = -s.re + 1 by ring, Real.rpow_add hq_pos, Real.rpow_one,
        mul_comm, mul_inv_cancel_right₀ hq_pos.ne']
    rw [hnorm_int]
    exact (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hs))).mul_left _

/-- **Additive Igusa--Tate local zeta integral:** for $\mathrm{Re}(s) > 0$,
$\int_{x \in \mathcal{O}_K \setminus \{0\}} \lvert x \rvert_K^{s - 1}\,d\mu_K(x)
  = (1 - q^{-1})\,\zeta_K(s)$. -/
theorem setIntegral_cpow_sub_one_normalizedAbsoluteValue {s : ℂ} (hs : 0 < s.re) :
    ∫ x in (𝒪[K] : Set K) \ {0}, ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ (s - 1)
      ∂(localAddHaar K) = (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * localEulerFactor K s := by
  have hint := integrableOn_cpow_sub_one_normalizedAbsoluteValue (K := K) hs
  let S : ℕ → Set K := fun n ↦ valuationSphere K n
  have hS_meas (n : ℕ) : MeasurableSet (S n) := measurableSet_valuationSphere n
  have hdisj : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ hmn ↦ pairwiseDisjoint_valuationSphere (Nat.cast_injective.ne hmn)
  rw [integer_sdiff_zero_eq_iUnion,
    integral_iUnion hS_meas hdisj (integer_sdiff_zero_eq_iUnion (K := K) ▸ hint)]
  have hval_int (n : ℕ) :
      ∫ x in S n, ((normalizedAbsoluteValue K x : ℝ) : ℂ) ^ (s - 1) ∂(localAddHaar K) =
        (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ n) := by
    rw [setIntegral_congr_fun (hS_meas n)
        (fun x hx ↦ cpow_normalizedAbsoluteValue_on_sphere hx (s - 1)),
      setIntegral_const, localAddHaar_real_valuationSphere_nat n, ← Complex.coe_smul]
    push_cast; rw [smul_eq_mul, mul_assoc]; congr 1
    have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← inv_pow, ← mul_pow]; congr 1
    rw [show -(s - 1) = -s + 1 by ring, Complex.cpow_add _ _ hq_c, Complex.cpow_one,
      mul_comm, mul_inv_cancel_right₀ hq_c]
  simp_rw [hval_int, tsum_mul_left]; rw [tsum_geometric_localEulerFactor K hs]
end AdditiveIgusaTate
end TateZetaIntegral

/-! ### Concrete Specializations on $\mathbb{Q}_p$ and $\mathbb{F}_p(\!(X)\!)$ -/

section ConcreteEvaluations
variable (p : ℕ) [Fact p.Prime]
private lemma one_sub_prime_inv_ne_zero : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 :=
  sub_ne_zero.mpr (inv_ne_one.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)).symm

private lemma inv_one_sub_prime_inv_eq_div : (1 - (p : ℂ)⁻¹)⁻¹ = (p : ℂ) / ((p : ℂ) - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  field_simp

/-- Unramified local Euler factor of $\mathbb{Q}_p$: $(1 - p^{-s})^{-1}$. -/
theorem localEulerFactor_padic (s : ℂ) : localEulerFactor ℚ_[p] s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [localEulerFactor_def, _root_.Padic.natCard_residueField p]

/-- Tate's multiplicative local zeta integral on $\mathbb{Q}_p$ for $\mathrm{Re}(s) > 0$. -/
theorem setIntegral_cpow_normalizedAbsoluteValue_padic
    [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] {s : ℂ} (hs : 0 < s.re) :
    ∫ u in integralUnitsLocus ℚ_[p],
      ((normalizedAbsoluteValue ℚ_[p] u : ℝ) : ℂ) ^ s ∂(localMulHaar ℚ_[p]) =
        (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [setIntegral_cpow_normalizedAbsoluteValue hs, localEulerFactor_padic]

/-- Tate's multiplicative local zeta integral on $\mathbb{Q}_p$ at $s = 1$: $p / (p - 1)$. -/
theorem setIntegral_cpow_normalizedAbsoluteValue_padic_one
    [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] :
    ∫ u in integralUnitsLocus ℚ_[p],
      ((normalizedAbsoluteValue ℚ_[p] u : ℝ) : ℂ) ^ (1 : ℂ) ∂(localMulHaar ℚ_[p]) =
        (p : ℂ) / ((p : ℂ) - 1) := by
  rw [setIntegral_cpow_normalizedAbsoluteValue (by simp : (0 : ℝ) < (1 : ℂ).re),
    localEulerFactor_padic, Complex.cpow_neg_one, inv_one_sub_prime_inv_eq_div p]

/-- Additive Igusa--Tate integral on $\mathbb{Q}_p$ at $s = 1$: equals $1$. -/
theorem setIntegral_igusa_padic_one [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ∫ x in (𝒪[ℚ_[p]] : Set ℚ_[p]) \ {0},
      ((normalizedAbsoluteValue ℚ_[p] x : ℝ) : ℂ) ^ ((1 : ℂ) - 1) ∂(localAddHaar ℚ_[p]) = 1 := by
  rw [setIntegral_cpow_sub_one_normalizedAbsoluteValue (by simp : (0 : ℝ) < (1 : ℂ).re),
    _root_.Padic.natCard_residueField p, localEulerFactor_padic, Complex.cpow_neg_one,
    mul_inv_cancel₀ (one_sub_prime_inv_ne_zero p)]

/-- Unramified local Euler factor of $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$: $(1 - p^{-s})^{-1}$. -/
theorem localEulerFactor_laurentSeries_zmod (s : ℂ) :
    localEulerFactor ((ZMod p)⸨X⸩) s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [localEulerFactor_def, LaurentSeries.natCard_residueField, Nat.card_zmod]

/-- Tate's multiplicative local zeta integral on $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$ for
$\mathrm{Re}(s) > 0$. -/
theorem setIntegral_cpow_normalizedAbsoluteValue_laurentSeries_zmod
    [MeasurableSpace ((ZMod p)⸨X⸩)ˣ] [BorelSpace ((ZMod p)⸨X⸩)ˣ] {s : ℂ} (hs : 0 < s.re) :
    ∫ u in integralUnitsLocus ((ZMod p)⸨X⸩),
      ((normalizedAbsoluteValue ((ZMod p)⸨X⸩) u : ℝ) : ℂ) ^ s ∂(localMulHaar ((ZMod p)⸨X⸩)) =
        (1 - (p : ℂ) ^ (-s))⁻¹ := by
  rw [setIntegral_cpow_normalizedAbsoluteValue hs, localEulerFactor_laurentSeries_zmod]

/-- Tate's multiplicative local zeta integral on $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$ at $s = 1$. -/
theorem setIntegral_cpow_normalizedAbsoluteValue_laurentSeries_zmod_one
    [MeasurableSpace ((ZMod p)⸨X⸩)ˣ] [BorelSpace ((ZMod p)⸨X⸩)ˣ] :
    ∫ u in integralUnitsLocus ((ZMod p)⸨X⸩),
      ((normalizedAbsoluteValue ((ZMod p)⸨X⸩) u : ℝ) : ℂ) ^ (1 : ℂ)
        ∂(localMulHaar ((ZMod p)⸨X⸩)) = (p : ℂ) / ((p : ℂ) - 1) := by
  rw [setIntegral_cpow_normalizedAbsoluteValue (by simp : (0 : ℝ) < (1 : ℂ).re),
    localEulerFactor_laurentSeries_zmod, Complex.cpow_neg_one, inv_one_sub_prime_inv_eq_div p]

/-- Additive Igusa--Tate integral on $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$ at $s = 1$: equals $1$. -/
theorem setIntegral_igusa_laurentSeries_zmod_one
    [MeasurableSpace ((ZMod p)⸨X⸩)] [BorelSpace ((ZMod p)⸨X⸩)] :
    ∫ x in (𝒪[(ZMod p)⸨X⸩] : Set ((ZMod p)⸨X⸩)) \ {0},
      ((normalizedAbsoluteValue ((ZMod p)⸨X⸩) x : ℝ) : ℂ) ^ ((1 : ℂ) - 1)
        ∂(localAddHaar ((ZMod p)⸨X⸩)) = 1 := by
  rw [setIntegral_cpow_sub_one_normalizedAbsoluteValue (by simp : (0 : ℝ) < (1 : ℂ).re),
    LaurentSeries.natCard_residueField, Nat.card_zmod, localEulerFactor_laurentSeries_zmod,
    Complex.cpow_neg_one, mul_inv_cancel₀ (one_sub_prime_inv_ne_zero p)]

/-- Active non-vacuity and non-tautology witnesses on both $\mathbb{Q}_2$ and
$(\mathbb{Z}/2\mathbb{Z})(\!(X)\!)$: exhibits `Nontrivial`, membership and non-membership in
`integralUnitsLocus`, integrability at $s = 1$ (evaluating to $2$), and non-integrability at
$s = 0$. -/
theorem exists_nontrivial_zeta_witnesses_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
    have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
    let _ : MeasurableSpace ((ZMod 2)⸨X⸩)ˣ := borel ((ZMod 2)⸨X⸩)ˣ
    have _ : BorelSpace ((ZMod 2)⸨X⸩)ˣ := ⟨rfl⟩
    Nontrivial ℚ_[2] ∧ Nontrivial ((ZMod 2)⸨X⸩) ∧
      (∃ u : ℚ_[2]ˣ, u ∈ integralUnitsLocus ℚ_[2]) ∧
      (∃ u : ℚ_[2]ˣ, u ∉ integralUnitsLocus ℚ_[2]) ∧
      (∃ u : ((ZMod 2)⸨X⸩)ˣ, u ∉ integralUnitsLocus ((ZMod 2)⸨X⸩)) ∧
      IntegrableOn (fun u : ℚ_[2]ˣ ↦ ((normalizedAbsoluteValue ℚ_[2] u : ℝ) : ℂ) ^ (1 : ℂ))
        (integralUnitsLocus ℚ_[2]) (localMulHaar ℚ_[2]) ∧
      ¬ IntegrableOn (fun u : ℚ_[2]ˣ ↦ ((normalizedAbsoluteValue ℚ_[2] u : ℝ) : ℂ) ^ (0 : ℂ))
        (integralUnitsLocus ℚ_[2]) (localMulHaar ℚ_[2]) ∧
      ∫ u in integralUnitsLocus ℚ_[2],
        ((normalizedAbsoluteValue ℚ_[2] u : ℝ) : ℂ) ^ (1 : ℂ) ∂(localMulHaar ℚ_[2]) = 2 ∧
      ∫ u in integralUnitsLocus ((ZMod 2)⸨X⸩),
        ((normalizedAbsoluteValue ((ZMod 2)⸨X⸩) u : ℝ) : ℂ) ^ (1 : ℂ)
          ∂(localMulHaar ((ZMod 2)⸨X⸩)) = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ; have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
  let _ : MeasurableSpace ((ZMod 2)⸨X⸩)ˣ := borel ((ZMod 2)⸨X⸩)ˣ
  have _ : BorelSpace ((ZMod 2)⸨X⸩)ˣ := ⟨rfl⟩
  obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := (ZMod 2)⸨X⸩) (.ofAdd (-1))
  refine ⟨inferInstance, inferInstance, ⟨1, by simp⟩,
    ⟨(Units.mk0 (2 : ℚ_[2]) two_ne_zero)⁻¹, ?_⟩, ⟨ϖ, by simp [hϖ]⟩,
    (integrableOn_cpow_normalizedAbsoluteValue_iff _).mpr (by simp),
    mt (integrableOn_cpow_normalizedAbsoluteValue_iff _).mp (by simp), ?_, ?_⟩
  · have h2 := _root_.Padic.toAdd_normalizedValuation_mk0_natCast_pow 2 1 (by norm_num)
    rw [mem_integralUnitsLocus_iff, map_inv, toAdd_inv]; simp only [Nat.cast_ofNat, pow_one] at h2
    omega
  · rw [setIntegral_cpow_normalizedAbsoluteValue_padic_one 2]; norm_num
  · rw [setIntegral_cpow_normalizedAbsoluteValue_laurentSeries_zmod_one 2]; norm_num
end ConcreteEvaluations
end TauCeti
