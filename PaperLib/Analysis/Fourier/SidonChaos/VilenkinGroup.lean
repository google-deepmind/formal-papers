module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.MeasureTheory.Integral.Pi

/-!
# The `p`-adic Vilenkin Group, Haar Product Measure, Characters, and Base-`p` Bridge

This module formalizes the `p`-adic Vilenkin group `G_p = ℕ → ZMod p`, its normalized Haar
probability measure realized as the infinite product measure of the uniform distribution on
`ZMod p`, the coordinate and Paley-enumerated Vilenkin--Crestenson characters, and the
measure-preserving base-`p` evaluation bridge to `[0, 1)`.

## Main declarations

- `MeasureTheory.VilenkinGroup`: the `p`-adic Vilenkin group `ℕ → ZMod p`.
- `MeasureTheory.uniformZModMeasure`, `MeasureTheory.vilenkinHaar`: uniform probability measure on
  `ZMod p` and the infinite-product Haar probability measure on `VilenkinGroup p`.
- `MeasureTheory.vilenkinHaar_eq_addHaar`, `MeasureTheory.vilenkinHaar_eq_haarProb`,
  `MeasureTheory.integral_prod_vilenkinHaar`: uniqueness of normalized Haar measure and
  factorization of finite-coordinate product integrals.
- `MeasureTheory.vilenkinCoordCircle`, `MeasureTheory.vilenkinDualCoord`,
  `MeasureTheory.vilenkinCoordChar`, `MeasureTheory.vilenkinDualChar`,
  `MeasureTheory.vilenkinChar`: coordinate and Paley-enumerated Vilenkin--Crestenson characters.
- `MeasureTheory.exists_bound_continuous_addChar`, `MeasureTheory.exists_vilenkinDualChar_eq`,
  `MeasureTheory.vilenkinDualChar_injective`: finite-coordinate dependence and classification of
  continuous characters on `VilenkinGroup p`.
- `MeasureTheory.vilenkinToUnit`, `MeasureTheory.measurePreserving_vilenkinToUnit`,
  `MeasureTheory.vilenkinChar_eq_walsh_ae`, `MeasureTheory.vilenkinCharPoly`,
  `MeasureTheory.eLpNormEssSup_walsh_sum_eq_vilenkin`: base-`p` measure-preserving bridge to
  `[0, 1)` and essential supremum transfer for Walsh polynomials.

## References

* Anna Kazakova, *Sidon-type inequalities for $p$-adic analogues of Rademacher chaos*,
  arXiv:2604.27181 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace MeasureTheory

/-! ### 1. The Vilenkin Group and Infinite-Product Haar Measure -/

/-- The `p`-adic Vilenkin group `G_p = ℕ → ZMod p`, equipped with coordinatewise addition, the
product topology, and the Borel `σ`-algebra. -/
abbrev VilenkinGroup (p : ℕ) := ℕ → ZMod p

/-- The uniform probability measure on `ZMod p`, given by `p⁻¹ • Measure.count`. -/
noncomputable def uniformZModMeasure (p : ℕ) : Measure (ZMod p) :=
  ((p : ℝ≥0∞)⁻¹) • Measure.count

lemma uniformZModMeasure_def (p : ℕ) :
    uniformZModMeasure p = ((p : ℝ≥0∞)⁻¹) • Measure.count :=
  rfl

@[simp, grind =]
lemma uniformZModMeasure_apply (p : ℕ) (s : Set (ZMod p)) :
    uniformZModMeasure p s = (p : ℝ≥0∞)⁻¹ * s.encard := by
  simp [uniformZModMeasure, Measure.count_apply]

/-- `uniformZModMeasure p` is a probability measure whenever `p ≠ 0`. -/
instance isProbabilityMeasure_uniformZModMeasure (p : ℕ) [NeZero p] :
    IsProbabilityMeasure (uniformZModMeasure p) where
  measure_univ := by
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
    rw [uniformZModMeasure, smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, ZMod.card, ENNReal.inv_mul_cancel hp0 hptop]

/-- `uniformZModMeasure p` is invariant under left addition on `ZMod p`. -/
instance isAddLeftInvariant_uniformZModMeasure (p : ℕ) :
    (uniformZModMeasure p).IsAddLeftInvariant where
  map_add_left_eq_self a := by
    ext s _
    rw [Measure.map_apply (measurable_const_add a) (DiscreteMeasurableSpace.forall_measurableSet s),
      uniformZModMeasure_apply, uniformZModMeasure_apply]
    congr 1
    have hpre : ((a + ·) ⁻¹' s) = Equiv.addLeft (-a) '' s := by
      ext x
      simp [Equiv.addLeft]
    rw [hpre, (Equiv.addLeft (-a)).injective.encard_image]

/-- Integration against `uniformZModMeasure p` equals averaging over `ZMod p`. -/
lemma integral_uniformZModMeasure {p : ℕ} [NeZero p] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ZMod p → E) :
    ∫ a, f a ∂(uniformZModMeasure p) = (p : ℝ)⁻¹ • ∑ a : ZMod p, f a := by
  rw [uniformZModMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Complex-scalar form of integration against `uniformZModMeasure p`. -/
lemma integral_uniformZModMeasure_complex {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    ∫ a, f a ∂(uniformZModMeasure p) = (p : ℂ)⁻¹ * ∑ a : ZMod p, f a := by
  rw [integral_uniformZModMeasure, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The canonical Haar probability measure on `VilenkinGroup p`, constructed as the infinite product
of `uniformZModMeasure p`. -/
noncomputable def vilenkinHaar (p : ℕ) : Measure (VilenkinGroup p) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformZModMeasure p)

lemma vilenkinHaar_def (p : ℕ) :
    vilenkinHaar p = Measure.infinitePi (fun _ : ℕ ↦ uniformZModMeasure p) :=
  rfl

/-- `vilenkinHaar p` is a probability measure. -/
instance isProbabilityMeasure_vilenkinHaar (p : ℕ) [NeZero p] :
    IsProbabilityMeasure (vilenkinHaar p) := by
  rw [vilenkinHaar_def]
  infer_instance

/-- `vilenkinHaar p` is invariant under translation on `VilenkinGroup p`. -/
instance isAddLeftInvariant_vilenkinHaar (p : ℕ) [NeZero p] :
    (vilenkinHaar p).IsAddLeftInvariant where
  map_add_left_eq_self h := by
    rw [vilenkinHaar_def]
    have hmap : Measure.map (h + ·) (Measure.infinitePi (fun _ : ℕ ↦ uniformZModMeasure p)) =
        Measure.map (fun (g : VilenkinGroup p) (k : ℕ) ↦ (h k + g k))
          (Measure.infinitePi (fun _ : ℕ ↦ uniformZModMeasure p)) := rfl
    rw [hmap, Measure.infinitePi_map_pi (fun _ : ℕ ↦ uniformZModMeasure p)
      fun k ↦ measurable_const_add (h k)]
    congr 1
    funext k
    exact Measure.IsAddLeftInvariant.map_add_left_eq_self (h k)

/-- `vilenkinHaar p` assigns positive measure to every nonempty open subset of `VilenkinGroup p`. -/
instance isOpenPosMeasure_vilenkinHaar (p : ℕ) [NeZero p] :
    (vilenkinHaar p).IsOpenPosMeasure where
  open_pos U hU hUne := by
    obtain ⟨g, hgU⟩ := hUne
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu, hIU⟩ := hU g hgU
    have hpos_pi : 0 < vilenkinHaar p (Set.pi (I : Set ℕ) u) := by
      rw [vilenkinHaar_def, Measure.infinitePi_pi (fun _ : ℕ ↦ uniformZModMeasure p)
        fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _]
      rw [CanonicallyOrderedAdd.prod_pos]
      intro k hk
      have hmem : {g k} ⊆ u k := Set.singleton_subset_iff.mpr (hu k hk).2
      refine lt_of_lt_of_le ?_ (measure_mono hmem)
      rw [uniformZModMeasure_apply, Set.encard_singleton]
      simp [ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top p)]
    exact (hpos_pi.trans_le (measure_mono hIU)).ne'

/-- `vilenkinHaar p` is an additive Haar measure on `VilenkinGroup p`. -/
instance isAddHaarMeasure_vilenkinHaar (p : ℕ) [NeZero p] :
    (vilenkinHaar p).IsAddHaarMeasure where

/-- By Haar uniqueness on the compact group `VilenkinGroup p`, `vilenkinHaar p` coincides with any
additive Haar probability measure on `VilenkinGroup p`. -/
theorem vilenkinHaar_eq_addHaar {p : ℕ} [NeZero p] (μ : Measure (VilenkinGroup p))
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] :
    vilenkinHaar p = μ :=
  Measure.isAddLeftInvariant_eq_of_measure_univ_eq (vilenkinHaar p) μ (by simp)

/-- `vilenkinHaar p` agrees with the normalized Haar probability measure `TauCeti.haarProb` on
`Multiplicative (VilenkinGroup p)`. -/
theorem vilenkinHaar_eq_haarProb (p : ℕ) [NeZero p] :
    (vilenkinHaar p : Measure (Multiplicative (VilenkinGroup p))) =
      TauCeti.haarProb (Multiplicative (VilenkinGroup p)) := by
  let μ : Measure (Multiplicative (VilenkinGroup p)) := vilenkinHaar p
  let ν : Measure (Multiplicative (VilenkinGroup p)) :=
    TauCeti.haarProb (Multiplicative (VilenkinGroup p))
  have h1 : μ.IsMulLeftInvariant :=
    TauCeti.instIsMulLeftInvariantMultiplicative (vilenkinHaar p)
  have h2 : ν.IsHaarMeasure := TauCeti.isHaarMeasure_haarProb _
  have h3 : IsFiniteMeasure ν := ⟨by
    have huniv : ν Set.univ = 1 := @measure_univ _ _ ν (TauCeti.isProbabilityMeasure_haarProb _)
    rw [huniv]
    exact ENNReal.one_lt_top⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ ν (by
    change vilenkinHaar p Set.univ = ν Set.univ
    rw [measure_univ, @measure_univ _ _ ν (TauCeti.isProbabilityMeasure_haarProb _)])

private lemma integral_prod_vilenkinHaar_rclike {p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (M : ℕ) (φ : ℕ → ZMod p → 𝕜) :
    ∫ g, (∏ k ∈ Finset.range M, φ k (g k)) ∂(vilenkinHaar p) =
      ∏ k ∈ Finset.range M, ((p : 𝕜)⁻¹ * ∑ a : ZMod p, φ k a) := by
  let s : Finset ℕ := Finset.range M
  let F : (Π _ : s, ZMod p) → 𝕜 := fun y ↦ ∏ k : s, φ k.val (y k)
  have hF_meas : AEStronglyMeasurable F (Measure.pi fun _ : s ↦ uniformZModMeasure p) :=
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
  have hcomp : (fun g : VilenkinGroup p ↦ ∏ k ∈ Finset.range M, φ k (g k)) =
      fun g ↦ F (s.restrict g) := by
    ext g
    exact (Finset.prod_coe_sort s (fun k ↦ φ k (g k))).symm
  rw [hcomp, vilenkinHaar_def, MeasureTheory.integral_restrict_infinitePi _ hF_meas]
  dsimp only [F]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun (k : s) (a : ZMod p) ↦ φ k.val a),
    Finset.prod_coe_sort s (fun k ↦ ∫ x, φ k x ∂uniformZModMeasure p)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [uniformZModMeasure, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]

/-- Finite-coordinate product factorization of `vilenkinHaar` integrals for `ℂ`-valued factors. -/
theorem integral_prod_vilenkinHaar {p : ℕ} [NeZero p] (M : ℕ) (φ : ℕ → ZMod p → ℂ) :
    ∫ g, (∏ k ∈ Finset.range M, φ k (g k)) ∂(vilenkinHaar p) =
      ∏ k ∈ Finset.range M, ((p : ℂ)⁻¹ * ∑ a : ZMod p, φ k a) :=
  integral_prod_vilenkinHaar_rclike M φ

/-- Finite-coordinate product factorization of `vilenkinHaar` integrals for `ℝ`-valued factors. -/
theorem integral_prod_vilenkinHaar_real {p : ℕ} [NeZero p] (M : ℕ) (φ : ℕ → ZMod p → ℝ) :
    ∫ g, (∏ k ∈ Finset.range M, φ k (g k)) ∂(vilenkinHaar p) =
      ∏ k ∈ Finset.range M, ((p : ℝ)⁻¹ * ∑ a : ZMod p, φ k a) :=
  integral_prod_vilenkinHaar_rclike M φ

/-! ### 2. Coordinate and Paley-Enumerated Vilenkin--Crestenson Characters -/

/-- The `k`-th coordinate character of `VilenkinGroup p` valued in `Circle`. -/
noncomputable def vilenkinCoordCircle (p k : ℕ) [NeZero p] : AddChar (VilenkinGroup p) Circle where
  toFun g := Circle.exp (2 * Real.pi * ((g k).val : ℝ) / p)
  map_zero_eq_one' := by simp
  map_add_eq_mul' g₁ g₂ := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    let q : ℕ := ((g₁ k).val + (g₂ k).val) / p
    have hdiv : ((g₁ k).val : ℝ) + ((g₂ k).val : ℝ) =
        (q : ℝ) * (p : ℝ) + (((g₁ k + g₂ k).val : ℕ) : ℝ) := by
      have hnat : (g₁ k).val + (g₂ k).val = p * q + (g₁ k + g₂ k).val := by
        rw [ZMod.val_add]
        exact (Nat.div_add_mod ((g₁ k).val + (g₂ k).val) p).symm
      exact_mod_cast (by linarith : (g₁ k).val + (g₂ k).val = q * p + (g₁ k + g₂ k).val)
    have harg : 2 * Real.pi * (((g₁ + g₂) k).val : ℝ) / p =
        (2 * Real.pi * ((g₁ k).val : ℝ) / p + 2 * Real.pi * ((g₂ k).val : ℝ) / p) -
          (q : ℤ) * (2 * Real.pi) := by
      change 2 * Real.pi * (((g₁ k + g₂ k).val : ℕ) : ℝ) / p = _
      have hsub : (((g₁ k + g₂ k).val : ℕ) : ℝ) =
          ((g₁ k).val : ℝ) + ((g₂ k).val : ℝ) - (q : ℝ) * (p : ℝ) := by linarith
      rw [hsub]
      field_simp [hp0]
      push_cast
      ring
    rw [harg, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_add]

lemma vilenkinCoordCircle_def (p k : ℕ) [NeZero p] (g : VilenkinGroup p) :
    vilenkinCoordCircle p k g = Circle.exp (2 * Real.pi * ((g k).val : ℝ) / p) :=
  rfl

@[simp, grind =]
lemma vilenkinCoordCircle_apply (p k : ℕ) [NeZero p] (g : VilenkinGroup p) :
    vilenkinCoordCircle p k g = Circle.exp (2 * Real.pi * ((g k).val : ℝ) / p) :=
  rfl

/-- Each coordinate character `vilenkinCoordCircle p k` is continuous on `VilenkinGroup p`. -/
@[continuity, fun_prop]
lemma continuous_vilenkinCoordCircle (p k : ℕ) [NeZero p] :
    Continuous (vilenkinCoordCircle p k) := by
  have hcomp : (vilenkinCoordCircle p k : VilenkinGroup p → Circle) =
      (fun a : ZMod p ↦ Circle.exp (2 * Real.pi * (a.val : ℝ) / p)) ∘ (fun g ↦ g k) := rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_apply k)

/-- The `k`-th coordinate character as an element of
`Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))`. -/
noncomputable def vilenkinDualCoord (p k : ℕ) [NeZero p] :
    Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) :=
  Additive.ofMul
    { toMonoidHom := (vilenkinCoordCircle p k).toMonoidHom
      continuous_toFun := continuous_vilenkinCoordCircle p k }

lemma vilenkinDualCoord_def (p k : ℕ) [NeZero p] :
    vilenkinDualCoord p k = Additive.ofMul
      { toMonoidHom := (vilenkinCoordCircle p k).toMonoidHom
        continuous_toFun := continuous_vilenkinCoordCircle p k } :=
  rfl

/-- The `k`-th complex-valued coordinate character `χ_k(g) = exp(2πi val(g_k) / p)`. -/
noncomputable def vilenkinCoordChar (p k : ℕ) (g : VilenkinGroup p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((g k).val : ℂ) / (p : ℂ))

lemma vilenkinCoordChar_def (p k : ℕ) (g : VilenkinGroup p) :
    vilenkinCoordChar p k g = Complex.exp (2 * Real.pi * Complex.I * ((g k).val : ℂ) / (p : ℂ)) :=
  rfl

/-- Relation between `vilenkinCoordChar` and `QMC.walshRoot`. -/
lemma vilenkinCoordChar_eq_walshRoot_pow (p k : ℕ) (g : VilenkinGroup p) :
    vilenkinCoordChar p k g = QMC.walshRoot p ^ (g k).val := by
  rw [vilenkinCoordChar, QMC.walshRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- Every coordinate character takes values on the unit circle. -/
lemma norm_vilenkinCoordChar (p k : ℕ) (g : VilenkinGroup p) :
    ‖vilenkinCoordChar p k g‖ = 1 := by
  rw [vilenkinCoordChar_eq_walshRoot_pow, norm_pow, QMC.norm_walshRoot, one_pow]

/-- Every coordinate character `vilenkinCoordChar p k` is continuous. -/
@[continuity, fun_prop]
lemma continuous_vilenkinCoordChar (p k : ℕ) : Continuous (vilenkinCoordChar p k) := by
  have hcomp : vilenkinCoordChar p k =
      (fun a : ZMod p ↦ Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))) ∘
        (fun g ↦ g k) := rfl
  rw [hcomp]
  exact continuous_of_discreteTopology.comp (continuous_apply k)

@[simp, grind =]
lemma vilenkinDualCoord_apply (p k : ℕ) [NeZero p] (g : VilenkinGroup p) :
    ((Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g) : Circle) : ℂ) =
      vilenkinCoordChar p k g := by
  change ((vilenkinCoordCircle p k g : Circle) : ℂ) = _
  rw [vilenkinCoordCircle_apply, Circle.coe_exp, vilenkinCoordChar]
  congr 1
  push_cast
  ring

/-- Every coordinate character evaluates to `1` at the identity `0 : VilenkinGroup p`. -/
lemma vilenkinCoordChar_zero (p k : ℕ) : vilenkinCoordChar p k 0 = 1 := by
  simp [vilenkinCoordChar]

/-- Additivity-to-multiplicativity of coordinate characters `vilenkinCoordChar p k`. -/
lemma vilenkinCoordChar_add {p : ℕ} [NeZero p] (k : ℕ) (g h : VilenkinGroup p) :
    vilenkinCoordChar p k (g + h) = vilenkinCoordChar p k g * vilenkinCoordChar p k h := by
  rw [← vilenkinDualCoord_apply p k (g + h), ← vilenkinDualCoord_apply p k g,
    ← vilenkinDualCoord_apply p k h]
  have hmul : Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd (g + h)) =
      Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g) *
        Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd h) := by
    rw [ofAdd_add, map_mul]
  rw [hmul, Circle.coe_mul]

/-- Every coordinate character takes values in the `p`-th roots of unity. -/
lemma vilenkinCoordChar_pow_self {p : ℕ} [NeZero p] (k : ℕ) (g : VilenkinGroup p) :
    vilenkinCoordChar p k g ^ p = 1 := by
  rw [vilenkinCoordChar_eq_walshRoot_pow, ← pow_mul, mul_comm, pow_mul,
    QMC.walshRoot_pow_self (Nat.pos_of_ne_zero (NeZero.ne p)), one_pow]

/-- Complex conjugation of a coordinate character corresponds to negation on `VilenkinGroup p`. -/
lemma star_vilenkinCoordChar {p : ℕ} [NeZero p] (k : ℕ) (g : VilenkinGroup p) :
    star (vilenkinCoordChar p k g) = vilenkinCoordChar p k (-g) := by
  rw [← vilenkinDualCoord_apply p k g, ← vilenkinDualCoord_apply p k (-g)]
  let z : Circle := Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g)
  have hinv : z⁻¹ = Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd (-g)) := by
    dsimp only [z]
    rw [ofAdd_neg, map_inv]
  rw [← hinv]
  exact (Circle.coe_inv_eq_conj z).symm

/-- The `n`-th Paley-enumerated Vilenkin--Crestenson character in
`Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))`. -/
noncomputable def vilenkinDualChar (p n : ℕ) [NeZero p] :
    Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) :=
  ∑ k ∈ QMC.nonzeroDigitPositions p n, QMC.digit p n k • vilenkinDualCoord p k

lemma vilenkinDualChar_def (p n : ℕ) [NeZero p] :
    vilenkinDualChar p n =
      ∑ k ∈ QMC.nonzeroDigitPositions p n, QMC.digit p n k • vilenkinDualCoord p k :=
  rfl

@[simp, grind =]
lemma vilenkinDualChar_zero (p : ℕ) [NeZero p] : vilenkinDualChar p 0 = 0 := by
  simp [vilenkinDualChar]

/-- The `n`-th complex-valued Vilenkin--Crestenson character
`W_n(g) = ∏ k, χ_k(g) ^ d_k(n)`. -/
noncomputable def vilenkinChar (p n : ℕ) (g : VilenkinGroup p) : ℂ :=
  ∏ k ∈ QMC.nonzeroDigitPositions p n, vilenkinCoordChar p k g ^ QMC.digit p n k

lemma vilenkinChar_def (p n : ℕ) (g : VilenkinGroup p) :
    vilenkinChar p n g =
      ∏ k ∈ QMC.nonzeroDigitPositions p n, vilenkinCoordChar p k g ^ QMC.digit p n k :=
  rfl

@[simp, grind =]
lemma vilenkinDualChar_apply (p n : ℕ) [NeZero p] (g : VilenkinGroup p) :
    ((Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd g) : Circle) : ℂ) =
      vilenkinChar p n g := by
  let evalHom : PontryaginDual (Multiplicative (VilenkinGroup p)) →* Circle :=
    { toFun := fun χ ↦ χ (Multiplicative.ofAdd g)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hprod : Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd g) =
      ∏ k ∈ QMC.nonzeroDigitPositions p n,
        Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g) ^ QMC.digit p n k := by
    change evalHom (Additive.toMul (vilenkinDualChar p n)) = _
    rw [vilenkinDualChar, toMul_sum, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [toMul_nsmul, map_pow]
    rfl
  calc ((Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd g) : Circle) : ℂ)
      = Circle.coeHom (∏ k ∈ QMC.nonzeroDigitPositions p n,
          Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g) ^ QMC.digit p n k) :=
        congrArg Circle.coeHom hprod
    _ = ∏ k ∈ QMC.nonzeroDigitPositions p n,
          Circle.coeHom (Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g)) ^
            QMC.digit p n k := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k _ ↦ map_pow Circle.coeHom _ _
    _ = vilenkinChar p n g := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hcoe_k :
            Circle.coeHom (Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g)) =
              ((Additive.toMul (vilenkinDualCoord p k) (Multiplicative.ofAdd g) : Circle) : ℂ) :=
          rfl
        rw [hcoe_k, vilenkinDualCoord_apply]

/-- Every Vilenkin--Crestenson character takes values on the unit circle. -/
lemma norm_vilenkinChar (p n : ℕ) (g : VilenkinGroup p) : ‖vilenkinChar p n g‖ = 1 := by
  rw [vilenkinChar, norm_prod]
  exact Finset.prod_eq_one fun k _ ↦ by rw [norm_pow, norm_vilenkinCoordChar, one_pow]

/-- Every Vilenkin--Crestenson character `vilenkinChar p n` is continuous. -/
@[continuity, fun_prop]
lemma continuous_vilenkinChar (p n : ℕ) : Continuous (vilenkinChar p n) :=
  continuous_finsetProd _ fun k _ ↦ (continuous_vilenkinCoordChar p k).pow _

@[simp, grind =]
lemma vilenkinChar_zero (p : ℕ) (g : VilenkinGroup p) : vilenkinChar p 0 g = 1 := by
  simp [vilenkinChar]

/-- Expansion of `vilenkinChar p n g` as a full product over `Finset.range M` whenever
`QMC.digitLen p n ≤ M`. -/
lemma vilenkinChar_eq_prod_of_le {p n M : ℕ} (hp : 1 < p) (hM : QMC.digitLen p n ≤ M)
    (g : VilenkinGroup p) :
    vilenkinChar p n g =
      ∏ k ∈ Finset.range M, vilenkinCoordChar p k g ^ QMC.digit p n k := by
  rw [vilenkinChar]
  refine Finset.prod_subset ?_ fun k hk hknot ↦ ?_
  · intro k hk
    rw [QMC.nonzeroDigitPositions_def, Finset.mem_filter] at hk
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hk.1).trans_le hM)
  · rw [QMC.mem_nonzeroDigitPositions hp] at hknot
    push Not at hknot
    rw [hknot, pow_zero]

/-- Single-digit Vilenkin--Crestenson character identity `W_{l p^k}(g) = χ_k(g)^l` for `l < p`. -/
lemma vilenkinChar_mul_pow {p k l : ℕ} (hp : 1 < p) (hl : l < p) (g : VilenkinGroup p) :
    vilenkinChar p (l * p ^ k) g = vilenkinCoordChar p k g ^ l := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  · have hM : QMC.digitLen p (l * p ^ k) ≤ k + 1 := by
      refine QMC.digitLen_le_of_lt_pow ?_
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hl (pow_pos (by omega) k)
    rw [vilenkinChar_eq_prod_of_le hp hM, Finset.prod_eq_single k]
    · rw [QMC.digit_mul_pow (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl k)),
        Nat.sub_self, QMC.digit_def, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hl]
    · intro j _ hjk
      rw [QMC.digit_mul_pow (by omega)]
      split_ifs with hlt
      · rw [pow_zero]
      · have hjk' : 1 ≤ j - k := by omega
        have hltp : l < p ^ (j - k) := hl.trans_le (Nat.le_self_pow (by omega) p)
        rw [QMC.digit_eq_zero_of_lt hltp, pow_zero]
    · intro hk
      exfalso
      exact hk (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- Additivity-to-multiplicativity of Vilenkin--Crestenson characters `vilenkinChar p n`. -/
lemma vilenkinChar_add {p : ℕ} [NeZero p] (n : ℕ) (g h : VilenkinGroup p) :
    vilenkinChar p n (g + h) = vilenkinChar p n g * vilenkinChar p n h := by
  rw [← vilenkinDualChar_apply p n (g + h), ← vilenkinDualChar_apply p n g,
    ← vilenkinDualChar_apply p n h]
  have hmul : Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd (g + h)) =
      Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd g) *
        Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd h) := by
    rw [ofAdd_add, map_mul]
  rw [hmul, Circle.coe_mul]

/-- Complex conjugation of a Vilenkin--Crestenson character corresponds to negation on
`VilenkinGroup p`. -/
lemma star_vilenkinChar {p : ℕ} [NeZero p] (n : ℕ) (g : VilenkinGroup p) :
    star (vilenkinChar p n g) = vilenkinChar p n (-g) := by
  rw [← vilenkinDualChar_apply p n g, ← vilenkinDualChar_apply p n (-g)]
  let z : Circle := Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd g)
  have hinv : z⁻¹ = Additive.toMul (vilenkinDualChar p n) (Multiplicative.ofAdd (-g)) := by
    dsimp only [z]
    rw [ofAdd_neg, map_inv]
  rw [← hinv]
  exact (Circle.coe_inv_eq_conj z).symm

/-- Any continuous character on `VilenkinGroup p` depends on only finitely many coordinates. -/
theorem exists_bound_continuous_addChar {p : ℕ}
    (γ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))) :
    ∃ M : ℕ, ∀ g h : VilenkinGroup p, (∀ k < M, g k = h k) →
      Additive.toMul γ (Multiplicative.ofAdd g) =
        Additive.toMul γ (Multiplicative.ofAdd h) := by
  let χ : PontryaginDual (Multiplicative (VilenkinGroup p)) := Additive.toMul γ
  let V : Set (VilenkinGroup p) :=
    {g : VilenkinGroup p | χ (Multiplicative.ofAdd g) ∈ Circle.centeredArc (Real.pi / 2)}
  have hV_open : IsOpen V :=
    (Circle.isOpen_centeredArc (Real.pi / 2)).preimage (ContinuousMapClass.map_continuous χ)
  have h0V : (0 : VilenkinGroup p) ∈ V := by
    simp only [V, Set.mem_ofPred_eq, ofAdd_zero, map_one]
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨I, u, hu, hIV⟩ := (isOpen_pi_iff.mp hV_open) 0 h0V
  let M : ℕ := I.sup Nat.succ
  have hzero : ∀ d : VilenkinGroup p, (∀ k < M, d k = 0) → χ (Multiplicative.ofAdd d) = 1 := by
    intro d hd
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n hn ↦ ?_
    have hnd_mem : n • d ∈ Set.pi (I : Set ℕ) u := by
      intro k hk
      have hkM : k < M := lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := Nat.succ) hk)
      change (n • d) k ∈ u k
      rw [Pi.smul_apply, hd k hkM, smul_zero]
      exact (hu k hk).2
    have hndV := hIV hnd_mem
    simp only [V, Set.mem_ofPred_eq] at hndV
    rw [ofAdd_nsmul, map_pow] at hndV
    exact hndV
  refine ⟨M, fun g h hgh ↦ ?_⟩
  have hdiff : ∀ k < M, (g - h) k = 0 := fun k hk ↦ by
    rw [Pi.sub_apply, hgh k hk, sub_self]
  have h1 := hzero (g - h) hdiff
  rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

/-- Every continuous character on `VilenkinGroup p` (`1 < p`) equals `vilenkinDualChar p n` for
some `n : ℕ`. -/
theorem exists_vilenkinDualChar_eq {p : ℕ} [NeZero p] (hp : 1 < p)
    (γ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p)))) :
    ∃ n : ℕ, γ = vilenkinDualChar p n := by
  obtain ⟨M, hM⟩ := exists_bound_continuous_addChar γ
  let e : ℕ → VilenkinGroup p := fun k ↦ Pi.single k (1 : ZMod p)
  have hek_val : ∀ k : ℕ, (e k k).val = 1 := fun k ↦ by
    simp [e, ZMod.val_one'' (by omega : p ≠ 1)]
  have hdigit : ∀ k : ℕ, ∃ d : ℕ, d < p ∧
      Additive.toMul γ (Multiplicative.ofAdd (e k)) =
        vilenkinCoordCircle p k (e k) ^ d := by
    intro k
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let z : Circle := Additive.toMul γ (Multiplicative.ofAdd (e k))
    have hzp : z ^ p = 1 := by
      change Additive.toMul γ (Multiplicative.ofAdd (e k)) ^ p = 1
      rw [← map_pow, ← ofAdd_nsmul]
      have hpe : p • e k = 0 := by
        ext j
        simp only [e, Pi.smul_apply, Pi.zero_apply]
        by_cases hjk : j = k
        · subst hjk; simp [nsmul_eq_mul]
        · simp [Pi.single_eq_of_ne hjk]
      rw [hpe, ofAdd_zero, map_one]
    have hexp_p : Circle.exp ((p : ℝ) * Complex.arg z) = 1 := by
      rw [Circle.exp_natCast_mul, Circle.exp_arg]
      exact hzp
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp_p
    let d : ℕ := (m.emod p).toNat
    have hd_lt : d < p := by
      have h0 : 0 ≤ m.emod (p : ℤ) := Int.emod_nonneg m (by positivity)
      have hlt : m.emod (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m (by positivity)
      exact Int.ofNat_lt.mp (by simpa [d, Int.toNat_of_nonneg h0] using hlt)
    refine ⟨d, hd_lt, ?_⟩
    have hq_eq : (m : ℝ) = (p : ℝ) * (m / (p : ℤ) : ℤ) + (d : ℝ) := by
      have hint : m = (p : ℤ) * (m / (p : ℤ)) + m.emod p := (Int.mul_ediv_add_emod m p).symm
      have hd_cast : ((d : ℕ) : ℤ) = m.emod p :=
        Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
      exact_mod_cast (by rw [← hd_cast] at hint; exact hint)
    have harg_z : Complex.arg z =
        2 * Real.pi * (d : ℝ) / (p : ℝ) + ((m / (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have hm' : (p : ℝ) * Complex.arg z = (m : ℝ) * (2 * Real.pi) := hm
      rw [hq_eq] at hm'
      field_simp [hp0]
      linarith
    have hek : ((e k k).val : ℝ) = 1 := by exact_mod_cast hek_val k
    calc z = Circle.exp (Complex.arg z) := (Circle.exp_arg z).symm
      _ = Circle.exp (2 * Real.pi * (d : ℝ) / p) := by
          rw [harg_z, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      _ = Circle.exp (d • (2 * Real.pi * ((e k k).val : ℝ) / p)) := by
          rw [hek, nsmul_eq_mul]
          ring_nf
      _ = vilenkinCoordCircle p k (e k) ^ d := by
          rw [Circle.exp_nsmul, vilenkinCoordCircle_apply]
  choose d hd_lt hd_eq using hdigit
  let n : ℕ := ∑ k ∈ Finset.range M, d k * p ^ k
  refine ⟨n, Additive.toMul.injective (PontryaginDual.ext fun x ↦ ?_)⟩
  obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective x
  let g_fin : VilenkinGroup p := ∑ k ∈ Finset.range M, (g k).val • e k
  have hagree : ∀ j < M, g j = g_fin j := fun j hj ↦ by
    simp only [g_fin, Finset.sum_apply, Pi.smul_apply, e]
    rw [Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro k _ hkj
      simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro hj'
      exfalso
      exact hj' (Finset.mem_range.mpr hj)
  have hn_lt : n < p ^ M :=
    QMC.sum_lt_pow_of_digits_lt (by omega) fun k hk ↦ hd_lt k
  have hdig_n : ∀ k < M, QMC.digit p n k = d k := fun k hk ↦
    QMC.digit_sum_mul_pow (by omega) (fun j hj ↦ hd_lt j) hk
  have hM_len : QMC.digitLen p n ≤ M := QMC.digitLen_le_of_lt_pow hn_lt
  have hγ_fin : Additive.toMul γ (Multiplicative.ofAdd g) =
      ∏ k ∈ Finset.range M, (vilenkinCoordCircle p k (e k) ^ d k) ^ (g k).val := by
    rw [hM g g_fin hagree]
    have hofAdd : Multiplicative.ofAdd g_fin =
        ∏ k ∈ Finset.range M, Multiplicative.ofAdd (e k) ^ (g k).val := by
      dsimp only [g_fin]
      rw [ofAdd_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [ofAdd_nsmul]
    rw [hofAdd, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, hd_eq k]
  apply Circle.coe_injective
  have hcoe : ((∏ k ∈ Finset.range M, (vilenkinCoordCircle p k (e k) ^ d k) ^ (g k).val :
      Circle) : ℂ) =
      ∏ k ∈ Finset.range M,
        (Circle.coeHom (vilenkinCoordCircle p k (e k)) ^ d k) ^ (g k).val := by
    change Circle.coeHom (∏ k ∈ Finset.range M, _) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, map_pow]
  rw [hγ_fin, hcoe, vilenkinDualChar_apply, vilenkinChar_eq_prod_of_le hp hM_len]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkM : k < M := Finset.mem_range.mp hk
  have hcoe_k : Circle.coeHom (vilenkinCoordCircle p k (e k)) =
      ((vilenkinCoordCircle p k (e k) : Circle) : ℂ) := rfl
  rw [hcoe_k, vilenkinCoordCircle_apply, Circle.coe_exp, hdig_n k hkM, vilenkinCoordChar]
  have hek : ((e k k).val : ℝ) = 1 := by exact_mod_cast hek_val k
  rw [hek, mul_one]
  push_cast
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- The Paley enumeration `n ↦ vilenkinDualChar p n` is injective for `1 < p`. -/
theorem vilenkinDualChar_injective {p : ℕ} [NeZero p] (hp : 1 < p) :
    Function.Injective (fun n ↦ vilenkinDualChar p n) := by
  intro n₁ n₂ hn
  refine QMC.nat_eq_of_digit_eq hp fun k ↦ ?_
  let e : VilenkinGroup p := Pi.single k (1 : ZMod p)
  have heval : ∀ n : ℕ, vilenkinChar p n e = QMC.walshRoot p ^ QMC.digit p n k := by
    intro n
    let M := max (QMC.digitLen p n) (k + 1)
    have hM : QMC.digitLen p n ≤ M := le_max_left _ _
    have hkM : k ∈ Finset.range M :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
    rw [vilenkinChar_eq_prod_of_le hp hM, Finset.prod_eq_single k]
    · rw [vilenkinCoordChar_eq_walshRoot_pow]
      have hek : (e k).val = 1 := by simp [e, ZMod.val_one'' (by omega : p ≠ 1)]
      rw [hek, pow_one]
    · intro j _ hjk
      have hej : (e j).val = 0 := by simp [e, Pi.single_eq_of_ne hjk]
      rw [vilenkinCoordChar_eq_walshRoot_pow, hej, pow_zero, one_pow]
    · intro hnot; exact absurd hkM hnot
  have hchar_eq : vilenkinChar p n₁ e = vilenkinChar p n₂ e := by
    rw [← vilenkinDualChar_apply p n₁ e, ← vilenkinDualChar_apply p n₂ e]
    exact congrArg
      (fun γ : Additive (PontryaginDual (Multiplicative (VilenkinGroup p))) ↦
        ((Additive.toMul γ (Multiplicative.ofAdd e) : Circle) : ℂ))
      hn
  rw [heval n₁, heval n₂] at hchar_eq
  have hd1 : QMC.digit p n₁ k < p := QMC.digit_lt (by omega) n₁ k
  have hd2 : QMC.digit p n₂ k < p := QMC.digit_lt (by omega) n₂ k
  have hroot_ne : QMC.walshRoot p ≠ 0 := fun h0 ↦ by
    have h1 := QMC.norm_walshRoot p
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : QMC.walshRoot p ^ (QMC.digit p n₂ k - QMC.digit p n₁ k) = 1 := by
      have hadd : QMC.digit p n₁ k + (QMC.digit p n₂ k - QMC.digit p n₁ k) =
          QMC.digit p n₂ k := by omega
      have hpow : QMC.walshRoot p ^ QMC.digit p n₁ k *
          QMC.walshRoot p ^ (QMC.digit p n₂ k - QMC.digit p n₁ k) =
          QMC.walshRoot p ^ QMC.digit p n₁ k * 1 := by
        rw [← pow_add, hadd, mul_one, hchar_eq]
      exact mul_left_cancel₀ (pow_ne_zero _ hroot_ne) hpow
    exact QMC.walshRoot_pow_ne_one (by omega) (by omega) hmul
  · have hmul : QMC.walshRoot p ^ (QMC.digit p n₁ k - QMC.digit p n₂ k) = 1 := by
      have hadd : QMC.digit p n₂ k + (QMC.digit p n₁ k - QMC.digit p n₂ k) =
          QMC.digit p n₁ k := by omega
      have hpow : QMC.walshRoot p ^ QMC.digit p n₂ k *
          QMC.walshRoot p ^ (QMC.digit p n₁ k - QMC.digit p n₂ k) =
          QMC.walshRoot p ^ QMC.digit p n₂ k * 1 := by
        rw [← pow_add, hadd, mul_one, hchar_eq]
      exact mul_left_cancel₀ (pow_ne_zero _ hroot_ne) hpow
    exact QMC.walshRoot_pow_ne_one (by omega) (by omega) hmul

/-- Haar orthogonality for Vilenkin--Crestenson characters on `VilenkinGroup p`. -/
theorem vilenkinChar_orthonormal {p : ℕ} [NeZero p] (hp : 1 < p) (m n : ℕ) :
    ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p) =
      if m = n then 1 else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h1 : (fun g ↦ vilenkinChar p m g * star (vilenkinChar p m g)) = fun _ ↦ (1 : ℂ) := by
      ext g
      rw [Complex.star_def, Complex.mul_conj', norm_vilenkinChar]
      norm_num
    rw [h1, integral_const, measureReal_def, measure_univ]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
    have hne : vilenkinDualChar p m ≠ vilenkinDualChar p n := fun heq ↦
      hmn (vilenkinDualChar_injective hp heq)
    obtain ⟨g₀, hg₀⟩ :
        ∃ g₀ : VilenkinGroup p, vilenkinChar p m g₀ * star (vilenkinChar p n g₀) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne
      refine Additive.toMul.injective (PontryaginDual.ext fun x ↦ ?_)
      obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective x
      have hg1 := hall g
      have hmul : vilenkinChar p m g = vilenkinChar p n g := by
        have hconj : star (vilenkinChar p n g) * vilenkinChar p n g = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_vilenkinChar]
          norm_num
        calc vilenkinChar p m g
            = (vilenkinChar p m g * star (vilenkinChar p n g)) * vilenkinChar p n g := by
              rw [mul_assoc, hconj, mul_one]
          _ = 1 * vilenkinChar p n g := by rw [hg1]
          _ = vilenkinChar p n g := one_mul _
      apply Circle.coe_injective
      rw [vilenkinDualChar_apply, vilenkinDualChar_apply, hmul]
    let c₀ : ℂ := vilenkinChar p m g₀ * star (vilenkinChar p n g₀)
    have hinv := MeasureTheory.integral_add_left_eq_self
      (fun g ↦ vilenkinChar p m g * star (vilenkinChar p n g)) (μ := vilenkinHaar p) g₀
    have hmul_int : ∫ g, vilenkinChar p m (g₀ + g) * star (vilenkinChar p n (g₀ + g))
        ∂(vilenkinHaar p) =
        c₀ * ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p) := by
      simp_rw [vilenkinChar_add, star_mul',
        show ∀ g : VilenkinGroup p,
          (vilenkinChar p m g₀ * vilenkinChar p m g) *
            (star (vilenkinChar p n g₀) * star (vilenkinChar p n g)) =
          c₀ * (vilenkinChar p m g * star (vilenkinChar p n g)) from fun g ↦ by ring]
      exact integral_const_mul _ _
    have hzero : (1 - c₀) *
        ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p) = 0 := by
      calc (1 - c₀) * ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p)
          = ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p) -
              c₀ * ∫ g, vilenkinChar p m g * star (vilenkinChar p n g) ∂(vilenkinHaar p) := by
            ring
        _ = 0 := by rw [← hmul_int, hinv, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (Ne.symm hg₀))

/-! ### 3. Base-`p` Expansion Bridge to `[0, 1)` -/

/-- The base-`p` evaluation map `π_p : G_p → ℝ` given by `∑' k, val(g_k) / p^(k + 1)`. -/
noncomputable def vilenkinToUnit (p : ℕ) (g : VilenkinGroup p) : ℝ :=
  ∑' k : ℕ, ((g k).val : ℝ) / (p : ℝ) ^ (k + 1)

lemma vilenkinToUnit_def (p : ℕ) (g : VilenkinGroup p) :
    vilenkinToUnit p g = ∑' k : ℕ, ((g k).val : ℝ) / (p : ℝ) ^ (k + 1) :=
  rfl

private lemma summable_vilenkinToUnit {p : ℕ} (hp : 1 < p) (g : VilenkinGroup p) :
    Summable fun k : ℕ ↦ ((g k).val : ℝ) / (p : ℝ) ^ (k + 1) := by
  have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  have hgeom : Summable fun k : ℕ ↦ (p : ℝ)⁻¹ ^ k :=
    summable_geometric_of_lt_one hp_inv_nonneg hp_inv_lt
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  have hlt : (g k).val < p := @ZMod.val_lt p ⟨by omega⟩ (g k)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  calc ((g k).val : ℝ) / (p : ℝ) ^ (k + 1)
      ≤ (p : ℝ) / (p : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by positivity)
    _ = (p : ℝ)⁻¹ ^ k := by rw [pow_succ', inv_pow]; field_simp [hppos.ne']

/-- `vilenkinToUnit p` is continuous on `VilenkinGroup p`. -/
@[continuity, fun_prop]
theorem continuous_vilenkinToUnit (p : ℕ) : Continuous (vilenkinToUnit p) := by
  rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp1
  · have hp0' : p = 0 := by omega
    subst hp0'
    have hzero : vilenkinToUnit 0 = 0 := by
      ext g
      simp [vilenkinToUnit]
    rw [hzero]
    exact continuous_const
  · have hzero : vilenkinToUnit 1 = 0 := by
      ext g
      have hval : ∀ k : ℕ, (g k).val = 0 := fun k ↦ Nat.lt_one_iff.mp (ZMod.val_lt (g k))
      simp [vilenkinToUnit, hval]
    rw [hzero]
    exact continuous_const
  · have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1)
    have hgeom : Summable fun k : ℕ ↦ (p : ℝ)⁻¹ ^ k :=
      summable_geometric_of_lt_one hp_inv_nonneg hp_inv_lt
    refine continuous_tsum (fun k ↦ ?_) hgeom fun k g ↦ ?_
    · have hcomp : (fun g : VilenkinGroup p ↦ ((g k).val : ℝ) / (p : ℝ) ^ (k + 1)) =
          (fun a : ZMod p ↦ (a.val : ℝ) / (p : ℝ) ^ (k + 1)) ∘ (fun g ↦ g k) := rfl
      rw [hcomp]
      exact continuous_of_discreteTopology.comp (continuous_apply k)
    · have hlt : (g k).val < p := @ZMod.val_lt p ⟨by omega⟩ (g k)
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((g k).val : ℝ) / (p : ℝ) ^ (k + 1)
          ≤ (p : ℝ) / (p : ℝ) ^ (k + 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by positivity)
        _ = (p : ℝ)⁻¹ ^ k := by rw [pow_succ', inv_pow]; field_simp [hppos.ne']

/-- `vilenkinToUnit p` is Borel measurable on `VilenkinGroup p`. -/
@[fun_prop]
theorem measurable_vilenkinToUnit (p : ℕ) : Measurable (vilenkinToUnit p) := by
  rcases Nat.lt_trichotomy p 1 with hp0 | rfl | hp1
  · have hp0' : p = 0 := by omega
    subst hp0'
    have hzero : vilenkinToUnit 0 = 0 := by ext g; simp [vilenkinToUnit]
    rw [hzero]
    exact measurable_const
  · have hzero : vilenkinToUnit 1 = 0 := by
      ext g
      have hval : ∀ k : ℕ, (g k).val = 0 := fun k ↦ Nat.lt_one_iff.mp (ZMod.val_lt (g k))
      simp [vilenkinToUnit, hval]
    rw [hzero]
    exact measurable_const
  · refine measurable_of_tendsto_metrizable (f := fun N g ↦
        ∑ k ∈ Finset.range N, ((g k).val : ℝ) / (p : ℝ) ^ (k + 1)) ?_ (tendsto_pi_nhds.mpr fun g ↦
        (summable_vilenkinToUnit hp1 g).hasSum.tendsto_sum_nat)
    intro N
    refine Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_
    exact (Measurable.of_discrete (f := fun a : ZMod p ↦ (a.val : ℝ) / (p : ℝ) ^ (k + 1))).comp
      (measurable_pi_apply k)

private lemma tsum_p_minus_one_div_pow {p : ℕ} (hp : 1 < p) (M : ℕ) :
    ∑' k : ℕ, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + M + 1) = 1 / (p : ℝ) ^ M := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hterm : ∀ k : ℕ, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + M + 1) =
      (((p : ℝ) - 1) / (p : ℝ) ^ (M + 1)) * (p : ℝ)⁻¹ ^ k := fun k ↦ by
    rw [hsub, inv_pow, show k + M + 1 = (M + 1) + k by omega, pow_add]
    field_simp [hppos.ne']
  simp_rw [hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))]
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : p ≠ 1))
  have hinv : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    refine inv_eq_of_mul_eq_one_left ?_
    field_simp [hppos.ne', hp1]
  rw [hinv, pow_succ]
  field_simp [hppos.ne', hp1]

/-- For `1 < p`, the base-`p` evaluation map takes values in `[0, 1]`. -/
theorem vilenkinToUnit_mem_Icc {p : ℕ} (hp : 1 < p) (g : VilenkinGroup p) :
    vilenkinToUnit p g ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  have h_ne : NeZero p := ⟨by omega⟩
  have hgeom : Summable fun k : ℕ ↦ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 0 + 1) := by
    have h1 : (fun k : ℕ ↦ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 0 + 1)) =
        fun k : ℕ ↦ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ)⁻¹ ^ k := by
      ext k; rw [add_zero, pow_succ', inv_pow]; field_simp
    rw [h1]
    exact (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))).mul_left _
  calc vilenkinToUnit p g
      ≤ ∑' k : ℕ, ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 0 + 1) := by
        refine (summable_vilenkinToUnit hp g).tsum_le_tsum (fun k ↦ ?_) hgeom
        rw [add_zero]
        gcongr
        exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt (g k))
    _ = 1 := by simpa using tsum_p_minus_one_div_pow hp 0

private lemma val_zmod_neg_one {p : ℕ} (hp : 1 < p) : (-1 : ZMod p).val = p - 1 := by
  have hp0 : NeZero p := ⟨by omega⟩
  have h1 : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega : p ≠ 1)
  have hne : (1 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := congrArg ZMod.val h0
    rw [h1, ZMod.val_zero] at this
    omega
  have hnz : NeZero (1 : ZMod p) := ⟨hne⟩
  have h := ZMod.val_neg_of_ne_zero (1 : ZMod p)
  rwa [h1] at h

private lemma vilenkinToUnit_mem_cell_of_not_eventually {p : ℕ} (hp : 1 < p)
    {g : VilenkinGroup p} (hg : ∀ M : ℕ, ∃ k ≥ M, g k ≠ -1) (M : ℕ) :
    let c := ∑ k ∈ Finset.range M, (g k).val * p ^ (M - 1 - k)
    (c : ℝ) / (p : ℝ) ^ M ≤ vilenkinToUnit p g ∧
      vilenkinToUnit p g < ((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M := by
  intro c
  have h_ne : NeZero p := ⟨by omega⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsplit := (summable_vilenkinToUnit hp g).sum_add_tsum_nat_add M
  rw [← vilenkinToUnit_def] at hsplit
  have hprefix : ∑ k ∈ Finset.range M, ((g k).val : ℝ) / (p : ℝ) ^ (k + 1) =
      (c : ℝ) / (p : ℝ) ^ M := by
    simp only [c, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k < M := Finset.mem_range.mp hk
    have hpow : (p : ℝ) ^ M = (p : ℝ) ^ (k + 1) * (p : ℝ) ^ (M - 1 - k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hppos.ne']
  have htail_nonneg : 0 ≤ ∑' k : ℕ, ((g (k + M)).val : ℝ) / (p : ℝ) ^ (k + M + 1) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_summ : Summable fun k : ℕ ↦ ((g (k + M)).val : ℝ) / (p : ℝ) ^ (k + M + 1) :=
    (summable_nat_add_iff M).mpr (summable_vilenkinToUnit hp g)
  have hgeom_summ : Summable fun k : ℕ ↦ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + M + 1) := by
    have hterm : (fun k : ℕ ↦ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + M + 1)) =
        fun k : ℕ ↦ (((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ (M + 1)) * (p : ℝ)⁻¹ ^ k := by
      ext k; rw [inv_pow, show k + M + 1 = (M + 1) + k by omega, pow_add]; field_simp
    rw [hterm]
    exact (summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))).mul_left _
  obtain ⟨k₀, hk₀M, hk₀ne⟩ := hg M
  have htail_lt : ∑' k : ℕ, ((g (k + M)).val : ℝ) / (p : ℝ) ^ (k + M + 1) <
      1 / (p : ℝ) ^ M := by
    rw [← tsum_p_minus_one_div_pow hp M]
    refine htail_summ.tsum_lt_tsum (fun k ↦ ?_) (i := k₀ - M) ?_ hgeom_summ
    · gcongr
      exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt (g (k + M)))
    · have hk₀_eq : (k₀ - M) + M = k₀ := Nat.sub_add_cancel hk₀M
      rw [hk₀_eq]
      have hval_ne : (g k₀).val ≠ p - 1 := by
        intro heq
        apply hk₀ne
        rw [← ZMod.natCast_zmod_val (g k₀), heq, ← val_zmod_neg_one hp, ZMod.natCast_zmod_val]
      have hlt_p1 : (g k₀).val < p - 1 :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt (ZMod.val_lt (g k₀))) hval_ne
      gcongr
  have hlo : (c : ℝ) / (p : ℝ) ^ M ≤ vilenkinToUnit p g := by
    rw [← hsplit, hprefix]
    linarith
  have hhi : vilenkinToUnit p g < ((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M := by
    rw [← hsplit, hprefix]
    push_cast
    rw [add_div]
    linarith
  exact ⟨hlo, hhi⟩

private lemma sum_range_mul_pow_reflect (a : ℕ → ℕ) (p M : ℕ) :
    ∑ k ∈ Finset.range M, a k * p ^ (M - 1 - k) =
      ∑ j ∈ Finset.range M, a (M - 1 - j) * p ^ j := by
  calc ∑ k ∈ Finset.range M, a k * p ^ (M - 1 - k)
      = ∑ k ∈ Finset.range M, a (M - 1 - (M - 1 - k)) * p ^ (M - 1 - k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))]
    _ = ∑ j ∈ Finset.range M, a (M - 1 - j) * p ^ j :=
        Finset.sum_range_reflect (fun j ↦ a (M - 1 - j) * p ^ j) M

private lemma realDigit_vilenkinToUnit_of_not_eventually {p : ℕ} (hp : 1 < p)
    {g : VilenkinGroup p} (hg : ∀ M : ℕ, ∃ k ≥ M, g k ≠ -1) (a : ℕ) :
    QMC.realDigit p (vilenkinToUnit p g) a = (g a).val := by
  have h_ne : NeZero p := ⟨by omega⟩
  set M := a + 1
  obtain ⟨hlo, hhi⟩ := vilenkinToUnit_mem_cell_of_not_eventually hp hg M
  rw [QMC.realDigit_of_mem_cell hp (Nat.lt_succ_self a) hlo hhi]
  have hidx : a.succ - 1 - a = 0 := by omega
  rw [sum_range_mul_pow_reflect (fun k ↦ (g k).val) p M, hidx, QMC.digit_sum_mul_pow (by omega)
    (fun j _ ↦ ZMod.val_lt (g (M - 1 - j))) (by omega)]
  dsimp only [M]
  rw [show a + 1 - 1 - 0 = a by omega]

private lemma ae_not_eventually_neg_one {p : ℕ} [NeZero p] (hp : 1 < p) :
    ∀ᵐ g ∂(vilenkinHaar p), ∀ M : ℕ, ∃ k ≥ M, g k ≠ -1 := by
  let A : ℕ → Set (VilenkinGroup p) := fun M ↦ {g : VilenkinGroup p | ∀ k ≥ M, g k = -1}
  have hA_null : ∀ M : ℕ, vilenkinHaar p (A M) = 0 := fun M ↦ by
    have hle : ∀ n : ℕ, vilenkinHaar p (A M) ≤ ((p : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
      let cyl : Set (VilenkinGroup p) :=
        Set.pi ((Finset.Ico M (M + n) : Finset ℕ) : Set ℕ) (fun _ ↦ {(-1 : ZMod p)})
      have hsub : A M ⊆ cyl := fun g hg k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact hg k hk.1
      have hcyl : vilenkinHaar p cyl = ((p : ℝ≥0∞)⁻¹) ^ n := by
        rw [vilenkinHaar_def, Measure.infinitePi_pi (fun _ : ℕ ↦ uniformZModMeasure p)
          fun _ _ ↦ measurableSet_singleton _]
        simp [uniformZModMeasure_apply, Nat.card_Ico]
      exact (measure_mono hsub).trans_eq hcyl
    have htend : Tendsto (fun n : ℕ ↦ ((p : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.inv_lt_one.mpr (by exact_mod_cast hp))
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le
  have hU_null : vilenkinHaar p (⋃ M : ℕ, A M) = 0 := measure_iUnion_null hA_null
  have hae : ∀ᵐ g ∂(vilenkinHaar p), g ∉ ⋃ M : ℕ, A M :=
    ae_iff.mpr (by simpa only [Set.not_notMem, Set.ofPred_mem_eq] using hU_null)
  refine hae.mono fun g hg M ↦ ?_
  by_contra h
  push Not at h
  exact hg (Set.mem_iUnion.mpr ⟨M, h⟩)

/-- For `vilenkinHaar p`-almost every `g : VilenkinGroup p` (`1 < p`), `vilenkinToUnit p g` lies
in `[0, 1)` and its `k`-th base-`p` fractional digit equals `(g k).val` for every `k : ℕ`. -/
theorem ae_vilenkinToUnit_mem_Ico_and_realDigit {p : ℕ} [NeZero p] (hp : 1 < p) :
    ∀ᵐ g ∂(vilenkinHaar p),
      vilenkinToUnit p g ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ k : ℕ, QMC.realDigit p (vilenkinToUnit p g) k = (g k).val := by
  refine (ae_not_eventually_neg_one hp).mono fun g hg ↦ ?_
  refine ⟨⟨(vilenkinToUnit_mem_Icc hp g).1, ?_⟩,
    fun k ↦ realDigit_vilenkinToUnit_of_not_eventually hp hg k⟩
  simpa using (vilenkinToUnit_mem_cell_of_not_eventually hp hg 0).2

private lemma measure_vilenkinToUnit_cell {p : ℕ} [NeZero p] (hp : 1 < p) (M c : ℕ)
    (hc : c < p ^ M) :
    (vilenkinHaar p).map (vilenkinToUnit p)
        (Set.Ico ((c : ℝ) / (p : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M)) =
      ((p : ℝ≥0∞)⁻¹) ^ M := by
  let cell : Set ℝ := Set.Ico ((c : ℝ) / (p : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M)
  let cyl : Set (VilenkinGroup p) :=
    Set.pi ((Finset.range M : Finset ℕ) : Set ℕ)
      (fun k ↦ {((QMC.digit p c (M - 1 - k) : ℕ) : ZMod p)})
  have hae : (vilenkinToUnit p ⁻¹' cell : Set (VilenkinGroup p)) =ᵐ[vilenkinHaar p] cyl := by
    filter_upwards [ae_not_eventually_neg_one (p := p) hp] with g hg
    constructor
    · intro hmem k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      have hdig := QMC.realDigit_of_mem_cell hp hk hmem.1 hmem.2
      rw [realDigit_vilenkinToUnit_of_not_eventually hp hg k] at hdig
      change g k = ((QMC.digit p c (M - 1 - k) : ℕ) : ZMod p)
      apply ZMod.val_injective
      rw [hdig, ZMod.val_natCast_of_lt (QMC.digit_lt (by omega) c _)]
    · intro hcyl
      have hc_eq : ∑ k ∈ Finset.range M, (g k).val * p ^ (M - 1 - k) = c := by
        have hterm : ∀ k ∈ Finset.range M,
            (g k).val * p ^ (M - 1 - k) = QMC.digit p c (M - 1 - k) * p ^ (M - 1 - k) := by
          intro k hk
          have hgk : g k = ((QMC.digit p c (M - 1 - k) : ℕ) : ZMod p) :=
            hcyl k (Finset.mem_coe.mpr hk)
          rw [hgk, ZMod.val_natCast_of_lt (QMC.digit_lt (by omega) c _)]
        rw [Finset.sum_congr rfl hterm,
          sum_range_mul_pow_reflect (fun k ↦ QMC.digit p c (M - 1 - k)) p M]
        have hcongr : ∑ j ∈ Finset.range M, QMC.digit p c (M - 1 - (M - 1 - j)) * p ^ j =
            ∑ j ∈ Finset.range M, QMC.digit p c j * p ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))]
        rw [hcongr, QMC.sum_digit_mul_pow hp hc]
      have hcell := vilenkinToUnit_mem_cell_of_not_eventually hp hg M
      rw [hc_eq] at hcell
      exact hcell
  rw [Measure.map_apply (measurable_vilenkinToUnit p) measurableSet_Ico, measure_congr hae,
    vilenkinHaar_def, Measure.infinitePi_pi (fun _ : ℕ ↦ uniformZModMeasure p)
      fun _ _ ↦ measurableSet_singleton _]
  simp [uniformZModMeasure_apply]

private lemma measure_inter_Ico_eq {μ : Measure ℝ} (hnull : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (s : Set ℝ) : μ (s ∩ Set.Ico (0 : ℝ) 1) = μ s := by
  have hdiff : μ (s \ Set.Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl (s := s) (t := Set.Ico (0 : ℝ) 1)) hnull
  have hadd := measure_inter_add_sdiff s (t := Set.Ico (0 : ℝ) 1) (μ := μ) measurableSet_Ico
  rw [hdiff, add_zero] at hadd
  exact hadd

private lemma measure_vilenkinToUnit_Iio {p : ℕ} [NeZero p] (hp : 1 < p) (x : ℝ) :
    (vilenkinHaar p).map (vilenkinToUnit p) (Set.Iio x) =
      volume.restrict (Set.Ico (0 : ℝ) 1) (Set.Iio x) := by
  let μ₁ : Measure ℝ := (vilenkinHaar p).map (vilenkinToUnit p)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vilenkinToUnit p).aemeasurable).mpr
      inferInstance
  have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by simp [μ₂, Real.volume_Ico]⟩
  have hnull₁ : μ₁ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_vilenkinToUnit p) measurableSet_Ico.compl]
    exact ae_iff.mp ((ae_vilenkinToUnit_mem_Ico_and_realDigit (p := p) hp).mono fun g hg ↦ hg.1)
  have hnull₂ : μ₂ (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
  rcases le_or_gt x 0 with hx0 | hx0
  · have hsub : Set.Iio x ⊆ (Set.Ico (0 : ℝ) 1)ᶜ := fun y hy hmem ↦ by
      exact absurd (lt_of_le_of_lt hmem.1 (lt_of_lt_of_le hy hx0)) (lt_irrefl 0)
    rw [measure_mono_null hsub hnull₁, measure_mono_null hsub hnull₂]
  rcases le_or_gt 1 x with hx1 | hx1
  · have hsub : (Set.Iio x)ᶜ ⊆ (Set.Ico (0 : ℝ) 1)ᶜ := fun y hy hmem ↦
      hy (lt_of_lt_of_le hmem.2 hx1)
    have hc₁ : μ₁ (Set.Iio x)ᶜ = 0 := measure_mono_null hsub hnull₁
    have hc₂ : μ₂ (Set.Iio x)ᶜ = 0 := measure_mono_null hsub hnull₂
    have h1 : μ₁ (Set.Iio x) + μ₁ (Set.Iio x)ᶜ = μ₁ Set.univ :=
      measure_add_measure_compl measurableSet_Iio
    have h2 : μ₂ (Set.Iio x) + μ₂ (Set.Iio x)ᶜ = μ₂ Set.univ :=
      measure_add_measure_compl measurableSet_Iio
    rw [hc₁, add_zero, measure_univ] at h1
    rw [hc₂, add_zero, measure_univ] at h2
    exact h1.trans h2.symm
  · let k : ℕ → ℕ := fun M ↦ Nat.ceil (x * (p : ℝ) ^ M) - 1
    let B : ℕ → Set ℝ := fun M ↦ Set.Ico (0 : ℝ) ((k M : ℝ) / (p : ℝ) ^ M)
    have hk_bounds : ∀ M : ℕ, k M < p ^ M ∧ (k M : ℝ) / (p : ℝ) ^ M < x ∧
        x - 1 / (p : ℝ) ^ M ≤ (k M : ℝ) / (p : ℝ) ^ M := fun M ↦ by
      have hpM : (0 : ℝ) < (p : ℝ) ^ M := by positivity
      have hpos : 0 < x * (p : ℝ) ^ M := mul_pos hx0 hpM
      have hceil_pos : 1 ≤ Nat.ceil (x * (p : ℝ) ^ M) := Nat.ceil_pos.mpr hpos
      have hceil_lt : (Nat.ceil (x * (p : ℝ) ^ M) : ℝ) < x * (p : ℝ) ^ M + 1 :=
        Nat.ceil_lt_add_one hpos.le
      have hceil_ge : x * (p : ℝ) ^ M ≤ Nat.ceil (x * (p : ℝ) ^ M) := Nat.le_ceil _
      have hk_cast : (k M : ℝ) = (Nat.ceil (x * (p : ℝ) ^ M) : ℝ) - 1 := by
        simp only [k]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have hlt_x : (k M : ℝ) / (p : ℝ) ^ M < x := by
        rw [div_lt_iff₀ hpM]; linarith
      have hlt_pM : k M < p ^ M := by
        have hreal : (k M : ℝ) < (p ^ M : ℕ) := by
          push_cast; linarith [mul_lt_of_lt_one_left hpM hx1]
        exact_mod_cast hreal
      have hge_sub : x - 1 / (p : ℝ) ^ M ≤ (k M : ℝ) / (p : ℝ) ^ M := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpM]; linarith
      exact ⟨hlt_pM, hlt_x, hge_sub⟩
    have hB_mono : Monotone B := monotone_nat_of_le_succ fun M ↦ by
      apply Set.Ico_subset_Ico_right
      have hpM : (0 : ℝ) < (p : ℝ) ^ M := by positivity
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpk_lt : p * k M < k (M + 1) + 1 := by
        have h1 : (k M : ℝ) / (p : ℝ) ^ M < x := (hk_bounds M).2.1
        have h2 : x - 1 / (p : ℝ) ^ (M + 1) ≤ (k (M + 1) : ℝ) / (p : ℝ) ^ (M + 1) :=
          (hk_bounds (M + 1)).2.2
        have h3 : (p * k M : ℝ) < x * (p : ℝ) ^ (M + 1) := by
          rw [pow_succ', ← mul_assoc]; nlinarith [(div_lt_iff₀ hpM).mp h1]
        have h4 : x * (p : ℝ) ^ (M + 1) ≤ (k (M + 1) : ℝ) + 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ (M + 1))).mp h2
          rw [sub_mul, one_div_mul_cancel (by positivity)] at this
          linarith
        have hreal : ((p * k M : ℕ) : ℝ) < ((k (M + 1) + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hreal
      have hpk_le : p * k M ≤ k (M + 1) := Nat.lt_succ_iff.mp hpk_lt
      rw [div_le_div_iff₀ hpM (by positivity : (0 : ℝ) < (p : ℝ) ^ (M + 1)), pow_succ']
      have hle' : ((k M * (p * (p : ℝ) ^ M)) : ℝ) ≤ (k (M + 1) : ℝ) * (p : ℝ) ^ M := by
        have : (p * k M : ℝ) ≤ k (M + 1) := by exact_mod_cast hpk_le
        nlinarith [hpM]
      linarith
    have hUnion : Set.Iio x ∩ Set.Ico (0 : ℝ) 1 = ⋃ M : ℕ, B M := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_iUnion, B]
      constructor
      · rintro ⟨hyx, hy0, _⟩
        have htend : Tendsto (fun M : ℕ ↦ 1 / (p : ℝ) ^ M) atTop (𝓝 0) := by
          simp_rw [one_div, ← inv_pow]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))
        obtain ⟨M, hM⟩ := ((tendsto_order.mp htend).2 (x - y) (sub_pos.mpr hyx)).exists
        refine ⟨M, hy0, lt_of_lt_of_le (by linarith) (hk_bounds M).2.2⟩
      · rintro ⟨M, hy0, hyk⟩
        have hyx : y < x := lt_trans hyk (hk_bounds M).2.1
        exact ⟨hyx, hy0, lt_trans hyx hx1⟩
    have hBM_eq : ∀ M : ℕ, μ₁ (B M) = μ₂ (B M) := fun M ↦ by
      let cell : ℕ → Set ℝ := fun c ↦
        Set.Ico ((c : ℝ) / (p : ℝ) ^ M) (((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M)
      have hdecomp : B M = ⋃ c ∈ Finset.range (k M), cell c := by
        ext y
        simp only [B, cell, Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
        have hpM : (0 : ℝ) < (p : ℝ) ^ M := by positivity
        constructor
        · rintro ⟨hy0, hyk⟩
          let c := Nat.floor (y * (p : ℝ) ^ M)
          have hc_lt : c < k M := by
            rw [← Nat.cast_lt (α := ℝ)]
            have hle : (c : ℝ) ≤ y * (p : ℝ) ^ M := Nat.floor_le (by positivity)
            exact lt_of_le_of_lt hle ((lt_div_iff₀ hpM).mp hyk)
          have hlt1 : y * (p : ℝ) ^ M < (c : ℝ) + 1 := Nat.lt_floor_add_one _
          refine ⟨c, hc_lt, (div_le_iff₀ hpM).mpr (Nat.floor_le (by positivity)), ?_⟩
          rw [lt_div_iff₀ hpM]; push_cast; exact hlt1
        · rintro ⟨c, hc, hy1, hy2⟩
          refine ⟨le_trans (by positivity) hy1, ?_⟩
          have h1 : y < ((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M := hy2
          have h2 : ((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M ≤ (k M : ℝ) / (p : ℝ) ^ M := by
            gcongr; exact_mod_cast hc
          exact lt_of_lt_of_le h1 h2
      have hdisj : (Finset.range (k M) : Set ℕ).PairwiseDisjoint cell := by
        intro c₁ _ c₂ _ hne
        rw [Function.onFun, Set.disjoint_iff]
        intro y ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : ((c₁ + 1 : ℕ) : ℝ) / (p : ℝ) ^ M ≤ (c₂ : ℝ) / (p : ℝ) ^ M := by
            gcongr; exact_mod_cast hlt
          linarith [h1.2, h2.1]
        · have hle : ((c₂ + 1 : ℕ) : ℝ) / (p : ℝ) ^ M ≤ (c₁ : ℝ) / (p : ℝ) ^ M := by
            gcongr; exact_mod_cast hgt
          linarith [h2.2, h1.1]
      have hcell_eq : ∀ c ∈ Finset.range (k M), μ₁ (cell c) = μ₂ (cell c) := fun c hc ↦ by
        have hc_lt : c < p ^ M := (Finset.mem_range.mp hc).trans (hk_bounds M).1
        rw [show μ₁ (cell c) = ((p : ℝ≥0∞)⁻¹) ^ M from measure_vilenkinToUnit_cell hp M c hc_lt]
        have hsub : cell c ⊆ Set.Ico (0 : ℝ) 1 := fun y hy ↦ by
          refine ⟨le_trans (by positivity) hy.1, lt_of_lt_of_le hy.2 ?_⟩
          rw [div_le_one (by positivity)]
          exact_mod_cast hc_lt
        rw [show μ₂ (cell c) = volume (cell c ∩ Set.Ico (0 : ℝ) 1) from
          Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub,
          Real.volume_Ico]
        have hdiff : ((c + 1 : ℕ) : ℝ) / (p : ℝ) ^ M - (c : ℝ) / (p : ℝ) ^ M =
            (p : ℝ)⁻¹ ^ M := by
          rw [inv_pow]; push_cast; ring
        rw [hdiff, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos
          (by exact_mod_cast (by omega : 0 < p)), ENNReal.ofReal_natCast]
      rw [hdecomp, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico),
        measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
      exact Finset.sum_congr rfl hcell_eq
    have ht₁ := (tendsto_measure_iUnion_atTop (μ := μ₁) hB_mono).congr fun M ↦ hBM_eq M
    have ht₂ := tendsto_measure_iUnion_atTop (μ := μ₂) hB_mono
    rw [← measure_inter_Ico_eq hnull₁ (Set.Iio x), ← measure_inter_Ico_eq hnull₂ (Set.Iio x),
      hUnion]
    exact tendsto_nhds_unique ht₁ ht₂

/-- `vilenkinToUnit p` is measure-preserving from `(VilenkinGroup p, vilenkinHaar p)` to
`([0, 1), volume)`. -/
theorem measurePreserving_vilenkinToUnit {p : ℕ} [NeZero p] (hp : 1 < p) :
    MeasurePreserving (vilenkinToUnit p) (vilenkinHaar p)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_vilenkinToUnit p, ?_⟩
  let μ₁ : Measure ℝ := (vilenkinHaar p).map (vilenkinToUnit p)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_vilenkinToUnit p).aemeasurable).mpr
      inferInstance
  have hprob₂ : IsProbabilityMeasure μ₂ := ⟨by simp [μ₂, Real.volume_Ico]⟩
  refine Measure.ext_of_Ico_finite μ₁ μ₂ (by simp [measure_univ]) fun a b hab ↦ ?_
  have hsub : Set.Iio a ⊆ Set.Iio b := Set.Iio_subset_Iio hab.le
  have hdiff : Set.Iio b \ Set.Iio a = Set.Ico a b := by
    ext y
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨not_lt.mp h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, not_lt.mpr h1⟩⟩
  rw [← hdiff, measure_sdiff hsub nullMeasurableSet_Iio (measure_ne_top μ₁ _),
    measure_sdiff hsub nullMeasurableSet_Iio (measure_ne_top μ₂ _),
    measure_vilenkinToUnit_Iio hp a, measure_vilenkinToUnit_Iio hp b]

/-- Each Vilenkin--Crestenson character agrees `vilenkinHaar p`-almost everywhere with the
pullback of the corresponding base-`p` Walsh function along `vilenkinToUnit p`. -/
theorem vilenkinChar_eq_walsh_ae {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℕ) :
    (fun g ↦ vilenkinChar p n g) =ᵐ[vilenkinHaar p]
      fun g ↦ QMC.walsh p n (vilenkinToUnit p g) := by
  filter_upwards [ae_vilenkinToUnit_mem_Ico_and_realDigit (p := p) hp] with g hg
  rw [vilenkinChar_eq_prod_of_le hp le_rfl, QMC.walsh_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [vilenkinCoordChar_eq_walshRoot_pow, hg.2 k, ← pow_mul, mul_comm (QMC.digit p n k)]

/-- A finite linear combination of Vilenkin--Crestenson characters packaged as a continuous map
`C(VilenkinGroup p, ℂ)`. -/
noncomputable def vilenkinCharPoly (p : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    C(VilenkinGroup p, ℂ) where
  toFun g := ∑ n ∈ s, c n * vilenkinChar p n g
  continuous_toFun := continuous_finsetSum s fun n _ ↦
    continuous_const.mul (continuous_vilenkinChar p n)

lemma vilenkinCharPoly_def (p : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    (vilenkinCharPoly p s c : VilenkinGroup p → ℂ) = fun g ↦ ∑ n ∈ s, c n * vilenkinChar p n g :=
  rfl

@[simp, grind =]
lemma vilenkinCharPoly_apply (p : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (g : VilenkinGroup p) :
    vilenkinCharPoly p s c g = ∑ n ∈ s, c n * vilenkinChar p n g :=
  rfl

/-- For any continuous complex-valued function on `VilenkinGroup p`, its `L^∞` essential supremum
with respect to `vilenkinHaar p` equals its uniform sup norm. -/
theorem eLpNormEssSup_vilenkinHaar_eq_ofReal_norm {p : ℕ} [NeZero p]
    (F : C(VilenkinGroup p, ℂ)) :
    eLpNormEssSup F (vilenkinHaar p) = ENNReal.ofReal ‖F‖ := by
  refine le_antisymm ?_ ?_
  · exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun g ↦ F.norm_coe_le_norm g)
  · have hle_pt : ∀ g : VilenkinGroup p, ‖F g‖ₑ ≤ eLpNormEssSup F (vilenkinHaar p) := by
      intro g
      by_contra! hlt
      have hopen : IsOpen {y : VilenkinGroup p | eLpNormEssSup F (vilenkinHaar p) < ‖F y‖ₑ} :=
        isOpen_lt continuous_const F.continuous.eNorm
      have hne : {y : VilenkinGroup p | eLpNormEssSup F (vilenkinHaar p) < ‖F y‖ₑ}.Nonempty :=
        ⟨g, hlt⟩
      exact hopen.measure_ne_zero (vilenkinHaar p) hne meas_eLpNormEssSup_lt
    have hle_real : ∀ g : VilenkinGroup p, ‖F g‖ ≤ (eLpNormEssSup F (vilenkinHaar p)).toReal := by
      intro g
      have hne_top : eLpNormEssSup F (vilenkinHaar p) ≠ ⊤ :=
        (eLpNormEssSup_lt_top_of_ae_bound (ae_of_all _ fun x ↦ F.norm_coe_le_norm x)).ne
      rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
      simpa [eNorm_eq_nnNorm] using hle_pt g
    have hnorm_le : ‖F‖ ≤ (eLpNormEssSup F (vilenkinHaar p)).toReal :=
      (ContinuousMap.norm_le F ENNReal.toReal_nonneg).mpr hle_real
    exact ENNReal.ofReal_le_of_le_toReal hnorm_le

/-- For any finite linear combination of base-`p` Walsh functions (`1 < p`), its `L^∞` essential
supremum on `([0, 1), volume)` equals its `L^∞` essential supremum on `(G_p, vilenkinHaar p)` and
equals the uniform norm of the corresponding character polynomial `vilenkinCharPoly p s c`. -/
theorem eLpNormEssSup_walsh_sum_eq_vilenkin {p : ℕ} [NeZero p] (hp : 1 < p) (s : Finset ℕ)
    (c : ℕ → ℂ) :
    eLpNormEssSup (fun x ↦ ∑ n ∈ s, c n * QMC.walsh p n x)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNormEssSup (fun g ↦ ∑ n ∈ s, c n * vilenkinChar p n g) (vilenkinHaar p) ∧
    eLpNormEssSup (fun g ↦ ∑ n ∈ s, c n * vilenkinChar p n g) (vilenkinHaar p) =
      ENNReal.ofReal ‖vilenkinCharPoly p s c‖ := by
  have hmeas_sum : AEStronglyMeasurable (fun x ↦ ∑ n ∈ s, c n * QMC.walsh p n x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine Finset.aestronglyMeasurable_fun_sum s fun n _ ↦ ?_
    have hw : AEStronglyMeasurable (QMC.walsh p n) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      (QMC.aestronglyMeasurable_walsh_Icc (b := p) (k := n) hp).mono_measure
        (Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)
    exact hw.const_mul (c n)
  have hmp := measurePreserving_vilenkinToUnit (p := p) hp
  have h1 : eLpNormEssSup (fun x ↦ ∑ n ∈ s, c n * QMC.walsh p n x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) =
      eLpNormEssSup (fun g ↦ ∑ n ∈ s, c n * QMC.walsh p n (vilenkinToUnit p g))
        (vilenkinHaar p) := by
    rw [← hmp.map_eq] at hmeas_sum ⊢
    exact eLpNormEssSup_map_measure hmeas_sum (measurable_vilenkinToUnit p).aemeasurable
  have hae : (fun g ↦ ∑ n ∈ s, c n * QMC.walsh p n (vilenkinToUnit p g)) =ᵐ[vilenkinHaar p]
      fun g ↦ ∑ n ∈ s, c n * vilenkinChar p n g := by
    have hall : ∀ᵐ g ∂(vilenkinHaar p), ∀ n ∈ s,
        vilenkinChar p n g = QMC.walsh p n (vilenkinToUnit p g) :=
      (ae_ball_iff s.countable_toSet).mpr fun n _ ↦ vilenkinChar_eq_walsh_ae hp n
    filter_upwards [hall] with g hg
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hg n hn]
  refine ⟨h1.trans (eLpNormEssSup_congr_ae hae), ?_⟩
  exact eLpNormEssSup_vilenkinHaar_eq_ofReal_norm (vilenkinCharPoly p s c)

end MeasureTheory
