/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PaperLib.Analysis.Convex.TakagiFunction
public import PaperLib.Combinatorics.Additive.ShapleyFolkman

import PaperLib.Combinatorics.Additive.Kneser
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Macbeath's Torus Sumset Theorem and Cassels' Inhomogeneous Transference Principle

This module develops four reusable results in inhomogeneous Diophantine approximation and
additive geometry on compact tori, all proved unconditionally under standard Lean axioms:

1. **Nearest-integer distance extensions (`Real.distToInt`)**: integer-translate upper bound,
   attainment by `round`, infimum characterization over `ℤ`, integer-subtraction invariance,
   subadditivity, and identification `Real.distToInt x = ‖(x : AddCircle (1 : ℝ))‖`.
2. **Iterated Minkowski sumsets (`Set.sumsetNsmul`) and Macbeath's sumset theorem on compact tori**:
   extending `Set.sumsetNsmul` with nonemptiness, compactness, and homomorphism-image lemmas, then
   applying Kneser's finite addition theorem on prime-mesh partitions `ι → ZMod p` and letting
   `p → ∞` to prove `min 1 (volume K + volume L) ≤ volume (K + L)` and its `h`-fold corollary
   `min 1 (h * volume K) ≤ volume (Set.sumsetNsmul h K)` on `ι → AddCircle (1 : ℝ)`.
3. **Cassels' inhomogeneous transference theorem**: combining Macbeath's iterated sumset bound,
   injective torus-projection volume preservation, unimodular involutive shears, and Dirichlet's
   linear-forms theorem, we prove Cassels' transference theorem unconditionally for `0 < C, X` in
   strict and non-strict forms.
4. **Strict-bound simultaneous Dirichlet lemma**: for nonempty finite `α : ι → ℝ` and `X > 1`,
   there exists `m : ℤ` with `0 < m < X` and `Real.distToInt (m * α i) ≤ X ^ (-1 / |ι|)`.

## Main results

* `Real.distToInt_le_abs_sub_int`, `Real.exists_int_abs_sub_eq_distToInt`,
  `Real.distToInt_eq_sInf_int`, `Real.distToInt_sub_intCast`, `Real.distToInt_triangle`,
  `Real.distToInt_eq_norm_addCircle`: nearest-integer distance bounds, infimum characterization,
  and isometric identification with the quotient norm on `AddCircle (1 : ℝ)`.
* `Set.sumsetNsmul_nonempty`, `Set.isCompact_sumsetNsmul`, `Set.image_sumsetNsmul`:
  nonemptiness, compactness, and additive-homomorphism equivariance for `Set.sumsetNsmul`.
* `MeasureTheory.volume_torus_univ`, `MeasureTheory.volume_image_torus_of_injOn`,
  `MeasureTheory.min_one_add_le_volume_add_torus`,
  `MeasureTheory.min_one_mul_le_volume_sumsetNsmul_torus`,
  `MeasureTheory.exists_macbeath_tight_torus`: Haar volume preservation under injective torus
  projection, Macbeath's sumset inequality on `ι → AddCircle (1 : ℝ)`, its iterated corollary,
  and a tightness witness.
* `Matrix.le_half_of_homogeneous_ge`, `Matrix.pow_mul_pow_le_one_of_homogeneous_ge`,
  `Matrix.one_le_floor_inv_pow_mul_pow_of_homogeneous_ge`,
  `Matrix.floor_inv_pow_mul_pow_eq_rpow_neg`,
  `Matrix.exists_int_distToInt_sub_lt_of_homogeneous_ge`,
  `Matrix.exists_int_distToInt_sub_le_of_homogeneous_ge`,
  `Matrix.exists_cassels_transference_positive_witness`,
  `Matrix.exists_cassels_transference_negative_witness`: automatic parameter bounds, strict and
  non-strict unconditional Cassels inhomogeneous transference, and sharpness witnesses.
* `Real.exists_pos_int_lt_distToInt_le`: strict-denominator simultaneous Dirichlet approximation.

## References

* A. M. Macbeath, *On measure of sum sets II. The sum-theorem for the torus*, Math. Proc.
  Cambridge Philos. Soc. **49** (1953), 40–43, doi:10.1017/S0305004100028012.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer-Verlag, Berlin, 1959,
  doi:10.1007/978-3-642-62035-5.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**,
  Springer-Verlag, Berlin, 1980, doi:10.1007/BFb0087376.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics **105**,
  Cambridge University Press, Cambridge, 2006, doi:10.1017/CBO9780511755149.
* Victor Shirandami, *Dense Forests Constructed from Grids*, arXiv:2303.14719 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Pointwise Topology

/-! ### Additional API for `Real.distToInt` -/

namespace Real

/-- The nearest-integer distance `distToInt x` is bounded above by `|x - n|` for every integer
`n : ℤ`. -/
theorem distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - n| := by
  rw [distToInt_def]; exact round_le x n

/-- There exists an integer `n : ℤ` achieving `|x - n| = distToInt x`. -/
theorem exists_int_abs_sub_eq_distToInt (x : ℝ) : ∃ n : ℤ, |x - n| = distToInt x :=
  ⟨round x, (distToInt_def x).symm⟩

/-- Infimum characterization of `Real.distToInt` over all integer translates. -/
theorem distToInt_eq_sInf_int (x : ℝ) :
    distToInt x = sInf (Set.range fun n : ℤ ↦ |x - (n : ℝ)|) := by
  apply le_antisymm
  · refine le_csInf ⟨|x - (0 : ℤ)|, 0, rfl⟩ ?_
    rintro _ ⟨n, rfl⟩; exact distToInt_le_abs_sub_int x n
  · refine csInf_le ⟨0, ?_⟩ ⟨round x, (distToInt_def x).symm⟩
    rintro _ ⟨n, rfl⟩; exact abs_nonneg _

/-- Subtracting an integer does not change `Real.distToInt`. -/
@[simp, grind =]
theorem distToInt_sub_intCast (x : ℝ) (n : ℤ) : distToInt (x - n) = distToInt x := by
  simpa [sub_eq_add_neg] using distToInt_add_intCast x (-n)

/-- Subadditivity (triangle inequality) for `Real.distToInt`. -/
theorem distToInt_triangle (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc
    distToInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
      distToInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
    _ = distToInt x + distToInt y := by rw [distToInt_def, distToInt_def]

/-- Exact isometric identification between `Real.distToInt x` and the quotient norm on the unit
additive circle `AddCircle (1 : ℝ)`. -/
theorem distToInt_eq_norm_addCircle (x : ℝ) : distToInt x = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [distToInt_def]; exact UnitAddCircle.norm_eq.symm

end Real

/-! ### Topological and Functorial API for Iterated Minkowski Sumsets (`Set.sumsetNsmul`) -/

namespace Set

/-- Every iterated Minkowski sumset of a nonempty set is nonempty. -/
theorem sumsetNsmul_nonempty {G : Type*} [AddCommMonoid G] {K : Set G} (hK : K.Nonempty) :
    ∀ n : ℕ, (sumsetNsmul n K).Nonempty
  | 0 => Set.singleton_nonempty 0
  | n + 1 => (sumsetNsmul_nonempty hK n).add hK

/-- Every iterated Minkowski sumset of a compact set in a topological additive monoid with
continuous addition is compact. -/
theorem isCompact_sumsetNsmul {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    {K : Set G} (hK : IsCompact K) : ∀ n : ℕ, IsCompact (sumsetNsmul n K)
  | 0 => isCompact_singleton
  | n + 1 => (isCompact_sumsetNsmul hK n).add hK

/-- Additive monoid homomorphisms commute with `Set.sumsetNsmul`. -/
theorem image_sumsetNsmul {G H F : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [FunLike F G H] [AddMonoidHomClass F G H] (f : F) :
    ∀ (n : ℕ) (K : Set G), f '' sumsetNsmul n K = sumsetNsmul n (f '' K)
  | 0, K => by simp [map_zero]
  | n + 1, K => by rw [sumsetNsmul_succ, Set.image_add, image_sumsetNsmul f n K, sumsetNsmul_succ]

end Set

/-! ### Macbeath's Sumset Theorem on the Compact Torus -/

namespace MeasureTheory

section TorusVolume

/-- The standard Haar volume on the finite-dimensional unit torus `ι → AddCircle (1 : ℝ)` is a
probability measure: `volume Set.univ = 1`. -/
theorem volume_torus_univ {ι : Type*} [Fintype ι] :
    volume (Set.univ : Set (ι → AddCircle (1 : ℝ))) = 1 := measure_univ

private lemma torusMk_eq_iff {ι : Type*} (u v : ι → ℝ) :
    (fun i ↦ (u i : AddCircle (1 : ℝ))) = (fun i ↦ (v i : AddCircle (1 : ℝ))) ↔
      ∃ z : ι → ℤ, u = (fun i ↦ (z i : ℝ)) + v := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ funext fun i ↦ ?_⟩
  · have hcoord : ∀ i, ∃ n : ℤ, u i = (n : ℝ) + v i := fun i ↦ by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (congrFun h i))
      simp only [zsmul_eq_mul, mul_one] at hn; exact ⟨-n, by push_cast; linarith⟩
    choose z hz using hcoord; exact ⟨z, funext hz⟩
  · simp only [Pi.add_apply, QuotientAddGroup.mk_add]
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨z i, by simp⟩),
      zero_add]

/-- If the natural projection `(ι → ℝ) → (ι → AddCircle (1 : ℝ))` is injective on a measurable
subset `K ⊆ (ι → ℝ)`, then the torus volume of its image equals the Lebesgue volume of `K`. -/
theorem volume_image_torus_of_injOn {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : MeasurableSet K)
    (hinj : Set.InjOn (fun (v : ι → ℝ) i ↦ (v i : AddCircle (1 : ℝ))) K) :
    volume ((fun (v : ι → ℝ) i ↦ (v i : AddCircle (1 : ℝ))) '' K) = volume K := by
  -- Step 1: Identify torus volume with restricted Lebesgue measure on `(0, 1]^ι` and express
  -- `π ⁻¹' (π '' K)` as the integer-translate union `⋃ z, z +ᵥ K`.
  let π : (ι → ℝ) → (ι → AddCircle (1 : ℝ)) := fun v i ↦ (v i : AddCircle (1 : ℝ))
  let F : Set (ι → ℝ) := Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) 1
  have hF_meas : MeasurableSet F := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmp : MeasurePreserving π (volume.restrict F) volume := by
    rw [volume_pi, Measure.restrict_pi_pi, volume_pi]
    exact measurePreserving_pi _ _ fun _ ↦ by
      simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hpre : π ⁻¹' (π '' K) = ⋃ z : ι → ℤ, ((fun i ↦ (z i : ℝ)) +ᵥ K) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun ⟨z, u, hu, hvu⟩ ↦
      ⟨u, hu, hvu ▸ ((torusMk_eq_iff ((fun i ↦ (z i : ℝ)) + u) u).mpr ⟨z, rfl⟩).symm⟩⟩
    obtain ⟨z, hz⟩ := (torusMk_eq_iff v u).mp huv.symm; exact ⟨z, u, hu, hz.symm⟩
  -- Step 2: Pull back along the measurable equivalence `T^ι ≃ (0, 1]^ι` to establish measurability
  -- of `π '' K`.
  have himg_meas : MeasurableSet (π '' K) := by
    let e := MeasurableEquiv.piCongrRight fun _ : ι ↦ AddCircle.measurableEquivIoc (1 : ℝ) 0
    have hpre_meas : MeasurableSet (π ⁻¹' (π '' K)) :=
      hpre ▸ MeasurableSet.iUnion fun z ↦ hK.const_vadd _
    have h_eq : π '' K = e ⁻¹' ((fun (w : ι → Set.Ioc (0 : ℝ) (0 + 1)) i ↦ (w i : ℝ)) ⁻¹'
        (π ⁻¹' (π '' K))) := by
      ext q
      have hπ : π (fun i ↦ ((e q i : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ)) = q :=
        funext fun i ↦ AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0)
      change q ∈ π '' K ↔ π (fun i ↦ ((e q i : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ)) ∈ π '' K
      rw [hπ]
    exact h_eq ▸ e.measurable
      ((measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i))
        hpre_meas)
  -- Step 3: Injectivity of `π` on `K` makes the translates `(z +ᵥ K) ∩ F` pairwise disjoint, and
  -- the fundamental-domain translates `-z +ᵥ F` partition `K`.
  have hdisj_K : Pairwise fun z₁ z₂ : ι → ℤ ↦
      Disjoint (((fun i ↦ (z₁ i : ℝ)) +ᵥ K) ∩ F) (((fun i ↦ (z₂ i : ℝ)) +ᵥ K) ∩ F) := by
    intro z₁ z₂ hne; rw [Set.disjoint_left]
    rintro v ⟨⟨u₁, hu₁, rfl⟩, -⟩ ⟨⟨u₂, hu₂, h2⟩, -⟩
    have hu := hinj hu₁ hu₂ (((torusMk_eq_iff u₂ u₁).mpr ⟨z₁ - z₂, funext fun i ↦ by
      have hi := congrFun h2 i
      simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at hi ⊢; linarith⟩).symm)
    exact hne (funext fun i ↦ by
      have hi := congrFun h2 i; simp only [vadd_eq_add, Pi.add_apply, hu] at hi
      exact_mod_cast (add_right_cancel hi).symm)
  have hdisj_F : Pairwise fun z₁ z₂ : ι → ℤ ↦
      Disjoint (K ∩ ((fun i ↦ -(z₁ i : ℝ)) +ᵥ F)) (K ∩ ((fun i ↦ -(z₂ i : ℝ)) +ᵥ F)) := by
    intro z₁ z₂ hne; rw [Set.disjoint_left]
    rintro u ⟨-, ⟨w₁, hw₁, hw₁_eq⟩⟩ ⟨-, ⟨w₂, hw₂, hw₂_eq⟩⟩
    exact hne (funext fun i ↦ by
      have h1 : 0 < w₁ i ∧ w₁ i ≤ 1 := hw₁ i (Set.mem_univ i)
      have h2 : 0 < w₂ i ∧ w₂ i ≤ 1 := hw₂ i (Set.mem_univ i)
      have heq : -(z₁ i : ℝ) + w₁ i = -(z₂ i : ℝ) + w₂ i := by
        simpa only [vadd_eq_add, Pi.add_apply] using congrFun (hw₁_eq.trans hw₂_eq.symm) i
      have h1' : z₁ i < z₂ i + 1 := by exact_mod_cast (by linarith : (z₁ i : ℝ) < z₂ i + 1)
      have h2' : z₂ i < z₁ i + 1 := by exact_mod_cast (by linarith : (z₂ i : ℝ) < z₁ i + 1)
      omega)
  have hcover_F : (⋃ z : ι → ℤ, K ∩ ((fun i ↦ -(z i : ℝ)) +ᵥ F)) = K := by
    ext u; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦
      ⟨fun i ↦ 1 - ⌈u i⌉, hu, fun i ↦ u i + ((1 - ⌈u i⌉ : ℤ) : ℝ), fun i _ ↦ ?_,
        funext fun i ↦ by simp only [Pi.add_apply]; ring⟩⟩
    simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith [Int.ceil_lt_add_one (u i)], by linarith [Int.le_ceil (u i)]⟩
  -- Step 4: Shift each summand by `-z` via translation invariance of Lebesgue measure and
  -- reassemble.
  have hshift : ∀ z : ι → ℤ,
      volume (((fun i ↦ (z i : ℝ)) +ᵥ K) ∩ F) =
        volume (K ∩ ((fun i ↦ -(z i : ℝ)) +ᵥ F)) := fun z ↦ by
    have hset : (fun i ↦ -(z i : ℝ)) +ᵥ (((fun i ↦ (z i : ℝ)) +ᵥ K) ∩ F) =
        K ∩ ((fun i ↦ -(z i : ℝ)) +ᵥ F) := by
      rw [Set.vadd_set_inter, vadd_vadd,
        show (fun i ↦ -(z i : ℝ)) + (fun i ↦ (z i : ℝ)) = 0 from funext fun i ↦ by simp, zero_vadd]
    rw [← hset, measure_vadd]
  rw [← hmp.measure_preimage himg_meas.nullMeasurableSet, Measure.restrict_apply' hF_meas,
    hpre, Set.iUnion_inter, measure_iUnion hdisj_K (fun z ↦ (hK.const_vadd _).inter hF_meas)]
  simp_rw [hshift]
  rw [← measure_iUnion hdisj_F (fun z ↦ hK.inter (hF_meas.const_vadd _)), hcover_F]

end TorusVolume

section Macbeath

private noncomputable def torusCell1D (p : ℕ) (k : ZMod p) : Set (AddCircle (1 : ℝ)) :=
  ((↑) : ℝ → AddCircle (1 : ℝ)) ''
    Set.Ioc ((k.val : ℝ) / (p : ℝ)) (((k.val : ℝ) + 1) / (p : ℝ))

private lemma mem_torusCell1D_iff {p : ℕ} [Fact p.Prime] {k : ZMod p} {x : AddCircle (1 : ℝ)} :
    x ∈ torusCell1D p k ↔
      ((AddCircle.equivIoc (1 : ℝ) 0 x : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ) ∈
        Set.Ioc ((k.val : ℝ) / (p : ℝ)) (((k.val : ℝ) + 1) / (p : ℝ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hk_le : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  refine ⟨fun ⟨r, hr, hrx⟩ ↦ ?_, fun hx ↦
    ⟨((AddCircle.equivIoc (1 : ℝ) 0 x : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ), hx,
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0)⟩⟩
  subst hrx
  have hr01 : r ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    refine ⟨lt_of_le_of_lt (by positivity) hr.1, ?_⟩
    rw [zero_add]
    exact hr.2.trans ((div_le_one hp).mpr hk_le)
  rwa [AddCircle.equivIoc_coe_of_mem hr01]

private lemma measurableSet_torusCell1D (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    MeasurableSet (torusCell1D p k) := by
  have h : torusCell1D p k =
      (fun x : AddCircle (1 : ℝ) ↦
        ((AddCircle.measurableEquivIoc (1 : ℝ) 0 x : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ)) ⁻¹'
        Set.Ioc ((k.val : ℝ) / (p : ℝ)) (((k.val : ℝ) + 1) / (p : ℝ)) :=
    Set.ext fun _ ↦ mem_torusCell1D_iff
  exact h ▸ (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)
    measurableSet_Ioc

private lemma volume_torusCell1D (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    volume (torusCell1D p k) = (p : ℝ≥0∞)⁻¹ := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hk_le : (k.val : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_torusCell1D p k)]
  have hinter : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' torusCell1D p k ∩ Set.Ioc (0 : ℝ) (0 + 1) =
      Set.Ioc ((k.val : ℝ) / (p : ℝ)) (((k.val : ℝ) + 1) / (p : ℝ)) := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨hr1, hr01⟩ ↦ ?_,
      fun hr ↦ ⟨⟨r, hr, rfl⟩, lt_of_le_of_lt (by positivity) hr.1,
        by rw [zero_add]; exact hr.2.trans ((div_le_one hp).mpr hk_le)⟩⟩
    rwa [mem_torusCell1D_iff, AddCircle.equivIoc_coe_of_mem hr01] at hr1
  rw [hinter, Real.volume_Ioc,
    show ((k.val : ℝ) + 1) / p - (k.val : ℝ) / p = (p : ℝ)⁻¹ by field_simp [hp.ne']; ring,
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast]

private lemma pairwise_disjoint_torusCell1D (p : ℕ) [Fact p.Prime] :
    Pairwise fun k₁ k₂ : ZMod p ↦ Disjoint (torusCell1D p k₁) (torusCell1D p k₂) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  intro k₁ k₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [mem_torusCell1D_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (fun h ↦ hne (ZMod.val_injective p h)) with hlt | hgt
  · have := div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt :
      ((k₁.val : ℝ) + 1) ≤ k₂.val) hp.le
    linarith [hx₁.2, hx₂.1]
  · have := div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt :
      ((k₂.val : ℝ) + 1) ≤ k₁.val) hp.le
    linarith [hx₂.2, hx₁.1]

private lemma exists_mem_torusCell1D (p : ℕ) [Fact p.Prime] (x : AddCircle (1 : ℝ)) :
    ∃ k : ZMod p, x ∈ torusCell1D p k := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  set r : ℝ := ((AddCircle.equivIoc (1 : ℝ) 0 x : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ)
  have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIoc (1 : ℝ) 0 x).property
  have hc_pos : 1 ≤ ⌈r * p⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    by linarith [mul_pos hr.1 hp, show r * p ≤ 0 by simpa [h0] using Nat.le_ceil (r * p)]
  have hc_le : ⌈r * p⌉₊ ≤ p := Nat.ceil_le.mpr (by nlinarith [hr.2])
  set m : ℕ := ⌈r * p⌉₊ - 1
  have hm_lt_rp : (m : ℝ) < r * p := by
    by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
  have hrp_le_m1 : r * p ≤ (m : ℝ) + 1 := by
    rw [show (m : ℝ) + 1 = (⌈r * p⌉₊ : ℝ) by exact_mod_cast (by omega : m + 1 = ⌈r * p⌉₊)]
    exact Nat.le_ceil (r * p)
  refine ⟨(m : ZMod p), mem_torusCell1D_iff.mpr ?_⟩
  rw [ZMod.val_natCast_of_lt (by omega : m < p)]
  exact ⟨(div_lt_iff₀ hp).mpr hm_lt_rp, (le_div_iff₀ hp).mpr hrp_le_m1⟩

private noncomputable def torusCube {ι : Type*} (p : ℕ) (g : ι → ZMod p) :
    Set (ι → AddCircle (1 : ℝ)) :=
  Set.univ.pi fun i ↦ torusCell1D p (g i)

private lemma torusCube_add_subset_cthickening {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    {K L : Set (ι → AddCircle (1 : ℝ))} {g₁ g₂ : ι → ZMod p}
    (hx : (torusCube p g₁ ∩ K).Nonempty) (hy : (torusCube p g₂ ∩ L).Nonempty) :
    torusCube p (g₁ + g₂) ⊆ Metric.cthickening (2 / (p : ℝ)) (K + L) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨x, hx_cube, hxK⟩ := hx; obtain ⟨y, hy_cube, hyL⟩ := hy; intro z hz_cube
  refine Metric.mem_cthickening_of_dist_le z (x + y) (2 / (p : ℝ)) (K + L)
    (Set.add_mem_add hxK hyL) ((dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_)
  obtain ⟨u, hu, hux⟩ := hx_cube i (Set.mem_univ i)
  obtain ⟨v, hv, hvy⟩ := hy_cube i (Set.mem_univ i)
  obtain ⟨w, hw, hwz⟩ := hz_cube i (Set.mem_univ i)
  set q : ℕ := ((g₁ i).val + (g₂ i).val) / p
  have hdiv : (g₁ i).val + (g₂ i).val = q * p + ((g₁ + g₂) i).val := by
    simp only [Pi.add_apply, ZMod.val_add, mul_comm q p]; exact (Nat.div_add_mod _ p).symm
  have hdivR : (((g₁ i).val : ℝ) + ((g₂ i).val : ℝ)) / p =
      (q : ℝ) + (((g₁ + g₂) i).val : ℝ) / p := by
    rw [show ((g₁ i).val : ℝ) + ((g₂ i).val : ℝ) = (q : ℝ) * p + (((g₁ + g₂) i).val : ℝ) by
      exact_mod_cast hdiv, add_div, mul_div_cancel_right₀ _ hp.ne']
  rw [Pi.add_apply, ← hwz, ← hux, ← hvy, dist_eq_norm, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_sub, ← sub_sub, ← Real.distToInt_eq_norm_addCircle]
  refine (Real.distToInt_le_abs_sub_int (w - u - v) (-(q : ℤ))).trans ?_
  rw [show (w - u - v) - ((-(q : ℤ) : ℤ) : ℝ) =
      (w - (((g₁ + g₂) i).val : ℝ) / p) -
        (u - ((g₁ i).val : ℝ) / p) - (v - ((g₂ i).val : ℝ) / p) by
      push_cast; linarith [add_div ((g₁ i).val : ℝ) ((g₂ i).val : ℝ) (p : ℝ)], abs_le]
  have hstep : ∀ {a b : ℝ}, a ≤ (b + 1) / p → a - b / p ≤ 1 / p := fun h ↦ by
    rw [add_div] at h; linarith
  have h2p : (2 : ℝ) / (p : ℝ) = 1 / (p : ℝ) + 1 / (p : ℝ) := by ring
  constructor <;> linarith [sub_pos.mpr hw.1, sub_pos.mpr hu.1, sub_pos.mpr hv.1,
    hstep hw.2, hstep hu.2, hstep hv.2]

private lemma macbeath_step_prime {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℕ) [Fact p.Prime] {K L : Set (ι → AddCircle (1 : ℝ))}
    (hK_ne : K.Nonempty) (hL_ne : L.Nonempty) :
    min (1 : ℝ≥0∞) (volume K + volume L) ≤
      volume (Metric.cthickening (2 / (p : ℝ)) (K + L)) + (p : ℝ≥0∞)⁻¹ := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  set d : ℕ := Fintype.card ι; have hd_pos : 1 ≤ d := Fintype.card_pos
  -- Step 1: Discretize `K` and `L` onto the prime-mesh partition `(ι → ZMod p)` of `p ^ d`
  -- disjoint cubes of Haar measure `p ^ (-d)`.
  have hex_cube : ∀ x : ι → AddCircle (1 : ℝ), ∃ g : ι → ZMod p, x ∈ torusCube p g := fun x ↦ by
    choose g hg using fun i ↦ exists_mem_torusCell1D p (x i); exact ⟨g, fun i _ ↦ hg i⟩
  have hdisj_cube : Pairwise fun g₁ g₂ : ι → ZMod p ↦
      Disjoint (torusCube p g₁) (torusCube p g₂) := by
    intro g₁ g₂ hne
    have ⟨i, hi⟩ : ∃ i, g₁ i ≠ g₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (pairwise_disjoint_torusCell1D p hi)
        (hx₁ i (Set.mem_univ i)) (hx₂ i (Set.mem_univ i))
  set A : Finset (ι → ZMod p) := Finset.univ.filter fun g ↦ (torusCube p g ∩ K).Nonempty
  set B : Finset (ι → ZMod p) := Finset.univ.filter fun g ↦ (torusCube p g ∩ L).Nonempty
  have hne_fin : ∀ {S : Set (ι → AddCircle (1 : ℝ))}, S.Nonempty →
      (Finset.univ.filter fun g : ι → ZMod p ↦ (torusCube p g ∩ S).Nonempty).Nonempty := by
    rintro S ⟨x, hx⟩; obtain ⟨g, hg⟩ := hex_cube x
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, ⟨x, hg, hx⟩⟩⟩
  have hA_ne : A.Nonempty := hne_fin hK_ne; have hB_ne : B.Nonempty := hne_fin hL_ne
  -- Step 2: Relate cube counts of `A`, `B`, and `A + B` to Haar volumes of `K`, `L`, and the
  -- `(2 / p)`-thickening of `K + L`.
  have hvol_union : ∀ S : Finset (ι → ZMod p),
      volume (⋃ g ∈ S, torusCube p g) = (S.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := fun S ↦ by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_cube hne)
      (fun g _ ↦ MeasurableSet.univ_pi fun i ↦ measurableSet_torusCell1D p (g i))]
    have hvol : ∀ g : ι → ZMod p, volume (torusCube p g) = (p : ℝ≥0∞)⁻¹ ^ d := fun g ↦ by
      rw [torusCube, volume_pi_pi]
      simp only [volume_torusCell1D, Finset.prod_const, Finset.card_univ, d]
    simp only [hvol, Finset.sum_const, nsmul_eq_mul]
  have hcover_le : ∀ {S : Set (ι → AddCircle (1 : ℝ))} (F : Finset (ι → ZMod p)),
      F = Finset.univ.filter (fun g ↦ (torusCube p g ∩ S).Nonempty) →
      volume S ≤ (F.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := fun {S} F hF ↦ by
    rw [← hvol_union F]; refine measure_mono fun x hx ↦ ?_
    obtain ⟨g, hg⟩ := hex_cube x
    exact Set.mem_biUnion (hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ g, ⟨x, hg, hx⟩⟩) hg
  have hAB_le : ((A + B).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d ≤
      volume (Metric.cthickening (2 / (p : ℝ)) (K + L)) := by
    rw [← hvol_union (A + B)]
    refine measure_mono (Set.iUnion₂_subset fun g hg ↦ ?_)
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Finset.mem_add.mp hg
    exact torusCube_add_subset_cthickening p
      (Finset.mem_filter.mp hg₁).2 (Finset.mem_filter.mp hg₂).2
  -- Step 3: Apply Kneser's addition theorem on `ι → ZMod p` and split on whether the stabilizer
  -- `H` of `A + B` has full order `p ^ d` or order at most `p ^ (d - 1)`.
  set H : Finset (ι → ZMod p) := (A + B).addStabilizer
  have hAB_ne : (A + B).Nonempty := hA_ne.add hB_ne
  have hkneser := Finset.card_add_card_le_card_add_add_card_stabilizer hA_ne hB_ne
  have hH_dvd_amb : H.card ∣ p ^ d := by
    have h2 : Nat.card (AddAction.stabilizer (ι → ZMod p) (A + B)) ∣ Nat.card (ι → ZMod p) :=
      AddSubgroup.card_addSubgroup_dvd_card _
    rw [Nat.card_eq_fintype_card (α := ι → ZMod p), Fintype.card_fun, ZMod.card] at h2
    rwa [Finset.card_addStabilizer_eq_natCard hAB_ne]
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp hH_dvd_amb
  have hpow_mul : (p : ℝ≥0∞) ^ d * (p : ℝ≥0∞)⁻¹ ^ d = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hp_ne hp_top, one_pow]
  rcases eq_or_lt_of_le hk_le with rfl | hk_lt
  · have hle_AB : p ^ d ≤ (A + B).card :=
      hk_eq ▸ Nat.le_of_dvd hAB_ne.card_pos (Finset.card_addStabilizer_dvd_card hAB_ne)
    have hone : (1 : ℝ≥0∞) ≤ volume (Metric.cthickening (2 / (p : ℝ)) (K + L)) := calc
      (1 : ℝ≥0∞) = ((p ^ d : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := by rw [Nat.cast_pow, hpow_mul]
      _ ≤ ((A + B).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := by gcongr
      _ ≤ volume (Metric.cthickening (2 / (p : ℝ)) (K + L)) := hAB_le
    exact (min_le_left _ _).trans (hone.trans le_self_add)
  · have hsum_nat : A.card + B.card ≤ (A + B).card + p ^ (d - 1) := hkneser.trans
      (Nat.add_le_add_left (hk_eq.symm ▸ Nat.pow_le_pow_right hp_prime.pos (by omega)) _)
    have hpow_pred : (p : ℝ≥0∞) ^ (d - 1) * (p : ℝ≥0∞)⁻¹ ^ d = (p : ℝ≥0∞)⁻¹ := by
      conv_lhs => rhs; rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hp_ne hp_top, one_pow, one_mul]
    calc
      min (1 : ℝ≥0∞) (volume K + volume L) ≤ volume K + volume L := min_le_right _ _
      _ ≤ (A.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d + (B.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d :=
        add_le_add (hcover_le A rfl) (hcover_le B rfl)
      _ = ((A.card + B.card : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := by rw [Nat.cast_add, add_mul]
      _ ≤ (((A + B).card + p ^ (d - 1) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d := by gcongr
      _ = ((A + B).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ d +
            (p : ℝ≥0∞) ^ (d - 1) * (p : ℝ≥0∞)⁻¹ ^ d := by rw [Nat.cast_add, Nat.cast_pow, add_mul]
      _ ≤ volume (Metric.cthickening (2 / (p : ℝ)) (K + L)) + (p : ℝ≥0∞)⁻¹ := by
        rw [hpow_pred]; exact add_le_add hAB_le le_rfl

/-- **Macbeath's sumset theorem on the compact unit torus `ι → AddCircle (1 : ℝ)`**:
for any finite index type `ι` and nonempty compact subsets `K, L ⊆ (ι → AddCircle (1 : ℝ))`,
`min 1 (volume K + volume L) ≤ volume (K + L)`. -/
theorem min_one_add_le_volume_add_torus {ι : Type*} [Fintype ι]
    {K L : Set (ι → AddCircle (1 : ℝ))}
    (hK_ne : K.Nonempty) (hL_ne : L.Nonempty)
    (hK_cpt : IsCompact K) (hL_cpt : IsCompact L) :
    min (1 : ℝ≥0∞) (volume K + volume L) ≤ volume (K + L) := by
  by_cases hι : Nonempty ι
  · have hbound : ∀ n : ℕ, min (1 : ℝ≥0∞) (volume K + volume L) ≤
        volume (Metric.cthickening (2 / ((n + 1 : ℕ) : ℝ)) (K + L)) +
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
      obtain ⟨p, hnp, hp_prime⟩ := Nat.exists_infinite_primes (n + 1)
      have : Fact p.Prime := ⟨hp_prime⟩
      have hrad : 2 / (p : ℝ) ≤ 2 / ((n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left zero_le_two
        (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast hnp)
      exact (macbeath_step_prime p hK_ne hL_ne).trans
        (add_le_add (measure_mono (Metric.cthickening_mono hrad _))
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast hnp)))
    have hiInter : (⋂ n : ℕ, Metric.cthickening (2 / ((n + 1 : ℕ) : ℝ)) (K + L)) = K + L := by
      ext z; simp only [Set.mem_iInter, Metric.mem_cthickening_iff]
      refine ⟨fun hz ↦ ?_, fun hz _ ↦ by rw [Metric.infEDist_zero_of_mem hz]; exact zero_le⟩
      have hreal : Filter.Tendsto (fun n : ℕ ↦ 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      rw [← (hK_cpt.add hL_cpt).isClosed.closure_eq]
      exact Metric.mem_closure_iff_infEDist_zero.mpr (le_antisymm
        (ge_of_tendsto (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hreal)
          (Filter.Eventually.of_forall hz)) zero_le)
    have hanti : Antitone fun n : ℕ ↦ Metric.cthickening (2 / ((n + 1 : ℕ) : ℝ)) (K + L) :=
      fun m n hmn ↦ Metric.cthickening_mono (div_le_div_of_nonneg_left zero_le_two
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.add_le_add_right hmn 1)) _
    have htend_vol := tendsto_measure_iInter_atTop
      (fun _ ↦ Metric.isClosed_cthickening.nullMeasurableSet) hanti ⟨0, measure_ne_top volume _⟩
    rw [hiInter] at htend_vol
    have htend_sum : Filter.Tendsto
        (fun n : ℕ ↦ volume (Metric.cthickening (2 / ((n + 1 : ℕ) : ℝ)) (K + L)) +
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) Filter.atTop (𝓝 (volume (K + L))) := by
      simpa only [Function.comp_def, add_zero] using
        htend_vol.add (ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1))
    exact ge_of_tendsto htend_sum (Filter.Eventually.of_forall hbound)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have huniv : K + L = Set.univ := by
      ext z; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      obtain ⟨x, hx⟩ := hK_ne; obtain ⟨y, hy⟩ := hL_ne
      exact (funext fun i ↦ isEmptyElim i : x + y = z) ▸ Set.add_mem_add hx hy
    rw [huniv, volume_torus_univ]; exact min_le_left _ _

/-- **Iterated Macbeath sumset inequality on the compact unit torus `ι → AddCircle (1 : ℝ)`**:
for any nonempty compact `K ⊆ (ι → AddCircle (1 : ℝ))` and `1 ≤ h`,
`min 1 (h * volume K) ≤ volume (Set.sumsetNsmul h K)`. -/
theorem min_one_mul_le_volume_sumsetNsmul_torus {ι : Type*} [Fintype ι]
    {K : Set (ι → AddCircle (1 : ℝ))} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) :
    ∀ {h : ℕ}, 1 ≤ h → min (1 : ℝ≥0∞) ((h : ℝ≥0∞) * volume K) ≤ volume (Set.sumsetNsmul h K)
  | 0, hh => absurd hh (by omega)
  | 1, _ => by simp only [Nat.cast_one, one_mul, Set.sumsetNsmul_one]; exact min_le_right _ _
  | h + 2, _ => by
      have hih := min_one_mul_le_volume_sumsetNsmul_torus hK_ne hK_cpt (h := h + 1) (by omega)
      have hmin : ∀ a b : ℝ≥0∞, min (1 : ℝ≥0∞) (a + b) ≤ min 1 (min 1 a + b) := fun a b ↦ by
        rcases le_total (1 : ℝ≥0∞) a with ha | ha
        · rw [min_eq_left ha]; exact le_min (min_le_left _ _) ((min_le_left _ _).trans le_self_add)
        · rw [min_eq_right ha]
      rw [Set.sumsetNsmul_succ]
      calc min (1 : ℝ≥0∞) (((h + 2 : ℕ) : ℝ≥0∞) * volume K)
          = min 1 (((h + 1 : ℕ) : ℝ≥0∞) * volume K + volume K) := by
            rw [show h + 2 = (h + 1) + 1 by rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        _ ≤ min 1 (min 1 (((h + 1 : ℕ) : ℝ≥0∞) * volume K) + volume K) := hmin _ _
        _ ≤ min 1 (volume (Set.sumsetNsmul (h + 1) K) + volume K) :=
            min_le_min_left 1 (add_le_add hih le_rfl)
        _ ≤ volume (Set.sumsetNsmul (h + 1) K + K) := min_one_add_le_volume_add_torus
            (Set.sumsetNsmul_nonempty hK_ne (h + 1)) hK_ne
            (Set.isCompact_sumsetNsmul hK_cpt (h + 1)) hK_cpt

/-- Tightness and non-vacuity witness for Macbeath's sumset inequality (and `Set.sumsetNsmul`) on
`Fin 1 → AddCircle (1 : ℝ)`: taking `K = L` to be the closed ball of radius `1 / 8` centered at
`0`, both `K` and `L` are nonempty and compact with `volume K = 1 / 4`, and `Set.sumsetNsmul 2 K =
K + L` is the closed ball of radius `1 / 4` achieving
`volume (K + L) = min 1 (volume K + volume L) = 1 / 2`. -/
theorem exists_macbeath_tight_torus :
    ∃ K L : Set (Fin 1 → AddCircle (1 : ℝ)),
      K.Nonempty ∧ L.Nonempty ∧ IsCompact K ∧ IsCompact L ∧
      Set.sumsetNsmul 2 K = K + L ∧
      volume K = ENNReal.ofReal (1 / 4) ∧
      volume (K + L) = min (1 : ℝ≥0∞) (volume K + volume L) ∧
      volume (K + L) = ENNReal.ofReal (1 / 2) := by
  let B₁ : Set (AddCircle (1 : ℝ)) := Metric.closedBall 0 (1 / 8)
  let B₂ : Set (AddCircle (1 : ℝ)) := Metric.closedBall 0 (1 / 4)
  let K : Set (Fin 1 → AddCircle (1 : ℝ)) := Set.univ.pi fun _ ↦ B₁
  have hB₁_add : B₁ + B₁ = B₂ := by
    ext z; simp only [Set.mem_add, B₁, B₂, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ (norm_add_le x y).trans (by linarith), fun hz ↦ ?_⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    set t : ℝ := r - (round r : ℝ)
    have ht_abs : |t| ≤ 1 / 4 := by
      have : ‖(r : AddCircle (1 : ℝ))‖ = |t| := UnitAddCircle.norm_eq; linarith
    have hrt : (r : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
      (QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨-round r, by simp only [zsmul_eq_mul, mul_one, Int.cast_neg]; linarith⟩))
    have hhalf : ‖((t / 2 : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / 8 := by
      rw [← Real.distToInt_eq_norm_addCircle]
      refine (Real.distToInt_le_abs_sub_int (t / 2) 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]; linarith
    exact ⟨((t / 2 : ℝ) : AddCircle (1 : ℝ)), hhalf, ((t / 2 : ℝ) : AddCircle (1 : ℝ)), hhalf,
      by rw [← QuotientAddGroup.mk_add, add_halves, hrt]⟩
  have hKK : K + K = Set.univ.pi fun _ : Fin 1 ↦ B₂ := by
    ext z
    refine ⟨fun ⟨x, hx, y, hy, hxy⟩ i _ ↦
      hxy ▸ hB₁_add ▸ Set.add_mem_add (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i)), fun hz ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_add.mp (hB₁_add.symm ▸ hz 0 (Set.mem_univ 0))
    exact ⟨fun _ ↦ u, fun _ _ ↦ hu, fun _ ↦ v, fun _ _ ↦ hv,
      funext fun i ↦ by rw [Fin.eq_zero i]; exact huv⟩
  have hvolK : volume K = ENNReal.ofReal (1 / 4) := by
    rw [volume_pi_pi]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      B₁, AddCircle.volume_closedBall]; norm_num
  have hvolKK : volume (K + K) = ENNReal.ofReal (1 / 2) := by
    rw [hKK, volume_pi_pi]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, B₂, AddCircle.volume_closedBall]; norm_num
  refine ⟨K, K, ⟨0, fun _ _ ↦ Metric.mem_closedBall_self (by norm_num)⟩,
    ⟨0, fun _ _ ↦ Metric.mem_closedBall_self (by norm_num)⟩,
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (1 / 8),
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (1 / 8), by simp, hvolK, ?_, hvolKK⟩
  rw [hvolK, hvolKK, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

end Macbeath

end MeasureTheory

/-! ### Cassels' Inhomogeneous Transference Theorem -/

namespace Matrix

open MeasureTheory

private noncomputable def torusMkHom (α : Type*) : (α → ℝ) →+ (α → AddCircle (1 : ℝ)) where
  toFun v k := (v k : AddCircle (1 : ℝ))
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp

private lemma exists_int_eq_of_torusMkHom_eq_zero {α : Type*} {w : α → ℝ}
    (hw : torusMkHom α w = 0) : ∃ z : α → ℤ, w = fun k ↦ (z k : ℝ) := by
  have hcoord : ∀ k, ∃ z : ℤ, w k = (z : ℝ) := fun k ↦ by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq_zero_iff _).mp (congrFun hw k))
    exact ⟨z, by simpa using hz.symm⟩
  choose z hz using hcoord
  exact ⟨z, funext hz⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- If `1 < X` and every nonzero integer vector `x` with `|x_j| < X` has some coordinate
`C ≤ Real.distToInt (∑ j, A i j * x j)`, then necessarily `C ≤ 1 / 2`. -/
theorem le_half_of_homogeneous_ge [Nonempty κ] (A : Matrix ι κ ℝ) {C X : ℝ} (hX : 1 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j)) :
    C ≤ 1 / 2 := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  let x₀ : κ → ℤ := Pi.single j₀ 1
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by have := congrFun h j₀; simp [x₀] at this
  have hx₀_lt : ∀ j, |(x₀ j : ℝ)| < X := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [x₀] using hX
    · simp only [x₀, Pi.single_eq_of_ne hj, Int.cast_zero, abs_zero]; linarith
  obtain ⟨i, hi⟩ := hA x₀ hx₀_ne hx₀_lt
  exact hi.trans (Real.distToInt_le_half _)

/-- Under the homogeneous exclusion hypothesis for `0 < C < 1` and `0 < X`, Dirichlet's theorem
forces `X ^ |κ| * C ^ |ι| ≤ 1`. -/
theorem pow_mul_pow_le_one_of_homogeneous_ge [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {C X : ℝ} (hC₀ : 0 < C) (hC₁ : C < 1) (hX₀ : 0 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j)) :
    X ^ Fintype.card κ * C ^ Fintype.card ι ≤ 1 := by
  by_contra hgt; push Not at hgt
  set n : ℕ := Fintype.card κ; set m : ℕ := Fintype.card ι; set V : ℝ := X ^ n * C ^ m
  have hV_pos : 0 < V := zero_lt_one.trans hgt
  have hnm : (0 : ℝ) < (n + m : ℕ) := Nat.cast_pos.mpr (by have := Fintype.card_pos (α := κ); omega)
  set t : ℝ := V⁻¹ ^ ((1 : ℝ) / ((n + m : ℕ) : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hV_pos) _
  have ht_lt : t < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hV_pos.le) (inv_lt_one_of_one_lt₀ hgt) (by positivity)
  have hprod : 1 ≤ (t * X) ^ n * (t * C) ^ m := by
    have ht_pow : t ^ (n + m) = V⁻¹ := by
      rw [← Real.rpow_natCast t (n + m), ← Real.rpow_mul (inv_nonneg.mpr hV_pos.le),
        one_div_mul_cancel hnm.ne', Real.rpow_one]
    rw [show (t * X) ^ n * (t * C) ^ m = t ^ (n + m) * V by simp only [V, mul_pow, pow_add]; ring,
      ht_pow, inv_mul_cancel₀ hV_pos.ne']
  obtain ⟨x, y, hx0, hxP, hxy⟩ := A.exists_int_abs_sum_mul_sub_le (by positivity) (by positivity)
    ((by nlinarith : t * C < C).trans hC₁) hprod
  obtain ⟨i, hi⟩ := hA x hx0 fun j ↦ (hxP j).trans_lt (by nlinarith : t * X < X)
  linarith [(Real.distToInt_le_abs_sub_int (∑ j, A i j * x j) (y i)).trans (hxy i),
    show t * C < C by nlinarith]

/-- Consequently, under `0 < C < 1`, `0 < X`, and the homogeneous lower-bound hypothesis,
the Cassels integer parameter `h = ⌊(X ^ |κ| * C ^ |ι|)⁻¹⌋₊` satisfies `1 ≤ h`. -/
theorem one_le_floor_inv_pow_mul_pow_of_homogeneous_ge [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {C X : ℝ} (hC₀ : 0 < C) (hC₁ : C < 1) (hX₀ : 0 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j)) :
    1 ≤ ⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ :=
  (Nat.le_floor_iff (by positivity)).mpr (by
    simpa using (one_le_inv₀ (by positivity)).mpr
      (A.pow_mul_pow_le_one_of_homogeneous_ge hC₀ hC₁ hX₀ hA))

/-- Equivalence of the Cassels integer parameter `⌊(X ^ |κ| * C ^ |ι|)⁻¹⌋₊` with the negative
real-power form `⌊X ^ (-(|κ| : ℝ)) * C ^ (-(|ι| : ℝ))⌋₊` for `0 < C` and `0 < X`. -/
theorem floor_inv_pow_mul_pow_eq_rpow_neg {C X : ℝ} (hC : 0 < C) (hX : 0 < X) :
    ⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ =
      ⌊X ^ (-(Fintype.card κ : ℝ)) * C ^ (-(Fintype.card ι : ℝ))⌋₊ := by
  rw [mul_inv, Real.rpow_neg hX.le, Real.rpow_neg hC.le, Real.rpow_natCast, Real.rpow_natCast]

omit [Fintype ι] in
private lemma torusMk_injOn_shear_Icc
    (A : Matrix ι κ ℝ) {C X θ : ℝ} (hC : 0 < C) (hX : 0 < X) (hC₁ : C < 1) (hθ_lt : θ < 1)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j))
    (T : (κ ⊕ ι → ℝ) →ₗ[ℝ] (κ ⊕ ι → ℝ))
    (hT : ∀ v, T v = Sum.elim (fun j ↦ v (.inl j))
      (fun i ↦ ∑ j, A i j * v (.inl j) - v (.inr i))) :
    let r : κ ⊕ ι → ℝ := Sum.elim (fun _ ↦ θ * X / 2) (fun _ ↦ θ * C / 2)
    Set.InjOn (fun (v : κ ⊕ ι → ℝ) k ↦ (v k : AddCircle (1 : ℝ))) (T ⁻¹' Set.Icc (-r) r) := by
  intro r u hu v hv huv
  obtain ⟨z, hz⟩ := exists_int_eq_of_torusMkHom_eq_zero
    (by rw [map_sub]; exact sub_eq_zero.mpr huv : torusMkHom (κ ⊕ ι) (u - v) = 0)
  have hTdiff : ∀ k, |T (fun k ↦ (z k : ℝ)) k| ≤ 2 * r k := fun k ↦ by
    rw [← hz, map_sub, Pi.sub_apply]
    calc |T u k - T v k| ≤ |T u k| + |T v k| := abs_sub _ _
      _ ≤ r k + r k := add_le_add (abs_le.mpr ⟨hu.1 k, hu.2 k⟩) (abs_le.mpr ⟨hv.1 k, hv.2 k⟩)
      _ = 2 * r k := by ring
  have hx_lt : ∀ j, |(z (.inl j) : ℝ)| < X := fun j ↦ by
    have h1 := hTdiff (.inl j); simp only [hT, r, Sum.elim_inl] at h1; nlinarith
  have hy_lt : ∀ i, |∑ j, A i j * (z (.inl j) : ℝ) - (z (.inr i) : ℝ)| < C := fun i ↦ by
    have h1 := hTdiff (.inr i); simp only [hT, r, Sum.elim_inr] at h1; nlinarith
  have hx_zero : (fun j ↦ z (.inl j)) = 0 := by
    by_contra hxne; obtain ⟨i, hi⟩ := hA (fun j ↦ z (.inl j)) hxne hx_lt
    linarith [(Real.distToInt_le_abs_sub_int (∑ j, A i j * (z (.inl j) : ℝ))
      (z (.inr i))).trans_lt (hy_lt i)]
  have hy_zero : ∀ i, z (.inr i) = 0 := fun i ↦ by
    have hi := hy_lt i; have hx0 : ∀ j, z (.inl j) = 0 := congrFun hx_zero
    simp only [hx0, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_sub, abs_neg] at hi
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi.trans hC₁)
  refine funext fun k ↦ sub_eq_zero.mp ?_
  cases k with
  | inl j => simpa [congrFun hx_zero j] using congrFun hz (.inl j)
  | inr i => simpa [hy_zero i] using congrFun hz (.inr i)

private lemma exists_int_distToInt_sub_lt_of_one_lt [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {C X : ℝ} (hC : 0 < C) (hX_gt : 1 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j))
    (α : ι → ℝ) :
    ∃ x : κ → ℤ,
      (∀ i, Real.distToInt (∑ j, A i j * x j - α i) <
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * C) ∧
      (∀ j, |(x j : ℝ)| <
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * X) := by
  classical
  -- Step 1: Choose a contraction factor `θ ∈ (0, 1)` with `(h + 1) * θ ^ (n + m) * V > 1`.
  set n : ℕ := Fintype.card κ; set m : ℕ := Fintype.card ι; set V : ℝ := X ^ n * C ^ m
  have hX : 0 < X := zero_lt_one.trans hX_gt
  have hV_pos : 0 < V := by positivity
  set h : ℕ := ⌊V⁻¹⌋₊
  have hh_gt : V⁻¹ < (h : ℝ) + 1 := Nat.lt_floor_add_one V⁻¹
  have hC₁ : C < 1 := (A.le_half_of_homogeneous_ge hX_gt hA).trans_lt (by norm_num)
  have hh_pos : 1 ≤ h := A.one_le_floor_inv_pow_mul_pow_of_homogeneous_ge hC hC₁ hX hA
  set W : ℝ := ((h : ℝ) + 1) * V
  have hW_gt : 1 < W := by
    have := mul_lt_mul_of_pos_right hh_gt hV_pos; rwa [inv_mul_cancel₀ hV_pos.ne'] at this
  have hnm : (0 : ℝ) < (n + m : ℕ) := Nat.cast_pos.mpr (by have := Fintype.card_pos (α := κ); omega)
  set η : ℝ := (1 + W⁻¹) / 2
  have hη_gt : W⁻¹ < η := by dsimp only [η]; linarith [inv_lt_one_of_one_lt₀ hW_gt]
  have hη_pos : 0 < η := (inv_pos.mpr (zero_lt_one.trans hW_gt)).trans hη_gt
  set θ : ℝ := η ^ ((1 : ℝ) / ((n + m : ℕ) : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hη_pos _
  have hθ_lt : θ < 1 := Real.rpow_lt_one hη_pos.le
    (by dsimp only [η]; linarith [inv_lt_one_of_one_lt₀ hW_gt]) (by positivity)
  have hθ_vol_gt : 1 < ((h : ℝ) + 1) * (θ ^ (n + m) * V) := by
    have hθ_pow : θ ^ (n + m) = η := by
      rw [← Real.rpow_natCast θ (n + m), ← Real.rpow_mul hη_pos.le,
        one_div_mul_cancel hnm.ne', Real.rpow_one]
    rw [show ((h : ℝ) + 1) * (θ ^ (n + m) * V) = η * W by rw [hθ_pow]; ring]
    have := mul_lt_mul_of_pos_right hη_gt (zero_lt_one.trans hW_gt)
    rwa [inv_mul_cancel₀ (zero_lt_one.trans hW_gt).ne'] at this
  -- Step 2: Form the unimodular involutive shear `T(u, v) = (u, A u - v)` and the sheared
  -- convex compact box `K = T ⁻¹' [-r, r]` of Lebesgue measure `θ ^ (n + m) * V`.
  set T : (κ ⊕ ι → ℝ) →ₗ[ℝ] (κ ⊕ ι → ℝ) := toLin' (fromBlocks 1 0 A (-1))
  have hT : ∀ v, T v = Sum.elim (fun j ↦ v (.inl j))
      (fun i ↦ ∑ j, A i j * v (.inl j) - v (.inr i)) := fun v ↦ by
    ext (j | i) <;> simp [T, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
  have hTT : Function.Involutive T := fun v ↦ by ext (j | i) <;> simp [hT]
  have hdet : |LinearMap.det T| = 1 := by
    have h2 := congrArg LinearMap.det (LinearMap.ext hTT : T ∘ₗ T = LinearMap.id)
    rw [LinearMap.det_comp, LinearMap.det_id] at h2
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs, sq, h2])
  set r : κ ⊕ ι → ℝ := Sum.elim (fun _ ↦ θ * X / 2) (fun _ ↦ θ * C / 2)
  set K : Set (κ ⊕ ι → ℝ) := T ⁻¹' Set.Icc (-r) r
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by
    cases k <;> simp only [r, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have hK_ne : K.Nonempty := ⟨0, by
    simpa only [K, Set.mem_preimage, map_zero, Set.mem_Icc] using
      ⟨fun k ↦ neg_nonpos.mpr (hr0 k), hr0⟩⟩
  have hK_cpt : IsCompact K := by
    have hK_eq : T '' Set.Icc (-r) r = K := congrFun hTT.image_eq_preimage_symm _
    exact hK_eq ▸ isCompact_Icc.image (LinearMap.continuous_of_finiteDimensional T)
  have hvol_K : volume K = ENNReal.ofReal (θ ^ (n + m) * V) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simp [← abs_ne_zero, hdet]), abs_inv, hdet,
      inv_one, ENNReal.ofReal_one, one_mul, Real.volume_Icc_pi, Fintype.prod_sum_type]
    simp only [r, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, sub_neg_eq_add, add_halves,
      Finset.prod_const, Finset.card_univ]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [V, n, m, mul_pow, pow_add]; ring
  -- Step 3: Project `K` injectively to `Aset = π '' K` on the unit torus and apply Macbeath's
  -- iterated sumset bound to force `Set.sumsetNsmul h Aset` to meet `π (T (0, α)) +ᵥ Aset`.
  let π : (κ ⊕ ι → ℝ) →+ (κ ⊕ ι → AddCircle (1 : ℝ)) := torusMkHom (κ ⊕ ι)
  have hπ_cont : Continuous π :=
    continuous_pi fun k ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply k)
  have hπ_inj : Set.InjOn π K := torusMk_injOn_shear_Icc A hC hX hC₁ hθ_lt hA T hT
  set Aset : Set (κ ⊕ ι → AddCircle (1 : ℝ)) := π '' K
  have hvol_Aset : volume Aset = ENNReal.ofReal (θ ^ (n + m) * V) :=
    (volume_image_torus_of_injOn hK_cpt.measurableSet hπ_inj).trans hvol_K
  have hmac :=
    min_one_mul_le_volume_sumsetNsmul_torus (hK_ne.image π) (hK_cpt.image hπ_cont) hh_pos
  set αvec : κ ⊕ ι → ℝ := Sum.elim (0 : κ → ℝ) α
  set P : κ ⊕ ι → AddCircle (1 : ℝ) := π (T αvec)
  have hinter_ne : (Set.sumsetNsmul h Aset ∩ (P +ᵥ Aset)).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hPA_cpt : IsCompact (P +ᵥ Aset) := (hK_cpt.image hπ_cont).image (continuous_const_vadd P)
    have hsum_le : volume (Set.sumsetNsmul h Aset) + volume Aset ≤ 1 := by
      rw [← measure_vadd _ P Aset, ← measure_union (Set.disjoint_iff_inter_eq_empty.mpr hempty)
        hPA_cpt.measurableSet, ← volume_torus_univ (ι := κ ⊕ ι)]
      exact measure_mono (Set.subset_univ _)
    have hAset_pos : 0 < volume Aset := by rw [hvol_Aset, ENNReal.ofReal_pos]; positivity
    have hgt_one : (1 : ℝ≥0∞) < ((h : ℝ≥0∞) + 1) * volume Aset := by
      rw [hvol_Aset, ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_add (Nat.cast_nonneg h) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hθ_vol_gt
    rcases le_total (1 : ℝ≥0∞) ((h : ℝ≥0∞) * volume Aset) with hge | hle
    · rw [min_eq_left hge] at hmac
      exact (ENNReal.lt_add_right ENNReal.one_ne_top hAset_pos.ne').not_ge
        ((add_le_add hmac le_rfl).trans hsum_le)
    · rw [min_eq_right hle] at hmac; rw [add_mul, one_mul] at hgt_one
      exact hgt_one.not_ge ((add_le_add hmac le_rfl).trans hsum_le)
  -- Step 4: Lift an intersection point via convexity (`K^(h) = h • K`) to an integer vector
  -- `z = (x, y)` and read off the strict inhomogeneous bounds from `T z - αvec = T v - h • T u₀`.
  obtain ⟨q, hq_sum, hq_trans⟩ := hinter_ne
  rw [← Set.image_sumsetNsmul π h K,
    Convex.sumsetNsmul_eq_smul (𝕜 := ℝ) ((convex_Icc (-r) r).linear_preimage T) (Or.inl hh_pos)]
    at hq_sum
  obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu_eq⟩ := hq_sum
  obtain ⟨_, ⟨v, hv, rfl⟩, hv_eq⟩ := Set.mem_vadd_set.mp hq_trans
  obtain ⟨z, hz⟩ := exists_int_eq_of_torusMkHom_eq_zero (w := T αvec + v - (h : ℝ) • u₀) (by
    change π (T αvec + v - (h : ℝ) • u₀) = 0
    rw [map_sub, map_add, sub_eq_zero, hu_eq]; simpa [P, vadd_eq_add] using hv_eq)
  have hTz : T (fun k ↦ (z k : ℝ)) - αvec = T v - (h : ℝ) • T u₀ := by
    rw [← hz, map_sub, map_add, hTT αvec, map_smul]; abel
  have hbound_k : ∀ k, |(T (fun k ↦ (z k : ℝ)) - αvec) k| ≤ ((h : ℝ) + 1) * r k := fun k ↦ by
    rw [hTz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc |T v k - (h : ℝ) * T u₀ k| ≤ |T v k| + (h : ℝ) * |T u₀ k| := by
          simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)] using
            abs_sub (T v k) ((h : ℝ) * T u₀ k)
      _ ≤ r k + (h : ℝ) * r k := add_le_add (abs_le.mpr ⟨hv.1 k, hv.2 k⟩)
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hu₀.1 k, hu₀.2 k⟩) (Nat.cast_nonneg h))
      _ = ((h : ℝ) + 1) * r k := by ring
  refine ⟨fun j ↦ z (.inl j), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hbound_k (.inr i); simp only [Pi.sub_apply, hT, αvec, r, Sum.elim_inr] at hi
    calc Real.distToInt (∑ j, A i j * (z (.inl j) : ℝ) - α i)
          ≤ |(∑ j, A i j * (z (.inl j) : ℝ) - α i) - (z (.inr i) : ℝ)| :=
            Real.distToInt_le_abs_sub_int _ (z (.inr i))
      _ = |∑ j, A i j * (z (.inl j) : ℝ) - (z (.inr i) : ℝ) - α i| := by ring_nf
      _ ≤ ((h : ℝ) + 1) * (θ * C / 2) := hi
      _ < ((h : ℝ) + 1) / 2 * C := by
            linarith [mul_lt_mul_of_pos_right hθ_lt (show 0 < ((h : ℝ) + 1) / 2 * C by positivity)]
  · have hj := hbound_k (.inl j)
    simp only [Pi.sub_apply, hT, αvec, r, Sum.elim_inl, Pi.zero_apply, sub_zero] at hj
    linarith [mul_lt_mul_of_pos_right hθ_lt (show 0 < ((h : ℝ) + 1) / 2 * X by positivity)]

/-- **Cassels' Inhomogeneous Transference Theorem (strict form, unconditional for `0 < C, X`)**:
Let `A : Matrix ι κ ℝ` with nonempty finite `ι, κ` and `0 < C`, `0 < X`. Suppose that every
nonzero integer vector `x : κ → ℤ` with `|x_j| < X` for all `j` satisfies
`C ≤ Real.distToInt (∑ j, A i j * x j)` for some `i`. Put
`h := ⌊(X ^ |κ| * C ^ |ι|)⁻¹⌋₊`. Then for every inhomogeneous target `α : ι → ℝ`, there exists
an integer vector `x : κ → ℤ` such that
`Real.distToInt (∑ j, A i j * x j - α i) < ((h : ℝ) + 1) / 2 * C` for all `i` and
`|(x j : ℝ)| < ((h : ℝ) + 1) / 2 * X` for all `j`. -/
theorem exists_int_distToInt_sub_lt_of_homogeneous_ge [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j))
    (α : ι → ℝ) :
    ∃ x : κ → ℤ,
      (∀ i, Real.distToInt (∑ j, A i j * x j - α i) <
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * C) ∧
      (∀ j, |(x j : ℝ)| <
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * X) := by
  rcases le_or_gt X 1 with hX_le | hX_gt
  · set V : ℝ := X ^ Fintype.card κ * C ^ Fintype.card ι
    have hV_pos : 0 < V := by positivity
    have hh_gt : V⁻¹ < (⌊V⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one V⁻¹
    refine ⟨0, fun i ↦ ?_, fun _ ↦ by
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; positivity⟩
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_sub,
      Real.distToInt_neg]
    rcases le_or_gt C 1 with hC_le | hC_gt
    · have hV_le : V ≤ C := by
        simpa using mul_le_mul (pow_le_one₀ hX.le hX_le)
          (pow_le_pow_of_le_one hC.le hC_le Fintype.card_pos) (by positivity) zero_le_one
      have h1 : (1 : ℝ) < ((⌊V⁻¹⌋₊ : ℝ) + 1) * C := (inv_mul_cancel₀ hC.ne').symm.trans_lt
        ((mul_le_mul_of_nonneg_right (inv_anti₀ hV_pos hV_le) hC.le).trans_lt
          (mul_lt_mul_of_pos_right hh_gt hC))
      exact (Real.distToInt_le_half (α i)).trans_lt (by linarith)
    · exact (Real.distToInt_le_half (α i)).trans_lt (by
        have : (0 : ℝ) ≤ (⌊V⁻¹⌋₊ : ℝ) := Nat.cast_nonneg _; nlinarith)
  · exact exists_int_distToInt_sub_lt_of_one_lt A hC hX_gt hA α

/-- **Cassels' Inhomogeneous Transference Theorem (unconditional non-strict form)**:
for all `0 < C`, `0 < X`, if every nonzero `x : κ → ℤ` with `|x_j| < X` satisfies
`C ≤ Real.distToInt (∑ j, A i j * x j)` for some `i`, then for every `α : ι → ℝ`, there exists
`x : κ → ℤ` with `Real.distToInt (∑ j, A i j * x j - α i) ≤ ((h : ℝ) + 1) / 2 * C` and
`|(x j : ℝ)| ≤ ((h : ℝ) + 1) / 2 * X`, where `h = ⌊(X ^ |κ| * C ^ |ι|)⁻¹⌋₊`. -/
theorem exists_int_distToInt_sub_le_of_homogeneous_ge [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hA : ∀ x : κ → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j))
    (α : ι → ℝ) :
    ∃ x : κ → ℤ,
      (∀ i, Real.distToInt (∑ j, A i j * x j - α i) ≤
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * C) ∧
      (∀ j, |(x j : ℝ)| ≤
        ((⌊(X ^ Fintype.card κ * C ^ Fintype.card ι)⁻¹⌋₊ : ℝ) + 1) / 2 * X) := by
  obtain ⟨x, hx₁, hx₂⟩ := A.exists_int_distToInt_sub_lt_of_homogeneous_ge hC hX hA α
  exact ⟨x, fun i ↦ (hx₁ i).le, fun j ↦ (hx₂ j).le⟩

/-- Concrete positive witness for Cassels' inhomogeneous transference theorem:
taking the `1 × 1` matrix `A = (1 / 2)`, `C = 1 / 2`, and `X = 2`, the homogeneous exclusion
hypothesis holds with `h = 1`, and every target `α : Fin 1 → ℝ` admits `x : Fin 1 → ℤ` with
`Real.distToInt ((A x)_0 - α 0) < 1 / 2` and `|x 0| < 2`. -/
theorem exists_cassels_transference_positive_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (C X : ℝ),
      0 < C ∧ 0 < X ∧
      (∀ x : Fin 1 → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
        ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j)) ∧
      ⌊(X ^ Fintype.card (Fin 1) * C ^ Fintype.card (Fin 1))⁻¹⌋₊ = 1 ∧
      ∀ α : Fin 1 → ℝ, ∃ x : Fin 1 → ℤ,
        (∀ i, Real.distToInt (∑ j, A i j * x j - α i) < 1 / 2) ∧
        (∀ j, |(x j : ℝ)| < 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hA : ∀ x : Fin 1 → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < (2 : ℝ)) →
      ∃ i : Fin 1, (1 / 2 : ℝ) ≤ Real.distToInt (∑ j, A i j * x j) := by
    intro x hx0 hx2; refine ⟨0, ?_⟩
    have hx_ne : x 0 ≠ 0 := fun h ↦ hx0 (funext fun j ↦ by rw [Fin.eq_zero j]; exact h)
    obtain ⟨h1, h2⟩ := abs_lt.mp (by exact_mod_cast hx2 0 : |x 0| < 2)
    simp only [A, Fin.sum_univ_one, of_apply]
    rcases (by omega : x 0 = 1 ∨ x 0 = -1) with h | h
    · rw [h, Int.cast_one, mul_one, Real.distToInt_half]
    · rw [h, Int.cast_neg, Int.cast_one, mul_neg_one, Real.distToInt_neg, Real.distToInt_half]
  have hh : ⌊((2 : ℝ) ^ Fintype.card (Fin 1) * (1 / 2 : ℝ) ^ Fintype.card (Fin 1))⁻¹⌋₊ = 1 := by
    norm_num
  refine ⟨A, 1 / 2, 2, by norm_num, by norm_num, hA, hh, fun α ↦ ?_⟩
  obtain ⟨x, hx₁, hx₂⟩ := A.exists_int_distToInt_sub_lt_of_homogeneous_ge
    (C := 1 / 2) (X := 2) (by norm_num) (by norm_num) hA α
  rw [hh] at hx₁ hx₂
  exact ⟨x, fun i ↦ by simpa using hx₁ i, fun j ↦ by simpa using hx₂ j⟩

/-- Concrete negative witness showing that the homogeneous lower-bound hypothesis in Cassels'
inhomogeneous transference theorem cannot be omitted: for the zero `1 × 1` matrix `A = (0)`,
`C = 1 / 3`, `X = 3`, and `α = fun _ ↦ 1 / 2`, we have `h = 1` and `((h + 1) / 2) * C = 1 / 3`, yet
every `x : Fin 1 → ℤ` has `Real.distToInt ((A x)_0 - α 0) = 1 / 2 > 1 / 3`, violating even the
non-strict conclusion. -/
theorem exists_cassels_transference_negative_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (C X : ℝ) (α : Fin 1 → ℝ),
      0 < C ∧ 0 < X ∧
      ¬ (∀ x : Fin 1 → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
          ∃ i, C ≤ Real.distToInt (∑ j, A i j * x j)) ∧
      ¬ ∃ x : Fin 1 → ℤ,
          (∀ i, Real.distToInt (∑ j, A i j * x j - α i) ≤
            ((⌊(X ^ Fintype.card (Fin 1) * C ^ Fintype.card (Fin 1))⁻¹⌋₊ : ℝ) + 1) / 2 * C) ∧
          (∀ j, |(x j : ℝ)| ≤
            ((⌊(X ^ Fintype.card (Fin 1) * C ^ Fintype.card (Fin 1))⁻¹⌋₊ : ℝ) + 1) / 2 * X) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
  refine ⟨A, 1 / 3, 3, fun _ ↦ 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
  · intro hA
    obtain ⟨i, hi⟩ := hA (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)) (fun _ ↦ by norm_num)
    rw [Fin.eq_zero i] at hi
    simp only [A, Fin.sum_univ_one, of_apply, zero_mul, Real.distToInt_zero] at hi
    norm_num at hi
  · rintro ⟨x, hx₁, -⟩
    have h0 := hx₁ 0
    rw [show ⌊((3 : ℝ) ^ Fintype.card (Fin 1) * (1 / 3 : ℝ) ^ Fintype.card (Fin 1))⁻¹⌋₊ = 1 by
      norm_num] at h0
    simp only [A, Fin.sum_univ_one, of_apply, zero_mul,
      zero_sub, Real.distToInt_neg, Real.distToInt_half] at h0
    norm_num at h0

end Matrix

/-! ### Strict-Bound Simultaneous Dirichlet Lemma -/

namespace Real

/-- **Strict-bound simultaneous Dirichlet approximation theorem**: for any nonempty finite family
`α : ι → ℝ` and any real `X > 1`, there exists an integer `m : ℤ` with `0 < m`, `(m : ℝ) < X`,
and `Real.distToInt ((m : ℝ) * α i) ≤ X ^ (-(1 : ℝ) / Fintype.card ι)` for all `i : ι`. -/
theorem exists_pos_int_lt_distToInt_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) {X : ℝ} (hX : 1 < X) :
    ∃ m : ℤ, 0 < m ∧ (m : ℝ) < X ∧
      ∀ i, Real.distToInt ((m : ℝ) * α i) ≤ X ^ (-(1 : ℝ) / Fintype.card ι) := by
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set M : ℕ := ⌈X⌉₊ - 1
  have hceil_gt : 1 < ⌈X⌉₊ := Nat.lt_ceil.mpr (by simpa using hX)
  have hM_pos : 1 ≤ M := by omega
  have hM_lt : (M : ℝ) < X := Nat.lt_ceil.mp (by omega)
  have hM_int_lt : ∀ y : ℤ, (y : ℝ) < X → y ≤ (M : ℤ) := fun y hy ↦ by
    by_contra hgt; push Not at hgt
    have : (⌈X⌉₊ : ℝ) ≤ y := by exact_mod_cast (by omega : (⌈X⌉₊ : ℤ) ≤ y)
    linarith [Nat.le_ceil X]
  set S : Finset ℤ := Finset.Icc 1 (M : ℤ)
  let err : ℤ → ℝ := fun m ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.distToInt ((m : ℝ) * α i)
  obtain ⟨m, hmS, hm_min⟩ :=
    Finset.exists_min_image S err ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hM_pos⟩⟩
  let P : ℕ → ℝ := fun n ↦ X - (X - (M : ℝ)) / ((n : ℝ) + 2)
  have herr_le : ∀ n : ℕ, err m ≤ (P n) ^ (-(1 : ℝ) / Fintype.card ι) := fun n ↦ by
    have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < (X - (M : ℝ)) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hM_lt) hden_pos
    have hfrac_lt : (X - (M : ℝ)) / ((n : ℝ) + 2) < X - (M : ℝ) :=
      (div_lt_iff₀ hden_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hP_gt_one : 1 < P n :=
      lt_of_le_of_lt (by exact_mod_cast hM_pos) (by dsimp only [P]; linarith : (M : ℝ) < P n)
    have hP_pos : 0 < P n := zero_lt_one.trans hP_gt_one
    obtain ⟨x, y, hy_pos, hy_le, hxy⟩ :=
      TauCeti.simultaneous_dirichlet α (Real.one_lt_rpow hP_gt_one (div_pos one_pos hd_pos))
    rw [← Real.rpow_natCast _ (Fintype.card ι), ← Real.rpow_mul hP_pos.le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hy_le
    simp_rw [← Real.rpow_neg hP_pos.le, ← neg_div] at hxy
    refine (hm_min y (Finset.mem_Icc.mpr
      ⟨hy_pos, hM_int_lt y (hy_le.trans_lt (by dsimp only [P]; linarith))⟩)).trans
        (Finset.sup'_le _ _ fun i _ ↦ (Real.distToInt_le_abs_sub_int _ (x i)).trans
          (by rw [abs_sub_comm, mul_comm]; exact hxy i))
  have hP_tend : Filter.Tendsto P Filter.atTop (𝓝 X) := by
    have hfrac : Filter.Tendsto (fun n : ℕ ↦ (X - (M : ℝ)) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [P, sub_zero] using (tendsto_const_nhds (x := X)).sub hfrac
  have herr_final := ge_of_tendsto
    ((ContinuousAt.rpow_const continuousAt_id (Or.inl hX_pos.ne')).tendsto.comp hP_tend)
    (Filter.Eventually.of_forall herr_le)
  have hm_bounds := Finset.mem_Icc.mp hmS
  exact ⟨m, by omega, lt_of_le_of_lt (by exact_mod_cast hm_bounds.2) hM_lt, fun i ↦
    (Finset.le_sup' (fun j ↦ Real.distToInt ((m : ℝ) * α j)) (Finset.mem_univ i)).trans herr_final⟩

end Real
