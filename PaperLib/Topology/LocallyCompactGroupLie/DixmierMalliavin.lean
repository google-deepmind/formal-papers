module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.LocallyCompactGroupLie.BruhatFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Normed

import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.Factorization
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Unimodularity, Haar Convolution, and the Dixmier–Malliavin Theorem

This module develops unimodular locally compact topological groups
(`MeasureTheory.IsUnimodularGroup`) with abelian and compact unimodularity and the
non-unimodular second-countable dyadic affine semidirect product
$\mathbb{Z} \ltimes_2 \mathbb{R}$, specializes the complex Haar convolution $*$-algebra
$(C_c(G, \mathbb{C}), \star_\mu, {}^*)$ (`MeasureTheory.haarConv`, `MeasureTheory.haarStar`) from
`TauCeti.CStarAction`, proves unconditional (under standard Lean axioms) convolution factorization
base cases on
locally profinite groups (including discrete groups, `CantorGroup`, and compact $p$-adic groups
`Multiplicative ℤ_[p]`) as well as the positive-dimensional compact Lie witness on `Circle`,
provides (under standard Lean axioms) hypothesis-sharpness counterexamples for compact support and
the Haar-measure
assumption, and states the canonical Dixmier–Malliavin smooth factorization megatheorem
(`TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable`) together with its smooth Lie-group
and unimodular $*$-convolution corollaries.

## Main declarations

- `MeasureTheory.IsUnimodularGroup`, `MeasureTheory.isUnimodularGroup_of_commGroup`,
  `MeasureTheory.isUnimodularGroup_of_compactSpace`, `MeasureTheory.isUnimodularGroup_circle`,
  `MeasureTheory.exists_nontrivial_isUnimodularGroup`, `MeasureTheory.exists_not_isUnimodularGroup`,
  `MeasureTheory.exists_secondCountable_not_isUnimodularGroup`:
  unimodularity of locally compact topological groups, abelian and compact unimodularity, and
  nontrivial positive and negative (second-countable) witnesses (`Circle` vs
  $\mathbb{Z} \ltimes_2 \mathbb{R}$).
- `MeasureTheory.haarConv`, `MeasureTheory.haarStar`,
  `TopologicalGroup.IsBruhatSmooth.haarStar_of_unimodular`: complex Haar convolution $\star_\mu$
  and modular involution ${}^*$ on $C_c(G, \mathbb{C})$, associativity, $L^1(\mu)$
  submultiplicativity, $L^1(\mu)$ star isometricity, and Bruhat smoothness of `haarStar` on
  unimodular groups.
- `TopologicalGroup.IsBruhatConvFactorizable`,
  `TopologicalGroup.isBruhatConvFactorizable_of_isLocallyProfinite`,
  `TopologicalGroup.isBruhatConvFactorizable_of_discreteTopology`,
  `TopologicalGroup.isBruhatConvFactorizable_of_padicInt`,
  `TopologicalGroup.isBruhatConvFactorizable_const_one_cantorGroup`,
  `TopologicalGroup.isBruhatConvFactorizable_coe_circle`,
  `TopologicalGroup.not_isBruhatConvFactorizable_const_one_multiplicative_int`,
  `TopologicalGroup.not_isBruhatConvFactorizable_zero_measure`,
  `TopologicalGroup.exists_nontrivial_isBruhatConvFactorizable`,
  `TopologicalGroup.exists_nontrivial_not_isBruhatConvFactorizable`,
  `TopologicalGroup.exists_nontrivial_isBruhatSmooth_not_isBruhatConvFactorizable_zero_measure`:
  finite Bruhat convolution factorizability, unconditional base cases under standard Lean axioms
  (locally profinite,
  discrete, $p$-adic integers, `CantorGroup`, and `Circle`), and sharpness in Lean with standard
  axioms witnesses.
- `TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable`,
  `TopologicalGroup.isBruhatConvFactorizable_of_isSmoothCompactlySupported`,
  `TopologicalGroup.exists_finset_sum_haarStar_haarConv_of_unimodular`: the canonical
  Dixmier–Malliavin smooth factorization megatheorem on locally compact Hausdorff groups and its
  smooth real Lie-group and unimodular $*$-convolution corollaries.

## Source correspondence

- `MeasureTheory.IsUnimodularGroup`,
  `MeasureTheory.haarConv`, `MeasureTheory.haarStar`, `TopologicalGroup.IsBruhatConvFactorizable`,
  `TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable`
- `MeasureTheory.IsUnimodularGroup`,
  `MeasureTheory.haarConv`, `MeasureTheory.haarStar`,
  `TopologicalGroup.IsBruhatConvFactorizable`
-
  `MeasureTheory.isUnimodularGroup_of_commGroup`,
  `MeasureTheory.isUnimodularGroup_of_compactSpace`,
  `MeasureTheory.isUnimodularGroup_circle`,
  `MeasureTheory.exists_nontrivial_isUnimodularGroup`,
  `MeasureTheory.exists_not_isUnimodularGroup`,
  `MeasureTheory.exists_secondCountable_not_isUnimodularGroup`,
  `MeasureTheory.IsUnimodularGroup.haarStar_apply`, `MeasureTheory.haarConv_assoc`,
  `MeasureTheory.integral_norm_haarConv_le`, `MeasureTheory.haarStar_haarStar`,
  `MeasureTheory.haarStar_haarConv`, `MeasureTheory.integral_norm_haarStar`,
  `TopologicalGroup.IsBruhatSmooth.haarStar_of_unimodular`
-
  `TopologicalGroup.isBruhatConvFactorizable_zero`, `TopologicalGroup.IsBruhatConvFactorizable.add`,
  `TopologicalGroup.IsBruhatConvFactorizable.finset_sum`,
  `TopologicalGroup.IsBruhatConvFactorizable.translate_right`,
  `TopologicalGroup.isBruhatConvFactorizable_of_isLocallyProfinite`,
  `TopologicalGroup.isBruhatConvFactorizable_of_discreteTopology`,
  `TopologicalGroup.isBruhatConvFactorizable_of_padicInt`,
  `TopologicalGroup.isBruhatConvFactorizable_const_one_cantorGroup`,
  `TopologicalGroup.isBruhatConvFactorizable_coe_circle`,
  `TopologicalGroup.not_isBruhatConvFactorizable_const_one_multiplicative_int`,
  `TopologicalGroup.not_isBruhatConvFactorizable_zero_measure`,
  `TopologicalGroup.exists_nontrivial_isBruhatConvFactorizable`,
  `TopologicalGroup.exists_nontrivial_not_isBruhatConvFactorizable`,
  `TopologicalGroup.exists_nontrivial_isBruhatSmooth_not_isBruhatConvFactorizable_zero_measure`
-
  `TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable`
-
  `TopologicalGroup.isBruhatConvFactorizable_of_isSmoothCompactlySupported`,
  `TopologicalGroup.exists_finset_sum_haarStar_haarConv_of_unimodular`
- documented in
  `TopologicalGroup.dixmier_malliavin_isBruhatConvFactorizable`
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

section UnimodularityAndHaarConvolution

namespace MeasureTheory

/-- A locally compact topological group $G$ is **unimodular** if its right modular character
`Measure.modularCharacter` is identically $1$. -/
def IsUnimodularGroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] : Prop :=
  ∀ g : G, Measure.modularCharacter g = 1

/-- Definitional characterization of `IsUnimodularGroup`. -/
lemma isUnimodularGroup_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] :
    IsUnimodularGroup G = (∀ g : G, Measure.modularCharacter g = 1) :=
  rfl

@[simp, grind =]
theorem isUnimodularGroup_iff (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] :
    IsUnimodularGroup G ↔ ∀ g : G, Measure.modularCharacter g = 1 :=
  Iff.rfl

/-- Every locally compact commutative topological group is unimodular. -/
theorem isUnimodularGroup_of_commGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : IsUnimodularGroup G := by
  intro g
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : G)
  have hf0 : ∫ x, f x ∂μ ≠ 0 :=
    (hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one).ne'
  apply NNReal.eq
  rw [TauCeti.modularCharacter_eq_integral_div hf_cont hf_comp hf0 g,
    show (fun x : G ↦ f (x * g)) = fun x : G ↦ f (g * x) from
      funext fun x ↦ congrArg f (mul_comm x g),
    integral_mul_left_eq_self f g, div_self hf0, NNReal.coe_one]

/-- Every compact topological group is unimodular. -/
theorem isUnimodularGroup_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : IsUnimodularGroup G := by
  intro k
  by_contra hr1
  have hpos : (0 : ℝ) < Measure.modularCharacter k :=
    NNReal.coe_pos.mpr (TauCeti.modularCharacter_apply k ▸ Measure.modularCharacterFun_pos k)
  obtain ⟨C, hC⟩ := (isCompact_range
    (NNReal.continuous_coe.comp (TauCeti.continuous_modularCharacter (G := G)))).isBounded
      |>.exists_norm_le
  rcases lt_trichotomy (Measure.modularCharacter k : ℝ) 1 with hlt | heq | hgt
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hpos).mpr hlt)) (max C 0 + 1)).exists
    have hle := hC (((Measure.modularCharacter k : ℝ)⁻¹) ^ n)
      ⟨(k⁻¹) ^ n, by simp [map_pow, map_inv]⟩
    rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) n)] at hle
    linarith [le_max_left C 0]
  · exact hr1 (NNReal.eq heq)
  · obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt)
      (max C 0 + 1)).exists
    have hle := hC ((Measure.modularCharacter k : ℝ) ^ n) ⟨k ^ n, by simp [map_pow]⟩
    rw [Real.norm_of_nonneg (pow_nonneg hpos.le n)] at hle
    linarith [le_max_left C 0]

/-- Positive witness: `Circle` is unimodular. -/
theorem isUnimodularGroup_circle : IsUnimodularGroup Circle :=
  isUnimodularGroup_of_compactSpace Circle

/-- Positive `[Nontrivial]` witness: there exists a nontrivial locally compact Hausdorff topological
group that is unimodular (realized by `Circle`). -/
theorem exists_nontrivial_isUnimodularGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : Nontrivial G),
      IsUnimodularGroup G := by
  have hnt : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by
      have hc := congrArg (Subtype.val : Circle → ℂ) h
      norm_num at hc⟩⟩
  exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hnt, isUnimodularGroup_circle⟩

@[ext]
private structure DyadicAffineGroup where
  scalePow : ℤ
  shift : ℝ

private noncomputable instance : Group DyadicAffineGroup where
  mul g h := ⟨g.scalePow + h.scalePow, (2 : ℝ) ^ g.scalePow * h.shift + g.shift⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.scalePow, -(2 : ℝ) ^ (-g.scalePow) * g.shift⟩
  mul_assoc a b c := by
    ext; exacts [add_assoc _ _ _, by
      change (2 : ℝ) ^ (a.scalePow + b.scalePow) * c.shift +
          ((2 : ℝ) ^ a.scalePow * b.shift + a.shift) =
        (2 : ℝ) ^ a.scalePow * ((2 : ℝ) ^ b.scalePow * c.shift + b.shift) + a.shift
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring]
  one_mul a := by
    ext; exacts [zero_add a.scalePow, by
      change (2 : ℝ) ^ (0 : ℤ) * a.shift + 0 = a.shift; simp]
  mul_one a := by
    ext; exacts [add_zero a.scalePow, by
      change (2 : ℝ) ^ a.scalePow * 0 + a.shift = a.shift; simp]
  inv_mul_cancel a := by
    ext; exacts [neg_add_cancel a.scalePow, by
      change (2 : ℝ) ^ (-a.scalePow) * a.shift + -(2 : ℝ) ^ (-a.scalePow) * a.shift = 0; ring]

private def dyadicAffineHomeoProdEquiv : DyadicAffineGroup ≃ ℤ × ℝ :=
  ⟨fun g ↦ (g.scalePow, g.shift), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : TopologicalSpace DyadicAffineGroup :=
  TopologicalSpace.induced dyadicAffineHomeoProdEquiv inferInstance

private def dyadicAffineHomeoProd : DyadicAffineGroup ≃ₜ ℤ × ℝ :=
  Equiv.toHomeomorphOfIsInducing dyadicAffineHomeoProdEquiv ⟨rfl⟩

@[simp]
private lemma dyadicAffineHomeoProd_apply (g : DyadicAffineGroup) :
    dyadicAffineHomeoProd g = (g.scalePow, g.shift) := rfl

private instance : IsTopologicalGroup DyadicAffineGroup where
  continuous_mul := dyadicAffineHomeoProd.isInducing.continuous_iff.mpr <| by
    have hc1 : Continuous fun p : DyadicAffineGroup × DyadicAffineGroup ↦ p.1.scalePow :=
      continuous_fst.comp (dyadicAffineHomeoProd.continuous.comp continuous_fst)
    have hc2 : Continuous fun p : DyadicAffineGroup × DyadicAffineGroup ↦ p.1.shift :=
      continuous_snd.comp (dyadicAffineHomeoProd.continuous.comp continuous_fst)
    have hc3 : Continuous fun p : DyadicAffineGroup × DyadicAffineGroup ↦ p.2.scalePow :=
      continuous_fst.comp (dyadicAffineHomeoProd.continuous.comp continuous_snd)
    have hc4 : Continuous fun p : DyadicAffineGroup × DyadicAffineGroup ↦ p.2.shift :=
      continuous_snd.comp (dyadicAffineHomeoProd.continuous.comp continuous_snd)
    exact (hc1.add hc3).prodMk
      ((((continuous_of_discreteTopology (α := ℤ) (β := ℝ)
        (f := fun n : ℤ ↦ (2 : ℝ) ^ n)).comp hc1).mul hc4).add hc2)
  continuous_inv := dyadicAffineHomeoProd.isInducing.continuous_iff.mpr <| by
    have hc1 : Continuous fun g : DyadicAffineGroup ↦ g.scalePow :=
      continuous_fst.comp dyadicAffineHomeoProd.continuous
    have hc2 : Continuous fun g : DyadicAffineGroup ↦ g.shift :=
      continuous_snd.comp dyadicAffineHomeoProd.continuous
    exact hc1.neg.prodMk
      (((continuous_of_discreteTopology (α := ℤ) (β := ℝ)
        (f := fun n : ℤ ↦ -((2 : ℝ) ^ (-n)))).comp hc1).mul hc2)

private instance : T2Space DyadicAffineGroup := dyadicAffineHomeoProd.symm.t2Space

private instance : LocallyCompactSpace DyadicAffineGroup :=
  dyadicAffineHomeoProd.isClosedEmbedding.locallyCompactSpace

private instance : SecondCountableTopology DyadicAffineGroup :=
  dyadicAffineHomeoProd.isEmbedding.secondCountableTopology

private theorem not_isUnimodularGroup_dyadicAffineGroup :
    ¬ IsUnimodularGroup DyadicAffineGroup := by
  intro huni
  let _ : MeasurableSpace DyadicAffineGroup := borel DyadicAffineGroup
  have _ : BorelSpace DyadicAffineGroup := ⟨rfl⟩
  let g₀ : DyadicAffineGroup := ⟨1, 0⟩
  let h : DyadicAffineGroup := ⟨0, 1⟩
  let S : Set DyadicAffineGroup := dyadicAffineHomeoProd ⁻¹' ({(0 : ℤ)} ×ˢ Ico (0 : ℝ) 1)
  let μ : Measure DyadicAffineGroup := Measure.haar
  have hS_meas : MeasurableSet S :=
    ((measurableSet_singleton (0 : ℤ)).prod measurableSet_Ico).preimage
      dyadicAffineHomeoProd.continuous.measurable
  have hS_pos : 0 < μ S := lt_of_lt_of_le
    ((((isOpen_discrete {(0 : ℤ)}).prod isOpen_Ioo).preimage
      dyadicAffineHomeoProd.continuous).measure_pos μ ⟨⟨0, 1 / 2⟩, by simp; norm_num⟩)
    (measure_mono (preimage_mono (prod_mono Subset.rfl Ioo_subset_Ico_self)))
  have hS_lt : μ S < ⊤ := lt_of_le_of_lt
    (measure_mono (show S ⊆ dyadicAffineHomeoProd.symm '' ({(0 : ℤ)} ×ˢ Icc (0 : ℝ) 1) from
      fun z hz ↦ ⟨dyadicAffineHomeoProd z, ⟨hz.1, Ico_subset_Icc_self hz.2⟩,
        dyadicAffineHomeoProd.symm_apply_apply z⟩))
    (((isCompact_singleton (x := (0 : ℤ))).prod isCompact_Icc).image
      dyadicAffineHomeoProd.symm.continuous).measure_lt_top
  have hS_mem (z : DyadicAffineGroup) : z ∈ S ↔ z.scalePow = 0 ∧ 0 ≤ z.shift ∧ z.shift < 1 := by
    simp [S]
  have hdisj : Disjoint S (h • S) := Set.disjoint_left.mpr fun z hz ⟨w, hw, hhw⟩ ↦ by
    obtain ⟨_, _, hxz1⟩ := (hS_mem _).mp hz
    obtain ⟨_, hxw0, _⟩ := (hS_mem _).mp hw
    have hshift : z.shift = w.shift + 1 := by
      rw [← hhw]
      change (2 : ℝ) ^ (0 : ℤ) * w.shift + 1 = w.shift + 1
      norm_num
    linarith
  have hunion : (fun z : DyadicAffineGroup ↦ z * g₀) ⁻¹' (g₀ • S) = S ∪ (h • S) := by
    ext ⟨n, x⟩
    have hcond (hx0 : 0 ≤ x) (hx2 : x < 2) : (⟨0, x⟩ : DyadicAffineGroup) * g₀ ∈ g₀ • S := by
      rw [mem_smul_set_iff_inv_smul_mem, hS_mem]
      exact ⟨rfl, show 0 ≤ (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ (0 : ℤ) * 0 + x) +
        -((2 : ℝ) ^ (-1 : ℤ)) * 0 by norm_num; linarith,
        show (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ (0 : ℤ) * 0 + x) +
          -((2 : ℝ) ^ (-1 : ℤ)) * 0 < 1 by norm_num; linarith⟩
    constructor
    · intro hmem
      rw [mem_preimage, mem_smul_set_iff_inv_smul_mem, hS_mem] at hmem
      obtain ⟨hn, hx0, hx1⟩ : -1 + (n + 1) = 0 ∧
          0 ≤ (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ n * 0 + x) + -((2 : ℝ) ^ (-1 : ℤ)) * 0 ∧
          (2 : ℝ) ^ (-1 : ℤ) * ((2 : ℝ) ^ n * 0 + x) + -((2 : ℝ) ^ (-1 : ℤ)) * 0 < 1 := hmem
      obtain rfl : n = 0 := by omega
      norm_num at hx0 hx1
      by_cases hx : x < 1
      · exact Or.inl ((hS_mem _).mpr ⟨rfl, by linarith, hx⟩)
      · refine Or.inr ⟨⟨0, x - 1⟩, (hS_mem _).mpr ⟨rfl, by linarith, by linarith⟩, ?_⟩
        ext; exacts [zero_add 0, by change (2 : ℝ) ^ (0 : ℤ) * (x - 1) + 1 = x; norm_num]
    · rintro (hz | ⟨w, hw, heq⟩)
      · obtain ⟨rfl, hx0, hx1⟩ := (hS_mem _).mp hz
        exact hcond hx0 (by linarith)
      · obtain ⟨hnw, hxw0, hxw1⟩ := (hS_mem _).mp hw
        have hn_eq : 0 + w.scalePow = n := congrArg DyadicAffineGroup.scalePow heq
        obtain rfl : n = 0 := by omega
        have hx_eq : (2 : ℝ) ^ (0 : ℤ) * w.shift + 1 = x := congrArg DyadicAffineGroup.shift heq
        norm_num at hx_eq
        exact hcond (by linarith) (by linarith)
  have hmap := congrArg (fun ν : Measure DyadicAffineGroup ↦ ν (g₀ • S))
    (Measure.map_right_mul_eq_modularCharacterFun_smul μ g₀)
  rw [Measure.map_apply (continuous_mul_const g₀).measurable (hS_meas.const_smul g₀),
    smul_apply, measure_smul, hunion, measure_union hdisj (hS_meas.const_smul h), measure_smul,
    ← two_mul, ← TauCeti.modularCharacter_apply g₀, huni g₀, one_smul] at hmap
  have h21 : (2 : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hS_pos.ne' hS_lt.ne).mp (by simpa [one_mul] using hmap)
  norm_num at h21

/-- Negative witness: there exists a nontrivial locally compact Hausdorff topological group that is
not unimodular (realized by $\mathbb{Z} \ltimes_2 \mathbb{R}$). -/
theorem exists_not_isUnimodularGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : Nontrivial G),
      ¬ IsUnimodularGroup G :=
  ⟨DyadicAffineGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ by cases h⟩⟩, not_isUnimodularGroup_dyadicAffineGroup⟩

/-- Negative second-countable witness: there exists a nontrivial second-countable locally
compact Hausdorff topological group that is not unimodular (realized by
$\mathbb{Z} \ltimes_2 \mathbb{R}$). -/
theorem exists_secondCountable_not_isUnimodularGroup :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : Nontrivial G),
      ¬ IsUnimodularGroup G :=
  ⟨DyadicAffineGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ by cases h⟩⟩,
    not_isUnimodularGroup_dyadicAffineGroup⟩

section Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Complex Haar convolution $(f \star_\mu g)(s) = \int_G f(t)\,g(t^{-1} s)\,d\mu(t)$ on
$C_c(G, \mathbb{C})$, specialized from `TauCeti.CStarAction.convolution` for the trivial action. -/
noncomputable def haarConv (f g : C_c(G, ℂ)) : C_c(G, ℂ) :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution μ f g

/-- Definitional characterization of `haarConv`. -/
lemma haarConv_def (f g : C_c(G, ℂ)) :
    haarConv μ f g = (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution μ f g :=
  rfl

@[simp, grind =]
theorem haarConv_apply (f g : C_c(G, ℂ)) (s : G) :
    haarConv μ f g s = ∫ t, f t * g (t⁻¹ * s) ∂μ := by
  simp [haarConv_def]

@[simp, grind =]
theorem zero_haarConv (f : C_c(G, ℂ)) : haarConv μ 0 f = 0 :=
  LinearMap.map_zero₂ _ f

@[simp, grind =]
theorem haarConv_zero (f : C_c(G, ℂ)) : haarConv μ f 0 = 0 :=
  map_zero _

@[simp, grind =]
theorem add_haarConv (f₁ f₂ g : C_c(G, ℂ)) :
    haarConv μ (f₁ + f₂) g = haarConv μ f₁ g + haarConv μ f₂ g :=
  LinearMap.map_add₂ _ f₁ f₂ g

@[simp, grind =]
theorem haarConv_add (f g₁ g₂ : C_c(G, ℂ)) :
    haarConv μ f (g₁ + g₂) = haarConv μ f g₁ + haarConv μ f g₂ :=
  map_add _ g₁ g₂

@[simp, grind =]
theorem smul_haarConv (c : ℂ) (f g : C_c(G, ℂ)) :
    haarConv μ (c • f) g = c • haarConv μ f g :=
  LinearMap.map_smul₂ _ c f g

@[simp, grind =]
theorem haarConv_smul (c : ℂ) (f g : C_c(G, ℂ)) :
    haarConv μ f (c • g) = c • haarConv μ f g :=
  map_smul _ c g

/-- Associativity $(f \star_\mu g) \star_\mu h = f \star_\mu (g \star_\mu h)$ of `haarConv` for any
left-invariant measure finite on compact sets. -/
theorem haarConv_assoc [MeasurableMul G] [μ.IsMulLeftInvariant] (f g h : C_c(G, ℂ)) :
    haarConv μ (haarConv μ f g) h = haarConv μ f (haarConv μ g h) :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).convolution_assoc μ f g h

/-- $L^1(\mu)$ submultiplicativity
$\|f \star_\mu g\|_{L^1(\mu)} \le \|f\|_{L^1(\mu)}\,\|g\|_{L^1(\mu)}$ of `haarConv` for any
left-invariant measure finite on compact sets. -/
theorem integral_norm_haarConv_le [MeasurableMul G] [μ.IsMulLeftInvariant] (f g : C_c(G, ℂ)) :
    ∫ s, ‖haarConv μ f g s‖ ∂μ ≤ (∫ s, ‖f s‖ ∂μ) * ∫ s, ‖g s‖ ∂μ :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).integral_norm_convolution_le μ f g

end Convolution

section Involution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Complex modular involution $f^*(s) = \Delta_G(s)\,\overline{f(s^{-1})}$ on $C_c(G, \mathbb{C})$,
specialized from `TauCeti.CStarAction.twistedInvolution` for the trivial action. -/
noncomputable def haarStar (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution f

/-- Definitional characterization of `haarStar`. -/
lemma haarStar_def (f : C_c(G, ℂ)) :
    haarStar f = (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution f :=
  rfl

/-- Pointwise formula $f^*(s) = \Delta_G(s)\,\overline{f(s^{-1})}$ for `haarStar`. -/
@[simp, grind =]
theorem haarStar_apply (f : C_c(G, ℂ)) (s : G) :
    haarStar f s = ((Measure.modularCharacter s : ℝ) : ℂ) • star (f s⁻¹) := by
  simp [haarStar_def]

/-- On a unimodular locally compact group, `haarStar` simplifies to
$f^*(s) = \overline{f(s^{-1})}$. -/
theorem IsUnimodularGroup.haarStar_apply (huni : IsUnimodularGroup G) (f : C_c(G, ℂ)) (s : G) :
    haarStar f s = star (f s⁻¹) := by
  rw [MeasureTheory.haarStar_apply, huni s]; simp

@[simp, grind =]
theorem haarStar_zero : haarStar (0 : C_c(G, ℂ)) = 0 :=
  map_zero _

@[simp, grind =]
theorem haarStar_add (f g : C_c(G, ℂ)) : haarStar (f + g) = haarStar f + haarStar g :=
  map_add _ f g

@[simp, grind =]
theorem haarStar_smul (c : ℂ) (f : C_c(G, ℂ)) : haarStar (c • f) = star c • haarStar f :=
  map_smulₛₗ _ c f

/-- Involutive law $(f^*)^* = f$ of `haarStar` on $C_c(G, \mathbb{C})$. -/
@[simp, grind =]
theorem haarStar_haarStar (f : C_c(G, ℂ)) : haarStar (haarStar f) = f :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution_twistedInvolution f

/-- Antiautomorphism law $(f \star_\mu g)^* = g^* \star_\mu f^*$ of `haarStar` over `haarConv`. -/
@[simp, grind =]
theorem haarStar_haarConv [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (f g : C_c(G, ℂ)) :
    haarStar (haarConv μ f g) = haarConv μ (haarStar g) (haarStar f) :=
  (TauCeti.CStarAction.trivial (G := G) (A := ℂ)).twistedInvolution_convolution μ f g

/-- $L^1(\mu)$ isometricity $\|f^*\|_{L^1(\mu)} = \|f\|_{L^1(\mu)}$ of `haarStar` for any
left-invariant Borel measure finite on compact sets. -/
theorem integral_norm_haarStar [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (f : C_c(G, ℂ)) :
    ∫ s, ‖haarStar f s‖ ∂μ = ∫ s, ‖f s‖ ∂μ := by
  simpa only [haarStar_def, CStarAction.ConvolutionAlgebra.norm_eq_integral_norm,
    CStarAction.ConvolutionAlgebra.ofConv_star, CStarAction.ConvolutionAlgebra.ofConv_toConv] using
    CStarAction.ConvolutionAlgebra.norm_star
      (CStarAction.ConvolutionAlgebra.toConv f :
        CStarAction.ConvolutionAlgebra (CStarAction.trivial (G := G) (A := ℂ)) μ)

end Involution

end MeasureTheory

namespace TopologicalGroup

/-- On a unimodular locally compact group $G$, `MeasureTheory.haarStar hf.toCc` is Bruhat smooth for
every Bruhat smooth function $f$. -/
theorem IsBruhatSmooth.haarStar_of_unimodular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (huni : MeasureTheory.IsUnimodularGroup G)
    {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    IsBruhatSmooth G (MeasureTheory.haarStar hf.toCc : G → ℂ) :=
  (funext fun g ↦ huni.haarStar_apply hf.toCc g :
    (MeasureTheory.haarStar hf.toCc : G → ℂ) = fun g ↦ star (f g⁻¹)) ▸ hf.star_inv

end TopologicalGroup

end UnimodularityAndHaarConvolution

section DixmierMalliavin

namespace TopologicalGroup

universe u

/-- Predicate that $f : G \to \mathbb{C}$ is expressible as a finite sum of Haar convolutions
$\sum_{i=1}^k \varphi_{1, i} \star_\mu \varphi_{2, i}$ of Bruhat smooth functions on $(G, \mu)$. -/
def IsBruhatConvFactorizable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : G → ℂ) : Prop :=
  ∃ (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (φ₁ i))
    (h₂ : ∀ i : Fin k, IsBruhatSmooth G (φ₂ i)),
    ∀ g : G, f g = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc g

/-- Definitional characterization of `IsBruhatConvFactorizable`. -/
lemma isBruhatConvFactorizable_def {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (f : G → ℂ) :
    IsBruhatConvFactorizable μ f =
      (∃ (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (φ₁ i))
        (h₂ : ∀ i : Fin k, IsBruhatSmooth G (φ₂ i)),
        ∀ g : G, f g = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc g) :=
  rfl

@[simp, grind =]
theorem isBruhatConvFactorizable_iff {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (f : G → ℂ) :
    IsBruhatConvFactorizable μ f ↔
      ∃ (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (φ₁ i))
        (h₂ : ∀ i : Fin k, IsBruhatSmooth G (φ₂ i)),
        ∀ g : G, f g = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc g :=
  Iff.rfl

/-- Constructor for `IsBruhatConvFactorizable`. -/
theorem IsBruhatConvFactorizable.mk {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f : G → ℂ} (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ)
    (h₁ : ∀ i : Fin k, IsBruhatSmooth G (φ₁ i)) (h₂ : ∀ i : Fin k, IsBruhatSmooth G (φ₂ i))
    (heq : ∀ g : G, f g = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc g) :
    IsBruhatConvFactorizable μ f :=
  ⟨k, φ₁, φ₂, h₁, h₂, heq⟩

/-- Eliminator unpacking `IsBruhatConvFactorizable`. -/
theorem IsBruhatConvFactorizable.elim {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f : G → ℂ} (hf : IsBruhatConvFactorizable μ f) {P : Prop}
    (h : ∀ (k : ℕ) (φ₁ φ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (φ₁ i))
      (h₂ : ∀ i : Fin k, IsBruhatSmooth G (φ₂ i)),
      (∀ g : G, f g = ∑ i : Fin k, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc g) → P) : P :=
  let ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hf
  h k φ₁ φ₂ h₁ h₂ heq

/-- Zero is unconditionally Bruhat convolution-factorizable ($k = 0$). -/
theorem isBruhatConvFactorizable_zero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] :
    IsBruhatConvFactorizable μ (0 : G → ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

/-- Closure of `IsBruhatConvFactorizable` under pointwise addition. -/
theorem IsBruhatConvFactorizable.add {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f₁ f₂ : G → ℂ}
    (hf₁ : IsBruhatConvFactorizable μ f₁) (hf₂ : IsBruhatConvFactorizable μ f₂) :
    IsBruhatConvFactorizable μ (f₁ + f₂) := by
  obtain ⟨k₁, a₁, b₁, ha₁, hb₁, heq₁⟩ := hf₁
  obtain ⟨k₂, a₂, b₂, ha₂, hb₂, heq₂⟩ := hf₂
  refine ⟨k₁ + k₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂,
    fun i ↦ Fin.addCases (motive := fun j ↦ IsBruhatSmooth G (Fin.addCases a₁ a₂ j))
      (fun j ↦ by simpa using ha₁ j) (fun j ↦ by simpa using ha₂ j) i,
    fun i ↦ Fin.addCases (motive := fun j ↦ IsBruhatSmooth G (Fin.addCases b₁ b₂ j))
      (fun j ↦ by simpa using hb₁ j) (fun j ↦ by simpa using hb₂ j) i,
    fun g ↦ ?_⟩
  change f₁ g + f₂ g = _
  rw [heq₁ g, heq₂ g, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · congr 2 <;> ext <;> simp
  · congr 2 <;> ext <;> simp

/-- Pointwise finite sums indexed by a `Finset` preserve `IsBruhatConvFactorizable`. -/
theorem IsBruhatConvFactorizable.finset_sum {ι : Type*} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] (s : Finset ι) {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, IsBruhatConvFactorizable μ (f i)) :
    IsBruhatConvFactorizable μ (fun g ↦ ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact (funext fun _ ↦ Finset.sum_empty : (fun _ : G ↦ ∑ i ∈ ∅, f i _) = 0).symm ▸
      isBruhatConvFactorizable_zero μ
  | insert a s ha ih =>
    have hfun : (fun g ↦ ∑ i ∈ insert a s, f i g) = f a + fun g ↦ ∑ i ∈ s, f i g :=
      funext fun _ ↦ Finset.sum_insert ha
    exact hfun ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `IsBruhatConvFactorizable` under right translation $g \mapsto f(g x^{-1})$. -/
theorem IsBruhatConvFactorizable.translate_right {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] {f : G → ℂ}
    (hf : IsBruhatConvFactorizable μ f) (x : G) :
    IsBruhatConvFactorizable μ (fun g ↦ f (g * x⁻¹)) := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hf
  refine ⟨k, φ₁, fun i g ↦ φ₂ i (g * x⁻¹), h₁, fun i ↦ (h₂ i).translate_right x, fun g ↦ ?_⟩
  dsimp only
  rw [heq (g * x⁻¹)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [MeasureTheory.haarConv_apply, IsBruhatSmooth.toCc_apply, mul_assoc]

private theorem isBruhatConvFactorizable_of_elementary_of_isLocallyProfinite
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsLocallyProfinite G) [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] {f : G → ℂ} (hf_elem : IsElementaryBruhatSmooth G f) :
    IsBruhatConvFactorizable μ f := by
  have hf : IsBruhatSmooth G f := hf_elem.isBruhatSmooth
  rcases hf_elem with ⟨U, N, hnorm, d, cs, _, _, hlieQ, hout, φ, _, hpull⟩
  obtain ⟨WQ, hWQ_nhds, hWQ_triv⟩ :=
    (hasNoSmallSubgroups_iff (U ⧸ N)).mp hlieQ.hasNoSmallSubgroups
  have hpreW :
      (Subtype.val : U → G) '' ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' WQ) ∈ 𝓝 (1 : G) := by
    obtain ⟨V, hVWQ, hVo, h1V⟩ := mem_nhds_iff.mp hWQ_nhds
    have hUo : IsOpen ((Subtype.val : U → G) '' ((QuotientGroup.mk : U → U ⧸ N) ⁻¹' V)) :=
      U.isOpen.isOpenMap_subtypeVal _ (hVo.preimage QuotientGroup.continuous_mk)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨1, h1V, rfl⟩)
      (Set.image_mono (Set.preimage_mono hVWQ))
  obtain ⟨_, _, hbase⟩ := (isLocallyProfinite_iff G).mp hG
  obtain ⟨M, hM_comp, hM_sub⟩ := hbase _ hpreW
  have hM_le_U : M.toSubgroup ≤ U.toSubgroup := fun m hm ↦ by
    obtain ⟨u, _, rfl⟩ := hM_sub hm; exact u.property
  let jM : M →* (U ⧸ N) :=
    ⟨⟨fun m ↦ QuotientGroup.mk ⟨m.val, hM_le_U m.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hjM_bot : Subgroup.map jM ⊤ = ⊥ := hWQ_triv _ fun q hq ↦ by
    obtain ⟨m, _, rfl⟩ := hq
    obtain ⟨u, huWQ, hum⟩ := hM_sub m.property
    obtain rfl : u = ⟨m.val, hM_le_U m.property⟩ := Subtype.ext hum
    exact huWQ
  have hf_rinv (g m : G) (hm : m ∈ M) : f (g * m) = f g := by
    have hmU : m ∈ (U : Set G) := hM_le_U hm
    by_cases hgU : g ∈ (U : Set G)
    · have hgmU : g * m ∈ (U : Set G) := U.mul_mem hgU hmU
      rw [hpull ⟨g * m, hgmU⟩, hpull ⟨g, hgU⟩]
      have hmk1 : QuotientGroup.mk (s := N) ⟨m, hmU⟩ = 1 := by
        have hmem : jM ⟨m, hm⟩ ∈ Subgroup.map jM ⊤ := ⟨⟨m, hm⟩, trivial, rfl⟩
        rwa [hjM_bot, Subgroup.mem_bot] at hmem
      change φ (QuotientGroup.mk (⟨g, hgU⟩ * ⟨m, hmU⟩)) = φ (QuotientGroup.mk ⟨g, hgU⟩)
      rw [QuotientGroup.mk_mul, hmk1, mul_one]
    · exact (hout (g * m) fun hgmU ↦ hgU (by simpa using U.mul_mem hgmU (U.inv_mem hmU))).trans
        (hout g hgU).symm
  have hvol_pos : 0 < (μ (M : Set G)).toReal := ENNReal.toReal_pos
    (M.isOpen.measure_pos μ ⟨1, M.one_mem⟩).ne'
    (isCompact_iff_compactSpace.mpr hM_comp).measure_lt_top.ne
  let c : ℂ := (((μ (M : Set G)).toReal)⁻¹ : ℝ)
  let eM : G → ℂ := (M : Set G).indicator (fun _ ↦ c)
  have _ : CompactSpace M := hM_comp
  have heM_bruhat : IsBruhatSmooth G eM :=
    (isElementaryBruhatSmooth_indicator_const M c).isBruhatSmooth
  refine ⟨1, fun _ ↦ f, fun _ ↦ eM, fun _ ↦ hf, fun _ ↦ heM_bruhat, fun s ↦ ?_⟩
  rw [Fin.sum_univ_one, MeasureTheory.haarConv_apply]
  have hfun_eq : (fun t : G ↦ hf.toCc t * heM_bruhat.toCc (t⁻¹ * s)) =
      (s • (M : Set G)).indicator (fun _ ↦ f s * c) := funext fun t ↦ by
    change f t * (M : Set G).indicator (fun _ ↦ c) (t⁻¹ * s) = _
    by_cases htm : t⁻¹ * s ∈ (M : Set G)
    · have hsm : s⁻¹ * t ∈ (M : Set G) := by simpa [mul_inv_rev] using M.inv_mem htm
      have hcoset : t ∈ (s • (M : Set G) : Set G) :=
        ⟨s⁻¹ * t, hsm, by change s * (s⁻¹ * t) = t; group⟩
      have hft : f t = f s := (show t = s * (s⁻¹ * t) by group) ▸ hf_rinv s (s⁻¹ * t) hsm
      rw [Set.indicator_of_mem htm, Set.indicator_of_mem hcoset, hft]
    · have hnot_coset : t ∉ (s • (M : Set G) : Set G) := fun ⟨m, hm, hm_eq⟩ ↦
        htm (hm_eq ▸ (show (s * m)⁻¹ * s = m⁻¹ by group).symm ▸ M.inv_mem hm)
      rw [Set.indicator_of_notMem htm, mul_zero, Set.indicator_of_notMem hnot_coset]
  rw [hfun_eq, integral_indicator (M.isOpen.measurableSet.const_smul s), integral_const,
    Measure.real, Measure.restrict_apply_univ, measure_smul, Complex.real_smul]
  dsimp only [c]
  push_cast
  calc f s
      = f s * (((μ (M : Set G)).toReal : ℂ) * ((μ (M : Set G)).toReal : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvol_pos.ne'), mul_one]
    _ = ((μ (M : Set G)).toReal : ℂ) * (f s * ((μ (M : Set G)).toReal : ℂ)⁻¹) := by ring

/-- **Unconditional Cartier–Dixmier–Malliavin Theorem on Locally Profinite Groups**: on every
locally profinite group $G$ equipped with a left Haar measure $\mu$, every Bruhat smooth function
$f \in \mathcal{D}(G)$ is Bruhat convolution-factorizable with respect to $\mu$. -/
theorem isBruhatConvFactorizable_of_isLocallyProfinite {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsLocallyProfinite G)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] {f : G → ℂ}
    (hf : IsBruhatSmooth G f) :
    IsBruhatConvFactorizable μ f := by
  obtain ⟨n, ψ, γ, hψ, heq⟩ := hf
  have hfac := IsBruhatConvFactorizable.finset_sum (Finset.univ : Finset (Fin n))
    (f := fun i g ↦ ψ i (g * (γ i)⁻¹)) fun i _ ↦
      (isBruhatConvFactorizable_of_elementary_of_isLocallyProfinite hG μ (hψ i)).translate_right
        (γ i)
  rwa [show (fun g ↦ ∑ i : Fin n, ψ i (g * (γ i)⁻¹)) = f from (funext heq).symm] at hfac

/-- On `CantorGroup` equipped with any Borel left Haar measure $\mu$, the constant-$1$ function
$\mathbf{1}_{\Gamma}$ is Bruhat convolution-factorizable. -/
theorem isBruhatConvFactorizable_const_one_cantorGroup
    {mG : MeasurableSpace CantorGroup} [@BorelSpace CantorGroup _ mG]
    (μ : @Measure CantorGroup mG) [@Measure.IsHaarMeasure CantorGroup _ _ mG μ] :
    @IsBruhatConvFactorizable CantorGroup _ _ _ mG _ μ _ (fun _ ↦ (1 : ℂ)) := by
  let _ : MeasurableSpace CantorGroup := mG
  have _ : CompactSpace (⊤ : OpenSubgroup CantorGroup) :=
    isCompact_iff_compactSpace.mp isClosed_univ.isCompact
  have hbru : IsBruhatSmooth CantorGroup (fun _ ↦ 1) := by
    simpa using (isElementaryBruhatSmooth_indicator_const
      (⊤ : OpenSubgroup CantorGroup) 1).isBruhatSmooth
  exact isBruhatConvFactorizable_of_isLocallyProfinite isLocallyProfinite_cantorGroup μ hbru

/-- Unconditional discrete base case: on every discrete topological group $G$ equipped with a
Borel left Haar measure $\mu$, every Bruhat smooth function $f \in \mathcal{D}(G)$ is Bruhat
convolution-factorizable with respect to $\mu$. -/
theorem isBruhatConvFactorizable_of_discreteTopology {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    IsBruhatConvFactorizable μ f :=
  isBruhatConvFactorizable_of_isLocallyProfinite (isLocallyProfinite_of_discreteTopology G) μ hf

/-- Unconditional compact $p$-adic base case: on the compact totally disconnected group
`Multiplicative ℤ_[p]` equipped with any Borel left Haar measure $\mu$, every Bruhat smooth
function $f \in \mathcal{D}(\mathbb{Z}_p)$ is Bruhat convolution-factorizable with respect to
$\mu$. -/
theorem isBruhatConvFactorizable_of_padicInt (p : ℕ) [Fact p.Prime]
    {mG : MeasurableSpace (Multiplicative ℤ_[p])} [@BorelSpace (Multiplicative ℤ_[p]) _ mG]
    (μ : @Measure (Multiplicative ℤ_[p]) mG)
    [@Measure.IsHaarMeasure (Multiplicative ℤ_[p]) _ _ mG μ]
    {f : Multiplicative ℤ_[p] → ℂ} (hf : IsBruhatSmooth (Multiplicative ℤ_[p]) f) :
    @IsBruhatConvFactorizable (Multiplicative ℤ_[p]) _ _ _ mG _ μ _ f := by
  let _ : MeasurableSpace (Multiplicative ℤ_[p]) := mG
  have hprof : IsLocallyProfinite (Multiplicative ℤ_[p]) :=
    (isLocallyProfinite_iff_totallyDisconnectedSpace (Multiplicative ℤ_[p])).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isBruhatConvFactorizable_of_isLocallyProfinite hprof μ hf

private theorem isBruhatSmooth_coe_circle :
    IsBruhatSmooth Circle (fun z : Circle ↦ (z : ℂ)) := by
  have _ := finrank_real_complex_fact'
  exact IsSmoothCompactlySupported.isBruhatSmooth
    ((hasSmoothRealLieStructure_iff 1 Circle inferInstance).mpr inferInstance)
    ⟨contMDiff_coe_sphere, HasCompactSupport.of_compactSpace _⟩

/-- Positive-dimensional compact Lie base case: on `Circle` equipped with any Borel left Haar
measure $\mu$, the canonical character $z \mapsto (z : \mathbb{C})$ is unconditionally Bruhat
convolution-factorizable. -/
theorem isBruhatConvFactorizable_coe_circle
    {mG : MeasurableSpace Circle} [@BorelSpace Circle _ mG]
    (μ : @Measure Circle mG) [@Measure.IsHaarMeasure Circle _ _ mG μ] :
    @IsBruhatConvFactorizable Circle _ _ _ mG _ μ _ (fun z : Circle ↦ (z : ℂ)) := by
  let _ : MeasurableSpace Circle := mG
  have hvol_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos
    (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' (isCompact_univ.measure_lt_top).ne
  let c : ℂ := (((μ Set.univ).toReal)⁻¹ : ℝ)
  have hf : IsBruhatSmooth Circle (fun z : Circle ↦ (z : ℂ)) := isBruhatSmooth_coe_circle
  have hcf : IsBruhatSmooth Circle (c • fun z : Circle ↦ (z : ℂ)) := hf.const_smul c
  refine ⟨1, fun _ ↦ c • fun z : Circle ↦ (z : ℂ), fun _ ↦ fun z : Circle ↦ (z : ℂ),
    fun _ ↦ hcf, fun _ ↦ hf, fun z ↦ ?_⟩
  rw [Fin.sum_univ_one, MeasureTheory.haarConv_apply]
  have hfun : (fun t : Circle ↦ hcf.toCc t * hf.toCc (t⁻¹ * z)) = fun _ ↦ c * (z : ℂ) :=
    funext fun t ↦ by
      change (c * (t : ℂ)) * ((t⁻¹ * z : Circle) : ℂ) = c * (z : ℂ)
      rw [mul_assoc, ← Circle.coe_mul, mul_inv_cancel_left]
  rw [hfun, integral_const, Measure.real, Complex.real_smul]
  dsimp only [c]
  push_cast
  calc (z : ℂ)
      = (((μ Set.univ).toReal : ℂ) * ((μ Set.univ).toReal : ℂ)⁻¹) * (z : ℂ) := by
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hvol_pos.ne'), one_mul]
    _ = ((μ Set.univ).toReal : ℂ) * (((μ Set.univ).toReal : ℂ)⁻¹ * (z : ℂ)) := by ring

/-- On discrete `Multiplicative ℤ` equipped with any Borel left Haar measure $\mu$, the constant
function $\mathbf{1}_{\mathbb{Z}}$ is not Bruhat convolution-factorizable. -/
theorem not_isBruhatConvFactorizable_const_one_multiplicative_int
    {mG : MeasurableSpace (Multiplicative ℤ)} [@BorelSpace (Multiplicative ℤ) _ mG]
    (μ : @Measure (Multiplicative ℤ) mG)
    [@Measure.IsHaarMeasure (Multiplicative ℤ) _ _ mG μ] :
    ¬ @IsBruhatConvFactorizable (Multiplicative ℤ) _ _ _ mG _ μ _ (fun _ ↦ (1 : ℂ)) := by
  let _ : MeasurableSpace (Multiplicative ℤ) := mG
  rintro ⟨n, φ₁, φ₂, h₁, h₂, heq⟩
  let S : C_c(Multiplicative ℤ, ℂ) :=
    ∑ i : Fin n, MeasureTheory.haarConv μ (h₁ i).toCc (h₂ i).toCc
  have hS_eq : (S : Multiplicative ℤ → ℂ) = fun _ ↦ 1 := funext fun g ↦
    (map_sum (AddMonoidHom.mk' (fun u : C_c(Multiplicative ℤ, ℂ) ↦ u g) fun _ _ ↦ rfl) _ _).trans
      (heq g).symm
  have hsm_int : IsSmoothCompactlySupported (discreteChartedSpace (Multiplicative ℤ))
      (fun _ : Multiplicative ℤ ↦ (1 : ℂ)) := by
    let _ := discreteChartedSpace (Multiplicative ℤ)
    exact ⟨contMDiff_const, hS_eq ▸ S.hasCompactSupport⟩
  exact not_isBruhatSmooth_const_one_multiplicative_int
    (hsm_int.isBruhatSmooth (hasSmoothRealLieStructure_discrete (Multiplicative ℤ)))

/-- Positive `[Nontrivial]` witness: on `CantorGroup` equipped with left Haar measure, the nonzero
constant-$1$ Bruhat smooth function is Bruhat convolution-factorizable. -/
theorem exists_nontrivial_isBruhatConvFactorizable :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : Nontrivial G) (f : G → ℂ),
      f ≠ 0 ∧ IsBruhatSmooth G f ∧ IsBruhatConvFactorizable μ f := by
  let _ : MeasurableSpace CantorGroup := borel CantorGroup
  have _ : BorelSpace CantorGroup := ⟨rfl⟩
  let μ : Measure CantorGroup := Measure.haar
  have hf_ne : (fun _ : CantorGroup ↦ (1 : ℂ)) ≠ 0 := fun h ↦
    one_ne_zero (congrFun h (1 : CantorGroup))
  have _ : CompactSpace (⊤ : OpenSubgroup CantorGroup) :=
    isCompact_iff_compactSpace.mp isClosed_univ.isCompact
  have hbru : IsBruhatSmooth CantorGroup (fun _ ↦ 1) := by
    simpa using (isElementaryBruhatSmooth_indicator_const
      (⊤ : OpenSubgroup CantorGroup) 1).isBruhatSmooth
  have hnt : Nontrivial CantorGroup := ⟨⟨1, fun _ ↦ ⟨-1, by simp⟩, fun h ↦ by
    have hc : (1 : ℂ) = -1 :=
      congrArg (fun u : circleOrderTwoSubgroup ↦ (u.val : ℂ)) (congrFun h 0)
    norm_num at hc⟩⟩
  exact ⟨CantorGroup, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, hnt, fun _ ↦ 1, hf_ne, hbru,
    isBruhatConvFactorizable_const_one_cantorGroup μ⟩

/-- Negative `[Nontrivial]` witness: on discrete `Multiplicative ℤ` with left Haar measure, the
constant function $1$ is not Bruhat convolution-factorizable because every factorizable function
has compact support. -/
theorem exists_nontrivial_not_isBruhatConvFactorizable :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : Nontrivial G) (f : G → ℂ),
      ¬ IsBruhatConvFactorizable μ f := by
  let G := Multiplicative ℤ
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, inferInstance, inferInstance, fun _ ↦ 1,
    not_isBruhatConvFactorizable_const_one_multiplicative_int μ⟩

/-- Hypothesis sharpness for `μ.IsHaarMeasure`: with respect to the zero measure, no nonzero
function $f : G \to \mathbb{C}$ is Bruhat convolution-factorizable. -/
theorem not_isBruhatConvFactorizable_zero_measure {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {f : G → ℂ} (hf : f ≠ 0) :
    ¬ IsBruhatConvFactorizable (0 : Measure G) f := by
  rintro ⟨_, _, _, _, _, heq⟩
  apply hf
  ext g
  simpa [MeasureTheory.haarConv_apply] using heq g

/-- Sharpness `[Nontrivial]` witness for the Haar-measure hypothesis: on the nontrivial compact
Hausdorff Borel topological group `Circle`, the nonzero Bruhat smooth function
$z \mapsto (z : \mathbb{C})$ fails to be Bruhat convolution-factorizable with respect to the zero
measure. -/
theorem exists_nontrivial_isBruhatSmooth_not_isBruhatConvFactorizable_zero_measure :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (_ : Nontrivial G) (f : G → ℂ),
      f ≠ 0 ∧ IsBruhatSmooth G f ∧ ¬ IsBruhatConvFactorizable (0 : Measure G) f := by
  let _ : MeasurableSpace Circle := borel Circle
  have _ : BorelSpace Circle := ⟨rfl⟩
  have hnt : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by
      have hc := congrArg (Subtype.val : Circle → ℂ) h
      norm_num at hc⟩⟩
  have hf_ne : (fun z : Circle ↦ (z : ℂ)) ≠ 0 := fun h ↦ by
    have h1 : (1 : ℂ) = 0 := congrFun h (1 : Circle)
    norm_num at h1
  exact ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt, fun z : Circle ↦ (z : ℂ), hf_ne, isBruhatSmooth_coe_circle,
    not_isBruhatConvFactorizable_zero_measure hf_ne⟩

/-- **Dixmier–Malliavin Smooth Factorization Theorem** (Dixmier–Malliavin 1978, Theorem 3.1):
on every locally compact Hausdorff topological group $G$ equipped with its Borel $\sigma$-algebra
and a left Haar measure $\mu$, every Bruhat smooth test function $f \in \mathcal{D}(G)$ is Bruhat
convolution-factorizable with respect to $\mu$.

On a $d$-dimensional real Lie group $L$ with Lie algebra basis $X_1, \dots, X_d$, Dixmier and
Malliavin construct an infinite-order elliptic differential series
$P = \sum_{m=0}^\infty (-1)^m c_m (X_1^2 + \dots + X_d^2)^m$ with Carleman–Mandelbrojt rapid
coefficient decay admitting kernels $\psi_1, \psi_2 \in C_c^\infty(L)$ with
$P \psi_1 = \delta_1 + \psi_2$, yielding $f = (P f) \star_\mu \psi_1 - f \star_\mu \psi_2$, and
lift Lie factorizations across compact normal kernels $N \trianglelefteq U$ by normalized Haar
averaging. -/
@[nolint unusedArguments]
theorem dixmier_malliavin_isBruhatConvFactorizable
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    IsBruhatConvFactorizable μ f := by
  obtain ⟨n, ψ, γ, hψ, hf_eq⟩ := (isBruhatSmooth_iff G f).mp hf
  have hfun : f = fun g ↦ ∑ i : Fin n, ψ i (g * (γ i)⁻¹) := funext hf_eq
  rw [hfun]
  refine IsBruhatConvFactorizable.finset_sum Finset.univ fun i _ ↦ ?_
  refine IsBruhatConvFactorizable.translate_right ?_ (γ i)
  obtain ⟨m, ψ₁, ψ₂, h₁, h₂, hfac⟩ := exists_elementaryBruhatSmooth_conv_factorization μ (hψ i)
  refine IsBruhatConvFactorizable.mk m ψ₁ ψ₂
    (fun j ↦ (h₁ j).isBruhatSmooth) (fun j ↦ (h₂ j).isBruhatSmooth) fun g ↦ ?_
  rw [hfac g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MeasureTheory.haarConv_apply, IsBruhatSmooth.toCc_apply]

/-- Smooth real Lie-group specialization of the Dixmier–Malliavin theorem: on every Hausdorff
$d$-dimensional smooth real Lie group $G$ equipped with a Borel left Haar measure $\mu$, every
smooth compactly supported function $f \in C_c^\infty(G, \mathbb{C})$ is Bruhat
convolution-factorizable with respect to $\mu$. -/
theorem isBruhatConvFactorizable_of_isSmoothCompactlySupported {d : ℕ} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} (hG : HasSmoothRealLieStructure d G cs)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : IsSmoothCompactlySupported cs f) :
    IsBruhatConvFactorizable μ f := by
  let _ := cs
  have _ : LocallyCompactSpace G :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  exact dixmier_malliavin_isBruhatConvFactorizable μ (hf.isBruhatSmooth hG)

/-- Unimodular $*$-convolution specialization of the Dixmier–Malliavin theorem: on every unimodular
locally compact Hausdorff topological group $G$ equipped with a Borel left Haar measure $\mu$,
every Bruhat smooth test function $f \in \mathcal{D}(G)$ admits a finite factorization
$f = \sum_{i=1}^k \psi_{1, i}^* \star_\mu \psi_{2, i}$ with
$\psi_{1, i}, \psi_{2, i} \in \mathcal{D}(G)$. -/
theorem exists_finset_sum_haarStar_haarConv_of_unimodular {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) {f : G → ℂ} (hf : IsBruhatSmooth G f) :
    ∃ (k : ℕ) (ψ₁ ψ₂ : Fin k → G → ℂ) (h₁ : ∀ i : Fin k, IsBruhatSmooth G (ψ₁ i))
      (h₂ : ∀ i : Fin k, IsBruhatSmooth G (ψ₂ i)),
      ∀ g : G, f g = ∑ i : Fin k,
        MeasureTheory.haarConv μ (MeasureTheory.haarStar (h₁ i).toCc) (h₂ i).toCc g := by
  obtain ⟨k, φ₁, φ₂, hφ₁, hφ₂, heq⟩ := dixmier_malliavin_isBruhatConvFactorizable μ hf
  refine ⟨k, fun i ↦ (MeasureTheory.haarStar (hφ₁ i).toCc : G → ℂ), φ₂,
    fun i ↦ (hφ₁ i).haarStar_of_unimodular huni, hφ₂, fun g ↦ ?_⟩
  rw [heq g]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcc : ((hφ₁ i).haarStar_of_unimodular huni).toCc = MeasureTheory.haarStar (hφ₁ i).toCc :=
    CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  rw [hcc, MeasureTheory.haarStar_haarStar]

end TopologicalGroup

end DixmierMalliavin
