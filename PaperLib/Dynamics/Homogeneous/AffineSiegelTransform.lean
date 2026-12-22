module

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Dynamics.Homogeneous.SiegelMoments
public import PaperLib.Dynamics.Homogeneous.SLInvariantMeasure
public import PaperLib.Dynamics.Homogeneous.SLParabolicHaar
public import PaperLib.Dynamics.Homogeneous.StandardSiegelSet
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Monoid
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Affine Congruence Quotients, Affine Siegel Transform, and First Moment Formula

This module develops the homogeneous dynamics of affine unimodular lattices
$g(\mathbb{Z}^d + v/N)$ ($v \in \mathbb{Z}^d$, $N \in \mathbb{N}$), establishing:

1. **Affine congruence stabilizers and invariant quotient probability measures**:
   `Dynamics.affineCongruenceSubgroup` $\Gamma_{N, v} \le \mathrm{SL}(d, \mathbb{Z}) \le
   \mathrm{SL}(d, \mathbb{R})$ stabilizing $v \bmod N$, its finite relative index inside
   $\mathrm{SL}(d, \mathbb{Z})$ for $N \ne 0$, explicit right fundamental domains from finite
   right-coset tilings, the invariant quotient probability measure
   `Dynamics.affineQuotientMeasure` $\mu_{N, v}$, almost-everywhere lift properties, and the
   finite-cover averaging identity for $\mathrm{SL}(d, \mathbb{Z})$-right-invariant observables.
2. **Affine lattice counting measure and Siegel transform**:
   the counting measure `Dynamics.affineLatticeMeasure` on $\mathbb{R}^d \setminus \{0\}$
   associated to each coset $g \Gamma_{N, v}$, its identification with
   `Dynamics.shiftedLatticeCount`, measurability, left $\mathrm{SL}(d, \mathbb{R})$-equivariance,
   and the affine Siegel transform `Dynamics.affineSiegelTransform`.
3. **$L^p$ ball-counting moments and Marklof–Strömbergsson first moment formula**:
   finiteness and dominated-convergence asymptotics of the $p$-th ball-counting moment for
   $1 \le p < d$, together with the Marklof–Strömbergsson first moment formulas
   `Dynamics.lintegral_affineLatticeMeasure_eq_volume` and
   `Dynamics.integral_affineSiegelTransform_eq` for $d \ge 2$ and $N \ne 0$.

All results are proved under standard Lean axioms.

## Main declarations

- `Dynamics.affineCongruenceSubgroup`, `Dynamics.coe_affineCongruenceSubgroup`,
  `Dynamics.mem_affineCongruenceSubgroup_iff`,
  `Dynamics.affineCongruenceSubgroup_le_specialLinearIntSubgroup`,
  `Dynamics.principalCongruenceSubgroupZMod_le_affineCongruence`,
  `Dynamics.affineCongruenceSubgroup_finiteRelIndex`,
  `Dynamics.countable_affineCongruenceSubgroup`: affine congruence stabilizer $\Gamma_{N, v}$.
- `Dynamics.affineQuotientMeasure`, `Dynamics.affineQuotientMeasure_eq_quotientProbMeasure`,
  `Dynamics.isProbabilityMeasure_affineQuotientMeasure`,
  `Dynamics.smulInvariantMeasure_affineQuotientMeasure`,
  `Dynamics.ae_sl_of_ae_affineQuotient`,
  `Dynamics.lintegral_rightInvariant_affineQuotient_eq`: invariant quotient probability measure
  $\mu_{N, v}$ and finite-cover averaging.
- `Dynamics.affineLatticeMeasure`, `Dynamics.affineLatticeMeasure_mk_apply`,
  `Dynamics.affineLatticeMeasure_mk_apply_of_notMem`,
  `Dynamics.measurable_affineLatticeMeasure_apply`, `Dynamics.affineLatticeMeasure_smul`:
  affine lattice counting measure on $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$.
- `Dynamics.affineSiegelTransform`, `Dynamics.affineSiegelTransform_def`,
  `Dynamics.affineSiegelTransform_mk`, `Dynamics.affineSiegelTransform_indicator_eq`:
  affine Siegel transform.
- `Dynamics.lintegral_affineLatticeMeasure_ball_pow_lt_top`,
  `Dynamics.tendsto_lintegral_affineLatticeMeasure_ball_pow_div`: $L^p$ ball-moment finiteness
  and asymptotic volume ratio for $1 \le p < d$.
- `Dynamics.lintegral_affineLatticeMeasure_eq_volume`,
  `Dynamics.integral_affineSiegelTransform_eq`: Marklof–Strömbergsson first moment formula for
  $d \ge 2$ and $N \ne 0$.

## References

* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise

namespace Dynamics

/-! ### 1. Congruence Stabilizer `Γ_{N, v}` & Quotient Probability Measure `μ_{N, v}` -/

section AffineCongruence

private def affineCongruenceIntSubgroup (d : ℕ) (v : Fin d → ℤ) (N : ℕ) : Subgroup SL(d, ℤ) where
  carrier := {γ : SL(d, ℤ) | ∀ i : Fin d, ((γ.val.mulVec v i : ℤ) : ZMod N) = (v i : ZMod N)}
  one_mem' i := by simp
  mul_mem' {γ₁ γ₂} h₁ h₂ i := by
    change (((γ₁.val * γ₂.val).mulVec v i : ℤ) : ZMod N) = (v i : ZMod N)
    rw [← Matrix.mulVec_mulVec]
    calc
      ((γ₁.val.mulVec (γ₂.val.mulVec v) i : ℤ) : ZMod N)
          = ∑ j : Fin d, ((γ₁.val i j : ℤ) : ZMod N) * ((γ₂.val.mulVec v j : ℤ) : ZMod N) := by
            simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : Fin d, ((γ₁.val i j : ℤ) : ZMod N) * (v j : ZMod N) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [h₂ j]
      _ = ((γ₁.val.mulVec v i : ℤ) : ZMod N) := by simp [Matrix.mulVec, dotProduct]
      _ = (v i : ZMod N) := h₁ i
  inv_mem' {γ} h i := by
    have hmul : (γ⁻¹.val * γ.val).mulVec v i = v i := by
      have h1 : γ⁻¹.val * γ.val = 1 := congrArg Subtype.val (inv_mul_cancel γ)
      rw [h1, Matrix.one_mulVec]
    have hcast : ((γ⁻¹.val.mulVec (γ.val.mulVec v) i : ℤ) : ZMod N) = (v i : ZMod N) := by
      rw [Matrix.mulVec_mulVec, hmul]
    calc
      ((γ⁻¹.val.mulVec v i : ℤ) : ZMod N)
          = ∑ j : Fin d, ((γ⁻¹.val i j : ℤ) : ZMod N) * (v j : ZMod N) := by
            simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : Fin d, ((γ⁻¹.val i j : ℤ) : ZMod N) * ((γ.val.mulVec v j : ℤ) : ZMod N) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [h j]
      _ = ((γ⁻¹.val.mulVec (γ.val.mulVec v) i : ℤ) : ZMod N) := by
            simp [Matrix.mulVec, dotProduct]
      _ = (v i : ZMod N) := hcast

/-- The affine congruence stabilizer $\Gamma_{N, v} \le \mathrm{SL}(d, \mathbb{Z}) \le
\mathrm{SL}(d, \mathbb{R})$ consisting of integral unimodular matrices fixing $v \bmod N$. -/
def affineCongruenceSubgroup (d : ℕ) (v : Fin d → ℤ) (N : ℕ) : Subgroup SL(d, ℝ) :=
  (affineCongruenceIntSubgroup d v N).map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

/-- Membership characterization for `Dynamics.affineCongruenceSubgroup`. -/
@[simp, grind =]
theorem mem_affineCongruenceSubgroup_iff {d : ℕ} {v : Fin d → ℤ} {N : ℕ} {g : SL(d, ℝ)} :
    g ∈ affineCongruenceSubgroup d v N ↔
      ∃ γ : SL(d, ℤ),
        (∀ i : Fin d, ((γ.val.mulVec v i : ℤ) : ZMod N) = (v i : ZMod N)) ∧
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = g :=
  Iff.rfl

/-- Carrier characterization for `Dynamics.affineCongruenceSubgroup`. -/
theorem coe_affineCongruenceSubgroup (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    (affineCongruenceSubgroup d v N : Set SL(d, ℝ)) =
      {g : SL(d, ℝ) | ∃ γ : SL(d, ℤ),
        (∀ i : Fin d, ((γ.val.mulVec v i : ℤ) : ZMod N) = (v i : ZMod N)) ∧
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = g} := by
  ext g; exact mem_affineCongruenceSubgroup_iff

/-- The affine congruence stabilizer $\Gamma_{N, v}$ is a subgroup of
`Dynamics.specialLinearIntSubgroup d`. -/
theorem affineCongruenceSubgroup_le_specialLinearIntSubgroup (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    affineCongruenceSubgroup d v N ≤ specialLinearIntSubgroup d := by
  rintro g ⟨γ, -, rfl⟩
  rw [specialLinearIntSubgroup_def]
  exact ⟨γ, rfl⟩

/-- The image in $\mathrm{SL}(d, \mathbb{R})$ of the principal congruence subgroup of level $N$ is
contained in `Dynamics.affineCongruenceSubgroup d v N`. -/
theorem principalCongruenceSubgroupZMod_le_affineCongruence (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    (Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod (Fin d) N).map
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ≤
      affineCongruenceSubgroup d v N := by
  rintro g ⟨γ, hγ, rfl⟩
  refine ⟨γ, fun i ↦ ?_, rfl⟩
  have hentry := Matrix.SpecialLinearGroup.mem_principalCongruenceSubgroupZMod_iff.mp hγ
  calc
    ((γ.val.mulVec v i : ℤ) : ZMod N)
        = ∑ j : Fin d, ((γ.val i j : ℤ) : ZMod N) * (v j : ZMod N) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ j : Fin d, (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ZMod N) * (v j : ZMod N) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]
    _ = (((1 : Matrix (Fin d) (Fin d) ℤ).mulVec v i : ℤ) : ZMod N) := by
          simp [Matrix.mulVec, dotProduct]
    _ = (v i : ZMod N) := by rw [Matrix.one_mulVec]

/-- For every nonzero level $N$, `Dynamics.affineCongruenceSubgroup d v N` has finite relative index
in `Dynamics.specialLinearIntSubgroup d`. -/
theorem affineCongruenceSubgroup_finiteRelIndex {d : ℕ} (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    (affineCongruenceSubgroup d v N).IsFiniteRelIndex (specialLinearIntSubgroup d) := by
  have : NeZero N := ⟨hN⟩
  have hprinc :
      (Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod (Fin d) N).IsFiniteRelIndex ⊤ :=
    Subgroup.isFiniteRelIndex_top_iff.mpr
      (Matrix.SpecialLinearGroup.instFiniteIndexPrincipalCongruenceSubgroupZMod N)
  have hmap :
      ((Matrix.SpecialLinearGroup.principalCongruenceSubgroupZMod (Fin d) N).map
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).IsFiniteRelIndex
          (specialLinearIntSubgroup d) := by
    rw [specialLinearIntSubgroup_def, ← Subgroup.map_top
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))]
    exact hprinc.map _
  exact @Subgroup.isFiniteRelIndex_of_le_left _ _ _ _ (specialLinearIntSubgroup d) hmap
    (principalCongruenceSubgroupZMod_le_affineCongruence d v N)

private lemma countable_specialLinearIntSubgroup (d : ℕ) :
    Countable (specialLinearIntSubgroup d) := by
  have _ : Countable (Matrix (Fin d) (Fin d) ℤ) :=
    inferInstanceAs (Countable (Fin d → Fin d → ℤ))
  have _ : Countable SL(d, ℤ) := Subtype.val_injective.countable
  have hcnt_set : (specialLinearIntSubgroup d : Set SL(d, ℝ)).Countable := by
    refine (Set.countable_range (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).mono ?_
    intro g hg
    rw [SetLike.mem_coe, specialLinearIntSubgroup_def] at hg
    obtain ⟨γ, rfl⟩ := hg
    exact ⟨γ, rfl⟩
  exact hcnt_set.to_subtype

/-- The affine congruence stabilizer `Dynamics.affineCongruenceSubgroup d v N` is countable. -/
theorem countable_affineCongruenceSubgroup (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    Countable (affineCongruenceSubgroup d v N) := by
  have _ : Countable (specialLinearIntSubgroup d) := countable_specialLinearIntSubgroup d
  exact (Subgroup.inclusion_injective
    (affineCongruenceSubgroup_le_specialLinearIntSubgroup d v N)).countable

private lemma locallyCompactSpace_slReal (d : ℕ) : LocallyCompactSpace SL(d, ℝ) := by
  have _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private noncomputable def affineHaarSL (d : ℕ) : Measure SL(d, ℝ) :=
  let _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  Measure.haar

private lemma isHaarMeasure_affineHaarSL (d : ℕ) : (affineHaarSL d).IsHaarMeasure := by
  let _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  change (Measure.haar : Measure SL(d, ℝ)).IsHaarMeasure
  infer_instance

private lemma isMulRightInvariant_affineHaarSL (d : ℕ) : (affineHaarSL d).IsMulRightInvariant := by
  have _ := isHaarMeasure_affineHaarSL d
  exact isMulRightInvariant_haar_slReal d (affineHaarSL d)

private noncomputable def slIntFundamentalDomain {d : ℕ} (hd : 1 ≤ d) : Set SL(d, ℝ) :=
  (exists_borel_rightFundamentalDomain_subset_standardSiegelSet hd).choose

private lemma slIntFundamentalDomain_subset {d : ℕ} (hd : 1 ≤ d) :
    slIntFundamentalDomain hd ⊆ standardSiegelSet d :=
  (exists_borel_rightFundamentalDomain_subset_standardSiegelSet hd).choose_spec.1

private lemma measurableSet_slIntFundamentalDomain {d : ℕ} (hd : 1 ≤ d) :
    MeasurableSet (slIntFundamentalDomain hd) :=
  (exists_borel_rightFundamentalDomain_subset_standardSiegelSet hd).choose_spec.2.1

private lemma existsUnique_mul_slIntFundamentalDomain {d : ℕ} (hd : 1 ≤ d) (g : SL(d, ℝ)) :
    ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ slIntFundamentalDomain hd :=
  (exists_borel_rightFundamentalDomain_subset_standardSiegelSet hd).choose_spec.2.2 g

private lemma isFundamentalDomain_slInt {d : ℕ} (hd : 1 ≤ d) (μ : Measure SL(d, ℝ)) :
    IsFundamentalDomain (specialLinearIntSubgroup d).op (slIntFundamentalDomain hd) μ := by
  refine IsFundamentalDomain.mk' (measurableSet_slIntFundamentalDomain hd).nullMeasurableSet
    fun g ↦ ?_
  have hbij : Function.Bijective (Subgroup.equivOp (specialLinearIntSubgroup d)) :=
    (Subgroup.equivOp (specialLinearIntSubgroup d)).bijective
  refine hbij.existsUnique_iff.mpr ?_
  exact existsUnique_mul_slIntFundamentalDomain hd g

private lemma measure_slIntFundamentalDomain_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ (slIntFundamentalDomain hd) ≠ 0 := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_haar_slReal d μ
  have _ : Countable (specialLinearIntSubgroup d) := countable_specialLinearIntSubgroup d
  have _ : Countable (specialLinearIntSubgroup d).op :=
    (Subgroup.equivOp (specialLinearIntSubgroup d)).symm.injective.countable
  exact (isFundamentalDomain_slInt hd μ).measure_ne_zero (NeZero.ne μ)

private lemma measure_slIntFundamentalDomain_ne_top {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ (slIntFundamentalDomain hd) ≠ ⊤ :=
  ((measure_mono (slIntFundamentalDomain_subset hd)).trans_lt
    (measure_standardSiegelSet_lt_top d μ)).ne

private noncomputable def affineFundamentalDomain {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) (N : ℕ) : Set SL(d, ℝ) :=
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  ⋃ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
    (fun g : SL(d, ℝ) ↦ g * (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ))) ⁻¹' slIntFundamentalDomain hd

private lemma measurableSet_affineFundamentalDomain {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    MeasurableSet (affineFundamentalDomain hd v N) := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  have _ : Γ.IsFiniteRelIndex Γ₀ := affineCongruenceSubgroup_finiteRelIndex v hN
  have _ : (Γ.subgroupOf Γ₀).FiniteIndex := inferInstance
  have _ : Finite (Γ₀ ⧸ Γ.subgroupOf Γ₀) := inferInstance
  refine MeasurableSet.iUnion fun q ↦ (measurableSet_slIntFundamentalDomain hd).preimage ?_
  exact (continuous_mul_const (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ))).measurable

private lemma pairwiseDisjoint_affineFundamentalDomain {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) (N : ℕ) :
    let Γ₀ := specialLinearIntSubgroup d
    let Γ := affineCongruenceSubgroup d v N
    Pairwise (Disjoint on fun q : Γ₀ ⧸ Γ.subgroupOf Γ₀ ↦
      (fun g : SL(d, ℝ) ↦ g * (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ))) ⁻¹'
        slIntFundamentalDomain hd) := by
  intro Γ₀ Γ q₁ q₂ hne
  refine Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne ?_
  have huniq := (existsUnique_mul_slIntFundamentalDomain hd g).unique hg₁ hg₂
  have hinv : (q₁.out : Γ₀) = q₂.out := inv_injective huniq
  have hq : (QuotientGroup.mk (q₁.out : Γ₀) : Γ₀ ⧸ Γ.subgroupOf Γ₀) =
      QuotientGroup.mk (q₂.out : Γ₀) := congrArg QuotientGroup.mk hinv
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq

private lemma existsUnique_mul_affineFundamentalDomain {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) (N : ℕ) (g : SL(d, ℝ)) :
    ∃! γ : affineCongruenceSubgroup d v N,
      g * (γ : SL(d, ℝ)) ∈ affineFundamentalDomain hd v N := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  have hle : Γ ≤ Γ₀ := affineCongruenceSubgroup_le_specialLinearIntSubgroup d v N
  obtain ⟨δ, hδ, hδ_uniq⟩ := existsUnique_mul_slIntFundamentalDomain hd g
  let q : Γ₀ ⧸ Γ.subgroupOf Γ₀ := QuotientGroup.mk δ⁻¹
  let r : Γ₀ := q.out
  have hq_eq : QuotientGroup.mk r = q := QuotientGroup.out_eq' q
  have hmem_sub : r⁻¹ * δ⁻¹ ∈ Γ.subgroupOf Γ₀ := QuotientGroup.eq.mp hq_eq
  have hmem_Γ : (δ : SL(d, ℝ)) * (r : SL(d, ℝ)) ∈ Γ := by
    have hinv : (r⁻¹ * δ⁻¹)⁻¹ ∈ Γ.subgroupOf Γ₀ := (Γ.subgroupOf Γ₀).inv_mem hmem_sub
    simpa [Subgroup.mem_subgroupOf, mul_inv_rev] using hinv
  let γ₀ : Γ := ⟨(δ : SL(d, ℝ)) * (r : SL(d, ℝ)), hmem_Γ⟩
  have hγ₀ : g * (γ₀ : SL(d, ℝ)) ∈ affineFundamentalDomain hd v N := by
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    change g * ((γ₀ : Γ) : SL(d, ℝ)) * (((r⁻¹ : Γ₀) : SL(d, ℝ))) ∈ slIntFundamentalDomain hd
    have hcoe : ((γ₀ : Γ) : SL(d, ℝ)) = (δ : SL(d, ℝ)) * (r : SL(d, ℝ)) := rfl
    rw [hcoe, Subgroup.coe_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    exact hδ
  refine ⟨γ₀, hγ₀, fun γ₁ hγ₁ ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := Set.mem_iUnion.mp hγ₁
  let γ₁' : Γ₀ := ⟨(γ₁ : SL(d, ℝ)), hle γ₁.property⟩
  let δ₁ : Γ₀ := γ₁' * (q₁.out : Γ₀)⁻¹
  have hq₁' : g * (δ₁ : SL(d, ℝ)) ∈ slIntFundamentalDomain hd := by
    change g * (γ₁ : SL(d, ℝ)) * (((q₁.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ)) ∈
      slIntFundamentalDomain hd at hq₁
    rwa [mul_assoc] at hq₁
  have hδ₁_eq : δ₁ = δ := hδ_uniq δ₁ hq₁'
  have hγ₁'_sub : γ₁' ∈ Γ.subgroupOf Γ₀ := Subgroup.mem_subgroupOf.mpr γ₁.property
  have hq₁_eq : q₁ = q := by
    have h1 : (q₁.out : Γ₀) * γ₁'⁻¹ = δ⁻¹ := by
      have := congrArg Inv.inv hδ₁_eq
      simpa [δ₁, mul_inv_rev] using this
    have h2 : (QuotientGroup.mk ((q₁.out : Γ₀) * γ₁'⁻¹) : Γ₀ ⧸ Γ.subgroupOf Γ₀) = q :=
      congrArg QuotientGroup.mk h1
    have h3 : (QuotientGroup.mk ((q₁.out : Γ₀) * γ₁'⁻¹) : Γ₀ ⧸ Γ.subgroupOf Γ₀) = q₁ := by
      rw [← QuotientGroup.out_eq' q₁, QuotientGroup.eq]
      have hinv : γ₁'⁻¹ ∈ Γ.subgroupOf Γ₀ := (Γ.subgroupOf Γ₀).inv_mem hγ₁'_sub
      simpa [mul_assoc] using hinv
    exact h3.symm.trans h2
  subst hq₁_eq
  have hγ₁'_eq : γ₁' = δ * r := by
    have := congrArg (· * r) hδ₁_eq
    simpa [δ₁, r, mul_assoc] using this
  exact Subtype.ext (show (γ₁ : SL(d, ℝ)) = (γ₀ : SL(d, ℝ)) from
    congrArg (Subtype.val : Γ₀ → SL(d, ℝ)) hγ₁'_eq)

private lemma isFundamentalDomain_affineFundamentalDomain {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (μ : Measure SL(d, ℝ)) :
    IsFundamentalDomain (affineCongruenceSubgroup d v N).op
      (affineFundamentalDomain hd v N) μ := by
  refine IsFundamentalDomain.mk'
    (measurableSet_affineFundamentalDomain hd v hN).nullMeasurableSet fun g ↦ ?_
  have hbij : Function.Bijective (Subgroup.equivOp (affineCongruenceSubgroup d v N)) :=
    (Subgroup.equivOp (affineCongruenceSubgroup d v N)).bijective
  exact hbij.existsUnique_iff.mpr (existsUnique_mul_affineFundamentalDomain hd v N g)

private lemma measure_affineFundamentalDomain_eq {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    let Γ₀ := specialLinearIntSubgroup d
    let Γ := affineCongruenceSubgroup d v N
    μ (affineFundamentalDomain hd v N) =
      (Nat.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞) * μ (slIntFundamentalDomain hd) := by
  intro Γ₀ Γ
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_haar_slReal d μ
  have _ : Γ.IsFiniteRelIndex Γ₀ := affineCongruenceSubgroup_finiteRelIndex v hN
  have _ : (Γ.subgroupOf Γ₀).FiniteIndex := inferInstance
  have _ : Finite (Γ₀ ⧸ Γ.subgroupOf Γ₀) := inferInstance
  let _ : Fintype (Γ₀ ⧸ Γ.subgroupOf Γ₀) := Fintype.ofFinite _
  rw [affineFundamentalDomain, measure_iUnion (pairwiseDisjoint_affineFundamentalDomain hd v N)
    fun q ↦ (measurableSet_slIntFundamentalDomain hd).preimage
      (continuous_mul_const (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ))).measurable]
  have hpiece : ∀ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
      μ ((fun g : SL(d, ℝ) ↦ g * (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ))) ⁻¹'
        slIntFundamentalDomain hd) = μ (slIntFundamentalDomain hd) := fun q ↦
    measure_preimage_mul_right μ (((q.out : Γ₀)⁻¹ : Γ₀) : SL(d, ℝ)) (slIntFundamentalDomain hd)
  simp_rw [hpiece, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card]

private lemma measure_affineFundamentalDomain_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ (affineFundamentalDomain hd v N) ≠ 0 := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  have _ : Γ.IsFiniteRelIndex Γ₀ := affineCongruenceSubgroup_finiteRelIndex v hN
  have _ : (Γ.subgroupOf Γ₀).FiniteIndex := inferInstance
  have _ : Finite (Γ₀ ⧸ Γ.subgroupOf Γ₀) := inferInstance
  rw [measure_affineFundamentalDomain_eq hd v hN μ]
  have hpos : 0 < Nat.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) := Nat.card_pos
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (measure_slIntFundamentalDomain_ne_zero hd μ)

private lemma measure_affineFundamentalDomain_ne_top {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure] :
    μ (affineFundamentalDomain hd v N) ≠ ⊤ := by
  rw [measure_affineFundamentalDomain_eq hd v hN μ]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_slIntFundamentalDomain_ne_top hd μ)

/-- The $\mathrm{SL}(d, \mathbb{R})$-invariant probability measure $\mu_{N, v}$ on the affine
congruence quotient $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$ ($d \ge 1$). -/
noncomputable def affineQuotientMeasure {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℤ) (N : ℕ) :
    Measure (SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) :=
  QuotientGroup.quotientProbMeasure (affineCongruenceSubgroup d v N)
    (affineHaarSL d) (affineFundamentalDomain hd v N)

/-- `Dynamics.affineQuotientMeasure` coincides with `QuotientGroup.quotientProbMeasure` for any
left Haar measure $\mu$ on $\mathrm{SL}(d, \mathbb{R})$ and any Borel right fundamental domain
$\mathcal{F}$ for $\Gamma_{N, v}$. -/
theorem affineQuotientMeasure_eq_quotientProbMeasure {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure]
    {𝓕 : Set SL(d, ℝ)}
    (h𝓕 : IsFundamentalDomain (affineCongruenceSubgroup d v N).op 𝓕 μ) :
    affineQuotientMeasure hd v N =
      QuotientGroup.quotientProbMeasure (affineCongruenceSubgroup d v N) μ 𝓕 := by
  let _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  have _ := isHaarMeasure_affineHaarSL d
  have _ := isMulRightInvariant_affineHaarSL d
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_haar_slReal d μ
  have _ : Countable (affineCongruenceSubgroup d v N) := countable_affineCongruenceSubgroup d v N
  have hsmul : μ = Measure.haarScalarFactor μ (affineHaarSL d) • affineHaarSL d :=
    Measure.isMulLeftInvariant_eq_smul μ (affineHaarSL d)
  set c : ℝ≥0 := Measure.haarScalarFactor μ (affineHaarSL d)
  have hc_pos : 0 < (c : ℝ≥0∞) :=
    ENNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μ (affineHaarSL d))
  have hc_ne0 : (c : ℝ≥0∞) ≠ 0 := hc_pos.ne'
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hFD₂ : IsFundamentalDomain (affineCongruenceSubgroup d v N).op
      (affineFundamentalDomain hd v N) μ :=
    isFundamentalDomain_affineFundamentalDomain hd v hN μ
  rw [← QuotientGroup.quotientProbMeasure_eq hFD₂ h𝓕, affineQuotientMeasure]
  have hzero := measure_affineFundamentalDomain_ne_zero hd v hN (affineHaarSL d)
  have htop := measure_affineFundamentalDomain_ne_top hd v hN (affineHaarSL d)
  have hzero' := measure_affineFundamentalDomain_ne_zero hd v hN μ
  have htop' := measure_affineFundamentalDomain_ne_top hd v hN μ
  ext s hs
  rw [QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero htop hs,
    QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero' htop' hs,
    hsmul, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_top), mul_assoc,
    mul_left_comm (affineHaarSL d (affineFundamentalDomain hd v N))⁻¹ (c : ℝ≥0∞),
    ← mul_assoc (c : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul]

/-- For every $d \ge 1$ and $N \ne 0$, `Dynamics.affineQuotientMeasure hd v N` is a probability
measure. -/
theorem isProbabilityMeasure_affineQuotientMeasure {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    IsProbabilityMeasure (affineQuotientMeasure hd v N) := by
  have _ := isHaarMeasure_affineHaarSL d
  exact QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    (measure_affineFundamentalDomain_ne_zero hd v hN (affineHaarSL d))
    (measure_affineFundamentalDomain_ne_top hd v hN (affineHaarSL d))

/-- For every $d \ge 1$ and $N \ne 0$, `Dynamics.affineQuotientMeasure hd v N` is invariant under
the left action of $\mathrm{SL}(d, \mathbb{R})$. -/
theorem smulInvariantMeasure_affineQuotientMeasure {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    SMulInvariantMeasure SL(d, ℝ) (SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N)
      (affineQuotientMeasure hd v N) := by
  have _ := isHaarMeasure_affineHaarSL d
  have _ := isMulRightInvariant_affineHaarSL d
  have _ : Countable (affineCongruenceSubgroup d v N) := countable_affineCongruenceSubgroup d v N
  exact QuotientGroup.smulInvariantMeasure_quotientProbMeasure
    (isFundamentalDomain_affineFundamentalDomain hd v hN (affineHaarSL d))

/-- An almost-everywhere property on $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$ with respect to
`Dynamics.affineQuotientMeasure` lifts to an almost-everywhere property on
$\mathrm{SL}(d, \mathbb{R})$ with respect to every left Haar measure $\mu$. -/
theorem ae_sl_of_ae_affineQuotient {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    (μ : Measure SL(d, ℝ)) [μ.IsHaarMeasure]
    {P : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → Prop}
    (hP : ∀ᵐ x ∂(affineQuotientMeasure hd v N), P x) :
    ∀ᵐ g ∂μ, P (QuotientGroup.mk g) := by
  let Γ := affineCongruenceSubgroup d v N
  have _ := isHaarMeasure_affineHaarSL d
  have _ := isMulRightInvariant_affineHaarSL d
  have _ : Countable Γ := countable_affineCongruenceSubgroup d v N
  have hzero : affineHaarSL d (affineFundamentalDomain hd v N) ≠ 0 :=
    measure_affineFundamentalDomain_ne_zero hd v hN (affineHaarSL d)
  have htop : affineHaarSL d (affineFundamentalDomain hd v N) ≠ ⊤ :=
    measure_affineFundamentalDomain_ne_top hd v hN (affineHaarSL d)
  obtain ⟨B, hSB, hB_meas, hB_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  rw [affineQuotientMeasure,
    QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero htop hB_meas] at hB_zero
  have hpiece0 :
      affineHaarSL d ((QuotientGroup.mk ⁻¹' B) ∩ affineFundamentalDomain hd v N) = 0 := by
    rcases mul_eq_zero.mp hB_zero with hinv | hmeas
    · exact ((ENNReal.inv_ne_zero.mpr htop) hinv).elim
    · exact hmeas
  have hcover : (QuotientGroup.mk ⁻¹' B : Set SL(d, ℝ)) =
      ⋃ γ : Γ, (fun g : SL(d, ℝ) ↦ g * (γ : SL(d, ℝ))) ⁻¹'
        ((QuotientGroup.mk ⁻¹' B) ∩ affineFundamentalDomain hd v N) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hg
      obtain ⟨γ, hγ, -⟩ := existsUnique_mul_affineFundamentalDomain hd v N g
      refine ⟨γ, ?_, hγ⟩
      have hmk : (QuotientGroup.mk (g * (γ : SL(d, ℝ))) : SL(d, ℝ) ⧸ Γ) = QuotientGroup.mk g := by
        rw [QuotientGroup.eq]
        simp [mul_assoc]
      rwa [hmk]
    · rintro ⟨γ, hg, -⟩
      have hmk : (QuotientGroup.mk (g * (γ : SL(d, ℝ))) : SL(d, ℝ) ⧸ Γ) = QuotientGroup.mk g := by
        rw [QuotientGroup.eq]
        simp [mul_assoc]
      rwa [hmk] at hg
  have hhaar0 : affineHaarSL d (QuotientGroup.mk ⁻¹' B) = 0 := by
    rw [hcover]
    refine measure_iUnion_null fun γ ↦ ?_
    rw [measure_preimage_mul_right (affineHaarSL d) (γ : SL(d, ℝ))
      ((QuotientGroup.mk ⁻¹' B) ∩ affineFundamentalDomain hd v N)]
    exact hpiece0
  let _ : LocallyCompactSpace SL(d, ℝ) := locallyCompactSpace_slReal d
  have hsmul : μ = Measure.haarScalarFactor μ (affineHaarSL d) • affineHaarSL d :=
    Measure.isMulLeftInvariant_eq_smul μ (affineHaarSL d)
  have hμ0 : μ (QuotientGroup.mk ⁻¹' B) = 0 := by
    rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul, hhaar0, mul_zero]
  rw [ae_iff]
  exact measure_mono_null (fun g hg ↦ hSB hg) hμ0

private lemma measurable_quotientGroup_mk {d : ℕ} (v : Fin d → ℤ) (N : ℕ) :
    Measurable (@QuotientGroup.mk SL(d, ℝ) _ (affineCongruenceSubgroup d v N)) :=
  fun _ hs ↦ hs

private lemma lintegral_affineQuotientMeasure_eq_sum {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    {f : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(affineQuotientMeasure hd v N) =
      ((Nat.card (specialLinearIntSubgroup d ⧸
          (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d)) : ℝ≥0∞) *
        affineHaarSL d (slIntFundamentalDomain hd))⁻¹ *
      ∑' q : specialLinearIntSubgroup d ⧸
          (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d),
        ∫⁻ g in slIntFundamentalDomain hd,
          f (QuotientGroup.mk (g * ((q.out : specialLinearIntSubgroup d) : SL(d, ℝ))))
            ∂(affineHaarSL d) := by
  have _ := isHaarMeasure_affineHaarSL d
  have _ := isMulRightInvariant_affineHaarSL d
  have _ : (affineCongruenceSubgroup d v N).IsFiniteRelIndex (specialLinearIntSubgroup d) :=
    affineCongruenceSubgroup_finiteRelIndex v hN
  have _ : ((affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d)).FiniteIndex :=
    inferInstance
  have _ : Finite (specialLinearIntSubgroup d ⧸
      (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d)) := inferInstance
  have hzero := measure_affineFundamentalDomain_ne_zero hd v hN (affineHaarSL d)
  have htop := measure_affineFundamentalDomain_ne_top hd v hN (affineHaarSL d)
  have h1 : ∫⁻ x, f x ∂(affineQuotientMeasure hd v N) =
      (affineHaarSL d (affineFundamentalDomain hd v N))⁻¹ *
        ∫⁻ g in affineFundamentalDomain hd v N, f (QuotientGroup.mk g) ∂(affineHaarSL d) := by
    rw [affineQuotientMeasure,
      QuotientGroup.quotientProbMeasure_of_ne_zero_ne_top hzero htop,
      lintegral_smul_measure, smul_eq_mul, QuotientGroup.quotientMeasure_def,
      lintegral_map hf (measurable_quotientGroup_mk v N)]
  rw [h1, measure_affineFundamentalDomain_eq hd v hN]
  congr 1
  have hpiece_meas : ∀ q : specialLinearIntSubgroup d ⧸
      (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d),
      MeasurableSet ((fun g : SL(d, ℝ) ↦
        g * (((q.out : specialLinearIntSubgroup d)⁻¹ : specialLinearIntSubgroup d) : SL(d, ℝ))) ⁻¹'
          slIntFundamentalDomain hd) := fun q ↦
    (measurableSet_slIntFundamentalDomain hd).preimage
      (continuous_mul_const _).measurable
  have h2 : ∫⁻ g in affineFundamentalDomain hd v N, f (QuotientGroup.mk g) ∂(affineHaarSL d) =
      ∑' q : specialLinearIntSubgroup d ⧸
          (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d),
        ∫⁻ g in (fun g : SL(d, ℝ) ↦
          g * (((q.out : specialLinearIntSubgroup d)⁻¹ :
            specialLinearIntSubgroup d) : SL(d, ℝ))) ⁻¹' slIntFundamentalDomain hd,
          f (QuotientGroup.mk g) ∂(affineHaarSL d) := by
    rw [affineFundamentalDomain]
    exact lintegral_iUnion hpiece_meas (pairwiseDisjoint_affineFundamentalDomain hd v N)
      (fun g ↦ f (QuotientGroup.mk g))
  rw [h2]
  refine tsum_congr fun q ↦ ?_
  let r : SL(d, ℝ) := ((q.out : specialLinearIntSubgroup d) : SL(d, ℝ))
  have hmp : MeasurePreserving (fun g : SL(d, ℝ) ↦ g * r) (affineHaarSL d) (affineHaarSL d) :=
    measurePreserving_mul_right (affineHaarSL d) r
  have hme : MeasurableEmbedding (fun g : SL(d, ℝ) ↦ g * r) :=
    (Homeomorph.mulRight r).measurableEmbedding
  have himg : (fun g : SL(d, ℝ) ↦ g * r) '' slIntFundamentalDomain hd =
      (fun g : SL(d, ℝ) ↦
        g * (((q.out : specialLinearIntSubgroup d)⁻¹ : specialLinearIntSubgroup d) : SL(d, ℝ))) ⁻¹'
        slIntFundamentalDomain hd := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, Subgroup.coe_inv]
    constructor
    · rintro ⟨g', hg', rfl⟩
      simpa [r, mul_assoc] using hg'
    · intro hg
      exact ⟨g * r⁻¹, hg, by simp [r, mul_assoc]⟩
  rw [← himg]
  have hres := hmp.setLIntegral_comp_preimage_emb hme (fun g ↦ f (QuotientGroup.mk g))
    ((fun g : SL(d, ℝ) ↦ g * r) '' slIntFundamentalDomain hd)
  rw [Set.preimage_image_eq _ (mul_left_injective r)] at hres
  exact hres.symm

@[instance_reducible]
private noncomputable def affineCosetFintype {d : ℕ} (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    Fintype (specialLinearIntSubgroup d ⧸
      (affineCongruenceSubgroup d v N).subgroupOf (specialLinearIntSubgroup d)) := by
  have _ : (affineCongruenceSubgroup d v N).IsFiniteRelIndex (specialLinearIntSubgroup d) :=
    affineCongruenceSubgroup_finiteRelIndex v hN
  exact Fintype.ofFinite _

/-- **Finite-cover averaging**: if a measurable observable $f : \mathrm{SL}(d, \mathbb{R}) /
\Gamma_{N, v} \to [0, \infty]$ factors through a $\mathrm{SL}(d, \mathbb{Z})$-right-invariant
function $F : \mathrm{SL}(d, \mathbb{R}) \to [0, \infty]$, then its integral over
$\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$ coincides with its integral over the unimodular
quotient $\mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d, \mathbb{Z})$. -/
theorem lintegral_rightInvariant_affineQuotient_eq {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    {f : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → ℝ≥0∞} (hf : Measurable f)
    {F : SL(d, ℝ) ⧸ affineCongruenceSubgroup d 0 1 → ℝ≥0∞} (hF : Measurable F)
    (hcompat : ∀ g : SL(d, ℝ), f (QuotientGroup.mk g) = F (QuotientGroup.mk g)) :
    ∫⁻ x, f x ∂(affineQuotientMeasure hd v N) =
      ∫⁻ x, F x ∂(affineQuotientMeasure hd 0 1) := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  let Γ₁ := affineCongruenceSubgroup d 0 1
  have _ := isHaarMeasure_affineHaarSL d
  let _ : Fintype (Γ₀ ⧸ Γ.subgroupOf Γ₀) := affineCosetFintype v hN
  let _ : Fintype (Γ₀ ⧸ Γ₁.subgroupOf Γ₀) := affineCosetFintype 0 one_ne_zero
  have h1 : Γ₁ = Γ₀ := by
    ext g
    simp [Γ₁, Γ₀, mem_affineCongruenceSubgroup_iff, specialLinearIntSubgroup_def]
  have hinv_F : ∀ (g : SL(d, ℝ)) (γ : Γ₀),
      F (QuotientGroup.mk (g * (γ : SL(d, ℝ)))) = F (QuotientGroup.mk g) := fun g γ ↦ by
    congr 1
    rw [QuotientGroup.eq]
    change (g * (γ : SL(d, ℝ)))⁻¹ * g ∈ Γ₁
    rw [h1]
    simp [mul_assoc]
  rw [lintegral_affineQuotientMeasure_eq_sum hd v hN hf,
    lintegral_affineQuotientMeasure_eq_sum hd 0 one_ne_zero hF]
  have hterm_N : ∀ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
      ∫⁻ g in slIntFundamentalDomain hd,
        f (QuotientGroup.mk (g * ((q.out : Γ₀) : SL(d, ℝ)))) ∂(affineHaarSL d) =
      ∫⁻ g in slIntFundamentalDomain hd, F (QuotientGroup.mk g) ∂(affineHaarSL d) := fun q ↦ by
    refine setLIntegral_congr_fun (measurableSet_slIntFundamentalDomain hd) fun g _ ↦ ?_
    rw [hcompat, hinv_F]
  have hterm_1 : ∀ q : Γ₀ ⧸ Γ₁.subgroupOf Γ₀,
      ∫⁻ g in slIntFundamentalDomain hd,
        F (QuotientGroup.mk (g * ((q.out : Γ₀) : SL(d, ℝ)))) ∂(affineHaarSL d) =
      ∫⁻ g in slIntFundamentalDomain hd, F (QuotientGroup.mk g) ∂(affineHaarSL d) := fun q ↦ by
    refine setLIntegral_congr_fun (measurableSet_slIntFundamentalDomain hd) fun g _ ↦ hinv_F g _
  simp_rw [hterm_N, hterm_1, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard1 : Fintype.card (Γ₀ ⧸ Γ₁.subgroupOf Γ₀) = 1 := by
    have hsub : Γ₁.subgroupOf Γ₀ = ⊤ := by ext γ; simp [h1]
    have hsubsing : Subsingleton (Γ₀ ⧸ Γ₁.subgroupOf Γ₀) := by
      refine ⟨fun x y ↦ ?_⟩
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          rw [QuotientGroup.eq, hsub]
          trivial
    exact Fintype.card_eq_one_iff.mpr ⟨QuotientGroup.mk 1, fun x ↦ hsubsing.elim x _⟩
  have hpos_N : (Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htop_N : (Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard1, Nat.cast_one, one_mul, one_mul, ENNReal.mul_inv (Or.inl hpos_N) (Or.inl htop_N),
    mul_comm ((Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞)⁻¹), mul_assoc, ← mul_assoc _ _
      (∫⁻ g in slIntFundamentalDomain hd, F (QuotientGroup.mk g) ∂(affineHaarSL d)),
    ENNReal.inv_mul_cancel hpos_N htop_N, one_mul]

end AffineCongruence

/-! ### 2. Affine Lattice Counting Measure and Affine Siegel Transform -/

section AffineLatticeAndSiegel

private noncomputable def affineShift {d : ℕ} (v : Fin d → ℤ) (N : ℕ) : Fin d → ℝ :=
  fun i ↦ (v i : ℝ) / (N : ℝ)

private lemma sl_inv_mulVec_cancel {d : ℕ} (g : SL(d, ℝ)) (u : Fin d → ℝ) :
    g⁻¹.val.mulVec (g.val.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec]
  have h1 : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [h1, Matrix.one_mulVec]

private lemma slInt_inv_mulVec_cancel {d : ℕ} (γ : SL(d, ℤ)) (z : Fin d → ℤ) :
    γ⁻¹.val.mulVec (γ.val.mulVec z) = z := by
  rw [Matrix.mulVec_mulVec]
  have h1 : γ⁻¹.val * γ.val = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  rw [h1, Matrix.one_mulVec]

private lemma slInt_mulVec_inv_cancel {d : ℕ} (γ : SL(d, ℤ)) (z : Fin d → ℤ) :
    γ.val.mulVec (γ⁻¹.val.mulVec z) = z := by
  rw [Matrix.mulVec_mulVec]
  have h1 : γ.val * γ⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [h1, Matrix.one_mulVec]

private noncomputable def affineLatticeMeasureRaw (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) : Measure (Fin d → ℝ) :=
  Measure.sum fun z : Fin d → ℤ ↦
    if (fun i ↦ (z i : ℝ) + affineShift v N i) = 0 then 0
    else Measure.dirac (g.val.mulVec fun i ↦ (z i : ℝ) + affineShift v N i)

private lemma affineLatticeMeasureRaw_apply (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) (A : Set (Fin d → ℝ)) :
    affineLatticeMeasureRaw d v N g A =
      shiftedLatticeCount (affineShift v N) (A \ {0}) g := by
  rw [affineLatticeMeasureRaw, Measure.sum_apply_of_countable, shiftedLatticeCount_def]
  refine tsum_congr fun z ↦ ?_
  set u : Fin d → ℝ := fun i ↦ (z i : ℝ) + affineShift v N i
  by_cases hu : u = 0
  · simp [hu, Matrix.mulVec_zero]
  · simp only [hu, ↓reduceIte, Measure.dirac_apply]
    have hgu_ne : g.val.mulVec u ≠ 0 := by
      intro h0
      apply hu
      have h1 := congrArg (g⁻¹.val.mulVec ·) h0
      rw [sl_inv_mulVec_cancel, Matrix.mulVec_zero] at h1
      exact h1
    by_cases hmem : g.val.mulVec u ∈ A
    · have hmem' : g.val.mulVec u ∈ A \ {0} := ⟨hmem, hgu_ne⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · have hmem' : g.val.mulVec u ∉ A \ {0} := fun h ↦ hmem h.1
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

private lemma exists_equiv_mul_affineCongruence {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    {γ : SL(d, ℝ)} (hγ : γ ∈ affineCongruenceSubgroup d v N) :
    ∃ e : (Fin d → ℤ) ≃ (Fin d → ℤ),
      ∀ z : Fin d → ℤ,
        γ.val.mulVec (fun i ↦ (z i : ℝ) + affineShift v N i) =
          (fun i ↦ ((e z i : ℤ) : ℝ) + affineShift v N i) := by
  obtain ⟨γ₀, hcong, rfl⟩ := mem_affineCongruenceSubgroup_iff.mp hγ
  have hmul_cast : ∀ w : Fin d → ℤ,
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec (fun i ↦ (w i : ℝ)) =
        fun i ↦ ((γ₀.val.mulVec w i : ℤ) : ℝ) := fun w ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct]
  by_cases hN : N = 0
  · subst hN
    let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
      { toFun := fun z ↦ γ₀.val.mulVec z
        invFun := fun z ↦ γ₀⁻¹.val.mulVec z
        left_inv := fun z ↦ slInt_inv_mulVec_cancel γ₀ z
        right_inv := fun z ↦ slInt_mulVec_inv_cancel γ₀ z }
    refine ⟨e, fun z ↦ ?_⟩
    have hshift : affineShift v 0 = 0 := by ext i; simp [affineShift]
    simpa [hshift, e] using hmul_cast z
  · have hdvd : ∀ i : Fin d, (N : ℤ) ∣ (γ₀.val.mulVec v i - v i) := fun i ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub (v i) (γ₀.val.mulVec v i) N).mp (hcong i).symm
    choose k hk using hdvd
    let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
      { toFun := fun z ↦ γ₀.val.mulVec z + k
        invFun := fun z ↦ γ₀⁻¹.val.mulVec (z - k)
        left_inv := fun z ↦ by
          change γ₀⁻¹.val.mulVec (γ₀.val.mulVec z + k - k) = z
          rw [add_sub_cancel_right, slInt_inv_mulVec_cancel]
        right_inv := fun z ↦ by
          change γ₀.val.mulVec (γ₀⁻¹.val.mulVec (z - k)) + k = z
          rw [slInt_mulVec_inv_cancel, sub_add_cancel] }
    refine ⟨e, fun z ↦ ?_⟩
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i
    have hv_eq : ((γ₀.val.mulVec v i : ℤ) : ℝ) = (v i : ℝ) + (N : ℝ) * (k i : ℝ) := by
      have : γ₀.val.mulVec v i = v i + (N : ℤ) * k i := by linarith [hk i]
      exact_mod_cast this
    have hlin : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec
        (fun j ↦ (z j : ℝ) + affineShift v N j) i =
        ((γ₀.val.mulVec z i : ℤ) : ℝ) + ((γ₀.val.mulVec v i : ℤ) : ℝ) / (N : ℝ) := by
      have h1 : (fun j ↦ (z j : ℝ) + affineShift v N j) =
          (fun j ↦ (z j : ℝ)) + (N : ℝ)⁻¹ • (fun j ↦ (v j : ℝ)) := by
        ext j; simp [affineShift, div_eq_inv_mul]
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hmul_cast z, hmul_cast v, div_eq_inv_mul]
    rw [hlin, hv_eq]
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply, Int.cast_add, affineShift]
    field_simp [hN_ne]
    ring

private lemma affineLatticeMeasureRaw_mul_right {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    (g : SL(d, ℝ)) {γ : SL(d, ℝ)} (hγ : γ ∈ affineCongruenceSubgroup d v N) :
    affineLatticeMeasureRaw d v N (g * γ) = affineLatticeMeasureRaw d v N g := by
  obtain ⟨e, he⟩ := exists_equiv_mul_affineCongruence hγ
  ext A _
  rw [affineLatticeMeasureRaw_apply, affineLatticeMeasureRaw_apply,
    shiftedLatticeCount_def, shiftedLatticeCount_def]
  rw [← e.tsum_eq (f := fun z : Fin d → ℤ ↦
    (A \ {0}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
      (g.val.mulVec fun i ↦ (z i : ℝ) + affineShift v N i))]
  refine tsum_congr fun z ↦ ?_
  have hmul : (g * γ).val.mulVec (fun i ↦ (z i : ℝ) + affineShift v N i) =
      g.val.mulVec (fun i ↦ ((e z i : ℤ) : ℝ) + affineShift v N i) := by
    change (g.val * γ.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, he z]
  rw [hmul]

/-- The affine lattice counting measure on $\mathbb{R}^d \setminus \{0\}$ associated to a coset
$g \Gamma_{N, v} \in \mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$, counting points of
$g((\mathbb{Z}^d + v/N) \setminus \{0\})$. -/
noncomputable def affineLatticeMeasure (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → Measure (Fin d → ℝ) :=
  Quotient.lift (affineLatticeMeasureRaw d v N) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ affineCongruenceSubgroup d v N :=
      (QuotientGroup.leftRel_apply).mp hrel
    have hinv : g₂⁻¹ * g₁ ∈ affineCongruenceSubgroup d v N := by
      have := (affineCongruenceSubgroup d v N).inv_mem hmem
      simpa [mul_inv_rev] using this
    calc
      affineLatticeMeasureRaw d v N g₁ = affineLatticeMeasureRaw d v N (g₂ * (g₂⁻¹ * g₁)) := by
        simp
      _ = affineLatticeMeasureRaw d v N g₂ := affineLatticeMeasureRaw_mul_right g₂ hinv

/-- Evaluation of `Dynamics.affineLatticeMeasure` on a coset `QuotientGroup.mk g` and a set `A`. -/
theorem affineLatticeMeasure_mk_apply (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) (A : Set (Fin d → ℝ)) :
    affineLatticeMeasure d v N (QuotientGroup.mk g) A =
      shiftedLatticeCount (fun i ↦ (v i : ℝ) / (N : ℝ)) (A \ {0}) g :=
  affineLatticeMeasureRaw_apply d v N g A

/-- Evaluation of `Dynamics.affineLatticeMeasure` on a set `A` not containing the origin. -/
theorem affineLatticeMeasure_mk_apply_of_notMem (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) {A : Set (Fin d → ℝ)} (h0 : (0 : Fin d → ℝ) ∉ A) :
    affineLatticeMeasure d v N (QuotientGroup.mk g) A =
      shiftedLatticeCount (fun i ↦ (v i : ℝ) / (N : ℝ)) A g := by
  rw [affineLatticeMeasure_mk_apply, Set.sdiff_singleton_eq_self h0]

/-- For every Borel set $A \subseteq \mathbb{R}^d$, the counting function
$x \mapsto \Lambda_x(A)$ is measurable on $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$. -/
theorem measurable_affineLatticeMeasure_apply (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measurable fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
      affineLatticeMeasure d v N x A := by
  intro s hs
  change MeasurableSet (QuotientGroup.mk ⁻¹'
    ((fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦ affineLatticeMeasure d v N x A) ⁻¹' s))
  have heq : QuotientGroup.mk ⁻¹'
      ((fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
        affineLatticeMeasure d v N x A) ⁻¹' s) =
      (fun g : SL(d, ℝ) ↦ shiftedLatticeCount (affineShift v N) (A \ {0}) g) ⁻¹' s := by
    ext g
    simp only [Set.mem_preimage, affineLatticeMeasure_mk_apply]
    rfl
  rw [heq]
  exact measurable_shiftedLatticeCount _ (hA.diff (measurableSet_singleton 0)) hs

private lemma measurable_affineLatticeMeasure (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    Measurable (affineLatticeMeasure d v N) :=
  Measure.measurable_of_measurable_coe _ fun _ hA ↦
    measurable_affineLatticeMeasure_apply d v N hA

/-- Left $\mathrm{SL}(d, \mathbb{R})$-equivariance of `Dynamics.affineLatticeMeasure`. -/
theorem affineLatticeMeasure_smul (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (h : SL(d, ℝ)) (x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) :
    affineLatticeMeasure d v N (h • x) =
      Measure.map (fun w : Fin d → ℝ ↦ h.val.mulVec w) (affineLatticeMeasure d v N x) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    have hcont : Continuous (fun w : Fin d → ℝ ↦ h.val.mulVec w) := continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    ext A hA
    rw [Measure.map_apply hcont.measurable hA]
    change affineLatticeMeasure d v N (QuotientGroup.mk (h * g)) A =
      affineLatticeMeasure d v N (QuotientGroup.mk g) ((fun w ↦ h.val.mulVec w) ⁻¹' A)
    rw [affineLatticeMeasure_mk_apply, affineLatticeMeasure_mk_apply,
      shiftedLatticeCount_def, shiftedLatticeCount_def]
    refine tsum_congr fun z ↦ ?_
    set u : Fin d → ℝ := fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)
    have hmul : (h * g).val.mulVec u = h.val.mulVec (g.val.mulVec u) := by
      change (h.val * g.val).mulVec u = _; rw [Matrix.mulVec_mulVec]
    change (A \ {0}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) ((h * g).val.mulVec u) = _
    rw [hmul]
    have hzero_iff : h.val.mulVec (g.val.mulVec u) = 0 ↔ g.val.mulVec u = 0 :=
      ⟨fun h0 ↦ by have h1 := congrArg (h⁻¹.val.mulVec ·) h0; rwa [sl_inv_mulVec_cancel,
        Matrix.mulVec_zero] at h1, fun h0 ↦ by rw [h0, Matrix.mulVec_zero]⟩
    by_cases hmem : h.val.mulVec (g.val.mulVec u) ∈ A \ {0}
    · have hmem' : g.val.mulVec u ∈ (fun w ↦ h.val.mulVec w) ⁻¹' A \ {0} :=
        ⟨hmem.1, fun h0 ↦ hmem.2 (hzero_iff.mpr h0)⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      rfl
    · have hmem' : g.val.mulVec u ∉ (fun w ↦ h.val.mulVec w) ⁻¹' A \ {0} := fun h1 ↦
        hmem ⟨h1.1, fun h0 ↦ h1.2 (hzero_iff.mp h0)⟩
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-- The affine Siegel transform $\widehat{f}(x) = \int_{\mathbb{R}^d} f \, d\Lambda_x$ on
$\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$. -/
noncomputable def affineSiegelTransform {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    (f : (Fin d → ℝ) → ℂ) (x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) : ℂ :=
  ∫ w, f w ∂(affineLatticeMeasure d v N x)

/-- Definitional unfolding of `Dynamics.affineSiegelTransform`. -/
theorem affineSiegelTransform_def {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    (f : (Fin d → ℝ) → ℂ) (x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) :
    affineSiegelTransform (v := v) (N := N) f x =
      ∫ w, f w ∂(affineLatticeMeasure d v N x) := by
  rw [affineSiegelTransform]

/-- Evaluation of the affine Siegel transform on a coset `QuotientGroup.mk g` as a sum over
nonzero affine lattice points, for any bounded function with bounded support. -/
theorem affineSiegelTransform_mk {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    {f : (Fin d → ℝ) → ℂ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C)
    (hf_supp : Bornology.IsBounded (Function.support f)) (g : SL(d, ℝ)) :
    affineSiegelTransform (v := v) (N := N) f (QuotientGroup.mk g) =
      ∑' z : Fin d → ℤ,
        if (fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) = 0 then 0
        else f (g.val.mulVec fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  obtain ⟨R, hR⟩ := hf_supp.subset_ball (0 : Fin d → ℝ)
  let R' : ℝ := max R 1
  have hR'_ge1 : 1 ≤ R' := le_max_right R 1
  have hsupp_sub : Function.support f ⊆ Metric.ball (0 : Fin d → ℝ) R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let μs : (Fin d → ℤ) → Measure (Fin d → ℝ) := fun z ↦
    if (fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) = 0 then 0
    else Measure.dirac (g.val.mulVec fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ))
  have hmeas_sum : affineLatticeMeasure d v N (QuotientGroup.mk g) = Measure.sum μs := rfl
  have hint : Integrable f (Measure.sum μs) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc
      ∫⁻ w, ‖f w‖ₑ ∂Measure.sum μs
          ≤ ∫⁻ w, (Metric.ball (0 : Fin d → ℝ) R').indicator
              (fun _ ↦ ENNReal.ofReal (max C 0)) w ∂Measure.sum μs := by
            refine lintegral_mono fun w ↦ ?_
            by_cases hw : w ∈ Function.support f
            · rw [Set.indicator_of_mem (hsupp_sub hw), ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal ((hC w).trans (le_max_left C 0))
            · have hf0 : f w = 0 := Function.notMem_support.mp hw
              simp [hf0]
      _ = ENNReal.ofReal (max C 0) * Measure.sum μs (Metric.ball (0 : Fin d → ℝ) R') := by
            rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ ≤ ENNReal.ofReal (max C 0) *
            shiftedLatticeCount (affineShift v N) (Metric.ball (0 : Fin d → ℝ) R') g := by
            gcongr
            change affineLatticeMeasure d v N (QuotientGroup.mk g) (Metric.ball 0 R') ≤ _
            rw [affineLatticeMeasure_mk_apply]
            exact shiftedLatticeCount_mono_set _ Set.sdiff_subset g
      _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (R' ^ d * siegelEnvelope g) := by
            gcongr
            exact shiftedLatticeCount_ball_le_siegelEnvelope g _ hR'_ge1
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [affineSiegelTransform_def, hmeas_sum, integral_sum_measure hint]
  refine tsum_congr fun z ↦ ?_
  dsimp only [μs]
  split_ifs with hz
  · simp
  · exact integral_dirac f _

/-- On the indicator function of a bounded Borel set $A \subseteq \mathbb{R}^d$, the affine Siegel
transform equals the affine lattice-point count $\Lambda_x(A)$ (counting points in
$A \setminus \{0\}$). -/
theorem affineSiegelTransform_indicator_eq {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    {A : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hA_bdd : Bornology.IsBounded A)
    (x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) :
    affineSiegelTransform (v := v) (N := N) (A.indicator (1 : (Fin d → ℝ) → ℂ)) x =
      ((affineLatticeMeasure d v N x A).toReal : ℂ) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨R, hR⟩ := hA_bdd.subset_ball (0 : Fin d → ℝ)
    let R' : ℝ := max R 1
    have hfin : affineLatticeMeasure d v N (QuotientGroup.mk g) A < ⊤ := by
      rw [affineLatticeMeasure_mk_apply]
      calc
        shiftedLatticeCount (fun i ↦ (v i : ℝ) / (N : ℝ)) (A \ {0}) g
            ≤ shiftedLatticeCount (fun i ↦ (v i : ℝ) / (N : ℝ)) (Metric.ball 0 R') g :=
              shiftedLatticeCount_mono_set _
                (Set.sdiff_subset.trans (hR.trans (Metric.ball_subset_ball (le_max_left R 1)))) g
        _ ≤ ENNReal.ofReal (R' ^ d * siegelEnvelope g) :=
              shiftedLatticeCount_ball_le_siegelEnvelope g _ (le_max_right R 1)
        _ < ⊤ := ENNReal.ofReal_lt_top
    rw [affineSiegelTransform_def, integral_indicator hA_meas]
    simp [Measure.real]

end AffineLatticeAndSiegel

/-! ### 3. `L^p` Ball Moments and Marklof–Strömbergsson First Moment Formula -/

section FirstMoment

private lemma volume_ball_pi_eq {d : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : Fin d → ℝ) R) = ENNReal.ofReal ((2 * R) ^ d) := by
  have hball : Metric.ball (0 : Fin d → ℝ) R = Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-R) R) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_univ_pi, Set.mem_Ioo,
      pi_norm_lt_iff hR, Real.norm_eq_abs, abs_lt]
  rw [hball, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

private lemma shiftedLatticeCount_mul_slInt {d : ℕ} (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) (γ₀ : SL(d, ℤ)) (A : Set (Fin d → ℝ)) :
    shiftedLatticeCount (fun i ↦ (v i : ℝ) / (N : ℝ)) A
        (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀) =
      shiftedLatticeCount (affineShift (γ₀.val.mulVec v) N) A g := by
  let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
    { toFun := fun z ↦ γ₀.val.mulVec z
      invFun := fun z ↦ γ₀⁻¹.val.mulVec z
      left_inv := fun z ↦ slInt_inv_mulVec_cancel γ₀ z
      right_inv := fun z ↦ slInt_mulVec_inv_cancel γ₀ z }
  have hmul_cast : ∀ w : Fin d → ℤ,
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec (fun i ↦ (w i : ℝ)) =
        fun i ↦ ((γ₀.val.mulVec w i : ℤ) : ℝ) := fun w ↦ by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [shiftedLatticeCount_def, shiftedLatticeCount_def,
    ← e.tsum_eq (f := fun z : Fin d → ℤ ↦
      A.indicator (1 : (Fin d → ℝ) → ℝ≥0∞)
        (g.val.mulVec fun i ↦ (z i : ℝ) + affineShift (γ₀.val.mulVec v) N i))]
  refine tsum_congr fun z ↦ ?_
  have hvec : (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec
      (fun i ↦ (z i : ℝ) + (v i : ℝ) / (N : ℝ)) =
      g.val.mulVec (fun i ↦ ((e z i : ℤ) : ℝ) + affineShift (γ₀.val.mulVec v) N i) := by
    change (g.val * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec]
    congr 1
    have h1 : (fun j ↦ (z j : ℝ) + (v j : ℝ) / (N : ℝ)) =
        (fun j ↦ (z j : ℝ)) + (N : ℝ)⁻¹ • (fun j ↦ (v j : ℝ)) := by
      ext j; simp [div_eq_inv_mul]
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hmul_cast z, hmul_cast v]
    ext i
    simp [e, affineShift, div_eq_inv_mul]
  rw [hvec]

/-- For every $1 \le p < d$, $N \ne 0$, and $R \ge 1$, the $p$-th moment of the affine lattice
ball-counting function $\Lambda_x(B(0, R))$ over $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$ is
finite. -/
theorem lintegral_affineLatticeMeasure_ball_pow_lt_top {d p : ℕ} (hp : 1 ≤ p) (hpd : p < d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x, (affineLatticeMeasure d v N x (Metric.ball 0 R)) ^ p
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) < ⊤ := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  have hd : 1 ≤ d := by omega
  have _ := isHaarMeasure_affineHaarSL d
  let _ : Fintype (Γ₀ ⧸ Γ.subgroupOf Γ₀) := affineCosetFintype v hN
  have hmeas : Measurable fun x : SL(d, ℝ) ⧸ Γ ↦
      (affineLatticeMeasure d v N x (Metric.ball 0 R)) ^ p :=
    (measurable_affineLatticeMeasure_apply d v N measurableSet_ball).pow_const p
  rw [lintegral_affineQuotientMeasure_eq_sum hd v hN hmeas]
  have hpref_lt : ((Nat.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞) *
      affineHaarSL d (slIntFundamentalDomain hd))⁻¹ < ⊤ := by
    rw [ENNReal.inv_lt_top, pos_iff_ne_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (measure_slIntFundamentalDomain_ne_zero hd (affineHaarSL d))
  refine ENNReal.mul_lt_top hpref_lt ?_
  rw [tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun q _ ↦ ?_
  set gq : SL(d, ℝ) := ((q.out : Γ₀) : SL(d, ℝ))
  have hmem : gq ∈ specialLinearIntSubgroup d := (q.out : Γ₀).property
  rw [specialLinearIntSubgroup_def] at hmem
  obtain ⟨γ₀, hγ₀⟩ := hmem
  have hbound : ∀ g : SL(d, ℝ),
      (affineLatticeMeasure d v N (QuotientGroup.mk (g * gq)) (Metric.ball 0 R)) ^ p ≤
      ENNReal.ofReal ((R ^ d) ^ p) * ENNReal.ofReal ((siegelEnvelope g) ^ p) := fun g ↦ by
    rw [affineLatticeMeasure_mk_apply, ← hγ₀, shiftedLatticeCount_mul_slInt]
    have h1 := (shiftedLatticeCount_mono_set (affineShift (γ₀.val.mulVec v) N)
        (Set.sdiff_subset (t := {0})) g).trans
      (shiftedLatticeCount_ball_le_siegelEnvelope g (affineShift (γ₀.val.mulVec v) N) hR)
    have hpow : (shiftedLatticeCount (affineShift (γ₀.val.mulVec v) N)
        (Metric.ball 0 R \ {0}) g) ^ p ≤
        (ENNReal.ofReal (R ^ d * siegelEnvelope g)) ^ p := pow_le_pow_left h1 p
    refine hpow.trans_eq ?_
    rw [← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (by linarith) _) (siegelEnvelope_pos g).le),
      mul_pow, ENNReal.ofReal_mul (pow_nonneg (pow_nonneg (by linarith) _) _)]
  calc
    ∫⁻ g in slIntFundamentalDomain hd,
        (affineLatticeMeasure d v N (QuotientGroup.mk (g * gq))
          (Metric.ball 0 R)) ^ p ∂(affineHaarSL d)
        ≤ ∫⁻ g in slIntFundamentalDomain hd,
            ENNReal.ofReal ((R ^ d) ^ p) * ENNReal.ofReal ((siegelEnvelope g) ^ p)
              ∂(affineHaarSL d) := lintegral_mono hbound
    _ = ENNReal.ofReal ((R ^ d) ^ p) *
          ∫⁻ g in slIntFundamentalDomain hd, ENNReal.ofReal ((siegelEnvelope g) ^ p)
            ∂(affineHaarSL d) :=
          lintegral_const_mul _
            (ENNReal.measurable_ofReal.comp ((measurable_siegelEnvelope d).pow_const p))
    _ ≤ ENNReal.ofReal ((R ^ d) ^ p) *
          ∫⁻ g in standardSiegelSet d, ENNReal.ofReal ((siegelEnvelope g) ^ p)
            ∂(affineHaarSL d) := by
          gcongr
          exact slIntFundamentalDomain_subset hd
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_siegelEnvelope_pow_lt_top hp hpd (affineHaarSL d))

/-- **Asymptotic $L^p$ ball-moment volume law**: for every $1 \le p < d$ and $N \ne 0$, the
normalized $p$-th moment of the affine lattice count in $B(0, R)$ converges to $1$ as
$R \to \infty$. -/
theorem tendsto_lintegral_affineLatticeMeasure_ball_pow_div {d p : ℕ}
    (hp : 1 ≤ p) (hpd : p < d) (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    Tendsto (fun R : ℝ ↦
        (∫⁻ x, (affineLatticeMeasure d v N x (Metric.ball 0 R)) ^ p
            ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N)).toReal /
          ((volume (Metric.ball (0 : Fin d → ℝ) R)).toReal) ^ p)
      atTop (𝓝 1) := by
  let Γ₀ := specialLinearIntSubgroup d
  let Γ := affineCongruenceSubgroup d v N
  have hd : 1 ≤ d := by omega
  have _ := isHaarMeasure_affineHaarSL d
  let _ : Fintype (Γ₀ ⧸ Γ.subgroupOf Γ₀) := affineCosetFintype v hN
  let μ₀ : Measure SL(d, ℝ) := (affineHaarSL d).restrict (slIntFundamentalDomain hd)
  have hΩ_ne0 : affineHaarSL d (slIntFundamentalDomain hd) ≠ 0 :=
    measure_slIntFundamentalDomain_ne_zero hd (affineHaarSL d)
  have hΩ_ne_top : affineHaarSL d (slIntFundamentalDomain hd) ≠ ⊤ :=
    measure_slIntFundamentalDomain_ne_top hd (affineHaarSL d)
  have hΩ_pos : 0 < (affineHaarSL d (slIntFundamentalDomain hd)).toReal :=
    ENNReal.toReal_pos hΩ_ne0 hΩ_ne_top
  have hcard_pos : (0 : ℝ) < (Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdom_int : Integrable (fun g : SL(d, ℝ) ↦ (siegelEnvelope g) ^ p) μ₀ := by
    refine ⟨((measurable_siegelEnvelope d).pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ g, ‖(siegelEnvelope g) ^ p‖ₑ ∂μ₀ ≤
        ∫⁻ g in standardSiegelSet d, ENNReal.ofReal ((siegelEnvelope g) ^ p) ∂(affineHaarSL d) := by
      have heq : ∀ g : SL(d, ℝ),
          ‖(siegelEnvelope g) ^ p‖ₑ = ENNReal.ofReal ((siegelEnvelope g) ^ p) :=
        fun g ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (siegelEnvelope_pos g).le _)]
      simp_rw [heq]
      exact lintegral_mono_set (slIntFundamentalDomain_subset hd)
    exact hle.trans_lt (lintegral_siegelEnvelope_pow_lt_top hp hpd (affineHaarSL d))
  have hpiece_tendsto : ∀ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
      Tendsto (fun R : ℝ ↦
        (∫⁻ g in slIntFundamentalDomain hd,
            (affineLatticeMeasure d v N (QuotientGroup.mk (g * ((q.out : Γ₀) : SL(d, ℝ))))
              (Metric.ball 0 R)) ^ p ∂(affineHaarSL d)).toReal /
          ((volume (Metric.ball (0 : Fin d → ℝ) R)).toReal) ^ p)
        atTop (𝓝 (affineHaarSL d (slIntFundamentalDomain hd)).toReal) := by
    intro q
    set gq : SL(d, ℝ) := ((q.out : Γ₀) : SL(d, ℝ))
    have hmem : gq ∈ specialLinearIntSubgroup d := (q.out : Γ₀).property
    rw [specialLinearIntSubgroup_def] at hmem
    obtain ⟨γ₀, hγ₀⟩ := hmem
    let uq : Fin d → ℝ := affineShift (γ₀.val.mulVec v) N
    let F : ℝ → SL(d, ℝ) → ℝ := fun R g ↦
      ((shiftedLatticeCount uq (Metric.ball (0 : Fin d → ℝ) R \ {0}) g).toReal /
        (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal) ^ p
    have hF_lim : Tendsto (fun R : ℝ ↦ ∫ g, F R g ∂μ₀) atTop
        (𝓝 (∫ _ : SL(d, ℝ), (1 : ℝ) ∂μ₀)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun g : SL(d, ℝ) ↦ (siegelEnvelope g) ^ p) ?_ ?_ hdom_int ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _
        exact ((((measurable_shiftedLatticeCount uq
          (measurableSet_ball.diff
            (measurableSet_singleton 0))).ennreal_toReal).div_const _).pow_const
          p).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        refine Eventually.of_forall fun g ↦ ?_
        have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
        have hvol : (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal = (2 * R) ^ d := by
          rw [volume_ball_pi_eq hRpos, ENNReal.toReal_ofReal (by positivity)]
        have hcnt_le : (shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g).toReal ≤
            R ^ d * siegelEnvelope g := by
          have h1 := (shiftedLatticeCount_mono_set uq (Set.sdiff_subset (t := {0})) g).trans
            (shiftedLatticeCount_ball_le_siegelEnvelope g uq hR)
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hRpos.le _)
            (siegelEnvelope_pos g).le)] at h2
        have hratio_le : (shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g).toReal /
            (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal ≤ siegelEnvelope g := by
          rw [hvol, div_le_iff₀ (by positivity), mul_comm (siegelEnvelope g)]
          calc
            (shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g).toReal
                ≤ R ^ d * siegelEnvelope g := hcnt_le
            _ ≤ (2 * R) ^ d * siegelEnvelope g := by
                have hpow : R ^ d ≤ (2 * R) ^ d := pow_le_pow_left₀ hRpos.le (by linarith) d
                exact mul_le_mul_of_nonneg_right hpow (siegelEnvelope_pos g).le
        have hF_nn : 0 ≤ F R g :=
          pow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
        rw [Real.norm_of_nonneg hF_nn]
        exact pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hratio_le p
      · refine Eventually.of_forall fun g ↦ ?_
        simpa using (tendsto_shiftedLatticeCount_ball_div_volume hd g uq).pow p
    have hint1 : ∫ _ : SL(d, ℝ), (1 : ℝ) ∂μ₀ =
        (affineHaarSL d (slIntFundamentalDomain hd)).toReal := by
      simp [μ₀, Measure.real]
    rw [hint1] at hF_lim
    refine hF_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hvol_eq : volume (Metric.ball (0 : Fin d → ℝ) R) = ENNReal.ofReal ((2 * R) ^ d) :=
      volume_ball_pi_eq hRpos
    have hvol_pos : 0 < (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal := by
      rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)]; positivity
    have hvol_ne_top : volume (Metric.ball (0 : Fin d → ℝ) R) ≠ ⊤ := by
      rw [hvol_eq]; exact ENNReal.ofReal_ne_top
    have hF_int : Integrable (F R) μ₀ := by
      refine hdom_int.mono' ((((measurable_shiftedLatticeCount uq
        (measurableSet_ball.diff
          (measurableSet_singleton 0))).ennreal_toReal).div_const _).pow_const
        p).aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
      have hcnt_le : (shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g).toReal ≤
          R ^ d * siegelEnvelope g := by
        have h1 := (shiftedLatticeCount_mono_set uq (Set.sdiff_subset (t := {0})) g).trans
          (shiftedLatticeCount_ball_le_siegelEnvelope g uq hR)
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hRpos.le _)
          (siegelEnvelope_pos g).le)] at h2
      have hvol_r : (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal = (2 * R) ^ d := by
        rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)]
      have hratio_le : (shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g).toReal /
          (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal ≤ siegelEnvelope g := by
        rw [hvol_r, div_le_iff₀ (by positivity), mul_comm (siegelEnvelope g)]
        have hpow : R ^ d ≤ (2 * R) ^ d := pow_le_pow_left₀ hRpos.le (by linarith) d
        exact hcnt_le.trans (mul_le_mul_of_nonneg_right hpow (siegelEnvelope_pos g).le)
      have hnn : 0 ≤ F R g :=
        pow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) p
      rw [Real.norm_of_nonneg hnn]
      exact pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hratio_le p
    have hF_nn : 0 ≤ᵐ[μ₀] F R :=
      Eventually.of_forall fun _ ↦
        pow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _
    have hofReal := ofReal_integral_eq_lintegral_ofReal hF_int hF_nn
    have hlhs_eq : ∫⁻ g, ENNReal.ofReal (F R g) ∂μ₀ =
        (∫⁻ g in slIntFundamentalDomain hd,
          (affineLatticeMeasure d v N (QuotientGroup.mk (g * gq))
            (Metric.ball 0 R)) ^ p ∂(affineHaarSL d)) /
          (volume (Metric.ball (0 : Fin d → ℝ) R)) ^ p := by
      have hmeas_g : Measurable fun g : SL(d, ℝ) ↦
          (affineLatticeMeasure d v N (QuotientGroup.mk (g * gq)) (Metric.ball 0 R)) ^ p :=
        ((measurable_affineLatticeMeasure_apply d v N measurableSet_ball).comp
          ((measurable_quotientGroup_mk v N).comp (continuous_mul_const gq).measurable)).pow_const p
      rw [ENNReal.div_eq_inv_mul]
      change ∫⁻ g, ENNReal.ofReal (F R g) ∂μ₀ =
        ((volume (Metric.ball (0 : Fin d → ℝ) R)) ^ p)⁻¹ *
          ∫⁻ g, (affineLatticeMeasure d v N (QuotientGroup.mk (g * gq)) (Metric.ball 0 R)) ^ p ∂μ₀
      rw [← lintegral_const_mul _ hmeas_g]
      refine lintegral_congr fun g ↦ ?_
      rw [affineLatticeMeasure_mk_apply, ← hγ₀, shiftedLatticeCount_mul_slInt]
      have hcnt_ne_top : shiftedLatticeCount uq (Metric.ball 0 R \ {0}) g ≠ ⊤ :=
        ((shiftedLatticeCount_mono_set uq (Set.sdiff_subset (t := {0})) g).trans
          (shiftedLatticeCount_ball_le_siegelEnvelope g uq hR)).trans_lt ENNReal.ofReal_lt_top |>.ne
      dsimp only [F, uq]
      rw [div_pow, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hvol_pos.le p)),
        ENNReal.ofReal_inv_of_pos (pow_pos hvol_pos p),
        ENNReal.ofReal_pow hvol_pos.le, ENNReal.ofReal_toReal hvol_ne_top,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcnt_ne_top]
    rw [hlhs_eq] at hofReal
    have hint_nn : 0 ≤ ∫ g, F R g ∂μ₀ := integral_nonneg_of_ae hF_nn
    have htoReal := congrArg ENNReal.toReal hofReal
    rw [ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_div, ENNReal.toReal_pow] at htoReal
    exact htoReal
  have hsum_tendsto : Tendsto (fun R : ℝ ↦
      ((Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ) *
        (affineHaarSL d (slIntFundamentalDomain hd)).toReal)⁻¹ *
      ∑ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
        (∫⁻ g in slIntFundamentalDomain hd,
            (affineLatticeMeasure d v N (QuotientGroup.mk (g * ((q.out : Γ₀) : SL(d, ℝ))))
              (Metric.ball 0 R)) ^ p ∂(affineHaarSL d)).toReal /
          ((volume (Metric.ball (0 : Fin d → ℝ) R)).toReal) ^ p)
      atTop (𝓝 1) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Γ₀ ⧸ Γ.subgroupOf Γ₀))
      fun q _ ↦ hpiece_tendsto q
    have h2 := h1.const_mul
      (((Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ) *
        (affineHaarSL d (slIntFundamentalDomain hd)).toReal)⁻¹)
    have hlim_eq : ((Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ) *
        (affineHaarSL d (slIntFundamentalDomain hd)).toReal)⁻¹ *
      ∑ _q : Γ₀ ⧸ Γ.subgroupOf Γ₀, (affineHaarSL d (slIntFundamentalDomain hd)).toReal = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact inv_mul_cancel₀ (mul_pos hcard_pos hΩ_pos).ne'
    rwa [hlim_eq] at h2
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hmeas : Measurable fun x : SL(d, ℝ) ⧸ Γ ↦
      (affineLatticeMeasure d v N x (Metric.ball 0 R)) ^ p :=
    (measurable_affineLatticeMeasure_apply d v N measurableSet_ball).pow_const p
  rw [lintegral_affineQuotientMeasure_eq_sum hd v hN hmeas, tsum_fintype,
    Nat.card_eq_fintype_card]
  have hpiece_ne_top : ∀ q : Γ₀ ⧸ Γ.subgroupOf Γ₀,
      ∫⁻ g in slIntFundamentalDomain hd,
        (affineLatticeMeasure d v N (QuotientGroup.mk (g * ((q.out : Γ₀) : SL(d, ℝ))))
          (Metric.ball 0 R)) ^ p ∂(affineHaarSL d) ≠ ⊤ := by
    intro q
    have hlt := lintegral_affineLatticeMeasure_ball_pow_lt_top hp hpd v hN hR
    rw [lintegral_affineQuotientMeasure_eq_sum hd v hN hmeas, tsum_fintype,
      Nat.card_eq_fintype_card] at hlt
    have hpref_ne0 : ((Fintype.card (Γ₀ ⧸ Γ.subgroupOf Γ₀) : ℝ≥0∞) *
        affineHaarSL d (slIntFundamentalDomain hd))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hΩ_ne_top)
    have hsum_lt : ∑ q' : Γ₀ ⧸ Γ.subgroupOf Γ₀,
        ∫⁻ g in slIntFundamentalDomain hd,
          (affineLatticeMeasure d v N (QuotientGroup.mk (g * ((q'.out : Γ₀) : SL(d, ℝ))))
            (Metric.ball 0 R)) ^ p ∂(affineHaarSL d) < ⊤ := by
      by_contra hge
      rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.mul_top hpref_ne0] at hlt
      exact lt_irrefl ⊤ hlt
    exact (ENNReal.sum_lt_top.mp hsum_lt q (Finset.mem_univ q)).ne
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun q _ ↦ hpiece_ne_top q, mul_div_assoc, Finset.sum_div]

private lemma bind_affineQuotientMeasure_affineLatticeMeasure {d : ℕ} (hd : 2 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) :
    (affineQuotientMeasure (by omega : 1 ≤ d) v N).bind (affineLatticeMeasure d v N) =
      (volume : Measure (Fin d → ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  let μ := affineQuotientMeasure hd1 v N
  let K := affineLatticeMeasure d v N
  have hK : Measurable K := measurable_affineLatticeMeasure d v N
  have _ : SMulInvariantMeasure SL(d, ℝ) (SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) μ :=
    smulInvariantMeasure_affineQuotientMeasure hd1 v hN
  let ν : Measure (Fin d → ℝ) := μ.bind K
  have hzero : ν ({0} : Set (Fin d → ℝ)) = 0 := by
    rw [Measure.bind_apply (measurableSet_singleton 0) hK.aemeasurable]
    refine (lintegral_eq_zero_iff (measurable_affineLatticeMeasure_apply d v N
      (measurableSet_singleton 0))).mpr (Eventually.of_forall fun x ↦ ?_)
    induction x using QuotientGroup.induction_on with
    | H g =>
      change affineLatticeMeasure d v N (QuotientGroup.mk g) {0} = 0
      rw [affineLatticeMeasure_mk_apply]
      simp [shiftedLatticeCount_def]
  have hfin : ∀ R : ℝ, 0 < R → ν (Metric.closedBall 0 R) < ⊤ := fun R _ ↦ by
    let R' : ℝ := max R 1 + 1
    have hsub : Metric.closedBall (0 : Fin d → ℝ) R ⊆ Metric.ball 0 R' :=
      Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 1])
    refine (measure_mono hsub).trans_lt ?_
    rw [Measure.bind_apply measurableSet_ball hK.aemeasurable]
    simpa only [pow_one] using
      lintegral_affineLatticeMeasure_ball_pow_lt_top (p := 1) le_rfl (by omega) v hN
        (show 1 ≤ R' by dsimp [R']; linarith [le_max_right R 1])
  have hinv : ∀ g : SL(d, ℝ), Measure.map (fun x : Fin d → ℝ ↦ g.val.mulVec x) ν = ν := fun g ↦ by
    have hcont : Continuous (fun w : Fin d → ℝ ↦ g.val.mulVec w) := continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    ext A hA
    rw [Measure.map_apply hcont.measurable hA,
      Measure.bind_apply (hcont.measurable hA) hK.aemeasurable,
      Measure.bind_apply hA hK.aemeasurable]
    have hstep : ∀ x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N,
        K x ((fun w ↦ g.val.mulVec w) ⁻¹' A) = K (g • x) A := fun x ↦ by
      dsimp only [K]
      rw [affineLatticeMeasure_smul, Measure.map_apply hcont.measurable hA]
    simp_rw [hstep]
    exact (measurePreserving_smul g μ).lintegral_comp_emb
      (MeasurableEquiv.smul g).measurableEmbedding (fun x ↦ K x A)
  obtain ⟨c, hc⟩ := slInvariant_measure_eq_smul_volume_punctured hd ν hzero hfin hinv
  have hlim_c : Tendsto (fun R : ℝ ↦
      (∫⁻ x, (affineLatticeMeasure d v N x (Metric.ball 0 R)) ^ 1 ∂μ).toReal /
        ((volume (Metric.ball (0 : Fin d → ℝ) R)).toReal) ^ 1)
      atTop (𝓝 (c : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hvol_eq : volume (Metric.ball (0 : Fin d → ℝ) R) = ENNReal.ofReal ((2 * R) ^ d) :=
      volume_ball_pi_eq hRpos
    have hvol_pos : 0 < (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal := by
      rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)]; positivity
    simp only [pow_one]
    have hbind : ∫⁻ x, K x (Metric.ball 0 R) ∂μ = ν (Metric.ball 0 R) :=
      (Measure.bind_apply measurableSet_ball hK.aemeasurable).symm
    rw [hbind, hc, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      mul_div_cancel_right₀ _ hvol_pos.ne']
  have hlim_1 := tendsto_lintegral_affineLatticeMeasure_ball_pow_div (p := 1) le_rfl (by omega) v hN
  have hc_real : (c : ℝ) = 1 := tendsto_nhds_unique hlim_c hlim_1
  have hc_one : c = 1 := by exact_mod_cast hc_real
  change ν = volume
  rw [hc, hc_one]
  simp

/-- **Marklof–Strömbergsson first moment formula (measure form)**: for $d \ge 2$, $N \ne 0$, and
every Borel set $A \subseteq \mathbb{R}^d$, the expected number of nonzero affine lattice points in
$A$ with respect to `Dynamics.affineQuotientMeasure` equals the Lebesgue volume of $A$. -/
theorem lintegral_affineLatticeMeasure_eq_volume {d : ℕ} (hd : 2 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ x, affineLatticeMeasure d v N x A ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) =
      volume A := by
  have hbind := bind_affineQuotientMeasure_affineLatticeMeasure hd v hN
  have hK : Measurable (affineLatticeMeasure d v N) := measurable_affineLatticeMeasure d v N
  rw [← Measure.bind_apply hA hK.aemeasurable, hbind]

/-- **Marklof–Strömbergsson first moment formula (Siegel transform form)**: for $d \ge 2$,
$N \ne 0$, and every Lebesgue-integrable $f : \mathbb{R}^d \to \mathbb{C}$, the integral of the
affine Siegel transform `Dynamics.affineSiegelTransform f` over $\mathrm{SL}(d, \mathbb{R}) /
\Gamma_{N, v}$ equals $\int_{\mathbb{R}^d} f$. -/
theorem integral_affineSiegelTransform_eq {d : ℕ} (hd : 2 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    {f : (Fin d → ℝ) → ℂ} (hf : Integrable f (volume : Measure (Fin d → ℝ))) :
    ∫ x, affineSiegelTransform (v := v) (N := N) f x
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) =
      ∫ w, f w := by
  have hbind := bind_affineQuotientMeasure_affineLatticeMeasure hd v hN
  have hK : Measurable (affineLatticeMeasure d v N) := measurable_affineLatticeMeasure d v N
  have hf_bind : Integrable f ((affineQuotientMeasure (by omega : 1 ≤ d) v N).bind
      (affineLatticeMeasure d v N)) := by rwa [hbind]
  simpa [affineSiegelTransform_def, hbind] using
    (Measure.integral_bind hK.aemeasurable hf_bind).symm

end FirstMoment

end Dynamics
