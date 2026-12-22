/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Homogeneous.AffineSiegelTransform

/-!
# Ghosh–Kelmer–Yu Variance Bound for Affine Lattice Counting

This module establishes the linear variance bound of Ghosh–Kelmer–Yu for affine lattice counting
on the congruence quotient $\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}$ ($d \ge 3$, $N \ne 0$):
for every bounded Borel set $A \subseteq \mathbb{R}^d$ (where $\Lambda_x$ counts affine lattice
points in $\mathbb{R}^d \setminus \{0\}$, i.e., in $A \setminus \{0\}$),
$$\int_{\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}}
  \bigl(\Lambda_x(A) - |A|\bigr)^2 \, d\mu_{N, v}(x) \le 8 N^d |A|.$$

The proof decomposes the two-point lattice-counting measure on $\mathbb{R}^d \times \mathbb{R}^d$
into:

1. **Linearly independent pairs**: identified as a scalar multiple $c \cdot (\mathrm{vol} \times
   \mathrm{vol})$ via `Dynamics.slInvariant_measure_eq_smul_volume_indepPairs`, with $c \le 1$
   deduced from the $L^2$ ball-moment volume limit
   `Dynamics.tendsto_lintegral_affineLatticeMeasure_ball_pow_div`.
2. **Linearly dependent pairs**: parameterized by primitive integer generators and rational
   multiples, bounded via `Dynamics.lintegral_rightInvariant_affineQuotient_eq`, the $N = 1$
   first moment `Dynamics.lintegral_affineLatticeMeasure_eq_volume`, and the elementary series
   estimate $\sum_{a, m \ge 1} \max(a, m)^{-d} \le 4$ for $d \ge 3$.

All results are proved under standard Lean axioms.

## Main results

* `Dynamics.affineLatticeCount_variance_lintegral_le`: $\mathbb{R}_{\ge 0}^\infty$ Lebesgue
  integral form of the Ghosh–Kelmer–Yu linear variance bound for $d \ge 3$ and $N \ne 0$.
* `Dynamics.affineLatticeCount_variance_le`: Bochner integral form of the Ghosh–Kelmer–Yu linear
  variance bound for $d \ge 3$ and $N \ne 0$.

## References

* Anish Ghosh, Dubi Kelmer, and Shucheng Yu, *Effective Density for Inhomogeneous Quadratic Forms
  I: Generic Forms and Fixed Shifts*, Int. Math. Res. Not. IMRN 2022, no. 6, 4682–4719,
  `doi:10.1093/imrn/rnaa206`.
* C. A. Rogers, *Mean values over the space of lattices*, Acta Math. 94 (1955), 249–287,
  `doi:10.1007/bf02392493`.
* Jayadev S. Athreya and G. A. Margulis, *Logarithm laws for unipotent flows, I*, J. Mod. Dyn. 3
  (2009), no. 3, 359–378, `doi:10.3934/jmd.2009.3.359`.
* Mahbub Alam, Anish Ghosh, Shucheng Yu, *Quantitative Diophantine approximation with congruence
  conditions*, arXiv:2011.06360 (2020) (source licensed under CC BY 4.0).

## Tags

homogeneous dynamics, affine lattice, siegel transform, rogers formula, variance bound
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise

namespace Dynamics

section VarianceBound

/-! ### Linear algebra, continuity, and congruence helpers -/

private noncomputable def affineShiftV {d : ℕ} (v : Fin d → ℤ) (N : ℕ) : Fin d → ℝ :=
  fun i ↦ (v i : ℝ) / (N : ℝ)

private lemma sl_inv_mulVec_cancel {R : Type*} [CommRing R] {d : ℕ}
    (g : SL(d, R)) (u : Fin d → R) : g⁻¹.val.mulVec (g.val.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, show g⁻¹.val * g.val = 1 from congrArg Subtype.val (inv_mul_cancel g),
    Matrix.one_mulVec]

private lemma sl_mulVec_inv_cancel {R : Type*} [CommRing R] {d : ℕ}
    (g : SL(d, R)) (u : Fin d → R) : g.val.mulVec (g⁻¹.val.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, show g.val * g⁻¹.val = 1 from congrArg Subtype.val (mul_inv_cancel g),
    Matrix.one_mulVec]

private lemma sl_mulVec_eq_zero_iff {R : Type*} [CommRing R] {d : ℕ}
    (g : SL(d, R)) (u : Fin d → R) : g.val.mulVec u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by
    have h1 := congrArg (g⁻¹.val.mulVec ·) h
    rwa [sl_inv_mulVec_cancel, Matrix.mulVec_zero] at h1,
   fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

private lemma sl_mulVec_ne_zero_iff {R : Type*} [CommRing R] {d : ℕ}
    (g : SL(d, R)) (u : Fin d → R) : g.val.mulVec u ≠ 0 ↔ u ≠ 0 :=
  (sl_mulVec_eq_zero_iff g u).not

private lemma continuous_sl_mulVec {d : ℕ} (g : SL(d, ℝ)) :
    Continuous (fun w : Fin d → ℝ ↦ g.val.mulVec w) :=
  continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_sl_mulVec_prod {d : ℕ} (g : SL(d, ℝ)) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) :=
  ((continuous_sl_mulVec g).comp continuous_fst).prodMk
    ((continuous_sl_mulVec g).comp continuous_snd)

private lemma continuous_sl_mulVec_const {d : ℕ} (u : Fin d → ℝ) :
    Continuous (fun g : SL(d, ℝ) ↦ g.val.mulVec u) :=
  continuous_pi fun i ↦ by
    have hval : Continuous (fun g : SL(d, ℝ) ↦ g.val) := continuous_subtypeVal
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hval)).mul continuous_const

private lemma volume_ball_pi_eqV {d : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : Fin d → ℝ) R) = ENNReal.ofReal ((2 * R) ^ d) := by
  have hball : Metric.ball (0 : Fin d → ℝ) R = Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (-R) R) := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_univ_pi, Set.mem_Ioo,
      pi_norm_lt_iff hR, Real.norm_eq_abs, abs_lt]
  rw [hball, Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

private lemma exists_equiv_mul_affineCongruenceV {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    {γ : SL(d, ℝ)} (hγ : γ ∈ affineCongruenceSubgroup d v N) :
    ∃ e : (Fin d → ℤ) ≃ (Fin d → ℤ),
      ∀ z : Fin d → ℤ,
        γ.val.mulVec (fun i ↦ (z i : ℝ) + affineShiftV v N i) =
          (fun i ↦ ((e z i : ℤ) : ℝ) + affineShiftV v N i) := by
  obtain ⟨γ₀, hcong, rfl⟩ := mem_affineCongruenceSubgroup_iff.mp hγ
  have hmul_cast : ∀ w : Fin d → ℤ,
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec (fun i ↦ (w i : ℝ)) =
        fun i ↦ ((γ₀.val.mulVec w i : ℤ) : ℝ) := fun w ↦ by
    ext i; simp [Matrix.mulVec, dotProduct]
  by_cases hN : N = 0
  · subst hN
    let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
      { toFun := fun z ↦ γ₀.val.mulVec z
        invFun := fun z ↦ γ₀⁻¹.val.mulVec z
        left_inv := sl_inv_mulVec_cancel γ₀
        right_inv := sl_mulVec_inv_cancel γ₀ }
    refine ⟨e, fun z ↦ ?_⟩
    have hshift : affineShiftV v 0 = 0 := by ext i; simp [affineShiftV]
    simpa [hshift, e] using hmul_cast z
  · have hdvd : ∀ i : Fin d, (N : ℤ) ∣ (γ₀.val.mulVec v i - v i) := fun i ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub (v i) (γ₀.val.mulVec v i) N).mp (hcong i).symm
    choose k hk using hdvd
    let e : (Fin d → ℤ) ≃ (Fin d → ℤ) :=
      { toFun := fun z ↦ γ₀.val.mulVec z + k
        invFun := fun z ↦ γ₀⁻¹.val.mulVec (z - k)
        left_inv := fun z ↦ by
          change γ₀⁻¹.val.mulVec (γ₀.val.mulVec z + k - k) = z
          rw [add_sub_cancel_right, sl_inv_mulVec_cancel]
        right_inv := fun z ↦ by
          change γ₀.val.mulVec (γ₀⁻¹.val.mulVec (z - k)) + k = z
          rw [sl_mulVec_inv_cancel, sub_add_cancel] }
    refine ⟨e, fun z ↦ ?_⟩
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i
    have hv_eq : ((γ₀.val.mulVec v i : ℤ) : ℝ) = (v i : ℝ) + (N : ℝ) * (k i : ℝ) := by
      have : γ₀.val.mulVec v i = v i + (N : ℤ) * k i := by linarith [hk i]
      exact_mod_cast this
    have hlin : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).val.mulVec
        (fun j ↦ (z j : ℝ) + affineShiftV v N j) i =
        ((γ₀.val.mulVec z i : ℤ) : ℝ) + ((γ₀.val.mulVec v i : ℤ) : ℝ) / (N : ℝ) := by
      have h1 : (fun j ↦ (z j : ℝ) + affineShiftV v N j) =
          (fun j ↦ (z j : ℝ)) + (N : ℝ)⁻¹ • (fun j ↦ (v j : ℝ)) := by
        ext j; simp [affineShiftV, div_eq_inv_mul]
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hmul_cast z, hmul_cast v, div_eq_inv_mul]
    rw [hlin, hv_eq]
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply, Int.cast_add, affineShiftV]
    field_simp [hN_ne]
    ring

/-! ### Two-point affine lattice counting measure -/

private noncomputable def affinePairMeasureRaw (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  Measure.sum fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
    if (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i) = 0 ∨
       (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i) = 0 then 0
    else Measure.dirac
      (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
       g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i))

private lemma affinePairMeasureRaw_apply (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) (S : Set ((Fin d → ℝ) × (Fin d → ℝ))) :
    affinePairMeasureRaw d v N g S =
      ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        (S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
          (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
          (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
           g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) := by
  rw [affinePairMeasureRaw, Measure.sum_apply_of_countable]
  refine tsum_congr fun ⟨z₁, z₂⟩ ↦ ?_
  set u₁ : Fin d → ℝ := fun i ↦ (z₁ i : ℝ) + affineShiftV v N i
  set u₂ : Fin d → ℝ := fun i ↦ (z₂ i : ℝ) + affineShiftV v N i
  by_cases h0 : u₁ = 0 ∨ u₂ = 0
  · simp only [h0, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
    have hnot : (g.val.mulVec u₁, g.val.mulVec u₂) ∉
        S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) := by
      rintro ⟨-, h1, h2⟩
      rcases h0 with h10 | h20
      · exact h1 ((sl_mulVec_eq_zero_iff g u₁).mpr h10)
      · exact h2 ((sl_mulVec_eq_zero_iff g u₂).mpr h20)
    exact (Set.indicator_of_notMem hnot _).symm
  · push Not at h0
    simp only [h0.1, h0.2, or_self, ↓reduceIte, Measure.dirac_apply]
    have hg1 : g.val.mulVec u₁ ≠ 0 := (sl_mulVec_ne_zero_iff g u₁).mpr h0.1
    have hg2 : g.val.mulVec u₂ ≠ 0 := (sl_mulVec_ne_zero_iff g u₂).mpr h0.2
    by_cases hS : (g.val.mulVec u₁, g.val.mulVec u₂) ∈ S
    · have hS' : (g.val.mulVec u₁, g.val.mulVec u₂) ∈
          S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) := ⟨hS, hg1, hg2⟩
      simp [Set.indicator_of_mem hS, Set.indicator_of_mem hS']
    · have hS' : (g.val.mulVec u₁, g.val.mulVec u₂) ∉
          S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) := fun h ↦ hS h.1
      simp [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS']

private lemma affinePairMeasureRaw_prod (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (g : SL(d, ℝ)) (A B : Set (Fin d → ℝ)) :
    affinePairMeasureRaw d v N g (A ×ˢ B) =
      affineLatticeMeasure d v N (QuotientGroup.mk g) A *
        affineLatticeMeasure d v N (QuotientGroup.mk g) B := by
  rw [affinePairMeasureRaw_apply, affineLatticeMeasure_mk_apply, affineLatticeMeasure_mk_apply,
    shiftedLatticeCount_def, shiftedLatticeCount_def, tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun z₁ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z₂ ↦ ?_
  set x₁ := g.val.mulVec fun i ↦ (z₁ i : ℝ) + affineShiftV v N i
  set x₂ := g.val.mulVec fun i ↦ (z₂ i : ℝ) + affineShiftV v N i
  have hset : (A ×ˢ B) ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) =
      (A \ {0}) ×ˢ (B \ {0}) := by
    ext ⟨y₁, y₂⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto
  change ((A ×ˢ B) ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
      (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞) (x₁, x₂) =
    (A \ {0}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x₁ *
      (B \ {0}).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) x₂
  rw [hset]
  by_cases h1 : x₁ ∈ A \ {0} <;> by_cases h2 : x₂ ∈ B \ {0} <;>
    simp [Set.mem_prod, h1, h2]

private lemma affinePairMeasureRaw_mul_right {d : ℕ} {v : Fin d → ℤ} {N : ℕ}
    (g : SL(d, ℝ)) {γ : SL(d, ℝ)} (hγ : γ ∈ affineCongruenceSubgroup d v N) :
    affinePairMeasureRaw d v N (g * γ) = affinePairMeasureRaw d v N g := by
  obtain ⟨e, he⟩ := exists_equiv_mul_affineCongruenceV hγ
  ext S _
  rw [affinePairMeasureRaw_apply, affinePairMeasureRaw_apply]
  rw [← (e.prodCongr e).tsum_eq (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
    (S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
      (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
      (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
       g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)))]
  refine tsum_congr fun ⟨z₁, z₂⟩ ↦ ?_
  have h1 : (g * γ).val.mulVec (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i) =
      g.val.mulVec (fun i ↦ ((e z₁ i : ℤ) : ℝ) + affineShiftV v N i) := by
    change (g.val * γ.val).mulVec _ = _; rw [← Matrix.mulVec_mulVec, he z₁]
  have h2 : (g * γ).val.mulVec (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i) =
      g.val.mulVec (fun i ↦ ((e z₂ i : ℤ) : ℝ) + affineShiftV v N i) := by
    change (g.val * γ.val).mulVec _ = _; rw [← Matrix.mulVec_mulVec, he z₂]
  simp only [Equiv.prodCongr_apply, Prod.map_apply, h1, h2]

private noncomputable def affinePairMeasure (d : ℕ) (v : Fin d → ℤ) (N : ℕ) :
    SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  Quotient.lift (affinePairMeasureRaw d v N) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ affineCongruenceSubgroup d v N :=
      (QuotientGroup.leftRel_apply).mp hrel
    have hinv : g₂⁻¹ * g₁ ∈ affineCongruenceSubgroup d v N := by
      have := (affineCongruenceSubgroup d v N).inv_mem hmem
      simpa [mul_inv_rev] using this
    calc
      affinePairMeasureRaw d v N g₁ = affinePairMeasureRaw d v N (g₂ * (g₂⁻¹ * g₁)) := by simp
      _ = affinePairMeasureRaw d v N g₂ := affinePairMeasureRaw_mul_right g₂ hinv

private lemma measurable_affinePairMeasure_apply (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    {S : Set ((Fin d → ℝ) × (Fin d → ℝ))} (hS : MeasurableSet S) :
    Measurable fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
      affinePairMeasure d v N x S := by
  intro t ht
  change MeasurableSet (QuotientGroup.mk ⁻¹'
    ((fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦ affinePairMeasure d v N x S) ⁻¹' t))
  have hT : MeasurableSet (S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})) :=
    hS.inter ((isOpen_ne.measurableSet).prod isOpen_ne.measurableSet)
  have hmeas_raw : Measurable fun g : SL(d, ℝ) ↦ affinePairMeasureRaw d v N g S := by
    have heq : (fun g : SL(d, ℝ) ↦ affinePairMeasureRaw d v N g S) =
        fun g : SL(d, ℝ) ↦ ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (S ∩ ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
            (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
            (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
             g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) :=
      funext fun g ↦ affinePairMeasureRaw_apply d v N g S
    rw [heq]
    refine Measurable.tsum fun p ↦ ?_
    have hcont : Continuous fun g : SL(d, ℝ) ↦
        (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
         g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) :=
      (continuous_sl_mulVec_const _).prodMk (continuous_sl_mulVec_const _)
    exact (measurable_const.indicator hT).comp hcont.measurable
  exact hmeas_raw ht

private lemma affinePairMeasure_smul (d : ℕ) (v : Fin d → ℤ) (N : ℕ)
    (h : SL(d, ℝ)) (x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) :
    affinePairMeasure d v N (h • x) =
      Measure.map (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (h.val.mulVec p.1, h.val.mulVec p.2))
        (affinePairMeasure d v N x) := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    have hcont := continuous_sl_mulVec_prod h
    ext S hS
    rw [Measure.map_apply hcont.measurable hS]
    change affinePairMeasureRaw d v N (h * g) S =
      affinePairMeasureRaw d v N g ((fun p ↦ (h.val.mulVec p.1, h.val.mulVec p.2)) ⁻¹' S)
    rw [affinePairMeasureRaw_apply, affinePairMeasureRaw_apply]
    refine tsum_congr fun ⟨z₁, z₂⟩ ↦ ?_
    set x₁ := g.val.mulVec fun i ↦ (z₁ i : ℝ) + affineShiftV v N i
    set x₂ := g.val.mulVec fun i ↦ (z₂ i : ℝ) + affineShiftV v N i
    have hm1 : (h * g).val.mulVec (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i) = h.val.mulVec x₁ := by
      change (h.val * g.val).mulVec _ = _; rw [Matrix.mulVec_mulVec]
    have hm2 : (h * g).val.mulVec (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i) = h.val.mulVec x₂ := by
      change (h.val * g.val).mulVec _ = _; rw [Matrix.mulVec_mulVec]
    change (S ∩ ({w : Fin d → ℝ | w ≠ 0} ×ˢ {w : Fin d → ℝ | w ≠ 0})).indicator
      (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
      ((h * g).val.mulVec (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i),
       (h * g).val.mulVec (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i)) = _
    rw [hm1, hm2]
    by_cases hmem : (h.val.mulVec x₁, h.val.mulVec x₂) ∈
        S ∩ ({w : Fin d → ℝ | w ≠ 0} ×ˢ {w : Fin d → ℝ | w ≠ 0})
    · have hmem' : (x₁, x₂) ∈ ((fun p ↦ (h.val.mulVec p.1, h.val.mulVec p.2)) ⁻¹' S) ∩
          ({w : Fin d → ℝ | w ≠ 0} ×ˢ {w : Fin d → ℝ | w ≠ 0}) :=
        ⟨hmem.1, (sl_mulVec_ne_zero_iff h x₁).mp hmem.2.1,
          (sl_mulVec_ne_zero_iff h x₂).mp hmem.2.2⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      rfl
    · have hmem' : (x₁, x₂) ∉ ((fun p ↦ (h.val.mulVec p.1, h.val.mulVec p.2)) ⁻¹' S) ∩
          ({w : Fin d → ℝ | w ≠ 0} ×ˢ {w : Fin d → ℝ | w ≠ 0}) := fun h1 ↦
        hmem ⟨h1.1, (sl_mulVec_ne_zero_iff h x₁).mpr h1.2.1,
          (sl_mulVec_ne_zero_iff h x₂).mpr h1.2.2⟩
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']

/-! ### Step 1: Linearly independent pairs -/

private lemma linearIndependent_mulVec_iff {d : ℕ} (g : SL(d, ℝ)) (w₁ w₂ : Fin d → ℝ) :
    LinearIndependent ℝ ![g.val.mulVec w₁, g.val.mulVec w₂] ↔ LinearIndependent ℝ ![w₁, w₂] := by
  let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toLinearMap := g.val.mulVecLin
      invFun := g⁻¹.val.mulVec
      left_inv := sl_inv_mulVec_cancel g
      right_inv := sl_mulVec_inv_cancel g }
  have hcomp : ![g.val.mulVec w₁, g.val.mulVec w₂] = (eL : (Fin d → ℝ) → (Fin d →
      ℝ)) ∘ ![w₁, w₂] := by
    ext i j; fin_cases i <;> rfl
  rw [hcomp]
  exact eL.toLinearMap.linearIndependent_iff eL.ker

private lemma lintegral_affinePairMeasure_indep_le {d : ℕ} (hd : 3 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ x, affinePairMeasure d v N x ((A ×ˢ A) ∩ indepPairSet d)
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) ≤
      (volume A) ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  let μ := affineQuotientMeasure hd1 v N
  let K : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
    fun x ↦ (affinePairMeasure d v N x).restrict (indepPairSet d)
  have hK : Measurable K := Measure.measurable_of_measurable_coe K fun S hS ↦ by
    have heq : (fun x ↦ K x S) = fun x ↦ affinePairMeasure d v N x (S ∩ indepPairSet d) :=
      funext fun x ↦ Measure.restrict_apply hS
    rw [heq]
    exact measurable_affinePairMeasure_apply d v N (hS.inter (isOpen_indepPairSet d).measurableSet)
  have : SMulInvariantMeasure SL(d, ℝ) (SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N) μ :=
    smulInvariantMeasure_affineQuotientMeasure hd1 v hN
  let ν : Measure ((Fin d → ℝ) × (Fin d → ℝ)) := μ.bind K
  -- Step 1: Verify ν is supported on `indepPairSet d`, finite on balls, and SL(d, ℝ)-invariant.
  have hsupp : ν (indepPairSet d)ᶜ = 0 := by
    rw [Measure.bind_apply (isOpen_indepPairSet d).isClosed_compl.measurableSet hK.aemeasurable]
    refine (lintegral_eq_zero_iff (Measure.measurable_coe
      (isOpen_indepPairSet d).isClosed_compl.measurableSet |>.comp hK)).mpr
      (Eventually.of_forall fun x ↦ by
        simp [K, Measure.restrict_apply (isOpen_indepPairSet d).isClosed_compl.measurableSet])
  have hball_le : ∀ r : ℝ,
      ν (Metric.ball 0 r ×ˢ Metric.ball 0 r) ≤
        ∫⁻ x, (affineLatticeMeasure d v N x (Metric.ball 0 r)) ^ 2 ∂μ := fun r ↦ by
    rw [Measure.bind_apply (measurableSet_ball.prod measurableSet_ball) hK.aemeasurable]
    refine lintegral_mono fun x ↦ ?_
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [show K (QuotientGroup.mk g) (Metric.ball 0 r ×ˢ Metric.ball 0 r) =
          affinePairMeasureRaw d v N g ((Metric.ball 0 r ×ˢ Metric.ball 0 r) ∩ indepPairSet d)
          from Measure.restrict_apply (measurableSet_ball.prod measurableSet_ball)]
      exact (measure_mono Set.inter_subset_left).trans_eq (by
        rw [affinePairMeasureRaw_prod, sq])
  have hfin : ∀ R : ℝ, 0 < R →
      ν (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) < ⊤ := fun R _ ↦ by
    let R' : ℝ := max R 1 + 1
    have hsub : Metric.closedBall (0 : Fin d → ℝ) R ×ˢ Metric.closedBall (0 : Fin d → ℝ) R ⊆
        Metric.ball 0 R' ×ˢ Metric.ball 0 R' :=
      Set.prod_mono (Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 1]))
        (Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 1]))
    exact ((measure_mono hsub).trans (hball_le R')).trans_lt
      (lintegral_affineLatticeMeasure_ball_pow_lt_top (p := 2) (by omega) (by omega) v hN
        (show 1 ≤ R' by dsimp [R']; linarith [le_max_right R 1]))
  have hinv : ∀ g : SL(d, ℝ),
      Measure.map (fun p : (Fin d → ℝ) × (Fin d →
          ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) ν = ν := by
    intro g
    have hcont := continuous_sl_mulVec_prod g
    have hpre_indep : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) ⁻¹'
        indepPairSet d = indepPairSet d := by
      ext ⟨w₁, w₂⟩
      simp only [Set.mem_preimage, mem_indepPairSet_iff]
      exact linearIndependent_mulVec_iff g w₁ w₂
    ext S hS
    rw [Measure.map_apply hcont.measurable hS,
      Measure.bind_apply (hcont.measurable hS) hK.aemeasurable,
      Measure.bind_apply hS hK.aemeasurable]
    have hstep : ∀ x, K x ((fun p ↦ (g.val.mulVec p.1, g.val.mulVec p.2)) ⁻¹' S) = K (g • x) S := by
      intro x
      dsimp only [K]
      rw [Measure.restrict_apply (hcont.measurable hS), Measure.restrict_apply hS,
        affinePairMeasure_smul, Measure.map_apply hcont.measurable
          (hS.inter (isOpen_indepPairSet d).measurableSet),
        Set.preimage_inter, hpre_indep]
    simp_rw [hstep]
    exact (measurePreserving_smul g μ).lintegral_comp_emb
      (MeasurableEquiv.smul g).measurableEmbedding (fun x ↦ K x S)
  -- Step 2: Identify ν = c • (volume × volume) and deduce c ≤ 1 from the L² ball-moment limit.
  obtain ⟨c, hc⟩ := slInvariant_measure_eq_smul_volume_indepPairs hd ν hsupp hfin hinv
  have hc_le : (c : ℝ) ≤ 1 := by
    have hlim_1 := tendsto_lintegral_affineLatticeMeasure_ball_pow_div (p := 2)
      (by omega) (by omega) v hN
    refine ge_of_tendsto hlim_1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hvol_pos : 0 < (volume (Metric.ball (0 : Fin d → ℝ) R)).toReal := by
      rw [volume_ball_pi_eqV hRpos, ENNReal.toReal_ofReal (by positivity)]; positivity
    have htop := lintegral_affineLatticeMeasure_ball_pow_lt_top (p := 2) (by omega) (by omega)
      v hN hR
    have hle_real := ENNReal.toReal_mono htop.ne (hball_le R)
    rw [hc, smul_apply, smul_eq_mul, Measure.prod_prod, ← sq, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_pow] at hle_real
    rw [le_div_iff₀ (pow_pos hvol_pos 2)]
    exact hle_real
  have hc_enn : (c : ℝ≥0∞) ≤ 1 := by
    have : c ≤ 1 := by exact_mod_cast hc_le
    exact_mod_cast this
  -- Step 3: Evaluate ν on A ×ˢ A.
  have hbind : ∫⁻ x, affinePairMeasure d v N x ((A ×ˢ A) ∩ indepPairSet d) ∂μ = ν (A ×ˢ A) := by
    rw [Measure.bind_apply (hA.prod hA) hK.aemeasurable]
    refine lintegral_congr fun x ↦ (Measure.restrict_apply (hA.prod hA)).symm
  rw [hbind, hc, smul_apply, smul_eq_mul, Measure.prod_prod, ← sq]
  calc
    (c : ℝ≥0∞) * (volume A) ^ 2 ≤ 1 * (volume A) ^ 2 := by gcongr
    _ = (volume A) ^ 2 := one_mul _

/-! ### Step 2: Primitive decomposition and series bounds for linearly dependent pairs -/

private lemma finset_gcd_natAbs_mul_const {d : ℕ} (c : ℕ) (f : Fin d → ℕ) :
    Finset.univ.gcd (fun i : Fin d ↦ c * f i) = c * Finset.univ.gcd f := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hc_dvd : c ∣ Finset.univ.gcd (fun i : Fin d ↦ c * f i) :=
      Finset.dvd_gcd fun i _ ↦ dvd_mul_right c (f i)
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · obtain ⟨k, hk⟩ := hc_dvd
      rw [hk]
      refine mul_dvd_mul_left c (Finset.dvd_gcd fun i _ ↦ ?_)
      have hdvd : c * k ∣ c * f i := hk ▸ Finset.gcd_dvd (Finset.mem_univ i)
      exact (mul_dvd_mul_iff_left hc0).mp hdvd
  · refine Finset.dvd_gcd fun i _ ↦ mul_dvd_mul_left c (Finset.gcd_dvd (Finset.mem_univ i))

private lemma exists_primitive_decomp_of_not_linearIndependent {d : ℕ}
    {u₁ u₂ : Fin d → ℤ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![fun i ↦ (u₁ i : ℝ), fun i ↦ (u₂ i : ℝ)]) :
    ∃ (p : Fin d → ℤ) (a : ℕ) (b : ℤ),
      p ≠ 0 ∧ 1 ≤ a ∧ b ≠ 0 ∧ (∀ i, u₁ i = (a : ℤ) * p i) ∧ (∀ i, u₂ i = b * p i) := by
  let a : ℕ := Finset.univ.gcd fun i : Fin d ↦ (u₁ i).natAbs
  let k₂ : ℕ := Finset.univ.gcd fun i : Fin d ↦ (u₂ i).natAbs
  have ha_ne0 : a ≠ 0 := by
    intro h0
    have hall := Finset.gcd_eq_zero_iff.mp h0
    exact hu₁ (funext fun i ↦ Int.natAbs_eq_zero.mp (hall i (Finset.mem_univ i)))
  have hk₂_ne0 : k₂ ≠ 0 := by
    intro h0
    have hall := Finset.gcd_eq_zero_iff.mp h0
    exact hu₂ (funext fun i ↦ Int.natAbs_eq_zero.mp (hall i (Finset.mem_univ i)))
  let p : Fin d → ℤ := fun i ↦ u₁ i / (a : ℤ)
  let q : Fin d → ℤ := fun i ↦ u₂ i / (k₂ : ℤ)
  have hu₁_eq : ∀ i, u₁ i = (a : ℤ) * p i := fun i ↦ by
    have hdvd : (a : ℤ) ∣ u₁ i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hu₂_eq : ∀ i, u₂ i = (k₂ : ℤ) * q i := fun i ↦ by
    have hdvd : (k₂ : ℤ) ∣ u₂ i := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hp_gcd : Finset.univ.gcd (fun i : Fin d ↦ (p i).natAbs) = 1 := by
    have hmul : a * Finset.univ.gcd (fun i : Fin d ↦ (p i).natAbs) = a := by
      rw [← finset_gcd_natAbs_mul_const]
      refine Finset.gcd_congr rfl fun i _ ↦ ?_
      rw [hu₁_eq i, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha_ne0) (by simpa using hmul)
  have hq_gcd : Finset.univ.gcd (fun i : Fin d ↦ (q i).natAbs) = 1 := by
    have hmul : k₂ * Finset.univ.gcd (fun i : Fin d ↦ (q i).natAbs) = k₂ := by
      rw [← finset_gcd_natAbs_mul_const]
      refine Finset.gcd_congr rfl fun i _ ↦ ?_
      rw [hu₂_eq i, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk₂_ne0) (by simpa using hmul)
  have hp_ne0 : p ≠ 0 := fun h0 ↦ hu₁ (funext fun i ↦ by rw [hu₁_eq i, h0]; simp)
  have hminor_int : ∀ i j : Fin d, p i * q j = p j * q i := by
    intro i j
    rw [linearIndependent_pair_iff_exists_minor_ne_zero] at hdep
    push Not at hdep
    have hreal : (u₁ i : ℝ) * (u₂ j : ℝ) - (u₁ j : ℝ) * (u₂ i : ℝ) = 0 := hdep i j
    have hint : u₁ i * u₂ j = u₁ j * u₂ i := by
      have : ((u₁ i * u₂ j - u₁ j * u₂ i : ℤ) : ℝ) = 0 := by push_cast; exact hreal
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp this)
    rw [hu₁_eq i, hu₂_eq j, hu₁_eq j, hu₂_eq i] at hint
    have hak : ((a : ℤ) * (k₂ : ℤ)) ≠ 0 :=
      mul_ne_zero (Int.natCast_ne_zero.mpr ha_ne0) (Int.natCast_ne_zero.mpr hk₂_ne0)
    exact mul_left_cancel₀ hak (by linarith)
  have hex : ∃ i₀ : Fin d, p i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_ne0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have habs_eq : (p i₀).natAbs = (q i₀).natAbs := by
    have hg1 : Finset.univ.gcd (fun j : Fin d ↦ (p i₀).natAbs * (q j).natAbs) = (p i₀).natAbs := by
      rw [finset_gcd_natAbs_mul_const, hq_gcd, mul_one]
    have hg2 : Finset.univ.gcd (fun j : Fin d ↦ (q i₀).natAbs * (p j).natAbs) = (q i₀).natAbs := by
      rw [finset_gcd_natAbs_mul_const, hp_gcd, mul_one]
    rw [← hg1, ← hg2]
    refine Finset.gcd_congr rfl fun j _ ↦ ?_
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hminor_int i₀ j, mul_comm]
  rcases Int.natAbs_eq_natAbs_iff.mp habs_eq with hpos | hneg
  · refine ⟨p, a, (k₂ : ℤ), hp_ne0, Nat.one_le_iff_ne_zero.mpr ha_ne0,
      Int.natCast_ne_zero.mpr hk₂_ne0, hu₁_eq, fun j ↦ ?_⟩
    have hqj : q j = p j := mul_left_cancel₀ hi₀ (by rw [hminor_int i₀ j, ← hpos, mul_comm])
    rw [hu₂_eq j, hqj]
  · refine ⟨p, a, -(k₂ : ℤ), hp_ne0, Nat.one_le_iff_ne_zero.mpr ha_ne0,
      neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hk₂_ne0), hu₁_eq, fun j ↦ ?_⟩
    have hqj : q j = -p j := mul_left_cancel₀ hi₀ (by
      have h1 := hminor_int i₀ j
      have hq0 : q i₀ = -p i₀ := by linarith
      rw [hq0] at h1
      linarith)
    rw [hu₂_eq j, hqj]; ring

private lemma tsum_inv_sq_le_two :
    ∑' k : ℕ, (if 1 ≤ k then ENNReal.ofReal (((k : ℝ) ^ 2)⁻¹) else 0) ≤ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset hM).trans ?_
  have hreal : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, if 1 ≤ k then ((k : ℝ) ^ 2)⁻¹ else 0) ≤ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m _ =>
      cases m with
      | zero => simp
      | succ n =>
        have htele : ∀ t : ℕ,
            (∑ k ∈ Finset.range (t + 2), if 1 ≤ k then ((k : ℝ) ^ 2)⁻¹ else 0) ≤
              2 - ((t + 1 : ℕ) : ℝ)⁻¹ := by
          intro t
          induction t with
          | zero =>
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
            norm_num
          | succ r ihr =>
            rw [Finset.sum_range_succ, ite_eq_left (by omega : 1 ≤ r + 2)]
            have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
            have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
            have hstep : (((r + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
                ((r + 1 : ℕ) : ℝ)⁻¹ - ((r + 2 : ℕ) : ℝ)⁻¹ := by
              rw [inv_sub_inv hr1.ne' hr2.ne',
                show ((r + 2 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
                one_div, inv_le_inv₀ (pow_pos hr2 2) (mul_pos hr1 hr2), sq]
              exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hr2.le
            linarith
        have h1 := htele n
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
  have hcast : (∑ k ∈ Finset.range M, if 1 ≤ k then ENNReal.ofReal (((k : ℝ) ^ 2)⁻¹) else 0) =
      ENNReal.ofReal (∑ k ∈ Finset.range M, if 1 ≤ k then ((k : ℝ) ^ 2)⁻¹ else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hcast]
  exact (ENNReal.ofReal_le_ofReal (hreal M)).trans (by simp)

private lemma tsum_max_inv_pow_le_four {d : ℕ} (hd : 3 ≤ d) :
    ∑' a : ℕ, ∑' m : ℕ,
        (if 1 ≤ a ∧ 1 ≤ m then ENNReal.ofReal (((max a m : ℕ) : ℝ) ^ d)⁻¹ else 0) ≤ 4 := by
  have hsplit : ∀ a m : ℕ,
      (if 1 ≤ a ∧ 1 ≤ m then ENNReal.ofReal (((max a m : ℕ) : ℝ) ^ d)⁻¹ else 0) ≤
        (if 1 ≤ a ∧ 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) +
        (if 1 ≤ a ∧ 1 ≤ m ∧ a ≤ m then ENNReal.ofReal (((m : ℝ) ^ d)⁻¹) else 0) := fun a m ↦ by
    by_cases h1 : 1 ≤ a ∧ 1 ≤ m
    · rcases le_total m a with hma | ham
      · simp only [h1, and_self, ↓reduceIte, hma, max_eq_left hma]
        exact le_self_add
      · simp only [h1, and_self, ↓reduceIte, ham, max_eq_right ham]
        exact le_add_self
    · simp [h1]
  have hhalf : ∑' a : ℕ, ∑' m : ℕ,
      (if 1 ≤ a ∧ 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) ≤ 2 := by
    refine le_trans (tsum_le_tsum fun a ↦ ?_) tsum_inv_sq_le_two
    by_cases ha : 1 ≤ a
    · simp only [ha, true_and, ↓reduceIte]
      have hfin' : ∑' m : ℕ,
          (if 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) =
          (a : ℝ≥0∞) * ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) := by
        rw [tsum_eq_sum (s := Finset.Icc 1 a) fun m hm ↦ by
          rw [ite_eq_right]; intro h; exact (hm (Finset.mem_Icc.mpr h)).elim]
        calc
          ∑ m ∈ Finset.Icc 1 a,
              (if 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0)
              = ∑ _m ∈ Finset.Icc 1 a, ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) :=
                Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_Icc.mp hm)
          _ = (a : ℝ≥0∞) * ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hfin', ← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_mul (Nat.cast_nonneg a)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hpow : (a : ℝ) ^ 3 ≤ (a : ℝ) ^ d := pow_le_pow_right₀ ha_ge1 hd
      calc
        (a : ℝ) * ((a : ℝ) ^ d)⁻¹ ≤ (a : ℝ) * ((a : ℝ) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left ((inv_le_inv₀ (pow_pos ha_pos d) (pow_pos ha_pos 3)).mpr hpow)
            ha_pos.le
        _ = ((a : ℝ) ^ 2)⁻¹ := by field_simp [ha_pos.ne']
    · simp [ha]
  calc
    ∑' a : ℕ, ∑' m : ℕ,
        (if 1 ≤ a ∧ 1 ≤ m then ENNReal.ofReal (((max a m : ℕ) : ℝ) ^ d)⁻¹ else 0)
        ≤ ∑' a : ℕ, ∑' m : ℕ,
            ((if 1 ≤ a ∧ 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) +
             (if 1 ≤ a ∧ 1 ≤ m ∧ a ≤ m then ENNReal.ofReal (((m : ℝ) ^ d)⁻¹) else 0)) :=
          tsum_le_tsum fun a ↦ tsum_le_tsum fun m ↦ hsplit a m
    _ = (∑' a : ℕ, ∑' m : ℕ,
          if 1 ≤ a ∧ 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) +
        (∑' a : ℕ, ∑' m : ℕ,
          if 1 ≤ a ∧ 1 ≤ m ∧ a ≤ m then ENNReal.ofReal (((m : ℝ) ^ d)⁻¹) else 0) := by
          simp_rw [tsum_add]
    _ = (∑' a : ℕ, ∑' m : ℕ,
          if 1 ≤ a ∧ 1 ≤ m ∧ m ≤ a then ENNReal.ofReal (((a : ℝ) ^ d)⁻¹) else 0) +
        (∑' m : ℕ, ∑' a : ℕ,
          if 1 ≤ m ∧ 1 ≤ a ∧ a ≤ m then ENNReal.ofReal (((m : ℝ) ^ d)⁻¹) else 0) := by
          congr 1
          rw [tsum_comm]
          refine tsum_congr fun m ↦ tsum_congr fun a ↦ by
            by_cases h1 : 1 ≤ a ∧ 1 ≤ m ∧ a ≤ m
            · simp [h1]
            · have h2 : ¬ (1 ≤ m ∧ 1 ≤ a ∧ a ≤ m) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2⟩
              simp [h1, h2]
    _ ≤ 2 + 2 := add_le_add hhalf hhalf
    _ = 4 := by norm_num

private lemma tsum_indicator_one_eq_encard {α : Type*} (S : Set α) :
    ∑' x : α, S.indicator (1 : α → ℝ≥0∞) x = (S.encard : ℝ≥0∞) := by
  rw [← tsum_subtype S (1 : α → ℝ≥0∞)]
  change ∑' _ : S, (1 : ℝ≥0∞) = (S.encard : ℝ≥0∞)
  by_cases hS : S.Finite
  · have : Fintype S := hS.fintype
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Set.encard_eq_coe_toFinset_card S, Set.toFinset_card]
    rfl
  · classical
    have hinf : S.Infinite := hS
    have : Infinite S := hinf.to_subtype
    rw [hinf.encard_eq, ENat.toENNReal_top, eq_top_iff, ← ENNReal.iSup_natCast]
    refine iSup_le fun n ↦ ?_
    let F : Finset S := (Finset.range n).image (Infinite.natEmbedding S)
    calc
      (n : ℝ≥0∞) = (F.card : ℝ≥0∞) := by
        rw [Finset.card_image_of_injective _ (Infinite.natEmbedding S).injective, Finset.card_range]
      _ = ∑ _ ∈ F, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑' _ : S, (1 : ℝ≥0∞) := sum_le_tsum F

private lemma tsum_int_natAbs_eq_two_mul {g : ℕ → ℝ≥0∞} (hg0 : g 0 = 0) :
    (∑' b : ℤ, g b.natAbs) = 2 * ∑' m : ℕ, g m := by
  let e : Bool × ℕ ≃ {b : ℤ // b ≠ 0} :=
    { toFun := fun p ↦
        if p.1 then ⟨(p.2 + 1 : ℕ), by omega⟩ else ⟨-((p.2 + 1 : ℕ) : ℤ), by omega⟩
      invFun := fun b ↦ (decide (0 < b.val), b.val.natAbs - 1)
      left_inv := fun ⟨s, m⟩ ↦ by
        cases s
        · exact Prod.ext (decide_eq_false (by dsimp; omega)) (by dsimp; omega)
        · exact Prod.ext (decide_eq_true (by dsimp; omega)) (by dsimp; omega)
      right_inv := fun ⟨b, hb⟩ ↦ by
        apply Subtype.ext
        by_cases hpos : 0 < b
        · simp only [decide_eq_true hpos, ↓reduceIte]; omega
        · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]; omega }
  have hzero : (∑' b : ℤ, g b.natAbs) = ∑' b : {b : ℤ // b ≠ 0}, g b.val.natAbs := by
    rw [tsum_eq_add_tsum_ite (0 : ℤ), Int.natAbs_zero, hg0, zero_add]
    have hsub : (∑' b : {b : ℤ // b ≠ 0}, g b.val.natAbs) =
        ∑' b : ℤ, ({b : ℤ | b ≠ 0}).indicator (fun b : ℤ ↦ g b.natAbs) b :=
      tsum_subtype ({b : ℤ | b ≠ 0}) (fun b : ℤ ↦ g b.natAbs)
    rw [hsub]
    refine tsum_congr fun b ↦ ?_
    by_cases hb : b = 0
    · subst hb; simp
    · rw [ite_eq_right hb, Set.indicator_of_mem hb]
  rw [hzero, ← e.tsum_eq (fun b : {b : ℤ // b ≠ 0} ↦ g b.val.natAbs), tsum_prod', tsum_fintype]
  have htrue : (∑' m : ℕ, g (e (true, m)).val.natAbs) = ∑' m : ℕ, g m := by
    rw [tsum_eq_zero_add' (f := g) CompleteLattice.summable, hg0, zero_add]
    refine tsum_congr fun m ↦ ?_
    change g (((m + 1 : ℕ) : ℤ)).natAbs = g (m + 1)
    rw [Int.natAbs_natCast]
  have hfalse : (∑' m : ℕ, g (e (false, m)).val.natAbs) = ∑' m : ℕ, g m := by
    rw [tsum_eq_zero_add' (f := g) CompleteLattice.summable, hg0, zero_add]
    refine tsum_congr fun m ↦ ?_
    change g (-((m + 1 : ℕ) : ℤ)).natAbs = g (m + 1)
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Fintype.sum_bool, htrue, hfalse, two_mul]

private lemma volume_scaledPreimage_inter_le {d : ℕ} {N : ℕ} (hN : N ≠ 0)
    (A : Set (Fin d → ℝ)) {a : ℕ} (ha : 1 ≤ a) {b : ℤ} (hb : b ≠ 0) :
    volume (((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
        ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A)) ≤
      ENNReal.ofReal ((N : ℝ) ^ d * (((max a b.natAbs : ℕ) : ℝ) ^ d)⁻¹) * volume A := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hpre_vol : ∀ {c : ℝ}, c ≠ 0 →
      volume ((fun x : Fin d → ℝ ↦ c • x) ⁻¹' A) =
        ENNReal.ofReal (|c|⁻¹ ^ d) * volume A := fun {c} hc ↦ by
    have himg : (fun x : Fin d → ℝ ↦ c • x) ⁻¹' A = c⁻¹ • A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set]
      exact ⟨fun h ↦ ⟨c • x, h, by rw [inv_smul_smul₀ hc]⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, smul_inv_smul₀ hc]⟩
    rw [himg, Measure.addHaar_smul, Module.finrank_fin_fun, abs_pow, abs_inv]
  have h1 : volume (((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
      ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A)) ≤
      ENNReal.ofReal ((N : ℝ) ^ d * ((a : ℝ) ^ d)⁻¹) * volume A := by
    refine (measure_mono Set.inter_subset_left).trans_eq ?_
    rw [hpre_vol (div_ne_zero ha_pos.ne' hN_pos.ne'),
      abs_of_pos (div_pos ha_pos hN_pos), inv_div, div_pow, div_eq_mul_inv]
  have h2 : volume (((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
      ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A)) ≤
      ENNReal.ofReal ((N : ℝ) ^ d * ((b.natAbs : ℝ) ^ d)⁻¹) * volume A := by
    refine (measure_mono Set.inter_subset_right).trans_eq ?_
    have hdiv_ne : ((b : ℝ) / (N : ℝ)) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr hb) hN_pos.ne'
    have habs_b : |(b : ℝ)| = (b.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hpre_vol hdiv_ne, abs_div, abs_of_pos hN_pos, habs_b,
      inv_div, div_pow, div_eq_mul_inv]
  rcases le_total a b.natAbs with hab | hba
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hba]

private lemma affinePairMeasureRaw_dep_le_tsum {d : ℕ} (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    (A : Set (Fin d → ℝ)) (g : SL(d, ℝ)) :
    affinePairMeasureRaw d v N g ((A ×ˢ A) \ indepPairSet d) ≤
      ∑' a : ℕ, ∑' b : ℤ,
        if 1 ≤ a ∧ b ≠ 0 then
          affineLatticeMeasure d 0 1 (QuotientGroup.mk g)
            (((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
             ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A))
        else 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let S_ab : ℕ → ℤ → Set (Fin d → ℝ) := fun a b ↦
    ((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
    ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A)
  rw [affinePairMeasureRaw_apply]
  let P_dep : Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
    {p | (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
          g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) ∈
          ((A ×ˢ A) \ indepPairSet d) ∩
            ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})}
  let Q_tri : Set ((ℕ × ℤ) × (Fin d → ℤ)) :=
    {t | 1 ≤ t.1.1 ∧ t.1.2 ≠ 0 ∧ t.2 ≠ 0 ∧
      g.val.mulVec (fun i ↦ (t.2 i : ℝ)) ∈ S_ab t.1.1 t.1.2}
  -- Step 1: Rewrite both sides as extended cardinalities `P_dep.encard` and `Q_tri.encard`.
  have hlhs_card : ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (((A ×ˢ A) \ indepPairSet d) ∩
        ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
        (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
        (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
         g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) =
      (P_dep.encard : ℝ≥0∞) := by
    have hind : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
        (((A ×ˢ A) \ indepPairSet d) ∩
          ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0})).indicator
          (1 : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞)
          (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
           g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) =
        P_dep.indicator 1 p := fun p ↦ by
      by_cases hp : p ∈ P_dep
      · have hp' : (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
            g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) ∈
            ((A ×ˢ A) \ indepPairSet d) ∩
              ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) := hp
        rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]; rfl
      · have hp' : (g.val.mulVec (fun i ↦ (p.1 i : ℝ) + affineShiftV v N i),
            g.val.mulVec (fun i ↦ (p.2 i : ℝ) + affineShiftV v N i)) ∉
            ((A ×ˢ A) \ indepPairSet d) ∩
              ({x : Fin d → ℝ | x ≠ 0} ×ˢ {x : Fin d → ℝ | x ≠ 0}) := hp
        rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
    simp_rw [hind]
    exact tsum_indicator_one_eq_encard P_dep
  have hrhs_card : (Q_tri.encard : ℝ≥0∞) =
      ∑' a : ℕ, ∑' b : ℤ,
        if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (QuotientGroup.mk g) (S_ab a b)
        else 0 := by
    have hstep : ∀ (a : ℕ) (b : ℤ),
        (if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (QuotientGroup.mk g) (S_ab a b)
          else 0) =
        ∑' p : Fin d → ℤ, Q_tri.indicator 1 ((a, b), p) := fun a b ↦ by
      by_cases hab : 1 ≤ a ∧ b ≠ 0
      · rw [ite_eq_left hab, affineLatticeMeasure_mk_apply, shiftedLatticeCount_def]
        refine tsum_congr fun p ↦ ?_
        have hshift0 : (fun i : Fin d ↦ (p i : ℝ) + ((0 : Fin d → ℤ) i : ℝ) / ((1 : ℕ) : ℝ)) =
            fun i ↦ (p i : ℝ) := by ext i; simp
        rw [hshift0]
        have hgp0 : g.val.mulVec (fun i ↦ (p i : ℝ)) = 0 ↔ p = 0 := by
          rw [sl_mulVec_eq_zero_iff]
          constructor
          · intro h; ext i; exact Int.cast_eq_zero.mp (congrFun h i)
          · rintro rfl; ext i; simp
        by_cases hp : ((a, b), p) ∈ Q_tri
        · have hmem : g.val.mulVec (fun i ↦ (p i : ℝ)) ∈ S_ab a b \ {0} :=
            ⟨hp.2.2.2, fun h ↦ hp.2.2.1 (hgp0.mp h)⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hmem]; rfl
        · have hnot : g.val.mulVec (fun i ↦ (p i : ℝ)) ∉ S_ab a b \ {0} := fun h ↦
            hp ⟨hab.1, hab.2, fun hp0 ↦ h.2 (hgp0.mpr hp0), h.1⟩
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]
      · rw [ite_eq_right hab]
        symm
        refine tsum_eq_zero_iff.mpr fun p ↦ ?_
        have hnot : ((a, b), p) ∉ Q_tri := fun h ↦ hab ⟨h.1, h.2.1⟩
        exact Set.indicator_of_notMem hnot 1
    simp_rw [hstep, ← tsum_prod' (f := fun ab : ℕ × ℤ ↦
      ∑' p : Fin d → ℤ, Q_tri.indicator 1 (ab, p)),
      ← tsum_prod' (f := fun t : (ℕ × ℤ) × (Fin d → ℤ) ↦ Q_tri.indicator 1 t)]
    exact (tsum_indicator_one_eq_encard Q_tri).symm
  -- Step 2: Construct an injection `P_dep → Q_tri` via primitive decomposition of `N z_k + v`.
  have hinj : ∃ φ : P_dep → Q_tri, Function.Injective φ := by
    have hex : ∀ z : P_dep, ∃ t : Q_tri,
        (∀ i, (N : ℤ) * z.val.1 i + v i = (t.val.1.1 : ℤ) * t.val.2 i) ∧
        (∀ i, (N : ℤ) * z.val.2 i + v i = t.val.1.2 * t.val.2 i) := by
      rintro ⟨⟨z₁, z₂⟩, ⟨⟨⟨hA1, hA2⟩, hdep_g⟩, hg1_ne, hg2_ne⟩⟩
      let u₁ : Fin d → ℤ := fun i ↦ (N : ℤ) * z₁ i + v i
      let u₂ : Fin d → ℤ := fun i ↦ (N : ℤ) * z₂ i + v i
      have hscale1 : (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i) =
          (N : ℝ)⁻¹ • (fun i ↦ (u₁ i : ℝ)) := by
        ext i; simp only [u₁, affineShiftV, Pi.smul_apply, smul_eq_mul, Int.cast_add,
          Int.cast_mul, Int.cast_natCast]; field_simp [hN_pos.ne']
      have hscale2 : (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i) =
          (N : ℝ)⁻¹ • (fun i ↦ (u₂ i : ℝ)) := by
        ext i; simp only [u₂, affineShiftV, Pi.smul_apply, smul_eq_mul, Int.cast_add,
          Int.cast_mul, Int.cast_natCast]; field_simp [hN_pos.ne']
      have hu₁_ne0 : u₁ ≠ 0 := fun h ↦ hg1_ne (by
        have hz : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
        change g.val.mulVec (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i) = 0
        rw [hscale1, h, hz, smul_zero, Matrix.mulVec_zero])
      have hu₂_ne0 : u₂ ≠ 0 := fun h ↦ hg2_ne (by
        have hz : (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
        change g.val.mulVec (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i) = 0
        rw [hscale2, h, hz, smul_zero, Matrix.mulVec_zero])
      have hdep_u : ¬ LinearIndependent ℝ ![fun i ↦ (u₁ i : ℝ), fun i ↦ (u₂ i : ℝ)] := by
        intro hli
        apply hdep_g
        rw [mem_indepPairSet_iff, linearIndependent_pair_iff_exists_minor_ne_zero]
        have hlin_g : LinearIndependent ℝ ![g.val.mulVec (fun i ↦ (u₁ i : ℝ)),
            g.val.mulVec (fun i ↦ (u₂ i : ℝ))] :=
          (linearIndependent_mulVec_iff g _ _).mpr hli
        rw [linearIndependent_pair_iff_exists_minor_ne_zero] at hlin_g
        obtain ⟨i, j, hminor⟩ := hlin_g
        refine ⟨i, j, ?_⟩
        rw [hscale1, hscale2, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        intro h0
        apply hminor
        have hinv_ne : (N : ℝ)⁻¹ * (N : ℝ)⁻¹ ≠ 0 :=
          mul_ne_zero (inv_ne_zero hN_pos.ne') (inv_ne_zero hN_pos.ne')
        apply mul_left_cancel₀ hinv_ne
        linarith
      obtain ⟨p, a, b, hp_ne, ha_ge, hb_ne, hu₁_p, hu₂_p⟩ :=
        exists_primitive_decomp_of_not_linearIndependent hu₁_ne0 hu₂_ne0 hdep_u
      have hmemS : g.val.mulVec (fun i ↦ (p i : ℝ)) ∈ S_ab a b := by
        constructor
        · change ((a : ℝ) / (N : ℝ)) • g.val.mulVec (fun i ↦ (p i : ℝ)) ∈ A
          have heq : ((a : ℝ) / (N : ℝ)) • g.val.mulVec (fun i ↦ (p i : ℝ)) =
              g.val.mulVec (fun i ↦ (z₁ i : ℝ) + affineShiftV v N i) := by
            rw [hscale1, ← Matrix.mulVec_smul]
            congr 1; ext i
            simp only [Pi.smul_apply, smul_eq_mul, hu₁_p i, Int.cast_mul, Int.cast_natCast]
            ring
          rwa [heq]
        · change ((b : ℝ) / (N : ℝ)) • g.val.mulVec (fun i ↦ (p i : ℝ)) ∈ A
          have heq : ((b : ℝ) / (N : ℝ)) • g.val.mulVec (fun i ↦ (p i : ℝ)) =
              g.val.mulVec (fun i ↦ (z₂ i : ℝ) + affineShiftV v N i) := by
            rw [hscale2, ← Matrix.mulVec_smul]
            congr 1; ext i
            simp only [Pi.smul_apply, smul_eq_mul, hu₂_p i, Int.cast_mul]
            ring
          rwa [heq]
      exact ⟨⟨((a, b), p), ha_ge, hb_ne, hp_ne, hmemS⟩, hu₁_p, hu₂_p⟩
    choose φ hφ₁ hφ₂ using hex
    refine ⟨φ, fun z z' hzz' ↦ ?_⟩
    apply Subtype.ext
    have hN_int : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN
    apply Prod.ext
    · ext i
      have h1 := hφ₁ z i; have h2 := hφ₁ z' i; rw [hzz'] at h1
      exact mul_left_cancel₀ hN_int (by linarith)
    · ext i
      have h1 := hφ₂ z i; have h2 := hφ₂ z' i; rw [hzz'] at h1
      exact mul_left_cancel₀ hN_int (by linarith)
  obtain ⟨φ, hφ_inj⟩ := hinj
  rw [hlhs_card, ← hrhs_card]
  exact ENat.toENNReal_mono (by
    rw [← ENat.card_coe_set_eq P_dep, ← ENat.card_coe_set_eq Q_tri]
    exact ENat.card_le_card_of_injective hφ_inj)

private lemma lintegral_affinePairMeasure_dep_le {d : ℕ} (hd : 3 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0) {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ x, affinePairMeasure d v N x ((A ×ˢ A) \ indepPairSet d)
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) ≤
      ENNReal.ofReal (8 * (N : ℝ) ^ d) * volume A := by
  have hd1 : 1 ≤ d := by omega
  let S_ab : ℕ → ℤ → Set (Fin d → ℝ) := fun a b ↦
    ((fun x : Fin d → ℝ ↦ ((a : ℝ) / (N : ℝ)) • x) ⁻¹' A) ∩
    ((fun x : Fin d → ℝ ↦ ((b : ℝ) / (N : ℝ)) • x) ⁻¹' A)
  have hS_meas : ∀ (a : ℕ) (b : ℤ), MeasurableSet (S_ab a b) := fun a b ↦
    (hA.preimage (continuous_const_smul ((a : ℝ) / (N : ℝ))).measurable).inter
      (hA.preimage (continuous_const_smul ((b : ℝ) / (N : ℝ))).measurable)
  -- Step 1: Build the finite-cover projection `π : SL(d, ℝ)/Γ_{N,v} → SL(d, ℝ)/Γ_{1,0}`.
  have hle_sub : affineCongruenceSubgroup d v N ≤ affineCongruenceSubgroup d 0 1 := by
    intro γ hγ
    have hγ' := affineCongruenceSubgroup_le_specialLinearIntSubgroup d v N hγ
    rw [specialLinearIntSubgroup_def] at hγ'
    obtain ⟨γ₀, rfl⟩ := hγ'
    exact mem_affineCongruenceSubgroup_iff.mpr ⟨γ₀, fun i ↦ by simp, rfl⟩
  let π : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N →
      SL(d, ℝ) ⧸ affineCongruenceSubgroup d 0 1 :=
    Quotient.lift (fun g : SL(d, ℝ) ↦ (QuotientGroup.mk g :
      SL(d, ℝ) ⧸ affineCongruenceSubgroup d 0 1))
      fun _ _ h ↦ QuotientGroup.eq.mpr (hle_sub (QuotientGroup.leftRel_apply.mp h))
  have hπ_mk : ∀ g : SL(d, ℝ), π (QuotientGroup.mk g) = QuotientGroup.mk g := fun _ ↦ rfl
  have hpointwise : ∀ x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N,
      affinePairMeasure d v N x ((A ×ˢ A) \ indepPairSet d) ≤
        ∑' a : ℕ, ∑' b : ℤ,
          if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (π x) (S_ab a b) else 0 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g => exact affinePairMeasureRaw_dep_le_tsum v hN A g
  have hmeas_term : ∀ (a : ℕ) (b : ℤ),
      Measurable fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
        if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (π x) (S_ab a b) else 0 := by
    intro a b
    by_cases hab : 1 ≤ a ∧ b ≠ 0
    · have hfun : (fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
          if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (π x) (S_ab a b) else 0) =
          fun x ↦ affineLatticeMeasure d 0 1 (π x) (S_ab a b) :=
        funext fun _ ↦ ite_eq_left hab
      rw [hfun]
      intro s hs
      have heq : QuotientGroup.mk ⁻¹'
          ((fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
            affineLatticeMeasure d 0 1 (π x) (S_ab a b)) ⁻¹' s) =
          (fun g : SL(d, ℝ) ↦ shiftedLatticeCount (affineShiftV 0 1) (S_ab a b \ {0}) g) ⁻¹' s := by
        ext g
        simp only [Set.mem_preimage]
        rw [hπ_mk g, affineLatticeMeasure_mk_apply]
        rfl
      change MeasurableSet ((@QuotientGroup.mk SL(d, ℝ) _ (affineCongruenceSubgroup d v N)) ⁻¹' _)
      rw [heq]
      exact measurable_shiftedLatticeCount _ ((hS_meas a b).diff (measurableSet_singleton 0)) hs
    · have hfun : (fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
          if 1 ≤ a ∧ b ≠ 0 then affineLatticeMeasure d 0 1 (π x) (S_ab a b) else 0) =
          fun _ ↦ 0 :=
        funext fun _ ↦ ite_eq_right hab
      rw [hfun]; exact measurable_const
  -- Step 2: Apply Tonelli, finite-cover averaging, the N = 1 first moment, and series bounds.
  calc
    ∫⁻ x, affinePairMeasure d v N x ((A ×ˢ A) \ indepPairSet d)
        ∂(affineQuotientMeasure hd1 v N)
        ≤ ∫⁻ x, ∑' a : ℕ, ∑' b : ℤ,
            (if 1 ≤ a ∧ b ≠ 0 then
              affineLatticeMeasure d 0 1 (π x) (S_ab a b)
            else 0) ∂(affineQuotientMeasure hd1 v N) := lintegral_mono hpointwise
    _ = ∑' a : ℕ, ∑' b : ℤ,
          ∫⁻ x, (if 1 ≤ a ∧ b ≠ 0 then
            affineLatticeMeasure d 0 1 (π x) (S_ab a b)
          else 0) ∂(affineQuotientMeasure hd1 v N) := by
          rw [lintegral_tsum fun a ↦ (Measurable.tsum fun b ↦ hmeas_term a b).aemeasurable]
          refine tsum_congr fun a ↦ lintegral_tsum fun b ↦ (hmeas_term a b).aemeasurable
    _ = ∑' a : ℕ, ∑' b : ℤ,
          if 1 ≤ a ∧ b ≠ 0 then volume (S_ab a b) else 0 := by
          refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
          by_cases hab : 1 ≤ a ∧ b ≠ 0
          · rw [ite_eq_left hab]
            have hfun_eq : (fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
                if 1 ≤ a ∧ b ≠ 0 then
                  affineLatticeMeasure d 0 1 (π x) (S_ab a b)
                else 0) = fun x ↦
                affineLatticeMeasure d 0 1 (π x) (S_ab a b) :=
              funext fun _ ↦ ite_eq_left hab
            have hf_meas : Measurable fun x : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N ↦
                affineLatticeMeasure d 0 1 (π x) (S_ab a b) :=
              hfun_eq ▸ hmeas_term a b
            have havg := lintegral_rightInvariant_affineQuotient_eq hd1 v hN hf_meas
              (F := fun y ↦ affineLatticeMeasure d 0 1 y (S_ab a b))
              (measurable_affineLatticeMeasure_apply d 0 1 (hS_meas a b))
              (fun g ↦ by rw [hπ_mk g])
            rw [hfun_eq, havg,
              lintegral_affineLatticeMeasure_eq_volume (by omega) 0 one_ne_zero (hS_meas a b)]
          · rw [ite_eq_right hab]
            simp [ite_eq_right hab]
    _ ≤ ∑' a : ℕ, ∑' b : ℤ,
          if 1 ≤ a ∧ b ≠ 0 then
            ENNReal.ofReal ((N : ℝ) ^ d * (((max a b.natAbs : ℕ) : ℝ) ^ d)⁻¹) * volume A
          else 0 := by
          refine tsum_le_tsum fun a ↦ tsum_le_tsum fun b ↦ ?_
          split_ifs with hab
          · exact volume_scaledPreimage_inter_le hN A hab.1 hab.2
          · exact le_rfl
    _ = (∑' a : ℕ, ∑' b : ℤ,
          if 1 ≤ a ∧ b ≠ 0 then
            ENNReal.ofReal ((N : ℝ) ^ d) * ENNReal.ofReal ((((max a b.natAbs : ℕ) : ℝ) ^ d)⁻¹)
          else 0) * volume A := by
          simp_rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
          split_ifs
          · rw [ENNReal.ofReal_mul (by positivity)]
          · simp
    _ = ENNReal.ofReal ((N : ℝ) ^ d) *
          (∑' a : ℕ, ∑' b : ℤ,
            if 1 ≤ a ∧ b ≠ 0 then
              ENNReal.ofReal ((((max a b.natAbs : ℕ) : ℝ) ^ d)⁻¹)
            else 0) * volume A := by
          congr 1
          simp_rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
          split_ifs <;> simp
    _ = ENNReal.ofReal ((N : ℝ) ^ d) *
          (2 * ∑' a : ℕ, ∑' m : ℕ,
            if 1 ≤ a ∧ 1 ≤ m then
              ENNReal.ofReal ((((max a m : ℕ) : ℝ) ^ d)⁻¹)
            else 0) * volume A := by
          congr 2
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun a ↦ ?_
          let g : ℕ → ℝ≥0∞ := fun m ↦
            if 1 ≤ a ∧ 1 ≤ m then ENNReal.ofReal ((((max a m : ℕ) : ℝ) ^ d)⁻¹) else 0
          have hg0 : g 0 = 0 := by simp [g]
          have hcongr : ∀ b : ℤ,
              (if 1 ≤ a ∧ b ≠ 0 then
                ENNReal.ofReal ((((max a b.natAbs : ℕ) : ℝ) ^ d)⁻¹) else 0) = g b.natAbs := by
            intro b
            by_cases hb : b = 0
            · subst hb; simp [g]
            · have hb1 : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb)
              simp [g, hb, hb1]
          simp_rw [hcongr]
          exact tsum_int_natAbs_eq_two_mul hg0
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ d) * (2 * 4) * volume A := by
          gcongr
          exact tsum_max_inv_pow_le_four hd
    _ = ENNReal.ofReal (8 * (N : ℝ) ^ d) * volume A := by
          congr 1
          rw [mul_comm (ENNReal.ofReal ((N : ℝ) ^ d)), ENNReal.ofReal_mul (by norm_num)]
          norm_num

/-! ### Step 3: Main Ghosh–Kelmer–Yu linear variance bounds -/

/-- **Ghosh–Kelmer–Yu linear variance bound (`ℝ≥0∞` lintegral form)**: for $d \ge 3$, $N \ne 0$,
and every bounded Borel set $A \subseteq \mathbb{R}^d$,
$$\int_{\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}}
  \bigl(\Lambda_x(A) - |A|\bigr)^2 \, d\mu_{N, v}(x) \le 8 N^d |A|.$$ -/
theorem affineLatticeCount_variance_lintegral_le {d : ℕ} (hd : 3 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    {A : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hA_bdd : Bornology.IsBounded A) :
    ∫⁻ x, ENNReal.ofReal
        (((affineLatticeMeasure d v N x A).toReal - (volume A).toReal) ^ 2)
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) ≤
      ENNReal.ofReal (8 * (N : ℝ) ^ d * (volume A).toReal) := by
  have hd1 : 1 ≤ d := by omega
  let μ := affineQuotientMeasure hd1 v N
  have : IsProbabilityMeasure μ := isProbabilityMeasure_affineQuotientMeasure hd1 v hN
  let f : SL(d, ℝ) ⧸ affineCongruenceSubgroup d v N → ℝ :=
    fun x ↦ (affineLatticeMeasure d v N x A).toReal
  have hf_meas : Measurable f :=
    (measurable_affineLatticeMeasure_apply d v N hA_meas).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hV_ne_top : volume A ≠ ⊤ := hA_bdd.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hA_bdd.subset_ball (0 : Fin d → ℝ)
  let R' : ℝ := max R 1
  have hA_sub_ball : A ⊆ Metric.ball (0 : Fin d → ℝ) R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hf_ne_top : ∀ x, affineLatticeMeasure d v N x A ≠ ⊤ := fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [affineLatticeMeasure_mk_apply]
      exact ((shiftedLatticeCount_mono_set _ (Set.sdiff_subset.trans hA_sub_ball) g).trans
        (shiftedLatticeCount_ball_le_siegelEnvelope g _ (le_max_right R 1))).trans_lt
        ENNReal.ofReal_lt_top |>.ne
  -- Step 1: Bound the second moment by combining independent and dependent pair contributions.
  have hsecond : ∫⁻ x, (affineLatticeMeasure d v N x A) ^ 2 ∂μ ≤
      (volume A) ^ 2 + ENNReal.ofReal (8 * (N : ℝ) ^ d) * volume A := by
    have hdecomp : ∀ x, (affineLatticeMeasure d v N x A) ^ 2 =
        affinePairMeasure d v N x ((A ×ˢ A) ∩ indepPairSet d) +
        affinePairMeasure d v N x ((A ×ˢ A) \ indepPairSet d) := fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [sq, ← affinePairMeasureRaw_prod]
        exact (measure_inter_add_sdiff (A ×ˢ A) (isOpen_indepPairSet d).measurableSet).symm
    simp_rw [hdecomp]
    rw [lintegral_add_left (measurable_affinePairMeasure_apply d v N
      ((hA_meas.prod hA_meas).inter (isOpen_indepPairSet d).measurableSet))]
    exact add_le_add (lintegral_affinePairMeasure_indep_le hd v hN hA_meas)
      (lintegral_affinePairMeasure_dep_le hd v hN hA_meas)
  have hsecond_lt_top : ∫⁻ x, (affineLatticeMeasure d v N x A) ^ 2 ∂μ < ⊤ :=
    hsecond.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hA_bdd.measure_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_bdd.measure_lt_top⟩)
  -- Step 2: Establish L¹ and L² Bochner integrability and convert first/second moments to ℝ.
  have hf_int : Integrable f μ := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ x, ‖f x‖ₑ = affineLatticeMeasure d v N x A := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn x), ENNReal.ofReal_toReal (hf_ne_top x)]
    simp_rw [heq]
    rw [lintegral_affineLatticeMeasure_eq_volume (by omega) v hN hA_meas]
    exact hA_bdd.measure_lt_top
  have hf2_int : Integrable (fun x ↦ (f x) ^ 2) μ := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ x, ‖(f x) ^ 2‖ₑ = (affineLatticeMeasure d v N x A) ^ 2 := fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (hf_nn x),
        ENNReal.ofReal_toReal (hf_ne_top x)]
    simp_rw [heq]
    exact hsecond_lt_top
  have hfirst_real : ∫ x, f x ∂μ = (volume A).toReal := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)
    have h2 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = volume A := by
      simp_rw [show ∀ x, ENNReal.ofReal (f x) = affineLatticeMeasure d v N x A from fun x ↦
        ENNReal.ofReal_toReal (hf_ne_top x)]
      exact lintegral_affineLatticeMeasure_eq_volume (by omega) v hN hA_meas
    rw [h2] at h1
    have h3 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] at h3
  have hsecond_real : ∫ x, (f x) ^ 2 ∂μ ≤
      (volume A).toReal ^ 2 + 8 * (N : ℝ) ^ d * (volume A).toReal := by
    have h1 : ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) =
        ∫⁻ x, (affineLatticeMeasure d v N x A) ^ 2 ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [ENNReal.ofReal_pow (hf_nn x), ENNReal.ofReal_toReal (hf_ne_top x)]
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(ENNReal.pow_lt_top
      hA_bdd.measure_lt_top).ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne_top⟩)
      (h1.le.trans hsecond)
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_add (ENNReal.pow_lt_top hA_bdd.measure_lt_top).ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_ne_top),
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    exact h3
  -- Step 3: Expand the variance integral and conclude.
  have hdiff_int : Integrable (fun x ↦ (f x) ^ 2 - (2 * (volume A).toReal) * f x) μ :=
    hf2_int.sub (hf_int.const_mul (2 * (volume A).toReal))
  have hvar_int : Integrable (fun x ↦ (f x - (volume A).toReal) ^ 2) μ := by
    have heq : (fun x ↦ (f x - (volume A).toReal) ^ 2) =
        fun x ↦ ((f x) ^ 2 - (2 * (volume A).toReal) * f x) + (volume A).toReal ^ 2 := by
      ext x; ring
    rw [heq]
    exact hdiff_int.add (integrable_const _)
  have hvar_eq : ∫ x, (f x - (volume A).toReal) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - (volume A).toReal ^ 2 := by
    have heq : (fun x ↦ (f x - (volume A).toReal) ^ 2) =
        fun x ↦ ((f x) ^ 2 - (2 * (volume A).toReal) * f x) + (volume A).toReal ^ 2 := by
      ext x; ring
    rw [heq, integral_add hdiff_int (integrable_const ((volume A).toReal ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * (volume A).toReal)),
      integral_const_mul, hfirst_real, integral_const, probReal_univ, one_smul]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hvar_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hvar_eq]
  linarith

/-- **Ghosh–Kelmer–Yu linear variance bound (Bochner integral form)**: for $d \ge 3$, $N \ne 0$,
and every bounded Borel set $A \subseteq \mathbb{R}^d$,
$$\int_{\mathrm{SL}(d, \mathbb{R}) / \Gamma_{N, v}}
  \bigl(\Lambda_x(A) - |A|\bigr)^2 \, d\mu_{N, v}(x) \le 8 N^d |A|.$$ -/
theorem affineLatticeCount_variance_le {d : ℕ} (hd : 3 ≤ d)
    (v : Fin d → ℤ) {N : ℕ} (hN : N ≠ 0)
    {A : Set (Fin d → ℝ)} (hA_meas : MeasurableSet A) (hA_bdd : Bornology.IsBounded A) :
    ∫ x, ((affineLatticeMeasure d v N x A).toReal - (volume A).toReal) ^ 2
        ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) ≤
      8 * (N : ℝ) ^ d * (volume A).toReal := by
  have hlin := affineLatticeCount_variance_lintegral_le hd v hN hA_meas hA_bdd
  have hlt : ∫⁻ x, ENNReal.ofReal
      (((affineLatticeMeasure d v N x A).toReal - (volume A).toReal) ^ 2)
      ∂(affineQuotientMeasure (by omega : 1 ≤ d) v N) < ⊤ :=
    hlin.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable
      (fun x ↦ ((affineLatticeMeasure d v N x A).toReal - (volume A).toReal) ^ 2)
      (affineQuotientMeasure (by omega : 1 ≤ d) v N) := by
    refine ⟨(((measurable_affineLatticeMeasure_apply d v N hA_meas).ennreal_toReal.sub
      measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hlt
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin

end VarianceBound

end Dynamics
