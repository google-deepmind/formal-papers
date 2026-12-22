module

public import PaperLib.Dynamics.Circle.DenjoyTheorem
public import PaperLib.MeasureTheory.Measure.QuasiInvariantMap

import PaperLib.Dynamics.Circle.ExpandingMap
import PaperLib.Dynamics.Circle.IrrationalRotationConjugacy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Herman's Lebesgue Ergodicity Theorem and Invariant-Measure Dichotomy for Circle Diffeomorphisms

This module proves unconditionally under standard Lean axioms the Lebesgue quasi-invariance,
quasi-ergodicity, and absolute-continuity/singularity dichotomy for orientation-preserving circle
diffeomorphisms on `UnitAddCircle` ($\mathbb{S} = \mathbb{R}/\mathbb{Z}$):

1. **Quasi-invariance of Haar measure under $C^1$ circle diffeomorphisms**: every
   orientation-preserving $C^1$ circle diffeomorphism leaves `AddCircle.haarAddCircle`
   quasi-invariant (`MeasureTheory.IsQuasiInvariantUnder`).
2. **Herman's Lebesgue ergodicity theorem (Ch. VII.1.4)**: refining Lebesgue density points along
   the dynamical continued-fraction partitions $\mathcal{P}_k$ of order $q_k + q_{k+1}$ and
   applying Denjoy's bounded distortion inequality shows that every $C^2$ orientation-preserving
   circle diffeomorphism $f$ with irrational rotation number is quasi-ergodic (`QuasiErgodic`)
   with respect to `AddCircle.haarAddCircle`.
3. **Invariant-measure dichotomy and $C^\infty$ specializations**: for any circle homeomorphism
   leaving `AddCircle.haarAddCircle` quasi-invariant and quasi-ergodic, every ergodic invariant
   Borel probability measure is either mutually absolutely continuous with or mutually singular
   with `AddCircle.haarAddCircle`; by Denjoy's $C^2$ conjugacy theorem and unique ergodicity, this
   dichotomy holds unconditionally for every invariant Borel probability measure of an irrational
   $C^2$ or $C^\infty$ circle diffeomorphism (`Dynamics.SmoothCircleDiff`), accompanied by an
   explicit smooth non-Haar-preserving witness.

## Main declarations

- `Dynamics.isQuasiInvariantUnder_haarAddCircle_of_contDiff_one`: quasi-invariance of
  `AddCircle.haarAddCircle` under $C^1$ orientation-preserving circle diffeomorphisms.
- `Dynamics.ergodic_haarAddCircle_of_contDiff_two_irrational`,
  `Dynamics.ergodic_haarAddCircle_of_diff`: Herman's $C^2$ Lebesgue quasi-ergodicity theorem in
  lift and manifold forms.
- `Dynamics.equivalent_or_mutuallySingular_of_ergodic_haarAddCircle`,
  `Dynamics.equivalent_or_mutuallySingular_of_contDiff_two_irrational`: mutual absolute continuity
  versus mutual singularity dichotomy for invariant Borel probability measures.
- `Dynamics.SmoothCircleDiff.isQuasiInvariantUnder_haarAddCircle`,
  `Dynamics.SmoothCircleDiff.ergodic_haarAddCircle`,
  `Dynamics.SmoothCircleDiff.unique_invariantMeasure_and_dichotomy`,
  `Dynamics.exists_smoothCircleDiff_quasiErgodic_not_measurePreserving_haarAddCircle`:
  specializations to `Dynamics.SmoothCircleDiff` and an explicit non-Haar-preserving smooth
  witness.

## Source correspondence

- M.-R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. IHÉS 49 (1979), Ch. VII.1.4.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Theorem 12.7.1.

## References

* Philipp Kunde, *There is no complete numerical invariant for smooth conjugacy of circle
  diffeomorphisms*, arXiv:2209.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

open PaperLib.Dynamics

private lemma surjective_of_continuous_add_one {F : ℝ → ℝ} (hFc : Continuous F)
    (hper : ∀ x : ℝ, F (x + 1) = F x + 1) : Surjective F := by
  have hint : ∀ x : ℝ, ∀ k : ℤ, F (x + k) = F x + k := fun x k ↦ by
    simpa only [mul_one] using AddCircle.lift_add_int_mul hper x k
  intro y
  let m : ℤ := ⌈y - F 0⌉
  let n : ℤ := ⌊y - F 0⌋
  have h1 : F (n : ℝ) ≤ y := by
    have := hint 0 n; rw [zero_add] at this; linarith [Int.floor_le (y - F 0)]
  have h2 : y ≤ F (m : ℝ) := by
    have := hint 0 m; rw [zero_add] at this; linarith [Int.le_ceil (y - F 0)]
  have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Int.floor_le_ceil (y - F 0))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hFc.continuousOn ⟨h1, h2⟩
  exact ⟨x, hx⟩

section HermanErgodicity

private lemma haarAddCircle_eq_volume_local :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  symm
  simpa only [ENNReal.ofReal_one, one_smul] using
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

private lemma haarAddCircle_singleton_eq_zero (x : UnitAddCircle) :
    AddCircle.haarAddCircle ({x} : Set UnitAddCircle) = 0 := by
  rw [haarAddCircle_eq_volume_local, ← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp

private lemma periodic_one_add_int_local {g : ℝ → ℝ} (hg : Periodic g 1) (t : ℝ) (k : ℤ) :
    g (t + k) = g t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hg (t + (m : ℤ)), ih]
  | pred m ih =>
    have h1 := hg (t + (-(m : ℤ) - 1 : ℤ))
    have heq : t + (-(m : ℤ) - 1 : ℤ) + 1 = t + (-(m : ℤ) : ℤ) := by push_cast; ring
    rw [heq, ih] at h1; simpa [Int.cast_sub, Int.cast_neg, add_assoc] using h1.symm

private lemma pairwiseDisjoint_rot_arcs {α : ℝ} (hα : Irrational α) (k : ℕ) (u : ℝ) :
    Pairwise (Disjoint on fun j : Fin (convDen α (k + 1)) ↦
      circleIoo (u + (j : ℝ) * α) (u + (j : ℝ) * α + cfApproxDist α k)) := by
  have hlt : ∀ j₁ j₂ : Fin (convDen α (k + 1)), (j₁ : ℕ) < j₂ →
      Disjoint (circleIoo (u + (j₁ : ℝ) * α) (u + (j₁ : ℝ) * α + cfApproxDist α k))
        (circleIoo (u + (j₂ : ℝ) * α) (u + (j₂ : ℝ) * α + cfApproxDist α k)) := by
    intro j₁ j₂ hlt_j; rw [Set.disjoint_iff]; rintro w ⟨hw₁, hw₂⟩
    obtain ⟨u₁, hu₁, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hw₁
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := (mem_circleIoo_iff _ _ _).mp hw₂
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u₂ u₁).mp hu₂_eq
    let d : ℕ := (j₂ : ℕ) - (j₁ : ℕ)
    have hd_ge : 1 ≤ d := by omega
    have hd_lt : d < convDen α (k + 1) := by have := j₂.isLt; omega
    have hd_cast : (d : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by exact_mod_cast Nat.cast_sub hlt_j.le
    have habs : |(d : ℝ) * α - (m : ℝ)| < cfApproxDist α k := by
      rw [hd_cast, abs_lt]; exact ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
    have hlt_dist : Real.distInt ((d : ℝ) * α) < cfApproxDist α k :=
      (Real.distInt_le_abs_sub_int ((d : ℝ) * α) m).trans_lt habs
    exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k hd_ge hd_lt)
  intro j₁ j₂ hne; rcases lt_trichotomy (j₁ : ℕ) j₂ with h | h | h
  · exact hlt j₁ j₂ h
  · exact absurd (Fin.ext h) hne
  · exact (hlt j₂ j₁ h).symm

private lemma pairwiseDisjoint_herman_cross_arcs {α : ℝ} (hα : Irrational α) (k : ℕ) (x₀ : ℝ) :
    let D0 := cfApproxDist α k
    let D1 := cfApproxDist α (k + 1)
    let a0 : Fin (convDen α (k + 1)) → ℝ := fun j ↦
      if Even k then x₀ + (j : ℝ) * α else x₀ + (j : ℝ) * α - D0
    let b0 : Fin (convDen α (k + 1)) → ℝ := fun j ↦
      if Even k then x₀ + (j : ℝ) * α + D0 else x₀ + (j : ℝ) * α
    let a1 : Fin (convDen α k) → ℝ := fun i ↦
      if Even k then x₀ + (i : ℝ) * α - D1 else x₀ + (i : ℝ) * α
    let b1 : Fin (convDen α k) → ℝ := fun i ↦
      if Even k then x₀ + (i : ℝ) * α else x₀ + (i : ℝ) * α + D1
    Pairwise (Disjoint on fun s : Fin (convDen α (k + 1)) ⊕ Fin (convDen α k) ↦
      match s with
      | Sum.inl j => circleIoo (a0 j) (b0 j)
      | Sum.inr i => circleIoo (a1 i) (b1 i)) := by
  intro D0 D1 a0 b0 a1 b1
  have hdisj0 := pairwiseDisjoint_rot_arcs hα k (if Even k then x₀ else x₀ - D0)
  have hdisj1 := pairwiseDisjoint_rot_arcs hα (k + 1) (if Even k then x₀ - D1 else x₀)
  have harc0 : ∀ j : Fin (convDen α (k + 1)),
      circleIoo (a0 j) (b0 j) =
        circleIoo ((if Even k then x₀ else x₀ - D0) + (j : ℝ) * α)
          ((if Even k then x₀ else x₀ - D0) + (j : ℝ) * α + D0) := fun j ↦ by
    dsimp [a0, b0]
    split_ifs <;> congr 1 <;> ring
  have harc1 : ∀ i : Fin (convDen α k),
      circleIoo (a1 i) (b1 i) =
        circleIoo ((if Even k then x₀ - D1 else x₀) + (i : ℝ) * α)
          ((if Even k then x₀ - D1 else x₀) + (i : ℝ) * α + D1) := fun i ↦ by
    dsimp [a1, b1]
    split_ifs <;> congr 1 <;> ring
  have hcross : ∀ (j : Fin (convDen α (k + 1))) (i : Fin (convDen α k)),
      Disjoint (circleIoo (a0 j) (b0 j)) (circleIoo (a1 i) (b1 i)) := by
    intro j i
    rw [Set.disjoint_iff]
    rintro w ⟨hwj, hwi⟩
    obtain ⟨u₁, hu₁, rfl⟩ := (mem_circleIoo_iff _ _ _).mp hwj
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := (mem_circleIoo_iff _ _ _).mp hwi
    obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u₂ u₁).mp hu₂_eq
    have hD_lt_D0 : D1 < D0 := cfApproxDist_succ_lt hα k
    have hD0_sum_le : D0 + D1 ≤ 1 := by
      cases k with
      | zero =>
        have hrec := cfApproxDist_succ_add_mul_eq hα 0
        rw [cfApproxDistPred_zero] at hrec
        have ha1 : (1 : ℝ) ≤ (cfPartQuotNat α 1 : ℝ) := by
          exact_mod_cast one_le_cfPartQuotNat_succ hα 0
        nlinarith [cfApproxDist_nonneg α 0]
      | succ k' =>
        have hrec := cfApproxDist_add_two_add_mul_eq hα k'
        have ha2 : (1 : ℝ) ≤ (cfPartQuotNat α (k' + 2) : ℝ) := by
          exact_mod_cast one_le_cfPartQuotNat_succ hα (k' + 1)
        have hD_le1 : cfApproxDist α k' ≤ 1 :=
          (cfApproxDist_lt_one_div_convDen hα k').le.trans
            (div_le_self zero_le_one (by exact_mod_cast one_le_convDen hα (k' + 1)))
        nlinarith [cfApproxDist_nonneg α (k' + 1)]
    have h_diff_bound : ∀ (u v : ℝ) (hu0 : 0 < u) (huD : u < D0) (hv0 : 0 < v) (hvD : v < D1),
        (if Even k then ((j : ℝ) - (i : ℝ)) * α + (u + v)
          else ((j : ℝ) - (i : ℝ)) * α - (u + v)) + (m : ℝ) = 0 → False := by
      intro u v hu0 huD hv0 hvD heqm
      by_cases hij : (i : ℕ) = j
      · have hij' : (j : ℝ) - (i : ℝ) = 0 := by rw [hij, sub_self]
        rw [hij', zero_mul, zero_add] at heqm
        split_ifs at heqm with hev
        · have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
          have hm_lt : (m : ℝ) < (0 : ℝ) := by linarith
          have h1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
          have h2 : m < (0 : ℤ) := by exact_mod_cast hm_lt
          omega
        · have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith
          have hm_lt : (m : ℝ) < (1 : ℝ) := by linarith
          have h1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
          have h2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
          omega
      · rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
        · let r : ℕ := (j : ℕ) - (i : ℕ)
          have hr1 : 1 ≤ r := by omega
          have hr2 : r < convDen α (k + 1) := by have := j.isLt; omega
          let s : ℕ := convDen α (k + 1) - r
          have hs1 : 1 ≤ s := by omega
          have hs2 : s < convDen α (k + 1) := by omega
          have hr_cast : (r : ℝ) = (j : ℝ) - (i : ℝ) := by exact_mod_cast Nat.cast_sub hij_lt.le
          have hs_cast : (s : ℝ) = (convDen α (k + 1) : ℝ) - (r : ℝ) := by
            exact_mod_cast Nat.cast_sub hr2.le
          have hD1_eq := cfApproxDist_eq_neg_one_pow_mul hα (k + 1)
          rw [pow_succ] at hD1_eq
          split_ifs at heqm with hev
          · have hD1' : D1 = -((convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ)) := by
              dsimp [D1]; rw [hD1_eq, hev.neg_one_pow]; ring
            have hdiff_s : (s : ℝ) * α - ((convNum α (k + 1) + m : ℤ) : ℝ) = u + v - D1 := by
              rw [hs_cast, hr_cast]; push_cast; linarith [hD1']
            have hlt_dist : Real.distInt ((s : ℝ) * α) < D0 :=
              (Real.distInt_le_abs_sub_int ((s : ℝ) * α) (convNum α (k + 1) + m)).trans_lt
                (by rw [hdiff_s, abs_lt]; constructor <;> linarith)
            exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k hs1 hs2)
          · have hD1' : D1 = (convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ) := by
              dsimp [D1]; rw [hD1_eq, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
            have hdiff_s : (s : ℝ) * α - ((convNum α (k + 1) + m : ℤ) : ℝ) = D1 - (u + v) := by
              rw [hs_cast, hr_cast, sub_mul]; push_cast; linarith [hD1']
            have hlt_dist : Real.distInt ((s : ℝ) * α) < D0 :=
              (Real.distInt_le_abs_sub_int ((s : ℝ) * α) (convNum α (k + 1) + m)).trans_lt
                (by rw [hdiff_s, abs_lt]; constructor <;> linarith)
            exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k hs1 hs2)
        · let r : ℕ := (i : ℕ) - (j : ℕ)
          have hr1 : 1 ≤ r := by omega
          have hr2 : r < convDen α k := by have := i.isLt; omega
          have hk_pos : 1 ≤ k := by
            by_contra! hk0
            have hk_eq0 : k = 0 := by omega
            subst hk_eq0; rw [convDen_zero] at hr2; omega
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
          have hr_cast : (r : ℝ) = (i : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub hij_gt.le
          have hrec := cfApproxDist_add_two_add_mul_eq hα k'
          have ha2 : (1 : ℝ) ≤ (cfPartQuotNat α (k' + 2) : ℝ) := by
            exact_mod_cast one_le_cfPartQuotNat_succ hα (k' + 1)
          have hbound : u + v < cfApproxDist α k' := by
            have hsum_le : D0 + D1 ≤ cfApproxDist α k' := by
              dsimp [D0, D1]; nlinarith [cfApproxDist_nonneg α (k' + 1)]
            linarith
          split_ifs at heqm with hev
          · have h1 : (r : ℝ) * α - (m : ℝ) = u + v := by rw [hr_cast]; linarith
            have hlt_dist : Real.distInt ((r : ℝ) * α) < cfApproxDist α k' :=
              (Real.distInt_le_abs_sub_int ((r : ℝ) * α) m).trans_lt
                (by rw [h1, abs_of_pos (by linarith)]; exact hbound)
            exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k' hr1 (by simpa using hr2))
          · have h1 : (r : ℝ) * α - (m : ℝ) = -(u + v) := by rw [hr_cast]; linarith
            have hlt_dist : Real.distInt ((r : ℝ) * α) < cfApproxDist α k' :=
              (Real.distInt_le_abs_sub_int ((r : ℝ) * α) m).trans_lt
                (by rw [h1, abs_neg, abs_of_pos (by linarith)]; exact hbound)
            exact hlt_dist.not_ge (cfApproxDist_le_distInt_of_lt hα k' hr1 (by simpa using hr2))
    dsimp [a0, b0, a1, b1] at hu₁ hu₂
    rw [mem_Ioo] at hu₁ hu₂
    split_ifs at hu₁ hu₂ with hev
    · exact h_diff_bound (u₁ - (x₀ + (j : ℝ) * α)) (x₀ + (i : ℝ) * α - u₂)
        (by linarith [hu₁.1]) (by linarith [hu₁.2]) (by linarith [hu₂.1]) (by linarith [hu₂.2])
        (by simp only [hev, ↓reduceIte]; linarith)
    · exact h_diff_bound (x₀ + (j : ℝ) * α - u₁) (u₂ - (x₀ + (i : ℝ) * α))
        (by linarith [hu₁.1]) (by linarith [hu₁.2]) (by linarith [hu₂.1]) (by linarith [hu₂.2])
        (by simp only [hev, ↓reduceIte]; linarith)
  rintro (j₁ | i₁) (j₂ | i₂) hne
  · dsimp only [Function.onFun]; rw [harc0 j₁, harc0 j₂]
    exact hdisj0 (fun h ↦ hne (congrArg Sum.inl h))
  · exact hcross j₁ i₂
  · exact (hcross j₂ i₁).symm
  · dsimp only [Function.onFun]; rw [harc1 i₁, harc1 i₂]
    have hq_le : convDen α k ≤ convDen α (k + 2) :=
      (convDen_le_succ hα k).trans (convDen_le_succ hα (k + 1))
    have hi_ne : Fin.castLE hq_le i₁ ≠ Fin.castLE hq_le i₂ := fun h ↦
      hne (congrArg Sum.inr (Fin.castLE_injective hq_le h))
    change Disjoint
      ((fun j : Fin (convDen α (k + 2)) ↦
        circleIoo ((if Even k then x₀ - D1 else x₀) + (j : ℝ) * α)
          ((if Even k then x₀ - D1 else x₀) + (j : ℝ) * α + D1)) (Fin.castLE hq_le i₁))
      ((fun j : Fin (convDen α (k + 2)) ↦
        circleIoo ((if Even k then x₀ - D1 else x₀) + (j : ℝ) * α)
          ((if Even k then x₀ - D1 else x₀) + (j : ℝ) * α + D1)) (Fin.castLE hq_le i₂))
    exact hdisj1 hi_ne

private lemma union_circleIcc_herman_eq_univ {α : ℝ} (hα : Irrational α) (k : ℕ) (x₀ : ℝ) :
    let D0 := cfApproxDist α k
    let D1 := cfApproxDist α (k + 1)
    let a0 : Fin (convDen α (k + 1)) → ℝ := fun j ↦
      if Even k then x₀ + (j : ℝ) * α else x₀ + (j : ℝ) * α - D0
    let b0 : Fin (convDen α (k + 1)) → ℝ := fun j ↦
      if Even k then x₀ + (j : ℝ) * α + D0 else x₀ + (j : ℝ) * α
    let a1 : Fin (convDen α k) → ℝ := fun i ↦
      if Even k then x₀ + (i : ℝ) * α - D1 else x₀ + (i : ℝ) * α
    let b1 : Fin (convDen α k) → ℝ := fun i ↦
      if Even k then x₀ + (i : ℝ) * α else x₀ + (i : ℝ) * α + D1
    (⋃ s : Fin (convDen α (k + 1)) ⊕ Fin (convDen α k),
      match s with
      | Sum.inl j => circleIcc (a0 j) (b0 j)
      | Sum.inr i => circleIcc (a1 i) (b1 i)) = Set.univ := by
  intro D0 D1 a0 b0 a1 b1
  let arc : Fin (convDen α (k + 1)) ⊕ Fin (convDen α k) → Set UnitAddCircle := fun s ↦
    match s with
    | Sum.inl j => circleIoo (a0 j) (b0 j)
    | Sum.inr i => circleIoo (a1 i) (b1 i)
  let U : Set UnitAddCircle := ⋃ s, arc s
  let K : Set UnitAddCircle := ⋃ s, match s with
    | Sum.inl j => circleIcc (a0 j) (b0 j)
    | Sum.inr i => circleIcc (a1 i) (b1 i)
  have hK_cl : IsClosed K := isClosed_iUnion_of_finite fun s ↦ match s with
    | Sum.inl j => isClosed_circleIcc (a0 j) (b0 j)
    | Sum.inr i => isClosed_circleIcc (a1 i) (b1 i)
  have hU_meas : AddCircle.haarAddCircle U = 1 := by
    have hdisj : Pairwise (Disjoint on arc) :=
      pairwiseDisjoint_herman_cross_arcs hα k x₀
    have hmeas : ∀ s, MeasurableSet (arc s) := fun s ↦ match s with
      | Sum.inl _ => (isOpen_circleIoo _ _).measurableSet
      | Sum.inr _ => (isOpen_circleIoo _ _).measurableSet
    dsimp only [U]
    rw [measure_iUnion hdisj hmeas,
      tsum_fintype (L := SummationFilter.unconditional _), Fintype.sum_sum_type]
    have hD0_le1 : D0 ≤ 1 := (cfApproxDist_lt_one_div_convDen hα k).le.trans
      (div_le_self zero_le_one (by exact_mod_cast one_le_convDen hα (k + 1)))
    have hD1_le1 : D1 ≤ 1 := (cfApproxDist_lt_one_div_convDen hα (k + 1)).le.trans
      (div_le_self zero_le_one (by exact_mod_cast one_le_convDen hα (k + 2)))
    have h0 : ∑ j : Fin (convDen α (k + 1)), AddCircle.haarAddCircle (circleIoo (a0 j) (b0 j)) =
        ENNReal.ofReal ((convDen α (k + 1) : ℝ) * D0) := by
      have hterm : ∀ j : Fin (convDen α (k + 1)),
          AddCircle.haarAddCircle (circleIoo (a0 j) (b0 j)) = ENNReal.ofReal D0 := fun j ↦ by
        dsimp [a0, b0]
        split_ifs
        · rw [haarAddCircle_circleIoo (by linarith), add_sub_cancel_left]
        · rw [haarAddCircle_circleIoo (by linarith), sub_sub_cancel]
      simp [hterm, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h1 : ∑ i : Fin (convDen α k), AddCircle.haarAddCircle (circleIoo (a1 i) (b1 i)) =
        ENNReal.ofReal ((convDen α k : ℝ) * D1) := by
      have hterm : ∀ i : Fin (convDen α k),
          AddCircle.haarAddCircle (circleIoo (a1 i) (b1 i)) = ENNReal.ofReal D1 := fun i ↦ by
        dsimp [a1, b1]
        split_ifs
        · rw [haarAddCircle_circleIoo (by linarith), sub_sub_cancel]
        · rw [haarAddCircle_circleIoo (by linarith), add_sub_cancel_left]
      simp [hterm, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [h0, h1, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (cfApproxDist_nonneg α k))
      (mul_nonneg (Nat.cast_nonneg _) (cfApproxDist_nonneg α (k + 1)))]
    have hbez : (convDen α (k + 1) : ℝ) * D0 + (convDen α k : ℝ) * D1 = 1 := by
      have hdet := congrArg ((↑) : ℤ → ℝ) (convNum_sub_mul_convDen hα (by omega : 1 ≤ k + 1))
      rw [Nat.add_sub_cancel] at hdet; push_cast at hdet
      dsimp only [D0, D1]
      rw [cfApproxDist_eq_neg_one_pow_mul hα k, cfApproxDist_eq_neg_one_pow_mul hα (k + 1),
        pow_succ]
      have hlin : (convDen α (k + 1) : ℝ) *
            ((-1 : ℝ) ^ k * ((convDen α k : ℝ) * α - (convNum α k : ℝ))) +
          (convDen α k : ℝ) *
            ((-1 : ℝ) ^ k * -1 * ((convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ))) =
          (-1 : ℝ) ^ k * (-((convNum α k : ℝ) * (convDen α (k + 1) : ℝ) -
            (convDen α k : ℝ) * (convNum α (k + 1) : ℝ))) := by ring
      rw [hlin, hdet, pow_succ, ← mul_neg, neg_neg, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hbez, ENNReal.ofReal_one]
  have hUK : U ⊆ K := iUnion_mono fun s ↦ match s with
    | Sum.inl j => circleIoo_subset_circleIcc (a0 j) (b0 j)
    | Sum.inr i => circleIoo_subset_circleIcc (a1 i) (b1 i)
  have hKc_zero : AddCircle.haarAddCircle Kᶜ = 0 := by
    have hK_one : AddCircle.haarAddCircle K = 1 :=
      le_antisymm ((measure_mono (subset_univ K)).trans_eq measure_univ)
        (hU_meas ▸ measure_mono hUK)
    rw [measure_compl hK_cl.measurableSet (measure_ne_top _ _), measure_univ, hK_one, tsub_self]
  have hKc_empty : Kᶜ = ∅ := hK_cl.isOpen_compl.eq_empty_of_measure_zero
    (haarAddCircle_eq_volume_local ▸ hKc_zero)
  exact compl_empty_iff.mp hKc_empty

private lemma volume_inter_circleIoo_eq {A : Set UnitAddCircle} (hAm : MeasurableSet A)
    {a b : ℝ} (hba : b - a ≤ 1) :
    AddCircle.haarAddCircle (Aᶜ ∩ circleIoo a b) =
      volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ) ∩ Ioo a b) := by
  rw [haarAddCircle_eq_volume_local,
    AddCircle.add_projection_respects_measure (1 : ℝ) a
      (hAm.compl.inter (isOpen_circleIoo a b).measurableSet)]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (Aᶜ ∩ circleIoo a b) ∩ Ioc a (a + 1) =
      (((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ) ∩ Ioo a b := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_circleIoo_iff, mem_Ioc, mem_Ioo]
    refine ⟨fun ⟨⟨hxA, ⟨y, hy, hyx⟩⟩, hx1, hx2⟩ ↦ ⟨hxA, ?_⟩,
      fun ⟨hxA, hax, hxb⟩ ↦ ⟨⟨hxA, ⟨x, ⟨hax, hxb⟩, rfl⟩⟩, hax, hxb.le.trans (by linarith)⟩⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y x).mp hyx
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hy.1, hx2] : (-1 : ℝ) < k)
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith [hy.2, hx1] : (k : ℝ) < 1)
    obtain rfl : k = 0 := by omega
    rw [Int.cast_zero] at hk
    have hy_eq : y = x := sub_eq_zero.mp hk
    rwa [← hy_eq]
  rw [hpre]

private lemma image_Ioo_of_strictMono_surjective {g : ℝ → ℝ} (hsm : StrictMono g)
    (hsurj : Surjective g) (a b : ℝ) : g '' Ioo a b = Ioo (g a) (g b) := by
  ext y
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hsm hx.1, hsm hx.2⟩, fun hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, ⟨hsm.lt_iff_lt.mp hy.1, hsm.lt_iff_lt.mp hy.2⟩, rfl⟩

private lemma volume_inter_iterate_image_le_distortion {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 2 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) {A : Set UnitAddCircle} (hAm : MeasurableSet A)
    (hA : f ⁻¹' A = A) {c d : ℝ} (hcd : c < d) (N : ℕ)
    (hsum : ∑ j ∈ Finset.range N, (F^[j] d - F^[j] c) ≤ 1) (j : ℕ) (hj : j < N) :
    (volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ) ∩ (F^[j] '' Ioo c d))).toReal ≤
      Real.exp (denjoyDistortionConst F) *
        ((volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ) ∩ Ioo c d)).toReal /
          (volume (Ioo c d)).toReal) *
        (volume (F^[j] '' Ioo c d)).toReal := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hdFj : ∀ x : ℝ, HasDerivAt (F^[j]) (deriv (F^[j]) x) x := fun x ↦ by
    have h := hasDerivAt_iterate_of_contDiff_two hF j x
    rwa [← h.deriv] at h
  have hcont_d : Continuous (deriv (F^[j])) := by
    have heq : deriv (F^[j]) = fun x ↦ ∏ r ∈ Finset.range j, deriv F (F^[r] x) :=
      funext fun x ↦ (hasDerivAt_iterate_of_contDiff_two hF j x).deriv
    rw [heq]
    have hprod_cont : ∀ m : ℕ, Continuous (fun x ↦ ∏ r ∈ Finset.range m, deriv F (F^[r] x)) :=
      fun m ↦ by
        induction m with
        | zero => simp [continuous_const]
        | succ r ih =>
          have hstep : (fun x ↦ ∏ s ∈ Finset.range (r + 1), deriv F (F^[s] x)) =
              fun x ↦ (∏ s ∈ Finset.range r, deriv F (F^[s] x)) * deriv F (F^[r] x) :=
            funext fun x ↦ Finset.prod_range_succ _ r
          rw [hstep]
          exact ih.mul ((hF.continuous_deriv (by simp)).comp (hF.continuous.iterate r))
    exact hprod_cont j
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, left_mem_Icc.mpr hcd.le⟩
    hcont_d.continuousOn
  let m : ℝ := deriv (F^[j]) y₀
  have hm_pos : 0 < m := deriv_iterate_pos_of_contDiff_two hF hderiv j y₀
  have hsum_j : ∑ r ∈ Finset.range j, (F^[r] d - F^[r] c) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le) fun r _ _ ↦
      sub_nonneg.mpr ((StrictMono.iterate hsm r).monotone hcd.le)).trans hsum
  have hdist_ub : ∀ x ∈ Ioo c d, deriv (F^[j]) x ≤ Real.exp (denjoyDistortionConst F) * m := by
    intro x hx
    have hbd := denjoy_distortion_bound hF hFL.map_add_one hderiv j hsum_j
      (Ioo_subset_Icc_self hx) hy₀_mem
    rw [mul_one] at hbd
    exact (div_le_iff₀ hm_pos).mp hbd
  let A_lift : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ
  have hA_lift_meas : MeasurableSet A_lift :=
    hAm.compl.preimage (AddCircle.continuous_mk' 1).measurable
  have hF_inv_A : F ⁻¹' A_lift = A_lift := by
    ext x
    change (F x : UnitAddCircle) ∉ A ↔ (x : UnitAddCircle) ∉ A
    rw [hFL.toIsCircleMapLift.semiconj x]
    exact not_congr (by rw [← mem_preimage, hA])
  have hFn_inv_A : ∀ n : ℕ, (F^[n]) ⁻¹' A_lift = A_lift := fun n ↦ by
    induction n with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ', preimage_comp, hF_inv_A, ih]
  have hFj_inv_A : (F^[j]) ⁻¹' A_lift = A_lift := hFn_inv_A j
  have hcov : ((volume.restrict (Ioo c d)).withDensity fun x ↦ ENNReal.ofReal (deriv (F^[j]) x)).map
      (F^[j]) = volume.restrict (F^[j] '' Ioo c d) := by
    have hmap := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar (s := Ioo c d) volume
      measurableSet_Ioo.nullMeasurableSet
      (fun x _ ↦ (hdFj x).hasFDerivAt.hasFDerivWithinAt)
      (hsm.iterate j).injective.injOn
    have hdet : (fun x ↦ ENNReal.ofReal
        |(ContinuousLinearMap.toSpanSingleton ℝ (deriv (F^[j]) x)).det|) =
        fun x ↦ ENNReal.ofReal (deriv (F^[j]) x) := funext fun x ↦ by
      simp [abs_of_pos (deriv_iterate_pos_of_contDiff_two hF hderiv j x)]
    rwa [hdet] at hmap
  have hFj_meas : Measurable (F^[j]) := (hF.continuous.iterate j).measurable
  have hvol_img : ENNReal.ofReal m * volume (Ioo c d) ≤ volume (F^[j] '' Ioo c d) := by
    have h1 : (volume.restrict (F^[j] '' Ioo c d)) Set.univ = volume (F^[j] '' Ioo c d) := by simp
    rw [← h1, ← hcov, Measure.map_apply hFj_meas MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, restrict_univ]
    calc
      ENNReal.ofReal m * volume (Ioo c d) = ∫⁻ _ in Ioo c d, ENNReal.ofReal m ∂volume := by simp
      _ ≤ ∫⁻ x in Ioo c d, ENNReal.ofReal (deriv (F^[j]) x) ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact ENNReal.ofReal_le_ofReal (hy₀_min (Ioo_subset_Icc_self hx))
  have hvol_inter : volume (A_lift ∩ (F^[j] '' Ioo c d)) ≤
      ENNReal.ofReal (Real.exp (denjoyDistortionConst F) * m) * volume (A_lift ∩ Ioo c d) := by
    have h1 : (volume.restrict (F^[j] '' Ioo c d)) A_lift =
        volume (A_lift ∩ (F^[j] '' Ioo c d)) := by
      rw [Measure.restrict_apply hA_lift_meas]
    rw [← h1, ← hcov, Measure.map_apply hFj_meas hA_lift_meas,
      withDensity_apply _ (hFj_meas hA_lift_meas), hFj_inv_A,
      Measure.restrict_restrict hA_lift_meas]
    calc
      ∫⁻ x in A_lift ∩ Ioo c d, ENNReal.ofReal (deriv (F^[j]) x) ∂volume
          ≤ ∫⁻ _ in A_lift ∩ Ioo c d,
              ENNReal.ofReal (Real.exp (denjoyDistortionConst F) * m) ∂volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hA_lift_meas.inter measurableSet_Ioo)] with x hx
        exact ENNReal.ofReal_le_ofReal (hdist_ub x hx.2)
      _ = ENNReal.ofReal (Real.exp (denjoyDistortionConst F) * m) * volume (A_lift ∩ Ioo c d) := by
        simp
  have hIoo_pos : 0 < (volume (Ioo c d)).toReal := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]
    exact sub_pos.mpr hcd
  have hbij_F : Surjective F := surjective_of_continuous_add_one hF.continuous hFL.map_add_one
  have hfin_img : volume (F^[j] '' Ioo c d) ≠ (∞ : ℝ≥0∞) := by
    have heq : F^[j] '' Ioo c d = Ioo (F^[j] c) (F^[j] d) :=
      image_Ioo_of_strictMono_surjective (hsm.iterate j) (hbij_F.iterate j) c d
    rw [heq, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hfin_inter : volume (A_lift ∩ Ioo c d) ≠ (∞ : ℝ≥0∞) :=
    measure_ne_top_of_subset inter_subset_right
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hr1 : (volume (A_lift ∩ (F^[j] '' Ioo c d))).toReal ≤
      Real.exp (denjoyDistortionConst F) * m * (volume (A_lift ∩ Ioo c d)).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_inter) hvol_inter
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hr2 : m * (volume (Ioo c d)).toReal ≤ (volume (F^[j] '' Ioo c d)).toReal := by
    have h := ENNReal.toReal_mono hfin_img hvol_img
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_pos.le] at h
  calc
    (volume (A_lift ∩ (F^[j] '' Ioo c d))).toReal
        ≤ Real.exp (denjoyDistortionConst F) * m * (volume (A_lift ∩ Ioo c d)).toReal := hr1
    _ = Real.exp (denjoyDistortionConst F) *
          ((volume (A_lift ∩ Ioo c d)).toReal / (volume (Ioo c d)).toReal) *
          (m * (volume (Ioo c d)).toReal) := by
        field_simp [hIoo_pos.ne']
    _ ≤ Real.exp (denjoyDistortionConst F) *
          ((volume (A_lift ∩ Ioo c d)).toReal / (volume (Ioo c d)).toReal) *
          (volume (F^[j] '' Ioo c d)).toReal := by
        exact mul_le_mul_of_nonneg_left hr2 (by positivity)

/-- Every $C^1$ orientation-preserving circle diffeomorphism leaves `AddCircle.haarAddCircle`
quasi-invariant (`MeasureTheory.IsQuasiInvariantUnder`). -/
theorem isQuasiInvariantUnder_haarAddCircle_of_contDiff_one {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 1 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) :
    IsQuasiInvariantUnder AddCircle.haarAddCircle f := by
  have hcont_d : Continuous (deriv F) := hF.continuous_deriv_one
  have hper_d : Periodic (deriv F) 1 := by
    simpa only [iteratedDeriv_one] using
      periodic_iteratedDeriv_of_add_const (F := F) (c := 1) hFL.map_add_one (i := 1) le_rfl
  obtain ⟨x_min, -, hx_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont_d.continuousOn
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont_d.continuousOn
  have hc_pos : 0 < deriv F x_min := hderiv x_min
  have h_bounds : ∀ x : ℝ, deriv F x_min ≤ deriv F x ∧ deriv F x ≤ deriv F x_max := fun x ↦ by
    have hsplit : x = Int.fract x + (⌊x⌋ : ℤ) := by rw [Int.fract]; ring
    have hfx : deriv F x = deriv F (Int.fract x) := by
      nth_rw 1 [hsplit]
      exact periodic_one_add_int_local hper_d (Int.fract x) ⌊x⌋
    have hf_mem : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    rw [hfx]
    exact ⟨hx_min hf_mem, hx_max hf_mem⟩
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hsem_symm : ∀ x : ℝ, f (x : UnitAddCircle) = (F x : UnitAddCircle) :=
    fun x ↦ (hFL.toIsCircleMapLift.semiconj x).symm
  have hf_le : AddCircle.haarAddCircle.map f ≤
      (ENNReal.ofReal (deriv F x_min))⁻¹ • AddCircle.haarAddCircle :=
    AddCircle.map_haarAddCircle_le_of_lift (T := (1 : ℝ)) (φ := f) (F := F) (F' := deriv F)
      (fun x ↦ (hdiff x).hasDerivAt) hFL.map_add_one hsem_symm
      hc_pos (fun x ↦ (h_bounds x).1)
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hFL.map_add_one x⟩
  have hbij : Bijective F_lift :=
    ⟨hsm.injective, surjective_of_continuous_add_one hF.continuous hFL.map_add_one⟩
  let f_homeo : UnitAddCircle ≃ₜ UnitAddCircle := F_lift.toHomeomorphOfBijective hbij
  have hf_eq : ⇑f_homeo = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [F_lift.coe_toHomeomorphOfBijective, CircleDeg1Lift.toCircle_coe]
    exact hFL.toIsCircleMapLift.semiconj x
  have hleft : LeftInverse f_homeo.symm f :=
    fun z ↦ by rw [← hf_eq]; exact f_homeo.symm_apply_apply z
  have hle_map : AddCircle.haarAddCircle.map f_homeo.symm ≤
      ENNReal.ofReal (deriv F x_max) • AddCircle.haarAddCircle :=
    AddCircle.map_haarAddCircle_le_of_lift_of_leftInverse (T := (1 : ℝ)) (φ := f) (F := F)
      (F' := deriv F) (fun x ↦ (hdiff x).hasDerivAt) hFL.map_add_one
      hsem_symm (fun x ↦ (h_bounds x).2) hleft
  have hf_meas : Measurable f := hf_eq ▸ f_homeo.continuous.measurable
  have hle_map' : AddCircle.haarAddCircle ≤
      ENNReal.ofReal (deriv F x_max) • AddCircle.haarAddCircle.map f := by
    have hmap := Measure.map_mono hle_map hf_meas
    rw [Measure.map_map hf_meas f_homeo.symm.continuous.measurable,
      Measure.map_smul _ hf_meas.aemeasurable] at hmap
    have hcomp : f ∘ ⇑f_homeo.symm = id := funext fun z ↦ by
      change f (f_homeo.symm z) = z; rw [← hf_eq, f_homeo.apply_symm_apply]
    rwa [hcomp, Measure.map_id] at hmap
  refine ⟨hf_meas, ?_, Measure.absolutelyContinuous_of_le_smul hf_le⟩
  exact (Measure.absolutelyContinuous_of_le hle_map').trans
    (Measure.absolutelyContinuous_of_le_smul le_rfl)

/-- **Herman's Lebesgue ergodicity theorem (Ch. VII.1.4)**: every $C^2$ orientation-preserving
circle diffeomorphism $f : \mathbb{S} \to \mathbb{S}$ with irrational rotation number is
quasi-ergodic (`QuasiErgodic`) with respect to `AddCircle.haarAddCircle`; in particular, every
null-measurable $f$-invariant subset of $\mathbb{S}$ has Haar measure $0$ or $1$. -/
theorem ergodic_haarAddCircle_of_contDiff_two_irrational {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 2 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (hα : Irrational (circleRotationNumber f)) :
    QuasiErgodic f AddCircle.haarAddCircle := by
  have hqi := isQuasiInvariantUnder_haarAddCircle_of_contDiff_one
    (hF.of_le (by simp)) hFL hderiv
  refine QuasiErgodic.of_preimage_eq_of_measurable hqi.measurable hqi.quasiMeasurePreserving
    fun A hAm hA ↦ eventuallyEmptyOrUniv_iff'.mpr ?_
  by_cases hA_zero : AddCircle.haarAddCircle A = 0
  · exact Or.inl (ae_eq_empty.mpr hA_zero)
  refine Or.inr (ae_eq_univ.mpr ?_)
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  have hper := hFL.map_add_one
  have hsem : ∀ x : ℝ, (F x : UnitAddCircle) = f (x : UnitAddCircle) :=
    fun x ↦ hFL.toIsCircleMapLift.semiconj x
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hper x⟩
  have hbij_F : Surjective F := surjective_of_continuous_add_one hF.continuous hper
  have heq_f : F_lift.toCircle = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [CircleDeg1Lift.toCircle_coe]; exact hsem x
  have hτ : Irrational F_lift.translationNumber := by
    have hbij_lift : Bijective F_lift := ⟨hsm.injective, hbij_F⟩
    have hrot : circleRotationNumber f = Int.fract F_lift.translationNumber := by
      rw [← heq_f]; exact F_lift.circleRotationNumber_toCircle hbij_lift
    rw [hrot, Int.fract] at hα
    simpa only [sub_add_cancel] using hα.add_intCast ⌊F_lift.translationNumber⌋
  let α := F_lift.translationNumber
  let H := F_lift.poincareSemiconjLift
  have hH_sm : StrictMono ⇑H := strictMono_poincareSemiconjLift_of_contDiff_two hF hFL hderiv hα
  have hH_cont : Continuous ⇑H := F_lift.continuous_poincareSemiconjLift_of_irrational hτ
  have hH_bij : Bijective ⇑H := ⟨hH_sm.injective, H.continuous_iff_surjective.mp hH_cont⟩
  let H_homeo : ℝ ≃ₜ ℝ := (hH_sm.orderIsoOfSurjective H hH_bij.2).toHomeomorph
  let H_inv : ℝ → ℝ := ⇑H_homeo.symm
  have hH_inv_coe : ∀ y : ℝ, H (H_inv y) = y := fun y ↦ H_homeo.apply_symm_apply y
  have hH_coe_inv : ∀ x : ℝ, H_inv (H x) = x := fun x ↦ H_homeo.symm_apply_apply x
  have hH_inv_sm : StrictMono H_inv := fun u v huv ↦ by
    by_contra hle
    have hle' := hH_sm.monotone (not_lt.mp hle)
    rw [hH_inv_coe u, hH_inv_coe v] at hle'
    exact huv.not_ge hle'
  let h : UnitAddCircle ≃ₜ UnitAddCircle := H.toHomeomorphOfBijective hH_bij
  have h_coe_inv : ∀ y : ℝ, h.symm (y : UnitAddCircle) = (H_inv y : UnitAddCircle) := fun y ↦ by
    apply h.injective
    rw [h.apply_symm_apply, H.coe_toHomeomorphOfBijective, H.toCircle_coe, hH_inv_coe]
  let A_lift : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' A
  let A_compl_lift : Set ℝ := ((↑) : ℝ → UnitAddCircle) ⁻¹' Aᶜ
  have hA_Ioc_pos : 0 < (volume.restrict A_lift) (Ioc 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_comm]
    have hvol : volume (A_lift ∩ Ioc 0 1) = AddCircle.haarAddCircle A := by
      rw [haarAddCircle_eq_volume_local,
        AddCircle.add_projection_respects_measure (1 : ℝ) 0 hAm]
      simp [A_lift]
    rw [hvol]
    exact pos_iff_ne_zero.mpr hA_zero
  have h_bes := Besicovitch.ae_tendsto_measure_inter_div volume A_lift
  have hex_x₀ : ∃ x₀ ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun r ↦ volume (A_lift ∩ closedBall x₀ r) / volume (closedBall x₀ r))
        (𝓝[>] 0) (𝓝 1) := by
    by_contra hnot
    push Not at hnot
    have hsub : Ioc (0 : ℝ) 1 ⊆
        {x : ℝ | ¬ Tendsto (fun r ↦ volume (A_lift ∩ closedBall x r) / volume (closedBall x r))
          (𝓝[>] 0) (𝓝 1)} := fun x hx ↦ hnot x hx
    have hzero : (volume.restrict A_lift) (Ioc (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (ae_iff.mp h_bes)
    exact hA_Ioc_pos.ne' hzero
  obtain ⟨x₀, -, hx₀_dens⟩ := hex_x₀
  have hx₀_compl : Tendsto (fun r ↦ (volume (A_compl_lift ∩ closedBall x₀ r)).toReal /
      (volume (closedBall x₀ r)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hA_meas : MeasurableSet A_lift := hAm.preimage (AddCircle.continuous_mk' 1).measurable
    have h_ratio_real : Tendsto (fun r ↦ (volume (A_lift ∩ closedBall x₀ r)).toReal /
        (volume (closedBall x₀ r)).toReal) (𝓝[>] 0) (𝓝 1) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hx₀_dens
      simp only [ENNReal.toReal_one] at h1
      refine h1.congr' (Eventually.of_forall fun r ↦ by simp [ENNReal.toReal_div])
    have h_sum_one : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (volume (A_compl_lift ∩ closedBall x₀ r)).toReal / (volume (closedBall x₀ r)).toReal =
          1 - (volume (A_lift ∩ closedBall x₀ r)).toReal / (volume (closedBall x₀ r)).toReal := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hcb_fin : volume (closedBall x₀ r) ≠ (∞ : ℝ≥0∞) := by
        rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
      have hcb_pos : 0 < (volume (closedBall x₀ r)).toReal := by
        rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
        linarith
      have hadd : volume (A_lift ∩ closedBall x₀ r) + volume (A_compl_lift ∩ closedBall x₀ r) =
          volume (closedBall x₀ r) := by
        have hc : A_compl_lift = A_liftᶜ := rfl
        rw [hc, inter_comm A_lift, inter_comm A_liftᶜ,
          ← measure_inter_add_sdiff (closedBall x₀ r) hA_meas]
        simp [sdiff_eq_compl_inter, inter_comm]
      have hadd_real : (volume (A_lift ∩ closedBall x₀ r)).toReal +
          (volume (A_compl_lift ∩ closedBall x₀ r)).toReal = (volume (closedBall x₀ r)).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_right hcb_fin)
          (measure_ne_top_of_subset inter_subset_right hcb_fin), hadd]
      field_simp [hcb_pos.ne']
      linarith
    simpa only [sub_self] using
      (tendsto_const_nhds.sub h_ratio_real).congr' (Filter.EventuallyEq.symm h_sum_one)
  have h_iter_H : ∀ n : ℕ, ∀ z : ℝ, H (F^[n] z) = (n : ℝ) * α + H z := fun n z ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply']
      change F_lift.poincareSemiconjLift (F_lift (F^[m] z)) = _
      rw [F_lift.poincareSemiconjLift_apply_map,
        show F_lift.poincareSemiconjLift (F^[m] z) = H (F^[m] z) from rfl,
        ih, Nat.cast_add, Nat.cast_one]
      ring
  have hmain_bound : ∀ k : ℕ,
      let q0 := convDen α k
      let p0 := convNum α k
      let q1 := convDen α (k + 1)
      let p1 := convNum α (k + 1)
      let xI := F^[q0] x₀ - (p0 : ℝ)
      let xJ := F^[q1] x₀ - (p1 : ℝ)
      let I0 := Ioo (min x₀ xI) (max x₀ xI)
      let J0 := Ioo (min x₀ xJ) (max x₀ xJ)
      (AddCircle.haarAddCircle Aᶜ).toReal ≤ Real.exp (denjoyDistortionConst F) *
        max ((volume (A_compl_lift ∩ I0)).toReal / (volume I0).toReal)
          ((volume (A_compl_lift ∩ J0)).toReal / (volume J0).toReal) := by
    intro k q0 p0 q1 p1 xI xJ I0 J0
    have hH_xI : H xI = H x₀ + (q0 : ℝ) * α - (p0 : ℝ) := by
      dsimp [xI]; rw [H.map_sub_int, h_iter_H q0 x₀]; ring
    have hH_xJ : H xJ = H x₀ + (q1 : ℝ) * α - (p1 : ℝ) := by
      dsimp [xJ]; rw [H.map_sub_int, h_iter_H q1 x₀]; ring
    let D0 := cfApproxDist α k
    let D1 := cfApproxDist α (k + 1)
    let a0 : Fin q1 → ℝ := fun j ↦
      if Even k then H x₀ + (j : ℝ) * α else H x₀ + (j : ℝ) * α - D0
    let b0 : Fin q1 → ℝ := fun j ↦
      if Even k then H x₀ + (j : ℝ) * α + D0 else H x₀ + (j : ℝ) * α
    let a1 : Fin q0 → ℝ := fun i ↦
      if Even k then H x₀ + (i : ℝ) * α - D1 else H x₀ + (i : ℝ) * α
    let b1 : Fin q0 → ℝ := fun i ↦
      if Even k then H x₀ + (i : ℝ) * α else H x₀ + (i : ℝ) * α + D1
    have hD0_pos : 0 < D0 := cfApproxDist_pos hτ k
    have hD1_pos : 0 < D1 := cfApproxDist_pos hτ (k + 1)
    have hD0_lt1 : D0 < 1 := (cfApproxDist_lt_one_div_convDen hτ k).trans_le
      (div_le_self zero_le_one (by exact_mod_cast one_le_convDen hτ (k + 1)))
    have hD1_lt1 : D1 < 1 := (cfApproxDist_lt_one_div_convDen hτ (k + 1)).trans_le
      (div_le_self zero_le_one (by exact_mod_cast one_le_convDen hτ (k + 2)))
    have hxI_ends : ∀ j : ℕ, H_inv (if Even k then H x₀ + (j : ℝ) * α
          else H x₀ + (j : ℝ) * α - D0) = F^[j] (min x₀ xI) ∧
        H_inv (if Even k then H x₀ + (j : ℝ) * α + D0
          else H x₀ + (j : ℝ) * α) = F^[j] (max x₀ xI) := fun j ↦ by
      have hD0_eq := cfApproxDist_eq_neg_one_pow_mul hτ k
      split_ifs with hev
      · have hdiff : (q0 : ℝ) * α - (p0 : ℝ) = D0 := by
          dsimp [D0]; rw [hD0_eq, hev.neg_one_pow, one_mul]
        have hlt : x₀ < xI := hH_sm.lt_iff_lt.mp (by linarith [hH_xI, hD0_pos])
        rw [min_eq_left hlt.le, max_eq_right hlt.le]
        refine ⟨by rw [add_comm (H x₀), ← h_iter_H j x₀, hH_coe_inv], ?_⟩
        rw [show H x₀ + (j : ℝ) * α + D0 = (j : ℝ) * α + H xI by linarith [hH_xI],
          ← h_iter_H j xI, hH_coe_inv]
      · have hdiff : (q0 : ℝ) * α - (p0 : ℝ) = -D0 := by
          dsimp [D0]; rw [hD0_eq, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
        have hlt : xI < x₀ := hH_sm.lt_iff_lt.mp (by linarith [hH_xI, hD0_pos])
        rw [min_eq_right hlt.le, max_eq_left hlt.le]
        refine ⟨?_, by rw [add_comm (H x₀), ← h_iter_H j x₀, hH_coe_inv]⟩
        rw [show H x₀ + (j : ℝ) * α - D0 = (j : ℝ) * α + H xI by linarith [hH_xI],
          ← h_iter_H j xI, hH_coe_inv]
    have hxJ_ends : ∀ i : ℕ, H_inv (if Even k then H x₀ + (i : ℝ) * α - D1
          else H x₀ + (i : ℝ) * α) = F^[i] (min x₀ xJ) ∧
        H_inv (if Even k then H x₀ + (i : ℝ) * α
          else H x₀ + (i : ℝ) * α + D1) = F^[i] (max x₀ xJ) := fun i ↦ by
      have hD1_eq := cfApproxDist_eq_neg_one_pow_mul hτ (k + 1)
      rw [pow_succ] at hD1_eq
      split_ifs with hev
      · have hdiff : (q1 : ℝ) * α - (p1 : ℝ) = -D1 := by
          dsimp [D1]; rw [hD1_eq, hev.neg_one_pow]; ring
        have hlt : xJ < x₀ := hH_sm.lt_iff_lt.mp (by linarith [hH_xJ, hD1_pos])
        rw [min_eq_right hlt.le, max_eq_left hlt.le]
        refine ⟨?_, by rw [add_comm (H x₀), ← h_iter_H i x₀, hH_coe_inv]⟩
        rw [show H x₀ + (i : ℝ) * α - D1 = (i : ℝ) * α + H xJ by linarith [hH_xJ],
          ← h_iter_H i xJ, hH_coe_inv]
      · have hdiff : (q1 : ℝ) * α - (p1 : ℝ) = D1 := by
          dsimp [D1]; rw [hD1_eq, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring
        have hlt : x₀ < xJ := hH_sm.lt_iff_lt.mp (by linarith [hH_xJ, hD1_pos])
        rw [min_eq_left hlt.le, max_eq_right hlt.le]
        refine ⟨by rw [add_comm (H x₀), ← h_iter_H i x₀, hH_coe_inv], ?_⟩
        rw [show H x₀ + (i : ℝ) * α + D1 = (i : ℝ) * α + H xJ by linarith [hH_xJ],
          ← h_iter_H i xJ, hH_coe_inv]
    have hI0_lt : min x₀ xI < max x₀ xI := by
      have hne : x₀ ≠ xI := fun heq ↦ by
        have h1 := congrArg H heq
        have : |(q0 : ℝ) * α - (p0 : ℝ)| = 0 := by
          rw [show (q0 : ℝ) * α - (p0 : ℝ) = 0 by linarith [hH_xI]]; simp
        rw [← cfApproxDist_def] at this; linarith
      exact min_lt_max.mpr hne
    have hJ0_lt : min x₀ xJ < max x₀ xJ := by
      have hne : x₀ ≠ xJ := fun heq ↦ by
        have h1 := congrArg H heq
        have : |(q1 : ℝ) * α - (p1 : ℝ)| = 0 := by
          rw [show (q1 : ℝ) * α - (p1 : ℝ) = 0 by linarith [hH_xJ]]; simp
        rw [← cfApproxDist_def] at this; linarith
      exact min_lt_max.mpr hne
    have hP_img_I : ∀ j : Fin q1, h.symm '' circleIoo (a0 j) (b0 j) =
        circleIoo (F^[j] (min x₀ xI)) (F^[j] (max x₀ xI)) := fun j ↦ by
      rw [circleIoo_def, circleIoo_def, ← image_comp]
      have hcomp : (⇑h.symm ∘ (↑)) = ((↑) : ℝ → UnitAddCircle) ∘ H_inv := funext h_coe_inv
      rw [hcomp, image_comp,
        image_Ioo_of_strictMono_surjective hH_inv_sm H_homeo.symm.surjective,
        (hxI_ends j).1, (hxI_ends j).2]
    have hP_img_J : ∀ i : Fin q0, h.symm '' circleIoo (a1 i) (b1 i) =
        circleIoo (F^[i] (min x₀ xJ)) (F^[i] (max x₀ xJ)) := fun i ↦ by
      rw [circleIoo_def, circleIoo_def, ← image_comp]
      have hcomp : (⇑h.symm ∘ (↑)) = ((↑) : ℝ → UnitAddCircle) ∘ H_inv := funext h_coe_inv
      rw [hcomp, image_comp,
        image_Ioo_of_strictMono_surjective hH_inv_sm H_homeo.symm.surjective,
        (hxJ_ends i).1, (hxJ_ends i).2]
    let u_end : Fin q1 ⊕ Fin q0 → ℝ := fun s ↦ match s with
      | Sum.inl j => F^[j] (min x₀ xI)
      | Sum.inr i => F^[i] (min x₀ xJ)
    let v_end : Fin q1 ⊕ Fin q0 → ℝ := fun s ↦ match s with
      | Sum.inl j => F^[j] (max x₀ xI)
      | Sum.inr i => F^[i] (max x₀ xJ)
    let P_open : Fin q1 ⊕ Fin q0 → Set UnitAddCircle := fun s ↦ circleIoo (u_end s) (v_end s)
    have hdisj_P : Pairwise (Disjoint on P_open) := by
      intro s₁ s₂ hne
      have hd := (pairwiseDisjoint_herman_cross_arcs hτ k (H x₀)) hne
      dsimp only [Function.onFun] at hd ⊢
      have himg : ∀ s : Fin q1 ⊕ Fin q0, P_open s = h.symm '' (match s with
          | Sum.inl j => circleIoo (a0 j) (b0 j)
          | Sum.inr i => circleIoo (a1 i) (b1 i)) := fun s ↦ match s with
        | Sum.inl j => (hP_img_I j).symm
        | Sum.inr i => (hP_img_J i).symm
      rw [himg s₁, himg s₂, Set.disjoint_iff]
      rw [Set.disjoint_iff] at hd
      rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      apply @hd x
      refine ⟨?_, ?_⟩
      · cases s₁ <;> [dsimp [a0, b0, D0, α] at hx; dsimp [a1, b1, D1, α] at hx] <;> convert hx
      · have hy' := h.symm.injective hyx ▸ hy
        cases s₂ <;> [dsimp [a0, b0, D0, α] at hy'; dsimp [a1, b1, D1, α] at hy'] <;> convert hy'
    have hlen_lt_one : ∀ s : Fin q1 ⊕ Fin q0, v_end s - u_end s ≤ 1 := fun s ↦ by
      have hsub_lt : ∀ {u v : ℝ}, u ≤ v → H v - H u < 1 → ∀ n : ℕ, F^[n] v - F^[n] u ≤ 1 := by
        intro u v huv hHuv n
        by_contra! hgt
        have hm := H.monotone (by linarith : F^[n] u + 1 ≤ F^[n] v)
        rw [H.map_add_one, h_iter_H n u, h_iter_H n v] at hm
        linarith
      cases s with
      | inl j =>
        refine hsub_lt hI0_lt.le ?_ j
        rcases le_total x₀ xI with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          have : H xI - H x₀ ≤ |H xI - H x₀| := le_abs_self _
          have habs : |H xI - H x₀| = D0 := by
            rw [show H xI - H x₀ = (convDen α k : ℝ) * α - (convNum α k : ℝ) by
              dsimp [q0, p0] at hH_xI; linarith, ← cfApproxDist_def]
          linarith
        · rw [min_eq_right hle, max_eq_left hle]
          have : H x₀ - H xI ≤ |H xI - H x₀| := by rw [abs_sub_comm]; exact le_abs_self _
          have habs : |H xI - H x₀| = D0 := by
            rw [show H xI - H x₀ = (convDen α k : ℝ) * α - (convNum α k : ℝ) by
              dsimp [q0, p0] at hH_xI; linarith, ← cfApproxDist_def]
          linarith
      | inr i =>
        refine hsub_lt hJ0_lt.le ?_ i
        rcases le_total x₀ xJ with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          have : H xJ - H x₀ ≤ |H xJ - H x₀| := le_abs_self _
          have habs : |H xJ - H x₀| = D1 := by
            rw [show H xJ - H x₀ = (convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ) by
              dsimp [q1, p1] at hH_xJ; linarith, ← cfApproxDist_def]
          linarith
        · rw [min_eq_right hle, max_eq_left hle]
          have : H x₀ - H xJ ≤ |H xJ - H x₀| := by rw [abs_sub_comm]; exact le_abs_self _
          have habs : |H xJ - H x₀| = D1 := by
            rw [show H xJ - H x₀ = (convDen α (k + 1) : ℝ) * α - (convNum α (k + 1) : ℝ) by
              dsimp [q1, p1] at hH_xJ; linarith, ← cfApproxDist_def]
          linarith
    have huv_le : ∀ s : Fin q1 ⊕ Fin q0, u_end s ≤ v_end s := fun s ↦ match s with
      | Sum.inl j => (hsm.monotone.iterate j) hI0_lt.le
      | Sum.inr i => (hsm.monotone.iterate i) hJ0_lt.le
    have hsum_all : ∑ s : Fin q1 ⊕ Fin q0, (v_end s - u_end s) ≤ 1 :=
      sum_length_le_one_of_pairwiseDisjoint_circleIoo huv_le hlen_lt_one hdisj_P
    rw [Fintype.sum_sum_type] at hsum_all
    have hsum_I : ∑ j ∈ Finset.range q1, (F^[j] (max x₀ xI) - F^[j] (min x₀ xI)) ≤ 1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h2_nn : 0 ≤ ∑ i : Fin q0, (v_end (Sum.inr i) - u_end (Sum.inr i)) :=
        Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (huv_le (Sum.inr i))
      dsimp [u_end, v_end] at hsum_all h2_nn
      linarith
    have hsum_J : ∑ i ∈ Finset.range q0, (F^[i] (max x₀ xJ) - F^[i] (min x₀ xJ)) ≤ 1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have h1_nn : 0 ≤ ∑ j : Fin q1, (v_end (Sum.inl j) - u_end (Sum.inl j)) :=
        Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (huv_le (Sum.inl j))
      dsimp [u_end, v_end] at hsum_all h1_nn
      linarith
    have hcompl_P : AddCircle.haarAddCircle (⋃ s, P_open s)ᶜ = 0 := by
      have huniv_rot := union_circleIcc_herman_eq_univ hτ k (H x₀)
      have hsub_fin : (⋃ s, P_open s)ᶜ ⊆
          ⋃ s : Fin q1 ⊕ Fin q0, match s with
            | Sum.inl j => {h.symm (a0 j : UnitAddCircle), h.symm (b0 j : UnitAddCircle)}
            | Sum.inr i => {h.symm (a1 i : UnitAddCircle), h.symm (b1 i : UnitAddCircle)} := by
        intro z hz
        have hz_mem : h z ∈ (Set.univ : Set UnitAddCircle) := mem_univ _
        rw [← huniv_rot, mem_iUnion] at hz_mem
        obtain ⟨s, hs⟩ := hz_mem
        rw [mem_iUnion]
        refine ⟨s, ?_⟩
        cases s with
        | inl j =>
          have hsub_cc : circleIcc (a0 j) (b0 j) ⊆
              circleIoo (a0 j) (b0 j) ∪ {(a0 j : UnitAddCircle), (b0 j : UnitAddCircle)} := by
            rintro w ⟨t, ht, rfl⟩
            rcases eq_or_lt_of_le ht.1 with rfl | h1
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le ht.2 with rfl | h2
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩
          rcases hsub_cc hs with hoo | hbd
          · exfalso; apply hz; rw [mem_iUnion]; refine ⟨Sum.inl j, ?_⟩
            dsimp [P_open, u_end, v_end]; rw [← hP_img_I j]; exact ⟨h z, hoo, h.symm_apply_apply z⟩
          · rw [mem_insert_iff, mem_singleton_iff]
            rcases hbd with heq | heq
            · left; rw [← heq, h.symm_apply_apply]
            · right; rw [← heq, h.symm_apply_apply]
        | inr i =>
          have hsub_cc : circleIcc (a1 i) (b1 i) ⊆
              circleIoo (a1 i) (b1 i) ∪ {(a1 i : UnitAddCircle), (b1 i : UnitAddCircle)} := by
            rintro w ⟨t, ht, rfl⟩
            rcases eq_or_lt_of_le ht.1 with rfl | h1
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le ht.2 with rfl | h2
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ⟨t, ⟨h1, h2⟩, rfl⟩
          rcases hsub_cc hs with hoo | hbd
          · exfalso; apply hz; rw [mem_iUnion]; refine ⟨Sum.inr i, ?_⟩
            dsimp [P_open, u_end, v_end]; rw [← hP_img_J i]; exact ⟨h z, hoo, h.symm_apply_apply z⟩
          · rw [mem_insert_iff, mem_singleton_iff]
            rcases hbd with heq | heq
            · left; rw [← heq, h.symm_apply_apply]
            · right; rw [← heq, h.symm_apply_apply]
      have hfin_set : (⋃ s : Fin q1 ⊕ Fin q0, match s with
          | Sum.inl j => ({h.symm (a0 j : UnitAddCircle), h.symm (b0 j : UnitAddCircle)} :
              Set UnitAddCircle)
          | Sum.inr i => {h.symm (a1 i : UnitAddCircle), h.symm (b1 i : UnitAddCircle)}).Finite :=
        Set.finite_iUnion fun s ↦ match s with
          | Sum.inl _ => (Set.finite_singleton _).insert _
          | Sum.inr _ => (Set.finite_singleton _).insert _
      have hnull_sing : NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
        ⟨haarAddCircle_singleton_eq_zero⟩
      exact measure_mono_null hsub_fin (hfin_set.measure_zero _)
    have hP_meas : ∀ s, MeasurableSet (P_open s) := fun s ↦ match s with
      | Sum.inl _ => (isOpen_circleIoo _ _).measurableSet
      | Sum.inr _ => (isOpen_circleIoo _ _).measurableSet
    have hAc_sum : (AddCircle.haarAddCircle Aᶜ).toReal =
        ∑ s : Fin q1 ⊕ Fin q0, (AddCircle.haarAddCircle (Aᶜ ∩ P_open s)).toReal := by
      have hdiff_zero : AddCircle.haarAddCircle (Aᶜ \ ⋃ s, P_open s) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl_P
      have heq : AddCircle.haarAddCircle Aᶜ = AddCircle.haarAddCircle (Aᶜ ∩ ⋃ s, P_open s) := by
        rw [← measure_inter_add_sdiff Aᶜ (MeasurableSet.iUnion hP_meas), hdiff_zero, add_zero]
      have hdisj_inter : Pairwise (Disjoint on fun s ↦ Aᶜ ∩ P_open s) :=
        fun _ _ hne ↦ (hdisj_P hne).mono inter_subset_right inter_subset_right
      rw [heq, inter_iUnion, measure_iUnion hdisj_inter (fun s ↦ hAm.compl.inter (hP_meas s)),
        tsum_fintype (L := SummationFilter.unconditional _),
        ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _]
    have hP_sum_one : ∑ s : Fin q1 ⊕ Fin q0, (AddCircle.haarAddCircle (P_open s)).toReal = 1 := by
      have huniv_eq : AddCircle.haarAddCircle (⋃ s, P_open s) = 1 := by
        have h1 :=
          measure_add_measure_compl (MeasurableSet.iUnion hP_meas) (μ := AddCircle.haarAddCircle)
        rw [hcompl_P, add_zero, measure_univ] at h1
        exact h1
      rw [measure_iUnion hdisj_P hP_meas,
        tsum_fintype (L := SummationFilter.unconditional _)] at huniv_eq
      rw [← ENNReal.toReal_sum fun s _ ↦ measure_ne_top _ _, huniv_eq, ENNReal.toReal_one]
    let ρ : ℝ := max ((volume (A_compl_lift ∩ I0)).toReal / (volume I0).toReal)
      ((volume (A_compl_lift ∩ J0)).toReal / (volume J0).toReal)
    have hterm_le : ∀ s : Fin q1 ⊕ Fin q0,
        (AddCircle.haarAddCircle (Aᶜ ∩ P_open s)).toReal ≤
          Real.exp (denjoyDistortionConst F) * ρ *
            (AddCircle.haarAddCircle (P_open s)).toReal := fun s ↦ by
      cases s with
      | inl j =>
        dsimp [P_open, u_end, v_end]
        have himg_eq : F^[j] '' I0 = Ioo (F^[j] (min x₀ xI)) (F^[j] (max x₀ xI)) :=
          image_Ioo_of_strictMono_surjective (hsm.iterate j) (hbij_F.iterate j) _ _
        rw [volume_inter_circleIoo_eq hAm (hlen_lt_one (Sum.inl j)), ← himg_eq,
          haarAddCircle_circleIoo (hlen_lt_one (Sum.inl j)), ← Real.volume_Ioo, ← himg_eq]
        have hdist := volume_inter_iterate_image_le_distortion hF hFL hderiv hAm hA hI0_lt q1
          hsum_I j j.isLt
        exact hdist.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _)) ENNReal.toReal_nonneg)
      | inr i =>
        dsimp [P_open, u_end, v_end]
        have himg_eq : F^[i] '' J0 = Ioo (F^[i] (min x₀ xJ)) (F^[i] (max x₀ xJ)) :=
          image_Ioo_of_strictMono_surjective (hsm.iterate i) (hbij_F.iterate i) _ _
        rw [volume_inter_circleIoo_eq hAm (hlen_lt_one (Sum.inr i)), ← himg_eq,
          haarAddCircle_circleIoo (hlen_lt_one (Sum.inr i)), ← Real.volume_Ioo, ← himg_eq]
        have hdist := volume_inter_iterate_image_le_distortion hF hFL hderiv hAm hA hJ0_lt q0
          hsum_J i i.isLt
        exact hdist.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)) ENNReal.toReal_nonneg)
    rw [hAc_sum]
    calc
      ∑ s : Fin q1 ⊕ Fin q0, (AddCircle.haarAddCircle (Aᶜ ∩ P_open s)).toReal
          ≤ ∑ s : Fin q1 ⊕ Fin q0,
              Real.exp (denjoyDistortionConst F) * ρ *
                (AddCircle.haarAddCircle (P_open s)).toReal :=
        Finset.sum_le_sum fun s _ ↦ hterm_le s
      _ = Real.exp (denjoyDistortionConst F) * ρ *
            ∑ s : Fin q1 ⊕ Fin q0, (AddCircle.haarAddCircle (P_open s)).toReal := by
        rw [← Finset.mul_sum]
      _ = Real.exp (denjoyDistortionConst F) * ρ := by rw [hP_sum_one, mul_one]
  have hconv_atTop : Tendsto (fun k : ℕ ↦ (convDen α k : ℝ)) atTop atTop := by
    have hge : ∀ k : ℕ, k / 2 ≤ convDen α k := fun k ↦ by
      have hstrict : StrictMono (fun m : ℕ ↦ convDen α (2 * m)) :=
        strictMono_nat_of_lt_succ fun m ↦ convDen_lt_add_two hτ (2 * m)
      have hm : k / 2 ≤ convDen α (2 * (k / 2)) := hstrict.id_le (k / 2)
      have hle_k : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have hmono : Monotone (convDen α) := monotone_nat_of_le_succ (convDen_le_succ hτ)
      exact hm.trans (hmono hle_k)
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop two_ne_zero))
    exact Nat.cast_le.mpr (hge k)
  have hD_tendsto : Tendsto (cfApproxDist α) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ cfApproxDist_nonneg α k)
      (fun k ↦ (cfApproxDist_lt_one_div_convDen hτ k).le) ?_
    exact (tendsto_inv_atTop_zero.comp (hconv_atTop.comp (tendsto_add_atTop_nat 1))).congr
      fun k ↦ (one_div _).symm
  let xI_seq : ℕ → ℝ := fun k ↦ F^[convDen α k] x₀ - (convNum α k : ℝ)
  let rI_seq : ℕ → ℝ := fun k ↦ |xI_seq k - x₀|
  have hrI_pos : ∀ k : ℕ, 0 < rI_seq k := fun k ↦ by
    rw [abs_pos, sub_ne_zero]
    intro heq
    have h1 := congrArg H heq
    dsimp [xI_seq] at h1
    rw [H.map_sub_int, h_iter_H (convDen α k) x₀] at h1
    have hzero : |(convDen α k : ℝ) * α - (convNum α k : ℝ)| = 0 := by
      rw [show (convDen α k : ℝ) * α - (convNum α k : ℝ) = 0 by linarith]; simp
    rw [← cfApproxDist_def] at hzero
    exact (cfApproxDist_pos hτ k).ne' hzero
  have hrI_tendsto : Tendsto rI_seq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hrI_pos⟩
    have hHxI : Tendsto (fun k ↦ H (xI_seq k)) atTop (𝓝 (H x₀)) := by
      have hdiff_t : Tendsto (fun k ↦ |H (xI_seq k) - H x₀|) atTop (𝓝 0) := by
        have heq_d : (fun k ↦ |H (xI_seq k) - H x₀|) = cfApproxDist α := funext fun k ↦ by
          dsimp [xI_seq]
          rw [H.map_sub_int, h_iter_H (convDen α k) x₀,
            show (convDen α k : ℝ) * α + H x₀ - (convNum α k : ℝ) - H x₀ =
              (convDen α k : ℝ) * α - (convNum α k : ℝ) by ring, cfApproxDist_def]
        rwa [heq_d]
      rw [tendsto_iff_dist_tendsto_zero]
      simpa only [Real.dist_eq] using hdiff_t
    have hxI_t : Tendsto xI_seq atTop (𝓝 x₀) := by
      have h1 : Tendsto (fun k ↦ H_inv (H (xI_seq k))) atTop (𝓝 (H_inv (H x₀))) :=
        (H_homeo.symm.continuous.continuousAt (x := H x₀)).tendsto.comp hHxI
      simpa only [hH_coe_inv] using h1
    have hsub := (hxI_t.sub (tendsto_const_nhds (x := x₀))).abs
    rwa [sub_self, abs_zero] at hsub
  have hratio_I_le : ∀ k : ℕ,
      (volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal /
          (volume (Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal ≤
        2 * ((volume (A_compl_lift ∩ closedBall x₀ (rI_seq k))).toReal /
          (volume (closedBall x₀ (rI_seq k))).toReal) := fun k ↦ by
    have hrk : 0 < rI_seq k := hrI_pos k
    have hsub_cb : Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)) ⊆ closedBall x₀ (rI_seq k) := by
      intro y hy
      rw [Real.closedBall_eq_Icc, mem_Icc]
      have h1 : x₀ - rI_seq k ≤ min x₀ (xI_seq k) := by
        dsimp [rI_seq]; rcases le_total x₀ (xI_seq k) with h | h
        · rw [min_eq_left h, abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right h, abs_of_nonpos (by linarith)]; linarith
      have h2 : max x₀ (xI_seq k) ≤ x₀ + rI_seq k := by
        dsimp [rI_seq]; rcases le_total x₀ (xI_seq k) with h | h
        · rw [max_eq_right h, abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h, abs_of_nonpos (by linarith)]; linarith
      exact ⟨h1.trans hy.1.le, hy.2.le.trans h2⟩
    have hvol_I0 : (volume (Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal = rI_seq k := by
      rw [Real.volume_Ioo, max_sub_min_eq_abs]
      exact ENNReal.toReal_ofReal hrk.le
    have hvol_cb : (volume (closedBall x₀ (rI_seq k))).toReal = 2 * rI_seq k := by
      rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    have hnum_le : (volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal ≤
        (volume (A_compl_lift ∩ closedBall x₀ (rI_seq k))).toReal :=
      ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right
        (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top))
        (measure_mono (inter_subset_inter_right _ hsub_cb))
    rw [hvol_I0, hvol_cb]
    calc
      (volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal / rI_seq k
          ≤ (volume (A_compl_lift ∩ closedBall x₀ (rI_seq k))).toReal / rI_seq k :=
        div_le_div_of_nonneg_right hnum_le hrk.le
      _ = 2 * ((volume (A_compl_lift ∩ closedBall x₀ (rI_seq k))).toReal / (2 * rI_seq k)) := by
        field_simp [hrk.ne']
  have hI_tendsto : Tendsto (fun k : ℕ ↦
      (volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal /
        (volume (Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) hratio_I_le ?_
    have h1 := (hx₀_compl.comp hrI_tendsto).const_mul 2
    rw [mul_zero] at h1
    exact h1.congr fun _ ↦ rfl
  have hJ_tendsto : Tendsto (fun k : ℕ ↦
      (volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq (k + 1))) (max x₀ (xI_seq (k + 1))))).toReal /
        (volume (Ioo (min x₀ (xI_seq (k + 1))) (max x₀ (xI_seq (k + 1))))).toReal)
      atTop (𝓝 0) :=
    hI_tendsto.comp (tendsto_add_atTop_nat 1)
  have hmax_tendsto : Tendsto (fun k : ℕ ↦ Real.exp (denjoyDistortionConst F) *
      max ((volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal /
          (volume (Ioo (min x₀ (xI_seq k)) (max x₀ (xI_seq k)))).toReal)
        ((volume (A_compl_lift ∩ Ioo (min x₀ (xI_seq (k + 1))) (max x₀ (xI_seq (k + 1))))).toReal /
          (volume (Ioo (min x₀ (xI_seq (k + 1))) (max x₀ (xI_seq (k + 1))))).toReal))
      atTop (𝓝 0) := by
    simpa only [max_self, mul_zero] using
      (hI_tendsto.max hJ_tendsto).const_mul (Real.exp (denjoyDistortionConst F))
  have htoReal_le : (AddCircle.haarAddCircle Aᶜ).toReal ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hmax_tendsto hmain_bound
  have htoReal_zero : (AddCircle.haarAddCircle Aᶜ).toReal = 0 :=
    le_antisymm htoReal_le ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right (measure_ne_top _ _)

end HermanErgodicity

/-! ### Dichotomy for invariant probability measures and smooth specializations -/

section DichotomyAndSmooth

/-- **Invariant-measure dichotomy for Haar-quasi-ergodic circle homeomorphisms**: if a circle
homeomorphism $\varphi : \mathbb{S} \simeq_t \mathbb{S}$ leaves `AddCircle.haarAddCircle`
quasi-invariant and quasi-ergodic, then every $\varphi$-ergodic Borel probability measure $\mu$ on
`UnitAddCircle` is either mutually absolutely continuous with or mutually singular with
`AddCircle.haarAddCircle`. -/
theorem equivalent_or_mutuallySingular_of_ergodic_haarAddCircle
    (φ : UnitAddCircle ≃ₜ UnitAddCircle)
    (hqi : IsQuasiInvariantUnder AddCircle.haarAddCircle φ)
    (hqe : QuasiErgodic φ AddCircle.haarAddCircle)
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] (herg : Ergodic φ μ) :
    MutuallyAbsolutelyContinuous μ AddCircle.haarAddCircle ∨
      μ ⟂ₘ AddCircle.haarAddCircle := by
  have hqi_symm : IsQuasiInvariantUnder AddCircle.haarAddCircle φ.symm := by
    refine ⟨φ.symm.continuous.measurable, ?_⟩
    have hmap := hqi.mutuallyAbsolutelyContinuous.symm.map φ.symm.continuous.measurable
    rwa [Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable,
      show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply, Measure.map_id] at hmap
  have hzpow_qi : ∀ ψ : UnitAddCircle ≃ₜ UnitAddCircle,
      IsQuasiInvariantUnder AddCircle.haarAddCircle ψ →
      ∀ n : ℕ, IsQuasiInvariantUnder AddCircle.haarAddCircle (ψ ^ (n : ℤ)) := fun ψ hψ n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zpow_zero,
        show ⇑(1 : UnitAddCircle ≃ₜ UnitAddCircle) = id from funext Homeomorph.one_apply]
      exact IsQuasiInvariantUnder.id (AddCircle.haarAddCircle : Measure UnitAddCircle)
    | succ k ih =>
      have heq : ⇑(ψ ^ ((k + 1 : ℕ) : ℤ)) = ⇑ψ ∘ ⇑(ψ ^ (k : ℤ)) := by
        ext x; rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1, zpow_one_add,
          Homeomorph.mul_apply]; rfl
      rw [heq]; exact hψ.comp ih
  have hqi_zpow : ∀ z : ℤ, IsQuasiInvariantUnder AddCircle.haarAddCircle (φ ^ z) := fun z ↦ by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · exact hzpow_qi φ hqi m
    · rw [zpow_neg, ← inv_zpow]
      have hqi_inv : IsQuasiInvariantUnder AddCircle.haarAddCircle
          (φ⁻¹ : UnitAddCircle ≃ₜ UnitAddCircle) := by
        rwa [show ⇑(φ⁻¹) = ⇑φ.symm from funext (Homeomorph.inv_apply φ)]
      exact hzpow_qi φ⁻¹ hqi_inv m
  have hmp_symm : MeasurePreserving φ.symm μ μ := by
    refine ⟨φ.symm.continuous.measurable, ?_⟩
    calc
      μ.map φ.symm = (μ.map φ).map φ.symm := by rw [herg.toMeasurePreserving.map_eq]
      _ = μ := by
        rw [Measure.map_map φ.symm.continuous.measurable φ.continuous.measurable,
          show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply, Measure.map_id]
  have hzpow_mp : ∀ ψ : UnitAddCircle ≃ₜ UnitAddCircle, MeasurePreserving ψ μ μ →
      ∀ n : ℕ, MeasurePreserving (ψ ^ (n : ℤ)) μ μ := fun ψ hψ n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zpow_zero,
        show ⇑(1 : UnitAddCircle ≃ₜ UnitAddCircle) = id from funext Homeomorph.one_apply]
      exact MeasurePreserving.id μ
    | succ k ih =>
      have heq : ⇑(ψ ^ ((k + 1 : ℕ) : ℤ)) = ⇑ψ ∘ ⇑(ψ ^ (k : ℤ)) := by
        ext x; rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1, zpow_one_add,
          Homeomorph.mul_apply]; rfl
      rw [heq]; exact hψ.comp ih
  have hmp_zpow : ∀ z : ℤ, MeasurePreserving (φ ^ z) μ μ := fun z ↦ by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · exact hzpow_mp φ herg.toMeasurePreserving m
    · rw [zpow_neg, ← inv_zpow]
      have hmp_inv : MeasurePreserving (φ⁻¹ : UnitAddCircle ≃ₜ UnitAddCircle) μ μ := by
        rwa [show ⇑(φ⁻¹) = ⇑φ.symm from funext (Homeomorph.inv_apply φ)]
      exact hzpow_mp φ⁻¹ hmp_inv m
  obtain ⟨hmeas_rn, hsing, hadd⟩ :=
    Measure.haveLebesgueDecomposition_spec μ AddCircle.haarAddCircle
  obtain ⟨s₀, hs₀_meas, hs₀_sp, hs₀_haar⟩ := hsing
  let S₀ : Set UnitAddCircle := s₀ᶜ
  have hS₀_meas : MeasurableSet S₀ := hs₀_meas.compl
  have hS₀_haar : AddCircle.haarAddCircle S₀ = 0 := hs₀_haar
  have hS₀_sp_compl : (μ.singularPart AddCircle.haarAddCircle) S₀ᶜ = 0 := by
    simpa [S₀] using hs₀_sp
  let S : Set UnitAddCircle := ⋃ z : ℤ, (φ ^ z) ⁻¹' S₀
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun z ↦ (φ ^ z).continuous.measurable hS₀_meas
  have hS_haar : AddCircle.haarAddCircle S = 0 :=
    measure_iUnion_null fun z ↦ ((hqi_zpow z).preimage_eq_zero_iff hS₀_meas).mpr hS₀_haar
  have hS_inv : φ ⁻¹' S = S := by
    ext x; simp only [S, mem_preimage, mem_iUnion]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨z + 1, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z - 1, ?_⟩⟩
    · rwa [zpow_add_one, Homeomorph.mul_apply]
    · have h1 : (φ ^ (z - 1)) (φ x) = (φ ^ z) x := by
        rw [← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel]
      rwa [h1]
  rcases herg.ae_empty_or_univ hS_meas.nullMeasurableSet (by rw [hS_inv]) with
    hS_zero | hS_univ
  · left
    have hμS : μ S = 0 := ae_eq_empty.mp hS_zero
    have hS₀_sub : S₀ ⊆ S := by
      intro x hx; rw [mem_iUnion]; refine ⟨0, ?_⟩; simpa [Homeomorph.one_apply] using hx
    have hμS₀ : μ S₀ = 0 := measure_mono_null hS₀_sub hμS
    have hsp_zero : μ.singularPart AddCircle.haarAddCircle = 0 := by
      have hsp_univ : (μ.singularPart AddCircle.haarAddCircle) Set.univ = 0 := by
        rw [← union_compl_self S₀]
        refine measure_union_null ?_ hS₀_sp_compl
        have hle : (μ.singularPart AddCircle.haarAddCircle) S₀ ≤ μ S₀ := by
          nth_rw 2 [hadd]; simp
        exact nonpos_iff_eq_zero.mp (hle.trans_eq hμS₀)
      exact Measure.measure_univ_eq_zero.mp hsp_univ
    have hac₁ : μ ≪ AddCircle.haarAddCircle := by
      rw [hadd, hsp_zero, zero_add]
      exact withDensity_absolutelyContinuous _ _
    refine ⟨hac₁, Measure.AbsolutelyContinuous.mk fun E hEm hμE ↦ ?_⟩
    let U : Set UnitAddCircle := ⋃ z : ℤ, (φ ^ z) ⁻¹' E
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun z ↦ (φ ^ z).continuous.measurable hEm
    have hU_μ : μ U = 0 :=
      measure_iUnion_null fun z ↦ by rw [(hmp_zpow z).measure_preimage hEm.nullMeasurableSet, hμE]
    have hU_inv : φ ⁻¹' U = U := by
      ext x; simp only [U, mem_preimage, mem_iUnion]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨z + 1, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z - 1, ?_⟩⟩
      · rwa [zpow_add_one, Homeomorph.mul_apply]
      · have h1 : (φ ^ (z - 1)) (φ x) = (φ ^ z) x := by
          rw [← Homeomorph.mul_apply, ← zpow_add_one, sub_add_cancel]
        rwa [h1]
    rcases hqe.ae_empty_or_univ hU_meas.nullMeasurableSet (by rw [hU_inv]) with
      hU_haar0 | hU_haar1
    · have hE_sub : E ⊆ U := by
        intro x hx; rw [mem_iUnion]; refine ⟨0, ?_⟩; simpa [Homeomorph.one_apply] using hx
      exact measure_mono_null hE_sub (ae_eq_empty.mp hU_haar0)
    · exfalso
      have hUc_haar : AddCircle.haarAddCircle Uᶜ = 0 := ae_eq_univ.mp hU_haar1
      have hUc_μ : μ Uᶜ = 0 := hac₁ hUc_haar
      have h1 : μ Set.univ = 0 := by rw [← union_compl_self U]; exact measure_union_null hU_μ hUc_μ
      rw [measure_univ] at h1
      exact one_ne_zero h1
  · right
    exact ⟨Sᶜ, hS_meas.compl, ae_eq_univ.mp hS_univ, by simpa using hS_haar⟩

/-- **Herman's invariant-measure dichotomy for $C^2$ circle diffeomorphisms**: for any $C^2$
orientation-preserving circle diffeomorphism $f$ with irrational rotation number, its (unique)
$f$-invariant Borel probability measure $\mu$ is either mutually absolutely continuous with or
mutually singular with `AddCircle.haarAddCircle`. -/
theorem equivalent_or_mutuallySingular_of_contDiff_two_irrational {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : ContDiff ℝ 2 F) (hFL : IsCircleDeg1MapLift F f)
    (hderiv : ∀ x : ℝ, 0 < deriv F x) (hα : Irrational (circleRotationNumber f))
    {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] (hmp : MeasurePreserving f μ μ) :
    MutuallyAbsolutelyContinuous μ AddCircle.haarAddCircle ∨
      μ ⟂ₘ AddCircle.haarAddCircle := by
  have hsm : StrictMono F := strictMono_of_deriv_pos hderiv
  let F_lift : CircleDeg1Lift := ⟨⟨F, hsm.monotone⟩, fun x ↦ by simpa using hFL.map_add_one x⟩
  have hbij : Bijective F_lift :=
    ⟨hsm.injective, surjective_of_continuous_add_one hF.continuous hFL.map_add_one⟩
  let φ : UnitAddCircle ≃ₜ UnitAddCircle := F_lift.toHomeomorphOfBijective hbij
  have hφ_eq : ⇑φ = f := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [F_lift.coe_toHomeomorphOfBijective, CircleDeg1Lift.toCircle_coe]
    exact hFL.toIsCircleMapLift.semiconj x
  have hqi : IsQuasiInvariantUnder AddCircle.haarAddCircle φ := by
    rw [hφ_eq]
    exact isQuasiInvariantUnder_haarAddCircle_of_contDiff_one (hF.of_le (by simp)) hFL hderiv
  have hqe : QuasiErgodic φ AddCircle.haarAddCircle := by
    rw [hφ_eq]
    exact ergodic_haarAddCircle_of_contDiff_two_irrational hF hFL hderiv hα
  obtain ⟨h, _, _, hsem_h⟩ := denjoy_conjugate_circleRotation_of_contDiff_two hF hFL hderiv hα
  have huniq := (unique_invariantMeasure_of_semiconj_irrational hα hsem_h).2.2 μ inferInstance hmp
  have herg_f : Ergodic f μ := by
    rw [huniq]
    exact ergodic_of_conj_circleRotation_irrational hα hsem_h
  have herg_φ : Ergodic φ μ := by rwa [hφ_eq]
  exact equivalent_or_mutuallySingular_of_ergodic_haarAddCircle φ hqi hqe herg_φ

/-- **Manifold form of Herman's $C^2$ Lebesgue ergodicity theorem**: every $C^2$
orientation-preserving circle diffeomorphism $\varphi \in \mathrm{Diff}^2(\mathbb{S})$ with
irrational rotation number is quasi-ergodic with respect to `AddCircle.haarAddCircle`. -/
theorem ergodic_haarAddCircle_of_diff (φ : TauCeti.Diff 𝓘(ℝ) UnitAddCircle (2 : ℕ∞ω))
    (horient : IsOrientationPreservingCircleHomeo φ.toHomeomorph)
    (hα : Irrational (circleRotationNumber φ)) :
    QuasiErgodic φ AddCircle.haarAddCircle := by
  have hdeg : HasDegPosOneLift φ.toHomeomorph :=
    (hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo φ.toHomeomorph).mpr horient
  obtain ⟨F, hFL_map, _, hFper⟩ := hdeg
  have hFL : IsCircleDeg1MapLift F φ := ⟨hFL_map, hFper⟩
  have hsem_symm : ∀ x : ℝ, φ (x : UnitAddCircle) = (F x : UnitAddCircle) :=
    fun x ↦ (hFL_map.semiconj x).symm
  have hFc : Continuous F := hFL_map.continuous_lift
  have hFs : ContDiff ℝ 2 F :=
    AddCircle.contDiff_of_comp_coe_eq (funext hsem_symm) hFc φ.contMDiff
  have hderiv : ∀ x : ℝ, 0 < deriv F x := by
    rcases AddCircle.deriv_pos_or_deriv_neg_of_lift (φ := φ) (by simp) hFc hsem_symm with
      ⟨_, hpos⟩ | ⟨hneg_per, _⟩
    · exact hpos
    · exfalso; have h1 := hFper 0; have h2 := hneg_per 0; linarith
  exact ergodic_haarAddCircle_of_contDiff_two_irrational hFs hFL hderiv hα

/-- Every smooth orientation-preserving circle diffeomorphism `f : SmoothCircleDiff` leaves
`AddCircle.haarAddCircle` quasi-invariant. -/
theorem SmoothCircleDiff.isQuasiInvariantUnder_haarAddCircle (f : SmoothCircleDiff) :
    IsQuasiInvariantUnder AddCircle.haarAddCircle f := by
  obtain ⟨F, hFs, hFlift, hFper, hFpos⟩ := f.exists_smooth_lift
  exact isQuasiInvariantUnder_haarAddCircle_of_contDiff_one (hFs.of_le (by simp))
    ⟨⟨hFs.continuous, fun x ↦ (hFlift x).symm⟩, hFper⟩ hFpos

/-- Every smooth orientation-preserving circle diffeomorphism `f : SmoothCircleDiff` with
irrational rotation number is quasi-ergodic with respect to `AddCircle.haarAddCircle`. -/
theorem SmoothCircleDiff.ergodic_haarAddCircle (f : SmoothCircleDiff)
    (hα : Irrational (circleRotationNumber f)) :
    QuasiErgodic f AddCircle.haarAddCircle := by
  obtain ⟨F, hFs, hFlift, hFper, hFpos⟩ := f.exists_smooth_lift
  exact ergodic_haarAddCircle_of_contDiff_two_irrational (hFs.of_le (by simp))
    ⟨⟨hFs.continuous, fun x ↦ (hFlift x).symm⟩, hFper⟩ hFpos hα

/-- Every smooth orientation-preserving circle diffeomorphism `f : SmoothCircleDiff` with
irrational rotation number admits a unique invariant Borel probability measure $\mu$, and $\mu$ is
either mutually absolutely continuous with or mutually singular with `AddCircle.haarAddCircle`. -/
theorem SmoothCircleDiff.unique_invariantMeasure_and_dichotomy (f : SmoothCircleDiff)
    (hα : Irrational (circleRotationNumber f)) :
    (∃! μ : Measure UnitAddCircle, IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ) ∧
      ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ → MeasurePreserving f μ μ →
        MutuallyAbsolutelyContinuous μ AddCircle.haarAddCircle ∨
          μ ⟂ₘ AddCircle.haarAddCircle := by
  obtain ⟨F, hFs, hFlift, hFper, hFpos⟩ := f.exists_smooth_lift
  have hFL : IsCircleDeg1MapLift F f := ⟨⟨hFs.continuous, fun x ↦ (hFlift x).symm⟩, hFper⟩
  obtain ⟨h, _, _, hsem⟩ :=
    denjoy_conjugate_circleRotation_of_contDiff_two (hFs.of_le (by simp)) hFL hFpos hα
  obtain ⟨hmp₀, hprob₀, huniq⟩ := unique_invariantMeasure_of_semiconj_irrational hα hsem
  refine ⟨⟨AddCircle.haarAddCircle.map h.symm, ⟨hprob₀, hmp₀⟩, fun μ ⟨h1, h2⟩ ↦ huniq μ h1 h2⟩,
    fun μ hprob hmp ↦ ?_⟩
  exact @equivalent_or_mutuallySingular_of_contDiff_two_irrational F f (hFs.of_le (by simp)) hFL
    hFpos hα μ hprob hmp

/-- Separating witness: there exists a smooth orientation-preserving circle diffeomorphism
`f : SmoothCircleDiff` with irrational rotation number that is quasi-invariant and quasi-ergodic
with respect to `AddCircle.haarAddCircle`, yet does not preserve `AddCircle.haarAddCircle`. -/
theorem exists_smoothCircleDiff_quasiErgodic_not_measurePreserving_haarAddCircle :
    ∃ f : SmoothCircleDiff,
      Irrational (circleRotationNumber f) ∧
        IsQuasiInvariantUnder AddCircle.haarAddCircle f ∧
        QuasiErgodic f AddCircle.haarAddCircle ∧
        ¬ MeasurePreserving f AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  let G : ℝ → ℝ := fun x ↦ x + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * x)
  have hG_smooth : ContDiff ℝ ∞ G :=
    contDiff_id.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hG_per : ∀ x : ℝ, G (x + 1) = G x + 1 := fun x ↦ by
    dsimp [G]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
    ring
  have hG_deriv : ∀ x : ℝ, 0 < deriv G x := fun x ↦ by
    have hd : HasDerivAt G (1 + (1 / (4 * Real.pi)) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)))
        x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      exact (hasDerivAt_id x).add ((h1.sin).const_mul (1 / (4 * Real.pi)))
    rw [hd.deriv]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hsimp : (1 / (4 * Real.pi)) * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) =
        (1 / 2) * Real.cos (2 * Real.pi * x) := by field_simp [hpi]; ring
    rw [hsimp]
    linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  let g : SmoothCircleDiff := SmoothCircleDiff.ofSmoothLift G hG_smooth hG_per hG_deriv
  let α : ℝ := Real.sqrt 2
  have hα : Irrational α := irrational_sqrt_two
  let f : SmoothCircleDiff := g * SmoothCircleDiff.rot α * g⁻¹
  have hsem_g : Semiconj g.toHomeomorph.symm f (circleRotation α) := fun z ↦ by
    change g⁻¹ (f z) = circleRotation α (g⁻¹ z)
    have h1 : g⁻¹ * f = SmoothCircleDiff.rot α * g⁻¹ := by
      dsimp [f]; group
    have h2 := congrArg (fun u : SmoothCircleDiff ↦ u z) h1
    simp only [SmoothCircleDiff.mul_apply] at h2
    rw [h2]
    induction z' : g⁻¹ z using QuotientAddGroup.induction_on with | H u =>
    rw [SmoothCircleDiff.rot_coe, circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft,
      AddCircle.coe_add, add_comm]
  have hf_irr : Irrational (circleRotationNumber f) := by
    have hsm_G : StrictMono G := strictMono_of_deriv_pos hG_deriv
    have hsurj_G : Surjective G := surjective_of_continuous_add_one hG_smooth.continuous hG_per
    let G_homeo : ℝ ≃ₜ ℝ := (hsm_G.orderIsoOfSurjective G hsurj_G).toHomeomorph
    have hG_app : ∀ y : ℝ, G (G_homeo.symm y) = y := G_homeo.apply_symm_apply
    have hG_symm_app : ∀ y : ℝ, G_homeo.symm (G y) = y := G_homeo.symm_apply_apply
    have hG_symm_per : ∀ x : ℝ, G_homeo.symm (x + 1) = G_homeo.symm x + 1 := fun x ↦
      G_homeo.injective (by
        change G (G_homeo.symm (x + 1)) = G (G_homeo.symm x + 1)
        rw [hG_app, hG_per, hG_app])
    have hG_symm_sm : StrictMono ⇑G_homeo.symm := fun a b hab ↦ by
      by_contra hle
      have h1 := hsm_G.monotone (not_lt.mp hle)
      change G (G_homeo.symm b) ≤ G (G_homeo.symm a) at h1
      rw [hG_app, hG_app] at h1
      exact hab.not_ge h1
    let G_lift : CircleDeg1Lift := ⟨⟨G, hsm_G.monotone⟩, fun x ↦ by simpa using hG_per x⟩
    let F_fun : ℝ → ℝ := fun x ↦ G (G_homeo.symm x + α)
    have hF_sm : StrictMono F_fun :=
      hsm_G.comp (fun a b hab ↦ by linarith [hG_symm_sm hab])
    have hF_per : ∀ x : ℝ, F_fun (x + 1) = F_fun x + 1 := fun x ↦ by
      dsimp [F_fun]; rw [hG_symm_per x, add_right_comm, hG_per]
    let F_lift : CircleDeg1Lift := ⟨⟨F_fun, hF_sm.monotone⟩, fun x ↦ by simpa using hF_per x⟩
    have hbij_F : Bijective F_lift :=
      ⟨hF_sm.injective, surjective_of_continuous_add_one
        (hG_smooth.continuous.comp (G_homeo.symm.continuous.add continuous_const)) hF_per⟩
    let R_lift : CircleDeg1Lift := CircleDeg1Lift.translate (Multiplicative.ofAdd α)
    have hsem_lift : Semiconj G_lift R_lift F_lift := fun x ↦ by
      symm
      change G (G_homeo.symm (G x) + α) = G (CircleDeg1Lift.translate (Multiplicative.ofAdd α) x)
      rw [hG_symm_app, CircleDeg1Lift.translate_apply, add_comm]
    have hτ_eq : F_lift.translationNumber = α := by
      rw [← G_lift.translationNumber_eq_of_semiconj hsem_lift,
        CircleDeg1Lift.translationNumber_translate]
    have hf_toC : F_lift.toCircle = f := by
      ext z; induction z using QuotientAddGroup.induction_on with | H x =>
      rw [CircleDeg1Lift.toCircle_coe]
      have hg_symm_coe : g⁻¹ (x : UnitAddCircle) = ((G_homeo.symm x : ℝ) : UnitAddCircle) := by
        apply g.injective
        change (g * g⁻¹) (x : UnitAddCircle) = g ((G_homeo.symm x : ℝ) : UnitAddCircle)
        rw [mul_inv_cancel, SmoothCircleDiff.one_apply, SmoothCircleDiff.ofSmoothLift_coe]
        exact (congrArg ((↑) : ℝ → UnitAddCircle) (G_homeo.apply_symm_apply x)).symm
      change (G (G_homeo.symm x + α) : UnitAddCircle) =
        (g * SmoothCircleDiff.rot α * g⁻¹) (x : UnitAddCircle)
      rw [SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply, hg_symm_coe,
        SmoothCircleDiff.rot_coe, SmoothCircleDiff.ofSmoothLift_coe]
    rw [← hf_toC, F_lift.circleRotationNumber_toCircle hbij_F, hτ_eq, Int.fract]
    exact hα.sub_intCast _
  refine ⟨f, hf_irr, f.isQuasiInvariantUnder_haarAddCircle, f.ergodic_haarAddCircle hf_irr, ?_⟩
  intro hmp_haar
  have huniq := (unique_invariantMeasure_of_semiconj_irrational hα hsem_g).2.2
    AddCircle.haarAddCircle inferInstance hmp_haar
  have hmap_eq : AddCircle.haarAddCircle.map g = AddCircle.haarAddCircle := by
    simpa only [SmoothCircleDiff.coe_toHomeomorph, Homeomorph.symm_symm] using huniq.symm
  let S : Set UnitAddCircle := circleIoo 0 (1 / 4)
  have hG0 : G 0 = 0 := by simp [G]
  have hG_quarter : G (1 / 4) = 1 / 4 + 1 / (4 * Real.pi) := by
    dsimp [G]
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hgS : g '' S = circleIoo 0 (1 / 4 + 1 / (4 * Real.pi)) := by
    dsimp only [S]
    rw [circleIoo_def, circleIoo_def, ← image_comp]
    have hcomp : (⇑g ∘ ((↑) : ℝ → UnitAddCircle)) = ((↑) : ℝ → UnitAddCircle) ∘ G :=
      funext fun u ↦ SmoothCircleDiff.ofSmoothLift_coe G hG_smooth hG_per hG_deriv u
    rw [hcomp, image_comp,
      image_Ioo_of_strictMono_surjective (strictMono_of_deriv_pos hG_deriv)
        (surjective_of_continuous_add_one hG_smooth.continuous hG_per),
      hG0, hG_quarter]
  have hgS_meas : MeasurableSet (g '' S) := by
    rw [hgS]; exact (isOpen_circleIoo _ _).measurableSet
  have hpre_gS : g ⁻¹' (g '' S) = S := Set.preimage_image_eq S g.injective
  have hm_eq := congrArg (fun ν : Measure UnitAddCircle ↦ ν (g '' S)) hmap_eq
  rw [Measure.map_apply g.toDiff.continuous.measurable hgS_meas, hpre_gS] at hm_eq
  have hpi_gt : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpos_term : 0 < 1 / (4 * Real.pi) := by positivity
  have hlen2 : (1 / 4 + 1 / (4 * Real.pi)) - 0 ≤ 1 := by
    have : 1 / (4 * Real.pi) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  rw [haarAddCircle_circleIoo (by norm_num), hgS, haarAddCircle_circleIoo hlen2] at hm_eq
  have hreal_eq := congrArg ENNReal.toReal hm_eq
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by linarith)] at hreal_eq
  linarith

end DichotomyAndSmooth

end Dynamics
