module

public import PaperLib.Probability.GenericChaining.BernsteinChaining
public import PaperLib.Probability.GenericChaining.SudakovGrowth

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Talagrand's Majorizing Measures Theorem

This module establishes Talagrand's Majorizing Measures Theorem for finite and general bounded
subsets of `ℝ^d` under weighted $L_2(\mu)$ metrics.

## Main declarations

* `ProbabilityTheory.weightedEuclideanDist` (with `_def`, `_self`, `_nonneg`, `_comm`,
  `_triangle`, `_eq_euclideanDist_mul_sqrt`, `_one`), `map_mul_sqrt_pi_gaussianReal`:
  weighted $L_2(\mu)$ metric on `Fin d → ℝ` and weighted Gaussian pushforward.
* `ProbabilityTheory.gammaFunctional_two_le_gaussianWidth`,
  `gaussianWidth_le_gammaFunctional_two`, `majorizing_measures_finset_standard`,
  `integrable_finset_sup'_weighted_gaussian`, `integral_finset_sup'_weighted_eq_gaussianWidth`,
  `majorizing_measures_finset_weighted`, `integrable_finset_sup'_abs_weighted_gaussian`,
  `majorizing_measures_finset_weighted_abs_of_symm`:
  Talagrand's Majorizing Measures Theorem on finite (and symmetric finite) sets.
* `ProbabilityTheory.integrable_sSup_weighted_gaussian`, `integrable_sSup_abs_weighted_gaussian`,
  `ennrealGamma_two_weighted_ne_top_of_isBounded`, `gammaFunctional_two_le_integral_sSup_weighted`,
  `integral_sSup_weighted_le_gammaFunctional_two`, `majorizing_measures_bounded_weighted`,
  `majorizing_measures_bounded_weighted_abs_of_symm`:
  Talagrand's Majorizing Measures Theorem on general nonempty bounded (and symmetric) sets.
* `ProbabilityTheory.exists_majorizing_measures_unit_ball_witness`:
  non-vacuity witness on `Metric.closedBall (0 : Fin 2 → ℝ) 1`.

## References

* Jinyoung Park, Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
  consequence on positive empirical processes*, arXiv:2204.10309 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Weighted $L_2(\mu)$ Distance and Weighted Gaussian Pushforward -/

section WeightedDistance

/-- The weighted $L_2(\mu)$ distance on `Fin d → ℝ`, defined for weights `μ : Fin d → ℝ` by
`√(∑ i, μ i * (x i - y i)^2)`. -/
noncomputable def weightedEuclideanDist {d : ℕ} (μ : Fin d → ℝ) (x y : Fin d → ℝ) :
    ℝ :=
  Real.sqrt (∑ i : Fin d, μ i * (x i - y i) ^ 2)

/-- Definitional unfolding of `weightedEuclideanDist`. -/
theorem weightedEuclideanDist_def {d : ℕ} (μ : Fin d → ℝ) (x y : Fin d → ℝ) :
    weightedEuclideanDist μ x y = Real.sqrt (∑ i : Fin d, μ i * (x i - y i) ^ 2) := by rfl

@[simp]
theorem weightedEuclideanDist_self {d : ℕ} (μ : Fin d → ℝ) (x : Fin d → ℝ) :
    weightedEuclideanDist μ x x = 0 := by simp [weightedEuclideanDist_def]

theorem weightedEuclideanDist_nonneg {d : ℕ} (μ : Fin d → ℝ) (x y : Fin d → ℝ) :
    0 ≤ weightedEuclideanDist μ x y := Real.sqrt_nonneg _

theorem weightedEuclideanDist_comm {d : ℕ} (μ : Fin d → ℝ) (x y : Fin d → ℝ) :
    weightedEuclideanDist μ x y = weightedEuclideanDist μ y x := by
  rw [weightedEuclideanDist_def, weightedEuclideanDist_def]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Exact rescaling identity: for nonnegative weights `μ`, `weightedEuclideanDist μ x y` equals
`euclideanDist d` evaluated on `i ↦ √(μ i) * x i` and `i ↦ √(μ i) * y i`. -/
theorem weightedEuclideanDist_eq_euclideanDist_mul_sqrt {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (x y : Fin d → ℝ) :
    weightedEuclideanDist μ x y =
      euclideanDist d (fun i ↦ Real.sqrt (μ i) * x i) (fun i ↦ Real.sqrt (μ i) * y i) := by
  rw [weightedEuclideanDist_def, euclideanDist_def]
  exact congrArg Real.sqrt <| Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_sub, mul_pow, Real.sq_sqrt (hμ i)]

theorem weightedEuclideanDist_triangle {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (x y z : Fin d → ℝ) :
    weightedEuclideanDist μ x z ≤
      weightedEuclideanDist μ x y + weightedEuclideanDist μ y z := by
  simp only [weightedEuclideanDist_eq_euclideanDist_mul_sqrt hμ]
  exact euclideanDist_triangle d _ _ _

@[simp]
theorem weightedEuclideanDist_one {d : ℕ} (x y : Fin d → ℝ) :
    weightedEuclideanDist (fun _ : Fin d ↦ (1 : ℝ)) x y = euclideanDist d x y := by
  simp [weightedEuclideanDist_def, euclideanDist_def]

/-- Law-equivalence pushforward for weighted Gaussian vectors: scaling a standard i.i.d.
Gaussian vector coordinatewise by `√(μ i)` pushes `Measure.pi (fun _ ↦ gaussianReal 0 1)`
forward to `Measure.pi (fun i ↦ gaussianReal 0 (Real.toNNReal (μ i)))`. -/
theorem map_mul_sqrt_pi_gaussianReal {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    Measure.map (fun g : Fin d → ℝ ↦ fun i ↦ Real.sqrt (μ i) * g i)
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      Measure.pi (fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  refine (Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
    (f := fun (i : Fin d) (x : ℝ) ↦ Real.sqrt (μ i) * x)
    (fun i ↦ (measurable_const.mul measurable_id).aemeasurable)).trans ?_
  congr 1; funext i; rw [gaussianReal_map_const_mul, mul_zero]; congr 1
  exact NNReal.eq <| by simp [Real.sq_sqrt (hμ i), Real.coe_toNNReal (μ i) (hμ i)]

end WeightedDistance

/-! ### 2. Talagrand's Majorizing Measures Theorem — Finite Sets -/

section FiniteMajorizingMeasures

private noncomputable def mmBall (d : ℕ) (A : Finset (Fin d → ℝ)) (c : Fin d → ℝ)
    (ρ : ℝ) : Finset (Fin d → ℝ) := by
  classical exact A.filter fun s ↦ euclideanDist d s c ≤ ρ

private lemma mem_mmBall {d : ℕ} {A : Finset (Fin d → ℝ)} {c : Fin d → ℝ} {ρ : ℝ}
    {s : Fin d → ℝ} : s ∈ mmBall d A c ρ ↔ s ∈ A ∧ euclideanDist d s c ≤ ρ := by
  classical simp [mmBall]

private abbrev mmScale : ℝ := 3200

private abbrev mmSt (d : ℕ) := (Fin d → ℝ) × Finset (Fin d → ℝ) × Finset (Fin d → ℝ)

private noncomputable def mmLoop (d : ℕ) (j : ℤ) :
    ℕ → Finset (Fin d → ℝ) → List (mmSt d) × Finset (Fin d → ℝ)
  | 0, B => ([], B)
  | k + 1, B =>
    if hB : B.Nonempty then
      let t := Classical.choose (Finset.exists_max_image B
        (fun s ↦ gaussianWidth d (mmBall d B s (mmScale ^ (-(j + 2))))) hB)
      let C := mmBall d B t (mmScale ^ (-(j + 1)) / 2)
      let r := mmLoop d j k (by classical exact B \ C)
      ((t, B, C) :: r.1, r.2)
    else ([], B)

private lemma mmLoop_inv (d : ℕ) (j : ℤ) (k : ℕ) (B : Finset (Fin d → ℝ)) :
    let r := mmLoop d j k B
    r.1.length ≤ k ∧ r.2 ⊆ B ∧ (∀ q ∈ r.1, q.1 ∈ q.2.1 ∧ q.2.1 ⊆ B ∧
      q.2.2 = mmBall d q.2.1 q.1 (mmScale ^ (-(j + 1)) / 2) ∧
      (∀ x ∈ q.2.1, gaussianWidth d (mmBall d q.2.1 x (mmScale ^ (-(j + 2)))) ≤
        gaussianWidth d (mmBall d q.2.1 q.1 (mmScale ^ (-(j + 2)))))) ∧
    (∀ x ∈ B, x ∈ r.2 ∨ ∃ q ∈ r.1, x ∈ q.2.2) ∧
    (r.2.Nonempty → r.1.length = k) ∧
    (∀ i i' : ℕ, (hi : i < r.1.length) → (hi' : i' < r.1.length) → i < i' →
      ∀ x ∈ r.1[i'].2.1, x ∈ r.1[i].2.1 ∧ x ∉ r.1[i].2.2) ∧
    (∀ q ∈ r.1, ∀ x ∈ r.2, x ∈ q.2.1 ∧ x ∉ q.2.2) := by
  classical
  induction k generalizing B with
  | zero => simp [mmLoop]
  | succ k ih =>
    by_cases hB : B.Nonempty
    · let sc := fun s ↦ gaussianWidth d (mmBall d B s (mmScale ^ (-(j + 2))))
      set t := Classical.choose (Finset.exists_max_image B sc hB)
      have ht := Classical.choose_spec (Finset.exists_max_image B sc hB)
      set C := mmBall d B t (mmScale ^ (-(j + 1)) / 2)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (B \ C)
      dsimp only; rw [show mmLoop d j (k + 1) B = ((t, B, C) :: (mmLoop d j k (B \ C)).1,
        (mmLoop d j k (B \ C)).2) by simp [mmLoop, hB, t, C, sc]]
      refine ⟨by simpa using Nat.succ_le_succ h1, h2.trans Finset.sdiff_subset,
        fun q hq ↦ ?_, fun x hx ↦ ?_, fun h ↦ by simp [h5 h], fun i i' hi hi' hlt x hx ↦ ?_,
        fun q hq x hx ↦ ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨ht.1, le_rfl, rfl, ht.2⟩
        · obtain ⟨a, b, c, e⟩ := h3 q hq'; exact ⟨a, b.trans Finset.sdiff_subset, c, e⟩
      · by_cases hxC : x ∈ C; · exact Or.inr ⟨(t, B, C), List.mem_cons_self, hxC⟩
        exact (h4 x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)).imp id fun ⟨q, hq, hxq⟩ ↦
          ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
      · cases i with
        | zero =>
          cases i' with
          | zero => omega
          | succ i' =>
            exact Finset.mem_sdiff.mp
              ((h3 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hi'))).2.1 hx)
        | succ i =>
          cases i' with
          | zero => omega
          | succ i' =>
            exact h6 i i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
              (Nat.lt_of_succ_lt_succ hlt) x hx
      · rcases List.mem_cons.mp hq with rfl | hq'
        exacts [Finset.mem_sdiff.mp (h2 hx), h7 q hq' x hx]
    · dsimp only; rw [show mmLoop d j (k + 1) B = ([], B) by simp [mmLoop, hB]]
      exact ⟨Nat.zero_le _, le_rfl, by simp, fun _ hx ↦ Or.inl hx, fun h ↦ absurd h hB,
        fun _ _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _), by simp⟩

private lemma mmSplit {d : ℕ} (A : Finset (Fin d → ℝ)) (j : ℤ) (M : ℕ) (hM : 2 ≤ M) :
    ∃ ch : List (Finset (Fin d → ℝ) × ℤ), ch.length ≤ M ∧
      (∀ p ∈ ch, p.1.Nonempty ∧ p.1 ⊆ A ∧ (p.2 = j ∨ p.2 = j + 1)) ∧
      (∀ x ∈ A, ∃ p ∈ ch, x ∈ p.1) ∧
      (∀ p ∈ ch, p.2 = j + 1 → ∀ x ∈ p.1, ∀ y ∈ p.1,
        euclideanDist d x y ≤ mmScale ^ (-(j + 1))) ∧
      (∀ p ∈ ch, p.2 = j → ∀ t ∈ p.1,
        (1 / 800 : ℝ) * (mmScale ^ (-(j + 1))) * √(Real.log M) +
          gaussianWidth d (mmBall d p.1 t (mmScale ^ (-(j + 2)))) ≤ gaussianWidth d A) := by
  classical
  have hr : (0 : ℝ) < mmScale := by norm_num [mmScale]
  have hr1 : (0 : ℝ) < mmScale ^ (-(j + 1)) := zpow_pos hr _
  have hr2 : (0 : ℝ) < mmScale ^ (-(j + 2)) := zpow_pos hr _
  obtain ⟨hlen, hBend, hmq, hcov, hfull, hch, hend⟩ := mmLoop_inv d j (M - 1) A
  set r := mmLoop d j (M - 1) A
  let cr := r.1.map fun q ↦ (q.2.2, j + 1)
  let ch := if r.2.Nonempty then (r.2, j) :: cr else cr
  have hmc (p : Finset (Fin d → ℝ) × ℤ) (hp : p ∈ ch) :
      (r.2.Nonempty ∧ p = (r.2, j)) ∨ p ∈ cr := by
    by_cases h : r.2.Nonempty
    · simp only [ch, h, ite_true, List.mem_cons] at hp; exact hp.imp (fun e ↦ ⟨h, e⟩) id
    · simp only [ch, h, ite_false] at hp; exact Or.inr hp
  refine ⟨ch, by by_cases h : r.2.Nonempty <;> simp [ch, h, cr] <;> omega,
    fun p hp ↦ ?_, fun x hx ↦ ?_, fun p hp hs x hx y hy ↦ ?_, fun p hp hs t ht ↦ ?_⟩
  · rcases hmc p hp with ⟨h, rfl⟩ | hp'; · exact ⟨h, hBend, Or.inl rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'; obtain ⟨h1, h2, h3, _⟩ := hmq q hq
    exact ⟨⟨q.1, h3 ▸ mem_mmBall.mpr ⟨h1, by rw [euclideanDist_self]; exact (half_pos hr1).le⟩⟩,
      fun x hx ↦ h2 (mem_mmBall.mp (h3 ▸ hx)).1, Or.inr rfl⟩
  · rcases hcov x hx with h | ⟨q, hq, hxq⟩
    · exact ⟨(r.2, j), by simp [ch, show r.2.Nonempty from ⟨x, h⟩], h⟩
    · have hm : (q.2.2, j + 1) ∈ cr := List.mem_map.mpr ⟨q, hq, rfl⟩
      exact ⟨(q.2.2, j + 1), by by_cases h : r.2.Nonempty <;> simp [ch, h, hm], hxq⟩
  · rcases hmc p hp with ⟨_, rfl⟩ | hp'; · omega
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'; obtain ⟨_, _, h3, _⟩ := hmq q hq
    rw [h3] at hx hy; have h1 := (mem_mmBall.mp hx).2; have h2 := (mem_mmBall.mp hy).2
    rw [euclideanDist_comm] at h2; linarith [euclideanDist_triangle d x q.1 y]
  · rcases hmc p hp with ⟨hrem, rfl⟩ | hp'
    · have hle := hfull hrem
      let c : Fin M → Fin d → ℝ := fun i ↦ if h : i.val < r.1.length then r.1[i.val].1 else t
      let S : Fin M → Finset (Fin d → ℝ) := fun i ↦
        if h : i.val < r.1.length then mmBall d r.1[i.val].2.1 r.1[i.val].1 (mmScale ^ (-(j + 2)))
        else mmBall d r.2 t (mmScale ^ (-(j + 2)))
      have hsep : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ →
          mmScale ^ (-(j + 1)) / 2 ≤ euclideanDist d (c i₁) (c i₂) := by
        have hp' (i₁ i₂ : Fin M) (hlt : i₁.val < i₂.val) :
            mmScale ^ (-(j + 1)) / 2 ≤ euclideanDist d (c i₁) (c i₂) := by
          have h1 : i₁.val < r.1.length := by omega
          have hq1 := hmq r.1[i₁.val] (List.getElem_mem h1)
          have hni : c i₂ ∉ r.1[i₁.val].2.2 ∧ c i₂ ∈ r.1[i₁.val].2.1 := by
            by_cases h2 : i₂.val < r.1.length
            · have hm := hch i₁.val i₂.val h1 h2 hlt _ (hmq _ (List.getElem_mem h2)).1
              simpa [c, h2] using ⟨hm.2, hm.1⟩
            · have hm := hend _ (List.getElem_mem h1) t ht; simpa [c, h2] using ⟨hm.2, hm.1⟩
          simp only [c, h1, dite_eq_left]; rw [hq1.2.2.1, mem_mmBall] at hni; push Not at hni
          rw [euclideanDist_comm]; exact (hni.1 hni.2).le
        intro i₁ i₂ hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hp' i₁ i₂ hlt
        · rw [euclideanDist_comm]; exact hp' i₂ i₁ hgt
      have hRad : mmScale ^ (-(j + 2)) = (mmScale ^ (-(j + 1)) / 2) / 1600 := by
        rw [show -(j + 2) = -(j + 1) - 1 by ring, zpow_sub₀ hr.ne', zpow_one]
        norm_num [mmScale]; ring
      have hSne (i : Fin M) : (S i).Nonempty := by
        by_cases h : i.val < r.1.length
        · refine ⟨r.1[i.val].1, ?_⟩
          simp only [S, h, dite_eq_left, mem_mmBall, euclideanDist_self]
          exact ⟨(hmq _ (List.getElem_mem h)).1, hr2.le⟩
        · refine ⟨t, ?_⟩
          simp only [S, h, dite_false, mem_mmBall, euclideanDist_self]
          exact ⟨ht, hr2.le⟩
      have hSrad (i : Fin M) (s : Fin d → ℝ) (hs : s ∈ S i) :
          euclideanDist d s (c i) ≤ (mmScale ^ (-(j + 1)) / 2) / 1600 := by
        rw [← hRad]; by_cases h : i.val < r.1.length <;>
          simp only [S, c, h, dite_eq_left, dite_false] at hs ⊢ <;> exact (mem_mmBall.mp hs).2
      have hSsub : Finset.univ.biUnion S ⊆ A := fun x hx ↦ by
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx; by_cases h : i.val < r.1.length
        · simp only [S, h, dite_eq_left] at hxi
          exact (hmq _ (List.getElem_mem h)).2.1 (mem_mmBall.mp hxi).1
        · simp only [S, h, dite_false] at hxi; exact hBend (mem_mmBall.mp hxi).1
      have hmin : gaussianWidth d (mmBall d r.2 t (mmScale ^ (-(j + 2)))) ≤
          Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
            (fun i : Fin M ↦ gaussianWidth d (S i)) := Finset.le_inf' _ _ fun i _ ↦ by
        by_cases h : i.val < r.1.length
        · simp only [S, h, dite_eq_left]
          have hsr : r.2 ⊆ r.1[i.val].2.1 := fun x hx ↦ (hend _ (List.getElem_mem h) x hx).1
          exact (gaussianWidth_mono d fun x hx ↦ mem_mmBall.mpr
            ⟨hsr (mem_mmBall.mp hx).1, (mem_mmBall.mp hx).2⟩).trans
            ((hmq _ (List.getElem_mem h)).2.2.2 t (hsr ht))
        · simp only [S, h, dite_false]; exact le_rfl
      linarith [talagrand_growth_condition hM (half_pos hr1) c hsep S hSne hSrad,
        gaussianWidth_mono d hSsub]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp'; omega

private lemma mmInitScale {d : ℕ} {T : Finset (Fin d → ℝ)} (hT : T.Nonempty)
    (hc : 2 ≤ T.card) :
    ∃ j₀ : ℤ, (∀ x ∈ T, ∀ y ∈ T, euclideanDist d x y ≤ mmScale ^ (-j₀)) ∧
      mmScale ^ (-j₀) ≤ mmScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T := by
  classical
  obtain ⟨⟨x₀, y₀⟩, hxy₀, hmax⟩ :=
    Finset.exists_max_image (T ×ˢ T) (fun p ↦ euclideanDist d p.1 p.2) (hT.product hT)
  set D := euclideanDist d x₀ y₀
  have hD : ∀ x ∈ T, ∀ y ∈ T, euclideanDist d x y ≤ D := fun x hx y hy ↦
    hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hDp : 0 < D := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact (lt_of_le_of_ne (euclideanDist_nonneg d u v)
      (Ne.symm (mt euclideanDist_eq_zero.mp huv))).trans_le (hD u hu v hv)
  have hne : x₀ ≠ y₀ := fun e ↦ hDp.ne' (by simp [D, e])
  have hsud := sudakov_minoration d {x₀, y₀} hDp.le fun x hx y hy h ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl h
    · rw [Finset.mem_singleton.mp hy']
    · rw [Finset.mem_singleton.mp hx', euclideanDist_comm]
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at h; exact absurd rfl h
  rw [Finset.card_pair hne] at hsud
  have hW : (1 / 200 : ℝ) * D * √(Real.log 2) ≤ gaussianWidth d T :=
    hsud.trans <| gaussianWidth_mono d fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | h'
      · exact (Finset.mem_product.mp hxy₀).1
      · rw [Finset.mem_singleton.mp h']; exact (Finset.mem_product.mp hxy₀).2
  have hr : (0 : ℝ) < mmScale := by norm_num [mmScale]
  have hlr : 0 < Real.log mmScale := Real.log_pos (by norm_num [mmScale])
  set k : ℤ := ⌈Real.log D / Real.log mmScale⌉
  refine ⟨-k, fun x hx y hy ↦ ?_, ?_⟩
  · rw [neg_neg]; exact (hD x hx y hy).trans <| by
      rw [← Real.exp_log hDp, ← Real.rpow_intCast, Real.rpow_def_of_pos hr, mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hlr).mp (Int.le_ceil _))
  · rw [neg_neg]
    have h1 : mmScale ^ (k - 1) ≤ D := by
      have hlt : ((k : ℝ) - 1) * Real.log mmScale < Real.log D :=
        (lt_div_iff₀ hlr).mp (by linarith [Int.ceil_lt_add_one (Real.log D / Real.log mmScale)])
      rw [← Real.exp_log hDp, ← Real.rpow_intCast, Real.rpow_def_of_pos hr, Int.cast_sub,
        Int.cast_one, mul_comm]
      exact (Real.exp_lt_exp.mpr hlt).le
    have hrk : mmScale ^ k ≤ mmScale * D := by
      rw [show k = (k - 1) + 1 by ring, zpow_add_one₀ hr.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 hr.le
    have hl2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
    have hDW : D ≤ 200 * (1 / √(Real.log 2)) * gaussianWidth d T := by
      calc D = (D * √(Real.log 2)) * (1 / √(Real.log 2)) := by field_simp
        _ ≤ (200 * gaussianWidth d T) * (1 / √(Real.log 2)) := by nlinarith [div_pos one_pos hl2]
        _ = _ := by ring
    exact hrk.trans <| (mul_le_mul_of_nonneg_left hDW hr.le).trans_eq (by ring)

private lemma mmBranchBound {r c : ℝ} (hr : 4 ≤ r) (hc : 0 < c)
    (j : ℕ → ℤ) (W : ℕ → ℝ) (hW_nn : ∀ n, 0 ≤ W n) (hjm : ∀ n, j n ≤ j (n + 1))
    (hjs : ∀ n, j (n + 1) ≤ j n + 1) (hWd : ∀ n, W (n + 1) ≤ W n)
    (hgl : ∀ n, j (n + 1) = j n → c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) ≤ W n)
    (hgj : ∀ n m, j (n + 1) = j n → j n + 2 ≤ j m →
      c * (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-(j n + 1)) + W m ≤ W n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤
      2 * r ^ (-j 0) + (16 * √2 * r / c) * W 0 := by
  classical
  have hrp : 0 < r := by linarith
  have hWa : Antitone W := antitone_nat_of_succ_le hWd
  have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsp (n : ℕ) :
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) = √2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add zero_lt_two, mul_comm,
      ← Real.sqrt_eq_rpow]
  have hsz (z : ℤ) : r ^ (-(z + 1)) = r ^ (-z) / r := by
    rw [show -(z + 1) = -z - 1 by ring, zpow_sub₀ hrp.ne', zpow_one]
  have hgs (M : ℕ) : ∑ n ∈ Finset.range (M + 1), (2 : ℝ) ^ ((n : ℝ) / 2) ≤
      4 * (2 : ℝ) ^ ((M : ℝ) / 2) := by
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, hsp k]
      have : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      have : (4 / 3 : ℝ) ≤ √2 := by rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
      nlinarith
  set flat := (Finset.range N).filter fun n ↦ j (n + 1) = j n
  set sc := flat.image j
  have hfb : ∑ n ∈ flat, (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤ (8 * r / c) * W 0 := by
    rw [(Finset.sum_fiberwise_of_maps_to (fun _ hn ↦ Finset.mem_image_of_mem j hn) _).symm]
    have hfne (s : ℤ) (hs : s ∈ sc) : (flat.filter (fun n ↦ j n = s)).Nonempty := by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    let mx (s : ℤ) : ℕ :=
      if hs : s ∈ sc then (flat.filter (fun n ↦ j n = s)).max' (hfne s hs) else 0
    have hmm (s : ℤ) (hs : s ∈ sc) : mx s ∈ flat ∧ j (mx s) = s := by
      simpa [mx, hs] using Finset.mem_filter.mp (Finset.max'_mem _ (hfne s hs))
    have hfl (s : ℤ) (hs : s ∈ sc) :
        ∑ n ∈ flat.filter (fun n ↦ j n = s), (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n) ≤
          4 * ((2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-s)) := by
      have hsub : flat.filter (fun n ↦ j n = s) ⊆ Finset.range (mx s + 1) := fun n hn ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        simpa [mx, hs] using Finset.le_max' (flat.filter (fun n ↦ j n = s)) n hn
      calc _ = (∑ n ∈ flat.filter (fun n ↦ j n = s),
              (2 : ℝ) ^ ((n : ℝ) / 2)) * r ^ (-s) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ hn ↦ by rw [(Finset.mem_filter.mp hn).2]
        _ ≤ (4 * (2 : ℝ) ^ ((mx s : ℝ) / 2)) * r ^ (-s) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
              (hgs (mx s))) (zpow_nonneg hrp.le _)
        _ = _ := by ring
    have hpb (P : Finset ℤ) (hPs : P ⊆ sc)
        (hPg : ∀ a ∈ P, ∀ b ∈ P, a < b → a + 2 ≤ b) :
        ∑ s ∈ P, c * (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-(s + 1)) ≤ W 0 := by
      suffices hgen : ∀ (k : ℕ) (Q : Finset ℤ), Q.card = k → Q ⊆ sc →
          (∀ a ∈ Q, ∀ b ∈ Q, a < b → a + 2 ≤ b) → ∀ hQ : Q.Nonempty,
            ∑ s ∈ Q, c * (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-(s + 1)) ≤
              W (mx (Q.min' hQ)) by
        by_cases hP : P.Nonempty
        · exact (hgen P.card P rfl hPs hPg hP).trans (hWa (Nat.zero_le _))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.sum_empty]; exact hW_nn 0
      intro k; induction k with
      | zero => intro Q hQ _ _ hne; exact absurd hQ hne.card_pos.ne'
      | succ k ih =>
        intro Q hcard hQs hQg hQ; set s₀ := Q.min' hQ
        have hs₀ := Finset.min'_mem Q hQ; rw [← Finset.add_sum_erase _ _ hs₀]
        have hm₀ := hmm s₀ (hQs hs₀); have hf₀ := (Finset.mem_filter.mp hm₀.1).2
        by_cases hQ' : (Q.erase s₀).Nonempty
        · set s₁ := (Q.erase s₀).min' hQ'; have hs₁e := Finset.min'_mem _ hQ'
          have hs₁ := Finset.mem_of_mem_erase hs₁e; have hm₁ := hmm s₁ (hQs hs₁)
          have hih := ih (Q.erase s₀) (by rw [Finset.card_erase_of_mem hs₀, hcard]; omega)
            ((Finset.erase_subset _ _).trans hQs) (fun a ha b hb hlt ↦
              hQg a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hlt) hQ'
          have hst := hgj (mx s₀) (mx s₁) hf₀ (by
            rw [hm₀.2, hm₁.2]; exact hQg s₀ hs₀ s₁ hs₁
              (lt_of_le_of_ne (Finset.min'_le Q s₁ hs₁) (Finset.ne_of_mem_erase hs₁e).symm))
          rw [hm₀.2] at hst; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hQ', Finset.sum_empty, add_zero]
          have hst := hgl (mx s₀) hf₀; rwa [hm₀.2] at hst
    have hsp2 := (Finset.sum_filter_add_sum_filter_not sc (fun s : ℤ ↦ s % 2 = 0)
      (fun s ↦ c * (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-(s + 1)))).symm
    have hev := hpb (sc.filter fun s ↦ s % 2 = 0) (Finset.filter_subset _ _)
      fun _ h₁ _ h₂ hlt ↦ by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
    have hod := hpb (sc.filter fun s ↦ s % 2 ≠ 0) (Finset.filter_subset _ _)
      fun _ h₁ _ h₂ hlt ↦ by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega
    have hsc :
        ∑ s ∈ sc, c * (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-(s + 1)) ≤ 2 * W 0 := by linarith
    have hsr : ∑ s ∈ sc, (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-s) ≤ (2 * r / c) * W 0 := by
      have hrew : ∑ s ∈ sc, c * (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-(s + 1)) =
          (c / r) * ∑ s ∈ sc, (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-s) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hsz s]; ring
      rw [hrew] at hsc
      calc _ = (r / c) * ((c / r) *
              ∑ s ∈ sc, (2 : ℝ) ^ ((mx s : ℝ) / 2) * r ^ (-s)) := by field_simp
        _ ≤ (r / c) * (2 * W 0) := mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = _ := by ring
    exact ((Finset.sum_le_sum fun s hs ↦ hfl s hs).trans_eq (Finset.mul_sum ..).symm).trans <|
      (mul_le_mul_of_nonneg_left hsr (by norm_num)).trans_eq (by ring)
  set a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * r ^ (-j n)
  have ha (n : ℕ) : 0 ≤ a n := by positivity
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := hW_nn 0; have := zpow_nonneg hrp.le (-j 0); positivity
  | succ M =>
    have hspl :
        ∑ n ∈ Finset.range (M + 1), a n = a 0 + ∑ n ∈ Finset.range M, a (n + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have hst (n : ℕ) :
        a (n + 1) ≤ (1 / 2) * a n + if j (n + 1) = j n then √2 * a n else 0 := by
      by_cases hfl : j (n + 1) = j n
      · simp only [hfl, ite_true]
        linarith [ha n, show a (n + 1) = √2 * a n by dsimp only [a]; rw [hsp n, hfl]; ring]
      · simp only [hfl, ite_false, add_zero]
        have hinc : j (n + 1) = j n + 1 := by have := hjm n; have := hjs n; omega
        rw [show a (n + 1) = (√2 / r) * a n by dsimp only [a]; rw [hsp n, hinc, hsz]; ring]
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hrp zero_lt_two).mpr (by linarith)) (ha n)
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range M) ↦ hst n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter] at h1
    have hsubM := Finset.range_mono (Nat.le_succ M)
    have hp1 := Finset.sum_le_sum_of_subset_of_nonneg hsubM fun n _ _ ↦ ha n
    have hp2 : ∑ n ∈ (Finset.range M).filter (fun n ↦ j (n + 1) = j n), √2 * a n ≤
        √2 * ∑ n ∈ flat, a n := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hsubM) fun n _ _ ↦ ha n) (Real.sqrt_nonneg 2)
    have ha0 : a 0 = r ^ (-j 0) := by simp [a]
    have hfb' : √2 * ∑ n ∈ flat, a n ≤ (8 * √2 * r / c) * W 0 :=
      (mul_le_mul_of_nonneg_left hfb (Real.sqrt_nonneg 2)).trans_eq (by ring)
    have h16 : (16 * √2 * r / c) * W 0 = 2 * ((8 * √2 * r / c) * W 0) := by ring
    linarith

private noncomputable def mmNode (d n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) :
    List (Finset (Fin d → ℝ) × ℤ) :=
  Classical.choose (mmSplit p.1 p.2 (2 ^ (2 ^ n)) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))

private noncomputable def mmLevel (d : ℕ) (T : Finset (Fin d → ℝ)) (j₀ : ℤ) :
    ℕ → List (Finset (Fin d → ℝ) × ℤ)
  | 0 => [(T, j₀)]
  | n + 1 => (mmLevel d T j₀ n).flatMap (mmNode d n)

private lemma mmLevel_props {d : ℕ} {T : Finset (Fin d → ℝ)} {j₀ : ℤ} (hT : T.Nonempty)
    (hj₀_d : ∀ x ∈ T, ∀ y ∈ T, euclideanDist d x y ≤ mmScale ^ (-j₀)) :
    (∀ n, ∀ p ∈ mmLevel d T j₀ n, p.1.Nonempty ∧ p.1 ⊆ T) ∧
    (∀ n, ∀ p ∈ mmLevel d T j₀ n,
      ∀ x ∈ p.1, ∀ y ∈ p.1, euclideanDist d x y ≤ mmScale ^ (-p.2)) ∧
    (∀ n, (mmLevel d T j₀ n).length ≤ 2 ^ (2 ^ n - 1)) := by
  have hsp (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) := Classical.choose_spec
    (mmSplit p.1 p.2 (2 ^ (2 ^ n)) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => intro p hp; simp only [mmLevel, List.mem_singleton] at hp; subst hp
              exact ⟨hT, le_rfl⟩
    | succ n ih =>
      intro q hq; obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hq
      obtain ⟨h1, h2, _⟩ := (hsp n p).2.1 q hc; exact ⟨h1, h2.trans (ih p hp).2⟩
  · induction n with
    | zero => intro p hp; simp only [mmLevel, List.mem_singleton] at hp; subst hp; exact hj₀_d
    | succ n ih =>
      intro q hq x hx y hy; obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hq
      obtain ⟨_, hm, _, hd, _⟩ := hsp n p; obtain ⟨_, hs, hsc⟩ := hm q hc
      rcases hsc with e | e
      · rw [e]; exact ih p hp x (hs hx) y (hs hy)
      · rw [e]; exact hd q hc e x hx y hy
  · induction n with
    | zero => simp [mmLevel]
    | succ n ih =>
      have hfl : ∀ L : List (Finset (Fin d → ℝ) × ℤ),
          (∀ p ∈ L, (mmNode d n p).length ≤ 2 ^ (2 ^ n)) →
          (L.flatMap (mmNode d n)).length ≤ L.length * 2 ^ (2 ^ n) := fun L hL ↦ by
        induction L with
        | nil => simp
        | cons a l ihl =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have := hL a List.mem_cons_self
          have := ihl fun p hp ↦ hL p (List.mem_cons_of_mem _ hp); omega
      have hpow : 2 ^ (2 ^ n - 1) * 2 ^ (2 ^ n) = 2 ^ (2 ^ (n + 1) - 1) := by
        rw [← pow_add]; congr 1; have := Nat.one_le_pow n 2 (by norm_num); rw [pow_succ]; omega
      exact ((hfl _ fun p _ ↦ (hsp n p).1).trans (Nat.mul_le_mul_right _ ih)).trans_eq hpow

private lemma mmBranch_tsum_le {d : ℕ} {T : Finset (Fin d → ℝ)} {j₀ : ℤ}
    {S : ℕ → Finset (Fin d → ℝ)}
    (hdiam : ∀ n, ∀ p ∈ mmLevel d T j₀ n,
      ∀ x ∈ p.1, ∀ y ∈ p.1, euclideanDist d x y ≤ mmScale ^ (-p.2))
    (hS_rep : ∀ n, ∀ p ∈ mmLevel d T j₀ n, ∃ s ∈ S n, s ∈ p.1)
    (hj₀_w : mmScale ^ (-j₀) ≤ mmScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T)
    {t : Fin d → ℝ} (ht : t ∈ T) :
    ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ s ∈ S n, ENNReal.ofReal (euclideanDist d t s)) ≤
      ENNReal.ofReal ((200000000 : ℝ) * gaussianWidth d T) := by
  classical
  have hsp (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) := Classical.choose_spec
    (mmSplit p.1 p.2 (2 ^ (2 ^ n)) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow n 2 (by norm_num)))))
  let Nd (n : ℕ) := {p : Finset (Fin d → ℝ) × ℤ // p ∈ mmLevel d T j₀ n ∧ t ∈ p.1}
  let step : ∀ n, Nd n → Nd (n + 1) := fun n prev ↦
    let hc := (hsp n prev.val).2.2.1 t prev.property.2
    ⟨Classical.choose hc, by simp only [mmLevel, List.mem_flatMap]; exact ⟨prev.val,
        prev.property.1,
      (Classical.choose_spec hc).1⟩, (Classical.choose_spec hc).2⟩
  let br : ∀ n, Nd n := Nat.rec (motive := Nd) ⟨(T, j₀), by simp [mmLevel], ht⟩ step
  set j : ℕ → ℤ := fun n ↦ (br n).val.2
  set W : ℕ → ℝ := fun n ↦ gaussianWidth d (br n).val.1
  have hbc (n : ℕ) := (Classical.choose_spec ((hsp n (br n).val).2.2.1 t (br n).property.2)).1
  have hbs (n : ℕ) := ((hsp n (br n).val).2.1 (br (n + 1)).val (hbc n)).2.1
  have hjc (n : ℕ) := ((hsp n (br n).val).2.1 (br (n + 1)).val (hbc n)).2.2
  have hjm (n : ℕ) : j n ≤ j (n + 1) := by dsimp only [j]; rcases hjc n with h | h <;> omega
  have hjs (n : ℕ) : j (n + 1) ≤ j n + 1 := by dsimp only [j]; rcases hjc n with h | h <;> omega
  have hba : ∀ {a b : ℕ}, a ≤ b → (br b).val.1 ⊆ (br a).val.1 := fun hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact (hbs _).trans ih
  have hslp (n : ℕ) : √(Real.log ((2 : ℝ) ^ (2 ^ n : ℕ))) =
      √(Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.log_pow, Real.sqrt_mul (by positivity), mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul zero_le_two]; ring_nf
  set c_e : ℝ := (1 / 800 : ℝ) * √(Real.log 2)
  have hce : 0 < c_e := mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))
  have hgc (n : ℕ) (hfl : j (n + 1) = j n) :
      c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-(j n + 1)) +
        gaussianWidth d (mmBall d (br (n + 1)).val.1 t (mmScale ^ (-(j n + 2)))) ≤ W n := by
    have h := (hsp n (br n).val).2.2.2.2 (br (n + 1)).val (hbc n) hfl t (br (n + 1)).property.2
    push_cast at h; rw [hslp n] at h
    have heq : (1 / 800 : ℝ) * mmScale ^ (-(j n + 1)) *
        (√(Real.log 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) =
        c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-(j n + 1)) := by dsimp only [c_e]; ring
    linarith
  have hgj (n m : ℕ) (hfl : j (n + 1) = j n) (hjm' : j n + 2 ≤ j m) :
      c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-(j n + 1)) + W m ≤ W n := by
    have hnm : n + 1 ≤ m := by
      by_contra hlt; push Not at hlt; have := monotone_nat_of_le_succ hjm hlt.le; omega
    have hsb : (br m).val.1 ⊆ mmBall d (br (n + 1)).val.1 t (mmScale ^ (-(j n + 2))) := fun x hx ↦
      mem_mmBall.mpr ⟨hba hnm hx, (hdiam m (br m).val (br m).property.1 x hx t
          (br m).property.2).trans
        (zpow_le_zpow_right₀ (by norm_num [mmScale] : (1 : ℝ) ≤ mmScale)
          (show -(j m) ≤ -(j n + 2) by omega))⟩
    linarith [hgc n hfl, gaussianWidth_mono d hsb]
  set B_c : ℝ := 2 * mmScale ^ (-j₀) + (16 * √2 * mmScale / c_e) * gaussianWidth d T
  have hB : B_c ≤ (200000000 : ℝ) * gaussianWidth d T := by
    have hl2 : (1 / 2 : ℝ) ≤ √(Real.log 2) :=
      (Real.le_sqrt (by norm_num) (by linarith [Real.log_two_gt_d9])).mpr
        (by linarith [Real.log_two_gt_d9])
    have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hi2 : 1 / √(Real.log 2) ≤ 2 :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).mpr (by linarith)
    have hW0 := gaussianWidth_nonneg d T
    have hB1 : 2 * mmScale ^ (-j₀) ≤ 2560000 * gaussianWidth d T :=
      ((mul_le_mul_of_nonneg_left hj₀_w zero_le_two).trans
        (by gcongr : 2 * (mmScale * 200 * (1 / √(Real.log 2)) * gaussianWidth d T) ≤
          2 * (mmScale * 200 * 2 * gaussianWidth d T))).trans_eq (by norm_num [mmScale]; ring)
    have hcg : (1 / 1600 : ℝ) ≤ c_e := by dsimp only [c_e]; linarith
    have hB2 : (16 * √2 * mmScale / c_e) * gaussianWidth d T ≤ 163840000 * gaussianWidth d T :=
      mul_le_mul_of_nonneg_right
        (((by gcongr : 16 * √2 * mmScale / c_e ≤ 16 * 2 * mmScale / c_e).trans
          (by gcongr : 16 * 2 * mmScale / c_e ≤ 16 * 2 * mmScale / (1 / 1600))).trans_eq
          (by norm_num [mmScale])) hW0
    dsimp only [B_c]; linarith
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hgl (n : ℕ) (hfl : j (n + 1) = j n) :
      c_e * (2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-(j n + 1)) ≤ W n := by
    have := gaussianWidth_nonneg d (mmBall d (br (n + 1)).val.1 t (mmScale ^ (-(j n + 2))))
    linarith [hgc n hfl]
  have hbrN := mmBranchBound (r := mmScale) (by norm_num [mmScale]) hce j W
    (fun _ ↦ gaussianWidth_nonneg d _) hjm hjs (fun n ↦ gaussianWidth_mono d (hbs n)) hgl hgj N
  calc ∑ n ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
          (⨅ s ∈ S n, ENNReal.ofReal (euclideanDist d t s))
      ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-j n)) :=
        Finset.sum_le_sum fun n _ ↦ by
          obtain ⟨s, hsS, hb⟩ := hS_rep n (br n).val (br n).property.1
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right ((iInf₂_le s hsS).trans
            (ENNReal.ofReal_le_ofReal (hdiam n (br n).val (br n).property.1 t
                (br n).property.2 s hb))) _
    _ = ENNReal.ofReal (∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) * mmScale ^ (-j n)) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by
          have hrp : (0 : ℝ) < mmScale := by norm_num [mmScale]
          exact mul_nonneg (by positivity) (zpow_nonneg hrp.le _)).symm
    _ ≤ ENNReal.ofReal B_c := ENNReal.ofReal_le_ofReal hbrN
    _ ≤ ENNReal.ofReal ((200000000 : ℝ) * gaussianWidth d T) := ENNReal.ofReal_le_ofReal hB

/-- **Talagrand's Majorizing Measures Theorem (lower bound on Gaussian width, standard
Euclidean)**: `γ_2(T, ‖· - ·‖₂) ≤ 200000000 · gaussianWidth d T`. -/
theorem gammaFunctional_two_le_gaussianWidth (d : ℕ) (T : Finset (Fin d → ℝ)) :
    gammaFunctional 2 (T : Set (Fin d → ℝ)) (euclideanDist d) ≤
      (200000000 : ℝ) * gaussianWidth d T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT; · simp
  by_cases hcard : T.card ≤ 1
  · obtain ⟨t₀, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hT.card_pos); simp
  push Not at hcard; obtain ⟨j₀, hj₀_d, hj₀_w⟩ := mmInitScale hT hcard
  obtain ⟨hne, hdiam, hlen⟩ := mmLevel_props hT hj₀_d
  let reps (n : ℕ) : Finset (Fin d → ℝ) :=
    ((mmLevel d T j₀ n).attach.map fun p ↦ Classical.choose (hne n p.val p.property).1).toFinset
  have hrsub (n : ℕ) : reps n ⊆ T := fun s hs ↦ by
    simp only [reps, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at hs
    obtain ⟨p, hp, rfl⟩ := hs; exact (hne n p hp).2 (Classical.choose_spec (hne n p hp).1)
  have hrcard (n : ℕ) : (reps n).card ≤ (mmLevel d T j₀ n).length :=
    (List.toFinset_card_le _).trans (by simp)
  have hrmem (n : ℕ) (p : Finset (Fin d → ℝ) × ℤ) (hp : p ∈ mmLevel d T j₀ n) :
      ∃ s ∈ reps n, s ∈ p.1 :=
    ⟨Classical.choose (hne n p hp).1, by
      simp only [reps, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨p, hp, rfl⟩, Classical.choose_spec (hne n p hp).1⟩
  let S : ℕ → Finset (Fin d → ℝ) := fun n ↦ (Finset.range (n + 1)).biUnion reps
  have hSadm : IsAdmissibleSeq (T : Set (Fin d → ℝ)) S := by
    refine isAdmissibleSeq_def.mpr ⟨fun n s hs ↦ ?_, fun n s hs ↦ ?_, ?_, fun n ↦ ?_⟩
    · obtain ⟨k, _, hsk⟩ := Finset.mem_biUnion.mp hs; exact hrsub k hsk
    · obtain ⟨k, hk, hsk⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hsk⟩
    · have hle : (reps 0).card ≤ 1 := (hrcard 0).trans (by simp [mmLevel])
      obtain ⟨s, hs, _⟩ := hrmem 0 (T, j₀) (by simp [mmLevel])
      have := Finset.Nonempty.card_pos ⟨s, hs⟩; rw [show S 0 = reps 0 by simp [S]]; omega
    · have hspow : ∀ m : ℕ,
          ∑ k ∈ Finset.range (m + 1), 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hh : 2 ^ (2 ^ (m + 1) - 1) + 2 ^ (2 ^ (m + 1) - 1) = 2 ^ (2 ^ (m + 1)) := by
            rw [← two_mul, ← pow_succ']; congr 1
            have := Nat.one_le_pow (m + 1) 2 (by norm_num); omega
          have hl : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ (m + 1) - 1) :=
            Nat.pow_le_pow_right (by norm_num) <| by
              have := Nat.one_le_pow m 2 (by norm_num); rw [pow_succ]; omega
          omega
      exact (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun k _ ↦ (hrcard k).trans (hlen k))).trans (hspow n)
  exact gammaFunctional_le_of_isAdmissibleSeq hSadm
    (mul_nonneg (by norm_num) (gaussianWidth_nonneg d T)) fun t ht ↦
      mmBranch_tsum_le hdiam (fun n p hp ↦ by
        obtain ⟨s, hr, hb⟩ := hrmem n p hp
        exact ⟨s, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hr⟩, hb⟩)
        hj₀_w ht

/-- **Talagrand's Majorizing Measures Theorem (upper bound on Gaussian width, standard Euclidean)**:
for every finite subset `T ⊆ ℝ^d`, `gaussianWidth d T ≤ 365 · γ_2(T, ‖· - ·‖₂)`. -/
theorem gaussianWidth_le_gammaFunctional_two (d : ℕ) (T : Finset (Fin d → ℝ)) :
    gaussianWidth d T ≤ 365 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (euclideanDist d) := by
  rcases T.eq_empty_or_nonempty with rfl | hT; · simp
  rw [gaussianWidth_def, dite_eq_left hT]
  have hdist : (fun x y : Fin d → ℝ ↦ Real.sqrt (∑ i : Fin d, (x i - y i) ^ 2)) =
      euclideanDist d := funext fun x ↦ funext fun y ↦ (euclideanDist_def d x y).symm
  rw [← hdist]; exact gaussian_process_integral_sup_le hT

/-- **Talagrand's Majorizing Measures Theorem (two-sided, finite sets, standard Euclidean)**:
`(1 / 200000000) · γ_2(T, ‖· - ·‖₂) ≤ gaussianWidth d T ≤ 365 · γ_2(T, ‖· - ·‖₂)`. -/
theorem majorizing_measures_finset_standard (d : ℕ) (T : Finset (Fin d → ℝ)) :
    (1 / 200000000 : ℝ) * gammaFunctional 2 (T : Set (Fin d → ℝ)) (euclideanDist d) ≤
        gaussianWidth d T ∧
      gaussianWidth d T ≤ 365 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (euclideanDist d) :=
  ⟨by linarith [gammaFunctional_two_le_gaussianWidth d T],
   gaussianWidth_le_gammaFunctional_two d T⟩

private noncomputable def scaleVec {d : ℕ} (μ : Fin d → ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ := fun i ↦ Real.sqrt (μ i) * x i

private lemma continuous_scaleVec {d : ℕ} (μ : Fin d → ℝ) : Continuous (scaleVec μ) :=
  continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma inner_scaleVec_comm {d : ℕ} (μ g t : Fin d → ℝ) :
    ∑ i : Fin d, scaleVec μ g i * t i = ∑ i : Fin d, g i * scaleVec μ t i :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [scaleVec]; ring

private lemma continuous_inner_left {d : ℕ} (t : Fin d → ℝ) :
    Continuous (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) := by fun_prop

private lemma continuous_inner_right {d : ℕ} (g : Fin d → ℝ) :
    Continuous (fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) := by fun_prop

/-- Integrability of `g ↦ sup_{t ∈ T} ∑ i, g i * t i` for finite nonempty `T ⊆ ℝ^d` under
the weighted Gaussian product measure. -/
theorem integrable_finset_sup'_weighted_gaussian {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    Integrable (fun g : Fin d → ℝ ↦ T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i))
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  classical
  have hmp : MeasurePreserving (scaleVec μ) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) :=
    ⟨(continuous_scaleVec μ).measurable, map_mul_sqrt_pi_gaussianReal hμ⟩
  have hcont : Continuous (fun g : Fin d → ℝ ↦
      T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)) :=
    Continuous.finset_sup'_apply hT fun t _ ↦ continuous_inner_left t
  rw [← hmp.integrable_comp hcont.aestronglyMeasurable]
  have heq :
      (fun g : Fin d → ℝ ↦ T.sup' hT (fun t ↦ ∑ i : Fin d, scaleVec μ g i * t i)) =
      fun g ↦ (T.image (scaleVec μ)).sup' (hT.image (scaleVec μ))
        (fun s ↦ ∑ i : Fin d, g i * s i) := by
    ext g; rw [Finset.sup'_image]
    exact Finset.sup'_congr hT rfl fun t _ ↦ inner_scaleVec_comm μ g t
  simpa [Function.comp_def, heq] using gaussian_process_integrable_sup (hT.image (scaleVec μ))

/-- Exact reduction of the weighted Gaussian supremum expectation on finite `T` to the
standard Gaussian width of `(T.image (fun t i ↦ √(μ i) * t i))`. -/
theorem integral_finset_sup'_weighted_eq_gaussianWidth {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)
        ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) =
      gaussianWidth d (T.image fun t i ↦ Real.sqrt (μ i) * t i) := by
  classical
  have hmp : MeasurePreserving (scaleVec μ) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) :=
    ⟨(continuous_scaleVec μ).measurable, map_mul_sqrt_pi_gaussianReal hμ⟩
  have hcont : Continuous (fun g : Fin d → ℝ ↦
      T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)) :=
    Continuous.finset_sup'_apply hT fun t _ ↦ continuous_inner_left t
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable,
    gaussianWidth_def, dite_eq_left (hT.image fun t i ↦ Real.sqrt (μ i) * t i)]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only; rw [Finset.sup'_image]
  exact Finset.sup'_congr hT rfl fun t _ ↦ inner_scaleVec_comm μ g t

/-- **Talagrand's Majorizing Measures Theorem (weighted $L_2(\mu)$, finite sets)**:
`(1 / 200000000) · γ_2(T, d_μ) ≤ 𝔼[sup_{t ∈ T} ⟨g, t⟩] ≤ 365 · γ_2(T, d_μ)`. -/
theorem majorizing_measures_finset_weighted {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    (1 / 200000000 : ℝ) *
        gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist μ) ≤
        ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ∧
      ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ≤
        365 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist μ) := by
  classical
  have hgamma :
      gammaFunctional 2 ((T.image (scaleVec μ) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))
          (euclideanDist d) =
        gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist μ) := by
    rw [Finset.coe_image]
    exact gammaFunctional_image_of_dist_eq fun x _ y _ ↦
      (weightedEuclideanDist_eq_euclideanDist_mul_sqrt hμ x y).symm
  rw [integral_finset_sup'_weighted_eq_gaussianWidth hμ hT, ← hgamma]
  exact majorizing_measures_finset_standard d (T.image (scaleVec μ))

private lemma finset_sup'_abs_eq_sup'_of_symm {d : ℕ} {T : Finset (Fin d → ℝ)}
    (hT : T.Nonempty) (hsym : ∀ t ∈ T, -t ∈ T) (g : Fin d → ℝ) :
    T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|) =
      T.sup' hT (fun t ↦ ∑ i : Fin d, g i * t i) := by
  apply le_antisymm
  · refine Finset.sup'_le hT _ fun t ht ↦ ?_
    rcases le_total 0 (∑ i : Fin d, g i * t i) with h | h
    · rw [abs_of_nonneg h]; exact Finset.le_sup' (fun s ↦ ∑ i : Fin d, g i * s i) ht
    · rw [abs_of_nonpos h, show -(∑ i : Fin d, g i * t i) = ∑ i : Fin d, g i * (-t) i by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
      exact Finset.le_sup' (fun s ↦ ∑ i : Fin d, g i * s i) (hsym t ht)
  · exact Finset.sup'_le hT _ fun t ht ↦
      (le_abs_self _).trans (Finset.le_sup' (fun s ↦ |∑ i : Fin d, g i * s i|) ht)

/-- Integrability of `g ↦ sup_{t ∈ T} |∑ i, g i * t i|` for any finite nonempty `T ⊆ ℝ^d`
under the weighted Gaussian product measure. -/
theorem integrable_finset_sup'_abs_weighted_gaussian {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Finset (Fin d → ℝ)} (hT : T.Nonempty) :
    Integrable (fun g : Fin d → ℝ ↦ T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|))
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  classical
  let Ts : Finset (Fin d → ℝ) := T ∪ T.image Neg.neg
  have hTs : Ts.Nonempty := hT.mono Finset.subset_union_left
  have hsym : ∀ t ∈ Ts, -t ∈ Ts := fun t ht ↦ by
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h; rw [neg_neg]
      exact Finset.mem_union_left _ hs
  have hcont : Continuous (fun g : Fin d → ℝ ↦
      T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)) :=
    Continuous.finset_sup'_apply hT fun t _ ↦ (continuous_inner_left t).abs
  refine (integrable_finset_sup'_weighted_gaussian hμ hTs).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  have ⟨t₀, ht₀⟩ := hT
  have hnn : 0 ≤ T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|) :=
    (abs_nonneg _).trans
      (Finset.le_sup' (f := fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) ht₀)
  rw [Real.norm_of_nonneg hnn, ← finset_sup'_abs_eq_sup'_of_symm hTs hsym g]
  exact Finset.sup'_le hT _ fun t ht ↦ Finset.le_sup'
    (f := fun s : Fin d → ℝ ↦ |∑ i : Fin d, g i * s i|) (Finset.mem_union_left _ ht)

/-- **Talagrand's Majorizing Measures Theorem (weighted $L_2(\mu)$, symmetric finite sets)**:
`(1 / 200000000) · γ_2(T, d_μ) ≤ 𝔼[sup_{t ∈ T} |⟨g, t⟩|] ≤ 365 · γ_2(T, d_μ)`. -/
theorem majorizing_measures_finset_weighted_abs_of_symm {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Finset (Fin d → ℝ)} (hT : T.Nonempty)
    (hsym : ∀ t ∈ T, -t ∈ T) :
    (1 / 200000000 : ℝ) *
        gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist μ) ≤
        ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ∧
      ∫ g : Fin d → ℝ, T.sup' hT (fun t ↦ |∑ i : Fin d, g i * t i|)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ≤
        365 * gammaFunctional 2 (T : Set (Fin d → ℝ)) (weightedEuclideanDist μ) := by
  simp_rw [finset_sup'_abs_eq_sup'_of_symm hT hsym]
  exact majorizing_measures_finset_weighted hμ hT

end FiniteMajorizingMeasures

/-! ### 3. Talagrand's Majorizing Measures Theorem — General Bounded Sets -/

section BoundedMajorizingMeasures

private lemma inner_abs_le_of_subset_closedBall {d : ℕ} {R : ℝ} {T : Set (Fin d → ℝ)}
    (hT : T ⊆ Metric.closedBall (0 : Fin d → ℝ) R) (g : Fin d → ℝ) {t : Fin d → ℝ}
    (ht : t ∈ T) : |∑ i : Fin d, g i * t i| ≤ R * ∑ i : Fin d, |g i| := by
  have ht_norm : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hT ht
  calc |∑ i : Fin d, g i * t i|
      ≤ ∑ i : Fin d, |g i * t i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |g i| * |t i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |g i| * R := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm t i).trans ht_norm) (abs_nonneg _)
    _ = R * ∑ i : Fin d, |g i| := by rw [← Finset.sum_mul, mul_comm]

private lemma bddAbove_inner_image {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) (g : Fin d → ℝ) :
    BddAbove ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) := by
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨R * ∑ i : Fin d, |g i|, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (le_abs_self _).trans (inner_abs_le_of_subset_closedBall hTR g ht)

private lemma bddAbove_abs_inner_image {d : ℕ} {T : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded T) (g : Fin d → ℝ) :
    BddAbove ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T) := by
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  exact ⟨R * ∑ i : Fin d, |g i|, by
    rintro _ ⟨t, ht, rfl⟩; exact inner_abs_le_of_subset_closedBall hTR g ht⟩

private lemma sSup_abs_eq_sSup_of_symm {d : ℕ} {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) (hsym : ∀ t ∈ T, -t ∈ T) (g : Fin d → ℝ) :
    sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T) =
      sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) := by
  apply le_antisymm
  · refine csSup_le (hT.image _) ?_; rintro _ ⟨t, ht, rfl⟩; dsimp only
    rcases le_total 0 (∑ i : Fin d, g i * t i) with h | h
    · rw [abs_of_nonneg h]; exact le_csSup (bddAbove_inner_image hbdd g) ⟨t, ht, rfl⟩
    · rw [abs_of_nonpos h, show -(∑ i : Fin d, g i * t i) = ∑ i : Fin d, g i * (-t) i by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
      exact le_csSup (bddAbove_inner_image hbdd g) ⟨-t, hsym t ht, rfl⟩
  · refine csSup_le (hT.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    exact (le_abs_self _).trans (le_csSup (bddAbove_abs_inner_image hbdd g) ⟨t, ht, rfl⟩)

private lemma exists_increasing_finset_nets {d : ℕ} {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) :
    ∃ F : ℕ → Finset (Fin d → ℝ),
      (∀ k, (F k).Nonempty) ∧ (∀ k, (F k : Set (Fin d → ℝ)) ⊆ T) ∧
      (∀ k, F k ⊆ F (k + 1)) ∧
      (∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹) := by
  classical
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ); obtain ⟨t₀, ht₀⟩ := hT
  have hR : 0 ≤ R :=
    (norm_nonneg t₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hTR ht₀)
  let r_nn : ℝ≥0 := ⟨R, hR⟩
  have hT' : T ⊆ Metric.closedBall (0 : Fin d → ℝ) (r_nn : ℝ) := hTR
  have hcov : ∀ k : ℕ, ∃ N : Finset (Fin d → ℝ), (N : Set (Fin d → ℝ)) ⊆ T ∧
      ∀ t ∈ T, ∃ s ∈ N, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦ by
    let ε_nn : ℝ≥0 := ⟨((k + 1 : ℕ) : ℝ)⁻¹, by positivity⟩
    have hε : ε_nn ≠ 0 := fun h0 ↦
      (inv_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))).ne' (congrArg NNReal.toReal h0)
    obtain ⟨N, hNT, hNc, _⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hε hT'
    refine ⟨N, hNT, fun t ht ↦ ?_⟩
    obtain ⟨s, hs, hed⟩ := hNc ht; refine ⟨s, hs, ?_⟩
    have hed' : edist t s ≤ (ε_nn : ℝ≥0∞) := hed; rw [edist_dist] at hed'
    exact ((ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hed').trans_eq
      (by rw [ENNReal.coe_toReal]; rfl)
  let N := fun k ↦ (hcov k).choose
  let F := fun k ↦ insert t₀ ((Finset.range (k + 1)).biUnion N)
  refine ⟨F, fun _ ↦ Finset.insert_nonempty _ _, fun k x hx ↦ ?_, fun k x hx ↦ ?_,
    fun k t ht ↦ ?_⟩
  · simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx
    rcases hx with rfl | ⟨j, _, hxj⟩; exacts [ht₀, (hcov j).choose_spec.1 hxj]
  · simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    rcases hx with rfl | ⟨j, hj, hxj⟩; exacts [Or.inl rfl, Or.inr ⟨j, by omega, hxj⟩]
  · obtain ⟨s, hs, hd⟩ := (hcov k).choose_spec.2 t ht
    exact ⟨s, by simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
                 exact Or.inr ⟨k, Nat.lt_succ_self k, hs⟩, hd⟩

private lemma tendsto_finset_sup'_of_continuous_nets {d : ℕ} {T : Set (Fin d → ℝ)}
    {F : ℕ → Finset (Fin d → ℝ)} (hFne : ∀ k, (F k).Nonempty)
    (hFsub : ∀ k, (F k : Set (Fin d → ℝ)) ⊆ T)
    (hFnet : ∀ k, ∀ t ∈ T, ∃ s ∈ F k, dist t s ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    {φ : (Fin d → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : BddAbove (φ '' T)) :
    Tendsto (fun k ↦ (F k).sup' (hFne k) φ) atTop (𝓝 (sSup (φ '' T))) := by
  have hle : ∀ k, (F k).sup' (hFne k) φ ≤ sSup (φ '' T) := fun k ↦
    Finset.sup'_le (hFne k) _ fun t ht ↦ le_csSup hφ_bdd ⟨t, hFsub k ht, rfl⟩
  refine tendsto_order.mpr
    ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun k ↦ (hle k).trans_lt hb⟩
  have hTne : T.Nonempty := by obtain ⟨t₀, ht₀⟩ := hFne 0; exact ⟨t₀, hFsub 0 ht₀⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := exists_lt_of_lt_csSup (hTne.image φ) ha
  obtain ⟨δ, hδp, hδ⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t)) (φ t - a) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδp
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨s, hs, hts⟩ := hFnet k t ht
  have hst : dist s t < δ := by
    rw [dist_comm]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hK' : ((K + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div, Nat.cast_add] using hK
    linarith
  have hdiff : |φ s - φ t| < φ t - a := by simpa [Real.dist_eq] using hδ hst
  exact (by linarith [(abs_lt.mp hdiff).1] : a < φ s).trans_le (Finset.le_sup' φ hs)

private lemma integrable_coord_weighted_gaussian {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    Integrable (fun g : Fin d → ℝ ↦ |g i|)
      (Measure.pi fun j : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ j))) := by
  have hmp := measurePreserving_eval (fun j : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ j))) i
  have hint : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 (Real.toNNReal (μ i))) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  exact (hmp.integrable_comp hint.aestronglyMeasurable).mpr hint

/-- Integrability of `g ↦ sSup ((fun t ↦ ∑ i, g i * t i) '' T)` for any nonempty bounded
`T : Set (Fin d → ℝ)` under the weighted Gaussian product measure. -/
theorem integrable_sSup_weighted_gaussian {d : ℕ} (μ : Fin d → ℝ)
    {T : Set (Fin d → ℝ)} (hT : T.Nonempty) (hbdd : Bornology.IsBounded T) :
    Integrable
      (fun g : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T))
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  set γ : Measure (Fin d → ℝ) :=
    Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ); obtain ⟨t₀, ht₀⟩ := hT
  have hTne : T.Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨F, hFne, hFsub, _, hFnet⟩ := exists_increasing_finset_nets hTne hbdd
  have haesm : AEStronglyMeasurable
      (fun g : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T)) γ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (Continuous.finset_sup'_apply (hFne k) fun t _ ↦
        continuous_inner_left t).aestronglyMeasurable)
      (ae_of_all _ fun g ↦ tendsto_finset_sup'_of_continuous_nets hFne hFsub hFnet
        (continuous_inner_right g) (bddAbove_inner_image hbdd g))
  refine ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_coord_weighted_gaussian μ i).const_mul R).mono' haesm (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, csSup_le (hTne.image _) fun _ ⟨t, ht, h⟩ ↦
    h ▸ (le_abs_self _).trans (inner_abs_le_of_subset_closedBall hTR g ht)⟩
  have h1 := inner_abs_le_of_subset_closedBall hTR g ht₀
  have h2 : ∑ i : Fin d, g i * t₀ i ≤
      sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) :=
    le_csSup (bddAbove_inner_image hbdd g) ⟨t₀, ht₀, rfl⟩
  linarith [neg_abs_le (∑ i : Fin d, g i * t₀ i)]

/-- Integrability of `g ↦ sSup ((fun t ↦ |∑ i, g i * t i|) '' T)` for any nonempty bounded
`T : Set (Fin d → ℝ)` under the weighted Gaussian product measure. -/
theorem integrable_sSup_abs_weighted_gaussian {d : ℕ} (μ : Fin d → ℝ)
    {T : Set (Fin d → ℝ)} (hT : T.Nonempty) (hbdd : Bornology.IsBounded T) :
    Integrable
      (fun g : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T))
      (Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  set γ : Measure (Fin d → ℝ) :=
    Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ); obtain ⟨t₀, ht₀⟩ := hT
  have hTne : T.Nonempty := ⟨t₀, ht₀⟩
  obtain ⟨F, hFne, hFsub, _, hFnet⟩ := exists_increasing_finset_nets hTne hbdd
  have haesm : AEStronglyMeasurable
      (fun g : Fin d → ℝ ↦ sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)) γ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (Continuous.finset_sup'_apply (hFne k) fun t _ ↦
        (continuous_inner_left t).abs).aestronglyMeasurable)
      (ae_of_all _ fun g ↦ tendsto_finset_sup'_of_continuous_nets hFne hFsub hFnet
        (continuous_inner_right g).abs (bddAbove_abs_inner_image hbdd g))
  refine ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_coord_weighted_gaussian μ i).const_mul R).mono' haesm (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans
    (le_csSup (bddAbove_abs_inner_image hbdd g) ⟨t₀, ht₀, rfl⟩))]
  exact csSup_le (hTne.image _) fun _ ⟨t, ht, h⟩ ↦
    h ▸ inner_abs_le_of_subset_closedBall hTR g ht

private lemma ennrealGamma_two_le_one {α : Type*} (T : Set α) (d : α → α → ℝ≥0∞) :
    ennrealGamma 2 T d ≤ ennrealGamma 1 T d := by
  rcases T.eq_empty_or_nonempty with rfl | hT; · simp
  rw [ennrealGamma_of_nonempty hT, ennrealGamma_of_nonempty hT]
  exact iInf₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ tsum_le_tsum fun n ↦
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))) _

private lemma weightedEuclideanDist_le_const_norm {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (x y : Fin d → ℝ) :
    weightedEuclideanDist μ x y ≤ Real.sqrt (∑ i : Fin d, μ i) * ‖x - y‖ := by
  rw [weightedEuclideanDist_def, ← Real.sqrt_sq (norm_nonneg (x - y)),
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ hμ i), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ i))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i) 2

private lemma ennrealGamma_one_weighted_ne_top_of_isBounded {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hbdd : Bornology.IsBounded T) :
    ennrealGamma 1 T (fun x y ↦ ENNReal.ofReal (weightedEuclideanDist μ x y)) ≠ ⊤ := by
  rcases T.eq_empty_or_nonempty with rfl | hT; · simp
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ); obtain ⟨t₀, ht₀⟩ := hT
  have hR : 0 ≤ R :=
    (norm_nonneg t₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hTR ht₀)
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.sqrt (∑ i : Fin d, μ i)))
      (ennrealGamma_one_ne_top_of_subset_closedBall hR hTR)) ?_
  exact (ennrealGamma_mono_dist fun x _ y _ ↦ by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (weightedEuclideanDist_le_const_norm hμ x y)).trans_eq
    (ennrealGamma_const_mul ENNReal.ofReal_ne_top)

/-- Finiteness of `ennrealGamma 2 T (weightedEuclideanDist μ)` for any bounded `T ⊆ ℝ^d` and
nonnegative weights `μ`. -/
theorem ennrealGamma_two_weighted_ne_top_of_isBounded {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hbdd : Bornology.IsBounded T) :
    ennrealGamma 2 T (fun x y ↦ ENNReal.ofReal (weightedEuclideanDist μ x y)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ennrealGamma_one_weighted_ne_top_of_isBounded hμ hbdd)
    (ennrealGamma_two_le_one T _)

private lemma spliceAdmissible_isAdmissibleSeq {α : Type*} [DecidableEq α] {T : Set α}
    {F : Finset α} {S V : ℕ → Finset α} {K : ℕ} (hK : 0 < K) (hFT : (F : Set α) ⊆ T)
    (hSadm : IsAdmissibleSeq (F : Set α) S) (hVadm : IsAdmissibleSeq T V) :
    IsAdmissibleSeq T (fun n ↦ if n < K then S n else S (K - 1) ∪ V (n - 1)) := by
  refine isAdmissibleSeq_def.mpr ⟨fun n ↦ ?_, fun n ↦ ?_, by simp [hK, hSadm.card_zero],
    fun n ↦ ?_⟩
  · split_ifs
    · exact (hSadm.subset n).trans hFT
    · intro x hx; rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      exacts [hFT (hSadm.subset (K - 1) h), hVadm.subset (n - 1) h]
  · split_ifs with h1 h2 h2
    · exact hSadm.mono_step n
    · exact (hSadm.monotone (by omega)).trans Finset.subset_union_left
    · omega
    · exact Finset.union_subset_union_right (hVadm.monotone (by omega))
  · split_ifs with hn
    · exact hSadm.card_le n
    · have hle : K ≤ n := not_lt.mp hn
      have hSl := (hSadm.card_le (K - 1)).trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by omega : K - 1 ≤ n - 1)))
      have htwo : 2 ^ (2 ^ (n - 1)) + 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (2 ^ n) := by
        rw [← two_mul, ← pow_succ']; refine Nat.pow_le_pow_right (by decide) ?_
        have := Nat.one_le_pow (n - 1) 2 (by decide)
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_two]
        omega
      exact (Finset.card_union_le _ _).trans ((add_le_add hSl (hVadm.card_le (n - 1))).trans htwo)

private lemma spliceAdmissible_head_le {d : ℕ} {μ : Fin d → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {F : Finset (Fin d → ℝ)} {S U : ℕ → Finset (Fin d → ℝ)} {K : ℕ} {B δ : ℝ}
    (hδ : 0 < δ) (hSadm : IsAdmissibleSeq (F : Set (Fin d → ℝ)) S)
    (hUS : ∀ n < K, U n = S n) {t f : Fin d → ℝ} (htf : weightedEuclideanDist μ t f ≤
      (δ / 4) / (2 : ℝ) ^ K)
    (hSf : ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ s ∈ S n, ENNReal.ofReal (weightedEuclideanDist μ f s)) ≤ ENNReal.ofReal B) :
    ∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ s ∈ U n, ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤
      ENNReal.ofReal B + ENNReal.ofReal (δ / 2) := by
  have htri (n : ℕ) (hn : n ∈ Finset.range K) :
      (⨅ s ∈ U n, ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤
        ENNReal.ofReal ((δ / 4) / (2 : ℝ) ^ K) +
          (⨅ s ∈ S n, ENNReal.ofReal (weightedEuclideanDist μ f s)) := by
    rw [hUS n (Finset.mem_range.mp hn)]
    obtain ⟨s, hs, hsm⟩ :=
      (S n).exists_min_image (weightedEuclideanDist μ f) (hSadm.nonempty n)
    refine (iInf₂_le s hs).trans <|
      (ENNReal.ofReal_le_ofReal (weightedEuclideanDist_triangle hμ t f s)).trans <| by
        rw [ENNReal.ofReal_add (weightedEuclideanDist_nonneg μ t f)
          (weightedEuclideanDist_nonneg μ f s)]
        exact add_le_add (ENNReal.ofReal_le_ofReal htf)
          (le_iInf₂ fun s' hs' ↦ ENNReal.ofReal_le_ofReal (hsm s' hs'))
  have herr : ∑ n ∈ Finset.range K,
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ENNReal.ofReal ((δ / 4) / (2 : ℝ) ^ K) ≤
      ENNReal.ofReal (δ / 2) := by
    calc _ ≤ ∑ n ∈ Finset.range K,
            ENNReal.ofReal ((2 : ℝ) ^ n * ((δ / 4) / (2 : ℝ) ^ K)) :=
          Finset.sum_le_sum fun n _ ↦ by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
            rw [← Real.rpow_natCast (2 : ℝ) n]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      _ = ENNReal.ofReal
            ((∑ n ∈ Finset.range K, (2 : ℝ) ^ n) * ((δ / 4) / (2 : ℝ) ^ K)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_mul]
      _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal <| by
          have hg : (∑ n ∈ Finset.range K, (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ K := by
            have hc : (∑ n ∈ Finset.range K, (2 : ℝ) ^ n) =
                ((∑ n ∈ Finset.range K, 2 ^ n : ℕ) : ℝ) := by push_cast; rfl
            rw [hc, show ∑ n ∈ Finset.range K, 2 ^ n = 2 ^ K - 1 by
              simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) K]
            exact_mod_cast Nat.sub_le (2 ^ K) 1
          have hp : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          calc _ ≤ (2 : ℝ) ^ K * ((δ / 4) / (2 : ℝ) ^ K) :=
                mul_le_mul_of_nonneg_right hg (by positivity)
            _ = δ / 4 := mul_div_cancel₀ (δ / 4) hp.ne'
            _ ≤ δ / 2 := by linarith
  calc _ ≤ (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
              ENNReal.ofReal ((δ / 4) / (2 : ℝ) ^ K)) +
          (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
            (⨅ s ∈ S n, ENNReal.ofReal (weightedEuclideanDist μ f s))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun n hn ↦ by rw [← mul_add]; exact mul_le_mul_right (htri n hn) _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal B :=
        add_le_add herr ((sum_le_tsum (Finset.range K)).trans hSf)
    _ = _ := add_comm _ _

private lemma spliceAdmissible_tail_le {d : ℕ} {μ : Fin d → ℝ}
    {V U : ℕ → Finset (Fin d → ℝ)} {K : ℕ} {M δ : ℝ} (hK : 0 < K) (hMp : 0 < M)
    (hKb : 8 * M * (1 / √2 : ℝ) ^ K ≤ δ / 4)
    (hVU : ∀ i, V (i + K - 1) ⊆ U (i + K)) {t : Fin d → ℝ}
    (hVt : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 1)) *
        (⨅ s ∈ V k, ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤ ENNReal.ofReal M) :
    ∑' i : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2)) *
        (⨅ s ∈ U (i + K), ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤
      ENNReal.ofReal (δ / 4) := by
  have hr2_nn : (0 : ℝ) ≤ 1 / √2 := by positivity
  have htm (i : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2)) *
        (⨅ s ∈ U (i + K), ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤
      ENNReal.ofReal (2 * M * (1 / √2 : ℝ) ^ K) * (ENNReal.ofReal (1 / √2)) ^ i := by
    set m : ℕ := i + K - 1
    have hV_term : ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) *
        (⨅ s ∈ V m, ENNReal.ofReal (weightedEuclideanDist μ t s)) ≤ ENNReal.ofReal M := by
      simpa [div_one] using
        (le_tsum (f := fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 1)) *
          (⨅ s ∈ V k, ENNReal.ofReal (weightedEuclideanDist μ t s))) m).trans hVt
    have hrat : (2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2) =
        (2 * (1 / √2 : ℝ) ^ K * (1 / √2 : ℝ) ^ i) * (2 : ℝ) ^ (m : ℝ) := by
      have hm_eq : (m : ℝ) = ((i + K : ℕ) : ℝ) - 1 := by
        simpa [m] using Nat.cast_sub (by omega : 1 ≤ i + K) (R := ℝ)
      have hsq : (1 / √2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, one_div]
      rw [hsq, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      calc (2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2)
          = (2 : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ) * K + -(1 / 2 : ℝ) * i + (m : ℝ)) := by
            congr 1; rw [hm_eq]; push_cast; ring
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * K) *
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * i) * (2 : ℝ) ^ (m : ℝ) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two]
        _ = _ := by rw [Real.rpow_one]
    calc ENNReal.ofReal ((2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2)) *
            (⨅ s ∈ U (i + K), ENNReal.ofReal (weightedEuclideanDist μ t s))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (((i + K : ℕ) : ℝ) / 2)) *
            (⨅ s ∈ V m, ENNReal.ofReal (weightedEuclideanDist μ t s)) :=
          mul_le_mul_right (biInf_mono fun s hs ↦ hVU i hs) _
      _ = ENNReal.ofReal (2 * (1 / √2 : ℝ) ^ K * (1 / √2 : ℝ) ^ i) *
            (ENNReal.ofReal ((2 : ℝ) ^ (m : ℝ)) *
              (⨅ s ∈ V m, ENNReal.ofReal (weightedEuclideanDist μ t s))) := by
          rw [hrat, ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (2 * (1 / √2 : ℝ) ^ K * (1 / √2 : ℝ) ^ i) * ENNReal.ofReal M :=
          mul_le_mul_right hV_term _
      _ = ENNReal.ofReal (2 * M * (1 / √2 : ℝ) ^ K) * (ENNReal.ofReal (1 / √2)) ^ i := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hr2_nn,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hinv_le : (1 - ENNReal.ofReal (1 / √2))⁻¹ ≤ ENNReal.ofReal 4 := by
    have hle34 : (1 / √2 : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      have : (4 / 3 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) zero_le_two).mpr (by norm_num)
      linarith
    calc (1 - ENNReal.ofReal (1 / √2))⁻¹
        ≤ (ENNReal.ofReal (1 / 4))⁻¹ := ENNReal.inv_le_inv.mpr <| by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr2_nn]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal 4 := by
          rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
  calc _ ≤ ∑' i : ℕ, ENNReal.ofReal (2 * M * (1 / √2 : ℝ) ^ K) *
            (ENNReal.ofReal (1 / √2)) ^ i := tsum_le_tsum htm
    _ = ENNReal.ofReal (2 * M * (1 / √2 : ℝ) ^ K) * (1 - ENNReal.ofReal (1 / √2))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal (2 * M * (1 / √2 : ℝ) ^ K) * ENNReal.ofReal 4 :=
        mul_le_mul_right hinv_le _
    _ = ENNReal.ofReal (8 * M * (1 / √2 : ℝ) ^ K) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (δ / 4) := ENNReal.ofReal_le_ofReal hKb

/-- **Talagrand's Majorizing Measures Theorem (upper bound on `γ_2`, general bounded sets)**:
`γ_2(T, d_μ) ≤ 200000000 · 𝔼_{g ~ N(0, diag μ)}[sup_{t ∈ T} ⟨g, t⟩]`. -/
theorem gammaFunctional_two_le_integral_sSup_weighted {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) :
    gammaFunctional 2 T (weightedEuclideanDist μ) ≤
      (200000000 : ℝ) *
        ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) := by
  classical
  set γ : Measure (Fin d → ℝ) :=
    Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))
  set E : ℝ := ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) ∂γ
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ); obtain ⟨t₀, ht₀⟩ := hT
  have hTne : T.Nonempty := ⟨t₀, ht₀⟩
  have hR : 0 ≤ R :=
    (norm_nonneg t₀).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hTR ht₀)
  have hE_nn : 0 ≤ E := by
    have ht0 : Integrable (fun g : Fin d → ℝ ↦ ∑ i : Fin d, g i * t₀ i) γ := by
      simpa using integrable_finset_sup'_weighted_gaussian hμ (Finset.singleton_nonempty t₀)
    have hm0 : ∫ g : Fin d → ℝ, (∑ i : Fin d, g i * t₀ i) ∂γ = 0 := by
      simpa [gaussianWidth_singleton] using
        integral_finset_sup'_weighted_eq_gaussianWidth hμ (Finset.singleton_nonempty t₀)
    linarith [integral_mono ht0 (integrable_sSup_weighted_gaussian μ hTne hbdd) fun g ↦
      le_csSup (bddAbove_inner_image hbdd g) ⟨t₀, ht₀, rfl⟩]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set Cμ := Real.sqrt (∑ i : Fin d, μ i)
  have hCμ_nn : 0 ≤ Cμ := Real.sqrt_nonneg _
  by_cases hCμ0 : Cμ = 0
  · have hzero (x y : Fin d → ℝ) : weightedEuclideanDist μ x y = 0 := by
      have hle := weightedEuclideanDist_le_const_norm hμ x y
      change weightedEuclideanDist μ x y ≤ Cμ * ‖x - y‖ at hle
      rw [hCμ0, zero_mul] at hle
      exact le_antisymm hle (weightedEuclideanDist_nonneg μ x y)
    have hg0 : gammaFunctional 2 T (weightedEuclideanDist μ) = 0 :=
      le_antisymm (gammaFunctional_le_of_isAdmissibleSeq (isAdmissibleSeq_const_singleton ht₀)
        le_rfl fun t _ ↦ by simp [hzero t t₀]) (gammaFunctional_nonneg _ _ _)
    linarith
  have hCμp : 0 < Cμ := lt_of_le_of_ne hCμ_nn (Ne.symm hCμ0)
  obtain ⟨V, hVadm, hVsum⟩ := exists_isAdmissibleSeq_tsum_le hTne
    (ennrealGamma_one_weighted_ne_top_of_isBounded hμ hbdd) zero_lt_one
  set M : ℝ := gammaFunctional 1 T (weightedEuclideanDist μ) + 1
  have hMp : 0 < M := by linarith [gammaFunctional_nonneg 1 T (weightedEuclideanDist μ)]
  have hr2 : (1 / √2 : ℝ) < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < δ / 4)
    (by positivity : 0 < 8 * M)) hr2
  set K : ℕ := K₀ + 1
  have hKb : 8 * M * (1 / √2 : ℝ) ^ K ≤ δ / 4 := by
    have hp : (1 / √2 : ℝ) ^ K ≤ (1 / √2 : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by positivity) hr2.le (Nat.le_succ K₀)
    have hlt := (lt_div_iff₀ (by positivity : 0 < 8 * M)).mp hK₀; nlinarith
  set η : ℝ := (δ / 4) / (Cμ * (2 : ℝ) ^ K)
  have hηp : 0 < η := by positivity
  let r_nn : ℝ≥0 := ⟨R, hR⟩; let ηn : ℝ≥0 := ⟨η, hηp.le⟩
  have hη_ne : ηn ≠ 0 := fun h ↦ hηp.ne' (congrArg NNReal.toReal h)
  have hT' : T ⊆ Metric.closedBall (0 : Fin d → ℝ) (r_nn : ℝ) := hTR
  obtain ⟨F₀, hF₀T, hF₀c, _⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall hη_ne hT'
  let F := insert t₀ F₀; have hFne : F.Nonempty := Finset.insert_nonempty t₀ F₀
  have hFT : (F : Set (Fin d → ℝ)) ⊆ T := fun x hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | h'; exacts [ht₀, hF₀T h']
  have hFcov (t : Fin d → ℝ) (ht : t ∈ T) :
      ∃ f ∈ F, weightedEuclideanDist μ t f ≤ (δ / 4) / (2 : ℝ) ^ K := by
    obtain ⟨f, hf, hed⟩ := hF₀c ht; refine ⟨f, Finset.mem_insert_of_mem hf, ?_⟩
    have hed' : edist t f ≤ (ηn : ℝ≥0∞) := hed; rw [edist_dist, dist_eq_norm] at hed'
    have hnm : ‖t - f‖ ≤ η :=
      ((ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hed').trans_eq
        (by rw [ENNReal.coe_toReal]; rfl)
    exact (weightedEuclideanDist_le_const_norm hμ t f).trans <|
      (mul_le_mul_of_nonneg_left hnm hCμ_nn).trans_eq (by dsimp only [η]; field_simp [hCμp.ne'])
  have hEF : ∫ g : Fin d → ℝ, F.sup' hFne (fun t ↦ ∑ i : Fin d, g i * t i) ∂γ ≤ E :=
    integral_mono (integrable_finset_sup'_weighted_gaussian hμ hFne)
      (integrable_sSup_weighted_gaussian μ hTne hbdd) fun g ↦
      Finset.sup'_le hFne _ fun t ht ↦ le_csSup (bddAbove_inner_image hbdd g) ⟨t, hFT ht, rfl⟩
  have hγF : gammaFunctional 2 (F : Set (Fin d → ℝ)) (weightedEuclideanDist μ) ≤
      200000000 * E := by linarith [(majorizing_measures_finset_weighted hμ hFne).1]
  obtain ⟨S, hSadm, hSsum⟩ := exists_isAdmissibleSeq_tsum_le (Finset.coe_nonempty.mpr hFne)
    (ennrealGamma_finset_ne_top 2 F fun x _ ↦ weightedEuclideanDist_self μ x)
    (by positivity : 0 < δ / 8)
  let U (n : ℕ) := if n < K then S n else S (K - 1) ∪ V (n - 1)
  have hUadm : IsAdmissibleSeq T U :=
    spliceAdmissible_isAdmissibleSeq (by omega : 0 < K) hFT hSadm hVadm
  refine gammaFunctional_le_of_isAdmissibleSeq hUadm (by linarith [hE_nn, hδ]) fun t ht ↦ ?_
  rw [(Summable.sum_add_tsum_nat_add' (k := K)
    (f := fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
      (⨅ s ∈ U n, ENNReal.ofReal (weightedEuclideanDist μ t s)))
    CompleteLattice.summable).symm]
  obtain ⟨f, hfF, htf⟩ := hFcov t ht
  have hhead := spliceAdmissible_head_le (U := U) (B := 200000000 * E + δ / 8) hμ hδ hSadm
    (fun n hn ↦ by simp [U, hn]) htf ((hSsum f hfF).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have htail := spliceAdmissible_tail_le (U := U) (by omega : 0 < K) hMp hKb
    (fun i ↦ by have hnl : ¬ i + K < K := not_lt.mpr (Nat.le_add_left K i); simp [U, hnl])
    (hVsum t ht)
  calc _ ≤ (ENNReal.ofReal (200000000 * E + δ / 8) + ENNReal.ofReal (δ / 2)) +
          ENNReal.ofReal (δ / 4) := add_le_add hhead htail
    _ = ENNReal.ofReal ((200000000 * E + δ / 8) + δ / 2 + δ / 4) := by
        rw [← ENNReal.ofReal_add (by linarith [hE_nn, hδ]) (by linarith),
          ← ENNReal.ofReal_add (by linarith [hE_nn, hδ]) (by linarith)]
    _ ≤ ENNReal.ofReal ((200000000 : ℝ) * E + δ) :=
        ENNReal.ofReal_le_ofReal (by linarith [hE_nn, hδ])

/-- **Talagrand's Majorizing Measures Theorem (upper bound on Gaussian expectation, general
bounded sets)**: `𝔼_{g ~ N(0, diag μ)}[sup_{t ∈ T} ⟨g, t⟩] ≤ 730 · γ_2(T, d_μ)`. -/
theorem integral_sSup_weighted_le_gammaFunctional_two {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) :
    ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T)
        ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ≤
      730 * gammaFunctional 2 T (weightedEuclideanDist μ) := by
  set γ : Measure (Fin d → ℝ) :=
    Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))
  obtain ⟨R, hTR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨F, hFne, hFsub, _, hFnet⟩ := exists_increasing_finset_nets hT hbdd
  have hfin_T := ennrealGamma_two_weighted_ne_top_of_isBounded hμ hbdd
  have htend_int :
      Tendsto (fun k ↦ ∫ g : Fin d → ℝ,
          (F k).sup' (hFne k) (fun t ↦ ∑ i : Fin d, g i * t i) ∂γ)
        atTop (𝓝 (∫ g : Fin d → ℝ,
          sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T) ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun g ↦ R * ∑ i : Fin d, |g i|)
      (fun k ↦ (Continuous.finset_sup'_apply (hFne k) fun t _ ↦
        continuous_inner_left t).aestronglyMeasurable)
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_coord_weighted_gaussian μ i).const_mul R)
      (fun k ↦ ae_of_all _ fun g ↦ by
        obtain ⟨t₁, ht₁, hsup⟩ :=
          Finset.exists_mem_eq_sup' (hFne k) (fun t ↦ ∑ i : Fin d, g i * t i)
        rw [Real.norm_eq_abs, hsup]; exact inner_abs_le_of_subset_closedBall hTR g (hFsub k ht₁))
      (ae_of_all _ fun g ↦ tendsto_finset_sup'_of_continuous_nets hFne hFsub hFnet
        (continuous_inner_right g) (bddAbove_inner_image hbdd g))
  refine le_of_tendsto htend_int (Eventually.of_forall fun k ↦ ?_)
  have hFk := (majorizing_measures_finset_weighted hμ (hFne k)).2
  have hmono_γ := gammaFunctional_mono_finset_subset (hFsub k)
    (fun x _ y _ ↦ weightedEuclideanDist_nonneg μ x y)
    (fun x _ y _ ↦ weightedEuclideanDist_comm μ x y)
    (fun x _ y _ z _ ↦ weightedEuclideanDist_triangle hμ x y z) hfin_T
  linarith

/-- **Talagrand's Majorizing Measures Theorem (two-sided, bounded sets, weighted $L_2(\mu)$)**:
`(1 / 200000000) · γ_2(T, d_μ) ≤ 𝔼[sup_{t ∈ T} ⟨g, t⟩] ≤ 730 · γ_2(T, d_μ)`. -/
theorem majorizing_measures_bounded_weighted {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) :
    (1 / 200000000 : ℝ) * gammaFunctional 2 T (weightedEuclideanDist μ) ≤
        ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ∧
      ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, g i * t i) '' T)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ≤
        730 * gammaFunctional 2 T (weightedEuclideanDist μ) :=
  ⟨by linarith [gammaFunctional_two_le_integral_sSup_weighted hμ hT hbdd],
   integral_sSup_weighted_le_gammaFunctional_two hμ hT hbdd⟩

/-- **Talagrand's Majorizing Measures Theorem (two-sided, bounded symmetric sets, weighted
$L_2(\mu)$)**: `(1 / 200000000) · γ_2(T, d_μ) ≤ 𝔼[sup_{t ∈ T} |⟨g, t⟩|] ≤ 730 · γ_2(T, d_μ)`. -/
theorem majorizing_measures_bounded_weighted_abs_of_symm {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {T : Set (Fin d → ℝ)} (hT : T.Nonempty)
    (hbdd : Bornology.IsBounded T) (hsym : ∀ t ∈ T, -t ∈ T) :
    (1 / 200000000 : ℝ) * gammaFunctional 2 T (weightedEuclideanDist μ) ≤
        ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ∧
      ∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ |∑ i : Fin d, g i * t i|) '' T)
          ∂(Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (μ i))) ≤
        730 * gammaFunctional 2 T (weightedEuclideanDist μ) := by
  simp_rw [sSup_abs_eq_sSup_of_symm hT hbdd hsym]
  exact majorizing_measures_bounded_weighted hμ hT hbdd

end BoundedMajorizingMeasures

/-! ### 4. Non-Vacuity Witness on the Unit Ball of `Fin 2 → ℝ` -/

section NonVacuity

/-- Explicit non-vacuity witness for bounded symmetric Majorizing Measures on `Fin 2 → ℝ`:
the closed unit ball `T = Metric.closedBall 0 1` is nonempty, bounded, symmetric, has strictly
positive `γ_2(T, d_1)`, and satisfies both directions of Talagrand's Majorizing Measures
Theorem. -/
theorem exists_majorizing_measures_unit_ball_witness :
    ∃ T : Set (Fin 2 → ℝ),
      T.Nonempty ∧ Bornology.IsBounded T ∧ (∀ t ∈ T, -t ∈ T) ∧
      0 < gammaFunctional 2 T (weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ))) ∧
      (1 / 200000000 : ℝ) *
          gammaFunctional 2 T (weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ))) ≤
        ∫ g : Fin 2 → ℝ, sSup ((fun t : Fin 2 → ℝ ↦ |∑ i : Fin 2, g i * t i|) '' T)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal 1)) ∧
      ∫ g : Fin 2 → ℝ, sSup ((fun t : Fin 2 → ℝ ↦ |∑ i : Fin 2, g i * t i|) '' T)
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal 1)) ≤
        730 * gammaFunctional 2 T (weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ))) := by
  let T : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1
  have hTne : T.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hTbdd : Bornology.IsBounded T := Metric.isBounded_closedBall
  have hTsym : ∀ t ∈ T, -t ∈ T := fun t ht ↦ by
    simpa [T, Metric.mem_closedBall, dist_zero_right] using ht
  have hμ : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hmm := majorizing_measures_bounded_weighted_abs_of_symm hμ hTne hTbdd hTsym
  have hpos : 0 < gammaFunctional 2 T (weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ))) := by
    let e : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have heT : e ∈ T := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [e]
    have hdiam := dist_le_two_mul_gammaFunctional (p := 2) (T := T)
      (d := weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ)))
      (fun x _ y _ ↦ weightedEuclideanDist_nonneg _ x y)
      (fun x _ y _ ↦ weightedEuclideanDist_comm _ x y)
      (fun x _ y _ z _ ↦ weightedEuclideanDist_triangle hμ x y z)
      (ennrealGamma_two_weighted_ne_top_of_isBounded hμ hTbdd)
      (Metric.mem_closedBall_self zero_le_one) heT
    have hdist : weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ)) 0 e = 1 := by
      rw [weightedEuclideanDist_def, Fin.sum_univ_two]; simp [e]
    linarith
  exact ⟨T, hTne, hTbdd, hTsym, hpos, hmm.1, hmm.2⟩

end NonVacuity

end ProbabilityTheory
