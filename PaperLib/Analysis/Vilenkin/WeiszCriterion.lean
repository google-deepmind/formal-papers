module

public import PaperLib.Analysis.Vilenkin.CylinderHardy

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.ENat.Lattice

/-!
# Weisz's Finite Stopping-Time Atomic Decomposition and $H_p \to L_p$ Criterion

This module constructs the predictable stopping times `stoppingTime`, establishes Weisz's finite
atomic decomposition of finite-level Vilenkin martingales into `Vilenkin.IsMartingaleAtomOn`
pieces (`Vilenkin.exists_martingaleAtom_decomp_of_dependsOn`), and derives Weisz's boundedness
criterion from `H_p(G_m)` to `L_p(G_m)` (`0 < p ≤ 1`) first on finite-rank cylinder-constant
functions (`Vilenkin.weisz_levelwise_Lp_bound`) and then for arbitrary martingales in
`IsMartingaleHardy m hm p` (`Vilenkin.weisz_martingale_Lp_bound`).

## Main declarations

- `Vilenkin.stoppingTime`, `Vilenkin.isStoppingTime_stoppingTime`: the predictable stopping time
  `ν_k(x) = inf {n ∈ ℕ : ∃ y ∈ I_n(x), ‖S_{M_{n+1}} g(y)‖ > 2^k}` adapted to
  `Vilenkin.filtration m`.
- `Vilenkin.exists_martingaleAtom_decomp_of_dependsOn`: finite stopping-time decomposition of a
  mean-zero finite-coordinate function into Vilenkin martingale `p`-atoms with sharp `ℓ^p`
  coefficient bound.
- `Vilenkin.weisz_levelwise_Lp_bound`, `Vilenkin.weisz_martingale_Lp_bound`: Weisz's levelwise
  and general martingale `H_p(G_m) → L_p(G_m)` (`0 < p ≤ 1`) boundedness criteria on bounded
  Vilenkin groups.

## References

* George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*, arXiv:1410.6416 (2014)
  (source licensed under CC-PDDC).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Real

namespace Vilenkin

open PaperLib.Vilenkin

private lemma hm_pos' {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero' {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos' hm k).ne'⟩

private def embed (m : ℕ → ℕ) (N : ℕ) (w : ∀ k : Finset.range N, ZMod (m k)) : Group m :=
  Function.updateFinset (0 : Group m) (Finset.range N) w

private lemma embed_apply_of_lt {m : ℕ → ℕ} {N k : ℕ}
    (w : ∀ j : Finset.range N, ZMod (m j)) (hk : k < N) :
    embed m N w k = w ⟨k, Finset.mem_range.2 hk⟩ := by
  simp [embed, Function.updateFinset, hk]

private lemma mem_cylinder_embed_restrict (m : ℕ → ℕ) (N : ℕ) (x : Group m) :
    x ∈ cylinder m N (embed m N ((Finset.range N).restrict x)) := fun k hk ↦ by
  rw [embed_apply_of_lt _ hk]
  rfl

private lemma cylinder_embed_disjoint (m : ℕ → ℕ) (N : ℕ)
    {w₁ w₂ : ∀ k : Finset.range N, ZMod (m k)} (hne : w₁ ≠ w₂) :
    Disjoint (cylinder m N (embed m N w₁)) (cylinder m N (embed m N w₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  ext ⟨k, hk⟩
  have hkn := Finset.mem_range.1 hk
  rw [← embed_apply_of_lt w₁ hkn, ← embed_apply_of_lt w₂ hkn]
  exact (mem_cylinder_iff.1 hz₁ k hkn).symm.trans (mem_cylinder_iff.1 hz₂ k hkn)

private lemma withTop_nat_coe_untopA {a : WithTop ℕ} (ha : a ≠ ⊤) :
    ((a.untopA : ℕ) : WithTop ℕ) = a := by
  cases a with
  | top => exact absurd rfl ha
  | coe _ => rfl

private lemma withTop_nat_le_untopA_iff {a : WithTop ℕ} (ha : a ≠ ⊤) (n : ℕ) :
    (n : WithTop ℕ) ≤ a ↔ n ≤ a.untopA := by
  cases a with
  | top => exact absurd rfl ha
  | coe _ => exact WithTop.coe_le_coe

private lemma withTop_nat_lt_iff_lt_untopA {a : WithTop ℕ} (ha : a ≠ ⊤) (j : ℕ) :
    (j : WithTop ℕ) < a ↔ j < a.untopA := by
  cases a with
  | top => exact absurd rfl ha
  | coe _ => exact WithTop.coe_lt_coe

/-- The stopping time `ν_k(x) = inf {n ∈ ℕ : ∃ y ∈ I_n(x), ‖S_{M_{n+1}} g(y)‖ > 2^k}` used in
Weisz's atomic decomposition. -/
noncomputable def stoppingTime (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) (k : ℤ)
    (x : Group m) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : ∃ y ∈ cylinder m n x,
    (2 : ℝ) ^ k < ‖partialSum m hm (radix m (n + 1)) g y‖), (n : WithTop ℕ)

/-- Definitional unfolding of `Vilenkin.stoppingTime`. -/
theorem stoppingTime_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) (k : ℤ)
    (x : Group m) :
    stoppingTime m hm g k x = ⨅ (n : ℕ)
      (_ : ∃ y ∈ cylinder m n x,
        (2 : ℝ) ^ k < ‖partialSum m hm (radix m (n + 1)) g y‖),
      (n : WithTop ℕ) := rfl

private theorem stoppingTime_le_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {g : Group m → ℂ} {k : ℤ}
    {x : Group m} {N : ℕ} :
    stoppingTime m hm g k x ≤ (N : WithTop ℕ) ↔
      ∃ n ≤ N, ∃ y ∈ cylinder m n x,
        (2 : ℝ) ^ k < ‖partialSum m hm (radix m (n + 1)) g y‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, hy⟩ ↦ (iInf₂_le n hy).trans (mod_cast hn)⟩
  by_contra hno
  push Not at hno
  have hcontra : ((N + 1 : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) := (le_iInf₂ fun n ⟨y, hy, hn⟩ ↦ by
    exact_mod_cast Nat.lt_of_not_le fun hle ↦ (hno n hle y hy).not_gt hn).trans h
  norm_cast at hcontra
  omega

private theorem stoppingTime_lt_coe {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {g : Group m → ℂ} {k : ℤ}
    {x : Group m} {j : ℕ} (h : (j : WithTop ℕ) < stoppingTime m hm g k x) :
    ¬ ∃ y ∈ cylinder m j x, (2 : ℝ) ^ k < ‖partialSum m hm (radix m (j + 1)) g y‖ :=
  fun hy ↦ (lt_of_lt_of_le h (iInf₂_le j hy)).false

private theorem stoppingTime_mono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (x : Group m) :
    stoppingTime m hm g k₁ x ≤ stoppingTime m hm g k₂ x :=
  le_iInf₂ fun n ⟨y, hy, hn⟩ ↦
    iInf₂_le n ⟨y, hy, (zpow_le_zpow_right₀ (by norm_num) hk).trans_lt hn⟩

private theorem stoppingTime_le_eq_of_eq_on {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {g : Group m → ℂ}
    {k : ℤ} {N : ℕ} {x y : Group m} (hxy : ∀ j < N, x j = y j) :
    (stoppingTime m hm g k x ≤ (N : WithTop ℕ)) ↔
      (stoppingTime m hm g k y ≤ (N : WithTop ℕ)) := by
  simp only [stoppingTime_le_iff]
  exact ⟨fun ⟨n, hn, z, hz, h⟩ ↦ ⟨n, hn, z, fun j hj ↦ (hz j hj).trans (hxy j (hj.trans_le hn)), h⟩,
    fun ⟨n, hn, z, hz, h⟩ ↦
      ⟨n, hn, z, fun j hj ↦ (hz j hj).trans (hxy j (hj.trans_le hn)).symm, h⟩⟩

private theorem stoppingTime_eq_of_eq_on {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {g : Group m → ℂ}
    {k : ℤ} {N : ℕ} {x y : Group m} (hx : stoppingTime m hm g k x = (N : WithTop ℕ))
    (hxy : ∀ j < N, x j = y j) : stoppingTime m hm g k y = (N : WithTop ℕ) := by
  apply le_antisymm ((stoppingTime_le_eq_of_eq_on hxy).mp hx.le)
  by_contra hlt
  rw [not_le] at hlt
  cases N with
  | zero => exact not_lt_of_ge bot_le hlt
  | succ N =>
    lift stoppingTime m hm g k y to ℕ using ne_top_of_lt (hlt.trans_le le_top) with b hb
    have hcontra : ((N + 1 : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) := hx.symm.trans_le
      ((stoppingTime_le_eq_of_eq_on fun j hj ↦ (hxy j (Nat.lt_succ_of_lt hj)).symm).mp
        (by rw [← hb]
            exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt))))
    norm_cast at hcontra
    omega

/-- Each `Vilenkin.stoppingTime m hm g k` is a stopping time with respect to
`Vilenkin.filtration m`. -/
theorem isStoppingTime_stoppingTime (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) (k : ℤ) :
    IsStoppingTime (filtration m) (stoppingTime m hm g k) := fun _ ↦
  measurableSet_filtration_iff.mpr fun _ _ hxy ↦ stoppingTime_le_eq_of_eq_on hxy

private theorem norm_stopped_partialSum_le {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {g : Group m → ℂ}
    (hg_mean : ∫ x, g x ∂(haarMeasure m hm) = 0) (k : ℤ) (K : ℕ) (x : Group m) :
    ‖partialSum m hm (radix m (min (stoppingTime m hm g k x) (K : WithTop ℕ)).untopA) g x‖ ≤
      (2 : ℝ) ^ k := by
  set τ : Group m → WithTop ℕ := fun z ↦ min (stoppingTime m hm g k z) K
  have hτ_ne : τ x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  cases hr : (τ x).untopA with
  | zero =>
    rw [radix_zero, partialSum_def, Finset.range_one, Finset.sum_singleton,
      vilenkinFun_zero, mul_one, fourierCoeff_def]
    simp only [vilenkinFun_zero, star_one, mul_one, hg_mean, norm_zero]
    positivity
  | succ j =>
    have hnot := stoppingTime_lt_coe (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j)
      ((by rw [← hr, withTop_nat_coe_untopA hτ_ne] : τ x = ((j + 1 : ℕ) : WithTop ℕ)).symm.trans_le
        (min_le_left _ _)))
    push Not at hnot
    exact hnot x (mem_cylinder_self m j x)

private theorem sum_Ico_int_sub (f : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  have hcongr : ∀ r ∈ Finset.range (b - a).toNat,
      f (a + (r : ℤ) + 1) - f (a + (r : ℤ)) = f (a + ((r + 1 : ℕ) : ℤ)) - f (a + (r : ℤ)) :=
    fun r _ ↦ by push_cast; ring_nf
  rw [show Finset.Ico a b = (Finset.range (b - a).toNat).image (fun r : ℕ ↦ a + (r : ℤ)) from by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(k - a).toNat, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩,
    Finset.sum_image fun _ _ _ _ h ↦ by omega, Finset.sum_congr rfl hcongr,
    Finset.sum_range_sub (fun r ↦ f (a + (r : ℤ)))]
  simp only [CharP.cast_eq_zero, add_zero]
  rw [show a + ((b - a).toNat : ℤ) = b by omega]

private theorem geom_zpow_bound {p : ℝ} (hp : 0 < p) (kmin j : ℤ) :
    ∑ k ∈ Finset.Ico kmin (j + 1), ((2 : ℝ) ^ k) ^ p ≤
      ((2 : ℝ) ^ j) ^ p * (1 / (1 - (2 : ℝ) ^ (-p))) := by
  have hq1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  by_cases hkj : kmin ≤ j
  · have hsum : ∑ k ∈ Finset.Ico kmin (j + 1), ((2 : ℝ) ^ k) ^ p = ((2 : ℝ) ^ j) ^ p *
        ∑ r ∈ Finset.range ((j + 1 - kmin).toNat), ((2 : ℝ) ^ (-p)) ^ r := by
      rw [show Finset.Ico kmin (j + 1) = (Finset.range ((j + 1 - kmin).toNat)).image
          (fun r : ℕ ↦ j - (r : ℤ)) from by
          ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(j - k).toNat, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩,
        Finset.sum_image fun _ _ _ _ h ↦ by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv, Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_natCast, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (r : ℝ) (-p),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq hq1.ne, one_div, show (((2 : ℝ) ^ (-p)) ^ ((j + 1 - kmin).toNat) - 1) /
        ((2 : ℝ) ^ (-p) - 1) = (1 - ((2 : ℝ) ^ (-p)) ^ ((j + 1 - kmin).toNat)) /
        (1 - (2 : ℝ) ^ (-p)) by rw [← neg_div_neg_eq]; ring_nf, div_eq_mul_inv]
    have hnum : 1 - ((2 : ℝ) ^ (-p)) ^ ((j + 1 - kmin).toNat) ≤ 1 := by
      have : 0 ≤ ((2 : ℝ) ^ (-p)) ^ ((j + 1 - kmin).toNat) := by positivity
      linarith
    simpa using mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hsub_pos.le)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem stopped_stoppingTime_eq_of_eq_on {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {g : Group m → ℂ} (k : ℤ) (K : ℕ) {x y : Group m} (hxy : ∀ j < K, x j = y j) :
    min (stoppingTime m hm g k x) (K : WithTop ℕ) =
      min (stoppingTime m hm g k y) (K : WithTop ℕ) := by
  by_cases hlt : stoppingTime m hm g k x < K
  · let N := (stoppingTime m hm g k x).untopA
    have hN : stoppingTime m hm g k x = N :=
      (withTop_nat_coe_untopA (ne_top_of_lt (hlt.trans_le le_top))).symm
    have hNK : N < K := by exact_mod_cast hN ▸ hlt
    rw [hN, stoppingTime_eq_of_eq_on hN fun j hj ↦ hxy j (hj.trans hNK)]
  · rw [not_lt] at hlt
    refine (min_eq_right hlt).trans (min_eq_right (by
      by_contra hcon
      rw [not_le] at hcon
      have hNb : stoppingTime m hm g k y = (stoppingTime m hm g k y).untopA :=
        (withTop_nat_coe_untopA (ne_top_of_lt (hcon.trans_le le_top))).symm
      have hNK : (stoppingTime m hm g k y).untopA < K := by exact_mod_cast hNb ▸ hcon
      exact not_le_of_gt hNK (WithTop.coe_le_coe.mp (hlt.trans_eq
        (stoppingTime_eq_of_eq_on hNb fun j hj ↦ (hxy j (hj.trans hNK)).symm))))).symm

private theorem setIntegral_stoppedDiff_eq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (K : ℕ)
    {g : Group m → ℂ} (hg_const : DependsOn g (Finset.range K)) (k : ℤ) {N : ℕ} (hNK : N < K)
    (w : ∀ i : Finset.range N, ZMod (m i))
    (hstop : stoppingTime m hm g k (embed m N w) = N) :
    ∫ x in cylinder m N (embed m N w),
      (partialSum m hm (radix m (min (stoppingTime m hm g (k + 1) x) K).untopA) g x -
        partialSum m hm (radix m (min (stoppingTime m hm g k x) K).untopA) g x)
      ∂(haarMeasure m hm) = 0 := by
  let gseq : ℕ → Group m → ℂ := fun n ↦ partialSum m hm (radix m n) g
  let τ : ℤ → Group m → WithTop ℕ := fun k' x ↦ min (stoppingTime m hm g k' x) K
  have hmg := martingale_partialSum hm (integrable_of_dependsOn_range hm hg_const)
  let J := cylinder m N (embed m N w)
  have hst := (isStoppingTime_stoppingTime m hm g (k + 1)).min_const K
  rw [setIntegral_congr_fun (measurableSet_cylinder m N _) (fun x hx ↦ by
      have hτk_eq : τ k x = N := by
        dsimp only [τ]
        rw [stoppingTime_eq_of_eq_on hstop fun j hj ↦ (mem_cylinder_iff.1 hx j hj).symm]
        exact min_eq_left (WithTop.coe_le_coe.mpr hNK.le)
      have hne1 : τ (k + 1) x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      dsimp only
      rw [show (τ k x).untopA = N from by rw [hτk_eq]; rfl, Finset.sum_indicator_eq_sum_filter]
      simp only [Set.mem_ofPred_eq]
      rw [show (Finset.range K).filter (fun j : ℕ ↦ N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) x) =
          Finset.Ico N (τ (k + 1) x).untopA from by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
            withTop_nat_lt_iff_lt_untopA hne1 j]
          exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦
            ⟨h3.trans_le (WithTop.untopA_le (min_le_right _ _)), h2, h3⟩⟩,
        Finset.sum_Ico_eq_sub _ ((withTop_nat_le_untopA_iff hne1 N).mp
          (hτk_eq ▸ min_le_min (stoppingTime_mono hm g (by omega) x) le_rfl)),
        Finset.sum_range_sub (fun i ↦ gseq i x) (τ (k + 1) x).untopA,
        Finset.sum_range_sub (fun i ↦ gseq i x) N]
      ring :
      Set.EqOn (fun x ↦ gseq (τ (k + 1) x).untopA x - gseq (τ k x).untopA x)
        (fun x ↦ ∑ j ∈ Finset.range K, ({y | N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) y}).indicator
          (fun y ↦ gseq (j + 1) y - gseq j y) x) J),
    integral_finsetSum _ (fun j _ ↦ by
      by_cases hNj : N ≤ j
      · exact (((hmg.integrable (j + 1)).sub (hmg.integrable j)).indicator (by
          rw [show {y | N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) y} =
            {y | (j : WithTop ℕ) < τ (k + 1) y} by ext y; simp [hNj]]
          exact (filtration m).le j _ (hst.measurableSet_gt j))).integrableOn
      · rw [show {y | N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) y} = ∅ by ext y; simp [hNj],
          Set.indicator_empty]
        exact (integrable_zero _ _ _).integrableOn)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hNj : N ≤ j
  · have hE_meas : MeasurableSet[filtration m j] (J ∩ {y | (j : WithTop ℕ) < τ (k + 1) y}) :=
      ((filtration m).mono hNj _ (measurableSet_cylinder_filtration m N _)).inter
        (hst.measurableSet_gt j)
    rw [setIntegral_congr_fun (measurableSet_cylinder m N _) (fun x _ ↦ by
        rw [show ({y | N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) y}).indicator
            (fun y ↦ gseq (j + 1) y - gseq j y) x = ({y | (j : WithTop ℕ) < τ (k + 1) y}).indicator
            (fun y ↦ gseq (j + 1) y - gseq j y) x by simp [hNj]]),
      ← integral_indicator (measurableSet_cylinder m N _), Set.indicator_indicator]
    change ∫ x, (J ∩ {y | (j : WithTop ℕ) < τ (k + 1) y}).indicator
      (fun y ↦ gseq (j + 1) y - gseq j y) x ∂(haarMeasure m hm) = 0
    rw [integral_indicator ((filtration m).le j _ hE_meas),
      integral_sub (hmg.integrable (j + 1)).integrableOn (hmg.integrable j).integrableOn,
      ← hmg.setIntegral_eq (Nat.le_succ j) hE_meas, sub_self]
  · simp [show {y | N ≤ j ∧ (j : WithTop ℕ) < τ (k + 1) y} = ∅ by ext y; simp [hNj]]

private theorem sum_stopping_measure_le {m : ℕ → ℕ} {M : ℕ} (hm : ∀ k, 2 ≤ m k)
    (hM : ∀ j, m j ≤ M) (K : ℕ) (g : Group m → ℂ) (k : ℤ) :
    let _ : ∀ j, NeZero (m j) := hm_neZero' hm
    let gseq := fun n ↦ partialSum m hm (radix m n) g
    let subS := (Finset.range K).sigma fun N ↦ Finset.univ.filter
      fun w : ∀ i : Finset.range N, ZMod (m i) ↦ stoppingTime m hm g k (embed m N w) = N
    ∑ p ∈ subS, haarMeasure m hm (cylinder m p.1 (embed m p.1 p.2)) ≤
      (M : ℝ≥0∞) * haarMeasure m hm
        {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z} := by
  classical
  let _ : ∀ j, NeZero (m j) := hm_neZero' hm
  let gseq := fun n ↦ partialSum m hm (radix m n) g
  let A : Set (Group m) := {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z}
  let subS := (Finset.range K).sigma fun N ↦ Finset.univ.filter
    fun w : ∀ i : Finset.range N, ZMod (m i) ↦ stoppingTime m hm g k (embed m N w) = N
  calc ∑ p ∈ subS, haarMeasure m hm (cylinder m p.1 (embed m p.1 p.2))
      ≤ (M : ℝ≥0∞) * ∑ p ∈ subS, haarMeasure m hm (cylinder m p.1 (embed m p.1 p.2) ∩ A) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ⟨N, w⟩ hw ↦ ?_
        have hstop := (Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2).2
        obtain ⟨n, hnN, y, hy, hnorm⟩ := stoppingTime_le_iff.mp hstop.le
        obtain ⟨y, hyJ, hynorm⟩ : ∃ y ∈ cylinder m N (embed m N w),
            (2 : ℝ) ^ k < ‖gseq (N + 1) y‖ := by
          rcases eq_or_lt_of_le hnN with rfl | hlt
          · exact ⟨y, hy, hnorm⟩
          · exact absurd ⟨y, hy, hnorm⟩
              (stoppingTime_lt_coe (by rw [hstop]; exact WithTop.coe_lt_coe.mpr hlt))
        calc haarMeasure m hm (cylinder m N (embed m N w))
            = (m N : ℝ≥0∞) * (radix m (N + 1) : ℝ≥0∞)⁻¹ := by
              rw [haarMeasure_cylinder hm, radix_succ, Nat.cast_mul,
                ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (hm_pos' hm N).ne'))
                  (Or.inl (ENNReal.natCast_ne_top _)),
                ← mul_assoc, ENNReal.mul_inv_cancel
                  (Nat.cast_ne_zero.mpr (hm_pos' hm N).ne') (ENNReal.natCast_ne_top _), one_mul]
          _ ≤ (M : ℝ≥0∞) * haarMeasure m hm (cylinder m (N + 1) y) := by
              rw [haarMeasure_cylinder hm (N + 1) y]
              gcongr
              exact hM N
          _ ≤ (M : ℝ≥0∞) * haarMeasure m hm (cylinder m N (embed m N w) ∩ A) :=
              mul_le_mul_of_nonneg_left (measure_mono (Set.subset_inter
                (fun z hz j hj ↦ (mem_cylinder_iff.1 hz j (Nat.lt_succ_of_lt hj)).trans
                  (mem_cylinder_iff.1 hyJ j hj)) fun z hz ↦ by
                  have hgz : gseq (N + 1) z = gseq (N + 1) y :=
                    dependsOn_partialSum hm le_rfl g fun j hj ↦
                      mem_cylinder_iff.1 hz j (Finset.mem_range.1 (Finset.mem_coe.1 hj))
                  exact ((by rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact
                    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity)
                      hynorm)).mpr hynorm :
                    ENNReal.ofReal ((2 : ℝ) ^ k) < (‖gseq (N + 1) y‖₊ : ℝ≥0∞)).trans_eq
                    (by rw [hgz])).trans_le (norm_le_martingaleMax gseq (N + 1) z))) bot_le
    _ ≤ (M : ℝ≥0∞) * haarMeasure m hm A := by
        gcongr
        rw [← measure_biUnion_finset (by
          rintro ⟨N₁, w₁⟩ hw₁ ⟨N₂, w₂⟩ hw₂ hne
          have hs₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hw₁).2).2
          have hs₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hw₂).2).2
          rw [Function.onFun, Set.disjoint_left]
          rintro z ⟨hz₁, _⟩ ⟨hz₂, _⟩
          rcases eq_or_ne N₁ N₂ with rfl | hN_ne
          · have hw_eq : w₁ = w₂ := by
              by_contra hw_ne
              exact (cylinder_embed_disjoint m N₁ hw_ne).notMem_of_mem_left hz₁ hz₂
            exact hne (by subst hw_eq; rfl)
          · exact hN_ne (by exact_mod_cast (stoppingTime_eq_of_eq_on hs₁ fun j hj ↦
              (mem_cylinder_iff.1 hz₁ j hj).symm).symm.trans (stoppingTime_eq_of_eq_on hs₂
                fun j hj ↦ (mem_cylinder_iff.1 hz₂ j hj).symm))) fun p _ ↦
          (measurableSet_cylinder m p.1 _).inter
          (measurableSet_lt measurable_const (measurable_martingaleMax fun n ↦
            (stronglyMeasurable_partialSum_radix hm n g).measurable.mono
              ((filtration m).le n) le_rfl))]
        exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

private theorem sum_Ico_zpow_measure_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) (g : Group m → ℂ) (kmin kmax : ℤ) :
    let gseq := fun n ↦ partialSum m hm (radix m n) g
    ∑ k ∈ Finset.Ico kmin kmax, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        haarMeasure m hm {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z} ≤
      ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) *
        ∫⁻ z, (martingaleMax gseq z) ^ p ∂(haarMeasure m hm) := by
  classical
  let gseq := fun n ↦ partialSum m hm (radix m n) g
  let A : ℤ → Set (Group m) := fun k ↦
    {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ measurableSet_lt measurable_const
    (measurable_martingaleMax fun n ↦ (stronglyMeasurable_partialSum_radix hm
      n g).measurable.mono ((filtration m).le n) le_rfl)
  change ∑ k ∈ Finset.Ico kmin kmax, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * haarMeasure m hm (A k) ≤
    ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) *
      ∫⁻ z, (martingaleMax gseq z) ^ p ∂(haarMeasure m hm)
  rw [Finset.sum_congr rfl (fun k _ ↦ by
      rw [← setLIntegral_const (μ := haarMeasure m hm), ← lintegral_indicator (hA_meas k)]),
    ← lintegral_finsetSum _ (fun k _ ↦ measurable_const.indicator (hA_meas k)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  let sz := (Finset.Ico kmin kmax).filter fun k ↦ z ∈ A k
  by_cases hsz : sz.Nonempty
  · let j := sz.max' hsz
    have hj_A : z ∈ A j := (Finset.mem_filter.mp (Finset.max'_mem sz hsz)).2
    have hq1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
    rw [show ∑ k ∈ Finset.Ico kmin kmax, (A k).indicator (fun _ ↦
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) z = ∑ k ∈ sz, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) by
      simp only [Set.indicator_apply, sz, Finset.sum_filter]]
    calc ∑ k ∈ sz, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)
        ≤ ENNReal.ofReal (∑ k ∈ Finset.Ico kmin (j + 1), ((2 : ℝ) ^ k) ^ p) :=
          (Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1,
              by have := Finset.le_max' sz k hk; omega⟩).trans_eq
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) * (ENNReal.ofReal ((2 : ℝ) ^ j)) ^ p :=
          (ENNReal.ofReal_le_ofReal (geom_zpow_bound hp0 kmin j)).trans_eq (by
            rw [mul_comm, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_rpow_of_pos (by positivity)])
      _ ≤ ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-p))) * (martingaleMax gseq z) ^ p := by
          gcongr
          exact (Set.mem_ofPred_eq.mp hj_A).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hsz
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have : z ∉ A k := fun hmem ↦ by
        have : k ∈ sz := Finset.mem_filter.mpr ⟨hk, hmem⟩
        simp [hsz] at this
      simp [this]]
    exact bot_le

private theorem exists_zpow_bounds_of_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (K : ℕ)
    {g : Group m → ℂ} (hg_const : DependsOn g (Finset.range K)) (hg_nz : ∃ x, g x ≠ 0) :
    ∃ (δ B : ℝ) (kmin kmax : ℤ), 0 < δ ∧ δ ≤ B ∧ kmin ≤ kmax ∧
      (2 : ℝ) ^ kmin < δ ∧ B ≤ (2 : ℝ) ^ kmax ∧
      ∀ n x, partialSum m hm (radix m n) g x = 0 ∨
        (δ ≤ ‖partialSum m hm (radix m n) g x‖ ∧ ‖partialSum m hm (radix m n) g x‖ ≤ B) := by
  classical
  let _ : ∀ k, NeZero (m k) := hm_neZero' hm
  obtain ⟨x_nz, hx_nz⟩ := hg_nz
  let gseq : ℕ → Group m → ℂ := fun n ↦ partialSum m hm (radix m n) g
  let V : Finset ℂ := (Finset.range (K + 1)).biUnion fun n ↦
    Finset.univ.image fun (w : ∀ i : Finset.range n, ZMod (m i)) ↦ gseq n (embed m n w)
  have hgseq_mem : ∀ n x, gseq n x ∈ V := fun n x ↦ by
    let n' := min n K
    let w : ∀ i : Finset.range n', ZMod (m i) := (Finset.range n').restrict x
    have hgn : gseq n x = gseq n' x := by
      rcases le_total n K with h | h
      · simp [n', min_eq_left h]
      · simp [n', min_eq_right h, gseq, partialSum_radix_eq_self_of_dependsOn hm h hg_const x,
          partialSum_radix_eq_self_of_dependsOn hm le_rfl hg_const x]
    dsimp only [gseq]
    rw [show partialSum m hm (radix m n) g x = gseq n' x from hgn]
    dsimp only [gseq]
    rw [dependsOn_partialSum hm le_rfl g (y := embed m n' w) fun k hk ↦ by
      have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      rw [embed_apply_of_lt w hk']
      rfl]
    exact Finset.mem_biUnion.mpr ⟨n', Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right n K)),
      Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
  let normsPos : Finset ℝ := (V.filter (· ≠ 0)).image norm
  have hnormsPos : normsPos.Nonempty := Finset.Nonempty.image (⟨g x_nz, Finset.mem_filter.mpr
    ⟨partialSum_radix_eq_self_of_dependsOn hm le_rfl hg_const x_nz ▸
      hgseq_mem K x_nz, hx_nz⟩⟩) norm
  let B : ℝ := normsPos.max' hnormsPos
  let δ : ℝ := normsPos.min' hnormsPos
  have hδ_pos : 0 < δ := by
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.min'_mem normsPos hnormsPos)
    dsimp only [δ]
    rw [← hzeq]
    exact norm_pos_iff.mpr (Finset.mem_filter.mp hz).2
  refine ⟨δ, B, -(⌈δ⁻¹⌉₊ : ℤ), (⌈B⌉₊ : ℤ), hδ_pos, Finset.min'_le normsPos _ (Finset.max'_mem _ _),
    by omega, ?_, ?_, fun n x ↦ ?_⟩
  · simpa [zpow_neg, zpow_natCast] using inv_lt_of_inv_lt₀ hδ_pos
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self (n := ⌈δ⁻¹⌉₊)))
  · simpa [zpow_natCast] using ((Nat.le_ceil _).trans_lt
      (by exact_mod_cast Nat.lt_two_pow_self (n := ⌈B⌉₊))).le
  · by_cases h0 : gseq n x = 0
    · exact Or.inl h0
    · right
      have hm_n : ‖gseq n x‖ ∈ normsPos :=
        Finset.mem_image_of_mem norm (Finset.mem_filter.mpr ⟨hgseq_mem n x, h0⟩)
      exact ⟨Finset.min'_le normsPos _ hm_n, Finset.le_max' normsPos _ hm_n⟩

private theorem atomPiece_isMartingaleAtomOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} {K : ℕ} {k : ℤ} {N : ℕ} (hNK : N < K) (w : ∀ i : Finset.range N, ZMod (m i))
    [DecidablePred (· ∈ cylinder m N (embed m N w))] (diff : ℤ → Group m → ℂ)
    (hdiff_bound : ∀ k' x, ‖diff k' x‖ ≤ 3 * (2 : ℝ) ^ k')
    (hdiff_cc : ∀ k', DependsOn (diff k') (Finset.range K))
    (hdiff_int : ∫ x in cylinder m N (embed m N w), diff k x ∂(haarMeasure m hm) = 0) :
    let lam : ℝ := 3 * (2 : ℝ) ^ k * ((radix m N : ℝ) ^ (-1 / p))
    IsMartingaleAtomOn m hm p N (embed m N w)
      (fun x ↦ if x ∈ cylinder m N (embed m N w) then (lam⁻¹ : ℝ) * diff k x else 0) := by
  let lam : ℝ := 3 * (2 : ℝ) ^ k * ((radix m N : ℝ) ^ (-1 / p))
  have hMpos : (0 : ℝ) < radix m N := Nat.cast_pos.mpr (radix_pos (hm_pos' hm) N)
  have hlam_pos : 0 < lam := by positivity
  refine ⟨measurable_of_dependsOn_range (n := K) fun x y hxy ↦ ?_,
    fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx, fun x ↦ ?_, ?_⟩
  · have hc1 : (x ∈ cylinder m N (embed m N w)) ↔ (y ∈ cylinder m N (embed m N w)) := by
      simp only [mem_cylinder_iff]
      exact ⟨fun hx j hj ↦ (hxy j (Finset.mem_coe.2 (Finset.mem_range.2 (hj.trans hNK)))).symm.trans
          (hx j hj),
        fun hy j hj ↦ (hxy j (Finset.mem_coe.2 (Finset.mem_range.2 (hj.trans hNK)))).trans
          (hy j hj)⟩
    by_cases hx : x ∈ cylinder m N (embed m N w)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hc1.mp hx) h), hdiff_cc k hxy]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (mt hc1.mpr hx))]
  · dsimp only
    by_cases hx : x ∈ cylinder m N (embed m N w)
    · have hbd : ‖((lam⁻¹ : ℝ) : ℂ) * diff k x‖ ≤ (radix m N : ℝ) ^ (1 / p) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
        exact (mul_le_mul_of_nonneg_left (hdiff_bound k x) (inv_nonneg.mpr hlam_pos.le)).trans_eq
          (by dsimp [lam]
              rw [show (-1 : ℝ) / p = -(1 / p) by ring, Real.rpow_neg hMpos.le]
              have h32 : (3 * (2 : ℝ) ^ k) ≠ 0 := by positivity
              have hrp : (radix m N : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hMpos _).ne'
              field_simp [h32, hrp])
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact (ENNReal.ofReal_le_ofReal hbd).trans_eq
        (by rw [← ENNReal.ofReal_rpow_of_pos hMpos, ENNReal.ofReal_natCast])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      simp
  · rw [setIntegral_congr_fun (measurableSet_cylinder m N _)
      (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h), integral_const_mul, hdiff_int, mul_zero]

private theorem atomPiece_sum_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (K : ℕ)
    (g : Group m → ℂ) (kmin kmax : ℤ) (diff : ℤ → Group m → ℂ)
    (hdiff_zero : ∀ k, ∀ x, (K : WithTop ℕ) ≤ stoppingTime m hm g k x → diff k x = 0)
    (hdiff_sum : ∀ x, g x = ∑ k ∈ Finset.Ico kmin kmax, diff k x)
    (coeffOf : (Σ (_ : ℤ) (N : ℕ), (∀ i : Finset.range N, ZMod (m i))) → ℂ)
    (atomOf : (Σ (_ : ℤ) (N : ℕ), (∀ i : Finset.range N, ZMod (m i))) → Group m → ℂ)
    (hatom_mem : ∀ k N w x, x ∈ cylinder m N (embed m N w) →
      coeffOf ⟨k, N, w⟩ * atomOf ⟨k, N, w⟩ x = diff k x)
    (hatom_notMem : ∀ k N w x, x ∉ cylinder m N (embed m N w) →
      atomOf ⟨k, N, w⟩ x = 0)
    (S : let _ : ∀ k, NeZero (m k) := hm_neZero' hm
      Finset (Σ (_ : ℤ) (N : ℕ), (∀ i : Finset.range N, ZMod (m i))))
    (hS : let _ : ∀ k, NeZero (m k) := hm_neZero' hm
      S = (Finset.Ico kmin kmax).sigma fun k ↦ (Finset.range K).sigma fun N ↦
        Finset.univ.filter fun w ↦ stoppingTime m hm g k (embed m N w) = N)
    (x : Group m) : g x = ∑ s ∈ S, coeffOf s * atomOf s x := by
  classical
  let _ : ∀ k, NeZero (m k) := hm_neZero' hm
  rw [hdiff_sum x, hS, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_sigma]
  by_cases hk_lt : stoppingTime m hm g k x < K
  · have hN₀_eq : stoppingTime m hm g k x = (stoppingTime m hm g k x).untopA :=
      (withTop_nat_coe_untopA (ne_top_of_lt (hk_lt.trans_le le_top))).symm
    let N₀ := (stoppingTime m hm g k x).untopA
    let w₀ : ∀ i : Finset.range N₀, ZMod (m i) := (Finset.range N₀).restrict x
    have hx_mem : x ∈ cylinder m N₀ (embed m N₀ w₀) := mem_cylinder_embed_restrict m N₀ x
    rw [Finset.sum_eq_single N₀ (fun N _ hN_ne ↦ Finset.sum_eq_zero fun w hw ↦ by
        by_cases hmem : x ∈ cylinder m N (embed m N w)
        · have hN_eq : (N : WithTop ℕ) = (N₀ : WithTop ℕ) :=
            (stoppingTime_eq_of_eq_on (Finset.mem_filter.mp hw).2
              fun j hj ↦ (mem_cylinder_iff.1 hmem j hj).symm).symm.trans hN₀_eq
          exact absurd (WithTop.coe_injective hN_eq) hN_ne
        · rw [hatom_notMem k N w x hmem, mul_zero])
      (fun habs ↦ absurd (Finset.mem_range.mpr (by
        have hk' := hk_lt
        rw [hN₀_eq] at hk'
        exact_mod_cast hk')) habs),
      Finset.sum_eq_single w₀]
    · exact (hatom_mem k N₀ w₀ x hx_mem).symm
    · intro w _ hne_w
      rw [hatom_notMem k N₀ w x ((cylinder_embed_disjoint m N₀ hne_w.symm).notMem_of_mem_left
        hx_mem), mul_zero]
    · intro habs
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀,
        stoppingTime_eq_of_eq_on hN₀_eq fun j hj ↦ mem_cylinder_iff.1 hx_mem j hj⟩) habs
  · rw [not_lt] at hk_lt
    rw [hdiff_zero k x hk_lt]
    symm
    refine Finset.sum_eq_zero fun N hN ↦ Finset.sum_eq_zero fun w hw ↦ ?_
    by_cases hmem : x ∈ cylinder m N (embed m N w)
    · exact absurd (Finset.mem_range.mp hN) (not_lt_of_ge (WithTop.coe_le_coe.mp (hk_lt.trans_eq
        (stoppingTime_eq_of_eq_on (Finset.mem_filter.mp hw).2
          fun j hj ↦ (mem_cylinder_iff.1 hmem j hj).symm))))
    · rw [hatom_notMem k N w x hmem, mul_zero]

/-- **Weisz's finite stopping-time atomic decomposition**: every rank-`K` cylinder-constant
function `g : Vilenkin.Group m → ℂ` with mean zero decomposes as a finite linear combination
`g = ∑ i, c_i a_i` of Vilenkin martingale `p`-atoms satisfying
`∑ |c_i|^p ≤ (3^p M / (1 - 2^{-p})) ‖g‖_{H_p}^p`. -/
theorem exists_martingaleAtom_decomp_of_dependsOn {m : ℕ → ℕ} {M : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hM : ∀ j : ℕ, m j ≤ M)
    {p : ℝ} (hp0 : 0 < p) (K : ℕ) {g : Group m → ℂ}
    (hg_const : DependsOn g (Finset.range K)) (hg_mean : ∫ x, g x ∂(haarMeasure m hm) = 0) :
    ∃ (L : ℕ) (c : Fin L → ℂ) (N : Fin L → ℕ) (x₀ : Fin L → Group m)
      (a : Fin L → Group m → ℂ),
      (∀ i, IsMartingaleAtomOn m hm p (N i) (x₀ i) (a i)) ∧ (∀ x, g x = ∑ i, c i * a i x) ∧
      ∑ i, (‖c i‖₊ : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal ((3 : ℝ) ^ p * (M : ℝ) / (1 - (2 : ℝ) ^ (-p))) *
          ∫⁻ x, (martingaleMax (fun n ↦ partialSum m hm (radix m n) g) x) ^ p
            ∂(haarMeasure m hm) := by
  classical
  let _ : ∀ k, NeZero (m k) := hm_neZero' hm
  by_cases hg_zero : ∀ x : Group m, g x = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0,
      fun x ↦ by simp [hg_zero x], by simp⟩
  push Not at hg_zero
  obtain ⟨δ, B, kmin, kmax, hδ_pos, hδB, hkmin_le, hkmin_lt, hkmax_ge, hgseq_bounds⟩ :=
    exists_zpow_bounds_of_dependsOn hm K hg_const hg_zero
  let gseq : ℕ → Group m → ℂ := fun n ↦ partialSum m hm (radix m n) g
  have hgseq_ge : ∀ n, K ≤ n → ∀ x, gseq n x = g x :=
    fun n hn x ↦ partialSum_radix_eq_self_of_dependsOn hm hn hg_const x
  let τ : ℤ → Group m → WithTop ℕ := fun k x ↦ min (stoppingTime m hm g k x) K
  let diff : ℤ → Group m → ℂ :=
    fun k x ↦ gseq (τ (k + 1) x).untopA x - gseq (τ k x).untopA x
  let idxType := Σ (_ : ℤ) (N : ℕ), (∀ i : Finset.range N, ZMod (m i))
  let S : Finset idxType := (Finset.Ico kmin kmax).sigma fun k ↦ (Finset.range K).sigma fun N ↦
    Finset.univ.filter fun w ↦ stoppingTime m hm g k (embed m N w) = N
  let e : S ≃ Fin S.card := S.equivFin
  let coeffOf : idxType → ℂ := fun ⟨k, N, _⟩ ↦
    ((3 * (2 : ℝ) ^ k * ((radix m N : ℝ) ^ (-1 / p))) : ℝ)
  let atomOf : idxType → Group m → ℂ := fun ⟨k, N, w⟩ x ↦
    let lam : ℝ := 3 * (2 : ℝ) ^ k * ((radix m N : ℝ) ^ (-1 / p))
    if x ∈ cylinder m N (embed m N w) then (lam⁻¹ : ℝ) * diff k x else 0
  have hgseq_le_B : ∀ n x, ‖gseq n x‖ ≤ B := fun n x ↦ by
    dsimp only [gseq]
    rcases hgseq_bounds n x with h0 | ⟨_, h2⟩
    · rw [h0, norm_zero]; exact (hδ_pos.trans_le hδB).le
    · exact h2
  have hτ_kmax : ∀ x, τ kmax x = K := fun x ↦ le_antisymm (min_le_right _ _)
    (le_min (le_iInf₂ fun n ⟨y, _, hy⟩ ↦
      absurd (hy.trans_le ((hgseq_le_B (n + 1) y).trans hkmax_ge)) (lt_irrefl _)) le_rfl)
  have hτ_kmin : ∀ x, gseq (τ kmin x).untopA x = 0 := fun x ↦ by
    rcases hgseq_bounds (τ kmin x).untopA x with h0 | ⟨hδ_le, _⟩
    · exact h0
    · exact absurd (hδ_le.trans_lt ((norm_stopped_partialSum_le hg_mean kmin K x).trans_lt
        hkmin_lt)) (lt_irrefl _)
  refine ⟨S.card, fun i ↦ coeffOf (e.symm i).val, fun i ↦ (e.symm i).val.2.1,
    fun i ↦ embed m (e.symm i).val.2.1 (e.symm i).val.2.2, fun i ↦ atomOf (e.symm i).val,
    fun i ↦ by
      have hatom : ∀ s ∈ S, IsMartingaleAtomOn m hm p s.2.1 (embed m s.2.1 s.2.2) (atomOf s) := by
        rintro ⟨k, N, w⟩ hs
        have hmem2 := Finset.mem_sigma.mp (Finset.mem_sigma.mp hs).2
        exact atomPiece_isMartingaleAtomOn hm (Finset.mem_range.mp hmem2.1) w diff (fun k' x ↦ by
          have h2 : (2 : ℝ) ^ (k' + 1) = 2 * (2 : ℝ) ^ k' := by
            rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
          exact (norm_sub_le _ _).trans ((add_le_add (norm_stopped_partialSum_le hg_mean
            (k' + 1) K x) (norm_stopped_partialSum_le hg_mean k' K x)).trans_eq
            (by rw [h2]; ring))) (fun k' x y hxy ↦ by
          have hxy' : ∀ j < K, x j = y j := fun j hj ↦
            hxy j (Finset.mem_coe.2 (Finset.mem_range.2 hj))
          dsimp only [diff, τ]
          rw [stopped_stoppingTime_eq_of_eq_on (g := g) (k' + 1) K hxy',
            stopped_stoppingTime_eq_of_eq_on (g := g) k' K hxy']
          dsimp only [gseq]
          have h1 : partialSum m hm (radix m (min (stoppingTime m hm g (k' + 1) y) ↑K).untopA)
              g x = partialSum m hm (radix m (min (stoppingTime m hm g (k' + 1) y) ↑K).untopA)
              g y :=
            dependsOn_partialSum hm le_rfl g fun j hj ↦ hxy' j ((Finset.mem_range.1
              (Finset.mem_coe.1 hj)).trans_le (WithTop.untopA_le (min_le_right _ _)))
          have h2 : partialSum m hm (radix m (min (stoppingTime m hm g k' y) ↑K).untopA) g x =
              partialSum m hm (radix m (min (stoppingTime m hm g k' y) ↑K).untopA) g y :=
            dependsOn_partialSum hm le_rfl g fun j hj ↦ hxy' j ((Finset.mem_range.1
              (Finset.mem_coe.1 hj)).trans_le (WithTop.untopA_le (min_le_right _ _)))
          rw [h1, h2])
          (setIntegral_stoppedDiff_eq_zero hm K hg_const k
            (Finset.mem_range.mp hmem2.1) w (Finset.mem_filter.mp hmem2.2).2)
      exact hatom (e.symm i).val (e.symm i).property, fun x ↦ ?_, ?_⟩
  · rw [(e.symm.sum_comp (fun s : S ↦ coeffOf s.val * atomOf s.val x)).trans
      (Finset.sum_coe_sort S fun s ↦ coeffOf s * atomOf s x)]
    refine atomPiece_sum_eq hm K g kmin kmax diff (fun k x hk ↦ by
      dsimp only [diff, τ]
      rw [min_eq_right hk, min_eq_right (hk.trans (stoppingTime_mono hm g (by omega) x)), sub_self])
      (fun x ↦ by
        rw [sum_Ico_int_sub (fun k ↦ gseq (τ k x).untopA x) hkmin_le, hτ_kmax x,
          show (K : WithTop ℕ).untopA = K from rfl, hgseq_ge K le_rfl x, hτ_kmin x, sub_zero])
      coeffOf atomOf (fun k N w y hy ↦ by
        dsimp only [coeffOf, atomOf]
        have hMpos : (0 : ℝ) < radix m N := Nat.cast_pos.mpr (radix_pos (hm_pos' hm) N)
        have hlam_pos : 0 < 3 * (2 : ℝ) ^ k * ((radix m N : ℝ) ^ (-1 / p)) := by positivity
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h), ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_mul])
      (fun k N w y hy ↦ by dsimp only [atomOf]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hy)
      S rfl x
  · rw [(e.symm.sum_comp (fun s : S ↦ (‖coeffOf s.val‖₊ : ℝ≥0∞) ^ p)).trans
      (Finset.sum_coe_sort S fun s ↦ (‖coeffOf s‖₊ : ℝ≥0∞) ^ p), Finset.sum_sigma]
    have hq1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
    have hlam_p : ∀ k N (w : ∀ i : Finset.range N, ZMod (m i)), (‖coeffOf ⟨k, N, w⟩‖₊ : ℝ≥0∞) ^ p =
        ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          haarMeasure m hm (cylinder m N (embed m N w)) := fun k N w ↦ by
      have hMpos : (0 : ℝ) < radix m N := Nat.cast_pos.mpr (radix_pos (hm_pos' hm) N)
      have hcpos : 0 < 3 * (2 : ℝ) ^ k * (radix m N : ℝ) ^ (-1 / p) := by positivity
      rw [show (‖coeffOf ⟨k, N, w⟩‖₊ : ℝ≥0∞) = ENNReal.ofReal (3 * (2 : ℝ) ^ k *
            (radix m N : ℝ) ^ (-1 / p)) from by
          dsimp only [coeffOf]
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
            Real.norm_of_nonneg hcpos.le],
        ENNReal.ofReal_rpow_of_pos hcpos, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMpos.le,
        show (-1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        haarMeasure_cylinder hm, ENNReal.ofReal_inv_of_pos hMpos, ENNReal.ofReal_natCast]
    calc ∑ k ∈ Finset.Ico kmin kmax, ∑ x ∈ (Finset.range K).sigma (fun N ↦ Finset.univ.filter
            fun w : ∀ i : Finset.range N, ZMod (m i) ↦ stoppingTime m hm g k (embed m N w) = N),
            (‖coeffOf ⟨k, x.1, x.2⟩‖₊ : ℝ≥0∞) ^ p
        = ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k ∈ Finset.Ico kmin kmax, ENNReal.ofReal (((2 : ℝ) ^ k) ^
            p) * ∑ x ∈ (Finset.range K).sigma (fun N ↦ Finset.univ.filter fun w :
              ∀ i : Finset.range N, ZMod (m i) ↦ stoppingTime m hm g k (embed m N w) = N),
              haarMeasure m hm (cylinder m x.1 (embed m x.1 x.2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ⟨N, w⟩ _ ↦ by rw [hlam_p k N w, mul_assoc]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * ∑ k ∈ Finset.Ico kmin kmax,
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * ((M : ℝ≥0∞) * haarMeasure m hm
              {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z}) := by
          gcongr with k _
          exact sum_stopping_measure_le hm hM K g k
      _ = ENNReal.ofReal ((3 : ℝ) ^ p * (M : ℝ)) * ∑ k ∈ Finset.Ico kmin kmax,
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * haarMeasure m hm
              {z | ENNReal.ofReal ((2 : ℝ) ^ k) < martingaleMax gseq z} := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p * (M : ℝ) / (1 - (2 : ℝ) ^ (-p))) *
            ∫⁻ z, (martingaleMax gseq z) ^ p ∂(haarMeasure m hm) := by
          have hMpos : 0 < M := lt_of_lt_of_le (hm_pos' hm 0) (hM 0)
          rw [show (3 : ℝ) ^ p * (M : ℝ) / (1 - (2 : ℝ) ^ (-p)) =
              ((3 : ℝ) ^ p * (M : ℝ)) * (1 / (1 - (2 : ℝ) ^ (-p))) by rw [mul_one_div],
            ENNReal.ofReal_mul (p := (3 : ℝ) ^ p * (M : ℝ)) (by positivity), mul_assoc]
          exact mul_le_mul_of_nonneg_left (sum_Ico_zpow_measure_le hm hp0 g kmin kmax) bot_le

private theorem lintegral_atom_sum_pow_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (T : (Group m → ℂ) → Group m → ℝ≥0∞)
    (hT_meas : ∀ h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) → Measurable (T h))
    (hT_add : ∀ h₁ h₂, Measurable h₁ → Measurable h₂ → (∃ B₁, ∀ t, ‖h₁ t‖ ≤ B₁) →
      (∃ B₂, ∀ t, ‖h₂ t‖ ≤ B₂) → ∀ x, T (h₁ + h₂) x ≤ T h₁ x + T h₂ x)
    (hT_smul : ∀ (c : ℂ) h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) →
      ∀ x, T (fun t ↦ c * h t) x ≤ (‖c‖₊ : ℝ≥0∞) * T h x)
    {C_inf c_tail : ℝ}
    (hT_bdd : ∀ h B, Measurable h → (∀ t, ‖h t‖ ≤ B) → ∀ x, T h x ≤ ENNReal.ofReal (C_inf * B))
    (hT_tail : ∀ N x₀ a, IsMartingaleAtomOn m hm p N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ, (T a x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal c_tail)
    {L : ℕ} {c : Fin L → ℂ} {N : Fin L → ℕ} {x₀ : Fin L → Group m}
    {a : Fin L → Group m → ℂ} (ha_atom : ∀ i, IsMartingaleAtomOn m hm p (N i) (x₀ i) (a i))
    {g1 : Group m → ℂ} (ha_sum : ∀ x, g1 x = ∑ i, c i * a i x) :
    ∫⁻ x, (T g1 x) ^ p ∂(haarMeasure m hm) ≤
      ENNReal.ofReal ((max C_inf 0) ^ p + max c_tail 0) * ∑ i, (‖c i‖₊ : ℝ≥0∞) ^ p := by
  have hT0 : ∀ x, T 0 x = 0 := fun x ↦ by simpa using hT_bdd 0 0 measurable_zero (fun _ ↦ by simp) x
  have hsum_le : ∀ (s : Finset (Fin L)) x,
      T (∑ i ∈ s, fun t ↦ c i * a i t) x ≤ ∑ i ∈ s, (‖c i‖₊ : ℝ≥0∞) * T (a i) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x; simp [hT0 x]
    | @insert j s hj ih =>
      intro x
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine (hT_add (fun t ↦ c j * a j t) (∑ i ∈ s, fun t ↦ c i * a i t)
        (measurable_const.mul (ha_atom j).1) (by
          rw [show (∑ i ∈ s, fun t ↦ c i * a i t) = (fun t ↦ ∑ i ∈ s, c i * a i t) by ext t; simp]
          exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (ha_atom i).1)
        ⟨‖c j‖ * (radix m (N j) : ℝ) ^ (1 / p), fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_le_of_isMartingaleAtomOn (ha_atom j) t) (norm_nonneg _)⟩
        ⟨∑ i ∈ s, ‖c i‖ * (radix m (N i) : ℝ) ^ (1 / p), fun t ↦ by
          rw [Finset.sum_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (norm_le_of_isMartingaleAtomOn (ha_atom i) t) (norm_nonneg _))⟩ x).trans
        (add_le_add (hT_smul (c j) (a j) (ha_atom j).1
          ⟨_, norm_le_of_isMartingaleAtomOn (ha_atom j)⟩ x) (ih x))
  have hrpow_sum : ∀ (s : Finset (Fin L)) (u : Fin L → ℝ≥0∞),
      (∑ i ∈ s, u i) ^ p ≤ ∑ i ∈ s, (u i) ^ p := fun s u ↦ by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add le_rfl ih)
  have ha_lin : ∀ i, ∫⁻ x, (T (a i) x) ^ p ∂(haarMeasure m hm) ≤
      ENNReal.ofReal ((max C_inf 0) ^ p + max c_tail 0) := fun i ↦ by
    have hMpos : (0 : ℝ) < radix m (N i) := Nat.cast_pos.mpr (radix_pos (hm_pos' hm) _)
    rw [← lintegral_add_compl (fun x ↦ (T (a i) x) ^ p) (measurableSet_cylinder m (N i) (x₀ i)),
      ENNReal.ofReal_add (by positivity) (le_max_right c_tail 0)]
    refine add_le_add ?_ ((hT_tail (N i) (x₀ i) (a i) (ha_atom i)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left c_tail 0)))
    rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right C_inf 0) hp0.le]
    exact lintegral_cylinder_rpow_le_of_bound hp0 fun x ↦
      ((hT_bdd (a i) _ (ha_atom i).1 (norm_le_of_isMartingaleAtomOn (ha_atom i)) x).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C_inf 0)
          (by positivity)))).trans_eq (by rw [ENNReal.ofReal_mul (le_max_right C_inf 0),
        ← ENNReal.ofReal_rpow_of_pos hMpos, ENNReal.ofReal_natCast])
  have ha_meas : ∀ i : Fin L, Measurable fun x ↦ (‖c i‖₊ : ℝ≥0∞) ^ p * (T (a i) x) ^ p :=
    fun i ↦ measurable_const.mul ((hT_meas (a i) (ha_atom i).1
      ⟨_, norm_le_of_isMartingaleAtomOn (ha_atom i)⟩).pow_const p)
  calc ∫⁻ x, (T g1 x) ^ p ∂(haarMeasure m hm)
      ≤ ∫⁻ x, ∑ i : Fin L, (‖c i‖₊ : ℝ≥0∞) ^ p * (T (a i) x) ^ p ∂(haarMeasure m hm) :=
        lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow ((show g1 = ∑ i : Fin L, fun t ↦ c i * a i t
          from funext fun t ↦ by rw [ha_sum t, Finset.sum_apply]) ▸ hsum_le Finset.univ x)
          hp0.le).trans ((hrpow_sum Finset.univ _).trans_eq (Finset.sum_congr rfl fun i _ ↦
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le))
    _ = ∑ i : Fin L, (‖c i‖₊ : ℝ≥0∞) ^ p * ∫⁻ x, (T (a i) x) ^ p ∂(haarMeasure m hm) := by
        rw [lintegral_finsetSum _ fun i _ ↦ ha_meas i]
        exact Finset.sum_congr rfl fun i _ ↦
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))
    _ ≤ ENNReal.ofReal ((max C_inf 0) ^ p + max c_tail 0) * ∑ i : Fin L,
          (‖c i‖₊ : ℝ≥0∞) ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by rw [mul_comm]; gcongr; exact ha_lin i

private theorem martingaleHardyLinteg_sub_mean_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} (hp0 : 0 < p) (K : ℕ) (g : Group m → ℂ) (hg_const : DependsOn g (Finset.range K)) :
    let c0 : ℂ := ∫ t, g t ∂(haarMeasure m hm)
    martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) (fun x ↦ g x - c0)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) *
        martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) g) := by
  let c0 : ℂ := ∫ t, g t ∂(haarMeasure m hm)
  let g0 : Group m → ℂ := fun _ ↦ c0
  let g1 : Group m → ℂ := fun x ↦ g x - c0
  calc ∫⁻ x, (martingaleMax (fun n ↦ partialSum m hm (radix m n) g1) x) ^ p ∂(haarMeasure m hm)
      ≤ ∫⁻ x, ENNReal.ofReal ((2 : ℝ) ^ p) * (martingaleMax
          (fun n ↦ partialSum m hm (radix m n) g) x) ^ p ∂(haarMeasure m hm) :=
        lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (iSup_le fun n ↦ by
          have hg0_int : Integrable g0 (haarMeasure m hm) := integrable_const _
          have hg1_int : Integrable g1 (haarMeasure m hm) :=
            (integrable_of_dependsOn_range hm hg_const).sub hg0_int
          have hsum : partialSum m hm (radix m n) g x =
              partialSum m hm (radix m n) g0 x + partialSum m hm (radix m n) g1 x := by
            rw [← partialSum_add hm _ hg0_int hg1_int x, show g0 + g1 = g by ext t; simp [g0, g1]]
          have hg0_ps : partialSum m hm (radix m n) g0 x =
              partialSum m hm (radix m 0) g x := by
            rw [partialSum_radix_eq_self_of_dependsOn hm (Nat.zero_le n)
              (fun _ _ _ ↦ rfl) x]
            simp [partialSum_def, fourierCoeff_def, g0, c0]
          dsimp only
          rw [show partialSum m hm (radix m n) g1 x =
              partialSum m hm (radix m n) g x - partialSum m hm (radix m 0) g x from by
            rw [← hg0_ps, hsum]; ring]
          exact eNorm_sub_le.trans ((add_le_add (norm_le_martingaleMax
            (fun k ↦ partialSum m hm (radix m k) g) n x)
            (norm_le_martingaleMax
              (fun k ↦ partialSum m hm (radix m k) g) 0 x)).trans_eq
              (two_mul _).symm)) hp0.le).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.ofReal_rpow_of_pos (by norm_num)]; simp)
    _ = ENNReal.ofReal ((2 : ℝ) ^ p) * martingaleHardyLinteg m hm p
          (fun n ↦ partialSum m hm (radix m n) g) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Weisz's levelwise criterion**: any measurable, sublinear, `L^∞`-bounded operator `T` with a
uniform `L^p` atom-tail bound satisfies `‖T g‖_{L^p}^p ≤ C_p ‖g‖_{H_p}^p` uniformly over all
cylinder-constant functions `g` of arbitrary finite rank `K`. -/
theorem weisz_levelwise_Lp_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (T : (Group m → ℂ) → Group m → ℝ≥0∞)
    (hT_meas : ∀ h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) → Measurable (T h))
    (hT_add : ∀ h₁ h₂, Measurable h₁ → Measurable h₂ → (∃ B₁, ∀ t, ‖h₁ t‖ ≤ B₁) →
      (∃ B₂, ∀ t, ‖h₂ t‖ ≤ B₂) → ∀ x, T (h₁ + h₂) x ≤ T h₁ x + T h₂ x)
    (hT_smul : ∀ (c : ℂ) h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) →
      ∀ x, T (fun t ↦ c * h t) x ≤ (‖c‖₊ : ℝ≥0∞) * T h x) {C_inf c_tail : ℝ}
    (hT_bdd : ∀ h B, Measurable h → (∀ t, ‖h t‖ ≤ B) → ∀ x, T h x ≤ ENNReal.ofReal (C_inf * B))
    (hT_tail : ∀ N x₀ a, IsMartingaleAtomOn m hm p N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ, (T a x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal c_tail) :
    ∃ C_p > 0, ∀ (K : ℕ) (g : Group m → ℂ), DependsOn g (Finset.range K) →
      ∫⁻ x, (T g x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal C_p *
        martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) g) := by
  obtain ⟨M, hM⟩ := (isBounded_iff m).1 hbdd
  have hMpos : 0 < M := lt_of_lt_of_le (hm_pos' hm 0) (hM 0)
  have hq1 : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  let C_base := (max C_inf 0) ^ p +
    ((max C_inf 0) ^ p + max c_tail 0) * ((6 : ℝ) ^ p * (M : ℝ) / (1 - (2 : ℝ) ^ (-p)))
  refine ⟨C_base + 1, by positivity, fun K g hg_const ↦ ?_⟩
  let c0 : ℂ := ∫ t, g t ∂(haarMeasure m hm)
  let g0 : Group m → ℂ := fun _ ↦ c0
  let g1 : Group m → ℂ := fun x ↦ g x - c0
  obtain ⟨Bg, _, hBg⟩ := bounded_of_stronglyMeasurable_filtration hm
    (stronglyMeasurable_filtration_iff.mpr hg_const)
  have hg1_const : DependsOn g1 (Finset.range K) :=
    fun _ _ hxy ↦ by simp [g1, hg_const hxy]
  have hTg0_int : ∫⁻ x, (T g0 x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal ((max C_inf 0) ^ p) *
      martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) g) :=
    (lintegral_mono fun x ↦ by
      have h2 : (T g0 x) ^ p ≤ (ENNReal.ofReal (max C_inf 0) * (‖c0‖₊ : ℝ≥0∞)) ^ p :=
        ENNReal.rpow_le_rpow (((hT_bdd g0 ‖c0‖ measurable_const (fun _ ↦ le_rfl) x).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C_inf 0)
            (norm_nonneg _)))).trans_eq (by rw [ENNReal.ofReal_mul (le_max_right C_inf 0),
          ← ENNReal.ofReal_coe_nnreal, coe_nnNorm])) hp0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (le_max_right C_inf 0) hp0.le] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ hp0.le) bot_le)
      rw [show c0 = partialSum m hm (radix m 0) g x from by
        simp [partialSum_def, fourierCoeff_def, c0]]
      exact norm_le_martingaleMax (fun n ↦ partialSum m hm (radix m n) g) 0 x).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  obtain ⟨L, c, N, x₀, a, ha_atom, ha_sum, ha_c_bound⟩ :=
    exists_martingaleAtom_decomp_of_dependsOn hm hM hp0 K hg1_const (by
      rw [integral_sub (integrable_of_dependsOn_range hm hg_const) (integrable_const c0),
        integral_const, probReal_univ, one_smul, sub_self])
  have hTg1_int : ∫⁻ x, (T g1 x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal (((max C_inf 0) ^ p +
      max c_tail 0) * ((6 : ℝ) ^ p * (M : ℝ) / (1 - (2 : ℝ) ^ (-p)))) *
      martingaleHardyLinteg m hm p (fun n ↦ partialSum m hm (radix m n) g) :=
    ((lintegral_atom_sum_pow_le hm hp0 hp1 T hT_meas hT_add hT_smul hT_bdd hT_tail
      ha_atom ha_sum).trans (mul_le_mul_of_nonneg_left (ha_c_bound.trans (mul_le_mul_of_nonneg_left
      (martingaleHardyLinteg_sub_mean_le hm hp0 K g hg_const) bot_le)) bot_le)).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have h6 : (3 : ℝ) ^ p * (2 : ℝ) ^ p = (6 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [← h6]
      ring)
  calc ∫⁻ x, (T g x) ^ p ∂(haarMeasure m hm)
      ≤ ∫⁻ x, ((T g0 x) ^ p + (T g1 x) ^ p) ∂(haarMeasure m hm) := lintegral_mono fun x ↦
        (ENNReal.rpow_le_rpow ((show g = g0 + g1 from by ext t; simp [g0, g1]) ▸ hT_add g0 g1
          measurable_const (measurable_of_dependsOn_range hg1_const) ⟨‖c0‖, fun _ ↦ le_rfl⟩
          ⟨Bg + ‖c0‖, fun t ↦ (norm_sub_le (g t) c0).trans (add_le_add (hBg t) le_rfl)⟩ x)
          hp0.le).trans (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1)
    _ = ∫⁻ x, (T g0 x) ^ p ∂(haarMeasure m hm) + ∫⁻ x, (T g1 x) ^ p ∂(haarMeasure m hm) :=
        lintegral_add_left ((hT_meas g0 measurable_const ⟨‖c0‖, fun _ ↦ le_rfl⟩).pow_const p) _
    _ ≤ ENNReal.ofReal (C_base + 1) * martingaleHardyLinteg m hm p
          (fun n ↦ partialSum m hm (radix m n) g) := by
        refine (add_le_add hTg0_int hTg1_int).trans ?_
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        change ENNReal.ofReal C_base * _ ≤ _
        gcongr
        linarith

/-- **Weisz's general martingale `H_p → L_p` criterion**: if `Tmg` is `haarMeasure m hm`-almost
everywhere dominated by `liminf_{K → ∞} T (f K)` for every `f ∈ H_p(G_m)`, then `Tmg` maps
`H_p(G_m)` boundedly into `L_p(G_m)`. -/
theorem weisz_martingale_Lp_bound {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (T : (Group m → ℂ) → Group m → ℝ≥0∞)
    (hT_meas : ∀ h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) → Measurable (T h))
    (hT_add : ∀ h₁ h₂, Measurable h₁ → Measurable h₂ → (∃ B₁, ∀ t, ‖h₁ t‖ ≤ B₁) →
      (∃ B₂, ∀ t, ‖h₂ t‖ ≤ B₂) → ∀ x, T (h₁ + h₂) x ≤ T h₁ x + T h₂ x)
    (hT_smul : ∀ (c : ℂ) h, Measurable h → (∃ B, ∀ t, ‖h t‖ ≤ B) →
      ∀ x, T (fun t ↦ c * h t) x ≤ (‖c‖₊ : ℝ≥0∞) * T h x) {C_inf c_tail : ℝ}
    (hT_bdd : ∀ h B, Measurable h → (∀ t, ‖h t‖ ≤ B) → ∀ x, T h x ≤ ENNReal.ofReal (C_inf * B))
    (hT_tail : ∀ N x₀ a, IsMartingaleAtomOn m hm p N x₀ a →
      ∫⁻ x in (cylinder m N x₀)ᶜ, (T a x) ^ p ∂(haarMeasure m hm) ≤ ENNReal.ofReal c_tail)
    (Tmg : (ℕ → Group m → ℂ) → Group m → ℝ≥0∞)
    (hTmg_lim : ∀ f, IsMartingaleHardy m hm p f →
      ∀ᵐ x ∂(haarMeasure m hm), Tmg f x ≤ liminf (fun K ↦ T (f K) x) atTop) :
    ∃ C_p > 0, ∀ f, IsMartingaleHardy m hm p f →
      ∫⁻ x, (Tmg f x) ^ p ∂(haarMeasure m hm) ≤
        ENNReal.ofReal C_p * martingaleHardyLinteg m hm p f := by
  obtain ⟨C_p, hCp_pos, hlevel⟩ := weisz_levelwise_Lp_bound hm hbdd hp0 hp1 T
    hT_meas hT_add hT_smul hT_bdd hT_tail
  refine ⟨C_p, hCp_pos, fun f hf ↦ ?_⟩
  have hmg := (isMartingaleHardy_iff.1 hf).1
  calc ∫⁻ x, (Tmg f x) ^ p ∂(haarMeasure m hm)
      ≤ ∫⁻ x, liminf (fun K ↦ (T (f K) x) ^ p) atTop ∂(haarMeasure m hm) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hTmg_lim f hf] with x hx
        exact (ENNReal.rpow_le_rpow hx hp0.le).trans_eq (by
          simp_rw [Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_rpow_of_pos hp0,
            ENNReal.iInf_rpow_of_pos hp0])
    _ ≤ liminf (fun K ↦ ∫⁻ x, (T (f K) x) ^ p ∂(haarMeasure m hm)) atTop :=
        lintegral_liminf_le fun K ↦ by
          obtain ⟨B, _, hB⟩ :=
            bounded_of_stronglyMeasurable_filtration hm (hmg.stronglyMeasurable K)
          exact (hT_meas (f K) (measurable_of_dependsOn_range
            (stronglyMeasurable_filtration_iff.mp (hmg.stronglyMeasurable K)))
            ⟨B, hB⟩).pow_const p
    _ ≤ ENNReal.ofReal C_p * martingaleHardyLinteg m hm p f :=
        liminf_le_of_frequently_le (Eventually.of_forall fun K ↦
          (hlevel K (f K) (stronglyMeasurable_filtration_iff.mp
            (hmg.stronglyMeasurable K))).trans (by
            gcongr
            exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (iSup_le fun n ↦ by
              dsimp only
              rw [partialSum_radix_martingale_eq hm hmg n K x]
              exact norm_le_martingaleMax f (min n K) x) hp0.le)).frequently

end Vilenkin
