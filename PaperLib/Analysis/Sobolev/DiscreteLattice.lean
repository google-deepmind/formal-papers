module

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.OrderClosed

/-!
# Discrete Sobolev and Gagliardo–Nirenberg Inequalities on $\mathbb{Z}^3$

This module develops discrete Sobolev and Gagliardo–Nirenberg inequalities on the three-dimensional
integer lattice $\mathbb{Z}^3$ (`Fin 3 → ℤ`) via the discrete Loomis–Whitney inequality and
one-dimensional discrete variation bounds.

## Main declarations

- `Combinatorics.Grid.abs_le_half_tsum_diff_int`,
  `Combinatorics.Grid.tendsto_update_zero_of_summable_abs_rpow`,
  `Combinatorics.Grid.tendsto_update_zero_of_summable_sq`: one-dimensional discrete fundamental
  theorem bound $|g(k)| \le \frac{1}{2} \sum_{j \in \mathbb{Z}} |g(j+1) - g(j)|$ and linewise
  vanishing at infinity for $\ell^p(\mathbb{Z}^d)$ and $\ell^2(\mathbb{Z}^d)$ functions.
- `Combinatorics.Grid.sum_prod_sqrt_le_loomis_whitney`,
  `Combinatorics.Grid.summable_prod_sqrt_loomis_whitney`,
  `Combinatorics.Grid.tsum_prod_sqrt_le_loomis_whitney`: finite and infinite three-dimensional
  discrete Loomis–Whitney inequalities.
- `Combinatorics.Grid.latticeAxisDiffL1`, `Combinatorics.Grid.latticeAxisDiffL2Sq`,
  `Combinatorics.Grid.summable_abs_rpow_three_halves`,
  `Combinatorics.Grid.tsum_abs_rpow_three_halves_le`: directional discrete $\ell^1$ variations,
  directional discrete Dirichlet energies, and the $\ell^1 \to \ell^{3/2}$ discrete
  Gagliardo–Nirenberg–Sobolev inequality on $\mathbb{Z}^3$.
- `Combinatorics.Grid.summable_pow_six_of_summable_sq`,
  `Combinatorics.Grid.summable_axis_diff_sq_of_summable_sq`,
  `Combinatorics.Grid.tsum_pow_six_le_dirichlet_cube`,
  `Combinatorics.Grid.tsum_pow_six_le_dirichlet_cube_isotropic`,
  `Combinatorics.Grid.rpow_tsum_pow_six_le_dirichlet_sqrt`: the three-dimensional discrete
  $H^1 \to \ell^6$ Sobolev inequality in anisotropic product, isotropic cubic, and $\ell^6$-norm
  forms.
- `Combinatorics.Grid.summable_abs_rpow_of_summable_sq`,
  `Combinatorics.Grid.tsum_abs_rpow_le_interpolation`,
  `Combinatorics.Grid.tsum_abs_rpow_eight_thirds_le`,
  `Combinatorics.Grid.tsum_abs_rpow_ten_thirds_le`,
  `Combinatorics.Grid.rpow_tsum_abs_rpow_twelve_fifths_le`: $\ell^2$–$\ell^6$ Hölder
  interpolation and discrete Gagliardo–Nirenberg inequalities at exponents $8/3$, $10/3$, and
  $12/5$.

## References

* Yong Liu, Jun Wang, Kun Wang, Wen Yang, *Existence and nonexistence of minimizer for
  Thomas-Fermi-Dirac-Von Weizs\"{a}cker model on lattice graph*, arXiv:2304.12850 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Filter Topology

namespace Combinatorics.Grid

section OneDimVariation

private lemma sub_eq_sum_range_forward (g : ℤ → ℝ) (k : ℤ) (n : ℕ) :
    g (k + n) - g k = ∑ m ∈ Finset.range n, (g (k + m + 1) - g (k + m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring_nf

private lemma sub_eq_sum_range_backward (g : ℤ → ℝ) (k : ℤ) (n : ℕ) :
    g k - g (k - n) = ∑ m ∈ Finset.range n, (g (k - m - 1 + 1) - g (k - m - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring_nf

/-- One-dimensional discrete fundamental theorem bound: if $g : \mathbb{Z} \to \mathbb{R}$ vanishes
at $\pm\infty$ and has summable forward differences, then
$|g(k)| \le \frac{1}{2} \sum_{j \in \mathbb{Z}} |g(j+1) - g(j)|$ for every $k \in \mathbb{Z}$. -/
theorem abs_le_half_tsum_diff_int {g : ℤ → ℝ}
    (htop : Tendsto g atTop (𝓝 0)) (hbot : Tendsto g atBot (𝓝 0))
    (hs : Summable fun k : ℤ ↦ |g (k + 1) - g k|) (k : ℤ) :
    |g k| ≤ (1 / 2 : ℝ) * ∑' j : ℤ, |g (j + 1) - g j| := by
  let d : ℤ → ℝ := fun j ↦ |g (j + 1) - g j|
  have hd_nonneg : ∀ j, 0 ≤ d j := fun j ↦ abs_nonneg _
  let dR : ℤ → ℝ := fun j ↦ if k ≤ j then d j else 0
  let dL : ℤ → ℝ := fun j ↦ if j < k then d j else 0
  have hdR_nonneg : ∀ j, 0 ≤ dR j := fun j ↦ by dsimp [dR]; split_ifs <;> [exact hd_nonneg j; rfl]
  have hdL_nonneg : ∀ j, 0 ≤ dL j := fun j ↦ by dsimp [dL]; split_ifs <;> [exact hd_nonneg j; rfl]
  have hsR : Summable dR := Summable.of_nonneg_of_le hdR_nonneg
    (fun j ↦ by dsimp [dR]; split_ifs <;> [rfl; exact hd_nonneg j]) hs
  have hsL : Summable dL := Summable.of_nonneg_of_le hdL_nonneg
    (fun j ↦ by dsimp [dL]; split_ifs <;> [rfl; exact hd_nonneg j]) hs
  have hRight : |g k| ≤ ∑' j : ℤ, dR j := by
    have hshift : Tendsto (fun n : ℕ ↦ k + (n : ℤ)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop k tendsto_id).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ |g (k + (n : ℤ)) - g k|) atTop (𝓝 |g k|) := by
      have h1 : Tendsto (fun n : ℕ ↦ |g (k + (n : ℤ)) - g k|) atTop (𝓝 |(0 : ℝ) - g k|) :=
        ((htop.comp hshift).sub tendsto_const_nhds).abs
      simpa using h1
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hsum : |g (k + (n : ℤ)) - g k| ≤ ∑ m ∈ Finset.range n, d (k + m) := by
      rw [sub_eq_sum_range_forward]
      exact Finset.abs_sum_le_sum_abs _ _
    have hinj : Function.Injective (fun m : ℕ ↦ k + (m : ℤ)) := fun a b h ↦ by
      have hcast : (a : ℤ) = (b : ℤ) := by linarith
      exact Int.ofNat.inj hcast
    have hfin : ∑ m ∈ Finset.range n, d (k + m) =
        ∑ j ∈ (Finset.range n).image (fun m : ℕ ↦ k + (m : ℤ)), dR j := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hk : k ≤ k + (m : ℤ) := by omega
      simp [dR, hk]
    exact hsum.trans (hfin.le.trans (hsR.sum_le_tsum _ fun j _ ↦ hdR_nonneg j))
  have hLeft : |g k| ≤ ∑' j : ℤ, dL j := by
    have hshift : Tendsto (fun n : ℕ ↦ k - (n : ℤ)) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      filter_upwards [eventually_ge_atTop (k - b).toNat] with n hn
      omega
    have hlim : Tendsto (fun n : ℕ ↦ |g k - g (k - (n : ℤ))|) atTop (𝓝 |g k|) := by
      have h1 : Tendsto (fun n : ℕ ↦ |g k - g (k - (n : ℤ))|) atTop (𝓝 |g k - 0|) :=
        (tendsto_const_nhds.sub (hbot.comp hshift)).abs
      simpa using h1
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hsum : |g k - g (k - (n : ℤ))| ≤ ∑ m ∈ Finset.range n, d (k - m - 1) := by
      rw [sub_eq_sum_range_backward]
      exact Finset.abs_sum_le_sum_abs _ _
    have hinj : Function.Injective (fun m : ℕ ↦ k - (m : ℤ) - 1) := fun a b h ↦ by
      have hcast : (a : ℤ) = (b : ℤ) := by linarith
      exact Int.ofNat.inj hcast
    have hfin : ∑ m ∈ Finset.range n, d (k - m - 1) =
        ∑ j ∈ (Finset.range n).image (fun m : ℕ ↦ k - (m : ℤ) - 1), dL j := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hk : k - (m : ℤ) - 1 < k := by omega
      simp [dL, hk]
    exact hsum.trans (hfin.le.trans (hsL.sum_le_tsum _ fun j _ ↦ hdL_nonneg j))
  have hsplit : (∑' j : ℤ, dR j) + (∑' j : ℤ, dL j) = ∑' j : ℤ, d j := by
    rw [← hsR.tsum_add hsL]
    congr 1
    ext j
    dsimp [dR, dL]
    by_cases hkj : k ≤ j
    · have hnot : ¬ j < k := not_lt.mpr hkj
      simp [hkj, hnot]
    · have hlt : j < k := lt_of_not_ge hkj
      simp [hkj, hlt]
  linarith

/-- If $|f|^p$ is summable on $\mathbb{Z}^d$ for some $p > 0$, then $f$ vanishes at $\pm\infty$
along every coordinate line $k \mapsto \mathrm{update}\;x\;i\;k$. -/
theorem tendsto_update_zero_of_summable_abs_rpow {d : ℕ} {f : (Fin d → ℤ) → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : Summable fun x : Fin d → ℤ ↦ |f x| ^ p) (i : Fin d) (x : Fin d → ℤ) :
    Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0) := by
  have hinj : Function.Injective (fun k : ℤ ↦ Function.update x i k) := fun a b h ↦ by
    have := congr_fun h i
    simpa using this
  have hline : Summable fun k : ℤ ↦ |f (Function.update x i k)| ^ p := hf.comp_injective hinj
  have hcof : Tendsto (fun k : ℤ ↦ |f (Function.update x i k)| ^ p) cofinite (𝓝 0) :=
    hline.tendsto_cofinite_zero
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
  have habs_cof : Tendsto (fun k : ℤ ↦ |f (Function.update x i k)|) cofinite (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
      (Real.continuous_rpow_const hinv_pos.le).continuousAt
    have hcomp := (hcont.tendsto.comp hcof)
    rw [Real.zero_rpow hinv_pos.ne'] at hcomp
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hzero_cof : Tendsto (fun k : ℤ ↦ f (Function.update x i k)) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_cof)
  have htop_le : (atTop : Filter ℤ) ≤ cofinite := by
    intro s hs
    rw [mem_cofinite] at hs
    obtain ⟨M, hM⟩ := hs.bddAbove
    rw [mem_atTop_sets]
    refine ⟨M + 1, fun k hk ↦ ?_⟩
    by_contra hns
    have : k ≤ M := hM hns
    omega
  have hbot_le : (atBot : Filter ℤ) ≤ cofinite := by
    intro s hs
    rw [mem_cofinite] at hs
    obtain ⟨m, hm⟩ := hs.bddBelow
    rw [mem_atBot_sets]
    refine ⟨m - 1, fun k hk ↦ ?_⟩
    by_contra hns
    have : m ≤ k := hm hns
    omega
  exact ⟨hzero_cof.mono_left htop_le, hzero_cof.mono_left hbot_le⟩

/-- If $f \in \ell^2(\mathbb{Z}^d)$, then $f$ vanishes at $\pm\infty$ along every coordinate line
$k \mapsto \mathrm{update}\;x\;i\;k$. -/
theorem tendsto_update_zero_of_summable_sq {d : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf : Summable fun x : Fin d → ℤ ↦ (f x) ^ 2) (i : Fin d) (x : Fin d → ℤ) :
    Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0) := by
  refine tendsto_update_zero_of_summable_abs_rpow (p := 2) (by norm_num) ?_ i x
  refine hf.congr fun y ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

end OneDimVariation

section LoomisWhitney

private lemma finset_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi)
  have hA : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hcs

/-- Finite-cube three-dimensional discrete Loomis–Whitney inequality on $F^3 \subset \mathbb{Z}^3$
for nonnegative functions $g_0, g_1, g_2 : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$. -/
theorem sum_prod_sqrt_le_loomis_whitney {g₀ g₁ g₂ : ℤ × ℤ → ℝ}
    (hg₀ : ∀ q, 0 ≤ g₀ q) (hg₁ : ∀ q, 0 ≤ g₁ q) (hg₂ : ∀ q, 0 ≤ g₂ q) (F : Finset ℤ) :
    ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
        Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) ≤
      Real.sqrt (∑ y ∈ F, ∑ z ∈ F, g₀ (y, z)) *
        Real.sqrt (∑ x ∈ F, ∑ z ∈ F, g₁ (x, z)) *
        Real.sqrt (∑ x ∈ F, ∑ y ∈ F, g₂ (x, y)) := by
  have hswap :
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
          Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) =
        ∑ z ∈ F, ∑ p ∈ F ×ˢ F,
          (Real.sqrt (g₀ (p.2, z)) * Real.sqrt (g₁ (p.1, z))) * Real.sqrt (g₂ p) := by
    calc
      ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
          Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y))
        = ∑ x ∈ F, ∑ z ∈ F, ∑ y ∈ F,
            Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ z ∈ F, ∑ x ∈ F, ∑ y ∈ F,
            Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) :=
          Finset.sum_comm
      _ = ∑ z ∈ F, ∑ p ∈ F ×ˢ F,
            (Real.sqrt (g₀ (p.2, z)) * Real.sqrt (g₁ (p.1, z))) * Real.sqrt (g₂ p) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_product]
  rw [hswap]
  have hstep1 :
      ∑ z ∈ F, ∑ p ∈ F ×ˢ F,
          (Real.sqrt (g₀ (p.2, z)) * Real.sqrt (g₁ (p.1, z))) * Real.sqrt (g₂ p) ≤
        ∑ z ∈ F,
          (Real.sqrt (∑ y ∈ F, g₀ (y, z)) * Real.sqrt (∑ x ∈ F, g₁ (x, z))) *
            Real.sqrt (∑ x ∈ F, ∑ y ∈ F, g₂ (x, y)) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hcs := finset_sum_mul_le_sqrt (F ×ˢ F)
      (a := fun p ↦ Real.sqrt (g₀ (p.2, z)) * Real.sqrt (g₁ (p.1, z)))
      (b := fun p ↦ Real.sqrt (g₂ p))
      (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun _ _ ↦ Real.sqrt_nonneg _)
    have hA : ∑ p ∈ F ×ˢ F, (Real.sqrt (g₀ (p.2, z)) * Real.sqrt (g₁ (p.1, z))) ^ 2 =
        (∑ y ∈ F, g₀ (y, z)) * (∑ x ∈ F, g₁ (x, z)) := by
      rw [Finset.sum_product]
      calc
        ∑ x ∈ F, ∑ y ∈ F, (Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z))) ^ 2
          = ∑ x ∈ F, ∑ y ∈ F, g₀ (y, z) * g₁ (x, z) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [mul_pow, Real.sq_sqrt (hg₀ _), Real.sq_sqrt (hg₁ _)]
        _ = (∑ y ∈ F, g₀ (y, z)) * (∑ x ∈ F, g₁ (x, z)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
            rw [← Finset.mul_sum]
    have hB : ∑ p ∈ F ×ˢ F, (Real.sqrt (g₂ p)) ^ 2 = ∑ x ∈ F, ∑ y ∈ F, g₂ (x, y) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hg₂ _)
    rw [hA, hB, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ hg₀ _)] at hcs
    exact hcs
  have hstep2 :
      ∑ z ∈ F,
          (Real.sqrt (∑ y ∈ F, g₀ (y, z)) * Real.sqrt (∑ x ∈ F, g₁ (x, z))) *
            Real.sqrt (∑ x ∈ F, ∑ y ∈ F, g₂ (x, y)) ≤
        Real.sqrt (∑ y ∈ F, ∑ z ∈ F, g₀ (y, z)) *
          Real.sqrt (∑ x ∈ F, ∑ z ∈ F, g₁ (x, z)) *
          Real.sqrt (∑ x ∈ F, ∑ y ∈ F, g₂ (x, y)) := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hcs := finset_sum_mul_le_sqrt F
      (a := fun z ↦ Real.sqrt (∑ y ∈ F, g₀ (y, z)))
      (b := fun z ↦ Real.sqrt (∑ x ∈ F, g₁ (x, z)))
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
    have hA : ∑ z ∈ F, (Real.sqrt (∑ y ∈ F, g₀ (y, z))) ^ 2 = ∑ y ∈ F, ∑ z ∈ F, g₀ (y, z) := by
      calc
        ∑ z ∈ F, (Real.sqrt (∑ y ∈ F, g₀ (y, z))) ^ 2
          = ∑ z ∈ F, ∑ y ∈ F, g₀ (y, z) :=
            Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ hg₀ _)
        _ = ∑ y ∈ F, ∑ z ∈ F, g₀ (y, z) := Finset.sum_comm
    have hB : ∑ z ∈ F, (Real.sqrt (∑ x ∈ F, g₁ (x, z))) ^ 2 = ∑ x ∈ F, ∑ z ∈ F, g₁ (x, z) := by
      calc
        ∑ z ∈ F, (Real.sqrt (∑ x ∈ F, g₁ (x, z))) ^ 2
          = ∑ z ∈ F, ∑ x ∈ F, g₁ (x, z) :=
            Finset.sum_congr rfl fun z _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ hg₁ _)
        _ = ∑ x ∈ F, ∑ z ∈ F, g₁ (x, z) := Finset.sum_comm
    rw [hA, hB] at hcs
    exact hcs
  exact hstep1.trans hstep2

private lemma sum_finset_prod_sqrt_le_loomis_whitney {g₀ g₁ g₂ : ℤ × ℤ → ℝ}
    (hg₀ : ∀ q, 0 ≤ g₀ q) (hg₁ : ∀ q, 0 ≤ g₁ q) (hg₂ : ∀ q, 0 ≤ g₂ q)
    (hs₀ : Summable g₀) (hs₁ : Summable g₁) (hs₂ : Summable g₂)
    (S : Finset (ℤ × ℤ × ℤ)) :
    ∑ p ∈ S, Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
        Real.sqrt (g₂ (p.1, p.2.1)) ≤
      Real.sqrt (∑' q, g₀ q) * Real.sqrt (∑' q, g₁ q) * Real.sqrt (∑' q, g₂ q) := by
  let F : Finset ℤ :=
    S.image Prod.fst ∪ S.image (fun p ↦ p.2.1) ∪ S.image (fun p ↦ p.2.2)
  have hsub : S ⊆ F ×ˢ (F ×ˢ F) := by
    intro p hp
    simp only [Finset.mem_product, F, Finset.mem_union, Finset.mem_image]
    exact ⟨Or.inl (Or.inl ⟨p, hp, rfl⟩), Or.inl (Or.inr ⟨p, hp, rfl⟩), Or.inr ⟨p, hp, rfl⟩⟩
  have hle1 :
      ∑ p ∈ S, Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
          Real.sqrt (g₂ (p.1, p.2.1)) ≤
        ∑ p ∈ F ×ˢ (F ×ˢ F), Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
          Real.sqrt (g₂ (p.1, p.2.1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hcube :
      ∑ p ∈ F ×ˢ (F ×ˢ F), Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
          Real.sqrt (g₂ (p.1, p.2.1)) =
        ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
          Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_product]
  have h0 : ∑ y ∈ F, ∑ z ∈ F, g₀ (y, z) ≤ ∑' q, g₀ q := by
    rw [← Finset.sum_product']
    exact hs₀.sum_le_tsum (F ×ˢ F) fun q _ ↦ hg₀ q
  have h1 : ∑ x ∈ F, ∑ z ∈ F, g₁ (x, z) ≤ ∑' q, g₁ q := by
    rw [← Finset.sum_product']
    exact hs₁.sum_le_tsum (F ×ˢ F) fun q _ ↦ hg₁ q
  have h2 : ∑ x ∈ F, ∑ y ∈ F, g₂ (x, y) ≤ ∑' q, g₂ q := by
    rw [← Finset.sum_product']
    exact hs₂.sum_le_tsum (F ×ˢ F) fun q _ ↦ hg₂ q
  calc
    ∑ p ∈ S, Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
        Real.sqrt (g₂ (p.1, p.2.1))
      ≤ ∑ x ∈ F, ∑ y ∈ F, ∑ z ∈ F,
          Real.sqrt (g₀ (y, z)) * Real.sqrt (g₁ (x, z)) * Real.sqrt (g₂ (x, y)) :=
        hcube ▸ hle1
    _ ≤ Real.sqrt (∑ y ∈ F, ∑ z ∈ F, g₀ (y, z)) *
          Real.sqrt (∑ x ∈ F, ∑ z ∈ F, g₁ (x, z)) *
          Real.sqrt (∑ x ∈ F, ∑ y ∈ F, g₂ (x, y)) :=
        sum_prod_sqrt_le_loomis_whitney hg₀ hg₁ hg₂ F
    _ ≤ Real.sqrt (∑' q, g₀ q) * Real.sqrt (∑' q, g₁ q) * Real.sqrt (∑' q, g₂ q) := by
        gcongr

/-- Summability in the three-dimensional discrete Loomis–Whitney inequality on $\mathbb{Z}^3$. -/
theorem summable_prod_sqrt_loomis_whitney {g₀ g₁ g₂ : ℤ × ℤ → ℝ}
    (hg₀ : ∀ q, 0 ≤ g₀ q) (hg₁ : ∀ q, 0 ≤ g₁ q) (hg₂ : ∀ q, 0 ≤ g₂ q)
    (hs₀ : Summable g₀) (hs₁ : Summable g₁) (hs₂ : Summable g₂) :
    Summable fun p : ℤ × ℤ × ℤ ↦
      Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
        Real.sqrt (g₂ (p.1, p.2.1)) :=
  summable_of_sum_le (fun _ ↦ by positivity)
    (sum_finset_prod_sqrt_le_loomis_whitney hg₀ hg₁ hg₂ hs₀ hs₁ hs₂)

/-- Three-dimensional discrete Loomis–Whitney inequality on $\mathbb{Z}^3$: for nonnegative
summable $g_0, g_1, g_2 : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$,
$\sum_{(x,y,z)} \sqrt{g_0(y,z)}\sqrt{g_1(x,z)}\sqrt{g_2(x,y)}
\le \sqrt{\sum g_0}\sqrt{\sum g_1}\sqrt{\sum g_2}$. -/
theorem tsum_prod_sqrt_le_loomis_whitney {g₀ g₁ g₂ : ℤ × ℤ → ℝ}
    (hg₀ : ∀ q, 0 ≤ g₀ q) (hg₁ : ∀ q, 0 ≤ g₁ q) (hg₂ : ∀ q, 0 ≤ g₂ q)
    (hs₀ : Summable g₀) (hs₁ : Summable g₁) (hs₂ : Summable g₂) :
    ∑' p : ℤ × ℤ × ℤ,
        Real.sqrt (g₀ (p.2.1, p.2.2)) * Real.sqrt (g₁ (p.1, p.2.2)) *
          Real.sqrt (g₂ (p.1, p.2.1)) ≤
      Real.sqrt (∑' q, g₀ q) * Real.sqrt (∑' q, g₁ q) * Real.sqrt (∑' q, g₂ q) :=
  (summable_prod_sqrt_loomis_whitney hg₀ hg₁ hg₂ hs₀ hs₁ hs₂).tsum_le_of_sum_le
    (sum_finset_prod_sqrt_le_loomis_whitney hg₀ hg₁ hg₂ hs₀ hs₁ hs₂)

end LoomisWhitney

section DiscreteGNS

/-- Directional discrete $\ell^1$ variation
$\sum_{x \in \mathbb{Z}^3} |u(x + e_i) - u(x)|$ along axis $i \in \mathrm{Fin}\,3$. -/
noncomputable def latticeAxisDiffL1 (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) : ℝ :=
  ∑' x : Fin 3 → ℤ, |u (x + intAxisPoint 3 i 1) - u x|

/-- Definitional unfolding of `Combinatorics.Grid.latticeAxisDiffL1`. -/
lemma latticeAxisDiffL1_def (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    latticeAxisDiffL1 u i = ∑' x : Fin 3 → ℤ, |u (x + intAxisPoint 3 i 1) - u x| := rfl

/-- Nonnegativity of `Combinatorics.Grid.latticeAxisDiffL1`. -/
lemma latticeAxisDiffL1_nonneg (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    0 ≤ latticeAxisDiffL1 u i :=
  tsum_nonneg fun _ ↦ abs_nonneg _

/-- The directional discrete $\ell^1$ variation of the zero function vanishes. -/
@[simp, grind =]
lemma latticeAxisDiffL1_zero (i : Fin 3) : latticeAxisDiffL1 (0 : (Fin 3 → ℤ) → ℝ) i = 0 := by
  simp [latticeAxisDiffL1_def]

/-- Negation preserves `Combinatorics.Grid.latticeAxisDiffL1`. -/
@[simp, grind =]
lemma latticeAxisDiffL1_neg (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    latticeAxisDiffL1 (-u) i = latticeAxisDiffL1 u i := by
  simp only [latticeAxisDiffL1_def, Pi.neg_apply]
  congr 1
  ext x
  rw [← neg_sub', abs_neg, abs_sub_comm]

/-- Directional discrete Dirichlet energy
$\sum_{x \in \mathbb{Z}^3} (u(x + e_i) - u(x))^2$ along axis $i \in \mathrm{Fin}\,3$. -/
noncomputable def latticeAxisDiffL2Sq (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) : ℝ :=
  ∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1) - u x) ^ 2

/-- Definitional unfolding of `Combinatorics.Grid.latticeAxisDiffL2Sq`. -/
lemma latticeAxisDiffL2Sq_def (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    latticeAxisDiffL2Sq u i = ∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1) - u x) ^ 2 := rfl

/-- Nonnegativity of `Combinatorics.Grid.latticeAxisDiffL2Sq`. -/
lemma latticeAxisDiffL2Sq_nonneg (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    0 ≤ latticeAxisDiffL2Sq u i :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- The directional discrete Dirichlet energy of the zero function vanishes. -/
@[simp, grind =]
lemma latticeAxisDiffL2Sq_zero (i : Fin 3) : latticeAxisDiffL2Sq (0 : (Fin 3 → ℤ) → ℝ) i = 0 := by
  simp [latticeAxisDiffL2Sq_def]

/-- Negation preserves `Combinatorics.Grid.latticeAxisDiffL2Sq`. -/
@[simp, grind =]
lemma latticeAxisDiffL2Sq_neg (u : (Fin 3 → ℤ) → ℝ) (i : Fin 3) :
    latticeAxisDiffL2Sq (-u) i = latticeAxisDiffL2Sq u i := by
  simp only [latticeAxisDiffL2Sq_def, Pi.neg_apply]
  congr 1
  ext x
  ring

private def equivFin3Int : (ℤ × ℤ × ℤ) ≃ (Fin 3 → ℤ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl

private def axisSliceEquiv (i : Fin 3) : (ℤ × ℤ) × ℤ ≃ (Fin 3 → ℤ) :=
  match i with
  | 0 =>
    { toFun := fun ⟨⟨y, z⟩, x⟩ ↦ ![x, y, z]
      invFun := fun v ↦ ((v 1, v 2), v 0)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext j; fin_cases j <;> rfl }
  | 1 =>
    { toFun := fun ⟨⟨x, z⟩, y⟩ ↦ ![x, y, z]
      invFun := fun v ↦ ((v 0, v 2), v 1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext j; fin_cases j <;> rfl }
  | 2 =>
    { toFun := fun ⟨⟨x, y⟩, z⟩ ↦ ![x, y, z]
      invFun := fun v ↦ ((v 0, v 1), v 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext j; fin_cases j <;> rfl }

private lemma axisSliceEquiv_add_one (i : Fin 3) (q : ℤ × ℤ) (k : ℤ) :
    axisSliceEquiv i (q, k) + intAxisPoint 3 i 1 = axisSliceEquiv i (q, k + 1) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [axisSliceEquiv, intAxisPoint_apply]

private lemma axisSliceEquiv_update (i : Fin 3) (q : ℤ × ℤ) (k m : ℤ) :
    Function.update (axisSliceEquiv i (q, k)) i m = axisSliceEquiv i (q, m) := by
  fin_cases i <;> ext j <;> fin_cases j <;> rfl

private lemma sqrt_mul_sqrt_mul_sqrt_eq_rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a * Real.sqrt a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add' ha (by norm_num),
    ← Real.rpow_add' ha (by norm_num)]
  norm_num

private lemma summable_tsum_prod_fst {α β : Type*} {F : α × β → ℝ}
    (hnn : ∀ p, 0 ≤ F p) (hs : Summable F) :
    Summable (fun a : α ↦ ∑' b : β, F (a, b)) ∧
    ∑' a : α, (∑' b : β, F (a, b)) = ∑' p : α × β, F p := by
  have hfiber : ∀ a : α, Summable fun b : β ↦ F (a, b) := hs.prod_factor
  have hsum : Summable fun a : α ↦ ∑' b : β, F (a, b) := by
    refine summable_of_sum_le (c := ∑' p : α × β, F p)
      (fun a ↦ tsum_nonneg fun b ↦ hnn (a, b)) fun s ↦ ?_
    rw [(Summable.tsum_finsetSum fun a _ ↦ hfiber a).symm]
    refine (summable_sum fun a _ ↦ hfiber a).tsum_le_of_sum_le fun t ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact hs.sum_le_tsum (s ×ˢ t) fun p _ ↦ hnn p
  exact ⟨hsum, (hs.tsum_prod' hfiber).symm⟩

private lemma axis_variation_fiber {f : (Fin 3 → ℤ) → ℝ} (i : Fin 3)
    (htop : ∀ x : Fin 3 → ℤ, Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0))
    (hbot : ∀ x : Fin 3 → ℤ, Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0))
    (hs : Summable fun x : Fin 3 → ℤ ↦ |f (x + intAxisPoint 3 i 1) - f x|) :
    let g : ℤ × ℤ → ℝ := fun q ↦
      ∑' k : ℤ, |f (axisSliceEquiv i (q, k + 1)) - f (axisSliceEquiv i (q, k))|
    (∀ q, 0 ≤ g q) ∧ Summable g ∧ (∑' q, g q = latticeAxisDiffL1 f i) ∧
    (∀ q k, |f (axisSliceEquiv i (q, k))| ≤ (1 / 2 : ℝ) * g q) := by
  intro g
  have hprod : Summable fun p : (ℤ × ℤ) × ℤ ↦
      |f (axisSliceEquiv i (p.1, p.2 + 1)) - f (axisSliceEquiv i (p.1, p.2))| := by
    refine (hs.comp_injective (axisSliceEquiv i).injective).congr fun ⟨q, k⟩ ↦ ?_
    dsimp [Function.comp_apply]
    rw [axisSliceEquiv_add_one]
  obtain ⟨hsg, htsum⟩ := summable_tsum_prod_fst (fun _ ↦ abs_nonneg _) hprod
  refine ⟨fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _, hsg, ?_, ?_⟩
  · rw [show ∑' q, g q = ∑' p : (ℤ × ℤ) × ℤ,
        |f (axisSliceEquiv i (p.1, p.2 + 1)) - f (axisSliceEquiv i (p.1, p.2))| from htsum,
      latticeAxisDiffL1_def, ← (axisSliceEquiv i).tsum_eq]
    congr 1; ext ⟨q, k⟩; rw [axisSliceEquiv_add_one]
  · intro q k
    have h1d := abs_le_half_tsum_diff_int
      (g := fun m ↦ f (Function.update (axisSliceEquiv i (q, k)) i m))
      (htop _) (hbot _)
      ((hprod.prod_factor q).congr fun m ↦ by simp [axisSliceEquiv_update]) k
    simpa [g, axisSliceEquiv_update] using h1d

private lemma summable_and_tsum_abs_rpow_three_halves {f : (Fin 3 → ℤ) → ℝ}
    (htop : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0))
    (hbot : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0))
    (hs : ∀ i : Fin 3, Summable fun x : Fin 3 → ℤ ↦ |f (x + intAxisPoint 3 i 1) - f x|) :
    Summable (fun x : Fin 3 → ℤ ↦ |f x| ^ (3 / 2 : ℝ)) ∧
    ∑' x : Fin 3 → ℤ, |f x| ^ (3 / 2 : ℝ) ≤
      (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 * latticeAxisDiffL1 f 2) := by
  let g : Fin 3 → ℤ × ℤ → ℝ := fun i q ↦
    ∑' k : ℤ, |f (axisSliceEquiv i (q, k + 1)) - f (axisSliceEquiv i (q, k))|
  obtain ⟨hg₀_nn, hsg₀, htsum_g₀, hbd₀⟩ := axis_variation_fiber 0 (htop 0) (hbot 0) (hs 0)
  obtain ⟨hg₁_nn, hsg₁, htsum_g₁, hbd₁⟩ := axis_variation_fiber 1 (htop 1) (hbot 1) (hs 1)
  obtain ⟨hg₂_nn, hsg₂, htsum_g₂, hbd₂⟩ := axis_variation_fiber 2 (htop 2) (hbot 2) (hs 2)
  have hpt : ∀ p : ℤ × ℤ × ℤ,
      |f (equivFin3Int p)| ^ (3 / 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          (Real.sqrt (g 0 (p.2.1, p.2.2)) * Real.sqrt (g 1 (p.1, p.2.2)) *
            Real.sqrt (g 2 (p.1, p.2.1))) := by
    rintro ⟨x, y, z⟩
    have hs0 : Real.sqrt |f ![x, y, z]| ≤ Real.sqrt (1 / 2) * Real.sqrt (g 0 (y, z)) := by
      simpa [g, axisSliceEquiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Real.sqrt_le_sqrt (hbd₀ (y, z) x)
    have hs1 : Real.sqrt |f ![x, y, z]| ≤ Real.sqrt (1 / 2) * Real.sqrt (g 1 (x, z)) := by
      simpa [g, axisSliceEquiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Real.sqrt_le_sqrt (hbd₁ (x, z) y)
    have hs2 : Real.sqrt |f ![x, y, z]| ≤ Real.sqrt (1 / 2) * Real.sqrt (g 2 (x, y)) := by
      simpa [g, axisSliceEquiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Real.sqrt_le_sqrt (hbd₂ (x, y) z)
    dsimp [equivFin3Int]
    rw [← sqrt_mul_sqrt_mul_sqrt_eq_rpow_three_halves (abs_nonneg _)]
    calc
      Real.sqrt |f ![x, y, z]| * Real.sqrt |f ![x, y, z]| * Real.sqrt |f ![x, y, z]|
        ≤ (Real.sqrt (1 / 2) * Real.sqrt (g 0 (y, z))) *
            (Real.sqrt (1 / 2) * Real.sqrt (g 1 (x, z))) *
            (Real.sqrt (1 / 2) * Real.sqrt (g 2 (x, y))) := by gcongr
      _ = (Real.sqrt (1 / 2) * Real.sqrt (1 / 2) * Real.sqrt (1 / 2)) *
            (Real.sqrt (g 0 (y, z)) * Real.sqrt (g 1 (x, z)) * Real.sqrt (g 2 (x, y))) := by ring
      _ = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
            (Real.sqrt (g 0 (y, z)) * Real.sqrt (g 1 (x, z)) * Real.sqrt (g 2 (x, y))) := by
          rw [sqrt_mul_sqrt_mul_sqrt_eq_rpow_three_halves (by norm_num)]
  have hlw_sum := summable_prod_sqrt_loomis_whitney hg₀_nn hg₁_nn hg₂_nn hsg₀ hsg₁ hsg₂
  have hsum_prod : Summable fun p : ℤ × ℤ × ℤ ↦ |f (equivFin3Int p)| ^ (3 / 2 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (hlw_sum.mul_left _)
  refine ⟨(equivFin3Int.summable_iff).mp hsum_prod, ?_⟩
  rw [← equivFin3Int.tsum_eq]
  calc
    ∑' p : ℤ × ℤ × ℤ, |f (equivFin3Int p)| ^ (3 / 2 : ℝ)
      ≤ ∑' p : ℤ × ℤ × ℤ, (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          (Real.sqrt (g 0 (p.2.1, p.2.2)) * Real.sqrt (g 1 (p.1, p.2.2)) *
            Real.sqrt (g 2 (p.1, p.2.1))) :=
        hsum_prod.tsum_le_tsum hpt (hlw_sum.mul_left _)
    _ = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          ∑' p : ℤ × ℤ × ℤ, Real.sqrt (g 0 (p.2.1, p.2.2)) * Real.sqrt (g 1 (p.1, p.2.2)) *
            Real.sqrt (g 2 (p.1, p.2.1)) := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          (Real.sqrt (∑' q, g 0 q) * Real.sqrt (∑' q, g 1 q) * Real.sqrt (∑' q, g 2 q)) := by
        gcongr
        exact tsum_prod_sqrt_le_loomis_whitney hg₀_nn hg₁_nn hg₂_nn hsg₀ hsg₁ hsg₂
    _ = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 * latticeAxisDiffL1 f 2) := by
        rw [htsum_g₀, htsum_g₁, htsum_g₂,
          Real.sqrt_mul (mul_nonneg (latticeAxisDiffL1_nonneg f 0) (latticeAxisDiffL1_nonneg f 1)),
          Real.sqrt_mul (latticeAxisDiffL1_nonneg f 0)]

/-- Summability of $|f|^{3/2}$ on $\mathbb{Z}^3$ for a function vanishing at infinity along each
coordinate line with summable directional differences. -/
theorem summable_abs_rpow_three_halves {f : (Fin 3 → ℤ) → ℝ}
    (htop : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0))
    (hbot : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0))
    (hs : ∀ i : Fin 3, Summable fun x : Fin 3 → ℤ ↦ |f (x + intAxisPoint 3 i 1) - f x|) :
    Summable fun x : Fin 3 → ℤ ↦ |f x| ^ (3 / 2 : ℝ) :=
  (summable_and_tsum_abs_rpow_three_halves htop hbot hs).1

/-- Three-dimensional discrete Gagliardo–Nirenberg–Sobolev inequality ($\ell^1 \to \ell^{3/2}$) on
$\mathbb{Z}^3$: if $f$ vanishes at $\pm\infty$ along every coordinate line and has summable
directional differences, then
$\sum_{x \in \mathbb{Z}^3} |f(x)|^{3/2} \le (1/2)^{3/2} \sqrt{V_0(f) V_1(f) V_2(f)}$. -/
theorem tsum_abs_rpow_three_halves_le {f : (Fin 3 → ℤ) → ℝ}
    (htop : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0))
    (hbot : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0))
    (hs : ∀ i : Fin 3, Summable fun x : Fin 3 → ℤ ↦ |f (x + intAxisPoint 3 i 1) - f x|) :
    ∑' x : Fin 3 → ℤ, |f x| ^ (3 / 2 : ℝ) ≤
      (1 / 2 : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 * latticeAxisDiffL1 f 2) :=
  (summable_and_tsum_abs_rpow_three_halves htop hbot hs).2

end DiscreteGNS

section DiscreteSobolevH1

private lemma summable_mul_of_summable_sq {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable fun i ↦ (a i) ^ 2) (hsb : Summable fun i ↦ (b i) ^ 2) :
    Summable fun i ↦ a i * b i := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha i) (hb i))
    (fun i ↦ ?_) ((hsa.add hsb).mul_left (1 / 2 : ℝ))
  nlinarith [sq_nonneg (a i - b i)]

private lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : Summable fun i ↦ (a i) ^ 2) (hsb : Summable fun i ↦ (b i) ^ 2) :
    ∑' i, a i * b i ≤ Real.sqrt (∑' i, (a i) ^ 2) * Real.sqrt (∑' i, (b i) ^ 2) := by
  refine (summable_mul_of_summable_sq ha hb hsa hsb).tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ i ∈ s, a i * b i
      ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) :=
        finset_sum_mul_le_sqrt s (fun i _ ↦ ha i) (fun i _ ↦ hb i)
    _ ≤ Real.sqrt (∑' i, (a i) ^ 2) * Real.sqrt (∑' i, (b i) ^ 2) := by
        gcongr
        · exact hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _
        · exact hsb.sum_le_tsum s fun _ _ ↦ sq_nonneg _

private lemma abs_pow_four_sub_le (a b : ℝ) :
    |a ^ 4 - b ^ 4| ≤ 2 * |a - b| * (|a| ^ 3 + |b| ^ 3) := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a + b) * (a ^ 2 + b ^ 2) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
  have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hsq : a ^ 2 + b ^ 2 = |a| ^ 2 + |b| ^ 2 := by rw [sq_abs, sq_abs]
  have halg : (|a| + |b|) * (|a| ^ 2 + |b| ^ 2) ≤ 2 * (|a| ^ 3 + |b| ^ 3) := by
    have h0 : 0 ≤ (|a| - |b|) ^ 2 * (|a| + |b|) := by positivity
    nlinarith
  have hstep : |a - b| * |a + b| * (a ^ 2 + b ^ 2) ≤
      |a - b| * ((|a| + |b|) * (|a| ^ 2 + |b| ^ 2)) := by
    rw [hsq, mul_assoc]
    gcongr
  calc
    |a - b| * |a + b| * (a ^ 2 + b ^ 2)
      ≤ |a - b| * ((|a| + |b|) * (|a| ^ 2 + |b| ^ 2)) := hstep
    _ ≤ |a - b| * (2 * (|a| ^ 3 + |b| ^ 3)) := by gcongr
    _ = 2 * |a - b| * (|a| ^ 3 + |b| ^ 3) := by ring

private lemma am_gm_three_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have h1 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have h2 : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
  nlinarith

/-- Any $u \in \ell^2(\mathbb{Z}^3)$ satisfies $u^6 \in \ell^1(\mathbb{Z}^3)$. -/
theorem summable_pow_six_of_summable_sq {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 6 := by
  let M : ℝ := ∑' x : Fin 3 → ℤ, (u x) ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (hu.mul_left (M ^ 2))
  have hle : (u x) ^ 2 ≤ M := hu.le_tsum x fun _ _ ↦ sq_nonneg _
  have hsq_le : ((u x) ^ 2) ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg (u x)]
  calc
    (u x) ^ 6 = ((u x) ^ 2) ^ 2 * (u x) ^ 2 := by ring
    _ ≤ M ^ 2 * (u x) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

/-- Any $u \in \ell^2(\mathbb{Z}^3)$ has summable squared directional differences along every
coordinate axis $i \in \mathrm{Fin}\,3$. -/
theorem summable_axis_diff_sq_of_summable_sq {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) (i : Fin 3) :
    Summable fun x : Fin 3 → ℤ ↦ (u (x + intAxisPoint 3 i 1) - u x) ^ 2 := by
  have hshift : Summable fun x : Fin 3 → ℤ ↦ (u (x + intAxisPoint 3 i 1)) ^ 2 :=
    hu.comp_injective (Equiv.addRight (intAxisPoint 3 i 1)).injective
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
    ((hshift.add hu).mul_left 2)
  nlinarith [sq_nonneg (u (x + intAxisPoint 3 i 1) + u x)]

private lemma latticeAxisDiffL1_pow_four_le {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) (i : Fin 3) :
    Summable (fun x : Fin 3 → ℤ ↦ |(u (x + intAxisPoint 3 i 1)) ^ 4 - (u x) ^ 4|) ∧
    latticeAxisDiffL1 (fun x ↦ (u x) ^ 4) i ≤
      4 * Real.sqrt (latticeAxisDiffL2Sq u i) * Real.sqrt (∑' x : Fin 3 → ℤ, (u x) ^ 6) := by
  let S : ℝ := ∑' x : Fin 3 → ℤ, (u x) ^ 6
  let e := Equiv.addRight (intAxisPoint 3 i 1)
  have hs6 : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 6 := summable_pow_six_of_summable_sq hu
  have hdiff_sq : Summable fun x : Fin 3 → ℤ ↦ (|u (x + intAxisPoint 3 i 1) - u x|) ^ 2 :=
    (summable_axis_diff_sq_of_summable_sq hu i).congr fun x ↦ (sq_abs _).symm
  have hshift6 : Summable fun x : Fin 3 → ℤ ↦ (u (x + intAxisPoint 3 i 1)) ^ 6 :=
    hs6.comp_injective e.injective
  have hcub_pt : ∀ x : Fin 3 → ℤ,
      (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) ^ 2 ≤
        2 * ((u (x + intAxisPoint 3 i 1)) ^ 6 + (u x) ^ 6) := fun x ↦ by
    have h6 : ∀ t : ℝ, |t| ^ 6 = t ^ 6 := fun t ↦ by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
    have ha := h6 (u (x + intAxisPoint 3 i 1))
    have hb := h6 (u x)
    nlinarith [sq_nonneg (|u (x + intAxisPoint 3 i 1)| ^ 3 - |u x| ^ 3)]
  have hcub_sq : Summable fun x : Fin 3 → ℤ ↦
      (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcub_pt ((hshift6.add hs6).mul_left 2)
  have hcub_tsum : ∑' x : Fin 3 → ℤ, (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) ^ 2 ≤
      4 * S := by
    calc
      ∑' x : Fin 3 → ℤ, (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) ^ 2
        ≤ ∑' x : Fin 3 → ℤ, 2 * ((u (x + intAxisPoint 3 i 1)) ^ 6 + (u x) ^ 6) :=
          hcub_sq.tsum_le_tsum hcub_pt ((hshift6.add hs6).mul_left 2)
      _ = 2 * ((∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1)) ^ 6) + S) := by
          rw [tsum_mul_left, hshift6.tsum_add hs6]
      _ = 4 * S := by
          have hshift6_eq : ∑' x : Fin 3 → ℤ, (u (x + intAxisPoint 3 i 1)) ^ 6 = S :=
            e.tsum_eq (fun x : Fin 3 → ℤ ↦ (u x) ^ 6)
          rw [hshift6_eq]; ring
  have hprod_sum : Summable fun x : Fin 3 → ℤ ↦
      |u (x + intAxisPoint 3 i 1) - u x| * (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) :=
    summable_mul_of_summable_sq (fun _ ↦ abs_nonneg _) (fun _ ↦ by positivity) hdiff_sq hcub_sq
  have hf_sum : Summable fun x : Fin 3 → ℤ ↦ |(u (x + intAxisPoint 3 i 1)) ^ 4 - (u x) ^ 4| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun x ↦ by simpa [mul_assoc] using abs_pow_four_sub_le (u (x + intAxisPoint 3 i 1)) (u x))
      (hprod_sum.mul_left 2)
  refine ⟨hf_sum, ?_⟩
  have hcs := tsum_mul_le_sqrt_mul_sqrt (fun _ ↦ abs_nonneg _) (fun _ ↦ by positivity)
    hdiff_sq hcub_sq
  have hdiff_eq : ∑' x : Fin 3 → ℤ, |u (x + intAxisPoint 3 i 1) - u x| ^ 2 =
      latticeAxisDiffL2Sq u i := by
    rw [latticeAxisDiffL2Sq_def]; congr 1; ext x; exact sq_abs _
  rw [hdiff_eq] at hcs
  calc
    latticeAxisDiffL1 (fun x ↦ (u x) ^ 4) i
      ≤ ∑' x : Fin 3 → ℤ, 2 * (|u (x + intAxisPoint 3 i 1) - u x| *
          (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3)) :=
        hf_sum.tsum_le_tsum (fun x ↦ by
            simpa [mul_assoc] using abs_pow_four_sub_le (u (x + intAxisPoint 3 i 1)) (u x))
          (hprod_sum.mul_left 2)
    _ = 2 * ∑' x : Fin 3 → ℤ, |u (x + intAxisPoint 3 i 1) - u x| *
          (|u (x + intAxisPoint 3 i 1)| ^ 3 + |u x| ^ 3) := tsum_mul_left
    _ ≤ 2 * (Real.sqrt (latticeAxisDiffL2Sq u i) * Real.sqrt (4 * S)) := by
        gcongr; exact hcs.trans (by gcongr)
    _ = 4 * Real.sqrt (latticeAxisDiffL2Sq u i) * Real.sqrt S := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

/-- Anisotropic three-dimensional discrete Sobolev inequality ($H^1 \to \ell^6$) on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$\sum_{x \in \mathbb{Z}^3} u(x)^6 \le 64 \, E_0(u) E_1(u) E_2(u)$,
where $E_i(u) = \sum_x (u(x + e_i) - u(x))^2$. -/
theorem tsum_pow_six_le_dirichlet_cube {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    ∑' x : Fin 3 → ℤ, (u x) ^ 6 ≤
      64 * (latticeAxisDiffL2Sq u 0 * latticeAxisDiffL2Sq u 1 * latticeAxisDiffL2Sq u 2) := by
  let f : (Fin 3 → ℤ) → ℝ := fun x ↦ (u x) ^ 4
  let S : ℝ := ∑' x : Fin 3 → ℤ, (u x) ^ 6
  let E0 := latticeAxisDiffL2Sq u 0
  let E1 := latticeAxisDiffL2Sq u 1
  let E2 := latticeAxisDiffL2Sq u 2
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hvan : ∀ (i : Fin 3) (x : Fin 3 → ℤ),
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℤ ↦ f (Function.update x i k)) atBot (𝓝 0) := fun i x ↦ by
    obtain ⟨ht, hb⟩ := tendsto_update_zero_of_summable_sq hu i x
    have h0 : (0 : ℝ) ^ 4 = 0 := by norm_num
    exact ⟨by simpa [f, h0, Function.comp_def] using ((continuous_pow 4).tendsto 0).comp ht,
      by simpa [f, h0, Function.comp_def] using ((continuous_pow 4).tendsto 0).comp hb⟩
  have haxis := fun i : Fin 3 ↦ latticeAxisDiffL1_pow_four_le hu i
  have hgns := tsum_abs_rpow_three_halves_le (fun i x ↦ (hvan i x).1) (fun i x ↦ (hvan i x).2)
    (fun i ↦ (haxis i).1)
  have hpow_eq : ∑' x : Fin 3 → ℤ, |f x| ^ (3 / 2 : ℝ) = S := by
    congr 1; ext x; dsimp [f]
    rw [abs_of_nonneg (by positivity : 0 ≤ (u x) ^ 4),
      show (u x) ^ 4 = ((u x) ^ 2) ^ (2 : ℝ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
      ← Real.rpow_mul (sq_nonneg _),
      show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hpow_eq] at hgns
  have hL_nonneg : 0 ≤ latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 * latticeAxisDiffL1 f 2 :=
    mul_nonneg (mul_nonneg (latticeAxisDiffL1_nonneg f 0) (latticeAxisDiffL1_nonneg f 1))
      (latticeAxisDiffL1_nonneg f 2)
  have hhalf : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsq1 : S ^ 2 ≤ (1 / 8 : ℝ) * (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 *
      latticeAxisDiffL1 f 2) := by
    calc
      S ^ 2 = S * S := sq S
      _ ≤ _ := mul_self_le_mul_self hS_nonneg hgns
      _ = ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 *
          (Real.sqrt (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 *
            latticeAxisDiffL1 f 2)) ^ 2 := by ring
      _ = (1 / 8 : ℝ) * (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 *
            latticeAxisDiffL1 f 2) := by rw [hhalf, Real.sq_sqrt hL_nonneg]
  have hsq2 : S ^ 2 ≤
      8 * (Real.sqrt E0 * Real.sqrt E1 * Real.sqrt E2) * (Real.sqrt S) ^ 3 := by
    have h0 := (haxis 0).2; have h1 := (haxis 1).2; have h2 := (haxis 2).2
    have h0n := latticeAxisDiffL1_nonneg f 0
    have h1n := latticeAxisDiffL1_nonneg f 1
    have h2n := latticeAxisDiffL1_nonneg f 2
    calc
      S ^ 2 ≤ (1 / 8 : ℝ) * (latticeAxisDiffL1 f 0 * latticeAxisDiffL1 f 1 *
          latticeAxisDiffL1 f 2) := hsq1
      _ ≤ (1 / 8 : ℝ) * ((4 * Real.sqrt E0 * Real.sqrt S) *
            (4 * Real.sqrt E1 * Real.sqrt S) * (4 * Real.sqrt E2 * Real.sqrt S)) := by gcongr
      _ = 8 * (Real.sqrt E0 * Real.sqrt E1 * Real.sqrt E2) * (Real.sqrt S) ^ 3 := by ring
  have hpow4 : S ^ 4 ≤ 64 * (E0 * E1 * E2) * S ^ 3 := by
    calc
      S ^ 4 = S ^ 2 * S ^ 2 := by ring
      _ ≤ _ := mul_self_le_mul_self (sq_nonneg S) hsq2
      _ = 64 * ((Real.sqrt E0) ^ 2 * (Real.sqrt E1) ^ 2 * (Real.sqrt E2) ^ 2) *
            ((Real.sqrt S) ^ 2) ^ 3 := by ring
      _ = 64 * (E0 * E1 * E2) * S ^ 3 := by
          rw [Real.sq_sqrt (latticeAxisDiffL2Sq_nonneg u 0),
            Real.sq_sqrt (latticeAxisDiffL2Sq_nonneg u 1),
            Real.sq_sqrt (latticeAxisDiffL2Sq_nonneg u 2), Real.sq_sqrt hS_nonneg]
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · change S ≤ 64 * (E0 * E1 * E2)
    rw [← hS0]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (latticeAxisDiffL2Sq_nonneg u 0)
      (latticeAxisDiffL2Sq_nonneg u 1)) (latticeAxisDiffL2Sq_nonneg u 2))
  · have hmul : S * S ^ 3 ≤ (64 * (E0 * E1 * E2)) * S ^ 3 := by
      simpa [show S * S ^ 3 = S ^ 4 by ring] using hpow4
    exact le_of_mul_le_mul_right hmul (pow_pos hSpos 3)

/-- Isotropic three-dimensional discrete Sobolev inequality on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$\sum_{x \in \mathbb{Z}^3} u(x)^6 \le \frac{64}{27} \bigl(\sum_{i=0}^2 E_i(u)\bigr)^3$. -/
theorem tsum_pow_six_le_dirichlet_cube_isotropic {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    ∑' x : Fin 3 → ℤ, (u x) ^ 6 ≤
      (64 / 27 : ℝ) * (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ 3 := by
  have ham := am_gm_three_cube (latticeAxisDiffL2Sq_nonneg u 0)
    (latticeAxisDiffL2Sq_nonneg u 1) (latticeAxisDiffL2Sq_nonneg u 2)
  have hsum_eq : ∑ i : Fin 3, latticeAxisDiffL2Sq u i =
      latticeAxisDiffL2Sq u 0 + latticeAxisDiffL2Sq u 1 + latticeAxisDiffL2Sq u 2 := by
    rw [Fin.sum_univ_three]
  rw [hsum_eq]
  calc
    ∑' x : Fin 3 → ℤ, (u x) ^ 6
      ≤ 64 * (latticeAxisDiffL2Sq u 0 * latticeAxisDiffL2Sq u 1 * latticeAxisDiffL2Sq u 2) :=
        tsum_pow_six_le_dirichlet_cube hu
    _ ≤ (64 / 27 : ℝ) *
        (latticeAxisDiffL2Sq u 0 + latticeAxisDiffL2Sq u 1 + latticeAxisDiffL2Sq u 2) ^ 3 := by
        linarith

/-- $\ell^6$-norm form of the three-dimensional discrete Sobolev inequality on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$\bigl(\sum_{x \in \mathbb{Z}^3} u(x)^6\bigr)^{1/6}
\le \frac{4}{3} \bigl(\sum_{i=0}^2 E_i(u)\bigr)^{1/2}$. -/
theorem rpow_tsum_pow_six_le_dirichlet_sqrt {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ (1 / 6 : ℝ) ≤
      (4 / 3 : ℝ) * (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ) := by
  let E : ℝ := ∑ i : Fin 3, latticeAxisDiffL2Sq u i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ latticeAxisDiffL2Sq_nonneg u i
  have hS : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 6 := tsum_nonneg fun _ ↦ by positivity
  have hle := Real.rpow_le_rpow hS (tsum_pow_six_le_dirichlet_cube_isotropic hu)
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [Real.mul_rpow (by norm_num) (pow_nonneg hE 3),
    ← Real.rpow_natCast E 3, ← Real.rpow_mul hE] at hle
  have hconst : (64 / 27 : ℝ) ^ (1 / 6 : ℝ) ≤ (4 / 3 : ℝ) := by
    have hpow : (64 / 27 : ℝ) ≤ (4 / 3 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    calc
      (64 / 27 : ℝ) ^ (1 / 6 : ℝ)
        ≤ ((4 / 3 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
      _ = (4 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
  have hexp : (3 : ℕ) * (1 / 6 : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hE _))

end DiscreteSobolevH1

section DiscreteGagliardoNirenberg

private lemma abs_rpow_eq_sq_mul_six_rpow {x p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    |x| ^ p = (x ^ 2) ^ ((6 - p) / 4) * (x ^ 6) ^ ((p - 2) / 4) := by
  have h2 : x ^ 2 = |x| ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have h6 : x ^ 6 = |x| ^ (6 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h2, h6, ← Real.rpow_mul (abs_nonneg x), ← Real.rpow_mul (abs_nonneg x)]
  by_cases hx : |x| = 0
  · rw [hx]
    have hp_pos : (0 : ℝ) < p := by linarith
    rw [Real.zero_rpow hp_pos.ne']
    by_cases h2p : p = 2
    · subst h2p; norm_num
    · have h6p : (6 : ℝ) * ((p - 2) / 4) ≠ 0 := by
        have : (2 : ℝ) < p := lt_of_le_of_ne hp2 (Ne.symm h2p)
        linarith
      rw [Real.zero_rpow h6p, mul_zero]
  · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx))]
    congr 1
    ring

/-- For $u \in \ell^2(\mathbb{Z}^3)$ and $p \in [2, 6]$, $|u|^p$ is summable on $\mathbb{Z}^3$. -/
theorem summable_abs_rpow_of_summable_sq {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    Summable fun x : Fin 3 → ℤ ↦ |u x| ^ p := by
  have hs6 := summable_pow_six_of_summable_sq hu
  let α : ℝ := (6 - p) / 4
  let β : ℝ := (p - 2) / 4
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hαβ : α + β = 1 := by dsimp [α, β]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    ((hu.mul_left α).add (hs6.mul_left β))
  rw [abs_rpow_eq_sq_mul_six_rpow hp2 hp6]
  exact Real.geom_mean_le_arith_mean2_weighted hα hβ (sq_nonneg _) (by positivity) hαβ

/-- $\ell^2$–$\ell^6$ Hölder interpolation on $\mathbb{Z}^3$: for every $u \in \ell^2(\mathbb{Z}^3)$
and $p \in [2, 6]$,
$\sum_x |u(x)|^p \le (\sum_x u(x)^2)^{(6-p)/4} (\sum_x u(x)^6)^{(p-2)/4}$. -/
theorem tsum_abs_rpow_le_interpolation {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) {p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    ∑' x : Fin 3 → ℤ, |u x| ^ p ≤
      (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ ((6 - p) / 4) *
        (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ ((p - 2) / 4) := by
  have hs6 := summable_pow_six_of_summable_sq hu
  have hsp := summable_abs_rpow_of_summable_sq hu hp2 hp6
  let M : ℝ := ∑' x : Fin 3 → ℤ, (u x) ^ 2
  let S : ℝ := ∑' x : Fin 3 → ℤ, (u x) ^ 6
  let α : ℝ := (6 - p) / 4
  let β : ℝ := (p - 2) / 4
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ sq_nonneg _
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hαβ : α + β = 1 := by dsimp [α, β]; ring
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have hu0 : ∀ x, u x = 0 := fun x ↦ by
      have hle : (u x) ^ 2 ≤ M := hu.le_tsum x fun _ _ ↦ sq_nonneg _
      have hsq0 : (u x) ^ 2 = 0 := le_antisymm (hM0 ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hlhs : ∑' x : Fin 3 → ℤ, |u x| ^ p = 0 := by
      have hp_pos : (0 : ℝ) < p := by linarith
      simp [hu0, Real.zero_rpow hp_pos.ne']
    rw [hlhs]
    exact mul_nonneg (Real.rpow_nonneg hM_nonneg _) (Real.rpow_nonneg hS_nonneg _)
  · rcases hS_nonneg.eq_or_lt with hS0 | hSpos
    · have hu0 : ∀ x, u x = 0 := fun x ↦ by
        have hle : (u x) ^ 6 ≤ S := hs6.le_tsum x fun _ _ ↦ by positivity
        have hpow0 : (u x) ^ 6 = 0 := le_antisymm (hS0 ▸ hle) (by positivity)
        exact (pow_eq_zero_iff (by norm_num : (6 : ℕ) ≠ 0)).mp hpow0
      have hlhs : ∑' x : Fin 3 → ℤ, |u x| ^ p = 0 := by
        have hp_pos : (0 : ℝ) < p := by linarith
        simp [hu0, Real.zero_rpow hp_pos.ne']
      rw [hlhs]
      exact mul_nonneg (Real.rpow_nonneg hM_nonneg _) (Real.rpow_nonneg hS_nonneg _)
    · have hdenom_pos : 0 < M ^ α * S ^ β :=
        mul_pos (Real.rpow_pos_of_pos hMpos α) (Real.rpow_pos_of_pos hSpos β)
      have hpt : ∀ x : Fin 3 → ℤ,
          |u x| ^ p / (M ^ α * S ^ β) ≤ α * ((u x) ^ 2 / M) + β * ((u x) ^ 6 / S) := by
        intro x
        rw [abs_rpow_eq_sq_mul_six_rpow hp2 hp6, mul_div_mul_comm,
          ← Real.div_rpow (sq_nonneg _) hM_nonneg α,
          ← Real.div_rpow (by positivity) hS_nonneg β]
        exact Real.geom_mean_le_arith_mean2_weighted hα hβ
          (div_nonneg (sq_nonneg _) hM_nonneg) (div_nonneg (by positivity) hS_nonneg) hαβ
      have hsum_le : ∑' x : Fin 3 → ℤ, |u x| ^ p / (M ^ α * S ^ β) ≤ 1 := by
        calc
          ∑' x : Fin 3 → ℤ, |u x| ^ p / (M ^ α * S ^ β)
            ≤ ∑' x : Fin 3 → ℤ, (α * ((u x) ^ 2 / M) + β * ((u x) ^ 6 / S)) :=
              (hsp.div_const _).tsum_le_tsum hpt
                (((hu.div_const M).mul_left α).add ((hs6.div_const S).mul_left β))
          _ = α * (M / M) + β * (S / S) := by
              rw [((hu.div_const M).mul_left α).tsum_add ((hs6.div_const S).mul_left β),
                tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const]
          _ = 1 := by rw [div_self hMpos.ne', div_self hSpos.ne', mul_one, mul_one, hαβ]
      rw [tsum_div_const, div_le_one hdenom_pos] at hsum_le
      exact hsum_le

/-- Discrete Gagliardo–Nirenberg inequality at exponent $8/3$ on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$\sum_x |u(x)|^{8/3} \le \frac{4}{3} (\sum_x u(x)^2)^{5/6} (\sum_i E_i(u))^{1/2}$. -/
theorem tsum_abs_rpow_eight_thirds_le {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    ∑' x : Fin 3 → ℤ, |u x| ^ (8 / 3 : ℝ) ≤
      (4 / 3 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (5 / 6 : ℝ) *
        (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ) := by
  have hint := tsum_abs_rpow_le_interpolation hu (p := 8 / 3) (by norm_num) (by norm_num)
  norm_num at hint
  have hsob := rpow_tsum_pow_six_le_dirichlet_sqrt hu
  have hM : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  calc
    ∑' x : Fin 3 → ℤ, |u x| ^ (8 / 3 : ℝ)
      ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (5 / 6 : ℝ) *
          (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ (1 / 6 : ℝ) := hint
    _ ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (5 / 6 : ℝ) *
          ((4 / 3 : ℝ) * (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hM _)
    _ = (4 / 3 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (5 / 6 : ℝ) *
          (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ) := by ring

/-- Discrete Gagliardo–Nirenberg inequality at exponent $10/3$ on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$\sum_x |u(x)|^{10/3} \le \frac{16}{9} (\sum_x u(x)^2)^{2/3} \sum_i E_i(u)$. -/
theorem tsum_abs_rpow_ten_thirds_le {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    ∑' x : Fin 3 → ℤ, |u x| ^ (10 / 3 : ℝ) ≤
      (16 / 9 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (2 / 3 : ℝ) *
        (∑ i : Fin 3, latticeAxisDiffL2Sq u i) := by
  have hint := tsum_abs_rpow_le_interpolation hu (p := 10 / 3) (by norm_num) (by norm_num)
  norm_num at hint
  let E : ℝ := ∑ i : Fin 3, latticeAxisDiffL2Sq u i
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ latticeAxisDiffL2Sq_nonneg u i
  have hM : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hS : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 6 := tsum_nonneg fun _ ↦ by positivity
  have hsob3 : (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ (1 / 3 : ℝ) ≤ (16 / 9 : ℝ) * E := by
    have hle := Real.rpow_le_rpow hS (tsum_pow_six_le_dirichlet_cube_isotropic hu)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hE 3),
      ← Real.rpow_natCast E 3, ← Real.rpow_mul hE] at hle
    have hconst : (64 / 27 : ℝ) ^ (1 / 3 : ℝ) = (4 / 3 : ℝ) := by
      rw [show (64 / 27 : ℝ) = (4 / 3 : ℝ) ^ (3 : ℝ) by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hconst, show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by norm_num) hE)
  calc
    ∑' x : Fin 3 → ℤ, |u x| ^ (10 / 3 : ℝ)
      ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (2 / 3 : ℝ) *
          (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ (1 / 3 : ℝ) := hint
    _ ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (2 / 3 : ℝ) * ((16 / 9 : ℝ) * E) :=
        mul_le_mul_of_nonneg_left hsob3 (Real.rpow_nonneg hM _)
    _ = (16 / 9 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (2 / 3 : ℝ) * E := by ring

/-- Discrete Gagliardo–Nirenberg inequality at exponent $12/5$ on $\mathbb{Z}^3$:
for every $u \in \ell^2(\mathbb{Z}^3)$,
$(\sum_x |u(x)|^{12/5})^{5/3} \le \frac{4}{3} (\sum_x u(x)^2)^{3/2} (\sum_i E_i(u))^{1/2}$. -/
theorem rpow_tsum_abs_rpow_twelve_fifths_le {u : (Fin 3 → ℤ) → ℝ}
    (hu : Summable fun x : Fin 3 → ℤ ↦ (u x) ^ 2) :
    (∑' x : Fin 3 → ℤ, |u x| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
      (4 / 3 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (3 / 2 : ℝ) *
        (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ) := by
  have hint := tsum_abs_rpow_le_interpolation hu (p := 12 / 5) (by norm_num) (by norm_num)
  norm_num at hint
  have hM : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
  have hS : 0 ≤ ∑' x : Fin 3 → ℤ, (u x) ^ 6 := tsum_nonneg fun _ ↦ by positivity
  have hlhs : 0 ≤ ∑' x : Fin 3 → ℤ, |u x| ^ (12 / 5 : ℝ) := tsum_nonneg fun _ ↦ by positivity
  have hpow := Real.rpow_le_rpow hlhs hint (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.mul_rpow (Real.rpow_nonneg hM _) (Real.rpow_nonneg hS _),
    ← Real.rpow_mul hM, ← Real.rpow_mul hS] at hpow
  norm_num at hpow
  have hsob := rpow_tsum_pow_six_le_dirichlet_sqrt hu
  calc
    (∑' x : Fin 3 → ℤ, |u x| ^ (12 / 5 : ℝ)) ^ (5 / 3 : ℝ)
      ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (3 / 2 : ℝ) *
          (∑' x : Fin 3 → ℤ, (u x) ^ 6) ^ (1 / 6 : ℝ) := hpow
    _ ≤ (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (3 / 2 : ℝ) *
          ((4 / 3 : ℝ) * (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hM _)
    _ = (4 / 3 : ℝ) * (∑' x : Fin 3 → ℤ, (u x) ^ 2) ^ (3 / 2 : ℝ) *
          (∑ i : Fin 3, latticeAxisDiffL2Sq u i) ^ (1 / 2 : ℝ) := by ring

end DiscreteGagliardoNirenberg

end Combinatorics.Grid
