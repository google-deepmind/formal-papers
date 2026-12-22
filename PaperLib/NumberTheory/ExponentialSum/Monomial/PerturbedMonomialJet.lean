module

public import PaperLib.NumberTheory.ExponentialSum.Monomial.JetExponentPair

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbed Monomial-Difference Finite-Jet Smoothness

This module establishes the uniform finite-jet $s$-monomial phase approximation for denominator-
perturbed reciprocal-power differences in `CircleMethod`:

- **Perturbed monomial-difference finite-jet lemma**
  (`CircleMethod.hasMonomialSmoothScaleUpTo_perturbed_diff`): uniform finite-jet monomial
  smoothness of perturbed reciprocal-power differences via compactness on the rescaled parameter
  cube.

## Main declarations

- `CircleMethod.hasMonomialSmoothScaleUpTo_perturbed_diff`: perturbed monomial-difference
  finite-jet smoothness bound.

## References

* Wei Zhang, *On fractional sums of the divisor functions*, arXiv:2207.00923 (2022) (source
  licensed under CC0 1.0).
-/

public section

namespace CircleMethod

/-! ### Perturbed monomial-difference finite-jet lemma -/

section PerturbedMonomialDiff

private lemma iteratedDeriv_comp_div_const (k : ℕ) (f : ℝ → ℝ) (M x : ℝ) :
    iteratedDeriv k (fun t ↦ f (t / M)) x = M⁻¹ ^ k * iteratedDeriv k f (x / M) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t ↦ f (t / M)) =
      fun t ↦ M⁻¹ ^ k * iteratedDeriv k f (t / M) from funext ih]
    rw [deriv_const_mul_field, show (fun v : ℝ ↦ iteratedDeriv k f (v / M)) =
      fun v : ℝ ↦ iteratedDeriv k f (M⁻¹ * v) by ext v; rw [div_eq_inv_mul]]
    rw [deriv_comp_mul_left, smul_eq_mul, ← mul_assoc, ← _root_.pow_succ, ← div_eq_inv_mul,
      ← iteratedDeriv_succ]

private lemma one_le_prod_range_add {β : ℝ} (hβ : 0 < β) (p : ℕ) :
    1 ≤ ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ)) := by
  induction p with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih (by linarith [Nat.cast_nonneg (α := ℝ) q])

private lemma contDiffOn_partialIterDeriv {k : ℕ} {F : ℝ → ℝ × ℝ → ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) U) :
    ∀ m : ℕ,
      ContDiffOn ℝ m (fun z : ℝ × (ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ F y z.2) z.1) U := by
  induction k with
  | zero =>
    intro m z hz
    have h0 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun z : ℝ × (ℝ × ℝ) ↦ F z.1 z.2) z :=
      (hF.contDiffAt (hU.mem_nhds hz)).of_le (by simp)
    simpa [iteratedDeriv_zero] using h0.contDiffWithinAt
  | succ k ih =>
    intro m z hz
    have hprev : ContDiffAt ℝ (m + 1 : ℕ)
        (fun z : ℝ × (ℝ × ℝ) ↦ iteratedDeriv k (fun y ↦ F y z.2) z.1) z :=
      (ih (m + 1)).contDiffAt (hU.mem_nhds hz)
    have hswap : ContDiffAt ℝ (m + 1 : ℕ)
        (Function.uncurry (fun (z : ℝ × (ℝ × ℝ)) (y : ℝ) ↦
          iteratedDeriv k (fun t ↦ F t z.2) y)) (z, z.1) := by
      have hmap : ContDiff ℝ ⊤ (fun p : (ℝ × (ℝ × ℝ)) × ℝ ↦ (p.2, p.1.2)) :=
        contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
      have hprev_pt : ContDiffAt ℝ (m + 1 : ℕ)
          (fun w : ℝ × (ℝ × ℝ) ↦ iteratedDeriv k (fun t ↦ F t w.2) w.1) (z.1, z.2) := by
        simpa using hprev
      exact hprev_pt.comp (z, z.1) (hmap.contDiffAt.of_le (by simp))
    have hfderiv : ContDiffAt ℝ m
        (fun w : ℝ × (ℝ × ℝ) ↦
          fderiv ℝ (fun y ↦ iteratedDeriv k (fun t ↦ F t w.2) y) w.1) z :=
      ContDiffAt.fderiv_succ hswap (contDiff_fst.contDiffAt (x := z))
    have happly : ContDiffAt ℝ m
        (fun w : ℝ × (ℝ × ℝ) ↦
          (fderiv ℝ (fun y ↦ iteratedDeriv k (fun t ↦ F t w.2) y) w.1) 1) z :=
      hfderiv.clm_apply contDiffAt_const
    have heq : (fun w : ℝ × (ℝ × ℝ) ↦ iteratedDeriv (k + 1) (fun y ↦ F y w.2) w.1) =
        fun w : ℝ × (ℝ × ℝ) ↦
          (fderiv ℝ (fun y ↦ iteratedDeriv k (fun t ↦ F t w.2) y) w.1) 1 := by
      ext w
      rw [iteratedDeriv_succ, fderiv_apply_one_eq_deriv]
    rw [heq]
    exact happly.contDiffWithinAt

private lemma exists_bound_perturbed_rem_iteratedDeriv {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (P : ℕ) :
    ∃ B_rem : ℝ, 0 ≤ B_rem ∧
      ∀ p : ℕ, p < P → ∀ y ∈ Set.Icc (1 : ℝ) 2, ∀ v ∈ Set.Icc (1 : ℝ) 2,
        ∀ η ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          |iteratedDeriv (p + 1)
              (fun t : ℝ ↦ 1 / ((t ^ β * v ^ γ) * (t ^ β * v ^ γ + η))) y| ≤ B_rem := by
  set F : ℝ → ℝ × ℝ → ℝ :=
    fun y q ↦ 1 / ((y ^ β * q.1 ^ γ) * (y ^ β * q.1 ^ γ + q.2))
  set U : Set (ℝ × (ℝ × ℝ)) :=
    {z : ℝ × (ℝ × ℝ) | 0 < z.1 ∧ 0 < z.2.1 ∧ z.1 ^ β * z.2.1 ^ γ + z.2.2 ≠ 0}
  set K : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc (1 : ℝ) 2 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hU_open : IsOpen U := by
    have hopen1 : IsOpen ({z : ℝ × (ℝ × ℝ) | 0 < z.1} ∩ {z : ℝ × (ℝ × ℝ) | 0 < z.2.1}) :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
    have hcont_den : ContinuousOn (fun z : ℝ × (ℝ × ℝ) ↦ z.1 ^ β * z.2.1 ^ γ + z.2.2)
        ({z : ℝ × (ℝ × ℝ) | 0 < z.1} ∩ {z : ℝ × (ℝ × ℝ) | 0 < z.2.1}) := by
      intro z hz
      have h1 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) ↦ w.1 ^ β) z :=
        (Real.continuousAt_rpow_const z.1 β (Or.inl hz.1.ne')).comp continuous_fst.continuousAt
      have h2 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1 ^ γ) z :=
        ContinuousAt.comp (g := fun t : ℝ ↦ t ^ γ) (f := fun w : ℝ × (ℝ × ℝ) ↦ w.2.1)
          (Real.continuousAt_rpow_const z.2.1 γ (Or.inl hz.2.ne'))
          (continuous_fst.comp continuous_snd).continuousAt
      exact ((h1.mul h2).add (continuous_snd.comp continuous_snd).continuousAt).continuousWithinAt
    have hpre := hcont_den.isOpen_inter_preimage hopen1 (isOpen_ne (x := (0 : ℝ)))
    convert hpre using 1
    ext z; simp [U, and_assoc]
  have hKU : K ⊆ U := by
    intro ⟨y, v, η⟩ ⟨hy, hv, hη⟩
    have hy_ge : 1 ≤ y ^ β := Real.one_le_rpow hy.1 hβ.le
    have hv_ge : 1 ≤ v ^ γ := Real.one_le_rpow hv.1 hγ.le
    have hprod_ge : 1 ≤ y ^ β * v ^ γ := one_le_mul_of_one_le_of_one_le hy_ge hv_ge
    refine ⟨by linarith [hy.1], by linarith [hv.1], by linarith [hη.1]⟩
  have hF_smooth : ContDiffOn ℝ ⊤ (Function.uncurry F) U := by
    intro z hz
    rcases hz with ⟨hz1, hz2, hz3⟩
    have h1 : ContDiffAt ℝ ⊤ (fun w : ℝ × (ℝ × ℝ) ↦ w.1 ^ β) z :=
      (Real.contDiffAt_rpow_const_of_ne hz1.ne').comp z contDiffAt_fst
    have h2 : ContDiffAt ℝ ⊤ (fun w : ℝ × (ℝ × ℝ) ↦ w.2.1 ^ γ) z :=
      ContDiffAt.comp z (Real.contDiffAt_rpow_const_of_ne hz2.ne')
        (contDiffAt_fst.comp z contDiffAt_snd)
    have h3 : ContDiffAt ℝ ⊤ (fun w : ℝ × (ℝ × ℝ) ↦ w.2.2) z :=
      (contDiffAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp z contDiffAt_snd
    have hden_ne : (z.1 ^ β * z.2.1 ^ γ) * (z.1 ^ β * z.2.1 ^ γ + z.2.2) ≠ 0 :=
      mul_ne_zero (mul_pos (Real.rpow_pos_of_pos hz1 β) (Real.rpow_pos_of_pos hz2 γ)).ne' hz3
    have hquot : ContDiffAt ℝ ⊤ (Function.uncurry F) z :=
      (contDiffAt_const (c := (1 : ℝ))).div ((h1.mul h2).mul ((h1.mul h2).add h3)) hden_ne
    exact hquot.contDiffWithinAt
  have hcont_p : ∀ p : ℕ, ContinuousOn
      (fun z : ℝ × (ℝ × ℝ) ↦ |iteratedDeriv (p + 1) (fun y ↦ F y z.2) z.1|) K := by
    intro p
    have hcd0 : ContDiffOn ℝ 0
        (fun z : ℝ × (ℝ × ℝ) ↦ iteratedDeriv (p + 1) (fun y ↦ F y z.2) z.1) U :=
      contDiffOn_partialIterDeriv hU_open hF_smooth 0
    exact hcd0.continuousOn.abs.mono hKU
  have hbdd : ∀ p : ℕ, ∃ B_p : ℝ, 0 ≤ B_p ∧
      ∀ z ∈ K, |iteratedDeriv (p + 1) (fun y ↦ F y z.2) z.1| ≤ B_p := by
    intro p
    have hsup := hK_comp.bddAbove_image (hcont_p p)
    refine ⟨max 0 (sSup ((fun z : ℝ × (ℝ × ℝ) ↦
      |iteratedDeriv (p + 1) (fun y ↦ F y z.2) z.1|) '' K)), le_max_left _ _, fun z hz ↦ ?_⟩
    exact (le_csSup hsup (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)
  choose Bp hBp_nn hBp_le using hbdd
  refine ⟨∑ p ∈ Finset.range P, Bp p, Finset.sum_nonneg fun p _ ↦ hBp_nn p,
    fun p hp y hy v hv η hη ↦ ?_⟩
  have hmem : (y, v, η) ∈ K := ⟨hy, hv, hη⟩
  have hle_Bp : |iteratedDeriv (p + 1) (fun t ↦ F t (v, η)) y| ≤ Bp p := hBp_le p (y, v, η) hmem
  exact hle_Bp.trans (Finset.single_le_sum (fun i _ ↦ hBp_nn i) (Finset.mem_range.mpr hp))

/-- **Perturbed monomial-difference finite-jet lemma**: for fixed $\beta > 0$, $\gamma > 0$,
$u_{\max} > 0$, jet order $P \in \mathbb{N}$, and target relative tolerance $\varepsilon_0 > 0$,
there exists a uniform threshold $K_0 > 0$ such that for all $X > 0$, $M \ge 1$, $N \ge 1$,
$0 \le h \le M$, $\delta \in \mathbb{R}$ with $|\delta| \le \frac{1}{2} M^\beta N^\gamma$, and
$u_1, u_2 \in [0, u_{\max}]$, $v_1, v_2 \in [1, 2]$, whenever
$\Delta := u_1 v_1^{-\gamma} - u_2 v_2^{-\gamma}$ satisfies
$K_0 |\delta| / (M^\beta N^\gamma) \le |\Delta|$ and $\Delta \ne 0$, the perturbed reciprocal
difference phase
$$x \mapsto X \left(\frac{u_1}{(x / M)^\beta v_1^\gamma + \delta / (M^\beta N^\gamma)} -
\frac{u_2}{(x / M)^\beta v_2^\gamma + \delta / (M^\beta N^\gamma)}\right)$$
satisfies `CircleMethod.HasMonomialSmoothScaleUpTo` of order $P$ on $[M, M + h]$ with monomial
exponent $s = \beta + 1$, derivative scale $A = \beta X |\Delta| / M$, and relative tolerance
$\varepsilon_0$. -/
theorem hasMonomialSmoothScaleUpTo_perturbed_diff
    {β γ u_max : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu_max : 0 < u_max)
    (P : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {X M N h δ u₁ u₂ v₁ v₂ : ℝ},
        0 < X → 1 ≤ M → 1 ≤ N → 0 ≤ h → h ≤ M →
        |δ| ≤ (1 / 2 : ℝ) * M ^ β * N ^ γ →
        0 ≤ u₁ → u₁ ≤ u_max → 0 ≤ u₂ → u₂ ≤ u_max →
        1 ≤ v₁ → v₁ ≤ 2 → 1 ≤ v₂ → v₂ ≤ 2 →
        let Δ := u₁ * v₁ ^ (-γ) - u₂ * v₂ ^ (-γ)
        K₀ * |δ| / (M ^ β * N ^ γ) ≤ |Δ| → Δ ≠ 0 →
        HasMonomialSmoothScaleUpTo P
          (fun x ↦ X * (u₁ / ((x / M) ^ β * v₁ ^ γ + δ / (M ^ β * N ^ γ)) -
            u₂ / ((x / M) ^ β * v₂ ^ γ + δ / (M ^ β * N ^ γ))))
          M h (β + 1) (β * X * |Δ| / M) ε₀ := by
  obtain ⟨B_rem, hB_rem_nn, hB_rem_bd⟩ := exists_bound_perturbed_rem_iteratedDeriv hβ hγ P
  set c_lo : ℝ := β * (2 : ℝ) ^ (-(β + 1 + (P : ℝ)))
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  set K₀ : ℝ := 2 * u_max * B_rem / (ε₀ * c_lo) + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro X M N h δ u₁ u₂ v₁ v₂ hX hM hN hh0 hhM hδ hu1_0 hu1_u hu2_0 hu2_u hv1_1 hv1_2 hv2_1 hv2_2
    Δ hΔ_gap hΔ_ne
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hMN_pos : 0 < M ^ β * N ^ γ :=
    mul_pos (Real.rpow_pos_of_pos hM_pos β) (Real.rpow_pos_of_pos hN_pos γ)
  set η : ℝ := δ / (M ^ β * N ^ γ)
  have hη_bd : |η| ≤ 1 / 2 := by
    dsimp [η]
    rw [abs_div, abs_of_pos hMN_pos, div_le_iff₀ hMN_pos]
    linarith [show (1 / 2 : ℝ) * (M ^ β * N ^ γ) = (1 / 2 : ℝ) * M ^ β * N ^ γ by ring]
  have hη_mem : η ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hη_bd
  set g_rescaled : ℝ → ℝ := fun y ↦
    X * (u₁ / (y ^ β * v₁ ^ γ + η) - u₂ / (y ^ β * v₂ ^ γ + η))
  set g_main : ℝ → ℝ := fun y ↦ X * Δ * y ^ (-β)
  set g_rem1 : ℝ → ℝ := fun y ↦ 1 / ((y ^ β * v₁ ^ γ) * (y ^ β * v₁ ^ γ + η))
  set g_rem2 : ℝ → ℝ := fun y ↦ 1 / ((y ^ β * v₂ ^ γ) * (y ^ β * v₂ ^ γ + η))
  have hcd_orig : ContDiffOn ℝ ⊤ (fun x ↦ g_rescaled (x / M)) (Set.Icc M (M + h)) := by
    intro x hx
    have hy_mem : x / M ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hM_pos).mpr hx.1, (div_le_iff₀ hM_pos).mpr (by linarith [hx.2, hhM])⟩
    have hy_pos : 0 < x / M := div_pos (lt_of_lt_of_le hM_pos hx.1) hM_pos
    have hy_ge : 1 ≤ (x / M) ^ β := Real.one_le_rpow hy_mem.1 hβ.le
    have hv1_ge : 1 ≤ v₁ ^ γ := Real.one_le_rpow hv1_1 hγ.le
    have hv2_ge : 1 ≤ v₂ ^ γ := Real.one_le_rpow hv2_1 hγ.le
    have hden1_pos : 0 < (x / M) ^ β * v₁ ^ γ + η := by
      have : 1 ≤ (x / M) ^ β * v₁ ^ γ := one_le_mul_of_one_le_of_one_le hy_ge hv1_ge
      linarith [hη_mem.1]
    have hden2_pos : 0 < (x / M) ^ β * v₂ ^ γ + η := by
      have : 1 ≤ (x / M) ^ β * v₂ ^ γ := one_le_mul_of_one_le_of_one_le hy_ge hv2_ge
      linarith [hη_mem.1]
    have hyβ : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ β) (x / M) :=
      Real.contDiffAt_rpow_const_of_ne hy_pos.ne'
    have hd1 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ β * v₁ ^ γ + η) (x / M) :=
      (hyβ.mul contDiffAt_const).add contDiffAt_const
    have hd2 : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ β * v₂ ^ γ + η) (x / M) :=
      (hyβ.mul contDiffAt_const).add contDiffAt_const
    have hg_at : ContDiffAt ℝ ⊤ g_rescaled (x / M) := contDiffAt_const.mul
      ((contDiffAt_const.div hd1 hden1_pos.ne').sub (contDiffAt_const.div hd2 hden2_pos.ne'))
    exact (hg_at.comp x (contDiffAt_id.div_const M)).contDiffWithinAt
  have hmain_scale := hasMonomialSmoothScale_const_mul_rpow_neg
    (c := X * Δ) (β := β) (B := 1) (h := 1) (ε := 0)
    hβ (mul_ne_zero hX.ne' hΔ_ne) one_pos le_rfl
  rcases hasMonomialSmoothScale_iff.mp hmain_scale with ⟨_, _, σ, hσ, hmain_bd⟩
  have hrescaled_split_nhds : ∀ y ∈ Set.Icc (1 : ℝ) 2,
      (∀ᶠ t in nhds y,
        g_rescaled t = g_main t - (X * η * u₁ * g_rem1 t - X * η * u₂ * g_rem2 t)) ∧
      ContDiffAt ℝ ⊤ g_main y ∧ ContDiffAt ℝ ⊤ g_rem1 y ∧ ContDiffAt ℝ ⊤ g_rem2 y := by
    intro y hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have hy_ge : 1 ≤ y ^ β := Real.one_le_rpow hy.1 hβ.le
    have hv1_ge : 1 ≤ v₁ ^ γ := Real.one_le_rpow hv1_1 hγ.le
    have hv2_ge : 1 ≤ v₂ ^ γ := Real.one_le_rpow hv2_1 hγ.le
    have hw1_pos : 0 < y ^ β * v₁ ^ γ :=
      mul_pos (Real.rpow_pos_of_pos hy_pos β) (Real.rpow_pos_of_pos (by linarith) γ)
    have hw2_pos : 0 < y ^ β * v₂ ^ γ :=
      mul_pos (Real.rpow_pos_of_pos hy_pos β) (Real.rpow_pos_of_pos (by linarith) γ)
    have hden1_pos : 0 < y ^ β * v₁ ^ γ + η := by
      have : 1 ≤ y ^ β * v₁ ^ γ := one_le_mul_of_one_le_of_one_le hy_ge hv1_ge
      linarith [hη_mem.1]
    have hden2_pos : 0 < y ^ β * v₂ ^ γ + η := by
      have : 1 ≤ y ^ β * v₂ ^ γ := one_le_mul_of_one_le_of_one_le hy_ge hv2_ge
      linarith [hη_mem.1]
    have hcont_t : ContinuousAt (fun t : ℝ ↦ t ^ β) y :=
      Real.continuousAt_rpow_const y β (Or.inl hy_pos.ne')
    have hnear_pos : ∀ᶠ t in nhds y, 0 < t := isOpen_Ioi.mem_nhds hy_pos
    have hnear_d1 : ∀ᶠ t in nhds y, 0 < t ^ β * v₁ ^ γ + η :=
      ((hcont_t.mul continuousAt_const).add continuousAt_const).eventually
        (isOpen_Ioi.mem_nhds hden1_pos)
    have hnear_d2 : ∀ᶠ t in nhds y, 0 < t ^ β * v₂ ^ γ + η :=
      ((hcont_t.mul continuousAt_const).add continuousAt_const).eventually
        (isOpen_Ioi.mem_nhds hden2_pos)
    have hev : ∀ᶠ t in nhds y,
        g_rescaled t = g_main t - (X * η * u₁ * g_rem1 t - X * η * u₂ * g_rem2 t) := by
      filter_upwards [hnear_pos, hnear_d1, hnear_d2] with t ht_pos ht_d1 ht_d2
      have htv1_pos : 0 < t ^ β * v₁ ^ γ :=
        mul_pos (Real.rpow_pos_of_pos ht_pos β) (Real.rpow_pos_of_pos (by linarith) γ)
      have htv2_pos : 0 < t ^ β * v₂ ^ γ :=
        mul_pos (Real.rpow_pos_of_pos ht_pos β) (Real.rpow_pos_of_pos (by linarith) γ)
      have hv1_ne : v₁ ≠ 0 := by linarith
      have hv2_ne : v₂ ≠ 0 := by linarith
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have h1 : 1 / (t ^ β * v₁ ^ γ + η) =
          1 / (t ^ β * v₁ ^ γ) - η / ((t ^ β * v₁ ^ γ) * (t ^ β * v₁ ^ γ + η)) := by
        field_simp [htv1_pos.ne', ht_d1.ne']; ring
      have h2 : 1 / (t ^ β * v₂ ^ γ + η) =
          1 / (t ^ β * v₂ ^ γ) - η / ((t ^ β * v₂ ^ γ) * (t ^ β * v₂ ^ γ + η)) := by
        field_simp [htv2_pos.ne', ht_d2.ne']; ring
      have hpow_t : t ^ (-β) = (t ^ β)⁻¹ := Real.rpow_neg ht_pos.le β
      have hpow_v1 : v₁ ^ (-γ) = (v₁ ^ γ)⁻¹ := Real.rpow_neg (by linarith) γ
      have hpow_v2 : v₂ ^ (-γ) = (v₂ ^ γ)⁻¹ := Real.rpow_neg (by linarith) γ
      dsimp [g_rescaled, g_main, g_rem1, g_rem2, Δ]
      rw [hpow_t, hpow_v1, hpow_v2]
      field_simp [ht_ne, (Real.rpow_pos_of_pos ht_pos β).ne',
        (Real.rpow_pos_of_pos (by linarith : 0 < v₁) γ).ne',
        (Real.rpow_pos_of_pos (by linarith : 0 < v₂) γ).ne', ht_d1.ne', ht_d2.ne']
      ring
    have hyβ : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ t ^ β) y := Real.contDiffAt_rpow_const_of_ne hy_pos.ne'
    have hcd_main : ContDiffAt ℝ ⊤ g_main y :=
      contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hy_pos.ne')
    have hcd_rem1 : ContDiffAt ℝ ⊤ g_rem1 y := contDiffAt_const.div
      ((hyβ.mul contDiffAt_const).mul ((hyβ.mul contDiffAt_const).add contDiffAt_const))
      (mul_pos hw1_pos hden1_pos).ne'
    have hcd_rem2 : ContDiffAt ℝ ⊤ g_rem2 y := contDiffAt_const.div
      ((hyβ.mul contDiffAt_const).mul ((hyβ.mul contDiffAt_const).add contDiffAt_const))
      (mul_pos hw2_pos hden2_pos).ne'
    exact ⟨hev, hcd_main, hcd_rem1, hcd_rem2⟩
  refine hasMonomialSmoothScaleUpTo_iff.mpr ⟨by linarith, hcd_orig, σ, hσ, fun p hp x hx ↦ ?_⟩
  set y : ℝ := x / M
  have hy_mem : y ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨(one_le_div hM_pos).mpr hx.1, (div_le_iff₀ hM_pos).mpr (by linarith [hx.2, hhM])⟩
  obtain ⟨hev, hcd_main, hcd_rem1, hcd_rem2⟩ := hrescaled_split_nhds y hy_mem
  have hev_deriv : iteratedDeriv (p + 1) g_rescaled y =
      iteratedDeriv (p + 1) g_main y -
        (X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y -
          X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y) := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq (p + 1) hev]
    have hcd_sub1 : ContDiffAt ℝ ⊤ (fun t ↦ X * η * u₁ * g_rem1 t) y :=
      contDiffAt_const.mul hcd_rem1
    have hcd_sub2 : ContDiffAt ℝ ⊤ (fun t ↦ X * η * u₂ * g_rem2 t) y :=
      contDiffAt_const.mul hcd_rem2
    rw [iteratedDeriv_fun_sub (hcd_main.of_le (by simp)) ((hcd_sub1.sub hcd_sub2).of_le (by simp)),
      iteratedDeriv_fun_sub (hcd_sub1.of_le (by simp)) (hcd_sub2.of_le (by simp)),
      iteratedDeriv_const_mul_field (X * η * u₁) g_rem1,
      iteratedDeriv_const_mul_field (X * η * u₂) g_rem2]
  have horig_deriv : iteratedDeriv (p + 1) (fun t ↦ g_rescaled (t / M)) x =
      M⁻¹ ^ (p + 1) * iteratedDeriv (p + 1) g_rescaled y :=
    iteratedDeriv_comp_div_const (p + 1) g_rescaled M x
  have hmain_eq := hmain_bd p y (by simpa [one_add_one_eq_two] using hy_mem)
  simp only [zero_mul] at hmain_eq
  have hmain_val : iteratedDeriv (p + 1) g_main y =
      σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
        (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ))) := by
    have hsub0 : |iteratedDeriv (p + 1) g_main y -
        σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
          (|X * Δ| * β) * y ^ (-(β + 1 + (p : ℝ)))| = 0 := by
      simpa [g_main, Real.one_rpow, mul_assoc] using le_antisymm hmain_eq (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp hsub0)
    rw [heq, abs_mul, abs_of_pos hX]
    ring
  have hscale_rel : M⁻¹ ^ (p + 1) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ))) =
      (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by
    have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx.1
    have hy_rpow : y ^ (-(β + 1 + (p : ℝ))) =
        x ^ (-(β + 1 + (p : ℝ))) * M ^ (β + 1 + (p : ℝ)) := by
      dsimp [y]
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hM_pos.le),
        Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, neg_neg]
    have hM_rpow : M⁻¹ ^ (p + 1) * M ^ (β + 1 + (p : ℝ)) = M ^ β := by
      rw [inv_pow, inv_mul_eq_div, ← Real.rpow_natCast M (p + 1), ← Real.rpow_sub hM_pos]
      congr 1; push_cast; ring
    have hM_beta1 : M ^ (β + 1) / M = M ^ β := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]
      congr 1; ring
    calc M⁻¹ ^ (p + 1) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ)))
        = (β * X * |Δ|) * (M⁻¹ ^ (p + 1) * M ^ (β + 1 + (p : ℝ))) *
            x ^ (-(β + 1 + (p : ℝ))) := by rw [hy_rpow]; ring
      _ = (β * X * |Δ|) * M ^ β * x ^ (-(β + 1 + (p : ℝ))) := by rw [hM_rpow]
      _ = (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by
          rw [show β * X * |Δ| / M * M ^ (β + 1) = (β * X * |Δ|) * (M ^ (β + 1) / M) by ring,
            hM_beta1]
  have hdiff_eq :
      iteratedDeriv (p + 1) (fun t ↦ g_rescaled (t / M)) x -
        σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
          (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) =
      - M⁻¹ ^ (p + 1) * (X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y -
        X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y) := by
    rw [horig_deriv, hev_deriv, hmain_val, mul_sub]
    have hterm_eq : M⁻¹ ^ (p + 1) * (σ * (-1 : ℝ) ^ p *
          (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ)))) =
        σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
          (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by
      calc M⁻¹ ^ (p + 1) * (σ * (-1 : ℝ) ^ p *
            (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ))))
          = σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
              (M⁻¹ ^ (p + 1) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ)))) := by ring
        _ = σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
              (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by
            rw [hscale_rel]; ring
    rw [hterm_eq]; ring
  have hrem1_bd := hB_rem_bd p hp y hy_mem v₁ ⟨hv1_1, hv1_2⟩ η hη_mem
  have hrem2_bd := hB_rem_bd p hp y hy_mem v₂ ⟨hv2_1, hv2_2⟩ η hη_mem
  have hrem_abs : |X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y -
        X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y| ≤
      2 * X * |η| * u_max * B_rem := by
    calc |X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y -
          X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y|
        ≤ |X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y| +
            |X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y| := abs_sub _ _
      _ = X * |η| * u₁ * |iteratedDeriv (p + 1) g_rem1 y| +
            X * |η| * u₂ * |iteratedDeriv (p + 1) g_rem2 y| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hX,
            abs_of_nonneg hu1_0, abs_of_nonneg hu2_0]
      _ ≤ X * |η| * u_max * B_rem + X * |η| * u_max * B_rem := by gcongr
      _ = 2 * X * |η| * u_max * B_rem := by ring
  have hprod_ge1 : 1 ≤ ∏ i ∈ Finset.range p, (β + 1 + (i : ℝ)) :=
    one_le_prod_range_add hβ p
  have hy_pow_ge : (2 : ℝ) ^ (-(β + 1 + (p : ℝ))) ≤ y ^ (-(β + 1 + (p : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [hy_mem.1]) hy_mem.2
      (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hc_lo_le : c_lo ≤ β * (2 : ℝ) ^ (-(β + 1 + (p : ℝ))) := by
    dsimp [c_lo]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [show (p : ℝ) ≤ (P : ℝ) by exact_mod_cast hp.le])) hβ.le
  have h_eps_prod :
      2 * u_max * B_rem * |η| ≤ ε₀ * (β * |Δ| * y ^ (-(β + 1 + (p : ℝ)))) := by
    have hη_le_delta : K₀ * |η| ≤ |Δ| := by
      dsimp [η]
      rwa [abs_div, abs_of_pos hMN_pos, ← mul_div_assoc]
    have hK0_eq : 2 * u_max * B_rem ≤ ε₀ * c_lo * K₀ := by
      dsimp [K₀]
      have : 0 ≤ ε₀ * c_lo := mul_pos hε₀ hc_lo_pos |>.le
      have hdiv : 2 * u_max * B_rem / (ε₀ * c_lo) * (ε₀ * c_lo) = 2 * u_max * B_rem :=
        div_mul_cancel₀ _ (mul_pos hε₀ hc_lo_pos).ne'
      nlinarith
    calc 2 * u_max * B_rem * |η|
        ≤ (ε₀ * c_lo * K₀) * |η| := mul_le_mul_of_nonneg_right hK0_eq (abs_nonneg η)
      _ = ε₀ * (c_lo * (K₀ * |η|)) := by ring
      _ ≤ ε₀ * (c_lo * |Δ|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le_delta hc_lo_pos.le) hε₀.le
      _ ≤ ε₀ * (β * (2 : ℝ) ^ (-(β + 1 + (p : ℝ))) * |Δ|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_lo_le (abs_nonneg Δ)) hε₀.le
      _ ≤ ε₀ * (β * y ^ (-(β + 1 + (p : ℝ))) * |Δ|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_pow_ge hβ.le) (abs_nonneg Δ))
            hε₀.le
      _ = ε₀ * (β * |Δ| * y ^ (-(β + 1 + (p : ℝ)))) := by ring
  calc |iteratedDeriv (p + 1) (fun t ↦ g_rescaled (t / M)) x -
          σ * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
            (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ)))|
      = M⁻¹ ^ (p + 1) * |X * η * u₁ * iteratedDeriv (p + 1) g_rem1 y -
          X * η * u₂ * iteratedDeriv (p + 1) g_rem2 y| := by
        rw [hdiff_eq, neg_mul, abs_neg, abs_mul,
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hM_pos.le) _)]
    _ ≤ M⁻¹ ^ (p + 1) * (2 * X * |η| * u_max * B_rem) :=
        mul_le_mul_of_nonneg_left hrem_abs (pow_nonneg (inv_nonneg.mpr hM_pos.le) _)
    _ = M⁻¹ ^ (p + 1) * X * (2 * u_max * B_rem * |η|) := by ring
    _ ≤ M⁻¹ ^ (p + 1) * X * (ε₀ * (β * |Δ| * y ^ (-(β + 1 + (p : ℝ))))) :=
        mul_le_mul_of_nonneg_left h_eps_prod
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr hM_pos.le) _) hX.le)
    _ = ε₀ * (M⁻¹ ^ (p + 1) * (β * X * |Δ|) * y ^ (-(β + 1 + (p : ℝ)))) := by ring
    _ = ε₀ * ((β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ)))) := by
        rw [hscale_rel]
    _ ≤ ε₀ * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
          (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by
        have hpos_rhs : 0 ≤ ε₀ * ((β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ)))) :=
          mul_nonneg hε₀.le (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hβ.le hX.le)
            (abs_nonneg Δ)) hM_pos.le) (Real.rpow_nonneg hM_pos.le _))
            (Real.rpow_nonneg (lt_of_lt_of_le hM_pos hx.1).le _))
        calc ε₀ * ((β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))))
            ≤ (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
                (ε₀ * ((β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))))) :=
              le_mul_of_one_le_left hpos_rhs hprod_ge1
          _ = ε₀ * (∏ i ∈ Finset.range p, (β + 1 + (i : ℝ))) *
                (β * X * |Δ| / M * M ^ (β + 1)) * x ^ (-(β + 1 + (p : ℝ))) := by ring

end PerturbedMonomialDiff


end CircleMethod
