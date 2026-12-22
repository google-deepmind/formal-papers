module

public import PaperLib.Analysis.IntegralEquation.ImpulsiveFractional.Calculus
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Impulsive Fractional Gronwall Bounds and Global Volterra Well-Posedness

Develops the Wang–Fečkan–Zhou impulsive weakly singular fractional Gronwall inequalities, global
Banach-valued impulsive fractional Volterra existence and uniqueness without Lipschitz smallness
conditions, and concrete impulse-grid and exponential sharpness witnesses:

1. **Impulsive weakly singular fractional Gronwall inequalities**
   (`MeasureTheory.impulsive_fractional_gronwall`,
   `MeasureTheory.impulsive_fractional_gronwall_norm`,
   `MeasureTheory.impulsive_fractional_gronwall_uniform`): piecewise Mittag–Leffler bounds across
   all partition subintervals $J_j$ and global uniform a priori bounds on $[0, T]$.
2. **Global Banach-valued impulsive fractional Volterra existence and uniqueness**
   (`MeasureTheory.existsUnique_impulsive_fractional_volterra`): for any Banach space $E$, any
   impulse grid `g : ImpulseGrid m`, $0 < p < \kappa < 1$, $L^{1/p}$-dominated Carathéodory
   nonlinearity $F : \mathbb{R} \times E \to E$ globally Lipschitz in state with arbitrary constant
   $L \ge 0$, and arbitrary impulse maps $\Theta_i : E \to E$, there exists a unique solution
   $z \in \mathcal{IC}([0, T]; E)$ to
   $z(t) = z_0 + \sum_{\tau_{i+1} < t} \Theta_i(z(\tau_{i+1})) + (I_{0^+}^\kappa F(\cdot, z))(t)$
   on $[0, T]$.
3. **Concrete impulse-grid, step-jump, and exponential witnesses**
   (`MeasureTheory.halfImpulseGrid`, `MeasureTheory.halfStepImpulsiveCont`,
   `MeasureTheory.halfStepImpulsiveCont_witness`, `MeasureTheory.impulsive_gronwall_exp_witness`).

## Main declarations

- `MeasureTheory.impulsive_fractional_gronwall`,
  `MeasureTheory.impulsive_fractional_gronwall_norm`,
  `MeasureTheory.impulsive_fractional_gronwall_uniform`.
- `MeasureTheory.existsUnique_impulsive_fractional_volterra`.
- `MeasureTheory.halfImpulseGrid`, `MeasureTheory.halfStepImpulsiveCont`,
  `MeasureTheory.halfStepImpulsiveCont_witness`, `MeasureTheory.impulsive_gronwall_exp_witness`.

## References

* Yun-hua Weng, Tao Chen, Nan-jing Huang, Donal O'Regan, *A new class of fractional impulsive
  differential hemivariational inequalities with an application*, arXiv:2011.07789 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Impulsive Weakly Singular Fractional Gronwall Inequality -/

section ImpulsiveGronwall

/-- **Impulsive weakly singular fractional Gronwall inequality** (Wang–Fečkan–Zhou):
if $v \ge 0$ is interval-integrable on $[0, T]$ and satisfies
$v(t) \le k_1 + k_2 \int_0^t (t - s)^{\kappa - 1} v(s)\,\mathrm{d}s +
\sum_{\tau_{i+1} < t} d_i v(\tau_{i+1})$ for all $t \in [0, T]$ with $0 \le d_i \le D^\star$,
then for every piece index $j \in \mathrm{Fin}\,(m+1)$ and every $t \in J_j$,
$v(t) \le k_1 \bigl(1 + D^\star E_\kappa(k_2 \Gamma(\kappa) t^\kappa)\bigr)^j
E_\kappa(k_2 \Gamma(\kappa) t^\kappa)$. -/
theorem impulsive_fractional_gronwall {m : ℕ} {g : ImpulseGrid m}
    {κ k₁ k₂ Dstar : ℝ} {d : Fin m → ℝ} {v : ℝ → ℝ}
    (hκ : 0 < κ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hd_nn : ∀ j : Fin m, 0 ≤ d j) (hDstar : 0 ≤ Dstar) (hd_le : ∀ j : Fin m, d j ≤ Dstar)
    (hv_nn : ∀ t ∈ Icc 0 g.T, 0 ≤ v t)
    (hv_int : IntervalIntegrable v volume 0 g.T)
    (hstep : ∀ t ∈ Icc 0 g.T,
      v t ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * v s) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * v (g.node i)) :
    ∀ j : Fin (m + 1), ∀ t ∈ g.subinterval j,
      v t ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)) ^ j.val *
        Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) := by
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  let E : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)
  have hE_pos : ∀ t ≥ 0, 0 < E t := fun t ht ↦ Real.mittagLefflerOne_pos hκ (by positivity)
  have hE_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → E x ≤ E y := fun {x y} hx hxy ↦
    mittagLeffler_mono_of_nonneg hκ zero_lt_one (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hκ.le) (by positivity))
  suffices hmain : ∀ n : ℕ, ∀ (hn : n < m + 1), ∀ t ∈ g.subinterval ⟨n, hn⟩,
      v t ≤ k₁ * (1 + Dstar * E t) ^ n * E t by
    intro j t ht; exact hmain j.val j.isLt t ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t ht
    cases n with
    | zero =>
      have hzero : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
      rw [hzero] at ht
      have ht_Icc := g.subinterval_subset_Icc 0 ht
      have hempty : ∀ r ∈ Icc 0 t, Finset.univ.filter (fun i : Fin m ↦ g.node i < r) = ∅ := by
        intro r hr; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        have h1 : g.τ 1 ≤ g.node i := by
          rw [ImpulseGrid.node_def]
          exact g.strictMono.monotone (by simp [Fin.le_iff_val_le_val])
        rw [g.subinterval_zero] at ht
        exact hr.2.trans (ht.2.trans h1)
      rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht_pos
      · have h0 := hstep 0 ⟨le_rfl, g.pos_T.le⟩
        simp only [hempty 0 ⟨le_rfl, le_rfl⟩, Finset.sum_empty, intervalIntegral.integral_same,
          mul_zero, add_zero] at h0
        have hE0 : E 0 = 1 := by simp [E, Real.zero_rpow hκ.ne']
        simpa [hE0] using h0
      · have hgron := fractional_gronwall_rpow_mittagLeffler (β := κ) (γ := 1) (b := t)
          (c := k₁) (w := k₂) (u := v) (g := fun _ ↦ k₂)
          hκ zero_lt_one hk₁
          (fun s hs ↦ hv_nn s ⟨hs.1.le, hs.2.trans ht_Icc.2⟩)
          (hv_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le g.pos_T.le]; exact ht_Icc)))
          (fun _ _ ↦ hk₂) monotoneOn_const
          (fun r hr ↦ by
            have hs := hstep r ⟨hr.1.le, hr.2.trans ht_Icc.2⟩
            simp only [hempty r ⟨hr.1.le, hr.2⟩, Finset.sum_empty, add_zero] at hs
            simpa using hs)
          ⟨ht_pos, le_rfl⟩ le_rfl
        simpa [E, Real.mittagLefflerOne_def, Real.Gamma_one] using hgron
    | succ n =>
      let j : Fin (m + 1) := ⟨n + 1, hn⟩
      have hj_ne : j ≠ 0 := fun h ↦ Nat.succ_ne_zero n (congrArg Fin.val h)
      have ht_Icc := g.subinterval_subset_Icc j ht
      have ht_pos : 0 < t := by
        rw [g.subinterval_of_ne_zero hj_ne] at ht
        exact (g.grid_mem_Icc j.castSucc).1.trans_lt ht.1
      have hsum_bound : ∀ r ∈ Icc 0 t,
          k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), d i * v (g.node i) ≤
            k₁ * (1 + Dstar * E t) ^ (n + 1) := by
        intro r hr
        have hsub_fin : Finset.univ.filter (fun i : Fin m ↦ g.node i < r) ⊆
            Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1) := by
          intro i hi
          have hi_t : i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.trans_le hr.2⟩
          rw [g.filter_node_lt_eq_of_mem_subinterval ht] at hi_t
          exact hi_t
        have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), d i * v (g.node i) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1), d i * v (g.node i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun i _ _ ↦
            mul_nonneg (hd_nn i) (hv_nn _ (Ioo_subset_Icc_self (g.node_mem_Ioo i)))
        have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1),
            d i * v (g.node i) ≤ Dstar * (k₁ * (1 + Dstar * E t) ^ i.val * E t) := by
          intro i hi
          have hil : i.val < n + 1 := (Finset.mem_filter.mp hi).2
          have hi_t : i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := hi
          rw [← g.filter_node_lt_eq_of_mem_subinterval ht] at hi_t
          have hilt : g.node i < t := (Finset.mem_filter.mp hi_t).2
          have hvi := ih i.val hil (by omega) (g.node i) (g.node_mem_subinterval i)
          have hEi : E (g.node i) ≤ E t := hE_mono (g.node_mem_Ioo i).1.le hilt.le
          have hpow_le : (1 + Dstar * E (g.node i)) ^ i.val ≤ (1 + Dstar * E t) ^ i.val :=
            pow_le_pow_left₀ (by have := (hE_pos _ (g.node_mem_Ioo i).1.le).le; positivity)
              (by nlinarith) _
          have hvi' : v (g.node i) ≤ k₁ * (1 + Dstar * E t) ^ i.val * E t := by
            refine hvi.trans ?_
            have hnn1 : 0 ≤ k₁ * (1 + Dstar * E (g.node i)) ^ i.val := by
              have := (hE_pos _ (g.node_mem_Ioo i).1.le).le; positivity
            have hnn2 : 0 ≤ E t := (hE_pos t ht_pos.le).le
            calc k₁ * (1 + Dstar * E (g.node i)) ^ i.val * E (g.node i)
                ≤ k₁ * (1 + Dstar * E (g.node i)) ^ i.val * E t :=
                  mul_le_mul_of_nonneg_left hEi hnn1
              _ ≤ k₁ * (1 + Dstar * E t) ^ i.val * E t :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hk₁) hnn2
          exact mul_le_mul (hd_le i) hvi' (hv_nn _ (Ioo_subset_Icc_self (g.node_mem_Ioo i))) hDstar
        have hgeom : k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1),
              Dstar * (k₁ * (1 + Dstar * E t) ^ i.val * E t) =
            k₁ * (1 + Dstar * E t) ^ (n + 1) := by
          have hsum_range : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1),
                Dstar * (k₁ * (1 + Dstar * E t) ^ i.val * E t) =
              ∑ l ∈ Finset.range (n + 1), Dstar * (k₁ * (1 + Dstar * E t) ^ l * E t) := by
            refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro _ _ _ _ h; exact Fin.ext h
            · intro l hl
              exact ⟨⟨l, by have := Finset.mem_range.mp hl; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hl⟩, rfl⟩
            · intro _ _; rfl
          rw [hsum_range]
          set q := Dstar * E t
          have hrec : ∀ N : ℕ, k₁ + ∑ l ∈ Finset.range N, Dstar * (k₁ * (1 + q) ^ l * E t) =
              k₁ * (1 + q) ^ N := by
            intro N; induction N with
            | zero => simp
            | succ N ihN =>
              rw [Finset.sum_range_succ, ← add_assoc, ihN, pow_succ]; dsimp only [q]; ring
          exact hrec (n + 1)
        calc k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), d i * v (g.node i)
            ≤ k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1), d i * v (g.node i) :=
              add_le_add le_rfl hle1
          _ ≤ k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < n + 1),
                Dstar * (k₁ * (1 + Dstar * E t) ^ i.val * E t) :=
              add_le_add le_rfl (Finset.sum_le_sum hterm_le)
          _ = k₁ * (1 + Dstar * E t) ^ (n + 1) := hgeom
      let c : ℝ := k₁ * (1 + Dstar * E t) ^ (n + 1)
      have hc_nn : 0 ≤ c := by have := (hE_pos t ht_pos.le).le; positivity
      have hgron := fractional_gronwall_rpow_mittagLeffler (β := κ) (γ := 1) (b := t)
        (c := c) (w := k₂) (u := v) (g := fun _ ↦ k₂)
        hκ zero_lt_one hc_nn
        (fun s hs ↦ hv_nn s ⟨hs.1.le, hs.2.trans ht_Icc.2⟩)
        (hv_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le g.pos_T.le]; exact ht_Icc)))
        (fun _ _ ↦ hk₂) monotoneOn_const
        (fun r hr ↦ by
          have hs := hstep r ⟨hr.1.le, hr.2.trans ht_Icc.2⟩
          have hsb : k₁ +
                ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), d i * v (g.node i) ≤ c :=
            hsum_bound r ⟨hr.1.le, hr.2⟩
          have hle_c : v r ≤ c + k₂ * (∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s) := by
            calc v r ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s) +
                    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r),
                      d i * v (g.node i) := hs
              _ = (k₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r),
                    d i * v (g.node i)) + k₂ * (∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s) :=
                add_right_comm _ _ _
              _ ≤ c + k₂ * (∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s) := add_le_add hsb le_rfl
          simpa using hle_c)
        ⟨ht_pos, le_rfl⟩ le_rfl
      simpa [c, E, Real.mittagLefflerOne_def, Real.Gamma_one] using hgron

/-- Norm-valued corollary of `impulsive_fractional_gronwall` for any `z : ImpulsiveCont g E`. -/
theorem impulsive_fractional_gronwall_norm {m : ℕ} {g : ImpulseGrid m}
    {E : Type*} [NormedAddCommGroup E]
    {κ k₁ k₂ Dstar : ℝ} {d : Fin m → ℝ} {z : ImpulsiveCont g E}
    (hκ : 0 < κ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hd_nn : ∀ j : Fin m, 0 ≤ d j) (hDstar : 0 ≤ Dstar) (hd_le : ∀ j : Fin m, d j ≤ Dstar)
    (hstep : ∀ t ∈ Icc 0 g.T,
      ‖z t‖ ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖z s‖) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖z (g.node i)‖) :
    ∀ j : Fin (m + 1), ∀ t ∈ g.subinterval j,
      ‖z t‖ ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)) ^ j.val *
        Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) :=
  impulsive_fractional_gronwall hκ hk₁ hk₂ hd_nn hDstar hd_le
    (fun t _ ↦ norm_nonneg (z t)) z.intervalIntegrable.norm hstep

/-- Uniform global a priori bound on $[0, T]$ from `impulsive_fractional_gronwall_norm`:
every $t \in [0, T]$ satisfies
$\|z(t)\| \le k_1 (1 + D^\star E_\kappa(k_2 \Gamma(\kappa) T^\kappa))^m
E_\kappa(k_2 \Gamma(\kappa) T^\kappa)$. -/
theorem impulsive_fractional_gronwall_uniform {m : ℕ} {g : ImpulseGrid m}
    {E : Type*} [NormedAddCommGroup E]
    {κ k₁ k₂ Dstar : ℝ} {d : Fin m → ℝ} {z : ImpulsiveCont g E}
    (hκ : 0 < κ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hd_nn : ∀ j : Fin m, 0 ≤ d j) (hDstar : 0 ≤ Dstar) (hd_le : ∀ j : Fin m, d j ≤ Dstar)
    (hstep : ∀ t ∈ Icc 0 g.T,
      ‖z t‖ ≤ k₁ + k₂ * (∫ s in (0 : ℝ)..t, (t - s) ^ (κ - 1) * ‖z s‖) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), d i * ‖z (g.node i)‖) :
    ∀ t ∈ Icc 0 g.T,
      ‖z t‖ ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ m *
        Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ) := by
  have hpiece := impulsive_fractional_gronwall_norm hκ hk₁ hk₂ hd_nn hDstar hd_le hstep
  have hG : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ
  have hT_nn : 0 ≤ g.T := g.pos_T.le
  intro t ht
  let j := g.pieceIndex t
  have hzt := hpiece j t (g.mem_subinterval_pieceIndex ht)
  have harg_t : 0 ≤ k₂ * Real.Gamma κ * t ^ κ :=
    mul_nonneg (mul_nonneg hk₂ hG.le) (Real.rpow_nonneg ht.1 κ)
  have harg_T : 0 ≤ k₂ * Real.Gamma κ * g.T ^ κ :=
    mul_nonneg (mul_nonneg hk₂ hG.le) (Real.rpow_nonneg hT_nn κ)
  have hE_le : Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) ≤
      Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ) :=
    mittagLeffler_mono_of_nonneg hκ zero_lt_one harg_t
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hκ.le) (mul_nonneg hk₂ hG.le))
  have hE_t_nn : 0 ≤ Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) :=
    (Real.mittagLefflerOne_pos hκ harg_t).le
  have hE_T_nn : 0 ≤ Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ) :=
    (Real.mittagLefflerOne_pos hκ harg_T).le
  have hbase_ge1 : 1 ≤ 1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ) := by
    nlinarith
  have hpow1 : (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)) ^ j.val ≤
      (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ j.val :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
  have hpow2 : (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ j.val ≤
      (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ m :=
    pow_le_pow_right₀ hbase_ge1 (Nat.le_of_lt_succ j.isLt)
  refine hzt.trans ?_
  calc k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)) ^ j.val *
          Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ)
      ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ m *
          Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * t ^ κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hk₁) hE_t_nn
    _ ≤ k₁ * (1 + Dstar * Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ)) ^ m *
          Real.mittagLefflerOne κ (k₂ * Real.Gamma κ * g.T ^ κ) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)

end ImpulsiveGronwall

/-! ### 2. Global Banach-Valued Impulsive Fractional Volterra Existence and Uniqueness -/

section VolterraWellPosedness

private lemma bielecki_kernel_integral_le {κ a b lam : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hab : a ≤ b) (hlam : 0 < lam) :
    ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) ≤
      lam ^ (-κ) * (1 / κ + 1) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Ioo_self, setIntegral_empty]
    exact mul_nonneg (Real.rpow_nonneg hlam.le _) (by positivity)
  · have hsub : ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) =
        ∫ u in Ioo 0 (b - a), u ^ (κ - 1) * Real.exp (-lam * u) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le]
      have hcomp :
          (∫ s in a..b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s))) =
            ∫ u in b - b..b - a, u ^ (κ - 1) * Real.exp (-lam * u) :=
        intervalIntegral.integral_comp_sub_left
          (fun u ↦ u ^ (κ - 1) * Real.exp (-lam * u)) b (a := a) (b := b)
      rw [sub_self] at hcomp
      exact hcomp
    rw [hsub]
    let d : ℝ := min (b - a) (lam⁻¹)
    have hd_pos : 0 < d := lt_min (sub_pos.mpr hlt) (inv_pos.mpr hlam)
    have hd_le_ba : d ≤ b - a := min_le_left _ _
    have hd_le_inv : d ≤ lam⁻¹ := min_le_right _ _
    have hint_all : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1) * Real.exp (-lam * u))
        (Ioo 0 (b - a)) volume := by
      have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1)) (Ioo 0 (b - a)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine hpow.mono'
        (((measurable_id.pow_const _).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-lam * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) hexp1
    have hsplit : ∫ u in Ioo 0 (b - a), u ^ (κ - 1) * Real.exp (-lam * u) =
        (∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u)) +
          ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le,
        ← intervalIntegral.integral_of_le hd_pos.le,
        ← intervalIntegral.integral_of_le hd_le_ba]
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mpr hint_all
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le (sub_pos.mpr hlt).le]; exact ⟨hd_pos.le, hd_le_ba⟩)))
        (hi.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le (sub_pos.mpr hlt).le]; exact ⟨hd_pos.le, hd_le_ba⟩)))).symm
    have hhead : ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u) ≤ lam ^ (-κ) * (1 / κ) := by
      have hpow_d : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1)) (Ioo 0 d) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hd_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      have h1 : ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u) ≤
          ∫ u in Ioo 0 d, u ^ (κ - 1) := by
        refine setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_right hd_le_ba))
          hpow_d measurableSet_Ioo fun u hu ↦ ?_
        exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
      have h2 : ∫ u in Ioo 0 d, u ^ (κ - 1) = d ^ κ / κ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd_pos.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel,
          Real.zero_rpow hκ0.ne', sub_zero]
      have h3 : d ^ κ ≤ lam ^ (-κ) := by
        rw [Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le]
        exact Real.rpow_le_rpow hd_pos.le hd_le_inv hκ0.le
      calc ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u)
          ≤ d ^ κ / κ := h1.trans_eq h2
        _ ≤ lam ^ (-κ) / κ := div_le_div_of_nonneg_right h3 hκ0.le
        _ = lam ^ (-κ) * (1 / κ) := by ring
    have htail : ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) ≤ lam ^ (-κ) := by
      rcases hd_le_ba.eq_or_lt with hdeq | hdlt
      · rw [hdeq, Ioo_self, setIntegral_empty]
        exact Real.rpow_nonneg hlam.le _
      · have hd_eq_inv : d = lam⁻¹ := by
          dsimp only [d]
          exact min_eq_right (le_of_not_ge fun hge ↦ hdlt.ne (min_eq_left hge))
        have hexp_cont : Continuous (fun u : ℝ ↦ lam ^ (1 - κ) * Real.exp (-lam * u)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hexp_int : IntegrableOn
            (fun u : ℝ ↦ lam ^ (1 - κ) * Real.exp (-lam * u)) (Ioo d (b - a)) volume :=
          hexp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have h1 : ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) ≤
            ∫ u in Ioo d (b - a), lam ^ (1 - κ) * Real.exp (-lam * u) := by
          refine setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_left hd_pos.le))
            hexp_int measurableSet_Ioo fun u hu ↦ ?_
          have hu_ge : lam⁻¹ ≤ u := hd_eq_inv ▸ hu.1.le
          have hpow_le : u ^ (κ - 1) ≤ (lam⁻¹) ^ (κ - 1) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hlam) hu_ge (by linarith)
          have hinv_eq : (lam⁻¹) ^ (κ - 1) = lam ^ (1 - κ) := by
            rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, show -(κ - 1) = 1 - κ by ring]
          rw [← hinv_eq]
          exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        have hprim : ∀ x : ℝ,
            HasDerivAt (fun u : ℝ ↦ -lam ^ (-κ) * Real.exp (-lam * u))
              (lam ^ (1 - κ) * Real.exp (-lam * x)) x := fun x ↦ by
          have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
              (Real.exp (-lam * x) * (-lam * 1)) x :=
            Real.hasDerivAt_exp (-lam * x) |>.comp x ((hasDerivAt_id x).const_mul (-lam))
          refine (hd_exp.const_mul (-lam ^ (-κ))).congr_deriv ?_
          have hpow_mul : lam ^ (-κ) * lam = lam ^ (1 - κ) := by
            calc lam ^ (-κ) * lam = lam ^ (-κ) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = lam ^ (-κ + 1) := (Real.rpow_add hlam (-κ) 1).symm
              _ = lam ^ (1 - κ) := by congr 1; ring
          calc -lam ^ (-κ) * (Real.exp (-lam * x) * (-lam * 1))
              = (lam ^ (-κ) * lam) * Real.exp (-lam * x) := by ring
            _ = lam ^ (1 - κ) * Real.exp (-lam * x) := by rw [hpow_mul]
        have h2 : ∫ u in Ioo d (b - a), lam ^ (1 - κ) * Real.exp (-lam * u) =
            (-lam ^ (-κ) * Real.exp (-lam * (b - a))) -
              (-lam ^ (-κ) * Real.exp (-lam * d)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdlt.le]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ hprim x) (hexp_cont.intervalIntegrable d (b - a))
        have hexp_d : Real.exp (-lam * d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hd_pos])
        have hba_nn : 0 ≤ lam ^ (-κ) * Real.exp (-lam * (b - a)) :=
          mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le
        have hd_bound : lam ^ (-κ) * Real.exp (-lam * d) ≤ lam ^ (-κ) :=
          mul_le_of_le_one_right (Real.rpow_nonneg hlam.le _) hexp_d
        linarith [h1, h2]
    linarith [hsplit, hhead, htail]

/-- **Global Banach-valued impulsive fractional Volterra existence and uniqueness**:
for any real Banach space $E$, impulse grid `g : ImpulseGrid m`, exponents $0 < p < \kappa < 1$,
initial value $z_0 \in E$, impulse maps $\Theta_i : E \to E$, and Carathéodory map
$F : \mathbb{R} \to E \to E$ that is continuous in $t$ on $[0, T]$ for each $x \in E$, globally
Lipschitz in $x$ with arbitrary constant $L \ge 0$ (no smallness condition on $L$), and dominated
on $[0, T]$ by a nonnegative $\varphi \in L^{1/p}([0, T])$, there exists a **unique**
$z \in \mathcal{IC}([0, T]; E)$ satisfying
$z(t) = z_0 + \sum_{\tau_{i+1} < t} \Theta_i(z(\tau_{i+1})) +
(I_{0^+}^\kappa (s \mapsto F(s, z(s))))(t)$ for all $t \in [0, T]$. -/
theorem existsUnique_impulsive_fractional_volterra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} {g : ImpulseGrid m}
    {p κ L : ℝ} {z₀ : E} {Θ : Fin m → E → E} {F : ℝ → E → E} {φ : ℝ → ℝ}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1) (hL : 0 ≤ L)
    (hφ : MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 g.T)))
    (hφ_nn : ∀ t ∈ Icc 0 g.T, 0 ≤ φ t)
    (hF_cont : ∀ x : E, ContinuousOn (fun t ↦ F t x) (Icc 0 g.T))
    (hF_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : E, ‖F t x₁ - F t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hF_dom : ∀ t ∈ Icc 0 g.T, ∀ x : E, ‖F t x‖ ≤ φ t) :
    ∃! z : ImpulsiveCont g E, ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t := by
  have hκ0 : 0 < κ := hp.trans hpκ
  have hGκ : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ0
  have hmeas_comp : ∀ u : ℝ → E,
      (∀ j : Fin (m + 1), ContinuousOn u (g.subinterval j)) →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 g.T)) := by
    intro u hu
    rw [← g.iUnion_subinterval_eq_Icc]
    refine aestronglyMeasurable_iUnion_iff.mpr fun j ↦ ?_
    have hcont_sub : ContinuousOn (fun s ↦ F s (u s)) (g.subinterval j) := by
      intro t₀ ht₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h1 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, dist (F t (u t₀)) (F t₀ (u t₀)) < ε / 2 :=
        ((hF_cont (u t₀)).mono (g.subinterval_subset_Icc j) t₀ ht₀).eventually
          (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, L * dist (u t) (u t₀) < ε / 2 := by
        rcases hL.eq_or_lt with rfl | hLpos
        · exact Eventually.of_forall fun _ ↦ by simp [half_pos hε]
        · filter_upwards [(hu j t₀ ht₀).eventually
              (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hLpos))] with t ht
          exact (lt_div_iff₀' hLpos).mp ht
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
      refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
      obtain ⟨hx1, hx2⟩ := hδ ⟨hdist, ht⟩
      have hlip : dist (F t (u t)) (F t (u t₀)) ≤ L * dist (u t) (u t₀) := by
        simpa [dist_eq_norm] using hF_lip t (g.subinterval_subset_Icc j ht) (u t) (u t₀)
      calc dist (F t (u t)) (F t₀ (u t₀))
          ≤ dist (F t (u t)) (F t (u t₀)) + dist (F t (u t₀)) (F t₀ (u t₀)) :=
            dist_triangle _ _ _
        _ ≤ L * dist (u t) (u t₀) + dist (F t (u t₀)) (F t₀ (u t₀)) := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add hx2 hx1
        _ = ε := add_halves ε
    exact hcont_sub.aestronglyMeasurable (g.measurableSet_subinterval j)
  -- Choose Bielecki exponential weight `lam > 0` independent of piece so contraction factor ≤ 1/2
  let K_const : ℝ := (L / Real.Gamma κ) * (1 / κ + 1)
  let lam : ℝ := (max 1 (2 * K_const)) ^ (1 / κ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hbielecki_half :
      ∀ {a b : ℝ}, a ≤ b →
        (L / Real.Gamma κ) *
            ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) ≤
          (1 / 2 : ℝ) := by
    intro a b hab
    have hb := bielecki_kernel_integral_le hκ0 hκ1 hab hlam_pos
    have hlam_rpow : lam ^ (-κ) = (max 1 (2 * K_const))⁻¹ := by
      dsimp only [lam]
      rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
        show 1 / κ * -κ = -1 by field_simp [hκ0.ne'], Real.rpow_neg_one]
    have hmax_pos : 0 < max 1 (2 * K_const) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_le : K_const * (max 1 (2 * K_const))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hmax_pos]
      have : 2 * K_const ≤ max 1 (2 * K_const) := le_max_right _ _
      linarith
    calc (L / Real.Gamma κ) * ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s))
        ≤ (L / Real.Gamma κ) * (lam ^ (-κ) * (1 / κ + 1)) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg hL hGκ.le)
      _ = K_const * lam ^ (-κ) := by dsimp only [K_const]; ring
      _ = K_const * (max 1 (2 * K_const))⁻¹ := by rw [hlam_rpow]
      _ ≤ 1 / 2 := hK_le
  -- Step-by-step existence on `[0, g.τ k.succ]` by induction on `n ≤ m + 1`
  have hexists_prefix : ∀ n : ℕ, (hn : n ≤ m + 1) →
      ∃ z : ImpulsiveCont g E, ∀ j : Fin (m + 1), j.val < n → ∀ t ∈ g.subinterval j,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨z_prev, hz_prev⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin (m + 1) := ⟨n, hn⟩
      let a : ℝ := g.τ k.castSucc
      let b : ℝ := g.τ k.succ
      have hab : a < b := g.castSucc_lt_succ k
      have ha_nn : 0 ≤ a := (g.grid_mem_Icc k.castSucc).1
      have hb_le : b ≤ g.T := (g.grid_mem_Icc k.succ).2
      let c_step : E :=
        z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k.val), Θ i (z_prev (g.node i))
      -- Splice an unweighted continuous piece `w : C(g.closedPiece k, E)` onto `z_prev`
      let splice : C(g.closedPiece k, E) → ImpulsiveCont g E := fun w ↦
        { pieces := fun j ↦ if hjk : j = k then hjk ▸ w else z_prev.pieces j }
      have hsplice_lt : ∀ (w : C(g.closedPiece k, E)) {j : Fin (m + 1)}, j.val < n →
          ∀ t ∈ g.subinterval j, splice w t = z_prev t := by
        intro w j hj t ht
        have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        rw [(splice w).eval_eq_piece_of_mem_subinterval ht,
          z_prev.eval_eq_piece_of_mem_subinterval ht]
        dsimp only [splice]; simp [hne]
      have hsplice_on : ∀ (w : C(g.closedPiece k, E)) {t : ℝ} (ht : t ∈ g.subinterval k),
          splice w t = w ⟨t, g.subinterval_subset_closedPiece k ht⟩ := by
        intro w t ht
        rw [(splice w).eval_eq_piece_of_mem_subinterval ht]
        dsimp only [splice]; simp
      have hsplice_prev : ∀ (w : C(g.closedPiece k, E)) {s : ℝ}, s ∈ Icc 0 a → k ≠ 0 →
          splice w s = z_prev s := by
        intro w s hsa hkne
        have hsIcc : s ∈ Icc 0 g.T := ⟨hsa.1, hsa.2.trans ((g.grid_mem_Icc k.castSucc).2)⟩
        let j := g.pieceIndex s
        have hmem := g.mem_subinterval_pieceIndex hsIcc
        obtain ⟨kprev, hkprev⟩ := Fin.eq_succ_of_ne_zero hkne
        have hsa' : s ≤ g.τ kprev.castSucc.succ := by
          have heq : kprev.castSucc.succ = k.castSucc := by rw [hkprev]; ext; simp
          rw [heq]; exact hsa.2
        have hj_le : j ≤ kprev.castSucc := g.pieceIndex_le_of_le_succ hsa'
        have hj_lt : j.val < n := by
          have : kprev.castSucc.val < k.val := by rw [hkprev]; simp
          exact lt_of_le_of_lt hj_le this
        exact hsplice_lt w hj_lt s hmem
      -- Exponential weight conversions on `C(g.closedPiece k, E)`
      let unweight : C(g.closedPiece k, E) → C(g.closedPiece k, E) := fun u ↦
        ⟨fun x ↦ Real.exp (lam * (x.val - a)) • u x,
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_subtypeVal.sub continuous_const))).smul u.continuous⟩
      have hcont_op : ∀ u : C(g.closedPiece k, E),
          ContinuousOn
            (fun t ↦ Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u) s)) t))
            (g.closedPiece k) := by
        intro u
        have hmeas_u : AEStronglyMeasurable
            (fun s ↦ F s (splice (unweight u) s)) (volume.restrict (Icc 0 g.T)) :=
          hmeas_comp _ (splice (unweight u)).continuousOn_subinterval
        have hrl_cont := continuousOn_riemannLiouvilleIntegral_of_memLp
          hp hpκ hκ1 g.pos_T hφ hφ_nn hmeas_u
          (fun t ht ↦ hF_dom t ht _)
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.smul
          (continuousOn_const.add (hrl_cont.mono (g.closedPiece_subset_Icc k)))
      let Op : C(g.closedPiece k, E) → C(g.closedPiece k, E) := fun u ↦
        ⟨fun x ↦ Real.exp (-lam * (x.val - a)) •
            (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u) s)) x.val),
          (hcont_op u).comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
      let half_nn : ℝ≥0 := ⟨1 / 2, by norm_num⟩
      have hOp_contr : ContractingWith half_nn Op := by
        refine ⟨NNReal.coe_lt_one.mp (by change (1 / 2 : ℝ) < 1; norm_num),
          LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
        rw [dist_eq_norm]
        have hrhs_nn : 0 ≤ (half_nn : ℝ) * dist u₁ u₂ :=
          mul_nonneg half_nn.val_nonneg dist_nonneg
        refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun ⟨t, ht⟩ ↦ ?_
        have ht_Icc : t ∈ Icc 0 g.T := g.closedPiece_subset_Icc k ht
        have hint1 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
          (hmeas_comp _ (splice (unweight u₁)).continuousOn_subinterval)
          (fun s hs ↦ hF_dom s hs _) ht_Icc
        have hint2 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
          (hmeas_comp _ (splice (unweight u₂)).continuousOn_subinterval)
          (fun s hs ↦ hF_dom s hs _) ht_Icc
        change ‖Op u₁ ⟨t, ht⟩ - Op u₂ ⟨t, ht⟩‖ ≤ (1 / 2 : ℝ) * dist u₁ u₂
        have hdiff_op : Op u₁ ⟨t, ht⟩ - Op u₂ ⟨t, ht⟩ =
            Real.exp (-lam * (t - a)) •
              riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t := by
          change Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u₁) s)) t) -
            Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u₂) s)) t) = _
          rw [← smul_sub, add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hint1 hint2]
          rfl
        rw [hdiff_op, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · have hzero_rl : riemannLiouvilleIntegral κ 0
              (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) a = 0 := by
            by_cases hk0 : k = 0
            · have ha0 : a = 0 := by dsimp only [a]; rw [hk0, Fin.castSucc_zero, g.zero_eq]
              rw [ha0, riemannLiouvilleIntegral_same]
            · refine (riemannLiouvilleIntegral_congr fun s hs ↦ ?_).trans
                (riemannLiouvilleIntegral_zero κ 0 a)
              have hs_prev1 := hsplice_prev (unweight u₁) ⟨hs.1.le, hs.2.le⟩ hk0
              have hs_prev2 := hsplice_prev (unweight u₂) ⟨hs.1.le, hs.2.le⟩ hk0
              simp [hs_prev1, hs_prev2]
          rw [hzero_rl, norm_zero, mul_zero]
          positivity
        · -- For `a < t`, the integrand vanishes on `(0, a]` and is bounded on `(a, t)`
          have hrl_tail : riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t =
              ∫ s in Ioo a t, ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) := by
            by_cases hk0 : k = 0
            · have ha0 : a = 0 := by dsimp only [a]; rw [hk0, Fin.castSucc_zero, g.zero_eq]
              rw [ha0, riemannLiouvilleIntegral_def]
            · rw [riemannLiouvilleIntegral_def]
              have hsub_at : Ioo a t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ha_nn
              have hind_eq : ∫ s in Ioo 0 t, ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                    (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) =
                  ∫ s in Ioo 0 t, (Ioo a t).indicator (fun s ↦
                    ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                      (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s))) s := by
                refine integral_congr_ae ?_
                have hne_a : ∀ᵐ s ∂volume, s ≠ a := by rw [ae_iff]; simp
                filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_a]
                  with s hs hsa_ne
                rcases lt_or_gt_of_ne hsa_ne with hsa_lt | hsa_gt
                · have h1 := hsplice_prev (unweight u₁) ⟨hs.1.le, hsa_lt.le⟩ hk0
                  have h2 := hsplice_prev (unweight u₂) ⟨hs.1.le, hsa_lt.le⟩ hk0
                  have hnot_at : s ∉ Ioo a t := fun h ↦ not_lt.mpr hsa_lt.le h.1
                  rw [indicator_of_notMem hnot_at, h1, h2, sub_self, smul_zero]
                · have hmem_at : s ∈ Ioo a t := ⟨hsa_gt, hs.2⟩
                  rw [indicator_of_mem hmem_at]
              rw [hind_eq, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_at]
          have hdom_int : IntegrableOn
              (fun s : ℝ ↦ (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                ((t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))))
              (Ioo a t) volume := by
            have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (κ - 1)) (Ioo a t) volume := by
              have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (κ - 1)) volume 0 (t - a) :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
                (by simpa [sub_self] using (h0.comp_sub_left t).symm)
            have hexp_m : Measurable (fun s : ℝ ↦ Real.exp (-lam * (t - s))) :=
              Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id)) |>.measurable
            have hprod : IntegrableOn
                (fun s : ℝ ↦ (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) (Ioo a t) volume := by
              have hpm : Measurable (fun s : ℝ ↦ (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) :=
                (((measurable_const (a := t)).sub measurable_id).pow_const _).mul hexp_m
              refine hpow.mono' hpm.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
                abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
            exact hprod.const_mul _
          have hnorm_rl : ‖riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t‖ ≤
              (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s)) := by
            rw [hrl_tail, ← integral_const_mul]
            refine norm_integral_le_of_norm_le hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs_sub : s ∈ g.subinterval k := by
              by_cases hk0 : k.val = 0
              · have hk_eq : k = 0 := Fin.ext hk0
                have hcs : k.castSucc = 0 := by rw [hk_eq]; rfl
                have hsc : k.succ = 1 := by rw [hk_eq]; rfl
                rw [hk_eq, g.subinterval_zero]
                exact ⟨by dsimp only [a] at hs; rw [← hcs]; exact hs.1.le,
                  hs.2.le.trans (by rw [← hsc]; exact ht.2)⟩
              · rw [g.subinterval_of_ne_zero (fun h ↦ hk0 (by simp [h]))]
                exact ⟨hs.1, hs.2.le.trans ht.2⟩
            have hs_cl : s ∈ g.closedPiece k := g.subinterval_subset_closedPiece k hs_sub
            have hs_Icc : s ∈ Icc 0 g.T := g.closedPiece_subset_Icc k hs_cl
            have hts_pos : 0 < t - s := sub_pos.mpr hs.2
            rw [hsplice_on (unweight u₁) hs_sub, hsplice_on (unweight u₂) hs_sub,
              norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos hGκ]
            have hdu : ‖unweight u₁ ⟨s, hs_cl⟩ - unweight u₂ ⟨s, hs_cl⟩‖ ≤
                Real.exp (lam * (s - a)) * dist u₁ u₂ := by
              change ‖Real.exp (lam * (s - a)) • u₁ ⟨s, hs_cl⟩ -
                  Real.exp (lam * (s - a)) • u₂ ⟨s, hs_cl⟩‖ ≤ _
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                dist_eq_norm]
              exact mul_le_mul_of_nonneg_left
                ((u₁ - u₂).norm_coe_le_norm ⟨s, hs_cl⟩) (Real.exp_pos _).le
            have hlip_s : ‖F s (unweight u₁ ⟨s, hs_cl⟩) - F s (unweight u₂ ⟨s, hs_cl⟩)‖ ≤
                L * (Real.exp (lam * (s - a)) * dist u₁ u₂) :=
              (hF_lip s hs_Icc _ _).trans (mul_le_mul_of_nonneg_left hdu hL)
            have hexp_split : Real.exp (lam * (s - a)) =
                Real.exp (lam * (t - a)) * Real.exp (-lam * (t - s)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hker_nn : 0 ≤ (t - s) ^ (κ - 1) / Real.Gamma κ :=
              div_nonneg (Real.rpow_nonneg hts_pos.le _) hGκ.le
            calc (t - s) ^ (κ - 1) / Real.Gamma κ *
                  ‖F s (unweight u₁ ⟨s, hs_cl⟩) - F s (unweight u₂ ⟨s, hs_cl⟩)‖
                ≤ (t - s) ^ (κ - 1) / Real.Gamma κ *
                    (L * (Real.exp (lam * (s - a)) * dist u₁ u₂)) :=
                  mul_le_mul_of_nonneg_left hlip_s hker_nn
              _ = (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                    ((t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) := by
                  rw [hexp_split]; ring
          calc Real.exp (-lam * (t - a)) * ‖riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t‖
              ≤ Real.exp (-lam * (t - a)) *
                  ((L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                    ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) :=
                mul_le_mul_of_nonneg_left hnorm_rl (Real.exp_pos _).le
            _ = ((L / Real.Gamma κ) *
                  ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) *
                  dist u₁ u₂ := by
                have hexp_cancel :
                    Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a)) = 1 := by
                  rw [← Real.exp_add, show -lam * (t - a) + lam * (t - a) = 0 by ring,
                    Real.exp_zero]
                calc Real.exp (-lam * (t - a)) *
                      ((L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                        ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s)))
                    = (Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a))) *
                        (((L / Real.Gamma κ) *
                          ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) *
                          dist u₁ u₂) := by ring
                  _ = _ := by rw [hexp_cancel, one_mul]
            _ ≤ (1 / 2 : ℝ) * dist u₁ u₂ :=
                mul_le_mul_of_nonneg_right (hbielecki_half hat.le) dist_nonneg
      let u_star : C(g.closedPiece k, E) := hOp_contr.fixedPoint Op
      have hu_fp : Op u_star = u_star := hOp_contr.fixedPoint_isFixedPt
      let w_star : C(g.closedPiece k, E) := unweight u_star
      let z_next : ImpulsiveCont g E := splice w_star
      refine ⟨z_next, fun j hj t ht ↦ ?_⟩
      have hnodes_agree : ∀ i : Fin m, i.val < n → z_next (g.node i) = z_prev (g.node i) := by
        intro i hi
        exact hsplice_lt w_star (by simpa using hi) (g.node i) (g.node_mem_subinterval i)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · -- Earlier piece `j < n`
        have hprev_eq := hz_prev j hj_lt t ht
        have hzt : z_next t = z_prev t := hsplice_lt w_star hj_lt t ht
        have hsum_eq :
            (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z_next (g.node i))) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z_prev (g.node i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := hi
          rw [g.filter_node_lt_eq_of_mem_subinterval ht] at hi'
          have hi_lt_j : i.val < j.val := (Finset.mem_filter.mp hi').2
          rw [hnodes_agree i (hi_lt_j.trans hj_lt)]
        have hrl_eq :
            riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t =
              riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_prev s)) t := by
          refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
          have hs_le_a : s ≤ a := by
            have ht_le : t ≤ g.τ j.succ := (g.subinterval_subset_closedPiece j ht).2
            have hja : g.τ j.succ ≤ a :=
              g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)
            exact hs.2.le.trans (ht_le.trans hja)
          have hkn0 : k ≠ 0 := fun h0 ↦ by
            have : k.val = 0 := congrArg Fin.val h0
            dsimp only [k] at this; omega
          rw [hsplice_prev w_star ⟨hs.1.le, hs_le_a⟩ hkn0]
        rw [hzt, hsum_eq, hrl_eq, hprev_eq]
      · -- Current piece `j = k`
        have hjk : j = k := Fin.ext hj_eq
        subst hjk
        have ht_cl := g.subinterval_subset_closedPiece k ht
        have hfp_t := congrFun (congrArg DFunLike.coe hu_fp) ⟨t, ht_cl⟩
        have hw_val : w_star ⟨t, ht_cl⟩ =
            c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t := by
          change Real.exp (lam * (t - a)) • u_star ⟨t, ht_cl⟩ = _
          rw [← hfp_t]
          change Real.exp (lam * (t - a)) • (Real.exp (-lam * (t - a)) •
            (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t)) = _
          rw [smul_smul, ← Real.exp_add, show lam * (t - a) + -lam * (t - a) = 0 by ring,
            Real.exp_zero, one_smul]
        rw [hsplice_on w_star ht, hw_val, g.filter_node_lt_eq_of_mem_subinterval ht]
        dsimp only [c_step]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hnodes_agree i (Finset.mem_filter.mp hi).2]
  obtain ⟨z, hz_pieces⟩ := hexists_prefix (m + 1) le_rfl
  have hz_sol : ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t :=
    fun t ht ↦ hz_pieces (g.pieceIndex t) (g.pieceIndex t).isLt t (g.mem_subinterval_pieceIndex ht)
  refine ⟨z, hz_sol, fun z' hz' ↦ ?_⟩
  -- Uniqueness by strong induction on piece index `k`, requiring zero Lipschitz bound on `Θ`!
  suffices huniq_piece : ∀ n : ℕ, (hn : n < m + 1) →
      ∀ t ∈ g.subinterval ⟨n, hn⟩, z' t = z t by
    exact ImpulsiveCont.ext_Icc fun t ht ↦
      huniq_piece (g.pieceIndex t).val (g.pieceIndex t).isLt t (g.mem_subinterval_pieceIndex ht)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t₀ ht₀
    let k : Fin (m + 1) := ⟨n, hn⟩
    let b : ℝ := g.τ k.succ
    have hb_pos : 0 < b := by
      rw [← g.zero_eq]; exact g.strictMono (Fin.succ_pos k)
    have hb_le_T : b ≤ g.T := (g.grid_mem_Icc k.succ).2
    let v : ℝ → ℝ := fun s ↦ ‖z' s - z s‖
    have hv_eq : v = fun s ↦ ‖(z' - z) s‖ := by ext s; simp [v]
    have hv_int : IntervalIntegrable v volume 0 b := by
      rw [hv_eq]
      exact (z' - z).intervalIntegrable.norm.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le g.pos_T.le]; exact ⟨hb_pos.le, hb_le_T⟩))
    have hstep_b : ∀ r ∈ Ioc 0 b,
        v r ≤ 0 * r ^ ((1 : ℝ) - 1) +
          (L / Real.Gamma κ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s := by
      intro r hr
      have hr_Icc : r ∈ Icc 0 g.T := ⟨hr.1.le, hr.2.trans hb_le_T⟩
      let jr := g.pieceIndex r
      have hr_sub := g.mem_subinterval_pieceIndex hr_Icc
      have hjr_le : jr ≤ k := g.pieceIndex_le_of_le_succ hr.2
      have hsum_eq :
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), Θ i (z' (g.node i))) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), Θ i (z (g.node i)) := by
        rw [g.filter_node_lt_eq_of_mem_subinterval hr_sub]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i.val < n := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjr_le
        rw [ih i.val hi_lt (by omega) (g.node i) (g.node_mem_subinterval i)]
      have hint_z' := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
        (hmeas_comp _ z'.continuousOn_subinterval) (fun s hs ↦ hF_dom s hs _) hr_Icc
      have hint_z := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
        (hmeas_comp _ z.continuousOn_subinterval) (fun s hs ↦ hF_dom s hs _) hr_Icc
      have hdiff_r : z' r - z r =
          riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z' s) - F s (z s)) r := by
        rw [hz' r hr_Icc, hz_sol r hr_Icc, hsum_eq, add_sub_add_left_eq_sub,
          ← riemannLiouvilleIntegral_sub hint_z' hint_z]
        rfl
      have hdom_v : IntegrableOn (fun s : ℝ ↦ (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * v s))
          (Ioo 0 r) volume := by
        have hpow : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (κ - 1)) volume 0 r := by
          have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (κ - 1)) volume 0 r :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          simpa [sub_self] using (h0.comp_sub_left r).symm
        have hpow_oo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp hpow
        have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo 0 r)) := by
          rw [hv_eq]
          exact ((z' - z).aestronglyMeasurable (μ := volume.restrict (Ioo 0 r))).norm
        have hker_r : Measurable (fun s : ℝ ↦ (r - s) ^ (κ - 1)) :=
          ((measurable_const (a := r)).sub measurable_id).pow_const (κ - 1)
        have hprod_meas : AEStronglyMeasurable
            (fun s : ℝ ↦ (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * v s))
            (volume.restrict (Ioo 0 r)) :=
          (hker_r.aestronglyMeasurable.mul hv_meas).const_mul (L / Real.Gamma κ)
        refine ((hpow_oo.const_mul ‖z' - z‖).const_mul (L / Real.Gamma κ)).mono' hprod_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < r - s := sub_pos.mpr hs.2
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hL hGκ.le),
          abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_nonneg (norm_nonneg _)]
        have hv_le : v s ≤ ‖z' - z‖ := by
          dsimp only [v]; rw [← ImpulsiveCont.sub_apply]; exact (z' - z).norm_eval_le s
        calc L / Real.Gamma κ * ((r - s) ^ (κ - 1) * v s)
            ≤ L / Real.Gamma κ * ((r - s) ^ (κ - 1) * ‖z' - z‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hv_le (Real.rpow_pos_of_pos hts _).le)
                (div_nonneg hL hGκ.le)
          _ = L / Real.Gamma κ * (‖z' - z‖ * (r - s) ^ (κ - 1)) := by ring
      have hrl_le : ‖riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z' s) - F s (z s)) r‖ ≤
          (L / Real.Gamma κ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s := by
        rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul, riemannLiouvilleIntegral_def]
        refine norm_integral_le_of_norm_le hdom_v ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts_pos : 0 < r - s := sub_pos.mpr hs.2
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos hGκ]
        have hlip_s := hF_lip s ⟨hs.1.le, hs.2.le.trans hr_Icc.2⟩ (z' s) (z s)
        have hker_nn : 0 ≤ (r - s) ^ (κ - 1) / Real.Gamma κ :=
          div_nonneg (Real.rpow_nonneg hts_pos.le _) hGκ.le
        calc (r - s) ^ (κ - 1) / Real.Gamma κ * ‖F s (z' s) - F s (z s)‖
            ≤ (r - s) ^ (κ - 1) / Real.Gamma κ * (L * v s) :=
              mul_le_mul_of_nonneg_left hlip_s hker_nn
          _ = L / Real.Gamma κ * ((r - s) ^ (κ - 1) * v s) := by ring
      dsimp only [v]
      rw [zero_mul, zero_add, hdiff_r]
      exact hrl_le
    rcases eq_or_lt_of_le (g.subinterval_subset_Icc k ht₀).1 with rfl | ht₀_pos
    · have hempty : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ := by
        ext i; simp [not_lt.mpr (g.node_mem_Ioo i).1.le]
      have h0' := hz' 0 ⟨le_rfl, g.pos_T.le⟩
      have h0 := hz_sol 0 ⟨le_rfl, g.pos_T.le⟩
      simp only [hempty, Finset.sum_empty, riemannLiouvilleIntegral_same, add_zero] at h0' h0
      rw [h0', h0]
    · have ht₀_le_b : t₀ ≤ b := (g.subinterval_subset_closedPiece k ht₀).2
      have hgron := fractional_gronwall_rpow_mittagLeffler (β := κ) (γ := 1) (b := b)
        (c := 0) (w := L / Real.Gamma κ) (u := v) (g := fun _ ↦ L / Real.Gamma κ)
        hκ0 zero_lt_one le_rfl (fun _ _ ↦ norm_nonneg _) hv_int
        (fun _ _ ↦ div_nonneg hL hGκ.le) monotoneOn_const hstep_b ⟨ht₀_pos, ht₀_le_b⟩ le_rfl
      simp only [zero_mul] at hgron
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

end VolterraWellPosedness

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $1$-impulse grid on $[0, 1]$ with interior node $\tau_1 = 1/2$. -/
def halfImpulseGrid : ImpulseGrid 1 where
  T := 1
  τ := ![0, 1 / 2, 1]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num
  zero_eq := rfl
  last_eq := rfl

/-- Step-jump function on `halfImpulseGrid`: equal to $1$ on $[0, 1/2]$ and $3$ on $(1/2, 1]$,
with jump $\Delta z(1/2) = 2$ and norm $\|z\| = 3$. -/
def halfStepImpulsiveCont : ImpulsiveCont halfImpulseGrid ℝ :=
  ImpulsiveCont.addImpulses (g := halfImpulseGrid) (f := fun _ ↦ (1 : ℝ)) continuousOn_const
    (fun _ ↦ 2)

/-- Non-vacuity witness for `halfImpulseGrid` and `halfStepImpulsiveCont`, verifying the interior
node $\tau_1 = 1/2$, jump $\Delta z(1/2) = 2$, left and right limits, and supremum norm
$\|z\| = 3$. -/
theorem halfStepImpulsiveCont_witness :
    halfImpulseGrid.node 0 = 1 / 2 ∧
    halfStepImpulsiveCont.jump 0 = 2 ∧
    Tendsto halfStepImpulsiveCont (𝓝[>] (halfImpulseGrid.node 0)) (𝓝 3) ∧
    Tendsto halfStepImpulsiveCont (𝓝[<] (halfImpulseGrid.node 0)) (𝓝 1) ∧
    ‖halfStepImpulsiveCont‖ = 3 := by
  have hnode : halfImpulseGrid.node 0 = 1 / 2 := rfl
  have hjump : halfStepImpulsiveCont.jump 0 = 2 :=
    ImpulsiveCont.jump_addImpulses continuousOn_const (fun _ ↦ 2) 0
  have hval_node : halfStepImpulsiveCont (halfImpulseGrid.node 0) = 1 := by
    rw [halfStepImpulsiveCont, ImpulsiveCont.addImpulses_apply continuousOn_const (fun _ ↦ 2)
      (Ioo_subset_Icc_self (halfImpulseGrid.node_mem_Ioo 0))]
    have hempty : Finset.univ.filter (fun i : Fin 1 ↦
        halfImpulseGrid.node i < halfImpulseGrid.node 0) = ∅ := by ext i; fin_cases i; simp
    rw [hempty, Finset.sum_empty, add_zero]
  have hright : halfStepImpulsiveCont.rightLim 0 = 3 := by
    have := halfStepImpulsiveCont.jump_def 0; linarith
  have hnorm : ‖halfStepImpulsiveCont‖ = 3 := by
    rw [ImpulsiveCont.norm_eq_iSup_Icc]
    let t0 : Icc (0 : ℝ) halfImpulseGrid.T := ⟨0, le_rfl, halfImpulseGrid.pos_T.le⟩
    let _ : Nonempty (Icc (0 : ℝ) halfImpulseGrid.T) := ⟨t0⟩
    have hle : ∀ t : Icc (0 : ℝ) halfImpulseGrid.T, ‖halfStepImpulsiveCont t.val‖ ≤ 3 := by
      intro ⟨t, ht⟩
      rw [halfStepImpulsiveCont, ImpulsiveCont.addImpulses_apply continuousOn_const (fun _ ↦ 2) ht]
      by_cases hlt : halfImpulseGrid.node 0 < t
      · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t) = {0} := by
          ext i; fin_cases i; simp [hlt]
        rw [hfilt, Finset.sum_singleton]; norm_num
      · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t) = ∅ := by
          ext i; fin_cases i; simp [hlt]
        rw [hfilt, Finset.sum_empty]; norm_num
    refine le_antisymm (ciSup_le hle) ?_
    have hbdd : BddAbove (range fun t : Icc (0 : ℝ) halfImpulseGrid.T ↦
        ‖halfStepImpulsiveCont t.val‖) := ⟨3, by rintro _ ⟨t, rfl⟩; exact hle t⟩
    have h1 : ‖halfStepImpulsiveCont 1‖ = 3 := by
      rw [halfStepImpulsiveCont, ImpulsiveCont.addImpulses_apply continuousOn_const (fun _ ↦ 2)
        ⟨zero_le_one, le_rfl⟩]
      have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < 1) = {0} := by
        ext i; fin_cases i; simp [hnode]; norm_num
      rw [hfilt, Finset.sum_singleton]; norm_num
    exact h1 ▸ le_ciSup hbdd ⟨1, zero_le_one, le_rfl⟩
  exact ⟨hnode, hjump, by simpa [hright] using halfStepImpulsiveCont.tendsto_rightLim 0,
    by simpa [hval_node] using halfStepImpulsiveCont.tendsto_leftLim 0, hnorm⟩

/-- Exponential sharpness and non-vacuity witness for `impulsive_fractional_gronwall` at
$\kappa = 1$, $k_1 = 1$, $k_2 = 1$, $D^\star = 1$ on `halfImpulseGrid`: the piecewise exponential
$v(t) = e^t$ on $[0, 1/2]$ and $v(t) = 2 e^t$ on $(1/2, 1]$ satisfies the impulsive integral
equation with equality on $[0, 1]$, while the Gronwall bound evaluates in closed form via
$E_1(t) = e^t$. -/
theorem impulsive_gronwall_exp_witness :
    let v : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then Real.exp t else 2 * Real.exp t
    (∀ t ∈ Icc (0 : ℝ) halfImpulseGrid.T,
      v t = 1 + (1 : ℝ) * (∫ s in (0 : ℝ)..t, (t - s) ^ ((1 : ℝ) - 1) * v s) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t),
          (1 : ℝ) * v (halfImpulseGrid.node i)) ∧
    (∀ t ∈ halfImpulseGrid.subinterval 0,
      v t ≤ 1 * (1 + 1 * Real.exp t) ^ 0 * Real.exp t) ∧
    (∀ t ∈ halfImpulseGrid.subinterval 1,
      v t ≤ 1 * (1 + 1 * Real.exp t) ^ 1 * Real.exp t) := by
  intro v
  have hT_eq : halfImpulseGrid.T = 1 := rfl
  have hnode : halfImpulseGrid.node 0 = 1 / 2 := rfl
  have hv_int : IntervalIntegrable v volume 0 halfImpulseGrid.T := by
    rw [hT_eq]
    have h1 : IntervalIntegrable v volume 0 (1 / 2) := by
      refine (Real.continuous_exp.intervalIntegrable 0 (1 / 2)).congr fun s hs ↦ ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      exact (ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim).symm
    have h2 : IntervalIntegrable v volume (1 / 2) 1 := by
      refine (((continuous_const (y := (2 : ℝ))).mul Real.continuous_exp).intervalIntegrable
        (1 / 2) 1).congr fun s hs ↦ ?_
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
      exact (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.1 h).elim).symm
    exact h1.trans h2
  have heq : ∀ t ∈ Icc (0 : ℝ) halfImpulseGrid.T,
      v t = 1 + (1 : ℝ) * (∫ s in (0 : ℝ)..t, (t - s) ^ ((1 : ℝ) - 1) * v s) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t),
          (1 : ℝ) * v (halfImpulseGrid.node i) := by
    intro t ht
    simp only [sub_self, Real.rpow_zero, one_mul]
    by_cases hle : t ≤ 1 / 2
    · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t) = ∅ := by
        ext i; fin_cases i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact hle.trans_eq hnode.symm
      rw [hfilt, Finset.sum_empty]
      have hint : (∫ s in (0 : ℝ)..t, v s) = Real.exp t - 1 := by
        have hc : (∫ s in (0 : ℝ)..t, v s) = ∫ s in (0 : ℝ)..t, Real.exp s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs
          exact ite_eq_left_iff.mpr fun h ↦ (h (hs.2.trans hle)).elim
        rw [hc, integral_exp, Real.exp_zero]
      have hvt : v t = Real.exp t := ite_eq_left_iff.mpr fun h ↦ (h hle).elim
      calc v t = Real.exp t := hvt
        _ = 1 + (Real.exp t - 1) + 0 := by ring
        _ = 1 + (∫ s in (0 : ℝ)..t, v s) + 0 := by rw [← hint]
    · push Not at hle
      have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ halfImpulseGrid.node i < t) = {0} := by
        ext i; fin_cases i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ rfl, fun _ ↦ hnode.trans_lt hle⟩
      rw [hfilt, Finset.sum_singleton, hnode]
      have hv_half : v (1 / 2) = Real.exp (1 / 2) := by simp [v]
      have hint1 : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), v s) = Real.exp (1 / 2) - 1 := by
        have hc : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), v s) =
            ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.exp s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          exact ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
        rw [hc, integral_exp, Real.exp_zero]
      have hint2 : (∫ s in (1 / 2 : ℝ)..t, v s) = 2 * (Real.exp t - Real.exp (1 / 2)) := by
        have hc : (∫ s in (1 / 2 : ℝ)..t, v s) = ∫ s in (1 / 2 : ℝ)..t, 2 * Real.exp s := by
          rw [intervalIntegral.integral_of_le hle.le, intervalIntegral.integral_of_le hle.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.1 h).elim
        rw [hc, intervalIntegral.integral_const_mul, integral_exp]
      have hv_int1 : IntervalIntegrable v volume 0 1 := by simpa [hT_eq] using hv_int
      have ht1 : t ≤ 1 := by simpa [hT_eq] using ht.2
      have hsub1 : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
        exact fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
      have hsub2 : uIcc (1 / 2 : ℝ) t ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hle.le, uIcc_of_le zero_le_one]
        exact fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans ht1⟩
      have hsplit : (∫ s in (0 : ℝ)..(1 / 2 : ℝ), v s) + ∫ s in (1 / 2 : ℝ)..t, v s =
          ∫ s in (0 : ℝ)..t, v s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hv_int1.mono_set hsub1) (hv_int1.mono_set hsub2)
      have htot : (∫ s in (0 : ℝ)..t, v s) =
          (Real.exp (1 / 2) - 1) + 2 * (Real.exp t - Real.exp (1 / 2)) := by
        rw [← hsplit, hint1, hint2]
      have hvt : v t = 2 * Real.exp t := ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hle h).elim
      calc v t = 2 * Real.exp t := hvt
        _ = 1 + ((Real.exp (1 / 2) - 1) + 2 * (Real.exp t - Real.exp (1 / 2))) +
              Real.exp (1 / 2) := by ring
        _ = 1 + (∫ s in (0 : ℝ)..t, v s) + v (1 / 2) := by rw [← htot, ← hv_half]
  have hgron := impulsive_fractional_gronwall (g := halfImpulseGrid) (κ := 1) (k₁ := 1) (k₂ := 1)
    (Dstar := 1) (d := fun _ ↦ 1) (v := v)
    zero_lt_one zero_le_one zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ le_rfl)
    (fun t _ ↦ by dsimp only [v]; split_ifs <;> positivity) hv_int
    (fun t ht ↦ (heq t ht).le)
  exact ⟨heq,
    fun t ht ↦ by simpa [Real.Gamma_one, Real.mittagLefflerOne_one] using hgron 0 t ht,
    fun t ht ↦ by simpa [Real.Gamma_one, Real.mittagLefflerOne_one] using hgron 1 t ht⟩

end Witnesses

end MeasureTheory

end
