module

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.FixedPoint.Decomposition

/-!
# General Depth-$m$ Local R-Linear Convergence of Anderson Acceleration on $C^{1,1}$ Contractions

Multi-point $C^{1,1}$ affine-combination quadratic defect bounds and local R-linear convergence for
undamped ($\beta = 1$) depth-$m$ Anderson acceleration (`IsAndersonTrajectory`) and
simplex-constrained EDIIS (`IsSimplexAndersonTrajectory`) on contractions with Lipschitz Fréchet
derivatives.

## Main declarations

- `multi_point_affine_defect_eq_sub_sum_taylor_remainder`, `norm_multi_point_affine_defect_le`,
  `norm_multi_point_affine_defect_le_of_lipschitzOnWith`: Taylor cancellation and quadratic defect
  $\|G(\sum_j \alpha_j u_j) - \sum_j \alpha_j G(u_j)\| \le \frac{a}{2}(M_\alpha^2 + M_\alpha) R^2$.
- `andersonC11Radius`, `andersonC11Radius_pos`, `andersonC11Radius_le`, `andersonC11Radius_mem_Ioc`:
  explicit initial radius $\delta_1(r, c, a, M_\alpha) \in (0, r]$.
- `IsAndersonTrajectory.mem_closedBall_of_c11`, `IsAndersonTrajectory.tendsto_of_c11`,
  `IsAndersonTrajectory.exists_norm_andersonResidual_le_geom_of_c11`,
  `IsAndersonTrajectory.limsup_root_rate_le_of_c11` (and companions + `IsSimplexAndersonTrajectory`
  theorems): local R-linear convergence of Anderson(m) and EDIIS(m).
-/

@[expose] public section

section AlgebraicMultiPointAffineDefect

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma affineComb_sub_eq_sum_smul_sub {k : ℕ} (u : Fin (k + 1) → E) (uStar : E)
    {α : Fin (k + 1) → ℝ} (hα : IsAffineWeight α) :
    affineComb u α - uStar = ∑ j : Fin (k + 1), α j • (u j - uStar) := by
  simp only [affineComb_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    isAffineWeight_iff.mp hα, one_smul]

/-- Multi-point Taylor cancellation relative to $u^* \in E$ and $A : E \to_{\mathbb{R}} F$:
for unit-sum $\alpha$, $\Delta(x) = G(x) - G(u^*) - A(x - u^*)$, and $z = \sum_j \alpha_j u_j$,
$G(z) - \sum_j \alpha_j G(u_j) = \Delta(z) - \sum_j \alpha_j \Delta(u_j)$. -/
theorem multi_point_affine_defect_eq_sub_sum_taylor_remainder {k : ℕ} (G : E → F) (A : E →ₗ[ℝ] F)
    (uStar : E) (u : Fin (k + 1) → E) {α : Fin (k + 1) → ℝ} (hα : IsAffineWeight α) :
    G (affineComb u α) - affineComb (G ∘ u) α =
      (G (affineComb u α) - G uStar - A (affineComb u α - uStar)) -
        ∑ j : Fin (k + 1), α j • (G (u j) - G uStar - A (u j - uStar)) := by
  have hsum : ∑ j : Fin (k + 1), α j = 1 := isAffineWeight_iff.mp hα
  have hAz : A (affineComb u α - uStar) = ∑ j : Fin (k + 1), α j • A (u j - uStar) := by
    rw [affineComb_sub_eq_sum_smul_sub u uStar hα, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul A (α j) (u j - uStar)
  rw [hAz, affineComb_def]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]; abel

end AlgebraicMultiPointAffineDefect

section MultiPointAffineDefect

open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_sum_smul_le_of_sum_abs_le {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ} {v : Fin (n + 1) → V} {β : Fin (n + 1) → ℝ} {M R : ℝ}
    (hβ : ∑ j : Fin (n + 1), |β j| ≤ M) (hR : 0 ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) :
    ‖∑ j : Fin (n + 1), β j • v j‖ ≤ M * R := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
    ((Finset.sum_mul (Finset.univ : Finset (Fin (n + 1))) (fun j ↦ |β j|) R).symm ▸
      mul_le_mul_of_nonneg_right hβ hR))
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- Multi-point $C^{1,1}$ affine-combination quadratic defect bound on a convex set $U \subseteq E$:
if $G : E \to F$ is differentiable on $U$ with $\|D G(x) - D G(y)\| \le a \|x - y\|$ ($a \ge 0$) on
$U$, $u^*, u_j, \sum_j \alpha_j u_j \in U$, $\sum_j \alpha_j = 1$, $\sum_j |\alpha_j| \le M_\alpha$,
and $\|u_j - u^*\| \le R$ ($R \ge 0$), then
$\|G(\sum_j \alpha_j u_j) - \sum_j \alpha_j G(u_j)\| \le \frac{a}{2}(M_\alpha^2 + M_\alpha) R^2$. -/
theorem norm_multi_point_affine_defect_le {k : ℕ} {G : E → F} {U : Set E} (hU : Convex ℝ U)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {a : ℝ} (ha : 0 ≤ a)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    {uStar : E} (huStar : uStar ∈ U) {u : Fin (k + 1) → E} (hu : ∀ j, u j ∈ U)
    {α : Fin (k + 1) → ℝ} (hα : IsAffineWeight α) {Mα : ℝ}
    (hMα : ∑ j : Fin (k + 1), |α j| ≤ Mα) (hz : affineComb u α ∈ U)
    {R : ℝ} (hR_nonneg : 0 ≤ R) (huR : ∀ j, ‖u j - uStar‖ ≤ R) :
    ‖G (affineComb u α) - affineComb (G ∘ u) α‖ ≤ a / 2 * (Mα ^ 2 + Mα) * R ^ 2 := by
  rw [multi_point_affine_defect_eq_sub_sum_taylor_remainder G
    (fderiv ℝ G uStar).toLinearMap uStar u hα]
  have hz_dist : ‖affineComb u α - uStar‖ ≤ Mα * R :=
    affineComb_sub_eq_sum_smul_sub u uStar hα ▸ norm_sum_smul_le_of_sum_abs_le hMα hR_nonneg huR
  have hΔz : ‖G (affineComb u α) - G uStar - fderiv ℝ G uStar (affineComb u α - uStar)‖ ≤
      a / 2 * (Mα * R) ^ 2 :=
    (norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff ha hLip huStar hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_dist 2) (by positivity))
  have hΔsum : ‖∑ j : Fin (k + 1),
      α j • (G (u j) - G uStar - fderiv ℝ G uStar (u j - uStar))‖ ≤ Mα * (a / 2 * R ^ 2) :=
    norm_sum_smul_le_of_sum_abs_le hMα (by positivity) fun j ↦
      (norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff ha hLip huStar (hu j)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (huR j) 2) (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hΔz hΔsum).trans_eq (by ring))

/-- `LipschitzOnWith` specialization of `norm_multi_point_affine_defect_le` for maps whose Fréchet
derivative `fderiv` is $L$-`LipschitzOnWith` on $U$. -/
theorem norm_multi_point_affine_defect_le_of_lipschitzOnWith {k : ℕ} {G : E → F} {U : Set E}
    (hU : Convex ℝ U) (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {L : ℝ≥0}
    (hLip : LipschitzOnWith L (fderiv ℝ G) U) {uStar : E} (huStar : uStar ∈ U)
    {u : Fin (k + 1) → E} (hu : ∀ j, u j ∈ U) {α : Fin (k + 1) → ℝ} (hα : IsAffineWeight α)
    {Mα : ℝ} (hMα : ∑ j : Fin (k + 1), |α j| ≤ Mα) (hz : affineComb u α ∈ U)
    {R : ℝ} (hR_nonneg : 0 ≤ R) (huR : ∀ j, ‖u j - uStar‖ ≤ R) :
    ‖G (affineComb u α) - affineComb (G ∘ u) α‖ ≤ (L : ℝ) / 2 * (Mα ^ 2 + Mα) * R ^ 2 :=
  norm_multi_point_affine_defect_le hU hDiff L.coe_nonneg
    (fun x hx y hy ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x hx y hy)
    huStar hu hα hMα hz hR_nonneg huR

end MultiPointAffineDefect

section DelayedRecurrenceAndRadius

open Filter Topology

/-- Explicit uniform initial radius $\delta_1(r, c, a, M_\alpha) \in (0, r]$ for local R-linear
convergence of depth-$m$ Anderson acceleration on $c$-contractions with $a$-Lipschitz Fréchet
derivative on $\overline{B}(u^*, r)$ and weight $\ell^1$-bound $M_\alpha$. -/
noncomputable def andersonC11Radius (r c a Mα : ℝ) : ℝ :=
  min ((1 - c) / (Mα * (1 + c)) * r) ((1 - c) ^ 3 / ((a * (Mα ^ 2 + Mα) + 1) * (1 + c)))

/-- Explicit formula unfolding `andersonC11Radius`. -/
lemma andersonC11Radius_def (r c a Mα : ℝ) :
    andersonC11Radius r c a Mα =
      min ((1 - c) / (Mα * (1 + c)) * r) ((1 - c) ^ 3 / ((a * (Mα ^ 2 + Mα) + 1) * (1 + c))) :=
  rfl

/-- Evaluating `andersonC11Radius` at ambient radius $r = 0$ simplifies its first branch to $0$. -/
@[simp, grind =]
lemma andersonC11Radius_zero_left (c a Mα : ℝ) :
    andersonC11Radius 0 c a Mα =
      min 0 ((1 - c) ^ 3 / ((a * (Mα ^ 2 + Mα) + 1) * (1 + c))) := by simp [andersonC11Radius]

/-- Strict positivity of `andersonC11Radius` when $r > 0$, $0 \le c < 1$, $a \ge 0$, and
$M_\alpha \ge 1$. -/
theorem andersonC11Radius_pos {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) : 0 < andersonC11Radius r c a Mα := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have h1pc : 0 < 1 + c := by linarith
  exact lt_min (mul_pos (div_pos h1mc (mul_pos (lt_of_lt_of_le zero_lt_one hMα) h1pc)) hr)
    (div_pos (pow_pos h1mc 3) (mul_pos (by positivity) h1pc))

/-- Upper bound `andersonC11Radius r c a Mα ≤ r` when $r \ge 0$, $c \ge 0$, and $M_\alpha \ge 1$. -/
theorem andersonC11Radius_le {r c a Mα : ℝ} (hr : 0 ≤ r) (hc0 : 0 ≤ c) (hMα : 1 ≤ Mα) :
    andersonC11Radius r c a Mα ≤ r := by
  have hdiv_le_one : (1 - c) / (Mα * (1 + c)) ≤ 1 := by
    rw [div_le_one (mul_pos (lt_of_lt_of_le zero_lt_one hMα) (by linarith))]; nlinarith
  exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right hdiv_le_one hr).trans_eq (one_mul r))

/-- When $r > 0$, $0 \le c < 1$, $a \ge 0$, and $M_\alpha \ge 1$, `andersonC11Radius` belongs to
$(0, r]$. -/
theorem andersonC11Radius_mem_Ioc {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) : andersonC11Radius r c a Mα ∈ Set.Ioc 0 r :=
  ⟨andersonC11Radius_pos hr hc0 hc1 ha hMα, andersonC11Radius_le hr.le hc0 hMα⟩

/-- Concrete positive witness showing `andersonC11Radius 1 (1 / 2) 1 1 > 0`. -/
lemma andersonC11Radius_one_half_pos : 0 < andersonC11Radius 1 (1 / 2) 1 1 :=
  andersonC11Radius_pos zero_lt_one (by norm_num) (by norm_num) zero_le_one le_rfl

private lemma tendsto_rpow_inv_nat_mul {B c : ℝ} (hB : 0 < B) :
    Tendsto (fun k : ℕ ↦ B ^ ((1 : ℝ) / (k : ℝ)) * c) atTop (𝓝 c) := by
  have h : Tendsto (fun k : ℕ ↦ B ^ ((1 : ℝ) / (k : ℝ)) * c) atTop (𝓝 (1 * c)) := by
    rw [← Real.rpow_zero B]; refine (tendsto_const_nhds.rpow ?_ (Or.inl hB.ne')).mul_const c
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  rwa [one_mul] at h

private lemma rpow_mul_pow_inv_nat {B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (B * c ^ k) ^ ((1 : ℝ) / (k : ℝ)) = B ^ ((1 : ℝ) / (k : ℝ)) * c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow hB (pow_nonneg hc k), ← Real.rpow_natCast c k, ← Real.rpow_mul hc,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one]

private lemma tendsto_zero_of_delayed_contraction {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    {m : ℕ} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hrec : ∀ k : ℕ, ∃ j : Fin (min k m + 1), x (k + 1) ≤ ρ * x (k - j.val)) :
    Tendsto x atTop (𝓝 0) := by
  let s : ℝ := ρ ^ ((1 : ℝ) / ((m : ℝ) + 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hρ_pos _
  have hs_lt : s < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt (by positivity)
  have hs_pow : s ^ (m + 1) = ρ := by
    dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [show (1 : ℝ) / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp [hne],
      Real.rpow_one]
  have hbound : ∀ k : ℕ, x k ≤ s ^ k * x 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · simp
      · obtain ⟨j, hj⟩ := hrec k
        have hih := ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))
        have hj_le_k : j.val ≤ k := (Nat.lt_succ_iff.mp j.isLt).trans (min_le_left k m)
        have hj_le_m : j.val ≤ m := (Nat.lt_succ_iff.mp j.isLt).trans (min_le_right k m)
        have hpow_le : s ^ ((m + 1) + (k - j.val)) ≤ s ^ (k + 1) :=
          pow_le_pow_of_le_one hs_pos.le hs_lt.le (by omega)
        exact hj.trans ((mul_le_mul_of_nonneg_left hih hρ_pos.le).trans
          ((by rw [pow_add s (m + 1) (k - j.val), hs_pow, mul_assoc] :
            ρ * (s ^ (k - j.val) * x 0) = s ^ ((m + 1) + (k - j.val)) * x 0).trans_le
              (mul_le_mul_of_nonneg_right hpow_le (hx_nonneg 0))))
  exact squeeze_zero hx_nonneg hbound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs_pos.le hs_lt).mul_const (x 0))

private lemma exists_geom_bound_of_delayed_quadratic {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    (hx_le_zero : ∀ k, x k ≤ x 0) (hx_tendsto : Tendsto x atTop (𝓝 0))
    {m : ℕ} {c C₂ : ℝ} (hc0 : 0 ≤ c)
    (hrec : ∀ k : ℕ, ∃ j : Fin (min k m + 1), x (k + 1) ≤ c * x k + C₂ * x (k - j.val) ^ 2)
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k : ℕ, x k ≤ C * cHat ^ k * x 0 := by
  have hcHat_pos : 0 < cHat := lt_of_le_of_lt hc0 hcHat_gt
  let η : ℝ := cHat ^ m * (cHat - c)
  have hη_pos : 0 < η := mul_pos (pow_pos hcHat_pos m) (sub_pos.mpr hcHat_gt)
  have hC2_tendsto : Tendsto (fun i ↦ C₂ * x i) atTop (𝓝 0) := by
    simpa using hx_tendsto.const_mul C₂
  obtain ⟨K, hK⟩ := (tendsto_order.mp hC2_tendsto).2 η hη_pos |> eventually_atTop.mp
  let N : ℕ := K + m
  let C : ℝ := (cHat ^ N)⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (pow_pos hcHat_pos N)
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ N
    · have h1_le : 1 ≤ C * cHat ^ n := by
        dsimp only [C]; rw [le_inv_mul_iff₀ (pow_pos hcHat_pos N), mul_one]
        exact pow_le_pow_of_le_one hcHat_pos.le hcHat_lt.le hn
      exact (by simpa using hx_le_zero n : x n ≤ 1 * x 0).trans
        (mul_le_mul_of_nonneg_right h1_le (hx_nonneg 0))
    · push Not at hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨j, hj⟩ := hrec k
      have hj_le_k : j.val ≤ k := (Nat.lt_succ_iff.mp j.isLt).trans (min_le_left k m)
      have hj_le_m : j.val ≤ m := (Nat.lt_succ_iff.mp j.isLt).trans (min_le_right k m)
      have hC2_lt : C₂ * x (k - j.val) ≤ η := (hK (k - j.val) (by omega)).le
      have hxi_bound : x (k - j.val) ≤ C * cHat ^ (k - m) * x 0 :=
        (ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hcHat_pos.le hcHat_lt.le (by omega))
            hC_pos.le) (hx_nonneg 0))
      have hquad : C₂ * x (k - j.val) ^ 2 ≤ η * (C * cHat ^ (k - m) * x 0) := by
        rw [sq, ← mul_assoc]; exact mul_le_mul hC2_lt hxi_bound (hx_nonneg _) hη_pos.le
      have hcomb : c * cHat ^ k + η * cHat ^ (k - m) = cHat ^ (k + 1) := by
        dsimp only [η]
        have hkm : cHat ^ m * cHat ^ (k - m) = cHat ^ k := by
          rw [← pow_add, show m + (k - m) = k by omega]
        rw [show c * cHat ^ k + cHat ^ m * (cHat - c) * cHat ^ (k - m) =
          c * cHat ^ k + (cHat - c) * (cHat ^ m * cHat ^ (k - m)) by ring, hkm, pow_succ']; ring
      exact hj.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih k (Nat.lt_succ_self k)) hc0)
        hquad).trans_eq (by rw [show c * (C * cHat ^ k * x 0) + η * (C * cHat ^ (k - m) * x 0) =
          C * (c * cHat ^ k + η * cHat ^ (k - m)) * x 0 by ring, hcomb]))

private lemma root_rate_eventually_and_limsup {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hgeom : ∀ cHat : ℝ, c < cHat → cHat < 1 → ∃ C > 0, ∀ k : ℕ, x k ≤ C * cHat ^ k * x 0) :
    (∀ ε > 0, ∀ᶠ k : ℕ in atTop, (x k / x 0) ^ ((1 : ℝ) / (k : ℝ)) ≤ c + ε) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (x k / x 0) ^ ((1 : ℝ) / (k : ℝ))) ∧
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (x k / x 0) ^ ((1 : ℝ) / (k : ℝ))) ∧
    limsup (fun k : ℕ ↦ (x k / x 0) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c := by
  have hev : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, (x k / x 0) ^ ((1 : ℝ) / (k : ℝ)) ≤ c + ε := fun ε hε ↦ by
    rcases eq_or_lt_of_le (hx_nonneg 0) with hx0 | hx0_pos
    · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      rw [← hx0, div_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
      linarith
    · let cHat : ℝ := min (c + ε / 2) ((c + 1) / 2)
      have hcHat_gt : c < cHat := lt_min (by linarith) (by linarith)
      have hcHat_lt : cHat < 1 := (min_le_right _ _).trans_lt (by linarith)
      have hcHat_pos : 0 < cHat := lt_of_le_of_lt hc0 hcHat_gt
      have hcHat_le : cHat < c + ε := (min_le_left _ _).trans_lt (by linarith)
      obtain ⟨C, hC_pos, hC_bound⟩ := hgeom cHat hcHat_gt hcHat_lt
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        (tendsto_order.mp (tendsto_rpow_inv_nat_mul hC_pos)).2 (c + ε) hcHat_le] with k hk hk_lt
      exact (Real.rpow_le_rpow (div_nonneg (hx_nonneg k) hx0_pos.le)
        ((div_le_iff₀ hx0_pos).mpr (hC_bound k)) (by positivity)).trans
          ((rpow_mul_pow_inv_nat hC_pos.le hcHat_pos.le hk).trans_le hk_lt.le)
  have hBdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (x k / x 0) ^ ((1 : ℝ) / (k : ℝ))) :=
    isBoundedUnder_of_eventually_le (hev 1 zero_lt_one)
  have hCobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (x k / x 0) ^ ((1 : ℝ) / (k : ℝ))) :=
    IsCoboundedUnder.of_frequently_ge <| Frequently.of_forall fun k ↦
      Real.rpow_nonneg (div_nonneg (hx_nonneg k) (hx_nonneg 0)) _
  exact ⟨hev, hBdd, hCobdd,
    le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hCobdd (hev ε hε)⟩

private lemma abs_root_rate_eventually_le {x : ℕ → ℝ} (hx_nonneg : ∀ k, 0 ≤ x k)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hgeom : ∀ cHat : ℝ, c < cHat → cHat < 1 → ∃ C > 0, ∀ k : ℕ, x k ≤ C * cHat ^ k * x 0)
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∀ᶠ k : ℕ in atTop, x k ^ ((1 : ℝ) / (k : ℝ)) ≤ cHat := by
  let cMid : ℝ := (c + cHat) / 2
  have hcMid_gt : c < cMid := by dsimp only [cMid]; linarith
  have hcMid_lt_cHat : cMid < cHat := by dsimp only [cMid]; linarith
  have hcMid_pos : 0 < cMid := lt_of_le_of_lt hc0 hcMid_gt
  obtain ⟨C, hC_pos, hC_bound⟩ := hgeom cMid hcMid_gt (hcMid_lt_cHat.trans hcHat_lt)
  let B : ℝ := C * x 0 + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [mul_nonneg hC_pos.le (hx_nonneg 0)]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_order.mp (tendsto_rpow_inv_nat_mul hB_pos)).2 cHat hcMid_lt_cHat] with k hk hk_lt
  have hxk_le : x k ≤ B * cMid ^ k := (hC_bound k).trans <| by
    rw [show C * cMid ^ k * x 0 = (C * x 0) * cMid ^ k by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (pow_nonneg hcMid_pos.le k)
  exact (Real.rpow_le_rpow (hx_nonneg k) hxk_le (by positivity)).trans
    ((rpow_mul_pow_inv_nat hB_pos.le hcMid_pos.le hk).trans_le hk_lt.le)

end DelayedRecurrenceAndRadius

section DepthMRLinearCore

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private abbrev IsBallC11Contraction (G : H → H) (uStar : H) (r c a : ℝ) : Prop :=
  G uStar = uStar ∧ 0 < r ∧ 0 ≤ c ∧ c < 1 ∧ 0 ≤ a ∧
  (∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖) ∧
  (∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z) ∧
  (∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
    ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)

private abbrev c11ConvBundle (G : H → H) (uStar : H) (r c : ℝ) (u : ℕ → H) : Prop :=
  (∀ k, u k ∈ Metric.closedBall uStar r) ∧
  (∀ k, ‖andersonResidual G (u k)‖ ≤ ‖andersonResidual G (u 0)‖) ∧ Tendsto u atTop (𝓝 uStar) ∧
  (∀ cHat, c < cHat → cHat < 1 →
    ∃ C > 0, ∀ k, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ k * ‖andersonResidual G (u 0)‖) ∧
  (∀ ε > 0, ∀ᶠ k : ℕ in atTop,
    (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ)) ≤ c + ε) ∧
  (∀ cHat, c < cHat → cHat < 1 →
    ∀ᶠ k : ℕ in atTop, ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ cHat) ∧
  IsBoundedUnder (· ≤ ·) atTop
    (fun k : ℕ ↦ (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / k)) ∧
  IsCoboundedUnder (· ≤ ·) atTop
    (fun k : ℕ ↦ (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / k)) ∧
  limsup (fun k : ℕ ↦ (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / k))
    atTop ≤ c

private lemma depthM_c11_one_step_from_window {G : H → H} {uStar : H} {r c a Mα : ℝ}
    (hC : IsBallC11Contraction G uStar r c a) (hMα_pos : 0 < Mα) (m : ℕ) (u : ℕ → H)
    (α : ∀ k, Fin (min k m + 1) → ℝ) (hMα_x0_le_r : Mα / (1 - c) * ‖andersonResidual G (u 0)‖ ≤ r)
    (hC₂_x0_le : a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2) * ‖andersonResidual G (u 0)‖ ≤
      (1 + c) / 2 - c) (k : ℕ) (hα_aff : IsAffineWeight (α k))
    (hα_l1 : ∑ j, |α k j| ≤ Mα) (hα_comb :
      ‖affineComb (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k)‖ ≤
        ‖andersonResidual G (u k)‖)
    (hu_next : u (k + 1) = andersonStep G (andersonWindow u m k) (α k) 1)
    (hwin_ball : ∀ j, andersonWindow u m k j ∈ Metric.closedBall uStar r)
    (hwin_x0 : ∀ j : Fin (min k m + 1),
      ‖andersonResidual G (u (k - j.val))‖ ≤ ‖andersonResidual G (u 0)‖)
    (hxk_le_x0 : ‖andersonResidual G (u k)‖ ≤ ‖andersonResidual G (u 0)‖) :
    u (k + 1) ∈ Metric.closedBall uStar r ∧
    ‖andersonResidual G (u (k + 1))‖ ≤ ‖andersonResidual G (u 0)‖ ∧ ∃ j : Fin (min k m + 1),
      ‖andersonResidual G (u (k + 1))‖ ≤ c * ‖andersonResidual G (u k)‖ +
        a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2) * ‖andersonResidual G (u (k - j.val))‖ ^ 2 := by
  rcases hC with ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
  have huStar_mem : uStar ∈ Metric.closedBall uStar r := Metric.mem_closedBall_self hr.le
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  let x : ℕ → ℝ := fun n ↦ ‖andersonResidual G (u n)‖
  have hx_nonneg : ∀ n, 0 ≤ x n := fun _ ↦ norm_nonneg _
  let C₂ : ℝ := a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2)
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (min k m + 1) ↦ x (k - j.val)) ⟨0, Finset.mem_univ 0⟩
  let Mk : ℝ := x (k - jMax.val)
  have hMk_nonneg : 0 ≤ Mk := hx_nonneg _
  have hMk_le_x0 : Mk ≤ x 0 := hwin_x0 jMax
  have hwin_dist : ∀ j : Fin (min k m + 1),
      ‖andersonWindow u m k j - uStar‖ ≤ Mk / (1 - c) := fun j ↦ by
    have hdist := formNorm_sub_fixedPt_le_div_one_sub (isInnerProductForm_innerₗ H) hFix
      hc1 (by simpa using hLipG _ (hwin_ball j) uStar huStar_mem)
    simp only [formNorm_innerₗ, andersonWindow_apply] at hdist ⊢
    exact hdist.trans (div_le_div_of_nonneg_right (hjMax j (Finset.mem_univ j)) h1mc.le)
  have hMα_Mk_le_r : Mα * (Mk / (1 - c)) ≤ r :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMk_le_x0 h1mc.le) hMα_pos.le).trans
      ((by ring : Mα * (x 0 / (1 - c)) = Mα / (1 - c) * x 0).trans_le hMα_x0_le_r)
  let uBar : H := affineComb (andersonWindow u m k) (α k)
  have huBar_ball : uBar ∈ Metric.closedBall uStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm, affineComb_sub_eq_sum_smul_sub _ _ hα_aff]
    exact (norm_sum_smul_le_of_sum_abs_le hα_l1 (div_nonneg hMk_nonneg h1mc.le)
      hwin_dist).trans hMα_Mk_le_r
  have huNext_ball : u (k + 1) ∈ Metric.closedBall uStar r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hu_next, andersonStep_one_eq_affineComb, ← hFix,
      affineComb_sub_eq_sum_smul_sub _ _ hα_aff]
    refine (norm_sum_smul_le_of_sum_abs_le hα_l1 (mul_nonneg hc0 (div_nonneg hMk_nonneg h1mc.le))
      fun j ↦ (hLipG _ (hwin_ball j) uStar huStar_mem).trans
        (mul_le_mul_of_nonneg_left (hwin_dist j) hc0)).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (div_nonneg hMk_nonneg h1mc.le) hc1.le) hMα_pos.le).trans hMα_Mk_le_r
  have huNext_sub_uBar : u (k + 1) - uBar =
      affineComb (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k) := by
    rw [hu_next, andersonStep_eq_add_smul_residual, one_smul]; dsimp only [uBar]; abel
  have hw_decomp : andersonResidual G (u (k + 1)) =
      (G (u (k + 1)) - G uBar) + (G uBar - affineComb (G ∘ andersonWindow u m k) (α k)) := by
    rw [andersonResidual_apply, hu_next, andersonStep_one_eq_affineComb]
    dsimp only [Function.comp_def]; abel
  have hterm1 : ‖G (u (k + 1)) - G uBar‖ ≤ c * x k :=
    (hLipG _ huNext_ball uBar huBar_ball).trans
      (huNext_sub_uBar ▸ mul_le_mul_of_nonneg_left hα_comb hc0)
  have hterm2 : ‖G uBar - affineComb (G ∘ andersonWindow u m k) (α k)‖ ≤ C₂ * Mk ^ 2 := by
    refine (norm_multi_point_affine_defect_le (convex_closedBall uStar r)
      hDiffG ha hLipDG huStar_mem hwin_ball hα_aff hα_l1 huBar_ball
      (div_nonneg hMk_nonneg h1mc.le) hwin_dist).trans_eq ?_
    dsimp only [C₂]; field_simp [h1mc.ne']
  have hx_step : x (k + 1) ≤ c * x k + C₂ * Mk ^ 2 := by
    dsimp only [x]; rw [hw_decomp]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hsq : C₂ * Mk ^ 2 ≤ ((1 + c) / 2 - c) * x 0 := by
    rw [sq, ← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hMk_le_x0 hC₂_nonneg) hMk_le_x0
      hMk_nonneg (mul_nonneg hC₂_nonneg (hx_nonneg 0))).trans
      (mul_le_mul_of_nonneg_right hC₂_x0_le (hx_nonneg 0))
  exact ⟨huNext_ball, hx_step.trans ((add_le_add (mul_le_mul_of_nonneg_left hxk_le_x0 hc0)
    hsq).trans (by nlinarith [hx_nonneg 0])), ⟨jMax, hx_step⟩⟩

private lemma depthM_c11_rLinear_core
    {G : H → H} {uStar : H} {r c a Mα : ℝ} (hC : IsBallC11Contraction G uStar r c a)
    (hMα : 1 ≤ Mα) (m : ℕ) (u : ℕ → H) (α : ∀ k : ℕ, Fin (min k m + 1) → ℝ)
    (hu0 : ‖u 0 - uStar‖ ≤ andersonC11Radius r c a Mα) (hu1 : u 1 = G (u 0))
    (hStep : ∀ k : ℕ, 1 ≤ k →
      IsAffineWeight (α k) ∧ ∑ j : Fin (min k m + 1), |α k j| ≤ Mα ∧
      ‖affineComb (fun j ↦ andersonResidual G (andersonWindow u m k j)) (α k)‖ ≤
        ‖andersonResidual G (u k)‖ ∧
      u (k + 1) = andersonStep G (andersonWindow u m k) (α k) 1) :
    c11ConvBundle G uStar r c u := by
  have ⟨hFix, hr, hc0, hc1, ha, hLipG, _, _⟩ := hC
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have h1pc : 0 < 1 + c := by linarith
  have hMα_pos : 0 < Mα := lt_of_lt_of_le zero_lt_one hMα
  let δ₁ := andersonC11Radius r c a Mα
  have huStar_mem : uStar ∈ Metric.closedBall uStar r := Metric.mem_closedBall_self hr.le
  have hu0_le_r : ‖u 0 - uStar‖ ≤ r := hu0.trans (andersonC11Radius_le hr.le hc0 hMα)
  have hu0_ball : u 0 ∈ Metric.closedBall uStar r := by rwa [Metric.mem_closedBall, dist_eq_norm]
  let x : ℕ → ℝ := fun k ↦ ‖andersonResidual G (u k)‖
  have hx_nonneg : ∀ k, 0 ≤ x k := fun _ ↦ norm_nonneg _
  have hx0_le : x 0 ≤ (1 + c) * δ₁ := by
    have hres := formNorm_andersonResidual_le_one_add_mul (isInnerProductForm_innerₗ H) hFix
      (by simpa using hLipG (u 0) hu0_ball uStar huStar_mem)
    simp only [formNorm_innerₗ] at hres
    exact hres.trans (mul_le_mul_of_nonneg_left hu0 h1pc.le)
  have hMα_x0_le_r : Mα / (1 - c) * x 0 ≤ r := by
    have hδ1 : δ₁ ≤ (1 - c) / (Mα * (1 + c)) * r := min_le_left _ _
    have h := mul_le_mul_of_nonneg_left hδ1 (mul_pos hMα_pos h1pc).le
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_pos hMα_pos h1pc).ne'] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ h1mc, mul_comm r (1 - c)]
    exact (mul_le_mul_of_nonneg_left hx0_le hMα_pos.le).trans
      ((mul_assoc Mα (1 + c) δ₁).symm.trans_le h)
  let C₂ : ℝ := a * (Mα ^ 2 + Mα) / (2 * (1 - c) ^ 2)
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  let ρ : ℝ := (1 + c) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hC₂_x0_le : C₂ * x 0 ≤ ρ - c := by
    have hmul : (a * (Mα ^ 2 + Mα) + 1) * (1 + c) * δ₁ ≤ (1 - c) ^ 3 :=
      (le_div_iff₀' (by positivity : 0 < (a * (Mα ^ 2 + Mα) + 1) * (1 + c))).mp (min_le_right _ _)
    have hnum : a * (Mα ^ 2 + Mα) * x 0 ≤ (1 - c) ^ 3 :=
      (mul_le_mul_of_nonneg_left hx0_le (by positivity)).trans
        ((by nlinarith [(hx_nonneg 0).trans hx0_le] :
          a * (Mα ^ 2 + Mα) * ((1 + c) * δ₁) ≤ (a * (Mα ^ 2 + Mα) + 1) * (1 + c) * δ₁).trans hmul)
    dsimp only [C₂, ρ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (1 - c) ^ 2)]
    linarith [show ((1 + c) / 2 - c) * (2 * (1 - c) ^ 2) = (1 - c) ^ 3 by ring]
  have hInv : ∀ n : ℕ, u n ∈ Metric.closedBall uStar r ∧ x n ≤ x 0 ∧
      (1 ≤ n → ∃ j : Fin (min (n - 1) m + 1),
        x n ≤ c * x (n - 1) + C₂ * x ((n - 1) - j.val) ^ 2) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | k
      · exact ⟨hu0_ball, le_rfl, fun h ↦ absurd h (by omega)⟩
      · rcases k with _ | k'
        · have hu1_ball : u 1 ∈ Metric.closedBall uStar r := by
            rw [Metric.mem_closedBall, dist_eq_norm, hu1, ← hFix]
            exact (hLipG (u 0) hu0_ball uStar huStar_mem).trans
              ((mul_le_mul hc1.le hu0_le_r (norm_nonneg _) zero_le_one).trans_eq (one_mul r))
          have hx1_le_cx0 : x 1 ≤ c * x 0 := by
            dsimp only [x]; rw [show andersonResidual G (u 1) = G (u 1) - G (u 0) by
              rw [andersonResidual_apply]; congr 1]
            exact (hLipG (u 1) hu1_ball (u 0) hu0_ball).trans_eq
              (by rw [hu1, ← andersonResidual_apply])
          refine ⟨hu1_ball, hx1_le_cx0.trans (mul_le_of_le_one_left (hx_nonneg 0) hc1.le),
            fun _ ↦ ⟨0, ?_⟩⟩
          simp only [zero_add, Nat.sub_self, Fin.val_zero]
          linarith [hx1_le_cx0, mul_nonneg hC₂_nonneg (sq_nonneg (x 0))]
        · set k := k' + 1
          obtain ⟨hα_aff, hα_l1, hα_comb, hu_next⟩ := hStep k (Nat.succ_le_succ (Nat.zero_le k'))
          obtain ⟨huNext_ball, hx_next_le_x0, jMax, hx_step⟩ :=
            depthM_c11_one_step_from_window hC hMα_pos m u α hMα_x0_le_r hC₂_x0_le k hα_aff hα_l1
              hα_comb hu_next (fun j ↦ (ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))).1)
              (fun j ↦ (ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))).2.1)
              (ih k (Nat.lt_succ_self k)).2.1
          exact ⟨huNext_ball, hx_next_le_x0,
            fun _ ↦ ⟨jMax, by simpa only [Nat.add_sub_cancel] using hx_step⟩⟩
  have hBall : ∀ k : ℕ, u k ∈ Metric.closedBall uStar r := fun k ↦ (hInv k).1
  have hMono : ∀ k : ℕ, x k ≤ x 0 := fun k ↦ (hInv k).2.1
  have hRecQuad : ∀ k : ℕ, ∃ j : Fin (min k m + 1), x (k + 1) ≤ c * x k + C₂ * x (k - j.val) ^ 2 :=
    fun k ↦ by
      obtain ⟨j, hj⟩ := (hInv (k + 1)).2.2 (Nat.succ_le_succ (Nat.zero_le k))
      exact ⟨j, by simpa only [Nat.add_sub_cancel] using hj⟩
  have hRecDelay : ∀ k : ℕ, ∃ j : Fin (min k m + 1), x (k + 1) ≤ ρ * x (k - j.val) := fun k ↦ by
    obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (min k m + 1) ↦ x (k - j.val)) ⟨0, Finset.mem_univ 0⟩
    obtain ⟨j, hj⟩ := hRecQuad k
    refine ⟨jMax, ?_⟩
    have hxk_le : x k ≤ x (k - jMax.val) := by simpa using hjMax 0 (Finset.mem_univ 0)
    have hxj_le : x (k - j.val) ≤ x (k - jMax.val) := hjMax j (Finset.mem_univ j)
    have hC2_j : C₂ * x (k - j.val) ≤ ρ - c :=
      (mul_le_mul_of_nonneg_left (hMono _) hC₂_nonneg).trans hC₂_x0_le
    have hquad_le : C₂ * x (k - j.val) ^ 2 ≤ (ρ - c) * x (k - jMax.val) := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul hC2_j hxj_le (hx_nonneg _) (by dsimp only [ρ]; linarith)
    exact hj.trans ((add_le_add (mul_le_mul_of_nonneg_left hxk_le hc0) hquad_le).trans_eq (by ring))
  have hx_tendsto : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_of_delayed_contraction hx_nonneg hρ_pos hρ_lt hRecDelay
  have hu_tendsto : Tendsto u atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hx_tendsto.div_const (1 - c))
    simpa only [formNorm_innerₗ] using formNorm_sub_fixedPt_le_div_one_sub
      (isInnerProductForm_innerₗ H) hFix hc1 (by simpa using hLipG (u k) (hBall k) uStar huStar_mem)
  have hGeom : ∀ cHat : ℝ, c < cHat → cHat < 1 →
      ∃ C > 0, ∀ k : ℕ, x k ≤ C * cHat ^ k * x 0 := fun cHat hcHat_gt hcHat_lt ↦
    exists_geom_bound_of_delayed_quadratic hx_nonneg hMono hx_tendsto hc0 hRecQuad hcHat_gt hcHat_lt
  obtain ⟨hEv, hBdd, hCobdd, hLimsup⟩ := root_rate_eventually_and_limsup hx_nonneg hc0 hc1 hGeom
  exact ⟨hBall, hMono, hu_tendsto, hGeom, hEv,
    fun cHat hcHat_gt hcHat_lt ↦ abs_root_rate_eventually_le hx_nonneg hc0 hGeom hcHat_gt hcHat_lt,
    hBdd, hCobdd, hLimsup⟩

private lemma andersonTrajectory_c11_bundle {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H} {r c a Mα : ℝ}
    (hC : IsBallC11Contraction G uStar r c a) (hMα : 1 ≤ Mα)
    (hWeights : ∀ k : ℕ, 1 ≤ k → ∑ j : Fin (min k m + 1), |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    c11ConvBundle G uStar r c u := by
  obtain ⟨hu1, hStepTraj⟩ := isAndersonTrajectory_iff.mp hTraj
  refine depthM_c11_rLinear_core hC hMα m u α
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu0) hu1 fun k hk ↦ ?_
  obtain ⟨hmin, hstep⟩ := hStepTraj k hk
  exact ⟨hmin.isAffineWeight, hWeights k hk, by simpa using hmin.formNorm_affineComb_le_zero, hstep⟩

private lemma simplexAndersonTrajectory_c11_bundle {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H} {r c a : ℝ}
    (hC : IsBallC11Contraction G uStar r c a)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    c11ConvBundle G uStar r c u := by
  obtain ⟨hu1, hStepTraj⟩ := isSimplexAndersonTrajectory_iff.mp hTraj
  refine depthM_c11_rLinear_core hC le_rfl m u α
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu0) hu1 fun k hk ↦ ?_
  obtain ⟨hmin, hstep⟩ := hStepTraj k hk
  have hl1 : ∑ j : Fin (min k m + 1), |α k j| ≤ 1 := by
    rw [show (∑ j : Fin (min k m + 1), |α k j|) = ∑ j : Fin (min k m + 1), α k j from
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hmin.nonneg j), hmin.isProbDist.sum_eq_one]
  exact ⟨hmin.isAffineWeight, hl1, by simpa using hmin.formNorm_affineComb_le_zero, hstep⟩

end DepthMRLinearCore

section DepthMConvergenceAndRootRates

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace IsAndersonTrajectory

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $u_k \in \overline{B}(u^*, r)$. -/
theorem mem_closedBall_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) (k : ℕ) :
    u k ∈ Metric.closedBall uStar r :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).1 k

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $\|w(u_k)\| \le \|w(u_0)\|$. -/
theorem norm_andersonResidual_le_zero_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) (k : ℕ) :
    ‖andersonResidual G (u k)‖ ≤ ‖andersonResidual G (u 0)‖ :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.1 k

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $u_k \to u^*$. -/
theorem tendsto_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    Tendsto u atTop (𝓝 uStar) :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: for $\hat{c} \in (c, 1)$, $\exists C >
0,\, \forall k,\, \|w(u_k)\| \le C \hat{c}^k \|w(u_0)\|$. -/
theorem exists_norm_andersonResidual_le_geom_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k : ℕ, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ k * ‖andersonResidual G (u 0)‖ :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.1 cHat hcHat_gt hcHat_lt

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: for $\varepsilon > 0$, eventually
$(\|w(u_k)\|/\|w(u_0)\|)^{1/k} \le c + \varepsilon$. -/
theorem eventually_root_rate_le_add_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ)) ≤ c + ε :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.2.1 ε hε

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: for $\hat{c} \in (c, 1)$, eventually
$\|w(u_k)\|^{1/k} \le \hat{c}$. -/
theorem eventually_root_rate_le_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∀ᶠ k : ℕ in atTop, ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ cHat :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.2.2.1 cHat hcHat_gt hcHat_lt

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $(\|w(u_k)\|/\|w(u_0)\|)^{1/k}$ is
eventually bounded above (`IsBoundedUnder`). -/
theorem isBoundedUnder_root_rate_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.2.2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $(\|w(u_k)\|/\|w(u_0)\|)^{1/k}$ is
co-bounded below (`IsCoboundedUnder`). -/
theorem isCoboundedUnder_root_rate_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.2.2.2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $M_\alpha \ge 1$, $G(u^*) = u^*$ with $c$-Lipschitz
differentiable $G$ ($a$-Lipschitz `fderiv`) on $\overline{B}(u^*, r)$, and an undamped ($\beta =
1$) `IsAndersonTrajectory` (`innerₗ`) with $\sum_j |\alpha_{k,j}| \le M_\alpha$ ($k \ge 1$) and
$u_0 \in \overline{B}(u^*, \delta_1(r, c, a, M_\alpha))$: $\limsup_{k \to \infty}
(\|w(u_k)\|/\|w(u_0)\|)^{1/k} \le c$. -/
theorem limsup_root_rate_le_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k, Fin (min k m + 1) → ℝ} (hTraj : IsAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α)
    {uStar : H} (hFix : G uStar = uStar) {r c a Mα : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ a) (hMα : 1 ≤ Mα) (hLipG : ∀ x ∈ Metric.closedBall uStar r,
      ∀ y ∈ Metric.closedBall uStar r, ‖G x - G y‖ ≤ c * ‖x - y‖)
    (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖) (hWeights : ∀ k, 1 ≤ k → ∑ j, |α k j| ≤ Mα)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a Mα)) :
    limsup (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  (andersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩ hMα
    hWeights hu0).2.2.2.2.2.2.2.2

end IsAndersonTrajectory

namespace IsSimplexAndersonTrajectory

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $u_k \in \overline{B}(u^*, r)$. -/
theorem mem_closedBall_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) (k : ℕ) :
    u k ∈ Metric.closedBall uStar r :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).1 k

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $\|w(u_k)\| \le \|w(u_0)\|$. -/
theorem norm_andersonResidual_le_zero_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) (k : ℕ) :
    ‖andersonResidual G (u k)‖ ≤ ‖andersonResidual G (u 0)‖ :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.1 k

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $u_k \to u^*$. -/
theorem tendsto_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H} {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    Tendsto u atTop (𝓝 uStar) :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: for $\hat{c} \in (c, 1)$, $\exists C > 0,\, \forall k,\, \|w(u_k)\| \le C \hat{c}^k
\|w(u_0)\|$. -/
theorem exists_norm_andersonResidual_le_geom_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∃ C > 0, ∀ k : ℕ, ‖andersonResidual G (u k)‖ ≤ C * cHat ^ k * ‖andersonResidual G (u 0)‖ :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.1 cHat hcHat_gt hcHat_lt

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: for $\varepsilon > 0$, eventually $(\|w(u_k)\|/\|w(u_0)\|)^{1/k} \le c + \varepsilon$. -/
theorem eventually_root_rate_le_add_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ)) ≤ c + ε :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.2.1 ε hε

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: for $\hat{c} \in (c, 1)$, eventually $\|w(u_k)\|^{1/k} \le \hat{c}$. -/
theorem eventually_root_rate_le_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1))
    {cHat : ℝ} (hcHat_gt : c < cHat) (hcHat_lt : cHat < 1) :
    ∀ᶠ k : ℕ in atTop, ‖andersonResidual G (u k)‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ cHat :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.2.2.1 cHat hcHat_gt hcHat_lt

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $(\|w(u_k)\|/\|w(u_0)\|)^{1/k}$ is eventually bounded above (`IsBoundedUnder`). -/
theorem isBoundedUnder_root_rate_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.2.2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $(\|w(u_k)\|/\|w(u_0)\|)^{1/k}$ is co-bounded below (`IsCoboundedUnder`). -/
theorem isCoboundedUnder_root_rate_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.2.2.2.2.1

/-- For $r > 0$, $0 \le c < 1$, $a \ge 0$, $G(u^*) = u^*$ with $c$-Lipschitz $G$ and
$a$-Lipschitz `fderiv` on $\overline{B}(u^*, r)$, and an undamped ($\beta = 1$)
`IsSimplexAndersonTrajectory` (`innerₗ`) starting at $u_0 \in \overline{B}(u^*, \delta_1(r, c, a,
1))$: $\limsup_{k \to \infty} (\|w(u_k)\|/\|w(u_0)\|)^{1/k} \le c$. -/
theorem limsup_root_rate_le_of_c11 {m : ℕ} {G : H → H} {u : ℕ → H}
    {α : ∀ k : ℕ, Fin (min k m + 1) → ℝ}
    (hTraj : IsSimplexAndersonTrajectory (innerₗ H) G m (fun _ ↦ 1) u α) {uStar : H}
    (hFix : G uStar = uStar) {r c a : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc1 : c < 1) (ha : 0 ≤ a)
    (hLipG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖G x - G y‖ ≤ c * ‖x - y‖) (hDiffG : ∀ z ∈ Metric.closedBall uStar r, DifferentiableAt ℝ G z)
    (hLipDG : ∀ x ∈ Metric.closedBall uStar r, ∀ y ∈ Metric.closedBall uStar r,
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ a * ‖x - y‖)
    (hu0 : u 0 ∈ Metric.closedBall uStar (andersonC11Radius r c a 1)) :
    limsup (fun k : ℕ ↦
      (‖andersonResidual G (u k)‖ / ‖andersonResidual G (u 0)‖) ^ ((1 : ℝ) / (k : ℝ))) atTop ≤ c :=
  (simplexAndersonTrajectory_c11_bundle hTraj ⟨hFix, hr, hc0, hc1, ha, hLipG, hDiffG, hLipDG⟩
    hu0).2.2.2.2.2.2.2.2

end IsSimplexAndersonTrajectory

end DepthMConvergenceAndRootRates
