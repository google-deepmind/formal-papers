module

public import PaperLib.NumericalAnalysis.Approximation.BezierSubdivision.Bivariate
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Dyadic Subdivision Hierarchies and Uniform Control-Net Convergence

Dyadic interval and box subdivisions, quadtree refinement compatibility, domain covering,
uniform control-net convergence, exact positivity characterization, and sharpness witnesses for
univariate and bivariate Bézier representations:

- **Dyadic endpoints, intervals, cells, curves, and patches**: `PaperLib.Bezier.dyadicLeft`,
  `PaperLib.Bezier.dyadicRight`, `PaperLib.Bezier.dyadicInterval`, `PaperLib.Bezier.dyadicCurve`,
  `PaperLib.Bezier.dyadicCell`, `PaperLib.Bezier.dyadicPatch`, endpoint bounds, reparametrization
  identities, and `[0, 1]`/`[0, 1]^2` inclusions.
- **Quadtree refinement and domain covering**: base-level normalization
  (`PaperLib.Bezier.dyadicPatch_zero`, `PaperLib.Bezier.dyadicCell_zero`), quadtree midpoint
  recursion (`PaperLib.Bezier.dyadicPatch_quadtree_step`), and closed dyadic covering
  (`PaperLib.Bezier.exists_mem_dyadicInterval`, `PaperLib.Bezier.iUnion_dyadicCell_eq`).
- **Uniform convergence and positivity characterization**: uniform convergence of dyadic control
  nets (`PaperLib.Bezier.tendsto_dyadicPatch_uniform`), quantitative lower bounds
  (`PaperLib.Bezier.dyadicPatch_ge_half_of_pos`), and exact positivity equivalence
  (`PaperLib.Bezier.forall_patch_pos_iff_exists_level_pos`).
- **Sharpness witnesses**: positive quadratic curve with negative initial coefficient
  (`PaperLib.Bezier.exists_pos_curve_neg_coeff_becomes_pos`) and touch-zero curve failing strict
  positivity at every dyadic level (`PaperLib.Bezier.exists_touch_zero_curve_nonpos_all_levels`).

## Main definitions

- `PaperLib.Bezier.dyadicLeft`, `PaperLib.Bezier.dyadicRight`, `PaperLib.Bezier.dyadicInterval`
- `PaperLib.Bezier.dyadicCurve`, `PaperLib.Bezier.dyadicCell`, `PaperLib.Bezier.dyadicPatch`

## Main results

- `PaperLib.Bezier.dyadicLeft_nonneg`, `PaperLib.Bezier.dyadicRight_sub_dyadicLeft`,
  `PaperLib.Bezier.dyadicRight_le_one`, `PaperLib.Bezier.dyadicInterval_subset_Icc`,
  `PaperLib.Bezier.curve_dyadicCurve`, `PaperLib.Bezier.dyadicCell_subset_Icc`,
  `PaperLib.Bezier.patch_dyadicPatch`
- `PaperLib.Bezier.dyadicPatch_zero`, `PaperLib.Bezier.dyadicCell_zero`,
  `PaperLib.Bezier.dyadicPatch_quadtree_step`, `PaperLib.Bezier.exists_mem_dyadicInterval`,
  `PaperLib.Bezier.iUnion_dyadicCell_eq`
- `PaperLib.Bezier.tendsto_dyadicPatch_uniform`, `PaperLib.Bezier.dyadicPatch_ge_half_of_pos`,
  `PaperLib.Bezier.forall_patch_pos_iff_exists_level_pos`
- `PaperLib.Bezier.exists_pos_curve_neg_coeff_becomes_pos`,
  `PaperLib.Bezier.exists_touch_zero_curve_nonpos_all_levels`

## References

- R. T. Farouki and C. A. Neff, *On the numerical condition of Bernstein–Bézier subdivision
  processes*, Mathematics of Computation **55** (1990), 637–647.
  DOI: `10.1090/s0025-5718-1990-1035933-0`.
- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419. DOI: `10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978. DOI: `10.1007/978-1-4612-6333-3`.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, 1993. DOI: `10.1007/978-3-662-02888-9`.
* Jia-Xuan Li, Ying-Ying Yu, Ya-Shu Liu, Xin Li, Ye Ji, et al., *Bijectivity analysis of
  rational T-spline surfaces via Bernstein representations*, arXiv:2608.09838 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Bezier

section DyadicSubdivision

/-- Left dyadic endpoint $a_{\ell,k} = k \cdot 2^{-\ell}$ at subdivision level $\ell$ and index
$k$. -/
noncomputable def dyadicLeft (ℓ k : ℕ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))

/-- Definitional unfolding of `PaperLib.Bezier.dyadicLeft`. -/
theorem dyadicLeft_def (ℓ : ℕ) :
    dyadicLeft ℓ = fun k : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

@[simp, grind =]
theorem dyadicLeft_apply (ℓ k : ℕ) :
    dyadicLeft ℓ k = (k : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

/-- Right dyadic endpoint $b_{\ell,k} = (k + 1) \cdot 2^{-\ell}$ at subdivision level $\ell$ and
index $k$. -/
noncomputable def dyadicRight (ℓ k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))

/-- Definitional unfolding of `PaperLib.Bezier.dyadicRight`. -/
theorem dyadicRight_def (ℓ : ℕ) :
    dyadicRight ℓ = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

@[simp, grind =]
theorem dyadicRight_apply (ℓ k : ℕ) :
    dyadicRight ℓ k = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

private lemma two_zpow_nonneg (z : ℤ) : (0 : ℝ) ≤ (2 : ℝ) ^ z :=
  zpow_nonneg (by norm_num) z

private lemma two_pow_pos (ℓ : ℕ) : (0 : ℝ) < (2 : ℝ) ^ ℓ :=
  pow_pos (by norm_num) ℓ

/-- Nonnegativity of every left dyadic endpoint $a_{\ell,k} \ge 0$. -/
theorem dyadicLeft_nonneg (ℓ k : ℕ) : 0 ≤ dyadicLeft ℓ k := by
  rw [dyadicLeft_apply]
  exact mul_nonneg (Nat.cast_nonneg k) (two_zpow_nonneg _)

/-- Length of the level-$\ell$ dyadic interval: $b_{\ell,k} - a_{\ell,k} = 2^{-\ell}$. -/
theorem dyadicRight_sub_dyadicLeft (ℓ k : ℕ) :
    dyadicRight ℓ k - dyadicLeft ℓ k = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  rw [dyadicRight_apply, dyadicLeft_apply]
  push_cast
  ring

private lemma dyadicLeft_le_dyadicRight (ℓ k : ℕ) : dyadicLeft ℓ k ≤ dyadicRight ℓ k := by
  have hdiff : 0 ≤ dyadicRight ℓ k - dyadicLeft ℓ k := by
    rw [dyadicRight_sub_dyadicLeft]
    exact two_zpow_nonneg _
  linarith

/-- Upper bound $b_{\ell,k} \le 1$ whenever $k < 2^\ell$. -/
theorem dyadicRight_le_one {ℓ k : ℕ} (hk : k < 2 ^ ℓ) : dyadicRight ℓ k ≤ 1 := by
  rw [dyadicRight_apply]
  have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℤ) := by
    exact_mod_cast hk
  calc
    ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
      ≤ (2 : ℝ) ^ (ℓ : ℤ) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
        mul_le_mul_of_nonneg_right hpow (two_zpow_nonneg _)
    _ = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]

/-- Closed dyadic subinterval $I_{\ell,k} = [a_{\ell,k}, b_{\ell,k}]$. -/
noncomputable def dyadicInterval (ℓ k : ℕ) : Set ℝ :=
  Set.Icc (dyadicLeft ℓ k) (dyadicRight ℓ k)

/-- Definitional unfolding of `PaperLib.Bezier.dyadicInterval`. -/
theorem dyadicInterval_def (ℓ : ℕ) :
    dyadicInterval ℓ = fun k : ℕ ↦ Set.Icc (dyadicLeft ℓ k) (dyadicRight ℓ k) := by rfl

@[simp, grind =]
theorem dyadicInterval_apply (ℓ k : ℕ) :
    dyadicInterval ℓ k = Set.Icc (dyadicLeft ℓ k) (dyadicRight ℓ k) := by rfl

/-- Inclusion $I_{\ell,k} \subseteq [0, 1]$ whenever $k < 2^\ell$. -/
theorem dyadicInterval_subset_Icc {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    dyadicInterval ℓ k ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicInterval_apply]
  exact Set.Icc_subset_Icc (dyadicLeft_nonneg ℓ k) (dyadicRight_le_one hk)

/-- Level-$\ell$ univariate dyadic control tuple $c^{\ell,k} = c^{[a_{\ell,k}, b_{\ell,k}]}$. -/
noncomputable def dyadicCurve {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ℓ k : ℕ) : Fin (m + 1) → E :=
  restrictInterval c (dyadicLeft ℓ k) (dyadicRight ℓ k)

/-- Definitional unfolding of `PaperLib.Bezier.dyadicCurve`. -/
theorem dyadicCurve_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ℓ k : ℕ) :
    dyadicCurve c ℓ k = restrictInterval c (dyadicLeft ℓ k) (dyadicRight ℓ k) := by rfl

@[simp, grind =]
theorem dyadicCurve_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ℓ k : ℕ) (r : Fin (m + 1)) :
    dyadicCurve c ℓ k r = restrictInterval c (dyadicLeft ℓ k) (dyadicRight ℓ k) r := by rfl

/-- Reparametrization of a univariate dyadic control tuple:
$\mathcal{P}_{c^{\ell,k}}(s) = \mathcal{P}_c((1 - s) a_{\ell,k} + s b_{\ell,k})$. -/
theorem curve_dyadicCurve {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ℓ k : ℕ) (s : ℝ) :
    curve (dyadicCurve c ℓ k) s = curve c ((1 - s) * dyadicLeft ℓ k + s * dyadicRight ℓ k) := by
  rw [dyadicCurve_def, curve_restrictInterval]

/-- Dyadic cell $Q_{\ell,\alpha} = I_{\ell,\alpha_1} \times I_{\ell,\alpha_2} \subseteq
\mathbb{R}^2$. -/
noncomputable def dyadicCell (ℓ α₁ α₂ : ℕ) : Set (ℝ × ℝ) :=
  dyadicInterval ℓ α₁ ×ˢ dyadicInterval ℓ α₂

/-- Definitional unfolding of `PaperLib.Bezier.dyadicCell`. -/
theorem dyadicCell_def (ℓ α₁ : ℕ) :
    dyadicCell ℓ α₁ = fun α₂ : ℕ ↦ dyadicInterval ℓ α₁ ×ˢ dyadicInterval ℓ α₂ := by rfl

@[simp, grind =]
theorem dyadicCell_apply (ℓ α₁ α₂ : ℕ) :
    dyadicCell ℓ α₁ α₂ = dyadicInterval ℓ α₁ ×ˢ dyadicInterval ℓ α₂ := by rfl

/-- Inclusion $Q_{\ell,\alpha} \subseteq [0, 1]^2$ whenever $\alpha_1, \alpha_2 < 2^\ell$. -/
theorem dyadicCell_subset_Icc {ℓ α₁ α₂ : ℕ} (h₁ : α₁ < 2 ^ ℓ) (h₂ : α₂ < 2 ^ ℓ) :
    dyadicCell ℓ α₁ α₂ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicCell_apply]
  exact Set.prod_mono (dyadicInterval_subset_Icc h₁) (dyadicInterval_subset_Icc h₂)

/-- Level-$\ell$ bivariate dyadic control net
$C^{\ell,\alpha} = C^{[a_{\ell,\alpha_1}, b_{\ell,\alpha_1}] \times [a_{\ell,\alpha_2},
b_{\ell,\alpha_2}]}$. -/
noncomputable def dyadicPatch {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ℓ α₁ α₂ : ℕ) : Fin (m + 1) → Fin (n + 1) → E :=
  restrictBox C (dyadicLeft ℓ α₁) (dyadicRight ℓ α₁) (dyadicLeft ℓ α₂) (dyadicRight ℓ α₂)

/-- Definitional unfolding of `PaperLib.Bezier.dyadicPatch`. -/
theorem dyadicPatch_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ℓ α₁ α₂ : ℕ) :
    dyadicPatch C ℓ α₁ α₂ =
      restrictBox C (dyadicLeft ℓ α₁) (dyadicRight ℓ α₁)
        (dyadicLeft ℓ α₂) (dyadicRight ℓ α₂) := by rfl

@[simp, grind =]
theorem dyadicPatch_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ℓ α₁ α₂ : ℕ)
    (r : Fin (m + 1)) (s : Fin (n + 1)) :
    dyadicPatch C ℓ α₁ α₂ r s =
      restrictBox C (dyadicLeft ℓ α₁) (dyadicRight ℓ α₁)
        (dyadicLeft ℓ α₂) (dyadicRight ℓ α₂) r s := by rfl

/-- Box reparametrization for a bivariate dyadic control net:
$\mathcal{S}_{C^{\ell,\alpha}}(\xi, \eta) =
\mathcal{S}_C((1 - \xi) a_{\ell,\alpha_1} + \xi b_{\ell,\alpha_1},\,
(1 - \eta) a_{\ell,\alpha_2} + \eta b_{\ell,\alpha_2})$. -/
theorem patch_dyadicPatch {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ℓ α₁ α₂ : ℕ) (ξ η : ℝ) :
    patch (dyadicPatch C ℓ α₁ α₂) ξ η =
      patch C ((1 - ξ) * dyadicLeft ℓ α₁ + ξ * dyadicRight ℓ α₁)
        ((1 - η) * dyadicLeft ℓ α₂ + η * dyadicRight ℓ α₂) := by
  rw [dyadicPatch_def, patch_restrictBox]

end DyadicSubdivision

section Quadtree

/-- Base-level dyadic control net identity $C^{0,(0,0)} = C$. -/
theorem dyadicPatch_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) :
    dyadicPatch C 0 0 0 = C := by
  rw [dyadicPatch_def]
  simp only [dyadicLeft_apply, dyadicRight_apply, Nat.zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, neg_zero, zpow_zero]
  exact restrictBox_zero_one C

/-- Base-level dyadic cell identity $Q_{0,(0,0)} = [0, 1]^2$. -/
theorem dyadicCell_zero :
    dyadicCell 0 0 0 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicCell_apply, dyadicInterval_apply]
  simp only [dyadicLeft_apply, dyadicRight_apply, Nat.zero_add, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, neg_zero, zpow_zero]

private lemma zpow_neg_nat_succ (ℓ : ℕ) :
    (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(ℓ : ℤ)) * (1 / 2) := by
  have hexp : (-((ℓ + 1 : ℕ) : ℤ)) = -(ℓ : ℤ) + (-1 : ℤ) := by omega
  rw [hexp, zpow_add₀ (by norm_num)]
  norm_num

private lemma dyadicLeft_quadtree (ℓ α : ℕ) (δ : Bool) :
    (1 - (if δ then (1 : ℝ) / 2 else 0)) * dyadicLeft ℓ α +
        (if δ then (1 : ℝ) / 2 else 0) * dyadicRight ℓ α =
      dyadicLeft (ℓ + 1) (2 * α + if δ then 1 else 0) := by
  rw [dyadicLeft_apply, dyadicRight_apply, dyadicLeft_apply, zpow_neg_nat_succ]
  cases δ
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

private lemma dyadicRight_quadtree (ℓ α : ℕ) (δ : Bool) :
    (1 - (if δ then (1 : ℝ) else 1 / 2)) * dyadicLeft ℓ α +
        (if δ then (1 : ℝ) else 1 / 2) * dyadicRight ℓ α =
      dyadicRight (ℓ + 1) (2 * α + if δ then 1 else 0) := by
  rw [dyadicLeft_apply, dyadicRight_apply, dyadicRight_apply, zpow_neg_nat_succ]
  cases δ
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  · simp only [↓reduceIte, sub_self, zero_mul, one_mul, zero_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring

/-- Quadtree midpoint refinement compatibility for bivariate dyadic control nets. -/
theorem dyadicPatch_quadtree_step {E : Type*} [AddCommMonoid E] [Module ℝ E] {m n : ℕ}
    (C : Fin (m + 1) → Fin (n + 1) → E) (ℓ α₁ α₂ : ℕ) (δ₁ δ₂ : Bool) :
    restrictBox (dyadicPatch C ℓ α₁ α₂)
      (if δ₁ then 1 / 2 else 0) (if δ₁ then 1 else 1 / 2)
      (if δ₂ then 1 / 2 else 0) (if δ₂ then 1 else 1 / 2) =
      dyadicPatch C (ℓ + 1) (2 * α₁ + if δ₁ then 1 else 0) (2 * α₂ + if δ₂ then 1 else 0) := by
  rw [dyadicPatch_def, dyadicPatch_def, restrictBox_restrictBox,
    dyadicLeft_quadtree, dyadicRight_quadtree, dyadicLeft_quadtree, dyadicRight_quadtree]

/-- Every point $t \in [0, 1]$ belongs to some level-$\ell$ dyadic subinterval $I_{\ell,k}$ with
$k < 2^\ell$. -/
theorem exists_mem_dyadicInterval (ℓ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < 2 ^ ℓ, t ∈ dyadicInterval ℓ k := by
  rcases Set.mem_Icc.mp ht with ⟨ht0, ht1⟩
  by_cases ht_eq : t = 1
  · subst ht_eq
    have hpow_pos : 0 < 2 ^ ℓ := pow_pos (by norm_num) ℓ
    refine ⟨2 ^ ℓ - 1, Nat.sub_lt hpow_pos Nat.one_pos, ?_⟩
    rw [dyadicInterval_apply, Set.mem_Icc, dyadicLeft_apply, dyadicRight_apply]
    have hsucc : ((2 ^ ℓ - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ : ℤ) := by
      rw [Nat.sub_add_cancel hpow_pos]
      norm_cast
    have hle : ((2 ^ ℓ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℤ) := by
      have : 2 ^ ℓ - 1 ≤ 2 ^ ℓ := Nat.sub_le _ _
      exact_mod_cast this
    have hmul_one : (2 : ℝ) ^ (ℓ : ℤ) * (2 : ℝ) ^ (-(ℓ : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    refine ⟨?_, ?_⟩
    · calc
        ((2 ^ ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
          ≤ (2 : ℝ) ^ (ℓ : ℤ) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
            mul_le_mul_of_nonneg_right hle (two_zpow_nonneg _)
        _ = 1 := hmul_one
    · rw [hsucc, hmul_one]
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    let k : ℕ := Nat.floor (t * (2 : ℝ) ^ ℓ)
    have hprod_nonneg : 0 ≤ t * (2 : ℝ) ^ ℓ := mul_nonneg ht0 (two_pow_pos ℓ).le
    have hk_lt : k < 2 ^ ℓ := by
      refine (Nat.floor_lt hprod_nonneg).mpr ?_
      have hlt : t * (2 : ℝ) ^ ℓ < 1 * (2 : ℝ) ^ ℓ :=
        mul_lt_mul_of_pos_right ht_lt (two_pow_pos ℓ)
      simpa using hlt
    refine ⟨k, hk_lt, ?_⟩
    rw [dyadicInterval_apply, Set.mem_Icc, dyadicLeft_apply, dyadicRight_apply]
    have hk_le : (k : ℝ) ≤ t * (2 : ℝ) ^ ℓ := Nat.floor_le hprod_nonneg
    have hk_gt : t * (2 : ℝ) ^ ℓ < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hinv : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℤ)) = 1 := by
      rw [show (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ : ℤ) by norm_cast,
        ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    refine ⟨?_, ?_⟩
    · calc
        (k : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
          ≤ (t * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
            mul_le_mul_of_nonneg_right hk_le (two_zpow_nonneg _)
        _ = t * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℤ))) := by ring
        _ = t := by rw [hinv, mul_one]
    · calc
        t = t * ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(ℓ : ℤ))) := by rw [hinv, mul_one]
        _ = (t * (2 : ℝ) ^ ℓ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
            mul_le_mul_of_nonneg_right hk_gt.le (two_zpow_nonneg _)

/-- Closed covering of $[0, 1]^2$ by the $2^\ell \times 2^\ell$ level-$\ell$ dyadic cells. -/
theorem iUnion_dyadicCell_eq (ℓ : ℕ) :
    (⋃ α : Fin (2 ^ ℓ) × Fin (2 ^ ℓ), dyadicCell ℓ α.1.val α.2.val) =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨ξ, η⟩
  simp only [Set.mem_iUnion, Prod.exists, Set.mem_prod]
  refine ⟨fun ⟨α₁, α₂, hmem⟩ ↦ ?_, fun ⟨hξ, hη⟩ ↦ ?_⟩
  · exact Set.mem_prod.mp (dyadicCell_subset_Icc α₁.isLt α₂.isLt hmem)
  · obtain ⟨α₁, hα₁, hξmem⟩ := exists_mem_dyadicInterval ℓ hξ
    obtain ⟨α₂, hα₂, hηmem⟩ := exists_mem_dyadicInterval ℓ hη
    refine ⟨⟨α₁, hα₁⟩, ⟨α₂, hα₂⟩, ?_⟩
    rw [dyadicCell_apply]
    exact Set.mk_mem_prod hξmem hηmem

end Quadtree

section ControlConvergence

/-- Uniform convergence of bivariate dyadic control nets to the Bézier patch over $[0, 1]^2$. -/
theorem tendsto_dyadicPatch_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (C : Fin (m + 1) → Fin (n + 1) → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
      ∀ (r : Fin (m + 1)) (s : Fin (n + 1)) (ξ η : ℝ),
        (ξ, η) ∈ dyadicCell ℓ α₁ α₂ → ‖dyadicPatch C ℓ α₁ α₂ r s - patch C ξ η‖ < ε := by
  let K₁ : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let K₂ : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let K : Set ((Fin m → ℝ) × (Fin n → ℝ)) := K₁ ×ˢ K₂
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hunif : UniformContinuousOn (Function.uncurry (bivariateBlossom C)) K :=
    hK.uniformContinuousOn_of_continuous (continuous_bivariateBlossom C).continuousOn
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_one_div_lt hδ
  have hpow_lt : (2 : ℝ) ^ (-(ℓ₀ : ℤ)) < δ := by
    have hnat : (ℓ₀ + 1 : ℕ) ≤ 2 ^ ℓ₀ := Nat.lt_two_pow_self
    have hreal : (ℓ₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ₀ : ℤ) := by exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ (-(ℓ₀ : ℤ)) ≤ 1 / ((ℓ₀ : ℝ) + 1) := by
      rw [zpow_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg ℓ₀) zero_lt_one)
        hreal
    exact lt_of_le_of_lt hdiv hℓ₀
  refine ⟨ℓ₀, fun ℓ hℓ α₁ hα₁ α₂ hα₂ r s ξ η hmem ↦ ?_⟩
  have hcell : (ξ, η) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    dyadicCell_subset_Icc hα₁ hα₂ hmem
  rcases Set.mem_prod.mp hmem with ⟨hξ_int, hη_int⟩
  rcases Set.mem_prod.mp hcell with ⟨hξ_icc, hη_icc⟩
  rw [dyadicInterval_apply, Set.mem_Icc] at hξ_int hη_int
  let u : Fin m → ℝ := endpointPolarArg m r (dyadicLeft ℓ α₁) (dyadicRight ℓ α₁)
  let v : Fin n → ℝ := endpointPolarArg n s (dyadicLeft ℓ α₂) (dyadicRight ℓ α₂)
  have hu_mem : u ∈ K₁ := fun i _ ↦ by
    dsimp only [u]
    rw [endpointPolarArg_apply]
    split_ifs
    · exact dyadicInterval_subset_Icc hα₁ ⟨le_rfl, dyadicLeft_le_dyadicRight ℓ α₁⟩
    · exact dyadicInterval_subset_Icc hα₁ ⟨dyadicLeft_le_dyadicRight ℓ α₁, le_rfl⟩
  have hv_mem : v ∈ K₂ := fun j _ ↦ by
    dsimp only [v]
    rw [endpointPolarArg_apply]
    split_ifs
    · exact dyadicInterval_subset_Icc hα₂ ⟨le_rfl, dyadicLeft_le_dyadicRight ℓ α₂⟩
    · exact dyadicInterval_subset_Icc hα₂ ⟨dyadicLeft_le_dyadicRight ℓ α₂, le_rfl⟩
  have hξ_mem : (fun _ : Fin m ↦ ξ) ∈ K₁ := fun _ _ ↦ hξ_icc
  have hη_mem : (fun _ : Fin n ↦ η) ∈ K₂ := fun _ _ ↦ hη_icc
  have hpow_le : (2 : ℝ) ^ (-(ℓ : ℤ)) < δ := by
    have hle : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (2 : ℝ) ^ (-(ℓ₀ : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt hle hpow_lt
  have hdist_u : dist u (fun _ : Fin m ↦ ξ) < δ := by
    refine (dist_pi_lt_iff hδ).mpr fun i ↦ ?_
    dsimp only [u]
    rw [Real.dist_eq, endpointPolarArg_apply]
    split_ifs
    · rw [abs_sub_lt_iff]
      refine ⟨?_, ?_⟩ <;> linarith [dyadicRight_sub_dyadicLeft ℓ α₁]
    · rw [abs_sub_lt_iff]
      refine ⟨?_, ?_⟩ <;> linarith [dyadicRight_sub_dyadicLeft ℓ α₁]
  have hdist_v : dist v (fun _ : Fin n ↦ η) < δ := by
    refine (dist_pi_lt_iff hδ).mpr fun j ↦ ?_
    dsimp only [v]
    rw [Real.dist_eq, endpointPolarArg_apply]
    split_ifs
    · rw [abs_sub_lt_iff]
      refine ⟨?_, ?_⟩ <;> linarith [dyadicRight_sub_dyadicLeft ℓ α₂]
    · rw [abs_sub_lt_iff]
      refine ⟨?_, ?_⟩ <;> linarith [dyadicRight_sub_dyadicLeft ℓ α₂]
  have hdist_pair : dist (u, v) (fun _ : Fin m ↦ ξ, fun _ : Fin n ↦ η) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hdist_u hdist_v
  have hres := hδ_unif (u, v) (Set.mk_mem_prod hu_mem hv_mem)
    (fun _ ↦ ξ, fun _ ↦ η) (Set.mk_mem_prod hξ_mem hη_mem) hdist_pair
  simp only [Function.uncurry_apply_pair, dist_eq_norm] at hres
  rw [bivariateBlossom_const_diag] at hres
  rw [dyadicPatch_apply, restrictBox_apply]
  exact hres

/-- Quantitative lower-bound propagation for strictly positive scalar Bézier patches. -/
theorem dyadicPatch_ge_half_of_pos {m n : ℕ} (D : Fin (m + 1) → Fin (n + 1) → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hD : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, ρ ≤ patch D ξ η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
      ∀ (r : Fin (m + 1)) (s : Fin (n + 1)), ρ / 2 ≤ dyadicPatch D ℓ α₁ α₂ r s := by
  obtain ⟨ℓ₀, hℓ₀⟩ := tendsto_dyadicPatch_uniform D (half_pos hρ)
  refine ⟨ℓ₀, fun ℓ hℓ α₁ hα₁ α₂ hα₂ r s ↦ ?_⟩
  have hpt : (dyadicLeft ℓ α₁, dyadicLeft ℓ α₂) ∈ dyadicCell ℓ α₁ α₂ := by
    rw [dyadicCell_apply, dyadicInterval_apply, dyadicInterval_apply]
    exact Set.mk_mem_prod ⟨le_rfl, dyadicLeft_le_dyadicRight ℓ α₁⟩
      ⟨le_rfl, dyadicLeft_le_dyadicRight ℓ α₂⟩
  have hIcc := Set.mem_prod.mp (dyadicCell_subset_Icc hα₁ hα₂ hpt)
  have hbound := hℓ₀ ℓ hℓ α₁ hα₁ α₂ hα₂ r s (dyadicLeft ℓ α₁) (dyadicLeft ℓ α₂) hpt
  rw [Real.norm_eq_abs, abs_sub_lt_iff] at hbound
  linarith [hD (dyadicLeft ℓ α₁) hIcc.1 (dyadicLeft ℓ α₂) hIcc.2]

/-- Exact equivalence between strict positivity of a scalar Bézier patch on $[0, 1]^2$ and strict
positivity of all dyadic control-net entries at some subdivision level. -/
theorem forall_patch_pos_iff_exists_level_pos {m n : ℕ} (D : Fin (m + 1) → Fin (n + 1) → ℝ) :
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1, 0 < patch D ξ η) ↔
      ∃ ℓ : ℕ, ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ,
        ∀ (r : Fin (m + 1)) (s : Fin (n + 1)), 0 < dyadicPatch D ℓ α₁ α₂ r s := by
  refine ⟨fun hpos ↦ ?_, fun ⟨ℓ, hℓ⟩ ξ hξ η hη ↦ ?_⟩
  · let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_ne : K.Nonempty := ⟨(0, 0), Set.mk_mem_prod (by simp) (by simp)⟩
    obtain ⟨p, hp_mem, hp_min⟩ :=
      hK_cpt.exists_isMinOn hK_ne (continuous_patch D).continuousOn
    rcases Set.mem_prod.mp hp_mem with ⟨hp1, hp2⟩
    have hρ : 0 < patch D p.1 p.2 := hpos p.1 hp1 p.2 hp2
    have hle : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ∀ η ∈ Set.Icc (0 : ℝ) 1,
        patch D p.1 p.2 ≤ patch D ξ η := fun ξ hξ η hη ↦
      hp_min (Set.mk_mem_prod hξ hη)
    obtain ⟨ℓ₀, hℓ₀⟩ := dyadicPatch_ge_half_of_pos D hρ hle
    refine ⟨ℓ₀, fun α₁ hα₁ α₂ hα₂ r s ↦ ?_⟩
    exact lt_of_lt_of_le (half_pos hρ) (hℓ₀ ℓ₀ le_rfl α₁ hα₁ α₂ hα₂ r s)
  · obtain ⟨α₁, hα₁, hξmem⟩ := exists_mem_dyadicInterval ℓ hξ
    obtain ⟨α₂, hα₂, hηmem⟩ := exists_mem_dyadicInterval ℓ hη
    rw [dyadicInterval_apply, Set.mem_Icc] at hξmem hηmem
    let ξt : ℝ := (ξ - dyadicLeft ℓ α₁) * (2 : ℝ) ^ (ℓ : ℤ)
    let ηt : ℝ := (η - dyadicLeft ℓ α₂) * (2 : ℝ) ^ (ℓ : ℤ)
    have hinv : (2 : ℝ) ^ (ℓ : ℤ) * (2 : ℝ) ^ (-(ℓ : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    have hξt_mem : ξt ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (sub_nonneg.mpr hξmem.1) (two_zpow_nonneg _), ?_⟩
      calc
        ξt ≤ (dyadicRight ℓ α₁ - dyadicLeft ℓ α₁) * (2 : ℝ) ^ (ℓ : ℤ) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hξmem.2 _) (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ (ℓ : ℤ) := by rw [dyadicRight_sub_dyadicLeft]
        _ = 1 := by rw [mul_comm, hinv]
    have hηt_mem : ηt ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (sub_nonneg.mpr hηmem.1) (two_zpow_nonneg _), ?_⟩
      calc
        ηt ≤ (dyadicRight ℓ α₂ - dyadicLeft ℓ α₂) * (2 : ℝ) ^ (ℓ : ℤ) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hηmem.2 _) (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ (ℓ : ℤ) := by rw [dyadicRight_sub_dyadicLeft]
        _ = 1 := by rw [mul_comm, hinv]
    have hξ_rep : (1 - ξt) * dyadicLeft ℓ α₁ + ξt * dyadicRight ℓ α₁ = ξ := by
      have hsub : (1 - ξt) * dyadicLeft ℓ α₁ + ξt * dyadicRight ℓ α₁ =
          dyadicLeft ℓ α₁ + ξt * (dyadicRight ℓ α₁ - dyadicLeft ℓ α₁) := by ring
      rw [hsub, dyadicRight_sub_dyadicLeft]
      dsimp only [ξt]
      rw [mul_assoc, hinv, mul_one]
      ring
    have hη_rep : (1 - ηt) * dyadicLeft ℓ α₂ + ηt * dyadicRight ℓ α₂ = η := by
      have hsub : (1 - ηt) * dyadicLeft ℓ α₂ + ηt * dyadicRight ℓ α₂ =
          dyadicLeft ℓ α₂ + ηt * (dyadicRight ℓ α₂ - dyadicLeft ℓ α₂) := by ring
      rw [hsub, dyadicRight_sub_dyadicLeft]
      dsimp only [ηt]
      rw [mul_assoc, hinv, mul_one]
      ring
    rw [← hξ_rep, ← hη_rep, ← patch_dyadicPatch, ← bivariateBlossom_const_diag]
    have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
        (Function.uncurry (dyadicPatch D ℓ α₁ α₂)) := by
      rw [Finset.lt_inf'_iff]
      intro ⟨r, s⟩ _
      exact hℓ α₁ hα₁ α₂ hα₂ r s
    exact lt_of_lt_of_le hmin_pos
      (min_le_bivariateBlossom (dyadicPatch D ℓ α₁ α₂) (fun _ ↦ hξt_mem) (fun _ ↦ hηt_mem))

end ControlConvergence

section Sharpness

private lemma bernstein_deg2_eval (t : ℝ) (c : Fin 3 → ℝ) :
    curve c t = (1 - t) ^ 2 * c 0 + 2 * t * (1 - t) * c 1 + t ^ 2 * c 2 := by
  rw [curve_apply, Fin.sum_univ_three]
  simp [bernsteinPolynomial]

private lemma dyadicPatch_const_col {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ℓ α₁ α₂ : ℕ) (r : Fin (m + 1)) (s : Fin 1) :
    dyadicPatch (fun i (_ : Fin 1) ↦ c i) ℓ α₁ α₂ r s = dyadicCurve c ℓ α₁ r := by
  rw [dyadicPatch_def, restrictBox_eq_restrictInterval, dyadicCurve_def]
  have hcol : (fun i : Fin (m + 1) ↦
      restrictInterval (fun (_ : Fin 1) ↦ c i) (dyadicLeft ℓ α₂) (dyadicRight ℓ α₂)) =
      fun i (_ : Fin 1) ↦ c i := by
    ext i j
    rw [restrictInterval_apply, Subsingleton.elim (endpointPolarArg 0 j _ _) (fun _ ↦ 0),
      polarForm_const_diag, curve_const]
  rw [hcol]
  let ev : (Fin 1 → E) →ₗ[ℝ] E :=
    { toFun := fun g ↦ g s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact map_restrictInterval ev (fun i (_ : Fin 1) ↦ c i)
    (dyadicLeft ℓ α₁) (dyadicRight ℓ α₁) r

private lemma patch_const_col {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ}
    (c : Fin (m + 1) → E) (ξ η : ℝ) :
    patch (fun i (_ : Fin 1) ↦ c i) ξ η = curve c ξ := by
  rw [patch_eq_curve_curve]
  simp_rw [curve_const]

/-- A strictly positive quadratic Bézier curve can have a negative level-$0$ Bernstein coefficient,
while a single dyadic subdivision yields strictly positive control tuples. -/
theorem exists_pos_curve_neg_coeff_becomes_pos :
    let d : Fin 3 → ℝ := ![3 / 8, -1 / 8, 3 / 8]
    (∀ t : ℝ, 1 / 8 ≤ curve d t) ∧ d 1 < 0 ∧
      dyadicCurve d 1 0 = ![3 / 8, 1 / 8, 1 / 8] ∧
      dyadicCurve d 1 1 = ![1 / 8, 1 / 8, 3 / 8] ∧
      (∀ k < 2, ∀ r, 0 < dyadicCurve d 1 k r) := by
  intro d
  have hquad : ∀ t : ℝ, 1 / 8 ≤ curve d t := fun t ↦ by
    have hd0 : d 0 = 3 / 8 := rfl
    have hd1 : d 1 = -1 / 8 := rfl
    have hd2 : d 2 = 3 / 8 := rfl
    rw [bernstein_deg2_eval, hd0, hd1, hd2]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hneg : d 1 < 0 := by norm_num [d]
  have hleft : dyadicCurve d 1 0 = ![3 / 8, 1 / 8, 1 / 8] := by
    ext r
    fin_cases r <;>
    · rw [dyadicCurve_apply, restrictInterval_apply, ← deCasteljauEval_eq_polarForm]
      simp only [deCasteljauEval_succ, deCasteljauEval_zero, deCasteljauStep_apply,
        endpointPolarArg_apply, dyadicLeft_apply, dyadicRight_apply]
      norm_num [d]
  have hright : dyadicCurve d 1 1 = ![1 / 8, 1 / 8, 3 / 8] := by
    ext r
    fin_cases r <;>
    · rw [dyadicCurve_apply, restrictInterval_apply, ← deCasteljauEval_eq_polarForm]
      simp only [deCasteljauEval_succ, deCasteljauEval_zero, deCasteljauStep_apply,
        endpointPolarArg_apply, dyadicLeft_apply, dyadicRight_apply]
      norm_num [d]
  have hpos : ∀ k < 2, ∀ r, 0 < dyadicCurve d 1 k r := fun k hk r ↦ by
    rcases k with _ | _ | k
    · rw [hleft]
      fin_cases r <;> norm_num
    · rw [hright]
      fin_cases r <;> norm_num
    · omega
  exact ⟨hquad, hneg, hleft, hright, hpos⟩

/-- A nonnegative quadratic Bézier curve vanishing at an interior point $t = 1/2$ fails strict
positivity of its dyadic control coefficients at every subdivision level. -/
theorem exists_touch_zero_curve_nonpos_all_levels :
    let q : Fin 3 → ℝ := ![1 / 4, -1 / 4, 1 / 4]
    (∀ t : ℝ, 0 ≤ curve q t) ∧ curve q (1 / 2) = 0 ∧
      ∀ ℓ : ℕ, ∃ k < 2 ^ ℓ, ∃ r : Fin 3, dyadicCurve q ℓ k r ≤ 0 := by
  intro q
  have hnonneg : ∀ t : ℝ, 0 ≤ curve q t := fun t ↦ by
    have hq0 : q 0 = 1 / 4 := rfl
    have hq1 : q 1 = -1 / 4 := rfl
    have hq2 : q 2 = 1 / 4 := rfl
    rw [bernstein_deg2_eval, hq0, hq1, hq2]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hzero : curve q (1 / 2) = 0 := by
    have hq0 : q 0 = 1 / 4 := rfl
    have hq1 : q 1 = -1 / 4 := rfl
    have hq2 : q 2 = 1 / 4 := rfl
    rw [bernstein_deg2_eval, hq0, hq1, hq2]
    norm_num
  have hfail : ∀ ℓ : ℕ, ∃ k < 2 ^ ℓ, ∃ r : Fin 3, dyadicCurve q ℓ k r ≤ 0 := fun ℓ ↦ by
    by_contra hpos
    push Not at hpos
    let D : Fin 3 → Fin 1 → ℝ := fun r _ ↦ q r
    have hD_pos : ∀ α₁ < 2 ^ ℓ, ∀ α₂ < 2 ^ ℓ, ∀ r s, 0 < dyadicPatch D ℓ α₁ α₂ r s :=
      fun α₁ hα₁ _ _ r s ↦ by
        rw [dyadicPatch_const_col]
        exact hpos α₁ hα₁ r
    have hpatch_pos := (forall_patch_pos_iff_exists_level_pos D).mpr ⟨ℓ, hD_pos⟩
    have hhalf := hpatch_pos (1 / 2) (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    rw [patch_const_col, hzero] at hhalf
    exact lt_irrefl 0 hhalf
  exact ⟨hnonneg, hzero, hfail⟩

end Sharpness

end PaperLib.Bezier
