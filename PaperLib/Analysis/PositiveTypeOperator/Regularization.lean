module

public import PaperLib.Analysis.PositiveTypeOperator.Logarithm

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Linear Regularization Families for Positive-Type Bounded Operators

This module develops the theory of **abstract linear regularization families** with prescribed
qualification $p_0 > 0$ for bounded linear operators $G \in \mathcal{L}(E)$ of positive type on
real Banach spaces $E$, without requiring $G$ to have dense range (Plato 1995; Nollau 1969; Pazy
1983; Haase 2006).

Given $G \in \mathcal{L}(E)$ and a family $(R_\beta)_{\beta > 0}$ in $\mathcal{L}(E)$ with
companion residual operators $S_\beta = I - R_\beta G$, qualification $p_0 > 0$ means that
$\|R_\beta\| \le c_* / \beta$, $\|S_\beta G^p\| \le C_S \beta^p$ for $0 \le p \le p_0$, and
$R_\beta G = G R_\beta$ for all $\beta > 0$. Combining unit-interval fractional moment
interpolation with the Laplace-integral resolvent representation of the operator logarithm
$\log G$ yields:

* the fractional moment bound $\|R_\beta G^p\| \le 2(\kappa + 1)\max(C_S + 1, c_*)\,\beta^{p - 1}$
  for $p \in (0, 1]$ and $\beta > 0$;
* logarithmic low-order convergence rates on $D(\log G)$, namely
  $\|S_\beta G^p u\| = O\bigl(\beta^p / \log(1/\beta)\bigr)$ for $0 \le p < p_0$ and
  $\|R_\beta u\| = O\bigl((\beta \log(1/\beta))^{-1}\bigr)$ as $\beta \downarrow 0$;
* $m$-times **iterated Lavrentiev regularization**
  $R_\beta^{(m)} = \beta^{-1} \sum_{j=1}^m \beta^j (G + \beta I)^{-j}$ ($m \ge 1$), providing an
  explicit commuting family with qualification $p_0 = m$ and residual
  $S_\beta^{(m)} = \beta^m (G + \beta I)^{-m}$.

## Main declarations

* `ContinuousLinearMap.posTypeResidual`, `ContinuousLinearMap.PosTypeRegFamily`,
  `ContinuousLinearMap.PosTypeRegFamily.residual`: companion residual operator
  $S_\beta = I - R_\beta G$ and bundled linear regularization family of qualification $p_0 > 0$.
* `ContinuousLinearMap.PosTypeRegFamily.norm_residual_le`,
  `ContinuousLinearMap.PosTypeRegFamily.norm_regOp_comp_self_le`,
  `ContinuousLinearMap.PosTypeRegFamily.regOp_comm_posTypePow`,
  `ContinuousLinearMap.PosTypeRegFamily.residual_comm_posTypePow`,
  `ContinuousLinearMap.PosTypeRegFamily.tendsto_residual_zero_of_mem_closure_range`:
  uniform operator bounds, commutation with Balakrishnan fractional powers, and strong convergence
  $S_\beta u \to 0$ on $\overline{\mathrm{ran}(G)}$ as $\beta \downarrow 0$.
* `ContinuousLinearMap.PosTypeRegFamily.norm_regOp_comp_posTypePow_le`: fractional moment bound
  $\|R_\beta G^p\| \le 2(\kappa + 1)\max(C_S + 1, c_*)\,\beta^{p - 1}$ for $0 < p \le 1$.
* `ContinuousLinearMap.PosTypeRegFamily.isBigO_residual_comp_posTypePow_of_mem_logDomain`,
  `ContinuousLinearMap.PosTypeRegFamily.isBigO_regOp_of_mem_logDomain`: logarithmic decay estimates
  on $D(\log G)$ as $\beta \downarrow 0$.
* `ContinuousLinearMap.iteratedLavrentievOp`, `ContinuousLinearMap.iteratedLavrentiev_recurrence`,
  `ContinuousLinearMap.posTypeResidual_iteratedLavrentievOp`,
  `ContinuousLinearMap.norm_posTypeResidual_iteratedLavrentiev_pow_nat`,
  `ContinuousLinearMap.norm_posTypeResidual_iteratedLavrentiev_posTypePow`,
  `ContinuousLinearMap.iteratedLavrentievFamily`: $m$-step iterated Lavrentiev regularization and
  instantiation of `PosTypeRegFamily` with qualification $p_0 = m$ for every integer $m \ge 1$.

## References

* R. Plato, *Iterative and Parametric Methods for Linear Ill-Posed Equations*, Habilitationsschrift,
  TU Berlin, 1995.
* V. Nollau, *Über den Logarithmus beschränkter Operatoren in Banachschen Räumen*,
  Acta Sci. Math. (Szeged) **30** (1969), 161–174.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Operator Theory: Advances and
  Applications, vol. 169, Birkhäuser, 2006.
* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Asymptotics Filter MeasureTheory Set Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Abstract linear regularization families with qualification $p_0$ -/

section RegFamily

/-- Companion residual operator $S_\beta = I - R_\beta G \in \mathcal{L}(E)$ associated with an
operator $G \in \mathcal{L}(E)$ and a parameterized family $R : \mathbb{R} \to \mathcal{L}(E)$. -/
def posTypeResidual (G : E →L[ℝ] E) (R : ℝ → (E →L[ℝ] E)) (β : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (R β).comp G

/-- Unapplied definitional unfolding of `posTypeResidual`. -/
theorem posTypeResidual_def (G : E →L[ℝ] E) (R : ℝ → (E →L[ℝ] E)) (β : ℝ) :
    posTypeResidual G R β = ContinuousLinearMap.id ℝ E - (R β).comp G := by
  rw [posTypeResidual]

/-- Pointwise action $(I - R_\beta G) u = u - R_\beta (G u)$ of `posTypeResidual`. -/
@[simp, grind =]
theorem posTypeResidual_apply (G : E →L[ℝ] E) (R : ℝ → (E →L[ℝ] E)) (β : ℝ) (u : E) :
    posTypeResidual G R β u = u - R β (G u) := by
  rw [posTypeResidual_def, sub_apply, id_apply, comp_apply]

/-- A linear regularization family $(R_\beta)_{\beta > 0}$ in $\mathcal{L}(E)$ for
$G \in \mathcal{L}(E)$ with qualification $p_0 > 0$, operator norm growth constant $c_* > 0$,
and residual decay constant $C_S > 0$. -/
@[ext]
structure PosTypeRegFamily (G : E →L[ℝ] E) (p₀ cStar cS : ℝ) where
  /-- Parameterized linear regularization operators $R_\beta \in \mathcal{L}(E)$. -/
  regOp : ℝ → (E →L[ℝ] E)
  /-- Positivity of the qualification exponent $p_0 > 0$. -/
  p0_pos : 0 < p₀
  /-- Positivity of the operator norm growth constant $c_* > 0$. -/
  cStar_pos : 0 < cStar
  /-- Positivity of the residual decay constant $C_S > 0$. -/
  cS_pos : 0 < cS
  /-- Operator norm growth estimate $\|R_\beta\| \le c_* / \beta$ for all $\beta > 0$. -/
  norm_regOp_le : ∀ ⦃β : ℝ⦄, 0 < β → ‖regOp β‖ ≤ cStar / β
  /-- Qualification estimate $\|S_\beta G^p\| \le C_S \beta^p$ for $\beta > 0$ and
  $p \in [0, p_0]$. -/
  norm_residual_comp_pow_le : ∀ ⦃β p : ℝ⦄, 0 < β → p ∈ Icc 0 p₀ →
    ‖(posTypeResidual G regOp β).comp (G.posTypePow p)‖ ≤ cS * β ^ p
  /-- Commutation $R_\beta G = G R_\beta$ for all $\beta > 0$. -/
  comm_self : ∀ ⦃β : ℝ⦄, 0 < β → (regOp β).comp G = G.comp (regOp β)

/-- Companion residual operator $S_\beta = I - R_\beta G$ of a bundled regularization family `F`. -/
def PosTypeRegFamily.residual {G : E →L[ℝ] E} {p₀ cStar cS : ℝ}
    (F : G.PosTypeRegFamily p₀ cStar cS) (β : ℝ) : E →L[ℝ] E :=
  posTypeResidual G F.regOp β

/-- Unapplied definitional unfolding of `PosTypeRegFamily.residual`. -/
theorem PosTypeRegFamily.residual_def {G : E →L[ℝ] E} {p₀ cStar cS : ℝ}
    (F : G.PosTypeRegFamily p₀ cStar cS) (β : ℝ) :
    F.residual β = posTypeResidual G F.regOp β := by
  rw [PosTypeRegFamily.residual]

/-- Pointwise evaluation $S_\beta u = u - R_\beta (G u)$ for `PosTypeRegFamily.residual`. -/
@[simp, grind =]
theorem PosTypeRegFamily.residual_apply {G : E →L[ℝ] E} {p₀ cStar cS : ℝ}
    (F : G.PosTypeRegFamily p₀ cStar cS) (β : ℝ) (u : E) :
    F.residual β u = u - F.regOp β (G u) := by
  rw [PosTypeRegFamily.residual_def, posTypeResidual_apply]

/-- Uniform operator norm bound $\|S_\beta\| \le C_S$ for $\beta > 0$ (qualification at $p = 0$). -/
theorem PosTypeRegFamily.norm_residual_le {G : E →L[ℝ] E} {p₀ cStar cS : ℝ}
    (F : G.PosTypeRegFamily p₀ cStar cS) {β : ℝ} (hβ : 0 < β) :
    ‖F.residual β‖ ≤ cS := by
  have h := F.norm_residual_comp_pow_le hβ ⟨le_rfl, F.p0_pos.le⟩
  simpa [F.residual_def, posTypePow_zero] using h

/-- Uniform operator norm bound $\|R_\beta G\| = \|I - S_\beta\| \le C_S + 1$ for $\beta > 0$. -/
theorem PosTypeRegFamily.norm_regOp_comp_self_le {G : E →L[ℝ] E} {p₀ cStar cS : ℝ}
    (F : G.PosTypeRegFamily p₀ cStar cS) {β : ℝ} (hβ : 0 < β) :
    ‖(F.regOp β).comp G‖ ≤ cS + 1 := by
  have heq : (F.regOp β).comp G = ContinuousLinearMap.id ℝ E - F.residual β := by
    ext u; simp [sub_sub_cancel]
  rw [heq]
  calc ‖ContinuousLinearMap.id ℝ E - F.residual β‖
      ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖F.residual β‖ := norm_sub_le _ _
    _ ≤ 1 + cS := add_le_add norm_id_le (F.norm_residual_le hβ)
    _ = cS + 1 := add_comm 1 cS

/-- Every operator $R_\beta$ ($\beta > 0$) in a regularization family commutes with all Balakrishnan
fractional powers $G^p$ ($p \in \mathbb{R}$). -/
theorem PosTypeRegFamily.regOp_comm_posTypePow [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ) (F : G.PosTypeRegFamily p₀ cStar cS)
    {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    (F.regOp β).comp (G.posTypePow p) = (G.posTypePow p).comp (F.regOp β) :=
  posTypePow_comm_of_comm hG (F.comm_self hβ) p

/-- Every residual operator $S_\beta$ ($\beta > 0$) in a regularization family commutes with all
Balakrishnan fractional powers $G^p$ ($p \in \mathbb{R}$). -/
theorem PosTypeRegFamily.residual_comm_posTypePow [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ) (F : G.PosTypeRegFamily p₀ cStar cS)
    {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    (F.residual β).comp (G.posTypePow p) = (G.posTypePow p).comp (F.residual β) := by
  refine posTypePow_comm_of_comm hG ?_ p
  rw [F.residual_def, posTypeResidual_def, sub_comp, comp_sub, id_comp, comp_id]
  congr 1
  rw [← comp_assoc, F.comm_self hβ, comp_assoc]

/-- Strong convergence $S_\beta u \to 0$ as $\beta \downarrow 0$ for every vector
$u \in \overline{\mathrm{ran}(G)}$. -/
theorem PosTypeRegFamily.tendsto_residual_zero_of_mem_closure_range [CompleteSpace E]
    {G : E →L[ℝ] E} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (F : G.PosTypeRegFamily p₀ cStar cS) {u : E} (hu : u ∈ closure (G.range : Set E)) :
    Tendsto (fun β : ℝ ↦ F.residual β u) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcS : 0 < cS := F.cS_pos
  have hε2 : 0 < ε / (2 * cS) := div_pos hε (mul_pos zero_lt_two hcS)
  obtain ⟨v, hv_mem, huv⟩ := Metric.mem_closure_iff.mp hu (ε / (2 * cS)) hε2
  obtain ⟨y, rfl⟩ := hv_mem
  set r : ℝ := min 1 p₀
  have hr_pos : 0 < r := lt_min zero_lt_one F.p0_pos
  have hr_le_one : r ≤ 1 := min_le_left 1 p₀
  have hr_le_p0 : r ≤ p₀ := min_le_right 1 p₀
  have hr_mem : r ∈ Icc 0 p₀ := ⟨hr_pos.le, hr_le_p0⟩
  have hpow_lim : Tendsto (fun β : ℝ ↦ cS * β ^ r * ‖G.posTypePow (1 - r) y‖)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ ↦ β ^ r) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ r)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const (Or.inr hr_pos.le)
    rw [Real.zero_rpow hr_pos.ne'] at h0
    simpa using (h0.const_mul cS).mul_const ‖G.posTypePow (1 - r) y‖
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      cS * β ^ r * ‖G.posTypePow (1 - r) y‖ < ε / 2 :=
    hpow_lim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hev] with β (hβ : 0 < β) hβ_lt
  rw [dist_zero_right]
  have hGy : G y = G.posTypePow r (G.posTypePow (1 - r) y) := by
    calc G y = G.posTypePow 1 y := by rw [posTypePow_one]
      _ = G.posTypePow (r + (1 - r)) y := by ring_nf
      _ = ((G.posTypePow r).comp (G.posTypePow (1 - r))) y := by
          rw [posTypePow_comp_posTypePow hG hr_pos.le (sub_nonneg.mpr hr_le_one)]
      _ = G.posTypePow r (G.posTypePow (1 - r) y) := rfl
  have hv_bound : ‖F.residual β (G y)‖ < ε / 2 := by
    calc ‖F.residual β (G y)‖
        = ‖((posTypeResidual G F.regOp β).comp (G.posTypePow r))
            (G.posTypePow (1 - r) y)‖ := by
          rw [hGy, ← F.residual_def, comp_apply]
      _ ≤ ‖(posTypeResidual G F.regOp β).comp (G.posTypePow r)‖ *
            ‖G.posTypePow (1 - r) y‖ := le_opNorm _ _
      _ ≤ cS * β ^ r * ‖G.posTypePow (1 - r) y‖ := by
          gcongr; exact F.norm_residual_comp_pow_le hβ hr_mem
      _ < ε / 2 := hβ_lt
  have hdiff : ‖F.residual β (u - G y)‖ ≤ ε / 2 := by
    rw [dist_eq_norm] at huv
    calc ‖F.residual β (u - G y)‖
        ≤ ‖F.residual β‖ * ‖u - G y‖ := le_opNorm _ _
      _ ≤ cS * (ε / (2 * cS)) :=
          mul_le_mul (F.norm_residual_le hβ) huv.le (norm_nonneg _) hcS.le
      _ = ε / 2 := by field_simp
  calc ‖F.residual β u‖
      = ‖F.residual β (u - G y) + F.residual β (G y)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖F.residual β (u - G y)‖ + ‖F.residual β (G y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hv_bound
    _ = ε := add_halves ε

end RegFamily

/-! ### 2. Fractional moment bound for $R_\beta G^p$ -/

section RegMoment

/-- Fractional moment bound for regularization operators: for every $p \in (0, 1]$ and $\beta > 0$,
$\|R_\beta G^p\| \le 2(\kappa + 1) \max(C_S + 1, c_*) \beta^{p - 1}$. -/
theorem PosTypeRegFamily.norm_regOp_comp_posTypePow_le [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ) (F : G.PosTypeRegFamily p₀ cStar cS)
    {p β : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hβ : 0 < β) :
    ‖(F.regOp β).comp (G.posTypePow p)‖ ≤
      (2 * (κ + 1) * max (cS + 1) cStar) * β ^ (p - 1) := by
  set M : ℝ := max (cS + 1) cStar
  have hκ : 0 < κ := hG.pos
  have hcS : 0 < cS := F.cS_pos
  have hcStar : 0 < cStar := F.cStar_pos
  have hM_pos : 0 < M := lt_max_of_lt_right hcStar
  have hbound_nonneg : 0 ≤ (2 * (κ + 1) * M) * β ^ (p - 1) := by positivity
  refine opNorm_le_bound _ hbound_nonneg fun w ↦ ?_
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · rw [posTypePow_one, sub_self, Real.rpow_zero, mul_one]
    have h1 : cS + 1 ≤ 2 * (κ + 1) * M := by
      have hM1 : cS + 1 ≤ M := le_max_left _ _
      have hκ1 : 1 ≤ 2 * (κ + 1) := by linarith
      nlinarith
    calc ‖((F.regOp β).comp G) w‖
        ≤ ‖(F.regOp β).comp G‖ * ‖w‖ := le_opNorm _ _
      _ ≤ (cS + 1) * ‖w‖ := by gcongr; exact F.norm_regOp_comp_self_le hβ
      _ ≤ (2 * (κ + 1) * M) * ‖w‖ := by gcongr
  · by_cases hw : w = 0
    · simp [hw]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    have hcomm : ((F.regOp β).comp (G.posTypePow p)) w = G.posTypePow p (F.regOp β w) := by
      rw [F.regOp_comm_posTypePow hG hβ p, comp_apply]
    have hGR : ‖G (F.regOp β w)‖ ≤ M * ‖w‖ := by
      have hGR_eq : G (F.regOp β w) = ((F.regOp β).comp G) w := by
        rw [← comp_apply, ← F.comm_self hβ]
      rw [hGR_eq]
      calc ‖((F.regOp β).comp G) w‖
          ≤ ‖(F.regOp β).comp G‖ * ‖w‖ := le_opNorm _ _
        _ ≤ (cS + 1) * ‖w‖ := by gcongr; exact F.norm_regOp_comp_self_le hβ
        _ ≤ M * ‖w‖ := by gcongr; exact le_max_left _ _
    have hR : ‖F.regOp β w‖ ≤ (M / β) * ‖w‖ := by
      calc ‖F.regOp β w‖
          ≤ ‖F.regOp β‖ * ‖w‖ := le_opNorm _ _
        _ ≤ (cStar / β) * ‖w‖ := by gcongr; exact F.norm_regOp_le hβ
        _ ≤ (M / β) * ‖w‖ := by gcongr; exact le_max_right _ _
    rw [hcomm]
    calc ‖G.posTypePow p (F.regOp β w)‖
        ≤ 2 * (κ + 1) * ‖G (F.regOp β w)‖ ^ p * ‖F.regOp β w‖ ^ (1 - p) :=
          norm_posTypePow_apply_le_one hG hp0 hp_lt (F.regOp β w)
      _ ≤ 2 * (κ + 1) * (M * ‖w‖) ^ p * ((M / β) * ‖w‖) ^ (1 - p) := by
          gcongr
      _ = 2 * (κ + 1) * (M ^ p * ‖w‖ ^ p) *
            ((M ^ (1 - p) / β ^ (1 - p)) * ‖w‖ ^ (1 - p)) := by
          rw [Real.mul_rpow hM_pos.le hw_pos.le,
            Real.mul_rpow (div_nonneg hM_pos.le hβ.le) hw_pos.le,
            Real.div_rpow hM_pos.le hβ.le]
      _ = 2 * (κ + 1) * (M ^ p * M ^ (1 - p)) * (β ^ (1 - p))⁻¹ *
            (‖w‖ ^ p * ‖w‖ ^ (1 - p)) := by ring
      _ = (2 * (κ + 1) * M) * β ^ (p - 1) * ‖w‖ := by
          rw [← Real.rpow_add hM_pos, ← Real.rpow_add hw_pos, add_sub_cancel,
            Real.rpow_one, Real.rpow_one, ← Real.rpow_neg hβ.le, neg_sub]

end RegMoment

/-! ### 3. Low-order logarithmic decay on $D(\log G)$ -/

section LowOrderLogDecay

/-- Elementary scalar maximization estimate $\beta^\gamma \log(1 / \beta) \le (e \gamma)^{-1}$ for
$\gamma > 0$ and $\beta > 0$. -/
private theorem rpow_mul_log_one_div_le {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 0 < β) :
    β ^ γ * Real.log (1 / β) ≤ (Real.exp 1 * γ)⁻¹ := by
  have h1β : 0 < 1 / β := one_div_pos.mpr hβ0
  have hβγ : 0 < β ^ γ := Real.rpow_pos_of_pos hβ0 γ
  have hexp : γ * Real.log (1 / β) ≤ (β ^ γ * Real.exp 1)⁻¹ := by
    have hle := Real.add_one_le_exp (γ * Real.log (1 / β) - 1)
    rw [sub_add_cancel, Real.exp_sub, mul_comm γ, ← Real.rpow_def_of_pos h1β,
      Real.div_rpow zero_le_one hβ0.le, Real.one_rpow, mul_comm (Real.log (1 / β)) γ] at hle
    calc γ * Real.log (1 / β)
        ≤ 1 / β ^ γ / Real.exp 1 := hle
      _ = (β ^ γ * Real.exp 1)⁻¹ := by rw [div_div, one_div]
  rw [mul_inv]
  calc β ^ γ * Real.log (1 / β)
      = β ^ γ * (γ⁻¹ * (γ * Real.log (1 / β))) := by
        rw [inv_mul_cancel_left₀ hγ.ne']
    _ ≤ β ^ γ * (γ⁻¹ * (β ^ γ * Real.exp 1)⁻¹) := by gcongr
    _ = (Real.exp 1)⁻¹ * γ⁻¹ := by
        rw [mul_inv]; field_simp [hβγ.ne', hγ.ne']

/-- Corollary of `rpow_mul_log_one_div_le`: $\beta^\gamma \le (e \gamma)^{-1} / \log(1 / \beta)$
for $\gamma > 0$ and $\beta \in (0, 1)$. -/
private theorem rpow_le_inv_div_log_one_div {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    β ^ γ ≤ (Real.exp 1 * γ)⁻¹ / Real.log (1 / β) := by
  have hlog : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ0 hβ1)
  exact (le_div_iff₀ hlog).mpr (rpow_mul_log_one_div_le hγ hβ0)

/-- Explicit antiderivative bound $\int_{(0, M]} \beta^q\,\mathrm{d}q \le 1 / \log(1 / \beta)$ for
$M > 0$ and $\beta \in (0, 1)$. -/
private theorem setIntegral_Ioc_rpow_le {M β : ℝ} (hM : 0 < M) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∫ q in Ioc 0 M, β ^ q) ≤ 1 / Real.log (1 / β) := by
  set c : ℝ := Real.log β
  have hc_neg : c < 0 := Real.log_neg hβ0 hβ1
  have hc_ne : c ≠ 0 := hc_neg.ne
  have hlog1 : Real.log (1 / β) = -c := by rw [one_div, Real.log_inv]
  have hlog_pos : 0 < Real.log (1 / β) := by linarith
  have heq_fn : (fun q : ℝ ↦ β ^ q) = fun q : ℝ ↦ Real.exp (c * q) := by
    ext q; exact Real.rpow_def_of_pos hβ0 q
  rw [← intervalIntegral.integral_of_le hM.le, heq_fn]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) M,
      HasDerivAt (fun q : ℝ ↦ Real.exp (c * q) / c) (Real.exp (c * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun q : ℝ ↦ c * q) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hd2 : HasDerivAt (fun q : ℝ ↦ Real.exp (c * q) / c)
        (Real.exp (c * x) * c / c) x :=
      ((Real.hasDerivAt_exp (c * x)).comp x hd1).div_const c
    simpa [mul_div_cancel_right₀ _ hc_ne] using hd2
  have hint : IntervalIntegrable (fun q : ℝ ↦ Real.exp (c * q)) volume 0 M :=
    (by fun_prop : Continuous fun q : ℝ ↦ Real.exp (c * q)).intervalIntegrable 0 M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
  have hval : Real.exp (c * M) / c - 1 / c = (1 - Real.exp (c * M)) / Real.log (1 / β) := by
    rw [hlog1]; field_simp [hc_ne]; ring
  rw [hval]
  refine div_le_div_of_nonneg_right ?_ hlog_pos.le
  linarith [Real.exp_pos (c * M)]

/-- Splitting of a Bochner integral on $(0, \infty)$ into $(0, M]$ and $(M, \infty)$ for $M > 0$. -/
private theorem setIntegral_Ioi_split {f : ℝ → E} {M : ℝ} (hM : 0 < M)
    (hf : IntegrableOn f (Ioi 0)) :
    (∫ q in Ioi (0 : ℝ), f q) = (∫ q in Ioc 0 M, f q) + ∫ q in Ioi M, f q := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
    ext q
    simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hq ↦ (le_or_gt q M).imp (fun hle ↦ ⟨hq, hle⟩) id,
      fun h ↦ h.elim And.left (lt_trans hM)⟩
  have hdisj : Disjoint (Ioc 0 M) (Ioi M) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  rw [hunion]
  exact setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hM.le))

/-- Logarithmic decay of the weighted residual on $D(\log G)$: for every $0 \le p < p_0$ and
$u \in D(\log G)$, $\|S_\beta G^p u\| = O\bigl(\beta^p / \log(1 / \beta)\bigr)$ as
$\beta \downarrow 0$. -/
theorem PosTypeRegFamily.isBigO_residual_comp_posTypePow_of_mem_logDomain [CompleteSpace E]
    {G : E →L[ℝ] E} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (F : G.PosTypeRegFamily p₀ cStar cS) {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < p₀)
    {u : E} (hu : u ∈ G.posTypeLogDomain) :
    (fun β : ℝ ↦ ‖F.residual β (G.posTypePow p u)‖) =O[𝓝[>] 0]
      fun β : ℝ ↦ β ^ p / Real.log (1 / β) := by
  set ω : ℝ := max 0 (Real.log ‖G‖)
  set lam : ℝ := ω + 1
  have hω_nonneg : 0 ≤ ω := le_max_left 0 _
  have hlam_gt : ω < lam := lt_add_one ω
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨w, -, -, hu_eq⟩ := exists_laplace_repr_of_mem_posTypeLogDomain hG hlam_gt hu
  set g : ℝ → E := fun q ↦ Real.exp (-(lam * q)) • G.posTypePow q w
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_smul_posTypePow hG hlam_gt w
  set M : ℝ := p₀ - p
  have hM : 0 < M := sub_pos.mpr hp_lt
  have hκ : 0 < κ := hG.pos
  have hcS : 0 < cS := F.cS_pos
  set C : ℝ := cS * ‖w‖ * (1 + 2 * (κ + 1) * Real.exp (-(lam * M)) * (Real.exp 1 * M)⁻¹)
  refine IsBigO.of_bound C ?_
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧ β < 1 :=
    Filter.eventually_and.mpr
      ⟨self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)⟩
  filter_upwards [hev] with β ⟨hβ0, hβ1⟩
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ0 hβ1)
  have hβp_pos : 0 < β ^ p := Real.rpow_pos_of_pos hβ0 p
  set T : E →L[ℝ] E := (F.residual β).comp (G.posTypePow p)
  have hT_int : IntegrableOn (fun q : ℝ ↦ T (g q)) (Ioi 0) :=
    T.integrable_comp hg_int
  have hTu : F.residual β (G.posTypePow p u) =
      (∫ q in Ioc 0 M, T (g q)) + ∫ q in Ioi M, T (g q) := by
    calc F.residual β (G.posTypePow p u)
        = T u := rfl
      _ = T (∫ q in Ioi (0 : ℝ), g q) := by rw [hu_eq]
      _ = ∫ q in Ioi (0 : ℝ), T (g q) := (T.integral_comp_comm hg_int).symm
      _ = (∫ q in Ioc 0 M, T (g q)) + ∫ q in Ioi M, T (g q) :=
          setIntegral_Ioi_split hM hT_int
  have hy1 : ‖∫ q in Ioc 0 M, T (g q)‖ ≤ cS * ‖w‖ * (β ^ p / Real.log (1 / β)) := by
    have hmaj_int : IntegrableOn (fun q : ℝ ↦ (cS * ‖w‖ * β ^ p) * β ^ q) (Ioc 0 M) := by
      have hcont : Continuous fun q : ℝ ↦ (cS * ‖w‖ * β ^ p) * Real.exp (Real.log β * q) := by
        fun_prop
      refine (hcont.integrableOn_Ioc).congr_fun (fun q _ ↦ ?_) measurableSet_Ioc
      rw [Real.rpow_def_of_pos hβ0 q]
    have hpt : ∀ᵐ q ∂volume.restrict (Ioc 0 M),
        ‖T (g q)‖ ≤ (cS * ‖w‖ * β ^ p) * β ^ q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q ⟨hq0, hqM⟩
      have hpq_mem : p + q ∈ Icc 0 p₀ := ⟨by linarith, by linarith⟩
      have hexp_le : Real.exp (-(lam * q)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hTpow : T (G.posTypePow q w) =
          ((posTypeResidual G F.regOp β).comp (G.posTypePow (p + q))) w := by
        simp only [T, comp_apply, F.residual_def]
        rw [← comp_apply (G.posTypePow p), posTypePow_comp_posTypePow hG hp0 hq0.le]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hTpow]
      calc Real.exp (-(lam * q)) *
            ‖((posTypeResidual G F.regOp β).comp (G.posTypePow (p + q))) w‖
          ≤ 1 * ((cS * β ^ (p + q)) * ‖w‖) := by
            gcongr
            exact (le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (F.norm_residual_comp_pow_le hβ0 hpq_mem)
                (norm_nonneg w))
        _ = (cS * ‖w‖ * β ^ p) * β ^ q := by
            rw [Real.rpow_add hβ0 p q]; ring
    calc ‖∫ q in Ioc 0 M, T (g q)‖
        ≤ ∫ q in Ioc 0 M, ‖T (g q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Ioc 0 M, (cS * ‖w‖ * β ^ p) * β ^ q :=
          integral_mono_ae (hT_int.mono_set Ioc_subset_Ioi_self).norm hmaj_int hpt
      _ = (cS * ‖w‖ * β ^ p) * ∫ q in Ioc 0 M, β ^ q := integral_const_mul _ _
      _ ≤ (cS * ‖w‖ * β ^ p) * (1 / Real.log (1 / β)) := by
          gcongr; exact setIntegral_Ioc_rpow_le hM hβ0 hβ1
      _ = cS * ‖w‖ * (β ^ p / Real.log (1 / β)) := by ring
  have hy2 : ‖∫ q in Ioi M, T (g q)‖ ≤
      (cS * ‖w‖ * (2 * (κ + 1) * Real.exp (-(lam * M)) * (Real.exp 1 * M)⁻¹)) *
        (β ^ p / Real.log (1 / β)) := by
    set K : ℝ := 2 * (κ + 1) * cS * ‖w‖ * Real.exp (-(ω * M)) * β ^ p₀
    have hK_nonneg : 0 ≤ K := by positivity
    have hmaj_int : IntegrableOn (fun q : ℝ ↦ K * Real.exp (-1 * q)) (Ioi M) :=
      (exp_neg_integrableOn_Ioi M zero_lt_one).const_mul K
    have hpt : ∀ᵐ q ∂volume.restrict (Ioi M), ‖T (g q)‖ ≤ K * Real.exp (-1 * q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hqM : M < q)
      have hq_pos : 0 < q := lt_trans hM hqM
      have hq_sub : 0 ≤ q - M := sub_nonneg.mpr hqM.le
      have hTpow : T (G.posTypePow q w) =
          ((posTypeResidual G F.regOp β).comp (G.posTypePow p₀))
            (G.posTypePow (q - M) w) := by
        have hpq : p + q = p₀ + (q - M) := by simp [M]; ring
        simp only [T, comp_apply, F.residual_def]
        rw [← comp_apply (G.posTypePow p), posTypePow_comp_posTypePow hG hp0 hq_pos.le,
          hpq, ← posTypePow_comp_posTypePow hG F.p0_pos.le hq_sub, comp_apply]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hTpow]
      have hS_p0 : ‖(posTypeResidual G F.regOp β).comp (G.posTypePow p₀)‖ ≤ cS * β ^ p₀ :=
        F.norm_residual_comp_pow_le hβ0 ⟨F.p0_pos.le, le_rfl⟩
      have hG_qM : ‖G.posTypePow (q - M) w‖ ≤
          2 * (κ + 1) * Real.exp (ω * (q - M)) * ‖w‖ :=
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_posTypePow_le_exp hG hq_sub) (norm_nonneg w))
      calc Real.exp (-(lam * q)) *
            ‖((posTypeResidual G F.regOp β).comp (G.posTypePow p₀))
              (G.posTypePow (q - M) w)‖
          ≤ Real.exp (-(lam * q)) *
              ((cS * β ^ p₀) * (2 * (κ + 1) * Real.exp (ω * (q - M)) * ‖w‖)) := by
            gcongr
            exact (le_opNorm _ _).trans
              (mul_le_mul hS_p0 hG_qM (norm_nonneg _) (by positivity))
        _ = 2 * (κ + 1) * cS * ‖w‖ * β ^ p₀ *
              (Real.exp (-(lam * q)) * Real.exp (ω * (q - M))) := by ring
        _ = K * Real.exp (-1 * q) := by
            simp only [K, lam]
            have hexp : Real.exp (-((ω + 1) * q)) * Real.exp (ω * (q - M)) =
                Real.exp (-(ω * M)) * Real.exp (-1 * q) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            rw [hexp]; ring
    have hint_val : ∫ q in Ioi M, K * Real.exp (-1 * q) =
        2 * (κ + 1) * cS * ‖w‖ * Real.exp (-(lam * M)) * β ^ p₀ := by
      have hint1 : (∫ q in Ioi M, Real.exp (-1 * q)) = Real.exp (-M) := by
        simpa [neg_one_mul] using integral_exp_neg_Ioi M
      rw [integral_const_mul, hint1]
      simp only [K, lam]
      have hexp : Real.exp (-(ω * M)) * Real.exp (-M) = Real.exp (-((ω + 1) * M)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_right_comm _ (Real.exp (-(ω * M))) (β ^ p₀),
        mul_assoc _ (Real.exp (-(ω * M))), hexp]
      ring
    have hβp0 : β ^ p₀ ≤ (Real.exp 1 * M)⁻¹ * (β ^ p / Real.log (1 / β)) := by
      have hp0_eq : p₀ = p + M := by simp [M]
      rw [hp0_eq, Real.rpow_add hβ0 p M]
      calc β ^ p * β ^ M
          ≤ β ^ p * ((Real.exp 1 * M)⁻¹ / Real.log (1 / β)) := by
            gcongr; exact rpow_le_inv_div_log_one_div hM hβ0 hβ1
        _ = (Real.exp 1 * M)⁻¹ * (β ^ p / Real.log (1 / β)) := by ring
    calc ‖∫ q in Ioi M, T (g q)‖
        ≤ ∫ q in Ioi M, ‖T (g q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Ioi M, K * Real.exp (-1 * q) :=
          integral_mono_ae (hT_int.mono_set (Ioi_subset_Ioi hM.le)).norm hmaj_int hpt
      _ = 2 * (κ + 1) * cS * ‖w‖ * Real.exp (-(lam * M)) * β ^ p₀ := hint_val
      _ ≤ 2 * (κ + 1) * cS * ‖w‖ * Real.exp (-(lam * M)) *
            ((Real.exp 1 * M)⁻¹ * (β ^ p / Real.log (1 / β))) := by gcongr
      _ = (cS * ‖w‖ * (2 * (κ + 1) * Real.exp (-(lam * M)) * (Real.exp 1 * M)⁻¹)) *
            (β ^ p / Real.log (1 / β)) := by ring
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (div_nonneg hβp_pos.le hlog_pos.le), hTu]
  calc ‖(∫ q in Ioc 0 M, T (g q)) + ∫ q in Ioi M, T (g q)‖
      ≤ ‖∫ q in Ioc 0 M, T (g q)‖ + ‖∫ q in Ioi M, T (g q)‖ := norm_add_le _ _
    _ ≤ cS * ‖w‖ * (β ^ p / Real.log (1 / β)) +
          (cS * ‖w‖ * (2 * (κ + 1) * Real.exp (-(lam * M)) * (Real.exp 1 * M)⁻¹)) *
            (β ^ p / Real.log (1 / β)) := add_le_add hy1 hy2
    _ = C * (β ^ p / Real.log (1 / β)) := by simp only [C]; ring

/-- Logarithmic growth bound on $D(\log G)$ for the regularization operator itself: for every
$u \in D(\log G)$, $\|R_\beta u\| = O\bigl((\beta \log(1 / \beta))^{-1}\bigr)$ as
$\beta \downarrow 0$. -/
theorem PosTypeRegFamily.isBigO_regOp_of_mem_logDomain [CompleteSpace E]
    {G : E →L[ℝ] E} {κ p₀ cStar cS : ℝ} (hG : G.IsPositiveType κ)
    (F : G.PosTypeRegFamily p₀ cStar cS) {u : E} (hu : u ∈ G.posTypeLogDomain) :
    (fun β : ℝ ↦ ‖F.regOp β u‖) =O[𝓝[>] 0]
      fun β : ℝ ↦ (β * Real.log (1 / β))⁻¹ := by
  set ω : ℝ := max 0 (Real.log ‖G‖)
  set lam : ℝ := ω + 1
  have hlam_gt : ω < lam := lt_add_one ω
  have hω_nonneg : 0 ≤ ω := le_max_left 0 _
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨w, -, -, hu_eq⟩ := exists_laplace_repr_of_mem_posTypeLogDomain hG hlam_gt hu
  set g : ℝ → E := fun q ↦ Real.exp (-(lam * q)) • G.posTypePow q w
  have hg_int : IntegrableOn g (Ioi 0) := integrableOn_exp_neg_smul_posTypePow hG hlam_gt w
  have hκ : 0 < κ := hG.pos
  have hcS : 0 < cS := F.cS_pos
  have hcStar : 0 < cStar := F.cStar_pos
  set cReg : ℝ := 2 * (κ + 1) * max (cS + 1) cStar
  have hcReg_pos : 0 < cReg := by positivity
  set C : ℝ := ‖w‖ * (cReg + 2 * (κ + 1) * (cS + 1) * Real.exp (-lam) * (Real.exp 1)⁻¹)
  refine IsBigO.of_bound C ?_
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧ β < 1 :=
    Filter.eventually_and.mpr
      ⟨self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)⟩
  filter_upwards [hev] with β ⟨hβ0, hβ1⟩
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ0 hβ1)
  set Rβ : E →L[ℝ] E := F.regOp β
  have hR_int : IntegrableOn (fun q : ℝ ↦ Rβ (g q)) (Ioi 0) :=
    Rβ.integrable_comp hg_int
  have hRu : F.regOp β u =
      (∫ q in Ioc 0 1, Rβ (g q)) + ∫ q in Ioi 1, Rβ (g q) := by
    calc F.regOp β u
        = Rβ (∫ q in Ioi (0 : ℝ), g q) := by rw [hu_eq]
      _ = ∫ q in Ioi (0 : ℝ), Rβ (g q) := (Rβ.integral_comp_comm hg_int).symm
      _ = (∫ q in Ioc 0 1, Rβ (g q)) + ∫ q in Ioi 1, Rβ (g q) :=
          setIntegral_Ioi_split zero_lt_one hR_int
  have hz1 : ‖∫ q in Ioc 0 1, Rβ (g q)‖ ≤ cReg * ‖w‖ * (β * Real.log (1 / β))⁻¹ := by
    have hmaj_int : IntegrableOn (fun q : ℝ ↦ (cReg * ‖w‖ * β⁻¹) * β ^ q) (Ioc 0 1) := by
      have hcont : Continuous fun q : ℝ ↦ (cReg * ‖w‖ * β⁻¹) * Real.exp (Real.log β * q) := by
        fun_prop
      refine (hcont.integrableOn_Ioc).congr_fun (fun q _ ↦ ?_) measurableSet_Ioc
      rw [Real.rpow_def_of_pos hβ0 q]
    have hpt : ∀ᵐ q ∂volume.restrict (Ioc 0 1),
        ‖Rβ (g q)‖ ≤ (cReg * ‖w‖ * β⁻¹) * β ^ q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q ⟨hq0, hq1⟩
      have hexp_le : Real.exp (-(lam * q)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hmom : ‖Rβ (G.posTypePow q w)‖ ≤ cReg * β ^ (q - 1) * ‖w‖ :=
        (le_opNorm (Rβ.comp (G.posTypePow q)) w).trans
          (mul_le_mul_of_nonneg_right (F.norm_regOp_comp_posTypePow_le hG hq0 hq1 hβ0)
            (norm_nonneg w))
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-(lam * q)) * ‖Rβ (G.posTypePow q w)‖
          ≤ 1 * (cReg * β ^ (q - 1) * ‖w‖) := by gcongr
        _ = (cReg * ‖w‖ * β⁻¹) * β ^ q := by
            rw [Real.rpow_sub hβ0, Real.rpow_one, div_eq_mul_inv]; ring
    calc ‖∫ q in Ioc 0 1, Rβ (g q)‖
        ≤ ∫ q in Ioc 0 1, ‖Rβ (g q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Ioc 0 1, (cReg * ‖w‖ * β⁻¹) * β ^ q :=
          integral_mono_ae (hR_int.mono_set Ioc_subset_Ioi_self).norm hmaj_int hpt
      _ = (cReg * ‖w‖ * β⁻¹) * ∫ q in Ioc 0 1, β ^ q := integral_const_mul _ _
      _ ≤ (cReg * ‖w‖ * β⁻¹) * (1 / Real.log (1 / β)) := by
          gcongr; exact setIntegral_Ioc_rpow_le zero_lt_one hβ0 hβ1
      _ = cReg * ‖w‖ * (β * Real.log (1 / β))⁻¹ := by
          rw [mul_inv, one_div]; ring
  have hz2 : ‖∫ q in Ioi 1, Rβ (g q)‖ ≤
      (‖w‖ * (2 * (κ + 1) * (cS + 1) * Real.exp (-lam) * (Real.exp 1)⁻¹)) *
        (β * Real.log (1 / β))⁻¹ := by
    set K : ℝ := 2 * (κ + 1) * (cS + 1) * ‖w‖ * Real.exp (-ω)
    have hmaj_int : IntegrableOn (fun q : ℝ ↦ K * Real.exp (-1 * q)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 zero_lt_one).const_mul K
    have hpt : ∀ᵐ q ∂volume.restrict (Ioi 1), ‖Rβ (g q)‖ ≤ K * Real.exp (-1 * q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q (hq1 : 1 < q)
      have hq_sub : 0 ≤ q - 1 := sub_nonneg.mpr hq1.le
      have hRpow : Rβ (G.posTypePow q w) = (Rβ.comp G) (G.posTypePow (q - 1) w) := by
        have hq_eq : q = 1 + (q - 1) := by ring
        conv_lhs => rw [hq_eq, ← posTypePow_comp_posTypePow hG zero_le_one hq_sub, posTypePow_one]
        rfl
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hRpow]
      have hRG : ‖Rβ.comp G‖ ≤ cS + 1 := F.norm_regOp_comp_self_le hβ0
      have hGq : ‖G.posTypePow (q - 1) w‖ ≤
          2 * (κ + 1) * Real.exp (ω * (q - 1)) * ‖w‖ :=
        (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_posTypePow_le_exp hG hq_sub) (norm_nonneg w))
      calc Real.exp (-(lam * q)) * ‖(Rβ.comp G) (G.posTypePow (q - 1) w)‖
          ≤ Real.exp (-(lam * q)) *
              ((cS + 1) * (2 * (κ + 1) * Real.exp (ω * (q - 1)) * ‖w‖)) := by
            gcongr
            exact (le_opNorm _ _).trans (mul_le_mul hRG hGq (norm_nonneg _) (by positivity))
        _ = K * Real.exp (-1 * q) := by
            simp only [K, lam]
            have hexp_eq : Real.exp (-((ω + 1) * q)) * Real.exp (ω * (q - 1)) =
                Real.exp (-ω) * Real.exp (-1 * q) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc Real.exp (-((ω + 1) * q)) *
                    ((cS + 1) * (2 * (κ + 1) * Real.exp (ω * (q - 1)) * ‖w‖))
                = 2 * (κ + 1) * (cS + 1) * ‖w‖ *
                    (Real.exp (-((ω + 1) * q)) * Real.exp (ω * (q - 1))) := by ring
              _ = 2 * (κ + 1) * (cS + 1) * ‖w‖ * Real.exp (-ω) * Real.exp (-1 * q) := by
                  rw [hexp_eq]; ring
    have hint_val : ∫ q in Ioi 1, K * Real.exp (-1 * q) =
        2 * (κ + 1) * (cS + 1) * ‖w‖ * Real.exp (-lam) := by
      have hint1 : (∫ q in Ioi (1 : ℝ), Real.exp (-1 * q)) = Real.exp (-1) := by
        simpa [neg_one_mul] using integral_exp_neg_Ioi (1 : ℝ)
      rw [integral_const_mul, hint1]
      simp only [K, lam]
      have hexp : Real.exp (-ω) * Real.exp (-1) = Real.exp (-(ω + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc _ (Real.exp (-ω)), hexp]
    have h1_le : (1 : ℝ) ≤ (Real.exp 1)⁻¹ * (β * Real.log (1 / β))⁻¹ := by
      have hb := rpow_le_inv_div_log_one_div zero_lt_one hβ0 hβ1
      rw [Real.rpow_one, mul_one] at hb
      calc (1 : ℝ) = β⁻¹ * β := (inv_mul_cancel₀ hβ0.ne').symm
        _ ≤ β⁻¹ * ((Real.exp 1)⁻¹ / Real.log (1 / β)) := by gcongr
        _ = (Real.exp 1)⁻¹ * (β * Real.log (1 / β))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]; ring
    calc ‖∫ q in Ioi 1, Rβ (g q)‖
        ≤ ∫ q in Ioi 1, ‖Rβ (g q)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q in Ioi 1, K * Real.exp (-1 * q) :=
          integral_mono_ae (hR_int.mono_set (Ioi_subset_Ioi zero_le_one)).norm hmaj_int hpt
      _ = (2 * (κ + 1) * (cS + 1) * ‖w‖ * Real.exp (-lam)) * 1 := by
          rw [hint_val, mul_one]
      _ ≤ (2 * (κ + 1) * (cS + 1) * ‖w‖ * Real.exp (-lam)) *
            ((Real.exp 1)⁻¹ * (β * Real.log (1 / β))⁻¹) := by gcongr
      _ = (‖w‖ * (2 * (κ + 1) * (cS + 1) * Real.exp (-lam) * (Real.exp 1)⁻¹)) *
            (β * Real.log (1 / β))⁻¹ := by ring
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hβ0.le hlog_pos.le)), hRu]
  calc ‖(∫ q in Ioc 0 1, Rβ (g q)) + ∫ q in Ioi 1, Rβ (g q)‖
      ≤ ‖∫ q in Ioc 0 1, Rβ (g q)‖ + ‖∫ q in Ioi 1, Rβ (g q)‖ := norm_add_le _ _
    _ ≤ cReg * ‖w‖ * (β * Real.log (1 / β))⁻¹ +
          (‖w‖ * (2 * (κ + 1) * (cS + 1) * Real.exp (-lam) * (Real.exp 1)⁻¹)) *
            (β * Real.log (1 / β))⁻¹ := add_le_add hz1 hz2
    _ = C * (β * Real.log (1 / β))⁻¹ := by simp only [C]; ring

end LowOrderLogDecay

/-! ### 4. Iterated Lavrentiev regularization of order $m \ge 1$ -/

section IteratedLavrentiev

/-- Norm submultiplicativity $\|T^n\| \le \|T\|^n$ on arbitrary (possibly subsingleton) normed
spaces. -/
private theorem opNorm_pow_le (T : E →L[ℝ] E) : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 0 => by
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
      exact norm_id_le
  | n + 1 => by
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]
      exact (opNorm_comp_le (T ^ n) T).trans
        (mul_le_mul_of_nonneg_right (opNorm_pow_le T n) (norm_nonneg T))

/-- Head-splitting identity $\sum_{j=1}^{m+1} h(j) = h(1) + \sum_{j=1}^m h(j + 1)$ for all
$m \in \mathbb{N}$. -/
private theorem sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (h : ℕ → M) :
    ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 (m + 1), h j = h 1 + ∑ j ∈ Finset.Icc 1 m, h (j + 1)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_succ h m, add_assoc,
        ← Finset.sum_Icc_succ_top (by omega)]

/-- The $m$-step iterated Lavrentiev regularization operator
$R_\beta^{(m)} = \beta^{-1} \sum_{j=1}^m \beta^j (G + \beta I)^{-j} \in \mathcal{L}(E)$. -/
def iteratedLavrentievOp (G : E →L[ℝ] E) (m : ℕ) (β : ℝ) : E →L[ℝ] E :=
  β⁻¹ • ∑ j ∈ Finset.Icc 1 m, β ^ j • (G.posResolvent β ^ j)

/-- Unapplied definitional unfolding of `iteratedLavrentievOp`. -/
theorem iteratedLavrentievOp_def (G : E →L[ℝ] E) (m : ℕ) (β : ℝ) :
    G.iteratedLavrentievOp m β =
      β⁻¹ • ∑ j ∈ Finset.Icc 1 m, β ^ j • (G.posResolvent β ^ j) := by
  rw [iteratedLavrentievOp]

/-- At order $m = 1$ and $\beta \ne 0$, iterated Lavrentiev regularization reduces to the single
Lavrentiev resolvent $(G + \beta I)^{-1}$. -/
theorem iteratedLavrentievOp_one (G : E →L[ℝ] E) {β : ℝ} (hβ : β ≠ 0) :
    G.iteratedLavrentievOp 1 β = G.posResolvent β := by
  rw [iteratedLavrentievOp_def, Finset.Icc_self, Finset.sum_singleton, pow_one, pow_one,
    smul_smul, inv_mul_cancel₀ hβ, one_smul]

/-- Iterative characterization of $R_\beta^{(m)}$: if $v_0 = 0$ and
$(G + \beta I) v_{n+1} = \beta v_n + f$ for $0 \le n < m$, then $v_m = R_\beta^{(m)} f$. -/
theorem iteratedLavrentiev_recurrence {G : E →L[ℝ] E} {κ β : ℝ} (hG : G.IsPositiveType κ)
    (hβ : 0 < β) {m : ℕ} {f : E} {v : ℕ → E} (hv0 : v 0 = 0)
    (hstep : ∀ n < m, (G + β • ContinuousLinearMap.id ℝ E) (v (n + 1)) = β • v n + f) :
    v m = G.iteratedLavrentievOp m β f := by
  induction m with
  | zero =>
      simp [iteratedLavrentievOp_def, hv0]
  | succ m ih =>
      have hvm : v m = G.iteratedLavrentievOp m β f :=
        ih (fun n hn ↦ hstep n (Nat.lt_succ_of_lt hn))
      have hrec := congrArg (G.posResolvent β) (hstep m (Nat.lt_succ_self m))
      have hleft : G.posResolvent β ((G + β • ContinuousLinearMap.id ℝ E) (v (m + 1))) =
          v (m + 1) := by
        have hcomp := congrArg (fun T : E →L[ℝ] E ↦ T (v (m + 1)))
          (posResolvent_comp_add_smul_id hG hβ)
        simpa using hcomp
      rw [hleft, map_add, hvm, iteratedLavrentievOp_def, smul_apply, smul_smul,
        mul_inv_cancel₀ hβ.ne', one_smul, sum_apply, map_sum] at hrec
      rw [hrec, iteratedLavrentievOp_def, smul_apply, sum_apply, sum_Icc_one_succ, smul_add]
      rw [add_comm]
      congr 1
      · simp [smul_smul, inv_mul_cancel₀ hβ.ne']
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_apply, map_smul, smul_apply, pow_succ' (G.posResolvent β) j,
          ContinuousLinearMap.mul_def, comp_apply, pow_succ' β j, smul_smul,
          inv_mul_cancel_left₀ hβ.ne']

/-- Explicit companion residual formula $S_\beta^{(m)} = \beta^m (G + \beta I)^{-m}$ for
$\beta > 0$. -/
theorem posTypeResidual_iteratedLavrentievOp {G : E →L[ℝ] E} {κ β : ℝ}
    (hG : G.IsPositiveType κ) (m : ℕ) (hβ : 0 < β) :
    posTypeResidual G (G.iteratedLavrentievOp m) β = β ^ m • (G.posResolvent β ^ m) := by
  induction m with
  | zero =>
      simp [posTypeResidual_def, iteratedLavrentievOp_def, ContinuousLinearMap.one_def]
  | succ m ih =>
      set R : E →L[ℝ] E := G.posResolvent β
      have hstep : G.iteratedLavrentievOp (m + 1) β =
          G.iteratedLavrentievOp m β + β ^ m • (R ^ (m + 1)) := by
        rw [iteratedLavrentievOp_def, Finset.sum_Icc_succ_top (by omega), smul_add,
          ← iteratedLavrentievOp_def, pow_succ' β m, smul_smul, inv_mul_cancel_left₀ hβ.ne']
      have hRG : R.comp G = ContinuousLinearMap.id ℝ E - β • R :=
        posResolvent_comp_self_eq hG hβ
      calc posTypeResidual G (G.iteratedLavrentievOp (m + 1)) β
          = ContinuousLinearMap.id ℝ E -
              (G.iteratedLavrentievOp m β + β ^ m • (R ^ (m + 1))).comp G := by
            rw [posTypeResidual_def, hstep]
        _ = posTypeResidual G (G.iteratedLavrentievOp m) β -
              β ^ m • ((R ^ (m + 1)).comp G) := by
            rw [add_comp, smul_comp, sub_add_eq_sub_sub, ← posTypeResidual_def]
        _ = β ^ m • (R ^ m) - β ^ m • ((R ^ m).comp (R.comp G)) := by
            rw [ih, pow_succ R m, ContinuousLinearMap.mul_def, comp_assoc]
        _ = β ^ m • (R ^ m) - β ^ m • ((R ^ m).comp (ContinuousLinearMap.id ℝ E - β • R)) := by
            rw [hRG]
        _ = β ^ (m + 1) • (R ^ (m + 1)) := by
            rw [comp_sub, comp_id, comp_smul, ← ContinuousLinearMap.mul_def, ← pow_succ R m,
              smul_sub, smul_smul, ← pow_succ β m, sub_sub_cancel]

/-- Commutation $R_\beta^{(m)} G = G R_\beta^{(m)}$ for all $m \in \mathbb{N}$ and $\beta > 0$. -/
theorem iteratedLavrentievOp_comm_self {G : E →L[ℝ] E} {κ β : ℝ}
    (hG : G.IsPositiveType κ) (m : ℕ) (hβ : 0 < β) :
    (G.iteratedLavrentievOp m β).comp G = G.comp (G.iteratedLavrentievOp m β) := by
  have hcomm : Commute (G.posResolvent β) G := posResolvent_comm_self hG hβ
  rw [iteratedLavrentievOp_def, smul_comp, comp_smul]
  congr 1
  change (∑ j ∈ Finset.Icc 1 m, β ^ j • G.posResolvent β ^ j) * G =
    G * ∑ j ∈ Finset.Icc 1 m, β ^ j • G.posResolvent β ^ j
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  exact hcomm.pow_left j

/-- Operator norm growth estimate $\|R_\beta^{(m)}\| \le \bigl(\sum_{j=1}^m \kappa^j\bigr) / \beta$
for $\beta > 0$. -/
theorem norm_iteratedLavrentievOp_le {G : E →L[ℝ] E} {κ β : ℝ}
    (hG : G.IsPositiveType κ) (m : ℕ) (hβ : 0 < β) :
    ‖G.iteratedLavrentievOp m β‖ ≤ (∑ j ∈ Finset.Icc 1 m, κ ^ j) / β := by
  rw [iteratedLavrentievOp_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ.le j)]
  calc β ^ j * ‖G.posResolvent β ^ j‖
      ≤ β ^ j * ‖G.posResolvent β‖ ^ j :=
        mul_le_mul_of_nonneg_left (opNorm_pow_le _ j) (pow_nonneg hβ.le j)
    _ ≤ β ^ j * (κ / β) ^ j := by
        gcongr; exact norm_posResolvent_le hG hβ
    _ = (β * (κ / β)) ^ j := (mul_pow β (κ / β) j).symm
    _ = κ ^ j := by rw [mul_div_cancel₀ κ hβ.ne']

/-- Integer-exponent qualification bound $\|S_\beta^{(m)} G^k\| \le (\kappa + 1)^m \beta^k$ for all
integers $0 \le k \le m$ and $\beta > 0$. -/
theorem norm_posTypeResidual_iteratedLavrentiev_pow_nat {G : E →L[ℝ] E} {κ β : ℝ}
    (hG : G.IsPositiveType κ) {m k : ℕ} (hk : k ≤ m) (hβ : 0 < β) :
    ‖(posTypeResidual G (G.iteratedLavrentievOp m) β).comp (G ^ k)‖ ≤
      (κ + 1) ^ m * β ^ k := by
  have hκ : 0 < κ := hG.pos
  set R : E →L[ℝ] E := G.posResolvent β
  have hcomm : Commute R G := posResolvent_comm_self hG hβ
  have hfact : (posTypeResidual G (G.iteratedLavrentievOp m) β).comp (G ^ k) =
      β ^ k • (((β • R) ^ (m - k)).comp ((R.comp G) ^ k)) := by
    rw [posTypeResidual_iteratedLavrentievOp hG m hβ, smul_pow]
    have hm_eq : m = (m - k) + k := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hm_eq]
    rw [pow_add β (m - k) k, pow_add R (m - k) k, mul_comm (β ^ (m - k)) (β ^ k),
      ← smul_smul, smul_comp, smul_comp]
    congr 1
    change (β ^ (m - k) • (R ^ (m - k) * R ^ k)) * G ^ k =
      (β ^ (m - k) • R ^ (m - k)) * (R * G) ^ k
    rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, hcomm.mul_pow k]
  rw [hfact, norm_smul, Real.norm_of_nonneg (pow_nonneg hβ.le k), mul_comm ((κ + 1) ^ m)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ.le k)
  have hβR : ‖β • R‖ ≤ κ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hβ.le]
    calc β * ‖R‖ ≤ β * (κ / β) := by gcongr; exact norm_posResolvent_le hG hβ
      _ = κ := mul_div_cancel₀ κ hβ.ne'
      _ ≤ κ + 1 := by linarith
  have hRG : ‖R.comp G‖ ≤ κ + 1 := norm_posResolvent_comp_self_le hG hβ
  calc ‖((β • R) ^ (m - k)).comp ((R.comp G) ^ k)‖
      ≤ ‖(β • R) ^ (m - k)‖ * ‖(R.comp G) ^ k‖ := opNorm_comp_le _ _
    _ ≤ ‖β • R‖ ^ (m - k) * ‖R.comp G‖ ^ k :=
        mul_le_mul (opNorm_pow_le _ _) (opNorm_pow_le _ _)
          (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ (κ + 1) ^ (m - k) * (κ + 1) ^ k := by gcongr
    _ = (κ + 1) ^ m := by rw [← pow_add, Nat.sub_add_cancel hk]

/-- Real-exponent qualification bound $\|S_\beta^{(m)} G^p\| \le 2(\kappa + 1)^{m+1} \beta^p$ for
all $p \in [0, m]$ and $\beta > 0$. -/
theorem norm_posTypeResidual_iteratedLavrentiev_posTypePow [CompleteSpace E]
    {G : E →L[ℝ] E} {κ β p : ℝ} (hG : G.IsPositiveType κ) (m : ℕ)
    (hp : p ∈ Icc (0 : ℝ) (m : ℝ)) (hβ : 0 < β) :
    ‖(posTypeResidual G (G.iteratedLavrentievOp m) β).comp (G.posTypePow p)‖ ≤
      2 * (κ + 1) ^ (m + 1) * β ^ p := by
  have hκ : 0 < κ := hG.pos
  set S : E →L[ℝ] E := posTypeResidual G (G.iteratedLavrentievOp m) β
  set k : ℕ := ⌊p⌋₊
  by_cases hfl : p = (k : ℝ)
  · have hk : k ≤ m := Nat.floor_le_of_le hp.2
    rw [hfl, posTypePow_natCast, Real.rpow_natCast]
    calc ‖S.comp (G ^ k)‖
        ≤ (κ + 1) ^ m * β ^ k :=
          norm_posTypeResidual_iteratedLavrentiev_pow_nat hG hk hβ
      _ ≤ 2 * (κ + 1) ^ (m + 1) * β ^ k := by
          have h1 : 1 ≤ 2 * (κ + 1) := by linarith
          have hpow : (κ + 1) ^ m ≤ 2 * (κ + 1) ^ (m + 1) := by
            calc (κ + 1) ^ m = 1 * (κ + 1) ^ m := (one_mul _).symm
              _ ≤ (2 * (κ + 1)) * (κ + 1) ^ m := by gcongr
              _ = 2 * (κ + 1) ^ (m + 1) := by rw [pow_succ']; ring
          gcongr
  · have hk_le_p : (k : ℝ) ≤ p := Nat.floor_le hp.1
    have hk_lt_p : (k : ℝ) < p := lt_of_le_of_ne hk_le_p (Ne.symm hfl)
    have hk_lt_m : k < m := Nat.cast_lt.mp (lt_of_lt_of_le hk_lt_p hp.2)
    have hk_le_m : k ≤ m := hk_lt_m.le
    have hk1_le_m : k + 1 ≤ m := hk_lt_m
    set θ : ℝ := p - (k : ℝ)
    have hθ0 : 0 < θ := sub_pos.mpr hk_lt_p
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hS_comm : S.comp G = G.comp S := by
      simp only [S, posTypeResidual_def, sub_comp, comp_sub, id_comp, comp_id]
      congr 1
      rw [← comp_assoc, iteratedLavrentievOp_comm_self hG m hβ, comp_assoc]
    have hbound_nonneg : 0 ≤ 2 * (κ + 1) ^ (m + 1) * β ^ p := by positivity
    refine opNorm_le_bound _ hbound_nonneg fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set v : E := (S.comp (G ^ k)) u
    have hSp : (S.comp (G.posTypePow p)) u = G.posTypePow θ v := by
      have hp_eq : p = θ + (k : ℝ) := by simp [θ]
      rw [comp_apply, hp_eq,
        ← posTypePow_comp_posTypePow hG hθ0.le (Nat.cast_nonneg k),
        posTypePow_natCast, comp_apply, ← comp_apply S (G.posTypePow θ),
        posTypePow_comm_of_comm hG hS_comm θ, comp_apply]
      rfl
    have hGv_eq : G v = (S.comp (G ^ (k + 1))) u := by
      have hcomm_apply : G (S ((G ^ k) u)) = S (G ((G ^ k) u)) := by
        simpa using congrArg (fun T : E →L[ℝ] E ↦ T ((G ^ k) u)) hS_comm.symm
      simp only [v, comp_apply, hcomm_apply, pow_succ' G k, ContinuousLinearMap.mul_def]
    set C : ℝ := (κ + 1) ^ m
    have hC_pos : 0 < C := by positivity
    have hGv_le : ‖G v‖ ≤ (C * β ^ (k + 1)) * ‖u‖ := by
      rw [hGv_eq]
      exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_posTypeResidual_iteratedLavrentiev_pow_nat hG hk1_le_m hβ) (norm_nonneg u))
    have hv_le : ‖v‖ ≤ (C * β ^ k) * ‖u‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_posTypeResidual_iteratedLavrentiev_pow_nat hG hk_le_m hβ) (norm_nonneg u))
    rw [hSp]
    calc ‖G.posTypePow θ v‖
        ≤ 2 * (κ + 1) * ‖G v‖ ^ θ * ‖v‖ ^ (1 - θ) :=
          norm_posTypePow_apply_le_one hG hθ0 hθ1 v
      _ ≤ 2 * (κ + 1) * ((C * β ^ (k + 1)) * ‖u‖) ^ θ *
            ((C * β ^ k) * ‖u‖) ^ (1 - θ) := by gcongr
      _ = 2 * (κ + 1) * (C ^ θ * (β ^ ((k + 1 : ℕ) : ℝ)) ^ θ * ‖u‖ ^ θ) *
            (C ^ (1 - θ) * (β ^ (k : ℝ)) ^ (1 - θ) * ‖u‖ ^ (1 - θ)) := by
          rw [Real.mul_rpow (by positivity) hu_pos.le,
            Real.mul_rpow hC_pos.le (pow_nonneg hβ.le _),
            Real.mul_rpow (by positivity) hu_pos.le,
            Real.mul_rpow hC_pos.le (pow_nonneg hβ.le _),
            Real.rpow_natCast, Real.rpow_natCast]
      _ = 2 * (κ + 1) * (C ^ θ * C ^ (1 - θ)) *
            (β ^ (((k + 1 : ℕ) : ℝ) * θ) * β ^ ((k : ℝ) * (1 - θ))) *
            (‖u‖ ^ θ * ‖u‖ ^ (1 - θ)) := by
          rw [← Real.rpow_mul hβ.le, ← Real.rpow_mul hβ.le]; ring
      _ = 2 * (κ + 1) ^ (m + 1) * β ^ p * ‖u‖ := by
          rw [← Real.rpow_add hC_pos, ← Real.rpow_add hu_pos, ← Real.rpow_add hβ,
            add_sub_cancel, Real.rpow_one, Real.rpow_one]
          have hexp : ((k + 1 : ℕ) : ℝ) * θ + (k : ℝ) * (1 - θ) = p := by
            push_cast; simp only [θ]; ring
          rw [hexp]
          simp only [C, pow_succ']
          ring

/-- Bundled $m$-step iterated Lavrentiev regularization family ($m \ge 1$) for a positive-type
operator $G$, instantiating `PosTypeRegFamily` with qualification $p_0 = m$,
$c_* = \sum_{j=1}^m \kappa^j$, and $C_S = 2(\kappa + 1)^{m+1}$. -/
def iteratedLavrentievFamily [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {m : ℕ} (hm : 1 ≤ m) :
    G.PosTypeRegFamily (m : ℝ) (∑ j ∈ Finset.Icc 1 m, κ ^ j) (2 * (κ + 1) ^ (m + 1)) where
  regOp := G.iteratedLavrentievOp m
  p0_pos := Nat.cast_pos.mpr hm
  cStar_pos := Finset.sum_pos (fun j _ ↦ pow_pos hG.pos j)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  cS_pos := by have := hG.pos; positivity
  norm_regOp_le _ hβ := norm_iteratedLavrentievOp_le hG m hβ
  norm_residual_comp_pow_le _ _ hβ hp :=
    norm_posTypeResidual_iteratedLavrentiev_posTypePow hG m hp hβ
  comm_self _ hβ := iteratedLavrentievOp_comm_self hG m hβ

/-- Underlying operator family of `iteratedLavrentievFamily`. -/
@[simp, grind =]
theorem iteratedLavrentievFamily_regOp [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {m : ℕ} (hm : 1 ≤ m) :
    (G.iteratedLavrentievFamily hG hm).regOp = G.iteratedLavrentievOp m := by
  rw [iteratedLavrentievFamily]

/-- Companion residual operator of `iteratedLavrentievFamily`. -/
@[simp, grind =]
theorem iteratedLavrentievFamily_residual [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {m : ℕ} (hm : 1 ≤ m) (β : ℝ) :
    (G.iteratedLavrentievFamily hG hm).residual β =
      posTypeResidual G (G.iteratedLavrentievOp m) β := by
  rw [PosTypeRegFamily.residual_def, iteratedLavrentievFamily_regOp]

end IteratedLavrentiev

end ContinuousLinearMap
