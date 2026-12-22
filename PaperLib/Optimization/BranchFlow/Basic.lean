module

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Branch-Flow Power Network Equations and Second-Order Cone Relaxations

Baran--Wu branch-flow (DistFlow) equations and Farivar--Low rotated second-order cone programming
(SOCP) relaxations on directed electrical networks `(fromNode toNode : E → V)`: nodal conservation
with Ohmic losses and incidence decomposition (§1), Ohm voltage drop, box voltage limits, thermal
Lorentz cones, and rotated second-order cone branch relaxations (§2), coupled
`IsSOCPDistFlowFeasible` and lossless `IsLinDistFlowFeasible` systems (§3), closed-form uniqueness
and reverse-injection voltage monotonicity on radial feeders `Fin (n + 1)` (§4), and concrete
two-bus/three-bus AC-exact, strict-interior SOCP, nonconvexity, and sharpness witnesses (§5).

## Main declarations

- `Optimization.nodalNetBranchFlow`, `Optimization.nodalNetBranchFlowLinearMap`,
  `Optimization.nodalNetBranchFlow_zero_loss`, `Optimization.sum_nodalNetBranchFlow`,
  `Optimization.nodalNetBranchFlow_slack_eq_sum_nonSlack_sub_losses`.
- `Optimization.IsDistFlowOhm`, `Optimization.IsVoltageBounded`,
  `Optimization.IsBranchThermalBounded`,
  `Optimization.isBranchThermalBounded_iff_mem_secondOrderCone`,
  `Optimization.convex_isBranchThermalBounded`, `Optimization.IsBranchACExact`,
  `Optimization.IsBranchSOCPRelaxed`, `Optimization.IsBranchACExact.isBranchSOCPRelaxed`,
  `Optimization.isBranchSOCPRelaxed_iff_mem_rotatedSecondOrderCone`,
  `Optimization.convex_isBranchSOCPRelaxed`.
- `Optimization.IsSOCPDistFlowFeasible`, `Optimization.IsLinDistFlowFeasible`,
  `Optimization.isSOCPDistFlowFeasible_zero_iff`,
  `Optimization.isLinDistFlowFeasible_iff_isSOCPDistFlowFeasible_zero`,
  `Optimization.convex_isSOCPDistFlowFeasible`, `Optimization.convex_isLinDistFlowFeasible`.
- `Optimization.radialFrom`, `Optimization.radialTo`, `Optimization.radialBranchFlow`,
  `Optimization.radialVoltage`, `Optimization.isLinDistFlowFeasible_radial_iff`,
  `Optimization.radialVoltage_mono_pInj`, `Optimization.radialVoltage_lt_of_pInj_lt`.
- `Optimization.twoBus_acExact_socpFeasible_witness`,
  `Optimization.threeBus_acExact_socpFeasible_witness`,
  `Optimization.twoBus_strictInterior_socpFeasible_witness`,
  `Optimization.not_convex_isBranchACExact_twoBus`,
  `Optimization.not_isSOCPDistFlowFeasible_twoBus_voltageCap`,
  `Optimization.not_isSOCPDistFlowFeasible_twoBus_thermalCap`.

## References

* Alexander Konrad, Robert Gaugl, Christoph Maier, Sonja Wogrin, *Implementing Dynamic Power
  Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion
  Planning*, arXiv:2503.20619 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Nodal Branch-Flow Conservation and Loss Balance -/

section NodalFlow
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Net branch power delivered into vertex `i : V` along directed edges `fromNode toNode : E → V`,
where edge `e` sends `P e` out of `fromNode e`, incurs loss `r e * l e`, and delivers
`P e - r e * l e` into `toNode e`. -/
def nodalNetBranchFlow (fromNode toNode : E → V) (r P l : E → ℝ) (i : V) : ℝ :=
  ∑ e : E, ((if i = toNode e then P e - r e * l e else 0) - (if i = fromNode e then P e else 0))

theorem nodalNetBranchFlow_def (fromNode toNode : E → V) (r P l : E → ℝ) :
    nodalNetBranchFlow fromNode toNode r P l = fun i ↦ ∑ e : E,
      ((if i = toNode e then P e - r e * l e else 0) - (if i = fromNode e then P e else 0)) := rfl

@[simp, grind =] theorem nodalNetBranchFlow_apply (fromNode toNode : E → V) (r P l : E → ℝ)
    (i : V) : nodalNetBranchFlow fromNode toNode r P l i = ∑ e : E,
      ((if i = toNode e then P e - r e * l e else 0) - (if i = fromNode e then P e else 0)) := rfl

/-- Decomposition into lossless directed incidence flow minus incoming branch losses at `i`. -/
theorem nodalNetBranchFlow_eq_incidence_sub_loss (fromNode toNode : E → V) (r P l : E → ℝ)
    (i : V) : nodalNetBranchFlow fromNode toNode r P l i =
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i -
        ∑ e : E, if i = toNode e then r e * l e else 0 := by
  simp only [nodalNetBranchFlow_apply, mulVec, dotProduct,
    ElectricalNetwork.directedIncidenceMatrix_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring

/-- At zero squared current (`l = 0`), `nodalNetBranchFlow` equals `A *ᵥ P`. -/
@[simp] theorem nodalNetBranchFlow_zero_loss (fromNode toNode : E → V) (r P : E → ℝ) :
    nodalNetBranchFlow fromNode toNode r P 0 =
      ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P := by
  ext i; rw [nodalNetBranchFlow_eq_incidence_sub_loss]; simp

/-- Pointwise zero-current specialization of `nodalNetBranchFlow`. -/
theorem nodalNetBranchFlow_zero_loss_apply (fromNode toNode : E → V) (r P : E → ℝ) (i : V) :
    nodalNetBranchFlow fromNode toNode r P 0 i =
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i :=
  congrFun (nodalNetBranchFlow_zero_loss fromNode toNode r P) i

/-- Zero branch flows and zero branch currents produce zero net nodal flow. -/
theorem nodalNetBranchFlow_zero (fromNode toNode : E → V) (r : E → ℝ) :
    nodalNetBranchFlow fromNode toNode r 0 0 = 0 := by
  simp only [nodalNetBranchFlow_zero_loss, Matrix.mulVec_zero]

/-- Joint additivity of `nodalNetBranchFlow` in `(P, l)`. -/
theorem nodalNetBranchFlow_add (fromNode toNode : E → V) (r P₁ P₂ l₁ l₂ : E → ℝ) (i : V) :
    nodalNetBranchFlow fromNode toNode r (P₁ + P₂) (l₁ + l₂) i =
      nodalNetBranchFlow fromNode toNode r P₁ l₁ i +
        nodalNetBranchFlow fromNode toNode r P₂ l₂ i := by
  simp only [nodalNetBranchFlow_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring

/-- Joint scalar homogeneity of `nodalNetBranchFlow` in `(P, l)`. -/
theorem nodalNetBranchFlow_smul (fromNode toNode : E → V) (r : E → ℝ) (c : ℝ) (P l : E → ℝ)
    (i : V) : nodalNetBranchFlow fromNode toNode r (c • P) (c • l) i =
      c * nodalNetBranchFlow fromNode toNode r P l i := by
  simp only [nodalNetBranchFlow_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring

/-- Bundled `ℝ`-linear map sending `(P, l)` to `nodalNetBranchFlow fromNode toNode r P l`. -/
def nodalNetBranchFlowLinearMap (fromNode toNode : E → V) (r : E → ℝ) :
    ((E → ℝ) × (E → ℝ)) →ₗ[ℝ] (V → ℝ) where
  toFun pl := nodalNetBranchFlow fromNode toNode r pl.1 pl.2
  map_add' pl₁ pl₂ :=
    funext fun i ↦ nodalNetBranchFlow_add fromNode toNode r pl₁.1 pl₂.1 pl₁.2 pl₂.2 i
  map_smul' c pl := funext fun i ↦ nodalNetBranchFlow_smul fromNode toNode r c pl.1 pl.2 i

theorem nodalNetBranchFlowLinearMap_def (fromNode toNode : E → V) (r : E → ℝ)
    (pl : (E → ℝ) × (E → ℝ)) : nodalNetBranchFlowLinearMap fromNode toNode r pl =
      nodalNetBranchFlow fromNode toNode r pl.1 pl.2 := rfl

@[simp, grind =] theorem nodalNetBranchFlowLinearMap_apply (fromNode toNode : E → V) (r : E → ℝ)
    (pl : (E → ℝ) × (E → ℝ)) (i : V) : nodalNetBranchFlowLinearMap fromNode toNode r pl i =
      nodalNetBranchFlow fromNode toNode r pl.1 pl.2 i := rfl

/-- Global active-loss balance: summing `nodalNetBranchFlow` across all vertices equals
`- ∑ e, r e * l e`. -/
theorem sum_nodalNetBranchFlow [Fintype V] (fromNode toNode : E → V) (r P l : E → ℝ) :
    ∑ i : V, nodalNetBranchFlow fromNode toNode r P l i = -∑ e : E, r e * l e := by
  simp only [nodalNetBranchFlow_apply]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Slack-bus net-flow identity: if `nodalNetBranchFlow` equals `-pInj i` for all `i ≠ i₀`, then
net branch flow at `i₀` equals total non-slack injection minus total branch loss. -/
theorem nodalNetBranchFlow_slack_eq_sum_nonSlack_sub_losses [Fintype V]
    {fromNode toNode : E → V} {i₀ : V} {r P l : E → ℝ} {pInj : V → ℝ}
    (hbal : ∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P l i = -pInj i) :
    nodalNetBranchFlow fromNode toNode r P l i₀ =
      (∑ i ∈ Finset.univ.erase i₀, pInj i) - ∑ e : E, r e * l e := by
  have htot := sum_nodalNetBranchFlow fromNode toNode r P l
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
  have hnonSlack : ∑ i ∈ Finset.univ.erase i₀, nodalNetBranchFlow fromNode toNode r P l i =
      -∑ i ∈ Finset.univ.erase i₀, pInj i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hbal i (Finset.mem_erase.mp hi).1
  linarith
end NodalFlow

/-! ### 2. Ohm Voltage Drop, Voltage Bounds, Thermal Cone, and Rotated SOCP Cone -/

section BranchConstraints

private lemma norm_sq_fin_two_vec (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma convex_combo_const {a b c : ℝ} (hab : a + b = 1) : a * c + b * c = c := by
  rw [← add_mul, hab, one_mul]

variable {V E : Type*}

/-- Baran--Wu DistFlow Ohm voltage-drop relation across `fromNode toNode : E → V`. -/
def IsDistFlowOhm (fromNode toNode : E → V) (r x P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) : Prop :=
  ∀ e : E,
    v (toNode e) = v (fromNode e) - 2 * (r e * P e + x e * Q e) + ((r e) ^ 2 + (x e) ^ 2) * l e

theorem isDistFlowOhm_def (fromNode toNode : E → V) (r x P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsDistFlowOhm fromNode toNode r x P Q v l = ∀ e : E,
      v (toNode e) = v (fromNode e) - 2 * (r e * P e + x e * Q e) + ((r e) ^ 2 + (x e) ^ 2) * l e :=
  rfl

@[simp, grind =] theorem isDistFlowOhm_iff (fromNode toNode : E → V) (r x P Q : E → ℝ) (v : V → ℝ)
    (l : E → ℝ) : IsDistFlowOhm fromNode toNode r x P Q v l ↔ ∀ e : E,
      v (toNode e) = v (fromNode e) - 2 * (r e * P e + x e * Q e) + ((r e) ^ 2 + (x e) ^ 2) * l e :=
  .rfl

/-- Convexity of the solution set of the DistFlow Ohm voltage-drop equation. -/
theorem convex_isDistFlowOhm (fromNode toNode : E → V) (r x : E → ℝ) :
    Convex ℝ {z : (E → ℝ) × (E → ℝ) × (V → ℝ) × (E → ℝ) |
      IsDistFlowOhm fromNode toNode r x z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  intro z₁ hz₁ z₂ hz₂ a b _ _ _ e
  change a * z₁.2.2.1 (toNode e) + b * z₂.2.2.1 (toNode e) =
    (a * z₁.2.2.1 (fromNode e) + b * z₂.2.2.1 (fromNode e)) -
      2 * (r e * (a * z₁.1 e + b * z₂.1 e) + x e * (a * z₁.2.1 e + b * z₂.2.1 e)) +
      ((r e) ^ 2 + (x e) ^ 2) * (a * z₁.2.2.2 e + b * z₂.2.2.2 e)
  rw [hz₁ e, hz₂ e]; ring

/-- Pointwise box bounds `vMin i ≤ v i ≤ vMax i` on squared nodal voltage magnitudes. -/
def IsVoltageBounded (vMin vMax v : V → ℝ) : Prop := ∀ i : V, vMin i ≤ v i ∧ v i ≤ vMax i

theorem isVoltageBounded_def (vMin vMax v : V → ℝ) :
    IsVoltageBounded vMin vMax v = ∀ i : V, vMin i ≤ v i ∧ v i ≤ vMax i := rfl

@[simp, grind =] theorem isVoltageBounded_iff (vMin vMax v : V → ℝ) :
    IsVoltageBounded vMin vMax v ↔ ∀ i : V, vMin i ≤ v i ∧ v i ≤ vMax i := .rfl

/-- Any voltage-bounded profile witnesses `vMin i ≤ vMax i` at every vertex `i`. -/
theorem IsVoltageBounded.vMin_le_vMax {vMin vMax v : V → ℝ} (hv : IsVoltageBounded vMin vMax v)
    (i : V) : vMin i ≤ vMax i := (hv i).1.trans (hv i).2

/-- Relaxing `vMin` downward and `vMax` upward preserves `IsVoltageBounded`. -/
theorem IsVoltageBounded.mono {vMin vMin' vMax vMax' v : V → ℝ}
    (hlo : ∀ i, vMin' i ≤ vMin i) (hhi : ∀ i, vMax i ≤ vMax' i)
    (hv : IsVoltageBounded vMin vMax v) : IsVoltageBounded vMin' vMax' v :=
  fun i ↦ ⟨(hlo i).trans (hv i).1, (hv i).2.trans (hhi i)⟩

/-- Convexity of the box-bounded voltage set `{v | IsVoltageBounded vMin vMax v}`. -/
theorem convex_isVoltageBounded (vMin vMax : V → ℝ) :
    Convex ℝ {v : V → ℝ | IsVoltageBounded vMin vMax v} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab i
  change vMin i ≤ a * v₁ i + b * v₂ i ∧ a * v₁ i + b * v₂ i ≤ vMax i
  exact ⟨(convex_combo_const hab).symm.trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (hv₁ i).1 ha)
        (mul_le_mul_of_nonneg_left (hv₂ i).1 hb)),
    (add_le_add (mul_le_mul_of_nonneg_left (hv₁ i).2 ha)
        (mul_le_mul_of_nonneg_left (hv₂ i).2 hb)).trans_eq (convex_combo_const hab)⟩

/-- Apparent-power thermal capacity constraint `0 ≤ sMax e ∧ (P e)^2 + (Q e)^2 ≤ (sMax e)^2`. -/
def IsBranchThermalBounded (sMax P Q : E → ℝ) : Prop :=
  ∀ e : E, 0 ≤ sMax e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ (sMax e) ^ 2

theorem isBranchThermalBounded_def (sMax P Q : E → ℝ) :
    IsBranchThermalBounded sMax P Q =
      ∀ e : E, 0 ≤ sMax e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ (sMax e) ^ 2 := rfl

@[simp, grind =] theorem isBranchThermalBounded_iff (sMax P Q : E → ℝ) :
    IsBranchThermalBounded sMax P Q ↔
      ∀ e : E, 0 ≤ sMax e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ (sMax e) ^ 2 := .rfl

/-- Exact bridge between `IsBranchThermalBounded` and branchwise membership in
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem isBranchThermalBounded_iff_mem_secondOrderCone (sMax P Q : E → ℝ) :
    IsBranchThermalBounded sMax P Q ↔
      ∀ e : E, WithLp.toLp 2 (sMax e, (!₂[P e, Q e] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  refine forall_congr' fun e ↦ ?_
  rw [ProperCone.mem_secondOrderCone_iff]; simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  refine ⟨fun ⟨hs, hpq⟩ ↦ (sq_le_sq₀ (norm_nonneg _) hs).mp (by rwa [norm_sq_fin_two_vec]),
    fun hnorm ↦ ⟨(norm_nonneg _).trans hnorm, ?_⟩⟩
  rw [← norm_sq_fin_two_vec]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Every thermally bounded branch active flow satisfies `|P e| ≤ sMax e`. -/
theorem IsBranchThermalBounded.abs_active_le {sMax P Q : E → ℝ}
    (hth : IsBranchThermalBounded sMax P Q) (e : E) : |P e| ≤ sMax e :=
  (sq_le_sq₀ (abs_nonneg _) (hth e).1).mp (by nlinarith [(hth e).2, sq_abs (P e), sq_nonneg (Q e)])

/-- Every thermally bounded branch reactive flow satisfies `|Q e| ≤ sMax e`. -/
theorem IsBranchThermalBounded.abs_reactive_le {sMax P Q : E → ℝ}
    (hth : IsBranchThermalBounded sMax P Q) (e : E) : |Q e| ≤ sMax e :=
  (sq_le_sq₀ (abs_nonneg _) (hth e).1).mp (by nlinarith [(hth e).2, sq_abs (Q e), sq_nonneg (P e)])

/-- Relaxing `sMax` upward preserves `IsBranchThermalBounded`. -/
theorem IsBranchThermalBounded.mono {sMax sMax' P Q : E → ℝ}
    (hs : ∀ e, sMax e ≤ sMax' e) (hth : IsBranchThermalBounded sMax P Q) :
    IsBranchThermalBounded sMax' P Q := fun e ↦
  ⟨(hth e).1.trans (hs e), (hth e).2.trans (pow_le_pow_left₀ (hth e).1 (hs e) 2)⟩

/-- Joint convexity of `{pq : (E → ℝ) × (E → ℝ) | IsBranchThermalBounded sMax pq.1 pq.2}`. -/
theorem convex_isBranchThermalBounded (sMax : E → ℝ) :
    Convex ℝ {pq : (E → ℝ) × (E → ℝ) | IsBranchThermalBounded sMax pq.1 pq.2} := by
  intro pq₁ h₁ pq₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isBranchThermalBounded_iff_mem_secondOrderCone] at h₁ h₂ ⊢
  intro e
  have hcomb := (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))).convex
    (h₁ e) (h₂ e) ha hb hab
  have heq : a • WithLp.toLp 2 (sMax e, (!₂[pq₁.1 e, pq₁.2 e] : EuclideanSpace ℝ (Fin 2))) +
      b • WithLp.toLp 2 (sMax e, (!₂[pq₂.1 e, pq₂.2 e] : EuclideanSpace ℝ (Fin 2))) =
      WithLp.toLp 2 (sMax e,
        (!₂[(a • pq₁ + b • pq₂).1 e, (a • pq₁ + b • pq₂).2 e] : EuclideanSpace ℝ (Fin 2))) :=
    (WithLp.equiv 2 _).injective
      (Prod.ext (convex_combo_const hab) (by ext k; fin_cases k <;> simp))
  rwa [heq] at hcomb

/-- Exact nonlinear AC branch power-current relation `(P e)^2 + (Q e)^2 = v (fromNode e) * l e`. -/
def IsBranchACExact (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) : Prop :=
  (∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 = v (fromNode e) * l e

theorem isBranchACExact_def (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsBranchACExact fromNode P Q v l =
      ((∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 = v (fromNode e) * l e) := rfl

@[simp, grind =] theorem isBranchACExact_iff (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ)
    (l : E → ℝ) : IsBranchACExact fromNode P Q v l ↔
      (∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 = v (fromNode e) * l e := .rfl

/-- Farivar--Low SOCP branch relaxation `(P e)^2 + (Q e)^2 ≤ v (fromNode e) * l e`. -/
def IsBranchSOCPRelaxed (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) : Prop :=
  (∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ v (fromNode e) * l e

theorem isBranchSOCPRelaxed_def (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsBranchSOCPRelaxed fromNode P Q v l =
      ((∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ v (fromNode e) * l e) := rfl

@[simp, grind =] theorem isBranchSOCPRelaxed_iff (fromNode : E → V) (P Q : E → ℝ) (v : V → ℝ)
    (l : E → ℝ) : IsBranchSOCPRelaxed fromNode P Q v l ↔
      (∀ i : V, 0 ≤ v i) ∧ ∀ e : E, 0 ≤ l e ∧ (P e) ^ 2 + (Q e) ^ 2 ≤ v (fromNode e) * l e := .rfl

/-- Every AC-exact branch tuple satisfies the SOCP branch relaxation. -/
theorem IsBranchACExact.isBranchSOCPRelaxed {fromNode : E → V} {P Q : E → ℝ} {v : V → ℝ}
    {l : E → ℝ} (hac : IsBranchACExact fromNode P Q v l) :
    IsBranchSOCPRelaxed fromNode P Q v l := ⟨hac.1, fun e ↦ ⟨(hac.2 e).1, (hac.2 e).2.le⟩⟩

/-- AC exactness holds if and only if the SOCP branch relaxation holds together with
`v (fromNode e) * l e ≤ (P e)^2 + (Q e)^2` on every branch. -/
theorem isBranchACExact_iff_isBranchSOCPRelaxed_and_ge (fromNode : E → V) (P Q : E → ℝ)
    (v : V → ℝ) (l : E → ℝ) :
    IsBranchACExact fromNode P Q v l ↔ IsBranchSOCPRelaxed fromNode P Q v l ∧
      ∀ e : E, v (fromNode e) * l e ≤ (P e) ^ 2 + (Q e) ^ 2 :=
  ⟨fun hac ↦ ⟨hac.isBranchSOCPRelaxed, fun e ↦ (hac.2 e).2.ge⟩,
    fun ⟨hsoc, hge⟩ ↦ ⟨hsoc.1, fun e ↦ ⟨(hsoc.2 e).1, le_antisymm (hsoc.2 e).2 (hge e)⟩⟩⟩

/-- On a finite branch set, an SOCP-relaxed tuple is AC-exact if and only if the aggregate conic
relaxation gap `∑ e, (v (fromNode e) * l e - ((P e)^2 + (Q e)^2))` vanishes. -/
theorem isBranchACExact_iff_sum_gap_eq_zero [Fintype E] {fromNode : E → V} {P Q : E → ℝ}
    {v : V → ℝ} {l : E → ℝ} (hsoc : IsBranchSOCPRelaxed fromNode P Q v l) :
    IsBranchACExact fromNode P Q v l ↔
      ∑ e : E, (v (fromNode e) * l e - ((P e) ^ 2 + (Q e) ^ 2)) = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ sub_nonneg.mpr (hsoc.2 e).2),
    isBranchACExact_iff_isBranchSOCPRelaxed_and_ge]
  exact ⟨fun ⟨_, hge⟩ e _ ↦ sub_eq_zero.mpr (le_antisymm (hge e) (hsoc.2 e).2),
    fun hzero ↦ ⟨hsoc, fun e ↦ (sub_eq_zero.mp (hzero e (Finset.mem_univ e))).le⟩⟩

/-- Scalar per-branch membership in `rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem mem_rotatedSecondOrderCone_branch_iff (vi le Pe Qe : ℝ) :
    WithLp.toLp 2 (WithLp.toLp 2 (vi / 2, le), (!₂[Pe, Qe] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ vi ∧ 0 ≤ le ∧ Pe ^ 2 + Qe ^ 2 ≤ vi * le := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_sq_fin_two_vec]
  exact ⟨fun ⟨hvi, hle, hpq⟩ ↦ ⟨by linarith, hle, by linarith⟩,
    fun ⟨hvi, hle, hpq⟩ ↦ ⟨by linarith, hle, by linarith⟩⟩

/-- Exact bridge between `IsBranchSOCPRelaxed` and `rotatedSecondOrderCone`. -/
theorem isBranchSOCPRelaxed_iff_mem_rotatedSecondOrderCone (fromNode : E → V) (P Q : E → ℝ)
    (v : V → ℝ) (l : E → ℝ) : IsBranchSOCPRelaxed fromNode P Q v l ↔
      (∀ i : V, 0 ≤ v i) ∧ ∀ e : E,
        WithLp.toLp 2 (WithLp.toLp 2 (v (fromNode e) / 2, l e),
          (!₂[P e, Q e] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [isBranchSOCPRelaxed_iff]
  exact ⟨fun ⟨hv, he⟩ ↦ ⟨hv, fun e ↦ (mem_rotatedSecondOrderCone_branch_iff _ _ _ _).mpr
      ⟨hv (fromNode e), (he e).1, (he e).2⟩⟩,
    fun ⟨hv, he⟩ ↦ ⟨hv, fun e ↦ ((mem_rotatedSecondOrderCone_branch_iff _ _ _ _).mp (he e)).2⟩⟩

/-- Scalar per-branch membership in `interior (rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)))`.
-/
theorem mem_interior_rotatedSecondOrderCone_branch_iff (vi le Pe Qe : ℝ) :
    WithLp.toLp 2 (WithLp.toLp 2 (vi / 2, le), (!₂[Pe, Qe] : EuclideanSpace ℝ (Fin 2))) ∈
      interior (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) ↔
      0 < vi ∧ 0 < le ∧ Pe ^ 2 + Qe ^ 2 < vi * le := by
  rw [ProperCone.mem_interior_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_sq_fin_two_vec]
  exact ⟨fun ⟨hvi, hle, hpq⟩ ↦ ⟨by linarith, hle, by linarith⟩,
    fun ⟨hvi, hle, hpq⟩ ↦ ⟨by linarith, hle, by linarith⟩⟩

/-- Joint convexity of `IsBranchSOCPRelaxed` on `(E → ℝ) × (E → ℝ) × (V → ℝ) × (E → ℝ)`. -/
theorem convex_isBranchSOCPRelaxed (fromNode : E → V) :
    Convex ℝ {x : (E → ℝ) × (E → ℝ) × (V → ℝ) × (E → ℝ) |
      IsBranchSOCPRelaxed fromNode x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isBranchSOCPRelaxed_iff_mem_rotatedSecondOrderCone] at hx₁ hx₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx₁.1 i)) (mul_nonneg hb (hx₂.1 i)), fun e ↦ ?_⟩
  let z₁ : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (WithLp.toLp 2 (x₁.2.2.1 (fromNode e) / 2, x₁.2.2.2 e), !₂[x₁.1 e, x₁.2.1 e])
  let z₂ : WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (WithLp.toLp 2 (x₂.2.2.1 (fromNode e) / 2, x₂.2.2.2 e), !₂[x₂.1 e, x₂.2.1 e])
  have hcomb := (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))).convex
    (hx₁.2 e) (hx₂.2 e) ha hb hab
  have heq : a • z₁ + b • z₂ = WithLp.toLp 2
      (WithLp.toLp 2 ((a • x₁ + b • x₂).2.2.1 (fromNode e) / 2, (a • x₁ + b • x₂).2.2.2 e),
        (!₂[(a • x₁ + b • x₂).1 e, (a • x₁ + b • x₂).2.1 e] : EuclideanSpace ℝ (Fin 2))) := by
    refine (WithLp.equiv 2 _).injective (Prod.ext
      ((WithLp.equiv 2 _).injective (Prod.ext ?_ rfl)) (by ext k; fin_cases k <;> simp [z₁, z₂]))
    change a * (x₁.2.2.1 (fromNode e) / 2) + b * (x₂.2.2.1 (fromNode e) / 2) =
      (a * x₁.2.2.1 (fromNode e) + b * x₂.2.2.1 (fromNode e)) / 2; ring
  rwa [heq] at hcomb
end BranchConstraints

/-! ### 3. Full SOCP DistFlow and Lossless LinDistFlow Feasibility -/

section CoupledFeasibility
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Full Farivar--Low SOCP-relaxed DistFlow feasibility predicate on `fromNode toNode : E → V`. -/
def IsSOCPDistFlowFeasible (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ) (r x sMax : E → ℝ)
    (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) : Prop :=
  v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P l i = -pInj i) ∧
    (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode x Q l i = -qInj i) ∧
    IsDistFlowOhm fromNode toNode r x P Q v l ∧ IsBranchSOCPRelaxed fromNode P Q v l ∧
    IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q

theorem isSOCPDistFlowFeasible_def (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v l =
      (v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P l i = -pInj i) ∧
        (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode x Q l i = -qInj i) ∧
        IsDistFlowOhm fromNode toNode r x P Q v l ∧ IsBranchSOCPRelaxed fromNode P Q v l ∧
        IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q) := rfl

@[simp, grind =] theorem isSOCPDistFlowFeasible_iff (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v l ↔
      v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P l i = -pInj i) ∧
        (∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode x Q l i = -qInj i) ∧
        IsDistFlowOhm fromNode toNode r x P Q v l ∧ IsBranchSOCPRelaxed fromNode P Q v l ∧
        IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q := .rfl

/-- Baran--Wu lossless linearized branch-flow (`LinDistFlow`) feasibility predicate. -/
def IsLinDistFlowFeasible (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ) (r x sMax : E → ℝ)
    (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) : Prop :=
  v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ →
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i = -pInj i) ∧
    (∀ i : V, i ≠ i₀ →
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ Q) i = -qInj i) ∧
    IsDistFlowOhm fromNode toNode r x P Q v 0 ∧ (∀ i : V, 0 ≤ v i) ∧
    IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q

theorem isLinDistFlowFeasible_def (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) :
    IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v =
      (v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ →
          (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i = -pInj i) ∧
        (∀ i : V, i ≠ i₀ →
          (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ Q) i = -qInj i) ∧
        IsDistFlowOhm fromNode toNode r x P Q v 0 ∧ (∀ i : V, 0 ≤ v i) ∧
        IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q) := rfl

@[simp, grind =] theorem isLinDistFlowFeasible_iff (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) :
    IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v ↔
      v i₀ = v₀ ∧ (∀ i : V, i ≠ i₀ →
          (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i = -pInj i) ∧
        (∀ i : V, i ≠ i₀ →
          (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ Q) i = -qInj i) ∧
        IsDistFlowOhm fromNode toNode r x P Q v 0 ∧ (∀ i : V, 0 ≤ v i) ∧
        IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q := .rfl

/-- Evaluating `IsSOCPDistFlowFeasible` at zero squared current (`l = 0`) is equivalent to
`IsLinDistFlowFeasible` together with zero active and reactive branch flows (`P = 0 ∧ Q = 0`). -/
theorem isSOCPDistFlowFeasible_zero_iff (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) :
    IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v 0 ↔
      IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v ∧
        P = 0 ∧ Q = 0 := by
  simp only [isSOCPDistFlowFeasible_iff, isLinDistFlowFeasible_iff, nodalNetBranchFlow_zero_loss,
    isBranchSOCPRelaxed_iff, Pi.zero_apply, mul_zero, le_refl, true_and]
  refine ⟨fun ⟨hv₀, hp, hq, hohm, ⟨hv, hpq⟩, hvb, hth⟩ ↦
      ⟨⟨hv₀, hp, hq, hohm, hv, hvb, hth⟩,
        funext fun e ↦ by change P e = 0; nlinarith [hpq e, sq_nonneg (P e), sq_nonneg (Q e)],
        funext fun e ↦ by change Q e = 0; nlinarith [hpq e, sq_nonneg (P e), sq_nonneg (Q e)]⟩,
    fun ⟨⟨hv₀, hp, hq, hohm, hv, hvb, hth⟩, hP0, hQ0⟩ ↦ ?_⟩
  subst hP0; subst hQ0; exact ⟨hv₀, hp, hq, hohm, ⟨hv, fun _ ↦ by norm_num⟩, hvb, hth⟩

/-- At zero branch flow (`P = 0`, `Q = 0`), `IsLinDistFlowFeasible` coincides with
`IsSOCPDistFlowFeasible` at zero squared current (`l = 0`). -/
theorem isLinDistFlowFeasible_iff_isSOCPDistFlowFeasible_zero (fromNode toNode : E → V) (i₀ : V)
    (v₀ : ℝ) (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) (v : V → ℝ) :
    IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj 0 0 v ↔
      IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj 0 0 v 0 := by
  rw [isSOCPDistFlowFeasible_zero_iff]; simp

/-- On a zero-impedance network (`r = 0`, `x = 0`) with `0 < v (fromNode e)` on every branch,
`IsLinDistFlowFeasible` is equivalent to AC-exact `IsSOCPDistFlowFeasible` under
`l e := ((P e)^2 + (Q e)^2) / v (fromNode e)`. -/
theorem isLinDistFlowFeasible_iff_acExact_of_zero_impedance {fromNode toNode : E → V} {i₀ : V}
    {v₀ : ℝ} {sMax : E → ℝ} {vMin vMax pInj qInj : V → ℝ} {P Q : E → ℝ} {v : V → ℝ}
    (hvpos : ∀ e : E, 0 < v (fromNode e)) :
    IsLinDistFlowFeasible fromNode toNode i₀ v₀ 0 0 sMax vMin vMax pInj qInj P Q v ↔
      let l : E → ℝ := fun e ↦ ((P e) ^ 2 + (Q e) ^ 2) / v (fromNode e)
      IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ 0 0 sMax vMin vMax pInj qInj P Q v l ∧
        IsBranchACExact fromNode P Q v l := by
  dsimp only; set l : E → ℝ := fun e ↦ ((P e) ^ 2 + (Q e) ^ 2) / v (fromNode e)
  have hflow_zero : ∀ w : E → ℝ, nodalNetBranchFlow fromNode toNode 0 w l =
      ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ w := fun w ↦ by
    ext i; rw [nodalNetBranchFlow_eq_incidence_sub_loss]; simp
  have hohm_iff : IsDistFlowOhm fromNode toNode 0 0 P Q v l ↔
      IsDistFlowOhm fromNode toNode 0 0 P Q v 0 := by simp [isDistFlowOhm_iff]
  refine ⟨fun ⟨hv₀, hp, hq, hohm, hv, hvb, hth⟩ ↦ ?_,
    fun ⟨⟨hv₀, hp, hq, hohm, hsoc, hvb, hth⟩, _⟩ ↦
      ⟨hv₀, by simpa only [hflow_zero] using hp, by simpa only [hflow_zero] using hq,
        hohm_iff.mp hohm, hsoc.1, hvb, hth⟩⟩
  have hac : IsBranchACExact fromNode P Q v l := ⟨hv, fun e ↦
    ⟨div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hvpos e).le,
      (mul_div_cancel₀ _ (hvpos e).ne').symm⟩⟩
  exact ⟨⟨hv₀, by simpa only [hflow_zero] using hp, by simpa only [hflow_zero] using hq,
    hohm_iff.mpr hohm, hac.isBranchSOCPRelaxed, hvb, hth⟩, hac⟩

private lemma nodalNetBranchFlow_combo_eq {fromNode toNode : E → V} {i₀ : V} {r : E → ℝ}
    {inj : V → ℝ} {P₁ P₂ l₁ l₂ : E → ℝ} {a b : ℝ} (hab : a + b = 1)
    (h₁ : ∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P₁ l₁ i = -inj i)
    (h₂ : ∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r P₂ l₂ i = -inj i) :
    ∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode r (a • P₁ + b • P₂) (a • l₁ + b • l₂) i =
      -inj i := fun i hi ↦ by
  rw [nodalNetBranchFlow_add, nodalNetBranchFlow_smul, nodalNetBranchFlow_smul, h₁ i hi, h₂ i hi]
  exact convex_combo_const hab

/-- Joint convexity of the Farivar--Low SOCP DistFlow feasible set in
`(E → ℝ) × (E → ℝ) × (V → ℝ) × (E → ℝ)`. -/
theorem convex_isSOCPDistFlowFeasible (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) :
    Convex ℝ {z : (E → ℝ) × (E → ℝ) × (V → ℝ) × (E → ℝ) |
      IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj
        z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  intro z₁ ⟨hv₀₁, hp₁, hq₁, hohm₁, hsoc₁, hvb₁, hth₁⟩
    z₂ ⟨hv₀₂, hp₂, hq₂, hohm₂, hsoc₂, hvb₂, hth₂⟩ a b ha hb hab
  exact ⟨by change a * z₁.2.2.1 i₀ + b * z₂.2.2.1 i₀ = v₀; rw [hv₀₁, hv₀₂]
            exact convex_combo_const hab,
    nodalNetBranchFlow_combo_eq hab hp₁ hp₂, nodalNetBranchFlow_combo_eq hab hq₁ hq₂,
    convex_isDistFlowOhm fromNode toNode r x hohm₁ hohm₂ ha hb hab,
    convex_isBranchSOCPRelaxed fromNode hsoc₁ hsoc₂ ha hb hab,
    convex_isVoltageBounded vMin vMax hvb₁ hvb₂ ha hb hab,
    @convex_isBranchThermalBounded E sMax (z₁.1, z₁.2.1) hth₁ (z₂.1, z₂.2.1) hth₂ a b ha hb hab⟩

/-- Joint convexity of the lossless `LinDistFlow` feasible set in
`(E → ℝ) × (E → ℝ) × (V → ℝ)`. -/
theorem convex_isLinDistFlowFeasible (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ)
    (r x sMax : E → ℝ) (vMin vMax pInj qInj : V → ℝ) :
    Convex ℝ {z : (E → ℝ) × (E → ℝ) × (V → ℝ) |
      IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj
        z.1 z.2.1 z.2.2} := by
  intro z₁ ⟨hv₀₁, hp₁, hq₁, hohm₁, hv₁, hvb₁, hth₁⟩
    z₂ ⟨hv₀₂, hp₂, hq₂, hohm₂, hv₂, hvb₂, hth₂⟩ a b ha hb hab
  have hp := nodalNetBranchFlow_combo_eq (r := (0 : E → ℝ)) (l₁ := 0) (l₂ := 0) hab
    (by simpa only [nodalNetBranchFlow_zero_loss] using hp₁)
    (by simpa only [nodalNetBranchFlow_zero_loss] using hp₂)
  have hq := nodalNetBranchFlow_combo_eq (r := (0 : E → ℝ)) (l₁ := 0) (l₂ := 0) hab
    (by simpa only [nodalNetBranchFlow_zero_loss] using hq₁)
    (by simpa only [nodalNetBranchFlow_zero_loss] using hq₂)
  simp only [smul_zero, add_zero, nodalNetBranchFlow_zero_loss] at hp hq
  refine ⟨by change a * z₁.2.2 i₀ + b * z₂.2.2 i₀ = v₀; rw [hv₀₁, hv₀₂]
             exact convex_combo_const hab,
    hp, hq, ?_, fun i ↦ add_nonneg (mul_nonneg ha (hv₁ i)) (mul_nonneg hb (hv₂ i)),
    convex_isVoltageBounded vMin vMax hvb₁ hvb₂ ha hb hab,
    @convex_isBranchThermalBounded E sMax (z₁.1, z₁.2.1) hth₁ (z₂.1, z₂.2.1) hth₂ a b ha hb hab⟩
  simpa using @convex_isDistFlowOhm V E fromNode toNode r x
    (z₁.1, z₁.2.1, z₁.2.2, 0) hohm₁ (z₂.1, z₂.2.1, z₂.2.2, 0) hohm₂ a b ha hb hab

section SlackAndMono
variable {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax sMax' : E → ℝ}
  {vMin vMin' vMax vMax' pInj qInj : V → ℝ} {P Q : E → ℝ} {v : V → ℝ} {l : E → ℝ}

/-- Slack-bus active power net-flow identity for any `IsSOCPDistFlowFeasible` tuple. -/
theorem IsSOCPDistFlowFeasible.slack_active_flow [Fintype V]
    (h : IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v l) :
    nodalNetBranchFlow fromNode toNode r P l i₀ =
      (∑ i ∈ Finset.univ.erase i₀, pInj i) - ∑ e : E, r e * l e :=
  nodalNetBranchFlow_slack_eq_sum_nonSlack_sub_losses h.2.1

/-- Slack-bus reactive power net-flow identity for any `IsSOCPDistFlowFeasible` tuple. -/
theorem IsSOCPDistFlowFeasible.slack_reactive_flow [Fintype V]
    (h : IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v l) :
    nodalNetBranchFlow fromNode toNode x Q l i₀ =
      (∑ i ∈ Finset.univ.erase i₀, qInj i) - ∑ e : E, x e * l e :=
  nodalNetBranchFlow_slack_eq_sum_nonSlack_sub_losses h.2.2.1

private lemma lossless_slack_flow [Fintype V] {inj : V → ℝ}
    (h : ∀ i : V, i ≠ i₀ →
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i = -inj i) :
    (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i₀ =
      ∑ i ∈ Finset.univ.erase i₀, inj i := by
  have hbal : ∀ i : V, i ≠ i₀ → nodalNetBranchFlow fromNode toNode 0 P 0 i = -inj i := by
    simpa only [nodalNetBranchFlow_zero_loss] using h
  have hs := nodalNetBranchFlow_slack_eq_sum_nonSlack_sub_losses hbal
  rw [nodalNetBranchFlow_zero_loss_apply] at hs; simpa using hs

/-- Slack-bus active power net-flow identity for any lossless `IsLinDistFlowFeasible` triple. -/
theorem IsLinDistFlowFeasible.slack_active_flow [Fintype V]
    (h : IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v) :
    (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P) i₀ =
      ∑ i ∈ Finset.univ.erase i₀, pInj i := lossless_slack_flow h.2.1

/-- Slack-bus reactive power net-flow identity for any lossless `IsLinDistFlowFeasible` triple. -/
theorem IsLinDistFlowFeasible.slack_reactive_flow [Fintype V]
    (h : IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v) :
    (ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ Q) i₀ =
      ∑ i ∈ Finset.univ.erase i₀, qInj i := lossless_slack_flow h.2.2.1

/-- Relaxing `vMin`, `vMax`, and `sMax` preserves `IsSOCPDistFlowFeasible`. -/
theorem IsSOCPDistFlowFeasible.mono_bounds
    (hlo : ∀ i, vMin' i ≤ vMin i) (hhi : ∀ i, vMax i ≤ vMax' i) (hs : ∀ e, sMax e ≤ sMax' e)
    (hf : IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v l) :
    IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax' vMin' vMax' pInj qInj P Q v l :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1.mono hlo hhi,
    hf.2.2.2.2.2.2.mono hs⟩

/-- Relaxing `vMin`, `vMax`, and `sMax` preserves `IsLinDistFlowFeasible`. -/
theorem IsLinDistFlowFeasible.mono_bounds
    (hlo : ∀ i, vMin' i ≤ vMin i) (hhi : ∀ i, vMax i ≤ vMax' i) (hs : ∀ e, sMax e ≤ sMax' e)
    (hf : IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax pInj qInj P Q v) :
    IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax' vMin' vMax' pInj qInj P Q v :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1.mono hlo hhi,
    hf.2.2.2.2.2.2.mono hs⟩
end SlackAndMono
end CoupledFeasibility

/-! ### 4. Radial Line Feeder Closed-Form Theory on `Fin (n + 1)` -/

section RadialFeeder

/-- Sending-end map `k ↦ k.castSucc` of the `(n + 1)`-bus radial line feeder `0 → 1 → ⋯ → n`. -/
def radialFrom (n : ℕ) : Fin n → Fin (n + 1) := Fin.castSucc

theorem radialFrom_def (n : ℕ) : radialFrom n = Fin.castSucc := rfl

@[simp, grind =] theorem radialFrom_apply (n : ℕ) (k : Fin n) : radialFrom n k = k.castSucc := rfl

/-- Receiving-end map `k ↦ k.succ` of the `(n + 1)`-bus radial line feeder `0 → 1 → ⋯ → n`. -/
def radialTo (n : ℕ) : Fin n → Fin (n + 1) := Fin.succ

theorem radialTo_def (n : ℕ) : radialTo n = Fin.succ := rfl

@[simp, grind =] theorem radialTo_apply (n : ℕ) (k : Fin n) : radialTo n k = k.succ := rfl

/-- Closed-form lossless branch flow on branch `k` of `0 → 1 → ⋯ → n`. -/
def radialBranchFlow {n : ℕ} (inj : Fin (n + 1) → ℝ) (k : Fin n) : ℝ :=
  -∑ j : Fin (n + 1) with k.castSucc < j, inj j

theorem radialBranchFlow_def {n : ℕ} (inj : Fin (n + 1) → ℝ) :
    radialBranchFlow inj = fun k ↦ -∑ j : Fin (n + 1) with k.castSucc < j, inj j := rfl

@[simp, grind =] theorem radialBranchFlow_apply {n : ℕ} (inj : Fin (n + 1) → ℝ) (k : Fin n) :
    radialBranchFlow inj k = -∑ j : Fin (n + 1) with k.castSucc < j, inj j := rfl

/-- Closed-form lossless squared voltage profile along `0 → 1 → ⋯ → n` with slack voltage `v₀`. -/
def radialVoltage {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  v₀ - 2 * ∑ k : Fin n with k.succ ≤ j, (r k * P k + x k * Q k)

theorem radialVoltage_def {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ) :
    radialVoltage v₀ r x P Q =
      fun j ↦ v₀ - 2 * ∑ k : Fin n with k.succ ≤ j, (r k * P k + x k * Q k) := rfl

@[simp, grind =] theorem radialVoltage_apply {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ)
    (j : Fin (n + 1)) : radialVoltage v₀ r x P Q j =
      v₀ - 2 * ∑ k : Fin n with k.succ ≤ j, (r k * P k + x k * Q k) := rfl

/-- Downstream cut conservation with losses on a radial feeder: summing `nodalNetBranchFlow` across
all buses `j > k.castSucc` downstream of branch `k` recovers `P k` minus downstream branch losses
`∑ e with k ≤ e, r e * l e`. -/
theorem sum_downstream_nodalNetBranchFlow_radial {n : ℕ} (r P l : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin (n + 1) with k.castSucc < j,
      nodalNetBranchFlow (radialFrom n) (radialTo n) r P l j) =
      P k - ∑ e : Fin n with k ≤ e, r e * l e := by
  rw [radialFrom_def, radialTo_def]
  simp only [nodalNetBranchFlow_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ e : Fin n,
      (∑ j : Fin (n + 1) with k.castSucc < j,
        ((if j = e.succ then P e - r e * l e else 0) - (if j = e.castSucc then P e else 0))) =
      (if e = k then P e else 0) - (if k ≤ e then r e * l e else 0) := fun e ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
    rcases lt_trichotomy e k with hlt | rfl | hgt
    · simp [hlt.not_ge, hlt.ne, not_lt.mpr hlt.le]
    · simp
    · simp [hgt.le, hgt, hgt.ne']
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ k, Finset.sum_filter]; simp

/-- Lossless downstream cut identity on a radial feeder: summing `(A *ᵥ P) j` over `j > k.castSucc`
recovers `P k`. -/
theorem sum_downstream_incidence_radial {n : ℕ} (P : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin (n + 1) with k.castSucc < j,
      (ElectricalNetwork.directedIncidenceMatrix (radialFrom n) (radialTo n) *ᵥ P) j) = P k := by
  simpa only [nodalNetBranchFlow_zero_loss_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    sub_zero] using sum_downstream_nodalNetBranchFlow_radial (0 : Fin n → ℝ) P 0 k

private lemma incidence_radial_succ_apply {n : ℕ} (P : Fin n → ℝ) (m : Fin n) :
    (ElectricalNetwork.directedIncidenceMatrix (radialFrom n) (radialTo n) *ᵥ P) m.succ =
      P m - ∑ k : Fin n, if m.succ = k.castSucc then P k else 0 := by
  rw [mulVec, dotProduct, radialFrom_def, radialTo_def]
  simp only [ElectricalNetwork.directedIncidenceMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Exact characterization of non-slack lossless nodal balance on the radial feeder
`0 → 1 → ⋯ → n`: `(A *ᵥ P) j = -inj j` for all `j ≠ 0` if and only if `P = radialBranchFlow inj`.
-/
theorem radial_nonSlack_balance_iff {n : ℕ} (inj : Fin (n + 1) → ℝ) (P : Fin n → ℝ) :
    (∀ j : Fin (n + 1), j ≠ 0 →
      (ElectricalNetwork.directedIncidenceMatrix (radialFrom n) (radialTo n) *ᵥ P) j = -inj j) ↔
      P = radialBranchFlow inj := by
  refine ⟨fun hbal ↦ funext fun k ↦ ?_, fun hP j hj ↦ ?_⟩
  · rw [← sum_downstream_incidence_radial P k, radialBranchFlow_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      hbal j (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (Finset.mem_filter.mp hj).2))
  · subst hP; obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    rw [incidence_radial_succ_apply]
    by_cases hm : m.val + 1 < n
    · let m' : Fin n := ⟨m.val + 1, hm⟩
      have hout : (∑ k : Fin n, if m.succ = k.castSucc then radialBranchFlow inj k else 0) =
          radialBranchFlow inj m' := by
        have hiff : ∀ k : Fin n, m.succ = k.castSucc ↔ m' = k := fun k ↦ by simp [m', Fin.ext_iff]
        simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun u : Fin (n + 1) ↦ m.castSucc < u) =
          insert m.succ (Finset.univ.filter fun u : Fin (n + 1) ↦ m'.castSucc < u) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, m']; omega
      have hnotmem : m.succ ∉ Finset.univ.filter fun u : Fin (n + 1) ↦ m'.castSucc < u := by
        simp [m', Fin.lt_def]
      rw [hout, radialBranchFlow_apply, radialBranchFlow_apply, hfilt, Finset.sum_insert hnotmem]
      ring
    · have hout : (∑ k : Fin n, if m.succ = k.castSucc then radialBranchFlow inj k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hm (by
          have hv : m.val + 1 = k.val := by simpa [Fin.ext_iff] using heq
          omega))
      have hfilt : (Finset.univ.filter fun u : Fin (n + 1) ↦ m.castSucc < u) = {m.succ} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        have := m.isLt; have := u.isLt; omega
      rw [hout, sub_zero, radialBranchFlow_apply, hfilt, Finset.sum_singleton]

private lemma radialVoltage_zero {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ) :
    radialVoltage v₀ r x P Q 0 = v₀ := by
  rw [radialVoltage_apply]
  have hemp : (Finset.univ.filter fun k : Fin n ↦ k.succ ≤ (0 : Fin (n + 1))) = ∅ := by ext k; simp
  rw [hemp, Finset.sum_empty, mul_zero, sub_zero]

private lemma radialVoltage_succ {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ) (k : Fin n) :
    radialVoltage v₀ r x P Q k.succ =
      radialVoltage v₀ r x P Q k.castSucc - 2 * (r k * P k + x k * Q k) := by
  simp only [radialVoltage_apply]
  have hfilt : (Finset.univ.filter fun m : Fin n ↦ m.succ ≤ k.succ) =
      insert k (Finset.univ.filter fun m : Fin n ↦ m.succ ≤ k.castSucc) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have hnotmem : k ∉ Finset.univ.filter fun m : Fin n ↦ m.succ ≤ k.castSucc := by simp [Fin.le_def]
  rw [hfilt, Finset.sum_insert hnotmem]; ring

/-- Exact characterization of lossless Ohm voltage drops along the radial feeder `0 → 1 → ⋯ → n`
with slack boundary condition `v 0 = v₀`. -/
theorem radial_ohm_zero_loss_iff {n : ℕ} (v₀ : ℝ) (r x P Q : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    (v 0 = v₀ ∧ IsDistFlowOhm (radialFrom n) (radialTo n) r x P Q v 0) ↔
      v = radialVoltage v₀ r x P Q := by
  refine ⟨fun ⟨hv₀, hohm⟩ ↦ funext fun j ↦ ?_, fun hv ↦ ?_⟩
  · induction j using Fin.induction with
    | zero => rw [hv₀, radialVoltage_zero]
    | succ k ih =>
      have hk := hohm k
      simp only [radialFrom_apply, radialTo_apply, Pi.zero_apply, mul_zero, add_zero] at hk
      rw [hk, ih, radialVoltage_succ]
  · subst hv; refine ⟨radialVoltage_zero v₀ r x P Q, fun k ↦ ?_⟩
    simp only [radialFrom_apply, radialTo_apply, Pi.zero_apply, mul_zero, add_zero]
    exact radialVoltage_succ v₀ r x P Q k

/-- **Closed-form uniqueness and feasibility characterization of `IsLinDistFlowFeasible` on radial
line feeders** `0 → 1 → ⋯ → n` with slack bus `0`. -/
theorem isLinDistFlowFeasible_radial_iff {n : ℕ} (v₀ : ℝ) (r x sMax : Fin n → ℝ)
    (vMin vMax pInj qInj : Fin (n + 1) → ℝ) (P Q : Fin n → ℝ) (v : Fin (n + 1) → ℝ) :
    IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax vMin vMax pInj qInj P Q v ↔
      P = radialBranchFlow pInj ∧ Q = radialBranchFlow qInj ∧
        v = radialVoltage v₀ r x (radialBranchFlow pInj) (radialBranchFlow qInj) ∧
        (∀ j, 0 ≤ v j) ∧ IsVoltageBounded vMin vMax v ∧ IsBranchThermalBounded sMax P Q := by
  rw [isLinDistFlowFeasible_iff, radial_nonSlack_balance_iff pInj P,
    radial_nonSlack_balance_iff qInj Q]
  refine ⟨fun ⟨hv₀, rfl, rfl, hohm, hv, hvb, hth⟩ ↦
      ⟨rfl, rfl, (radial_ohm_zero_loss_iff v₀ r x _ _ v).mp ⟨hv₀, hohm⟩, hv, hvb, hth⟩,
    fun ⟨rfl, rfl, hv_eq, hv, hvb, hth⟩ ↦ ?_⟩
  obtain ⟨hv₀, hohm⟩ := (radial_ohm_zero_loss_iff v₀ r x _ _ v).mpr hv_eq
  exact ⟨hv₀, rfl, rfl, hohm, hv, hvb, hth⟩

/-- Uniqueness of the lossless `LinDistFlow` state `(P, Q, v)` on any radial line feeder. -/
theorem IsLinDistFlowFeasible.radial_unique {n : ℕ} {v₀ : ℝ} {r x sMax₁ sMax₂ : Fin n → ℝ}
    {vMin₁ vMin₂ vMax₁ vMax₂ pInj qInj : Fin (n + 1) → ℝ} {P₁ Q₁ P₂ Q₂ : Fin n → ℝ}
    {v₁ v₂ : Fin (n + 1) → ℝ}
    (h₁ : IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax₁ vMin₁ vMax₁
      pInj qInj P₁ Q₁ v₁)
    (h₂ : IsLinDistFlowFeasible (radialFrom n) (radialTo n) 0 v₀ r x sMax₂ vMin₂ vMax₂
      pInj qInj P₂ Q₂ v₂) : P₁ = P₂ ∧ Q₁ = Q₂ ∧ v₁ = v₂ := by
  rw [isLinDistFlowFeasible_radial_iff] at h₁ h₂
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.1.trans h₂.2.2.1.symm⟩

/-- Exact active-injection difference formula for `radialVoltage` under identical reactive
injections `qInj`. -/
theorem radialVoltage_sub_radialVoltage_of_eq_qInj {n : ℕ} (v₀ : ℝ) (r x : Fin n → ℝ)
    (pInj₁ pInj₂ qInj : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    radialVoltage v₀ r x (radialBranchFlow pInj₂) (radialBranchFlow qInj) j -
      radialVoltage v₀ r x (radialBranchFlow pInj₁) (radialBranchFlow qInj) j =
      2 * ∑ k : Fin n with k.succ ≤ j,
        r k * ∑ m : Fin (n + 1) with k.castSucc < m, (pInj₂ m - pInj₁ m) := by
  simp only [radialVoltage_apply, radialBranchFlow_apply]
  rw [show ∀ a b : ℝ, (v₀ - 2 * a) - (v₀ - 2 * b) = 2 * (b - a) from fun _ _ ↦ by ring,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_sub_distrib]; ring

/-- **Downstream voltage monotonicity under reverse active injection**: when `0 ≤ r k` for all `k`
and `pInj₁ ≤ pInj₂` at fixed `qInj`, `radialVoltage` increases at every bus `j`. -/
theorem radialVoltage_mono_pInj {n : ℕ} (v₀ : ℝ) {r : Fin n → ℝ} (hr : ∀ k, 0 ≤ r k)
    (x : Fin n → ℝ) {pInj₁ pInj₂ : Fin (n + 1) → ℝ} (hp : pInj₁ ≤ pInj₂)
    (qInj : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    radialVoltage v₀ r x (radialBranchFlow pInj₁) (radialBranchFlow qInj) j ≤
      radialVoltage v₀ r x (radialBranchFlow pInj₂) (radialBranchFlow qInj) j := by
  rw [← sub_nonneg, radialVoltage_sub_radialVoltage_of_eq_qInj]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hr k) (Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr (hp m)))

/-- **Strict downstream voltage rise under reverse active injection**: when `0 ≤ r k` for all `k`,
`pInj₁ ≤ pInj₂`, and some upstream branch `k` (`k.succ ≤ j`) with `0 < r k` precedes a bus `j₀`
(`k.castSucc < j₀`) with `pInj₁ j₀ < pInj₂ j₀`, the squared voltage at bus `j` strictly increases.
-/
theorem radialVoltage_lt_of_pInj_lt {n : ℕ} (v₀ : ℝ) {r : Fin n → ℝ} (hr : ∀ k, 0 ≤ r k)
    (x : Fin n → ℝ) {pInj₁ pInj₂ : Fin (n + 1) → ℝ} (hp : pInj₁ ≤ pInj₂)
    (qInj : Fin (n + 1) → ℝ) {j : Fin (n + 1)} {k : Fin n} {j₀ : Fin (n + 1)}
    (hkj : k.succ ≤ j) (hkj₀ : k.castSucc < j₀) (hrk : 0 < r k) (hp₀ : pInj₁ j₀ < pInj₂ j₀) :
    radialVoltage v₀ r x (radialBranchFlow pInj₁) (radialBranchFlow qInj) j <
      radialVoltage v₀ r x (radialBranchFlow pInj₂) (radialBranchFlow qInj) j := by
  rw [← sub_pos, radialVoltage_sub_radialVoltage_of_eq_qInj]
  refine mul_pos zero_lt_two (Finset.sum_pos'
    (fun k' _ ↦ mul_nonneg (hr k') (Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr (hp m)))
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩, ?_⟩)
  exact mul_pos hrk (Finset.sum_pos' (fun m _ ↦ sub_nonneg.mpr (hp m))
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hkj₀⟩, sub_pos.mpr hp₀⟩)

end RadialFeeder

/-! ### 5. Concrete Benchmark Witnesses and Sharpness Counterexamples -/

section BenchmarkWitnesses

private lemma nodalNetBranchFlow_twoBus_one (r P l : Fin 1 → ℝ) :
    nodalNetBranchFlow (radialFrom 1) (radialTo 1) r P l 1 = P 0 - r 0 * l 0 := by
  simp [nodalNetBranchFlow_apply]

private lemma twoBus_balance_iff (r P l : Fin 1 → ℝ) (inj : Fin 2 → ℝ) :
    (∀ i : Fin 2, i ≠ 0 → nodalNetBranchFlow (radialFrom 1) (radialTo 1) r P l i = -inj i) ↔
      P 0 - r 0 * l 0 = -inj 1 := by
  refine ⟨fun h ↦ by simpa only [nodalNetBranchFlow_twoBus_one] using h 1 (by decide),
    fun h i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · change nodalNetBranchFlow (radialFrom 1) (radialTo 1) r P l 1 = -inj 1
    rwa [nodalNetBranchFlow_twoBus_one]

private lemma radialBranchFlow_twoBus_zero (inj : Fin 2 → ℝ) :
    radialBranchFlow inj 0 = -inj 1 := by
  rw [radialBranchFlow_apply]
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 1).castSucc < j) = {1} := by
    ext j; fin_cases j <;> simp
  rw [hfilt, Finset.sum_singleton]

/-- Concrete two-bus (`Fin 2`) resistive-inductive nonlinear DistFlow witness with `l 0 > 0`
satisfying both `IsBranchACExact` and `IsSOCPDistFlowFeasible`. -/
theorem twoBus_acExact_socpFeasible_witness :
    let r : Fin 1 → ℝ := ![1 / 10]; let x : Fin 1 → ℝ := ![1 / 10]; let sMax : Fin 1 → ℝ := ![1 / 2]
    let vMin : Fin 2 → ℝ := ![81 / 100, 81 / 100]; let vMax : Fin 2 → ℝ := ![121 / 100, 121 / 100]
    let pInj : Fin 2 → ℝ := ![3 / 10, -(11 / 40)]; let qInj : Fin 2 → ℝ := ![4 / 10, -(3 / 8)]
    let P : Fin 1 → ℝ := ![3 / 10]; let Q : Fin 1 → ℝ := ![4 / 10]
    let v : Fin 2 → ℝ := ![1, 173 / 200]; let l : Fin 1 → ℝ := ![1 / 4]
    (∀ e : Fin 1, 0 < l e) ∧ IsBranchACExact (radialFrom 1) P Q v l ∧
      IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 1 r x sMax vMin vMax
        pInj qInj P Q v l := by
  intro r x sMax vMin vMax pInj qInj P Q v l
  have hac : IsBranchACExact (radialFrom 1) P Q v l :=
    ⟨fun i ↦ by fin_cases i <;> simp [v]; norm_num,
      fun e ↦ by fin_cases e; simp [P, Q, v, l]; norm_num⟩
  exact ⟨fun e ↦ by fin_cases e; simp [l], hac, rfl,
    (twoBus_balance_iff r P l pInj).mpr (by simp [r, P, l, pInj]; norm_num),
    (twoBus_balance_iff x Q l qInj).mpr (by simp [x, Q, l, qInj]; norm_num),
    fun e ↦ by fin_cases e; simp [r, x, P, Q, v, l]; norm_num, hac.isBranchSOCPRelaxed,
    fun i ↦ by fin_cases i <;> simp [vMin, vMax, v] <;> norm_num,
    fun e ↦ by fin_cases e; simp [sMax, P, Q]; norm_num⟩

/-- Concrete three-bus (`Fin 3`) resistive-inductive radial DistFlow witness (`0 → 1 → 2`) with
strictly positive squared currents `l > 0` satisfying `IsBranchACExact` and
`IsSOCPDistFlowFeasible`. -/
theorem threeBus_acExact_socpFeasible_witness :
    let r : Fin 2 → ℝ := ![1 / 20, 1 / 20]; let x : Fin 2 → ℝ := ![1 / 20, 1 / 20]
    let sMax : Fin 2 → ℝ := ![1, 1]; let vMin : Fin 3 → ℝ := ![81 / 100, 81 / 100, 81 / 100]
    let vMax : Fin 3 → ℝ := ![121 / 100, 121 / 100, 121 / 100]
    let pInj : Fin 3 → ℝ := ![3 / 10, -(11 / 80), -(437 / 2980)]
    let qInj : Fin 3 → ℝ := ![4 / 10, -(3 / 16), -(293 / 1490)]
    let P : Fin 2 → ℝ := ![3 / 10, 3 / 20]; let Q : Fin 2 → ℝ := ![4 / 10, 1 / 5]
    let v : Fin 3 → ℝ := ![1, 149 / 160, 106873 / 119200]; let l : Fin 2 → ℝ := ![1 / 4, 10 / 149]
    (∀ e : Fin 2, 0 < l e) ∧ IsBranchACExact (radialFrom 2) P Q v l ∧
      IsSOCPDistFlowFeasible (radialFrom 2) (radialTo 2) 0 1 r x sMax vMin vMax
        pInj qInj P Q v l := by
  intro r x sMax vMin vMax pInj qInj P Q v l
  have hac : IsBranchACExact (radialFrom 2) P Q v l :=
    ⟨fun i ↦ by fin_cases i <;> simp [v] <;> norm_num,
      fun e ↦ by fin_cases e <;> simp [P, Q, v, l] <;> norm_num⟩
  refine ⟨fun e ↦ by fin_cases e <;> simp [l], hac, rfl, ?_, ?_,
    fun e ↦ by fin_cases e <;> simp [r, x, P, Q, v, l] <;> norm_num, hac.isBranchSOCPRelaxed,
    fun i ↦ by fin_cases i <;> simp [vMin, vMax, v] <;> norm_num,
    fun e ↦ by fin_cases e <;> simp [sMax, P, Q] <;> norm_num⟩
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [nodalNetBranchFlow_apply, Fin.sum_univ_two, r, P, l, pInj]; norm_num
    · simp [nodalNetBranchFlow_apply, Fin.sum_univ_two, r, P, l, pInj]; norm_num
  · intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [nodalNetBranchFlow_apply, Fin.sum_univ_two, x, Q, l, qInj]; norm_num
    · simp [nodalNetBranchFlow_apply, Fin.sum_univ_two, x, Q, l, qInj]; norm_num

/-- Strict interior SOCP DistFlow witness on `0 → 1`: feasible, strictly inside the interiors of
both `rotatedSecondOrderCone` and `secondOrderCone`, and not `IsBranchACExact`. -/
theorem twoBus_strictInterior_socpFeasible_witness :
    let r : Fin 1 → ℝ := ![1 / 10]; let x : Fin 1 → ℝ := ![1 / 10]; let sMax : Fin 1 → ℝ := ![1]
    let vMin : Fin 2 → ℝ := ![81 / 100, 81 / 100]; let vMax : Fin 2 → ℝ := ![121 / 100, 121 / 100]
    let pInj : Fin 2 → ℝ := ![3 / 10, -(1 / 4)]; let qInj : Fin 2 → ℝ := ![4 / 10, -(7 / 20)]
    let P : Fin 1 → ℝ := ![3 / 10]; let Q : Fin 1 → ℝ := ![4 / 10]
    let v : Fin 2 → ℝ := ![1, 87 / 100]; let l : Fin 1 → ℝ := ![1 / 2]
    IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 1 r x sMax vMin vMax pInj qInj P Q v l ∧
      ¬ IsBranchACExact (radialFrom 1) P Q v l ∧
      WithLp.toLp 2 (WithLp.toLp 2 (v 0 / 2, l 0), (!₂[P 0, Q 0] : EuclideanSpace ℝ (Fin 2))) ∈
        interior (ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) ∧
      WithLp.toLp 2 (sMax 0, (!₂[P 0, Q 0] : EuclideanSpace ℝ (Fin 2))) ∈
        interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) := by
  intro r x sMax vMin vMax pInj qInj P Q v l
  refine ⟨⟨rfl, (twoBus_balance_iff r P l pInj).mpr (by simp [r, P, l, pInj]; norm_num),
      (twoBus_balance_iff x Q l qInj).mpr (by simp [x, Q, l, qInj]; norm_num),
      fun e ↦ by fin_cases e; simp [r, x, P, Q, v, l]; norm_num,
      ⟨fun i ↦ by fin_cases i <;> simp [v]; norm_num,
        fun e ↦ by fin_cases e; simp [P, Q, v, l]; norm_num⟩,
      fun i ↦ by fin_cases i <;> simp [vMin, vMax, v] <;> norm_num,
      fun e ↦ by fin_cases e; simp [sMax, P, Q]; norm_num⟩,
    fun hac ↦ by have h0 := (hac.2 0).2; simp [P, Q, v, l] at h0; norm_num at h0,
    by rw [mem_interior_rotatedSecondOrderCone_branch_iff]; simp [v, l, P, Q]; norm_num, ?_⟩
  rw [ProperCone.mem_interior_secondOrderCone_iff]; simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  refine (sq_lt_sq₀ (norm_nonneg _) (by simp [sMax])).mp ?_
  rw [norm_sq_fin_two_vec]; simp [P, Q, sMax]; norm_num

/-- Nonconvexity of the nonlinear AC-exact branch set `IsBranchACExact` on `0 → 1`. -/
theorem not_convex_isBranchACExact_twoBus :
    ¬ Convex ℝ {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) |
      IsBranchACExact (radialFrom 1) z.1 z.2.1 z.2.2.1 z.2.2.2} := by
  intro hconv
  let z₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![0], ![0], ![1, 1], ![0])
  let z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![1], ![0], ![1, 1], ![1])
  have hz₁ : IsBranchACExact (radialFrom 1) z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [z₁], fun e ↦ by fin_cases e; simp [z₁]⟩
  have hz₂ : IsBranchACExact (radialFrom 1) z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2 :=
    ⟨fun i ↦ by fin_cases i <;> simp [z₂], fun e ↦ by fin_cases e; simp [z₂]⟩
  have hmid := hconv hz₁ hz₂ (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h0 := (hmid.2 0).2; simp [z₁, z₂] at h0; norm_num at h0

/-- Sharpness counterexample: upper voltage cap violation in `IsSOCPDistFlowFeasible` on `0 → 1`. -/
theorem not_isSOCPDistFlowFeasible_twoBus_voltageCap
    (P Q : Fin 1 → ℝ) (v : Fin 2 → ℝ) (l : Fin 1 → ℝ) :
    ¬ IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 (121 / 100) ![1 / 5] ![0] ![1]
        ![81 / 100, 81 / 100] ![121 / 100, 23 / 20] ![-1, 1] ![0, 0] P Q v l := by
  rintro ⟨hv₀, hp, -, hohm, -, hvb, hth⟩
  have hp1 := (twoBus_balance_iff ![1 / 5] P l ![-1, 1]).mp hp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp1
  have hohm0 := hohm 0
  change v 1 = v 0 - 2 * ((1 / 5) * P 0 + 0 * Q 0) + ((1 / 5) ^ 2 + 0 ^ 2) * l 0 at hohm0
  rw [hv₀] at hohm0
  have hP_le : P 0 ≤ 1 := (abs_le.mp (hth.abs_active_le 0)).2
  have hv1_hi : v 1 ≤ 23 / 20 := (hvb 1).2
  linarith

/-- Sharpness counterexample: reverse-injection overvoltage in `IsLinDistFlowFeasible`. -/
theorem not_isLinDistFlowFeasible_twoBus_overvoltage (P Q : Fin 1 → ℝ) (v : Fin 2 → ℝ) :
    ¬ IsLinDistFlowFeasible (radialFrom 1) (radialTo 1) 0 1 ![1 / 5] ![0] ![2]
        ![81 / 100, 81 / 100] ![121 / 100, 121 / 100] ![-1, 1] ![0, 0] P Q v := fun hfeas ↦ by
  rcases (isLinDistFlowFeasible_radial_iff _ _ _ _ _ _ _ _ _ _ _).mp hfeas with
    ⟨_, _, hv_eq, _, hvb, _⟩
  have hv1 : v 1 = 7 / 5 := by
    rw [hv_eq, radialVoltage_apply]
    have hfilt1 : (Finset.univ.filter fun k : Fin 1 ↦ k.succ ≤ (1 : Fin 2)) = {0} := by
      ext k; fin_cases k; simp
    rw [hfilt1, Finset.sum_singleton, radialBranchFlow_twoBus_zero, radialBranchFlow_twoBus_zero]
    simp; norm_num
  have hv1_hi : v 1 ≤ 121 / 100 := (hvb 1).2; linarith

/-- Sharpness counterexample: reverse-injection overvoltage in AC-exact DistFlow. -/
theorem not_acExact_socpFeasible_twoBus_overvoltage
    (P Q : Fin 1 → ℝ) (v : Fin 2 → ℝ) (l : Fin 1 → ℝ) :
    ¬ (IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 1 ![1 / 5] ![0] ![2]
          ![81 / 100, 81 / 100] ![121 / 100, 121 / 100] ![-1, 1] ![0, 0] P Q v l ∧
        IsBranchACExact (radialFrom 1) P Q v l) := by
  rintro ⟨⟨hv₀, hp, hq, hohm, -, hvb, hth⟩, hac⟩
  have hp1 := (twoBus_balance_iff ![1 / 5] P l ![-1, 1]).mp hp
  have hq1 := (twoBus_balance_iff ![0] Q l ![0, 0]).mp hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp1 hq1
  have hQ0 : Q 0 = 0 := by linarith
  have hac0 := (hac.2 0).2
  change (P 0) ^ 2 + (Q 0) ^ 2 = v 0 * l 0 at hac0; rw [hv₀, hQ0] at hac0
  have hl0 : l 0 = (P 0) ^ 2 := by linarith
  have hP_abs : -2 ≤ P 0 ∧ P 0 ≤ 2 := abs_le.mp (hth.abs_active_le 0)
  have hP_lt : P 0 < -(3 / 4) := by
    by_contra hge; push Not at hge; rcases lt_or_ge (P 0) 0 with _ | _ <;> nlinarith
  have hohm0 := hohm 0
  change v 1 = v 0 - 2 * ((1 / 5) * P 0 + 0 * Q 0) + ((1 / 5) ^ 2 + 0 ^ 2) * l 0 at hohm0
  rw [hv₀, hQ0, hl0] at hohm0
  have hv1_gt : (529 / 400 : ℝ) < v 1 := by
    have hv1_sq : v 1 = (1 - (1 / 5) * P 0) ^ 2 := by linarith
    rw [hv1_sq]; nlinarith
  have hv1_hi : v 1 ≤ 121 / 100 := (hvb 1).2; linarith

/-- Sharpness counterexample: thermal cap violation in `IsSOCPDistFlowFeasible` on `0 → 1`. -/
theorem not_isSOCPDistFlowFeasible_twoBus_thermalCap {v₀ : ℝ} {r x sMax : Fin 1 → ℝ}
    {vMin vMax pInj qInj : Fin 2 → ℝ} (hr : 0 ≤ r 0) (hd : sMax 0 < -pInj 1)
    (P Q : Fin 1 → ℝ) (v : Fin 2 → ℝ) (l : Fin 1 → ℝ) :
    ¬ IsSOCPDistFlowFeasible (radialFrom 1) (radialTo 1) 0 v₀ r x sMax vMin vMax
        pInj qInj P Q v l := fun ⟨_, hp, _, _, hsoc, _, hth⟩ ↦ by
  have hp1 := (twoBus_balance_iff r P l pInj).mp hp
  linarith [mul_nonneg hr (hsoc.2 0).1, (abs_le.mp (hth.abs_active_le 0)).2]

/-- Sharpness counterexample: thermal cap violation in `IsLinDistFlowFeasible` on `0 → 1`. -/
theorem not_isLinDistFlowFeasible_twoBus_thermalCap {v₀ : ℝ} {r x sMax : Fin 1 → ℝ}
    {vMin vMax pInj qInj : Fin 2 → ℝ} (hd : sMax 0 < -pInj 1) (P Q : Fin 1 → ℝ) (v : Fin 2 → ℝ) :
    ¬ IsLinDistFlowFeasible (radialFrom 1) (radialTo 1) 0 v₀ r x sMax vMin vMax
        pInj qInj P Q v := fun hfeas ↦ by
  rcases (isLinDistFlowFeasible_radial_iff _ _ _ _ _ _ _ _ _ _ _).mp hfeas with
    ⟨hP, -, -, -, -, hth⟩
  have hP0 : P 0 = -pInj 1 := by rw [hP, radialBranchFlow_twoBus_zero]
  linarith [(abs_le.mp (hth.abs_active_le 0)).2]
end BenchmarkWitnesses
end Optimization
