module

public import PaperLib.Optimization.MonotoneOperator.EnlargementHPE
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# $\varepsilon$-Enlargement Calculus, Domain-Restricted Perturbations, and Subspace Graph Limits

Reusable enlargement, domain-restricted perturbation, dependent $L^2$-product, and subspace
weak-graph closedness theory for set-valued monotone and maximally monotone operators on real inner
product and Hilbert spaces:

1. **Partial operators and domain-restricted perturbations**: `ofFunOn`, `IsCocoerciveOn`, Svaiter's
   cocoercive enlargement transport (`mem_enlargement_ofFunOn_of_isCocoerciveOn`), and the
   Monteiro–Svaiter domain-restricted maximal monotone sum rule
   (`IsMaximalMonotone.opAdd_ofFunOn_of_continuousOn`).
2. **$\varepsilon$-Enlargement calculus and dependent `PiLp 2` products**: sum and binary-product
   enlargement inclusions, zero-tolerance characterizations of monotonicity and maximal
   monotonicity, weak-strong closure (`mem_enlargement_of_tendsto_toWeakSpace_of_tendsto`), and
   dependent finite $L^2$-products (`depProdOp`, `tendsto_toWeakSpace_piLp_dep_iff`).
3. **Alves subspace weak-graph closedness and primal-dual composition limits**:
   `IsMaximalMonotone.mem_and_tendsto_inner_of_subspace_proj`,
   `IsMaximalMonotone.mem_and_tendsto_inner_of_isClosed_subspace`,
   `mem_graph_of_tendsto_comp_adjoint`, and `mem_graph_family_of_tendsto_sum_adjoint`.
4. **Non-vacuity and sharpness witnesses**: non-Lipschitz perturbation $F(x) = \sqrt{x}$ with
   $N_{[0, \infty)}$ on $[0, \infty)$ and sharpness of the constant $1 / 4$ in Svaiter's transport.

## Main declarations

- Partial operators & cocoercivity: `ofFunOn`, `mem_ofFunOn_iff`, `effectiveDomain_ofFunOn`,
  `ofFunOn_univ`, `isSetMonotone_ofFunOn_iff`, `IsCocoerciveOn`, `isCocoerciveOn_iff`,
  `IsCocoerciveOn.isMonotoneOperatorOn`, `IsCocoerciveOn.norm_sub_le`,
  `IsCocoerciveOn.lipschitzOnWith`, `IsCocoerciveOn.continuousOn`,
  `mem_enlargement_ofFunOn_of_isCocoerciveOn`, `mem_enlargement_ofFun_of_isCocoercive`,
  `IsMaximalMonotone.opAdd_ofFunOn_of_continuousOn`,
  `IsMaximalMonotone.add_ofFunOn_of_continuousOn`.
- Enlargement algebra & dependent products: `opAdd_enlargement_subset`,
  `isSetMonotone_iff_graph_subset_enlargement_zero`,
  `isMaximalMonotone_iff_enlargement_zero_eq`, `prodPairOp_enlargement_subset`,
  `mem_enlargement_of_tendsto_toWeakSpace_of_tendsto`, `depProdOp`, `isSetMonotone_depProdOp`,
  `IsMaximalMonotone.depProdOp`, `depProdOp_enlargement_subset`, `tendsto_toWeakSpace_piLp_dep_iff`.
- Subspace graph closedness & primal-dual limits:
  `IsMaximalMonotone.mem_and_tendsto_inner_of_subspace_proj`,
  `IsMaximalMonotone.mem_and_tendsto_inner_of_isClosed_subspace`,
  `mem_graph_of_tendsto_comp_adjoint`, `mem_graph_family_of_tendsto_sum_adjoint`.
- Witnesses: `isMonotoneOperatorOn_Ici_sqrt`, `not_lipschitzOnWith_Ici_sqrt`,
  `isMaximalMonotone_opAdd_Ici_sqrt_convexNormalCone`, `isCocoerciveOn_smul_id`,
  `not_mem_enlargement_ofFunOn_smul_of_lt`, `exists_isCocoerciveOn_not_mem_enlargement_of_lt`.

## References

* M. Marques Alves, J. E. Navarro Caballero, R. T. Marcavillaca, *An inexact inertial projective
  splitting algorithm with strong convergence*, arXiv:2507.05382 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### 1. Partial Single-Valued Operators and Domain-Restricted Perturbations -/

section PartialSingleValued
variable {α β : Type*}

/-- Domain-restricted set-valued lift $F|_D$ of $F : \alpha \to \beta$ to $D \subseteq \alpha$,
evaluating to $\{F(x)\}$ for $x \in D$ and $\varnothing$ for $x \notin D$. -/
def ofFunOn (D : Set α) (F : α → β) (x : α) : Set β := {u | x ∈ D ∧ u = F x}

/-- Definitional unfolding of `MonotoneOperator.ofFunOn`. -/
theorem ofFunOn_def (D : Set α) (F : α → β) (x : α) :
    ofFunOn D F x = {u | x ∈ D ∧ u = F x} := rfl

/-- Membership characterization for `MonotoneOperator.ofFunOn`. -/
@[simp, grind =] theorem mem_ofFunOn_iff {D : Set α} {F : α → β} {x : α} {u : β} :
    u ∈ ofFunOn D F x ↔ x ∈ D ∧ u = F x := Iff.rfl

/-- The effective domain of `ofFunOn D F` equals `D`. -/
@[simp] theorem effectiveDomain_ofFunOn (D : Set α) (F : α → β) :
    effectiveDomain (ofFunOn D F) = D := by
  ext x; exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨F x, hx, rfl⟩⟩

/-- Over `Set.univ`, `ofFunOn` agrees with `ofFun`. -/
@[simp] theorem ofFunOn_univ (F : α → β) : ofFunOn Set.univ F = ofFun F := by
  funext x; ext u; simp

/-- At any `x ∈ D`, `ofFunOn D F x` equals `{F x}`. -/
theorem ofFunOn_of_mem {D : Set α} (F : α → β) {x : α} (hx : x ∈ D) :
    ofFunOn D F x = {F x} := by ext u; simp [hx]

/-- At any `x ∉ D`, `ofFunOn D F x` is empty. -/
theorem ofFunOn_of_notMem {D : Set α} (F : α → β) {x : α} (hx : x ∉ D) :
    ofFunOn D F x = ∅ := by ext u; simp [hx]

end PartialSingleValued

section DomainRestrictedCocoercivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `ofFunOn D F` is set-monotone if and only if `F` is monotone on `D`. -/
theorem isSetMonotone_ofFunOn_iff {D : Set H} {F : H → H} :
    IsSetMonotone (ofFunOn D F) ↔ GameTheory.IsMonotoneOperatorOn D F := by
  simp only [isSetMonotone_iff, mem_ofFunOn_iff, GameTheory.isMonotoneOperatorOn_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x y u v ⟨hx, hu⟩ ⟨hy, hv⟩ ↦ ?_⟩
  · rw [real_inner_comm]; exact h ⟨hx, rfl⟩ ⟨hy, rfl⟩
  · subst hu; subst hv; rw [real_inner_comm]; exact h x hx y hy

/-- Domain-restricted $\beta$-cocoercivity of $F : H \to H$ on $D \subseteq H$:
$\beta \|F(x) - F(y)\|^2 \le \langle F(x) - F(y), x - y \rangle$ for all $x, y \in D$. -/
def IsCocoerciveOn (D : Set H) (β : ℝ) (F : H → H) : Prop :=
  ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ

/-- Definitional unfolding of `MonotoneOperator.IsCocoerciveOn`. -/
theorem isCocoerciveOn_def (D : Set H) (β : ℝ) (F : H → H) :
    IsCocoerciveOn D β F ↔
      ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl

/-- Logical characterization of `MonotoneOperator.IsCocoerciveOn`. -/
@[simp, grind =] theorem isCocoerciveOn_iff {D : Set H} {β : ℝ} {F : H → H} :
    IsCocoerciveOn D β F ↔
      ∀ ⦃x y : H⦄, x ∈ D → y ∈ D → β * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := Iff.rfl

/-- Over `Set.univ`, `IsCocoerciveOn` coincides with `IsCocoercive`. -/
theorem isCocoerciveOn_univ_iff {β : ℝ} {F : H → H} :
    IsCocoerciveOn Set.univ β F ↔ IsCocoercive β F := by
  simp [isCocoerciveOn_iff, isCocoercive_iff]

/-- Restriction of `IsCocoerciveOn` to a smaller subset. -/
theorem IsCocoerciveOn.mono {D₁ D₂ : Set H} {β : ℝ} {F : H → H}
    (h : IsCocoerciveOn D₂ β F) (hsub : D₁ ⊆ D₂) : IsCocoerciveOn D₁ β F :=
  fun _ _ hx hy ↦ h (hsub hx) (hsub hy)

/-- Every $\beta$-cocoercive operator on $D$ with $\beta \ge 0$ is monotone on $D$. -/
theorem IsCocoerciveOn.isMonotoneOperatorOn {D : Set H} {β : ℝ} {F : H → H}
    (hF : IsCocoerciveOn D β F) (hβ : 0 ≤ β) : GameTheory.IsMonotoneOperatorOn D F :=
  fun x hx y hy ↦ (mul_nonneg hβ (sq_nonneg ‖F x - F y‖)).trans (hF hx hy)

/-- If $F$ is $\beta$-cocoercive on $D$ with $\beta > 0$, then
$\|F(x) - F(y)\| \le \beta^{-1} \|x - y\|$ for all $x, y \in D$. -/
theorem IsCocoerciveOn.norm_sub_le {D : Set H} {β : ℝ} {F : H → H}
    (hF : IsCocoerciveOn D β F) (hβ : 0 < β) {x y : H} (hx : x ∈ D) (hy : y ∈ D) :
    ‖F x - F y‖ ≤ β⁻¹ * ‖x - y‖ := by
  rcases eq_or_ne (F x) (F y) with hEq | hNe
  · rw [hEq, sub_self, norm_zero]; positivity
  · have hpos : 0 < ‖F x - F y‖ := norm_sub_pos_iff.mpr hNe
    have hcs := (hF hx hy).trans (real_inner_le_norm (F x - F y) (x - y))
    exact (le_inv_mul_iff₀ hβ).mpr (le_of_mul_le_mul_right (by linarith [hcs]) hpos)

/-- Every $\beta$-cocoercive operator on $D$ with $\beta > 0$ is $\beta^{-1}$-Lipschitz on $D$. -/
theorem IsCocoerciveOn.lipschitzOnWith {D : Set H} {β : ℝ} {F : H → H}
    (hF : IsCocoerciveOn D β F) (hβ : 0 < β) : LipschitzOnWith (Real.toNNReal β⁻¹) F D := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal β⁻¹ (inv_nonneg.mpr hβ.le), dist_eq_norm, dist_eq_norm]
  exact hF.norm_sub_le hβ hx hy

/-- Every $\beta$-cocoercive operator on $D$ with $\beta > 0$ is continuous on $D$. -/
theorem IsCocoerciveOn.continuousOn {D : Set H} {β : ℝ} {F : H → H}
    (hF : IsCocoerciveOn D β F) (hβ : 0 < β) : ContinuousOn F D :=
  (hF.lipschitzOnWith hβ).continuousOn

/-- **Svaiter's cocoercive enlargement transport**: if $L > 0$ and $F$ is $L^{-1}$-cocoercive on
$D \subseteq H$, then for every $z \in D$ and every $z' \in H$,
$F(z) \in (F|_D)^{[L \|z' - z\|^2 / 4]}(z')$. -/
theorem mem_enlargement_ofFunOn_of_isCocoerciveOn {D : Set H} {L : ℝ} {F : H → H}
    (hL : 0 < L) (hF : IsCocoerciveOn D L⁻¹ F) {z : H} (hz : z ∈ D) (z' : H) :
    F z ∈ enlargement (L * ‖z' - z‖ ^ 2 / 4) (ofFunOn D F) z' := by
  rintro y _ ⟨hy, rfl⟩
  have hsplit : ⟪z' - y, F z - F y⟫_ℝ = ⟪z' - z, F z - F y⟫_ℝ + ⟪F z - F y, z - y⟫_ℝ := by
    rw [show z' - y = (z' - z) + (z - y) by abel, inner_add_left, real_inner_comm (z - y)]
  have hcoco : L⁻¹ * ‖F z - F y‖ ^ 2 ≤ ⟪F z - F y, z - y⟫_ℝ := hF hz hy
  have hcs : -(‖z' - z‖ * ‖F z - F y‖) ≤ ⟪z' - z, F z - F y⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm (z' - z) (F z - F y))
  have hsq : 0 ≤ L⁻¹ * (‖F z - F y‖ - (L / 2) * ‖z' - z‖) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hL.le) (sq_nonneg _)
  have hexp : L⁻¹ * (‖F z - F y‖ - (L / 2) * ‖z' - z‖) ^ 2 =
      L⁻¹ * ‖F z - F y‖ ^ 2 - ‖z' - z‖ * ‖F z - F y‖ + L * ‖z' - z‖ ^ 2 / 4 := by
    field_simp [hL.ne']; ring
  rw [hsplit]; linarith

/-- Full-domain specialization of Svaiter's cocoercive enlargement transport. -/
theorem mem_enlargement_ofFun_of_isCocoercive {L : ℝ} {F : H → H}
    (hL : 0 < L) (hF : IsCocoercive L⁻¹ F) (z z' : H) :
    F z ∈ enlargement (L * ‖z' - z‖ ^ 2 / 4) (ofFun F) z' := by
  rw [← ofFunOn_univ]
  exact mem_enlargement_ofFunOn_of_isCocoerciveOn hL (isCocoerciveOn_univ_iff.mpr hF) (mem_univ z)
    z'

end DomainRestrictedCocoercivity

section MonteiroSvaiterSum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma resolvent_sub_norm_sq_le_of_le {B : H → Set H} (hB : IsMaximalMonotone B)
    (xBar : H) {lam δ : ℝ} (hlam : 0 < lam) (hle : lam ≤ δ) :
    ‖xBar - resolvent B lam xBar‖ ^ 2 ≤ ‖xBar - resolvent B δ xBar‖ ^ 2 ∧
      ‖resolvent B lam xBar - resolvent B δ xBar‖ ^ 2 ≤
        ‖xBar - resolvent B δ xBar‖ ^ 2 - ‖xBar - resolvent B lam xBar‖ ^ 2 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hδ : 0 < δ := hlam.trans hlt
    set d₁ : H := xBar - resolvent B lam xBar
    set d₂ : H := xBar - resolvent B δ xBar
    have hdiff : resolvent B lam xBar - resolvent B δ xBar = d₂ - d₁ := by dsimp [d₁, d₂]; abel
    have hmono : 0 ≤ ⟪d₂ - d₁, lam⁻¹ • d₁ - δ⁻¹ • d₂⟫_ℝ := by
      simpa only [hdiff, d₁, d₂] using
        hB.isSetMonotone (hB.sub_resolvent_mem hlam xBar) (hB.sub_resolvent_mem hδ xBar)
    have h2in : 2 * ⟪d₁, d₂⟫_ℝ = ‖d₂‖ ^ 2 + ‖d₁‖ ^ 2 - ‖d₂ - d₁‖ ^ 2 := by
      rw [real_inner_comm]; linarith [norm_sub_sq_real d₂ d₁]
    have hexp : 2 * ⟪d₂ - d₁, lam⁻¹ • d₁ - δ⁻¹ • d₂⟫_ℝ =
        (lam⁻¹ - δ⁻¹) * (‖d₂‖ ^ 2 - ‖d₁‖ ^ 2) - (lam⁻¹ + δ⁻¹) * ‖d₂ - d₁‖ ^ 2 := by
      calc 2 * ⟪d₂ - d₁, lam⁻¹ • d₁ - δ⁻¹ • d₂⟫_ℝ
          = (lam⁻¹ + δ⁻¹) * (2 * ⟪d₁, d₂⟫_ℝ) - 2 * δ⁻¹ * ‖d₂‖ ^ 2 - 2 * lam⁻¹ * ‖d₁‖ ^ 2 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm d₂ d₁]; ring
        _ = (lam⁻¹ - δ⁻¹) * (‖d₂‖ ^ 2 - ‖d₁‖ ^ 2) - (lam⁻¹ + δ⁻¹) * ‖d₂ - d₁‖ ^ 2 := by
            rw [h2in]; ring
    have hpos_diff : 0 < lam⁻¹ - δ⁻¹ := sub_pos.mpr (inv_strictAnti₀ hlam hlt)
    have hmul_ge : (lam⁻¹ - δ⁻¹) * ‖d₂ - d₁‖ ^ 2 ≤ (lam⁻¹ + δ⁻¹) * ‖d₂ - d₁‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [inv_pos.mpr hδ]) (sq_nonneg _)
    have hbd : ‖d₂ - d₁‖ ^ 2 ≤ ‖d₂‖ ^ 2 - ‖d₁‖ ^ 2 :=
      le_of_mul_le_mul_left (by linarith [hmono, hexp]) hpos_diff
    rw [hdiff]
    exact ⟨by linarith [sq_nonneg ‖d₂ - d₁‖], hbd⟩

/-- **Monteiro–Svaiter domain-restricted maximal monotone sum rule**: on a real Hilbert space $H$,
if $C \subseteq D \subseteq H$ with $C$ closed, $F : H \to H$ is monotone on $D$ and continuous on
$D$, and $B : H \to \mathcal{P}(H)$ is maximally monotone with $\mathrm{dom}(B) \subseteq C$, then
`opAdd (ofFunOn D F) B` is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_ofFunOn_of_continuousOn {C D : Set H} {F : H → H} {B : H → Set H}
    (hB : IsMaximalMonotone B) (hC : IsClosed C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hF_cont : ContinuousOn F D)
    (hdom : effectiveDomain B ⊆ C) :
    IsMaximalMonotone (opAdd (ofFunOn D F) B) := by
  refine ⟨isSetMonotone_opAdd (isSetMonotone_ofFunOn_iff.mpr hF_mono) hB.isSetMonotone,
    fun xBar uBar hrel ↦ ?_⟩
  have hrelB : ∀ ⦃y v : H⦄, v ∈ B y → 0 ≤ ⟪xBar - y, uBar - F y - v⟫_ℝ := fun y v hv ↦ by
    have h := hrel (y := y) (v := F y + v) ⟨F y, ⟨hCD (hdom ⟨v, hv⟩), rfl⟩, v, hv, rfl⟩
    rwa [show uBar - (F y + v) = uBar - F y - v by abel] at h
  let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ k, 0 < lam k := fun _ ↦ Nat.one_div_pos_of_nat
  have hlam_anti : Antitone lam := fun k m hkm ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
  have hlam_lim : Tendsto lam atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ySeq : ℕ → H := fun k ↦ resolvent B (lam k) xBar
  have hySeq_memB : ∀ k, (lam k)⁻¹ • (xBar - ySeq k) ∈ B (ySeq k) :=
    fun k ↦ hB.sub_resolvent_mem (hlam_pos k) xBar
  have hySeq_C : ∀ k, ySeq k ∈ C := fun k ↦ hdom ⟨_, hySeq_memB k⟩
  let a : ℕ → ℝ := fun k ↦ ‖xBar - ySeq k‖ ^ 2
  have ha_anti : Antitone a := fun k m hkm ↦
    (resolvent_sub_norm_sq_le_of_le hB xBar (hlam_pos m) (hlam_anti hkm)).1
  have ha_cauchy : CauchySeq a :=
    (tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩).cauchySeq
  have hy_cauchy : CauchySeq ySeq := by
    rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hsq_le : dist (ySeq m) (ySeq k) ^ 2 ≤ dist (a m) (a k) := by
      rw [dist_eq_norm, Real.dist_eq]
      rcases le_total k m with hkm | hmk
      · rw [abs_of_nonpos (sub_nonpos.mpr (ha_anti hkm)), neg_sub]
        exact (resolvent_sub_norm_sq_le_of_le hB xBar (hlam_pos m) (hlam_anti hkm)).2
      · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr (ha_anti hmk))]
        exact (resolvent_sub_norm_sq_le_of_le hB xBar (hlam_pos k) (hlam_anti hmk)).2
    have hlt_sq : dist (ySeq m) (ySeq k) ^ 2 < ε ^ 2 := hsq_le.trans_lt (hN m hm k hk)
    nlinarith [dist_nonneg (x := ySeq m) (y := ySeq k)]
  obtain ⟨q, hq_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hq_C : q ∈ C := hC.mem_of_tendsto hq_lim (Eventually.of_forall hySeq_C)
  have hFy_lim : Tendsto (fun k ↦ F (ySeq k)) atTop (𝓝 (F q)) :=
    (hF_cont q (hCD hq_C)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ySeq hq_lim
        (Eventually.of_forall fun k ↦ hCD (hySeq_C k)))
  have hnorm_sq_le : ∀ k, ‖xBar - ySeq k‖ ^ 2 ≤ lam k * ⟪xBar - ySeq k, uBar - F (ySeq k)⟫_ℝ :=
    fun k ↦ by
      have hin := hrelB (hySeq_memB k)
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have hmul := mul_le_mul_of_nonneg_left hin (hlam_pos k).le
      rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hlam_pos k).ne', one_mul] at hmul
      linarith
  have hxq_sq_le : ‖xBar - q‖ ^ 2 ≤ 0 := by
    have hlhs : Tendsto (fun k ↦ ‖xBar - ySeq k‖ ^ 2) atTop (𝓝 (‖xBar - q‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hq_lim).norm).pow 2
    have hrhs : Tendsto (fun k ↦ lam k * ⟪xBar - ySeq k, uBar - F (ySeq k)⟫_ℝ) atTop (𝓝 0) := by
      simpa using hlam_lim.mul ((tendsto_const_nhds.sub hq_lim).inner
        (tendsto_const_nhds.sub hFy_lim))
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hnorm_sq_le)
  have hxBar_eq : xBar = q :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (xBar - q)]))
  subst hxBar_eq
  have hxBar_D : xBar ∈ D := hCD hq_C
  set w₀ : H := uBar - F xBar
  let zSeq : ℕ → H := fun k ↦ resolvent B (lam k) (xBar + lam k • w₀)
  have hz_diff_lim : Tendsto (fun k ↦ zSeq k - ySeq k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hlam_lim.mul_const ‖w₀‖)
    have hlip := (hB.isFirmlyNonexpansive_resolvent (hlam_pos k)).lipschitzWith_one.dist_le_mul
      (xBar + lam k • w₀) xBar
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (hlam_pos k).le] using hlip
  have hz_lim : Tendsto zSeq atTop (𝓝 xBar) := by simpa using hz_diff_lim.add hq_lim
  let rSeq : ℕ → H := fun k ↦ (lam k)⁻¹ • (xBar - zSeq k)
  let vSeq : ℕ → H := fun k ↦ rSeq k + w₀
  have hvSeq_memB : ∀ k, vSeq k ∈ B (zSeq k) := fun k ↦ by
    have hmem := hB.sub_resolvent_mem (hlam_pos k) (xBar + lam k • w₀)
    rwa [show (lam k)⁻¹ • (xBar + lam k • w₀ - zSeq k) = vSeq k by
      dsimp only [vSeq, rSeq]
      rw [show xBar + lam k • w₀ - zSeq k = (xBar - zSeq k) + lam k • w₀ by abel,
        smul_add, inv_smul_smul₀ (hlam_pos k).ne']] at hmem
  have hFz_lim : Tendsto (fun k ↦ F (zSeq k)) atTop (𝓝 (F xBar)) :=
    (hF_cont xBar hxBar_D).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within zSeq hz_lim
        (Eventually.of_forall fun k ↦ hCD (hdom ⟨_, hvSeq_memB k⟩)))
  have hr_norm_le : ∀ k, ‖rSeq k‖ ≤ ‖F xBar - F (zSeq k)‖ := fun k ↦ by
    have hin := hrelB (hvSeq_memB k)
    rw [show uBar - F (zSeq k) - vSeq k = (F xBar - F (zSeq k)) - rSeq k by
      dsimp only [vSeq, w₀]; abel] at hin
    have hmul : 0 ≤ ⟪rSeq k, (F xBar - F (zSeq k)) - rSeq k⟫_ℝ := by
      dsimp only [rSeq]; rw [real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr (hlam_pos k).le) hin
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hmul
    have hcs := (sub_nonneg.mp hmul).trans (real_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg (rSeq k)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by linarith [hcs]) hpos
  have hr_lim : Tendsto rSeq atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hr_norm_le
        (by simpa using ((tendsto_const_nhds (x := F xBar)).sub hFz_lim).norm)
  have hv_lim : Tendsto vSeq atTop (𝓝 w₀) := by
    simpa [vSeq] using hr_lim.add (tendsto_const_nhds (x := w₀))
  have hw₀_mem : w₀ ∈ B xBar :=
    hB.mem_of_tendsto_of_tendsto_toWeakSpace hz_lim
      (((toWeakSpaceCLM ℝ H).continuous.tendsto w₀).comp hv_lim) hvSeq_memB
  exact ⟨F xBar, ⟨hxBar_D, rfl⟩, w₀, hw₀_mem, by dsimp only [w₀]; abel⟩

/-- Symmetric summand order for the Monteiro–Svaiter domain-restricted sum rule:
`opAdd B (ofFunOn D F)` is maximally monotone under the same assumptions. -/
theorem IsMaximalMonotone.add_ofFunOn_of_continuousOn {C D : Set H} {F : H → H} {B : H → Set H}
    (hB : IsMaximalMonotone B) (hC : IsClosed C) (hCD : C ⊆ D)
    (hF_mono : GameTheory.IsMonotoneOperatorOn D F) (hF_cont : ContinuousOn F D)
    (hdom : effectiveDomain B ⊆ C) :
    IsMaximalMonotone (opAdd B (ofFunOn D F)) :=
  opAdd_comm (ofFunOn D F) B ▸ hB.opAdd_ofFunOn_of_continuousOn hC hCD hF_mono hF_cont hdom

end MonteiroSvaiterSum

/-! ### 2. $\varepsilon$-Enlargement Calculus and Dependent `PiLp 2` Products -/

section EnlargementAlgebra
variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Pointwise sum of enlargements is contained in the enlargement of the pointwise sum:
$T^{[\varepsilon_1]}(x) + S^{[\varepsilon_2]}(x) \subseteq
(T + S)^{[\varepsilon_1 + \varepsilon_2]}(x)$. -/
theorem opAdd_enlargement_subset {ε₁ ε₂ : ℝ} (T S : H → Set H) (x : H) :
    opAdd (enlargement ε₁ T) (enlargement ε₂ S) x ⊆ enlargement (ε₁ + ε₂) (opAdd T S) x := by
  rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ y _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [show (u₁ + u₂) - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel, inner_add_right]
  linarith [hu₁ hv₁, hu₂ hv₂]

/-- An operator $T : H \to \mathcal{P}(H)$ is monotone if and only if
$\mathrm{gra}(T) \subseteq \mathrm{gra}(T^{[0]})$. -/
theorem isSetMonotone_iff_graph_subset_enlargement_zero {T : H → Set H} :
    IsSetMonotone T ↔ graph T ⊆ graph (enlargement 0 T) := by
  refine ⟨fun hT p hp y w hw ↦ by simpa using hT hp hw, fun hsub x y u v hu hv ↦ ?_⟩
  have hmem : (x, u) ∈ graph (enlargement 0 T) := hsub hu
  simpa using hmem hv

/-- An operator $T : H \to \mathcal{P}(H)$ is maximally monotone if and only if $T = T^{[0]}$. -/
theorem isMaximalMonotone_iff_enlargement_zero_eq {T : H → Set H} :
    IsMaximalMonotone T ↔ T = enlargement 0 T := by
  refine ⟨fun hT ↦ funext fun x ↦ (enlargement_zero_eq_of_isMaximalMonotone hT x).symm,
    fun hEq ↦ ⟨isSetMonotone_iff_graph_subset_enlargement_zero.mpr (by rw [← hEq]),
      fun x u hrel ↦ ?_⟩⟩
  rw [hEq]; intro y w hw; simpa using hrel hw

/-- Binary $L^2$-product of enlargements is contained in the enlargement of the binary product:
$(A^{[\varepsilon_1]} \times B^{[\varepsilon_2]})(z) \subseteq
(A \times B)^{[\varepsilon_1 + \varepsilon_2]}(z)$. -/
theorem prodPairOp_enlargement_subset {ε₁ ε₂ : ℝ} (A : H₁ → Set H₁) (B : H₂ → Set H₂)
    (z : WithLp 2 (H₁ × H₂)) :
    prodPairOp (enlargement ε₁ A) (enlargement ε₂ B) z ⊆
      enlargement (ε₁ + ε₂) (prodPairOp A B) z := by
  rintro w ⟨hw₁, hw₂⟩ y u ⟨hu₁, hu₂⟩
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  linarith [hw₁ hu₁, hw₂ hu₂]

private lemma tendsto_inner_of_tendsto_toWeakSpace_of_tendsto {x u : ℕ → H} {x₀ u₀ : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)))
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 ⟪x₀, u₀⟫_ℝ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let M : ℝ := max 0 C
  have hbd : ∀ k, ‖x k‖ ≤ M := fun k ↦ (hC (x k) (mem_range_self k)).trans (le_max_right 0 C)
  have hnorm_u : Tendsto (fun k ↦ ‖u k - u₀‖) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := u₀))).norm
  have hterm1 : Tendsto (fun k ↦ ⟪x k, u k - u₀⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun k ↦ M * ‖u k - u₀‖)
      (fun k ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg _)))
      (by simpa using hnorm_u.const_mul M)
  have hterm2 : Tendsto (fun k ↦ ⟪x k, u₀⟫_ℝ) atTop (𝓝 ⟪x₀, u₀⟫_ℝ) := by
    simpa only [real_inner_comm u₀] using tendsto_inner_of_tendsto_toWeakSpace hx u₀
  simpa using (hterm1.add hterm2).congr fun k ↦ by rw [← inner_add_right, sub_add_cancel]

/-- **Sequential weak-strong closure of $\varepsilon$-enlargements**: if
$v_k \in T^{[\varepsilon_k]}(y_k)$ for all $k$, $y_k \rightharpoonup y_0$ weakly, $v_k \to v_0$
strongly, and $\varepsilon_k \to \varepsilon_0$, then $v_0 \in T^{[\varepsilon_0]}(y_0)$. -/
theorem mem_enlargement_of_tendsto_toWeakSpace_of_tendsto {T : H → Set H}
    {y v : ℕ → H} {ε : ℕ → ℝ} {y₀ v₀ : H} {ε₀ : ℝ}
    (hmem : ∀ k, v k ∈ enlargement (ε k) T (y k))
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H y₀)))
    (hv : Tendsto v atTop (𝓝 v₀)) (hε : Tendsto ε atTop (𝓝 ε₀)) :
    v₀ ∈ enlargement ε₀ T y₀ := by
  intro z w hw
  have hyz_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (y k - z)) atTop (𝓝 (toWeakSpace ℝ H (y₀ - z))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    simpa only [map_sub] using
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy) f).sub tendsto_const_nhds
  have hlim := tendsto_inner_of_tendsto_toWeakSpace_of_tendsto hyz_weak
    (hv.sub (tendsto_const_nhds (x := w)))
  exact le_of_tendsto_of_tendsto hε.neg hlim (Eventually.of_forall fun k ↦ hmem k hw)

end EnlargementAlgebra

section DependentPiLpProduct
variable {ι : Type*} {H : ι → Type*}

/-- Coordinatewise $L^2$-product operator on a dependent product `PiLp 2 H`. -/
def depProdOp (A : ∀ i, H i → Set (H i)) (x : PiLp 2 H) : Set (PiLp 2 H) :=
  {u | ∀ i, u i ∈ A i (x i)}

/-- Definitional unfolding of `MonotoneOperator.depProdOp`. -/
theorem depProdOp_def (A : ∀ i, H i → Set (H i)) (x : PiLp 2 H) :
    depProdOp A x = {u | ∀ i, u i ∈ A i (x i)} := rfl

/-- Membership characterization for `MonotoneOperator.depProdOp`. -/
@[simp, grind =] theorem mem_depProdOp_iff {A : ∀ i, H i → Set (H i)} {x u : PiLp 2 H} :
    u ∈ depProdOp A x ↔ ∀ i, u i ∈ A i (x i) := Iff.rfl

/-- Coordinatewise zero-set characterization for `MonotoneOperator.depProdOp`. -/
theorem mem_zeroSet_depProdOp_iff [∀ i, AddCommGroup (H i)] {A : ∀ i, H i → Set (H i)}
    {x : PiLp 2 H} : x ∈ zeroSet (depProdOp A) ↔ ∀ i, x i ∈ zeroSet (A i) := Iff.rfl

section DependentInnerProduct
variable [Fintype ι] [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Dependent finite $L^2$-product of monotone operators is monotone. -/
theorem isSetMonotone_depProdOp {A : ∀ i, H i → Set (H i)}
    (hA : ∀ i, IsSetMonotone (A i)) : IsSetMonotone (depProdOp A) :=
  fun _ _ _ _ hu hv ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ hA i (hu i) (hv i)

/-- Dependent finite $L^2$-product of maximally monotone operators is maximally monotone. -/
theorem IsMaximalMonotone.depProdOp {A : ∀ i, H i → Set (H i)}
    (hA : ∀ i, IsMaximalMonotone (A i)) :
    IsMaximalMonotone (MonotoneOperator.depProdOp A) := by
  refine ⟨isSetMonotone_depProdOp fun i ↦ (hA i).isSetMonotone, fun x u h ↦ ?_⟩
  classical
  by_contra hnot
  rw [mem_depProdOp_iff] at hnot; push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hcoord : ∀ i : ι, ∃ p : H i × H i, p.2 ∈ A i p.1 ∧
      (if u i ∈ A i (x i) then ⟪x i - p.1, u i - p.2⟫_ℝ = 0
        else ⟪x i - p.1, u i - p.2⟫_ℝ < 0) := fun i ↦ by
    by_cases hi : u i ∈ A i (x i)
    · exact ⟨(x i, u i), hi, by simp [hi]⟩
    · have hfail : ¬ ∀ ⦃y v : H i⦄, v ∈ A i y → 0 ≤ ⟪x i - y, u i - v⟫_ℝ :=
        fun hmono ↦ hi ((hA i).mem_of_monotone hmono)
      push Not at hfail; obtain ⟨y, v, hv, hlt⟩ := hfail
      exact ⟨(y, v), hv, by simp [hi, hlt]⟩
  choose p hp_mem hp_in using hcoord
  let y : PiLp 2 H := WithLp.toLp 2 (fun i ↦ (p i).1)
  let v : PiLp 2 H := WithLp.toLp 2 (fun i ↦ (p i).2)
  have hnonneg : 0 ≤ ⟪x - y, u - v⟫_ℝ := h (show v ∈ MonotoneOperator.depProdOp A y from hp_mem)
  have hterm_le : ∀ i : ι, ⟪x i - y i, u i - v i⟫_ℝ ≤ 0 := fun i ↦ by
    have hi := hp_in i
    by_cases hmem : u i ∈ A i (x i) <;> simp only [hmem, ↓reduceIte] at hi <;> exact hi.le
  have hj_lt : ⟪x j - y j, u j - v j⟫_ℝ < 0 := by simpa [hj] using hp_in j
  have hsum_lt : ∑ i : ι, ⟪x i - y i, u i - v i⟫_ℝ < 0 := by
    simpa using Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, Finset.mem_univ j, hj_lt⟩
  rw [PiLp.inner_apply] at hnonneg
  exact not_lt_of_ge hnonneg hsum_lt

/-- Dependent $L^2$-product of enlargements is contained in the $\bigl(\sum_i \varepsilon_i\bigr)$-
enlargement of `depProdOp A`. -/
theorem depProdOp_enlargement_subset {ε : ι → ℝ} (A : ∀ i, H i → Set (H i)) (x : PiLp 2 H) :
    depProdOp (fun i ↦ enlargement (ε i) (A i)) x ⊆
      enlargement (∑ i, ε i) (depProdOp A) x := by
  intro u hu y w hw
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hu i (hw i)

end DependentInnerProduct

section DependentWeakConvergence
variable [Finite ι] [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Coordinatewise characterization of weak sequential convergence in `PiLp 2 H`. -/
theorem tendsto_toWeakSpace_piLp_dep_iff {x : ℕ → PiLp 2 H} {x₀ : PiLp 2 H} :
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 H) x₀)) ↔
      ∀ i, Tendsto (fun k ↦ toWeakSpace ℝ (H i) (x k i)) atTop
        (𝓝 (toWeakSpace ℝ (H i) (x₀ i))) := by
  have := Fintype.ofFinite ι
  constructor
  · intro hx i
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
    exact fun g ↦ hx (g.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := H) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ H).toContinuousLinearMap))
  · intro hcoord
    classical
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    let incl : ∀ i, H i →L[ℝ] PiLp 2 H := fun i ↦
      (PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ H i)
    have hdecomp : ∀ z : PiLp 2 H, f z = ∑ i, (f.comp (incl i)) (z i) := fun z ↦ by
      have hz : z = ∑ i, incl i (z i) := by ext j; simp [incl]
      conv_lhs => rw [hz]
      simp [map_sum]
    simp_rw [hdecomp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hcoord i)) (f.comp (incl i))

end DependentWeakConvergence
end DependentPiLpProduct

/-! ### 3. Alves Subspace Weak-Graph Closedness and Primal-Dual Composition Limits -/

section AlvesSubspaceGraph

section HasOrthogonalProj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Alves subspace weak-graph closedness theorem**: let $T : H \to \mathcal{P}(H)$ be maximally
monotone on a real inner product space $H$ and let $V \subseteq H$ be a subspace with an orthogonal
projection. If $u_k \in T^{[\varepsilon_k]}(x_k)$, $x_k \rightharpoonup \bar{x}$ weakly,
$u_k \rightharpoonup \bar{u}$ weakly, $\varepsilon_k \to 0$, $P_{V^\perp}(x_k) \to 0$ strongly, and
$P_V(u_k) \to 0$ strongly, then $\bar{u} \in T(\bar{x})$, $\bar{x} \in V$, $\bar{u} \in V^\perp$,
$\langle x_k, u_k \rangle \to 0$, and $\langle \bar{x}, \bar{u} \rangle = 0$. -/
theorem IsMaximalMonotone.mem_and_tendsto_inner_of_subspace_proj {T : H → Set H}
    (hT : IsMaximalMonotone T) (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    {x u : ℕ → H} {ε : ℕ → ℝ} {xBar uBar : H}
    (hmem : ∀ k, u k ∈ enlargement (ε k) T (x k))
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uBar)))
    (hε : Tendsto ε atTop (𝓝 0))
    (hx_orth : Tendsto (fun k ↦ Vᗮ.starProjection (x k)) atTop (𝓝 0))
    (hu_proj : Tendsto (fun k ↦ V.starProjection (u k)) atTop (𝓝 0)) :
    uBar ∈ T xBar ∧ xBar ∈ V ∧ uBar ∈ Vᗮ ∧
      Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 0) ∧ ⟪xBar, uBar⟫_ℝ = 0 := by
  have hx_orth_eq : Vᗮ.starProjection xBar = 0 := by
    let w := Vᗮ.starProjection xBar
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx)
      ((innerSL ℝ w).comp Vᗮ.starProjection)
    have h2 : Tendsto (fun k ↦ ⟪w, Vᗮ.starProjection (x k)⟫_ℝ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w)).inner hx_orth
    exact inner_self_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hxBar_V : xBar ∈ V := by
    have hval := V.starProjection_orthogonal_val xBar
    rw [hx_orth_eq] at hval; rw [sub_eq_zero.mp hval.symm]
    exact V.starProjection_apply_mem xBar
  have hu_proj_eq : V.starProjection uBar = 0 := by
    let w := V.starProjection uBar
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
      ((innerSL ℝ w).comp V.starProjection)
    have h2 : Tendsto (fun k ↦ ⟪w, V.starProjection (u k)⟫_ℝ) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := w)).inner hu_proj
    exact inner_self_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have huBar_orth : uBar ∈ Vᗮ := by
    have hsub := V.sub_starProjection_mem_orthogonal uBar; rwa [hu_proj_eq, sub_zero] at hsub
  have hinner_bar : ⟪xBar, uBar⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (V.mem_orthogonal' uBar).mp huBar_orth xBar hxBar_V
  have hterm1 : Tendsto (fun k ↦ ⟪V.starProjection (x k), V.starProjection (u k)⟫_ℝ) atTop
      (𝓝 0) := by
    simpa using tendsto_inner_of_tendsto_toWeakSpace_of_tendsto
      (V.starProjection.isWeakSeqContinuous x xBar hx) hu_proj
  have hterm2 : Tendsto (fun k ↦ ⟪Vᗮ.starProjection (x k), Vᗮ.starProjection (u k)⟫_ℝ) atTop
      (𝓝 0) := by
    simpa [real_inner_comm] using tendsto_inner_of_tendsto_toWeakSpace_of_tendsto
      (Vᗮ.starProjection.isWeakSeqContinuous u uBar hu) hx_orth
  have hinner_lim : Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ⟪V.starProjection (x k), V.starProjection (u k)⟫_ℝ +
        ⟪Vᗮ.starProjection (x k), Vᗮ.starProjection (u k)⟫_ℝ) atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    refine hsum.congr fun k ↦ ?_
    have hx_decomp : x k = V.starProjection (x k) + Vᗮ.starProjection (x k) := by
      rw [V.starProjection_orthogonal_val]; abel
    have hu_decomp : u k = V.starProjection (u k) + Vᗮ.starProjection (u k) := by
      rw [V.starProjection_orthogonal_val]; abel
    have horth1 : ⟪V.starProjection (x k), Vᗮ.starProjection (u k)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (V.mem_orthogonal' _).mp (Vᗮ.starProjection_apply_mem (u k)) _
        (V.starProjection_apply_mem (x k))
    have horth2 : ⟪Vᗮ.starProjection (x k), V.starProjection (u k)⟫_ℝ = 0 :=
      (V.mem_orthogonal' _).mp (Vᗮ.starProjection_apply_mem (x k)) _
        (V.starProjection_apply_mem (u k))
    conv_rhs => rw [hx_decomp, hu_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]; ring
  have huBar_mem : uBar ∈ T xBar := by
    refine hT.mem_of_monotone fun y w hw ↦ ?_
    have hx_w : Tendsto (fun k ↦ ⟪x k, w⟫_ℝ) atTop (𝓝 ⟪xBar, w⟫_ℝ) := by
      simpa only [real_inner_comm w] using tendsto_inner_of_tendsto_toWeakSpace hx w
    have hy_u : Tendsto (fun k ↦ ⟪y, u k⟫_ℝ) atTop (𝓝 ⟪y, uBar⟫_ℝ) :=
      tendsto_inner_of_tendsto_toWeakSpace hu y
    have hrhs_lim : Tendsto (fun k ↦ ⟪x k - y, u k - w⟫_ℝ) atTop (𝓝 ⟪xBar - y, uBar - w⟫_ℝ) := by
      have hcomb := ((hinner_lim.sub hx_w).sub hy_u).add (tendsto_const_nhds (x := ⟪y, w⟫_ℝ))
      rw [show 0 - ⟪xBar, w⟫_ℝ - ⟪y, uBar⟫_ℝ + ⟪y, w⟫_ℝ = ⟪xBar - y, uBar - w⟫_ℝ by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_bar]; ring] at hcomb
      exact hcomb.congr fun k ↦ by rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    exact le_of_tendsto_of_tendsto (by simpa using hε.neg) hrhs_lim
      (Eventually.of_forall fun k ↦ hmem k hw)
  exact ⟨huBar_mem, hxBar_V, huBar_orth, hinner_lim, hinner_bar⟩

end HasOrthogonalProj

section ClosedSubspaceAndCompositions

private lemma nearestPointProj_submodule_eq_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Submodule ℝ H) (hU : IsClosed (U : Set H))
    [U.HasOrthogonalProjection] (y : H) :
    Metric.nearestPointProj (U : Set H) y = U.starProjection y := by
  have hunp : y ∈ Metric.unpSet (U : Set H) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, U.zero_mem⟩ hU U.convex]; trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero U.convex]
  refine ⟨U.starProjection_apply_mem y, fun z hz ↦ ?_⟩
  rw [U.starProjection_inner_eq_zero y (z - U.starProjection y)
    (U.sub_mem hz (U.starProjection_apply_mem y))]

/-- Closed-subspace version of Alves' weak-graph closedness theorem on a real Hilbert space,
expressed in terms of `Metric.nearestPointProj` onto `V` and `Vᗮ`. -/
theorem IsMaximalMonotone.mem_and_tendsto_inner_of_isClosed_subspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → Set H}
    (hT : IsMaximalMonotone T) {V : Submodule ℝ H} (hV : IsClosed (V : Set H))
    {x u : ℕ → H} {ε : ℕ → ℝ} {xBar uBar : H}
    (hmem : ∀ k, u k ∈ enlargement (ε k) T (x k))
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar)))
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H uBar)))
    (hε : Tendsto ε atTop (𝓝 0))
    (hx_orth : Tendsto (fun k ↦ Metric.nearestPointProj (Vᗮ : Set H) (x k)) atTop (𝓝 0))
    (hu_proj : Tendsto (fun k ↦ Metric.nearestPointProj (V : Set H) (u k)) atTop (𝓝 0)) :
    uBar ∈ T xBar ∧ xBar ∈ V ∧ uBar ∈ Vᗮ ∧
      Tendsto (fun k ↦ ⟪x k, u k⟫_ℝ) atTop (𝓝 0) ∧ ⟪xBar, uBar⟫_ℝ = 0 := by
  have : CompleteSpace V := hV.completeSpace_coe
  exact hT.mem_and_tendsto_inner_of_subspace_proj V hmem hx hu hε
    (hx_orth.congr fun _ ↦ nearestPointProj_submodule_eq_starProjection Vᗮ V.isClosed_orthogonal _)
    (hu_proj.congr fun _ ↦ nearestPointProj_submodule_eq_starProjection V hV _)

/-- **Primal-dual composition graph limit lemma**: let $H, G$ be real Hilbert spaces,
$A : H \to \mathcal{P}(H)$ and $B : G \to \mathcal{P}(G)$ be maximally monotone, and
$L : H \to_L G$. If $a_k \in A^{[\varepsilon_{a,k}]}(r_k)$, $b_k \in B^{[\varepsilon_{b,k}]}(s_k)$,
$r_k \rightharpoonup \bar{r}$, $b_k \rightharpoonup \bar{b}$, $\varepsilon_{a,k} \to 0$,
$\varepsilon_{b,k} \to 0$, $L r_k - s_k \to 0$ strongly, and $a_k + L^* b_k \to 0$ strongly, then
$-L^* \bar{b} \in A(\bar{r})$ and $\bar{b} \in B(L \bar{r})$. -/
theorem mem_graph_of_tendsto_comp_adjoint {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {A : H → Set H} {B : G → Set G} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (L : H →L[ℝ] G) {r a : ℕ → H} {s b : ℕ → G} {εa εb : ℕ → ℝ} {rBar : H} {bBar : G}
    (ha : ∀ k, a k ∈ enlargement (εa k) A (r k))
    (hb : ∀ k, b k ∈ enlargement (εb k) B (s k))
    (hr : Tendsto (fun k ↦ toWeakSpace ℝ H (r k)) atTop (𝓝 (toWeakSpace ℝ H rBar)))
    (hb_weak : Tendsto (fun k ↦ toWeakSpace ℝ G (b k)) atTop (𝓝 (toWeakSpace ℝ G bBar)))
    (hεa : Tendsto εa atTop (𝓝 0)) (hεb : Tendsto εb atTop (𝓝 0))
    (hprimal : Tendsto (fun k ↦ L (r k) - s k) atTop (𝓝 0))
    (hdual : Tendsto (fun k ↦ a k + L.adjoint (b k)) atTop (𝓝 0)) :
    -L.adjoint bBar ∈ A rBar ∧ bBar ∈ B (L rBar) := by
  let V : Submodule ℝ (WithLp 2 (H × G)) :=
    { carrier := {w | w.ofLp.2 = L w.ofLp.1}
      add_mem' := fun {p q} hp hq ↦ by
        change (p + q).ofLp.2 = L (p + q).ofLp.1
        simp only [WithLp.ofLp_add, Prod.snd_add, Prod.fst_add, map_add]
        exact congrArg₂ (· + ·) hp hq
      zero_mem' := by change (0 : G) = L 0; simp
      smul_mem' := fun c {p} hp ↦ by
        change (c • p).ofLp.2 = L (c • p).ofLp.1
        simp only [WithLp.ofLp_smul, Prod.smul_snd, Prod.smul_fst, map_smul]
        exact congrArg (c • ·) hp }
  have hV_closed : IsClosed (V : Set (WithLp 2 (H × G))) :=
    isClosed_eq (WithLp.continuous_snd 2 H G) (L.continuous.comp (WithLp.continuous_fst 2 H G))
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let xSeq : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2 (r k, s k)
  let uSeq : ℕ → WithLp 2 (H × G) := fun k ↦ WithLp.toLp 2 (a k, b k)
  let xBar : WithLp 2 (H × G) := WithLp.toLp 2 (rBar, L rBar)
  let uBar : WithLp 2 (H × G) := WithLp.toLp 2 (-L.adjoint bBar, bBar)
  have hLr_weak : Tendsto (fun k ↦ toWeakSpace ℝ G (L (r k))) atTop
      (𝓝 (toWeakSpace ℝ G (L rBar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    exact fun g ↦ (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hr) (g.comp L)
  have hs_weak : Tendsto (fun k ↦ toWeakSpace ℝ G (s k)) atTop (𝓝 (toWeakSpace ℝ G (L rBar))) := by
    have hdiff_weak := ((toWeakSpaceCLM ℝ G).continuous.tendsto 0).comp hprimal
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]; intro y
    have h1 := tendsto_inner_of_tendsto_toWeakSpace hLr_weak y
    have h2 := tendsto_inner_of_tendsto_toWeakSpace hdiff_weak y
    rw [inner_zero_right] at h2
    simpa using (h1.sub h2).congr fun k ↦ by rw [← inner_sub_right, sub_sub_cancel]
  have hLb_weak : Tendsto (fun k ↦ toWeakSpace ℝ H ((L.adjoint : G →L[ℝ] H) (b k))) atTop
      (𝓝 (toWeakSpace ℝ H (L.adjoint bBar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    exact fun f ↦ (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hb_weak)
      (f.comp L.adjoint)
  have ha_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (a k)) atTop
      (𝓝 (toWeakSpace ℝ H (-L.adjoint bBar))) := by
    have hsum_weak := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hdual
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]; intro y
    have h1 := tendsto_inner_of_tendsto_toWeakSpace hsum_weak y
    have h2 := tendsto_inner_of_tendsto_toWeakSpace hLb_weak y
    rw [inner_zero_right] at h1
    have hsub := h1.sub h2; rw [zero_sub, ← inner_neg_right] at hsub
    exact hsub.congr fun k ↦ by rw [← inner_sub_right, add_sub_cancel_right]
  have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (xSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) xBar)) := by
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]; intro w
    exact ((tendsto_inner_of_tendsto_toWeakSpace hr w.ofLp.1).add
      (tendsto_inner_of_tendsto_toWeakSpace hs_weak w.ofLp.2)).congr
      fun k ↦ (WithLp.prod_inner_apply w (xSeq k)).symm
  have hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) uBar)) := by
    rw [tendsto_toWeakSpace_iff_forall_inner_tendsto]; intro w
    exact ((tendsto_inner_of_tendsto_toWeakSpace ha_weak w.ofLp.1).add
      (tendsto_inner_of_tendsto_toWeakSpace hb_weak w.ofLp.2)).congr
      fun k ↦ (WithLp.prod_inner_apply w (uSeq k)).symm
  have hx_orth : Tendsto (fun k ↦ Vᗮ.starProjection (xSeq k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hprimal.norm)
    let pk : WithLp 2 (H × G) := WithLp.toLp 2 (r k, L (r k))
    have hpk_mem : pk ∈ V := rfl
    have hle : ‖Vᗮ.starProjection (xSeq k)‖ ≤ dist (xSeq k) pk := by
      rw [Vᗮ.norm_starProjection_eq_infDist]
      exact Metric.infDist_le_dist_of_mem (by simpa using V.le_orthogonal_orthogonal hpk_mem)
    have hsq : ‖xSeq k - pk‖ ^ 2 = ‖L (r k) - s k‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [xSeq, pk, norm_sub_rev]
    have hdist : dist (xSeq k) pk = ‖L (r k) - s k‖ := by
      rw [dist_eq_norm]; nlinarith [norm_nonneg (xSeq k - pk), norm_nonneg (L (r k) - s k)]
    exact hle.trans_eq hdist
  have hu_proj : Tendsto (fun k ↦ V.starProjection (uSeq k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hdual.norm)
    let qk : WithLp 2 (H × G) := WithLp.toLp 2 (-L.adjoint (b k), b k)
    have hqk_mem : qk ∈ Vᗮ := by
      rw [V.mem_orthogonal']; intro w hw
      have hw_eq : w.ofLp.2 = L w.ofLp.1 := hw
      rw [WithLp.prod_inner_apply]; dsimp only [qk]
      rw [hw_eq, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; ring
    have hle : ‖V.starProjection (uSeq k)‖ ≤ dist (uSeq k) qk := by
      rw [V.norm_starProjection_eq_infDist]; exact Metric.infDist_le_dist_of_mem hqk_mem
    have hsq : ‖uSeq k - qk‖ ^ 2 = ‖a k + L.adjoint (b k)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [uSeq, qk, sub_neg_eq_add]
    have hdist : dist (uSeq k) qk = ‖a k + L.adjoint (b k)‖ := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (uSeq k - qk), norm_nonneg (a k + L.adjoint (b k))]
    exact hle.trans_eq hdist
  have hmem_prod : ∀ k, uSeq k ∈ enlargement (εa k + εb k) (prodPairOp A B) (xSeq k) :=
    fun k ↦ prodPairOp_enlargement_subset A B (xSeq k) ⟨ha k, hb k⟩
  exact ((hA.prodPairOp hB).mem_and_tendsto_inner_of_subspace_proj V hmem_prod hx_weak hu_weak
    (by simpa using hεa.add hεb) hx_orth hu_proj).1

/-- **Multi-operator finite-sum adjoint graph limit corollary**: for a finite family of maximally
monotone operators $T_i : H_i \to \mathcal{P}(H_i)$ ($i \in \iota$), a maximally monotone operator
$T_0 : H_0 \to \mathcal{P}(H_0)$, and bounded linear maps $G_i : H_0 \to_L H_i$, if
$y_{0,k} \in T_0^{[\varepsilon_{0,k}]}(x_{0,k})$, $y_{i,k} \in T_i^{[\varepsilon_{i,k}]}(x_{i,k})$,
$x_{0,k} \rightharpoonup \bar{z}$, $y_{i,k} \rightharpoonup \bar{w}_i$, $\varepsilon_{0,k} \to 0$,
$\varepsilon_{i,k} \to 0$, $G_i x_{0,k} - x_{i,k} \to 0$, and
$y_{0,k} + \sum_i G_i^* y_{i,k} \to 0$, then $\bar{w}_i \in T_i(G_i \bar{z})$ for all $i$ and
$-\sum_i G_i^* \bar{w}_i \in T_0(\bar{z})$. -/
theorem mem_graph_family_of_tendsto_sum_adjoint {ι : Type*} [Fintype ι]
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)]
    {T₀ : H₀ → Set H₀} (hT₀ : IsMaximalMonotone T₀)
    {T : ∀ i, H i → Set (H i)} (hT : ∀ i, IsMaximalMonotone (T i))
    (G : ∀ i, H₀ →L[ℝ] H i)
    {x₀ y₀ : ℕ → H₀} {ε₀ : ℕ → ℝ} {zBar : H₀}
    {x y : ℕ → ∀ i, H i} {ε : ℕ → ι → ℝ} {wBar : ∀ i, H i}
    (hmem₀ : ∀ k, y₀ k ∈ enlargement (ε₀ k) T₀ (x₀ k))
    (hmem : ∀ k i, y k i ∈ enlargement (ε k i) (T i) (x k i))
    (hx₀ : Tendsto (fun k ↦ toWeakSpace ℝ H₀ (x₀ k)) atTop (𝓝 (toWeakSpace ℝ H₀ zBar)))
    (hy : ∀ i, Tendsto (fun k ↦ toWeakSpace ℝ (H i) (y k i)) atTop
      (𝓝 (toWeakSpace ℝ (H i) (wBar i))))
    (hε₀ : Tendsto ε₀ atTop (𝓝 0))
    (hε : ∀ i, Tendsto (fun k ↦ ε k i) atTop (𝓝 0))
    (hprimal : ∀ i, Tendsto (fun k ↦ G i (x₀ k) - x k i) atTop (𝓝 0))
    (hdual : Tendsto (fun k ↦ y₀ k + ∑ i, (G i).adjoint (y k i)) atTop (𝓝 0)) :
    (∀ i, wBar i ∈ T i (G i zBar)) ∧ -(∑ i, (G i).adjoint (wBar i)) ∈ T₀ zBar := by
  let L : H₀ →L[ℝ] PiLp 2 H :=
    (PiLp.continuousLinearEquiv 2 ℝ H).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi G)
  have hL_apply : ∀ (z : H₀) (i : ι), L z i = G i z := fun _ _ ↦ rfl
  have hL_adj : ∀ w : PiLp 2 H, L.adjoint w = ∑ i, (G i).adjoint (w i) := fun w ↦ by
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_apply, ContinuousLinearMap.adjoint_inner_right]
  let sSeq : ℕ → PiLp 2 H := fun k ↦ WithLp.toLp 2 (x k)
  let bSeq : ℕ → PiLp 2 H := fun k ↦ WithLp.toLp 2 (y k)
  let bBar : PiLp 2 H := WithLp.toLp 2 wBar
  have hb_enlarge : ∀ k, bSeq k ∈ enlargement (∑ i, ε k i) (depProdOp T) (sSeq k) :=
    fun k ↦ depProdOp_enlargement_subset T (sSeq k) (fun i ↦ hmem k i)
  have hprimal_prod : Tendsto (fun k ↦ L (x₀ k) - sSeq k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsq_lim : Tendsto (fun k ↦ ‖L (x₀ k) - sSeq k‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ ∑ i, ‖G i (x₀ k) - x k i‖ ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ ↦
          (by simpa using ((hprimal i).norm).pow 2 :
            Tendsto (fun k ↦ ‖G i (x₀ k) - x k i‖ ^ 2) atTop (𝓝 0))
      exact hsum.congr fun k ↦ (PiLp.norm_sq_eq_of_L2 H (L (x₀ k) - sSeq k)).symm
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  obtain ⟨h₀, hprod⟩ := mem_graph_of_tendsto_comp_adjoint hT₀ (IsMaximalMonotone.depProdOp hT) L
    hmem₀ hb_enlarge hx₀ (tendsto_toWeakSpace_piLp_dep_iff.mpr hy) hε₀
    (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hε i)
    hprimal_prod (hdual.congr fun k ↦ by rw [hL_adj])
  rw [hL_adj] at h₀
  exact ⟨hprod, h₀⟩

end ClosedSubspaceAndCompositions
end AlvesSubspaceGraph

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- `Real.sqrt` is monotone on `[0, ∞) ⊆ ℝ`. -/
theorem isMonotoneOperatorOn_Ici_sqrt :
    GameTheory.IsMonotoneOperatorOn (Set.Ici (0 : ℝ)) Real.sqrt := by
  intro x _ y _; simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total y x with hyx | hxy
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (Real.sqrt_le_sqrt hyx))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (sub_nonpos.mpr (Real.sqrt_le_sqrt hxy))

/-- `Real.sqrt` is not $K$-Lipschitz on `[0, ∞) ⊆ ℝ` for any $K \ge 0$, separating
`IsMaximalMonotone.opAdd_ofFunOn_of_continuousOn` from global Lipschitz perturbation rules. -/
theorem not_lipschitzOnWith_Ici_sqrt (K : ℝ≥0) :
    ¬ LipschitzOnWith K Real.sqrt (Set.Ici (0 : ℝ)) := by
  intro hlip
  let x : ℝ := 1 / (((K : ℝ) + 1) ^ 2)
  have hK1_pos : 0 < (K : ℝ) + 1 := by positivity
  have hx_mem : x ∈ Set.Ici (0 : ℝ) := div_nonneg zero_le_one (sq_nonneg _)
  have hbd := hlip.dist_le_mul x hx_mem 0 (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.sqrt_zero, sub_zero] at hbd
  have hsqrt_x : Real.sqrt x = 1 / ((K : ℝ) + 1) := by
    dsimp only [x]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hK1_pos.le]
  rw [hsqrt_x, abs_of_pos (one_div_pos.mpr hK1_pos), abs_of_nonneg hx_mem] at hbd
  have hstrict : (K : ℝ) * x < 1 / ((K : ℝ) + 1) := by
    dsimp only [x]; rw [mul_one_div, div_lt_div_iff₀ (sq_pos_of_pos hK1_pos) hK1_pos]
    nlinarith [K.coe_nonneg]
  linarith

/-- Nontrivial positive witness for `IsMaximalMonotone.opAdd_ofFunOn_of_continuousOn`: on
`[0, ∞) ⊆ ℝ`, adding the non-Lipschitz continuous monotone map `Real.sqrt` to
`VariationalAnalysis.convexNormalCone (Set.Ici 0)` yields a maximally monotone operator. -/
theorem isMaximalMonotone_opAdd_Ici_sqrt_convexNormalCone :
    IsMaximalMonotone
      (opAdd (ofFunOn (Set.Ici (0 : ℝ)) Real.sqrt)
        (VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)))) := by
  have hB : IsMaximalMonotone (VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ))) :=
    isMaximalMonotone_convexNormalCone ⟨0, le_rfl⟩ isClosed_Ici (convex_Ici 0)
  exact hB.opAdd_ofFunOn_of_continuousOn isClosed_Ici Subset.rfl isMonotoneOperatorOn_Ici_sqrt
    Real.continuous_sqrt.continuousOn (fun _ ⟨_, hv⟩ ↦ hv.1)

/-- For any $L > 0$ on a real inner product space $H$, the linear scaling $x \mapsto L \cdot x$ is
$L^{-1}$-cocoercive on every subset $D \subseteq H$. -/
theorem isCocoerciveOn_smul_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) {L : ℝ} (hL : 0 < L) :
    IsCocoerciveOn D L⁻¹ (fun x : H ↦ L • x) := by
  intro x y _ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le, mul_pow, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← mul_assoc, show L⁻¹ * L ^ 2 = L by field_simp [hL.ne']]

/-- **Sharpness of Svaiter's $1/4$ constant**: for $L > 0$, $F(x) = L \cdot x$, any $D \subseteq H$,
any $z, z' \in H$ whose midpoint $\frac{1}{2}(z + z')$ lies in $D$, and any
$\varepsilon < L \|z' - z\|^2 / 4$, we have $F(z) \notin (F|_D)^{[\varepsilon]}(z')$. -/
theorem not_mem_enlargement_ofFunOn_smul_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} {L ε : ℝ} {z z' : H}
    (hmid : (1 / 2 : ℝ) • (z + z') ∈ D) (hε : ε < L * ‖z' - z‖ ^ 2 / 4) :
    L • z ∉ enlargement ε (ofFunOn D (fun x : H ↦ L • x)) z' := by
  intro hmem
  let y : H := (1 / 2 : ℝ) • (z + z')
  have hineq := hmem (y := y) (w := L • y) ⟨hmid, rfl⟩
  have hhalf : ∀ a b : H, a - (1 / 2 : ℝ) • (b + a) = (1 / 2 : ℝ) • (a - b) := fun a b ↦ by
    calc a - (1 / 2 : ℝ) • (b + a)
        = ((1 : ℝ) - 1 / 2) • a - (1 / 2 : ℝ) • b := by rw [sub_smul, one_smul, smul_add]; abel
      _ = (1 / 2 : ℝ) • (a - b) := by rw [smul_sub]; norm_num
  have hzy : z' - y = (1 / 2 : ℝ) • (z' - z) := hhalf z' z
  have hFzy : L • z - L • y = (-(L / 2)) • (z' - z) := by
    have hz_sub : z - y = (1 / 2 : ℝ) • (z - z') := by
      dsimp only [y]; rw [add_comm z z']; exact hhalf z z'
    rw [← smul_sub, hz_sub, smul_smul, show z - z' = -(z' - z) by abel, smul_neg, ← neg_smul]
    congr 1; ring
  rw [hzy, hFzy, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hineq
  linarith

/-- Existential sharpness witness on any nontrivial real inner product space $H$: for every $L > 0$,
there exist an $L^{-1}$-cocoercive operator $F$ on $H$ and distinct points $z, z' \in H$ such that
$F(z) \in F^{[L \|z' - z\|^2 / 4]}(z')$, yet $F(z) \notin F^{[\varepsilon]}(z')$ for every
$\varepsilon < L \|z' - z\|^2 / 4$. -/
theorem exists_isCocoerciveOn_not_mem_enlargement_of_lt (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {L : ℝ} (hL : 0 < L) :
    ∃ (F : H → H) (z z' : H), z ≠ z' ∧ IsCocoerciveOn Set.univ L⁻¹ F ∧
      F z ∈ enlargement (L * ‖z' - z‖ ^ 2 / 4) (ofFunOn Set.univ F) z' ∧
      ∀ ε < L * ‖z' - z‖ ^ 2 / 4, F z ∉ enlargement ε (ofFunOn Set.univ F) z' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ L • x, 0, v, hv.symm, isCocoerciveOn_smul_id Set.univ hL,
    mem_enlargement_ofFunOn_of_isCocoerciveOn hL (isCocoerciveOn_smul_id Set.univ hL) (mem_univ 0)
      v,
    fun ε hε ↦ not_mem_enlargement_ofFunOn_smul_of_lt (mem_univ _) hε⟩

end Witnesses

end MonotoneOperator
