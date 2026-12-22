module

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import PaperLib.Dynamics.Flow.PoincareSection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heteroclinic Connections, Variational Pairings, Return Exponents, and Twisted Loops

This module develops autonomous heteroclinic connections on domains $\Omega \subseteq E$,
homogeneous and inhomogeneous variational/adjoint pairing identities, the complexified
three-dimensional generalized eigenvalue problem and its universal translational zero mode,
alternating Poincaré section crossings of $N$-fronts and $N$-backs, Sandstede's return-time
exponent recurrence, and Sandstede's twisted heteroclinic loop hypotheses with index-swap symmetry:

1. **Integral curves and heteroclinic connections (`Dynamics.IsODEIntegralCurveOn`,
   `Dynamics.IsHeteroclinicConnectionOn`)**: time-shift invariance, compactness of
   $\gamma(\mathbb{R}) \cup \{x_-, x_+\}$, boundedness, and endpoint stationarity $v(x_\mp) = 0$.
2. **Variational and adjoint variational equations (`Dynamics.IsVariationalSol`,
   `Dynamics.IsInhomVariationalSolOn`, `Dynamics.IsAdjointVariationalSol`)**: tangent variational
   solution $\dot{\gamma}$ along $C^1$ integral curves, constancy of $\langle \psi(\xi), z(\xi)
   \rangle$, and Fundamental-Theorem-of-Calculus interval pairing.
3. **Complexified 3D operators and translational zero eigenmode (`Dynamics.realToComplexThree`,
   `Dynamics.complexifyThree`, `Dynamics.IsBoundedGenEigenpair`)**: coordinatewise complexification
   on `EuclideanSpace ℝ (Fin 3)` and bounded $C^1$ eigenmode $\iota_{\mathbb{C}} \circ \dot{\gamma}$
   at $\lambda = 0$ for every operator family $\mathcal{B}$.
4. **Orthogonal Poincaré sections, $N$-fronts/$N$-backs, and Sandstede return exponents
   (`Dynamics.orthoSection`, `Dynamics.IsNFrontBetween`, `Dynamics.IsNBackBetween`,
   `Dynamics.interCrossingTime`, `Dynamics.sandstedeEta`, `Dynamics.sandstedeReturnRatio`)**:
   positivity, strict monotonicity, $\beta_1 \beta_2 \le 1$ sharpness, and return-time ratios.
5. **Sandstede's twisted heteroclinic loop hypotheses (`Dynamics.paramMelnikovVec`,
   `Dynamics.twoByTwoDet`, `Dynamics.IsSandstedeTwistedLoop`)**: hypotheses (H0)–(H6) on
   `EuclideanSpace ℝ (Fin 3)` and index-swap symmetry `Dynamics.IsSandstedeTwistedLoop.symm`.

## Main declarations

* `Dynamics.IsODEIntegralCurveOn`, `Dynamics.IsHeteroclinicConnectionOn`,
  `Dynamics.IsHeteroclinicConnectionOn.shift`,
  `Dynamics.IsHeteroclinicConnectionOn.isBounded_range`,
  `Dynamics.IsHeteroclinicConnectionOn.eq_zero_endpoints`.
* `Dynamics.IsVariationalSol`, `Dynamics.IsInhomVariationalSolOn`,
  `Dynamics.IsAdjointVariationalSol`, `Dynamics.IsODEIntegralCurveOn.isVariationalSol_deriv`,
  `Dynamics.inner_adjoint_variational_eq_const`,
  `Dynamics.inner_adjoint_inhom_sub_eq_intervalIntegral`.
* `Dynamics.realToComplexThree`, `Dynamics.complexifyThree`, `Dynamics.IsBoundedGenEigenpair`,
  `Dynamics.IsHeteroclinicConnectionOn.isBoundedGenEigenpair_zero_deriv`.
* `Dynamics.orthoSection`, `Dynamics.IsNFrontBetween`, `Dynamics.IsNBackBetween`,
  `Dynamics.interCrossingTime`, `Dynamics.sandstedeEta`, `Dynamics.sandstedeReturnRatio`,
  `Dynamics.sandstedeEta_pos`, `Dynamics.strictAntiOn_sandstedeEta`,
  `Dynamics.strictAntiOn_sandstedeReturnRatio`.
* `Dynamics.paramMelnikovVec`, `Dynamics.twoByTwoDet`, `Dynamics.IsSandstedeTwistedLoop`,
  `Dynamics.IsSandstedeTwistedLoop.symm`.

## References

* Christian Kuehn, Pascal Sedlmeier, *Stability of N-front and N-back solutions in the Barkley
  model*, arXiv:2502.08349 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Dynamics

/-! ### Integral curves and heteroclinic connections on domains -/

section IntegralAndHeteroclinic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous integral curve $\gamma \colon \mathbb{R} \to E$ of $v \colon E \to E$ inside a
domain $\Omega \subseteq E$: $\gamma(\xi) \in \Omega$ and $\dot{\gamma}(\xi) = v(\gamma(\xi))$ for
every $\xi \in \mathbb{R}$. -/
def IsODEIntegralCurveOn (v : E → E) (Ω : Set E) (γ : ℝ → E) : Prop :=
  (∀ ξ : ℝ, γ ξ ∈ Ω) ∧ ∀ ξ : ℝ, HasDerivAt γ (v (γ ξ)) ξ

/-- Definitional equality for `Dynamics.IsODEIntegralCurveOn`. -/
lemma isODEIntegralCurveOn_def (v : E → E) (Ω : Set E) (γ : ℝ → E) :
    IsODEIntegralCurveOn v Ω γ =
      ((∀ ξ : ℝ, γ ξ ∈ Ω) ∧ ∀ ξ : ℝ, HasDerivAt γ (v (γ ξ)) ξ) := rfl

/-- Characterization of `Dynamics.IsODEIntegralCurveOn`. -/
@[simp, grind =]
theorem isODEIntegralCurveOn_iff {v : E → E} {Ω : Set E} {γ : ℝ → E} :
    IsODEIntegralCurveOn v Ω γ ↔
      (∀ ξ : ℝ, γ ξ ∈ Ω) ∧ ∀ ξ : ℝ, HasDerivAt γ (v (γ ξ)) ξ := Iff.rfl

/-- Every integral curve $\gamma$ on $\Omega$ is globally continuous. -/
theorem IsODEIntegralCurveOn.continuous {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (hγ.2 ξ).continuousAt

/-- Every integral curve $\gamma$ on $\Omega$ satisfies `deriv γ ξ = v (γ ξ)` everywhere. -/
theorem IsODEIntegralCurveOn.deriv_eq {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) (ξ : ℝ) : deriv γ ξ = v (γ ξ) :=
  (hγ.2 ξ).deriv

/-- Range inclusion $\gamma(\mathbb{R}) \subseteq \Omega$ for an integral curve on $\Omega$. -/
theorem IsODEIntegralCurveOn.range_subset {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) : Set.range γ ⊆ Ω := by
  rintro _ ⟨ξ, rfl⟩; exact hγ.1 ξ

/-- Time-translation invariance of autonomous integral curves on $\Omega$. -/
theorem IsODEIntegralCurveOn.shift {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) (ξ₀ : ℝ) :
    IsODEIntegralCurveOn v Ω (fun ξ ↦ γ (ξ + ξ₀)) := by
  refine ⟨fun ξ ↦ hγ.1 (ξ + ξ₀), fun ξ ↦ ?_⟩
  simpa only [Function.comp_def, id_eq, one_smul] using
    (hγ.2 (ξ + ξ₀)).scomp ξ ((hasDerivAt_id ξ).add_const ξ₀)

/-- If $v$ is $C^k$ on an open set $\Omega$ and $\gamma$ is an integral curve of $v$ on $\Omega$,
then $\gamma$ is $C^1$ on $\mathbb{R}$ whenever $v$ is continuous on $\Omega$. -/
theorem IsODEIntegralCurveOn.contDiff_one {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) (hv : ContinuousOn v Ω) : ContDiff ℝ 1 γ := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ξ ↦ (hγ.2 ξ).differentiableAt, ?_⟩
  have hderiv : deriv γ = v ∘ γ := funext hγ.deriv_eq
  rw [hderiv]
  exact hv.comp_continuous hγ.continuous hγ.1

/-- A heteroclinic connection $\gamma \colon \mathbb{R} \to E$ of $v$ on $\Omega \subseteq E$ from
$x_-$ to $x_+$: $x_- \in \Omega$, $x_+ \in \Omega$, $x_- \neq x_+$, $\gamma$ is an integral curve
of $v$ on $\Omega$, $\gamma(\xi) \to x_-$ as $\xi \to -\infty$, and $\gamma(\xi) \to x_+$ as
$\xi \to +\infty$. -/
def IsHeteroclinicConnectionOn (v : E → E) (Ω : Set E) (xMinus xPlus : E) (γ : ℝ → E) : Prop :=
  xMinus ∈ Ω ∧ xPlus ∈ Ω ∧ xMinus ≠ xPlus ∧ IsODEIntegralCurveOn v Ω γ ∧
    Tendsto γ atBot (𝓝 xMinus) ∧ Tendsto γ atTop (𝓝 xPlus)

/-- Definitional equality for `Dynamics.IsHeteroclinicConnectionOn`. -/
lemma isHeteroclinicConnectionOn_def (v : E → E) (Ω : Set E) (xMinus xPlus : E) (γ : ℝ → E) :
    IsHeteroclinicConnectionOn v Ω xMinus xPlus γ =
      (xMinus ∈ Ω ∧ xPlus ∈ Ω ∧ xMinus ≠ xPlus ∧ IsODEIntegralCurveOn v Ω γ ∧
        Tendsto γ atBot (𝓝 xMinus) ∧ Tendsto γ atTop (𝓝 xPlus)) := rfl

/-- Characterization of `Dynamics.IsHeteroclinicConnectionOn`. -/
@[simp, grind =]
theorem isHeteroclinicConnectionOn_iff {v : E → E} {Ω : Set E} {xMinus xPlus : E} {γ : ℝ → E} :
    IsHeteroclinicConnectionOn v Ω xMinus xPlus γ ↔
      xMinus ∈ Ω ∧ xPlus ∈ Ω ∧ xMinus ≠ xPlus ∧ IsODEIntegralCurveOn v Ω γ ∧
        Tendsto γ atBot (𝓝 xMinus) ∧ Tendsto γ atTop (𝓝 xPlus) := Iff.rfl

/-- Left-endpoint membership $x_- \in \Omega$ of a heteroclinic connection. -/
theorem IsHeteroclinicConnectionOn.xMinus_mem {v : E → E} {Ω : Set E} {xMinus xPlus : E}
    {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) : xMinus ∈ Ω := hγ.1

/-- Right-endpoint membership $x_+ \in \Omega$ of a heteroclinic connection. -/
theorem IsHeteroclinicConnectionOn.xPlus_mem {v : E → E} {Ω : Set E} {xMinus xPlus : E}
    {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) : xPlus ∈ Ω := hγ.2.1

/-- Distinctness $x_- \neq x_+$ of the asymptotic endpoints of a heteroclinic connection. -/
theorem IsHeteroclinicConnectionOn.ne_endpoints {v : E → E} {Ω : Set E} {xMinus xPlus : E}
    {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) : xMinus ≠ xPlus := hγ.2.2.1

/-- Extraction of the underlying `IsODEIntegralCurveOn` from `IsHeteroclinicConnectionOn`. -/
theorem IsHeteroclinicConnectionOn.isODEIntegralCurveOn {v : E → E} {Ω : Set E} {xMinus xPlus : E}
    {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    IsODEIntegralCurveOn v Ω γ := hγ.2.2.2.1

/-- Time-translation invariance $\xi \mapsto \gamma(\xi + \xi_0)$ of a heteroclinic connection. -/
theorem IsHeteroclinicConnectionOn.shift {v : E → E} {Ω : Set E} {xMinus xPlus : E} {γ : ℝ → E}
    (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) (ξ₀ : ℝ) :
    IsHeteroclinicConnectionOn v Ω xMinus xPlus (fun ξ ↦ γ (ξ + ξ₀)) := by
  refine ⟨hγ.1, hγ.2.1, hγ.2.2.1, hγ.isODEIntegralCurveOn.shift ξ₀, ?_, ?_⟩
  · exact hγ.2.2.2.2.1.comp (tendsto_atBot_add_const_right atBot ξ₀ tendsto_id)
  · exact hγ.2.2.2.2.2.comp (tendsto_atTop_add_const_right atTop ξ₀ tendsto_id)

/-- For any heteroclinic connection $\gamma$ from $x_-$ to $x_+$, the extended orbit
$\gamma(\mathbb{R}) \cup \{x_-, x_+\}$ is compact in $E$. -/
theorem IsHeteroclinicConnectionOn.isCompact_range_union_endpoints {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    IsCompact (Set.range γ ∪ {xMinus, xPlus}) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU_open hcover
  have hxM_mem : xMinus ∈ ⋃ i, U i := hcover (Or.inr (Or.inl rfl))
  have hxP_mem : xPlus ∈ ⋃ i, U i := hcover (Or.inr (Or.inr rfl))
  obtain ⟨iM, hiM⟩ := mem_iUnion.mp hxM_mem
  obtain ⟨iP, hiP⟩ := mem_iUnion.mp hxP_mem
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    (hγ.2.2.2.2.1.eventually ((hU_open iM).mem_nhds hiM))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hγ.2.2.2.2.2.eventually ((hU_open iP).mem_nhds hiP))
  set M : ℝ := max (|A| + 1) (|B| + 1)
  have hK_mid : IsCompact (γ '' Icc (-M) M) :=
    isCompact_Icc.image hγ.isODEIntegralCurveOn.continuous
  have hmid_sub : γ '' Icc (-M) M ⊆ ⋃ i, U i := by
    rintro _ ⟨ξ, _, rfl⟩
    exact hcover (Or.inl ⟨ξ, rfl⟩)
  obtain ⟨s, hs⟩ := hK_mid.elim_finite_subcover U hU_open hmid_sub
  classical
  refine ⟨insert iM (insert iP s), ?_⟩
  rintro x (⟨ξ, rfl⟩ | (rfl | rfl))
  · by_cases hlt : ξ < -M
    · have hleA : ξ ≤ A := by
        have : -M ≤ A := by
          have : |A| + 1 ≤ M := le_max_left _ _
          linarith [neg_abs_le A]
        linarith
      exact mem_iUnion₂.mpr ⟨iM, Finset.mem_insert_self _ _, hA ξ hleA⟩
    · by_cases hgt : M < ξ
      · have hgeB : B ≤ ξ := by
          have : B ≤ M := by
            have : |B| + 1 ≤ M := le_max_right _ _
            linarith [le_abs_self B]
          linarith
        exact mem_iUnion₂.mpr ⟨iP, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          hB ξ hgeB⟩
      · have hIcc : ξ ∈ Icc (-M) M := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs ⟨ξ, hIcc, rfl⟩)
        exact mem_iUnion₂.mpr
          ⟨i, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi), hxi⟩
  · exact mem_iUnion₂.mpr ⟨iM, Finset.mem_insert_self _ _, hiM⟩
  · exact mem_iUnion₂.mpr ⟨iP, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hiP⟩

/-- The closure of the range of a heteroclinic connection equals
$\gamma(\mathbb{R}) \cup \{x_-, x_+\}$. -/
theorem IsHeteroclinicConnectionOn.closure_range_eq {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    closure (Set.range γ) = Set.range γ ∪ {xMinus, xPlus} := by
  apply Subset.antisymm
  · exact hγ.isCompact_range_union_endpoints.isClosed.closure_subset_iff.mpr subset_union_left
  · rintro x (hx | (rfl | rfl))
    · exact subset_closure hx
    · exact mem_closure_of_tendsto hγ.2.2.2.2.1 (Eventually.of_forall fun ξ ↦ ⟨ξ, rfl⟩)
    · exact mem_closure_of_tendsto hγ.2.2.2.2.2 (Eventually.of_forall fun ξ ↦ ⟨ξ, rfl⟩)

/-- The closure of the range of a heteroclinic connection on $\Omega$ stays inside $\Omega$. -/
theorem IsHeteroclinicConnectionOn.closure_range_subset {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    closure (Set.range γ) ⊆ Ω := by
  rw [hγ.closure_range_eq]
  rintro x (⟨ξ, rfl⟩ | (rfl | rfl))
  · exact hγ.isODEIntegralCurveOn.1 ξ
  · exact hγ.1
  · exact hγ.2.1

/-- Every heteroclinic connection has bounded range in $E$. -/
theorem IsHeteroclinicConnectionOn.isBounded_range {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    Bornology.IsBounded (Set.range γ) :=
  hγ.isCompact_range_union_endpoints.isBounded.subset subset_union_left

/-- The derivative $\dot{\gamma}$ of a heteroclinic connection is never identically zero. -/
theorem IsHeteroclinicConnectionOn.deriv_ne_zero {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) :
    deriv γ ≠ 0 := by
  intro hzero
  have hconst : ∀ ξ : ℝ, γ ξ = γ 0 := fun ξ ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hγ.isODEIntegralCurveOn.2 t).differentiableAt)
      (fun t ↦ congr_fun hzero t) ξ 0
  have hM : Tendsto (fun _ : ℝ ↦ γ 0) atBot (𝓝 xMinus) :=
    hγ.2.2.2.2.1.congr hconst
  have hP : Tendsto (fun _ : ℝ ↦ γ 0) atTop (𝓝 xPlus) :=
    hγ.2.2.2.2.2.congr hconst
  have hxM : γ 0 = xMinus := tendsto_nhds_unique tendsto_const_nhds hM
  have hxP : γ 0 = xPlus := tendsto_nhds_unique tendsto_const_nhds hP
  exact hγ.ne_endpoints (hxM.symm.trans hxP)

private lemma eq_zero_of_tendsto_atTop_integralCurve {v : E → E} {Ω : Set E} {xPlus : E}
    {γ : ℝ → E} (hγ : IsODEIntegralCurveOn v Ω γ) (hxP : xPlus ∈ Ω)
    (hlim : Tendsto γ atTop (𝓝 xPlus)) (hv : ContinuousOn v Ω) : v xPlus = 0 := by
  by_contra hne
  have hpos : 0 < ‖v xPlus‖ := norm_pos_iff.mpr hne
  set ε : ℝ := ‖v xPlus‖ / 4 with hε_def
  have hε : 0 < ε := by positivity
  have hvlim : Tendsto (fun ξ ↦ v (γ ξ)) atTop (𝓝 (v xPlus)) :=
    (hv.continuousWithinAt hxP).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall hγ.1))
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim ε hε
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hvlim ε hε
  set T : ℝ := max T₁ T₂
  let g : ℝ → E := fun ξ ↦ γ ξ - ξ • v xPlus
  have hg_deriv : ∀ ξ ∈ Icc T (T + 1),
      HasDerivWithinAt g (v (γ ξ) - v xPlus) (Icc T (T + 1)) ξ := fun ξ _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ y • v xPlus) (v xPlus) ξ := by
      simpa using (hasDerivAt_id ξ).smul_const (v xPlus)
    exact ((hγ.2 ξ).sub hlin).hasDerivWithinAt
  have hg_le : ∀ ξ ∈ Icc T (T + 1), ‖v (γ ξ) - v xPlus‖ ≤ ε := fun ξ hξ ↦ by
    have hT2 : T₂ ≤ ξ := le_trans (le_max_right T₁ T₂) hξ.1
    have hlt : dist (v (γ ξ)) (v xPlus) < ε := hT₂ ξ hT2
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hconv : Convex ℝ (Icc T (T + 1)) := convex_Icc T (T + 1)
  have hmvi := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_le (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have hnorm1 : ‖(T + 1 : ℝ) - T‖ = 1 := by norm_num
  rw [hnorm1, mul_one] at hmvi
  have hdiff : g (T + 1) - g T = (γ (T + 1) - xPlus) + (xPlus - γ T) - v xPlus := by
    simp only [g, add_smul, one_smul]; abel
  have hd1 : ‖γ (T + 1) - xPlus‖ < ε := by
    simpa [dist_eq_norm] using hT₁ (T + 1) (by linarith [le_max_left T₁ T₂])
  have hd2 : ‖xPlus - γ T‖ < ε := by
    rw [norm_sub_rev]
    simpa [dist_eq_norm] using hT₁ T (le_max_left T₁ T₂)
  have htri : ‖v xPlus‖ ≤ ‖g (T + 1) - g T‖ + ‖γ (T + 1) - xPlus‖ + ‖xPlus - γ T‖ := by
    have heq : v xPlus = (γ (T + 1) - xPlus) + (xPlus - γ T) - (g (T + 1) - g T) := by
      rw [hdiff]; abel
    calc ‖v xPlus‖
        = ‖(γ (T + 1) - xPlus) + (xPlus - γ T) - (g (T + 1) - g T)‖ := by rw [← heq]
      _ ≤ ‖(γ (T + 1) - xPlus) + (xPlus - γ T)‖ + ‖g (T + 1) - g T‖ := norm_sub_le _ _
      _ ≤ ‖γ (T + 1) - xPlus‖ + ‖xPlus - γ T‖ + ‖g (T + 1) - g T‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ = ‖g (T + 1) - g T‖ + ‖γ (T + 1) - xPlus‖ + ‖xPlus - γ T‖ := by ring
  linarith [hmvi, hd1, hd2, htri, hε_def]

/-- **Stationary Endpoints of Heteroclinic Connections**: if $v \colon E \to E$ is continuous on
$\Omega$ and $\gamma$ is a heteroclinic connection of $v$ on $\Omega$ from $x_-$ to $x_+$, then
both asymptotic endpoints are equilibria: $v(x_-) = 0$ and $v(x_+) = 0$. -/
theorem IsHeteroclinicConnectionOn.eq_zero_endpoints {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ)
    (hv : ContinuousOn v Ω) : v xMinus = 0 ∧ v xPlus = 0 := by
  refine ⟨?_, eq_zero_of_tendsto_atTop_integralCurve hγ.isODEIntegralCurveOn hγ.2.1
    hγ.2.2.2.2.2 hv⟩
  have hrev : IsODEIntegralCurveOn (-v) Ω (fun ξ ↦ γ (-ξ)) := by
    refine ⟨fun ξ ↦ hγ.isODEIntegralCurveOn.1 (-ξ), fun ξ ↦ ?_⟩
    simpa only [Function.comp_def, neg_smul, one_smul, Pi.neg_apply] using
      (hγ.isODEIntegralCurveOn.2 (-ξ)).scomp ξ (hasDerivAt_id ξ).neg
  have hneg0 : (-v) xMinus = 0 :=
    eq_zero_of_tendsto_atTop_integralCurve hrev hγ.1
      (hγ.2.2.2.2.1.comp tendsto_neg_atTop_atBot) hv.neg
  exact neg_eq_zero.mp hneg0

/-- When $v$ is continuous on $\Omega$, the derivative $\dot{\gamma}$ of a heteroclinic connection
on $\Omega$ has bounded range in $E$. -/
theorem IsHeteroclinicConnectionOn.isBounded_range_deriv {v : E → E} {Ω : Set E}
    {xMinus xPlus : E} {γ : ℝ → E} (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ)
    (hv : ContinuousOn v Ω) : Bornology.IsBounded (Set.range (deriv γ)) := by
  have hK := hγ.isCompact_range_union_endpoints
  have hsub : Set.range γ ∪ {xMinus, xPlus} ⊆ Ω := by
    rw [← hγ.closure_range_eq]; exact hγ.closure_range_subset
  have hK_img : IsCompact (v '' (Set.range γ ∪ {xMinus, xPlus})) :=
    hK.image_of_continuousOn (hv.mono hsub)
  refine hK_img.isBounded.subset ?_
  rintro _ ⟨ξ, rfl⟩
  rw [hγ.isODEIntegralCurveOn.deriv_eq ξ]
  exact ⟨γ ξ, Or.inl ⟨ξ, rfl⟩, rfl⟩

end IntegralAndHeteroclinic

/-! ### Variational and adjoint variational equations and FTC pairing identities -/

section VariationalEquations

section NormedVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution $z \colon \mathbb{R} \to E$ of the homogeneous linear variational equation
$\dot{z}(\xi) = L(\xi) z(\xi)$ on $\mathbb{R}$. -/
def IsVariationalSol (L : ℝ → E →L[ℝ] E) (z : ℝ → E) : Prop :=
  ∀ ξ : ℝ, HasDerivAt z (L ξ (z ξ)) ξ

/-- Definitional equality for `Dynamics.IsVariationalSol`. -/
lemma isVariationalSol_def (L : ℝ → E →L[ℝ] E) (z : ℝ → E) :
    IsVariationalSol L z = ∀ ξ : ℝ, HasDerivAt z (L ξ (z ξ)) ξ := rfl

/-- Characterization of `Dynamics.IsVariationalSol`. -/
@[simp, grind =]
theorem isVariationalSol_iff {L : ℝ → E →L[ℝ] E} {z : ℝ → E} :
    IsVariationalSol L z ↔ ∀ ξ : ℝ, HasDerivAt z (L ξ (z ξ)) ξ := Iff.rfl

/-- Solution $z \colon \mathbb{R} \to E$ of the inhomogeneous linear variational equation
$\dot{z}(\xi) = L(\xi) z(\xi) + h(\xi)$ within a set $S \subseteq \mathbb{R}$. -/
def IsInhomVariationalSolOn (L : ℝ → E →L[ℝ] E) (h : ℝ → E) (S : Set ℝ) (z : ℝ → E) : Prop :=
  ∀ ξ ∈ S, HasDerivWithinAt z (L ξ (z ξ) + h ξ) S ξ

/-- Definitional equality for `Dynamics.IsInhomVariationalSolOn`. -/
lemma isInhomVariationalSolOn_def (L : ℝ → E →L[ℝ] E) (h : ℝ → E) (S : Set ℝ) (z : ℝ → E) :
    IsInhomVariationalSolOn L h S z =
      ∀ ξ ∈ S, HasDerivWithinAt z (L ξ (z ξ) + h ξ) S ξ := rfl

/-- Characterization of `Dynamics.IsInhomVariationalSolOn`. -/
@[simp, grind =]
theorem isInhomVariationalSolOn_iff {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {S : Set ℝ} {z : ℝ → E} :
    IsInhomVariationalSolOn L h S z ↔
      ∀ ξ ∈ S, HasDerivWithinAt z (L ξ (z ξ) + h ξ) S ξ := Iff.rfl

/-- Every homogeneous variational solution solves the zero-forcing inhomogeneous equation on any
set $S \subseteq \mathbb{R}$. -/
theorem IsVariationalSol.isInhomVariationalSolOn {L : ℝ → E →L[ℝ] E} {z : ℝ → E}
    (hz : IsVariationalSol L z) (S : Set ℝ) :
    IsInhomVariationalSolOn L 0 S z := fun ξ _ ↦ by
  simpa using (hz ξ).hasDerivWithinAt

/-- Monotonicity of `IsInhomVariationalSolOn` under shrinking the domain $S' \subseteq S$. -/
theorem IsInhomVariationalSolOn.mono {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {S S' : Set ℝ} {z : ℝ → E}
    (hz : IsInhomVariationalSolOn L h S z) (hsub : S' ⊆ S) :
    IsInhomVariationalSolOn L h S' z :=
  fun ξ hξ ↦ (hz ξ (hsub hξ)).mono hsub

/-- **Tangent Variational Theorem**: along any integral curve $\gamma$ of a $C^1$ vector field $v$
on an open domain $\Omega \subseteq E$, the velocity $\dot{\gamma}$ solves the homogeneous
variational equation $\ddot{\gamma}(\xi) = \mathrm{d}v_{\gamma(\xi)}(\dot{\gamma}(\xi))$. -/
theorem IsODEIntegralCurveOn.isVariationalSol_deriv {v : E → E} {Ω : Set E} {γ : ℝ → E}
    (hγ : IsODEIntegralCurveOn v Ω γ) (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    IsVariationalSol (fun ξ ↦ fderiv ℝ v (γ ξ)) (deriv γ) := by
  intro ξ
  have hmem : Ω ∈ 𝓝 (γ ξ) := hΩ.mem_nhds (hγ.1 ξ)
  have hdiff : DifferentiableAt ℝ v (γ ξ) :=
    (hv.contDiffAt hmem).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (v ∘ γ) (fderiv ℝ v (γ ξ) (v (γ ξ))) ξ :=
    hdiff.hasFDerivAt.comp_hasDerivAt ξ (hγ.2 ξ)
  have heq : deriv γ = v ∘ γ := funext hγ.deriv_eq
  rw [heq]
  simpa only [Function.comp_apply] using hcomp

end NormedVariational

section AdjointPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Solution $\psi \colon \mathbb{R} \to E$ of the adjoint variational equation along
$L \colon \mathbb{R} \to \mathcal{L}(E, E)$: $\psi$ has a derivative $\psi'(\xi)$ at every
$\xi \in \mathbb{R}$ satisfying $\langle \psi'(\xi), w \rangle = -\langle \psi(\xi), L(\xi) w
\rangle$ for all $w \in E$. -/
def IsAdjointVariationalSol (L : ℝ → E →L[ℝ] E) (ψ : ℝ → E) : Prop :=
  ∃ ψ' : ℝ → E, (∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ) ∧
    ∀ (ξ : ℝ) (w : E), ⟪ψ' ξ, w⟫ = -⟪ψ ξ, L ξ w⟫

/-- Definitional equality for `Dynamics.IsAdjointVariationalSol`. -/
lemma isAdjointVariationalSol_def (L : ℝ → E →L[ℝ] E) (ψ : ℝ → E) :
    IsAdjointVariationalSol L ψ =
      (∃ ψ' : ℝ → E, (∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ) ∧
        ∀ (ξ : ℝ) (w : E), ⟪ψ' ξ, w⟫ = -⟪ψ ξ, L ξ w⟫) := rfl

/-- Characterization of `Dynamics.IsAdjointVariationalSol`. -/
@[simp, grind =]
theorem isAdjointVariationalSol_iff {L : ℝ → E →L[ℝ] E} {ψ : ℝ → E} :
    IsAdjointVariationalSol L ψ ↔
      ∃ ψ' : ℝ → E, (∀ ξ : ℝ, HasDerivAt ψ (ψ' ξ) ξ) ∧
        ∀ (ξ : ℝ) (w : E), ⟪ψ' ξ, w⟫ = -⟪ψ ξ, L ξ w⟫ := Iff.rfl

/-- Every adjoint variational solution is continuous on $\mathbb{R}$. -/
theorem IsAdjointVariationalSol.continuous {L : ℝ → E →L[ℝ] E} {ψ : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ) : Continuous ψ := by
  rcases hψ with ⟨ψ', hψ', _⟩
  exact continuous_iff_continuousAt.mpr fun ξ ↦ (hψ' ξ).continuousAt

/-- Two-sided derivative of the inner-product pairing $\xi \mapsto \langle \psi(\xi), z(\xi)
\rangle$ along an adjoint solution $\psi$ and a two-sided inhomogeneous variational solution $z$. -/
theorem hasDerivAt_inner_adjoint_inhom {L : ℝ → E →L[ℝ] E} {ψ z : ℝ → E} {ξ : ℝ}
    (hψ : IsAdjointVariationalSol L ψ) {h : E}
    (hz : HasDerivAt z (L ξ (z ξ) + h) ξ) :
    HasDerivAt (fun t ↦ ⟪ψ t, z t⟫) ⟪ψ ξ, h⟫ ξ := by
  rcases hψ with ⟨ψ', hψ', hadj⟩
  have hd := (hψ' ξ).inner ℝ hz
  have hval : ⟪ψ ξ, L ξ (z ξ) + h⟫ + ⟪ψ' ξ, z ξ⟫ = ⟪ψ ξ, h⟫ := by
    rw [hadj ξ (z ξ), inner_add_right]
    ring
  rwa [hval] at hd

/-- Within-set derivative of the inner-product pairing $\xi \mapsto \langle \psi(\xi), z(\xi)
\rangle$ along an adjoint solution $\psi$ and an inhomogeneous variational solution $z$ on $S$. -/
theorem hasDerivWithinAt_inner_adjoint_inhom {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {S : Set ℝ}
    {ψ z : ℝ → E} (hψ : IsAdjointVariationalSol L ψ) (hz : IsInhomVariationalSolOn L h S z)
    {ξ : ℝ} (hξ : ξ ∈ S) :
    HasDerivWithinAt (fun t ↦ ⟪ψ t, z t⟫) ⟪ψ ξ, h ξ⟫ S ξ := by
  rcases hψ with ⟨ψ', hψ', hadj⟩
  have hd := ((hψ' ξ).hasDerivWithinAt (s := S)).inner ℝ (hz ξ hξ)
  have hval : ⟪ψ ξ, L ξ (z ξ) + h ξ⟫ + ⟪ψ' ξ, z ξ⟫ = ⟪ψ ξ, h ξ⟫ := by
    rw [hadj ξ (z ξ), inner_add_right]
    ring
  rwa [hval] at hd

/-- **Exact Constancy of Homogeneous Variational Pairing**: if $\psi$ solves the adjoint
variational equation along $L$ and $z$ solves the homogeneous variational equation along $L$, then
$\langle \psi(\xi), z(\xi) \rangle = \langle \psi(\xi_0), z(\xi_0) \rangle$ for all
$\xi, \xi_0 \in \mathbb{R}$. -/
theorem inner_adjoint_variational_eq_const {L : ℝ → E →L[ℝ] E} {ψ z : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ) (hz : IsVariationalSol L z) (ξ ξ₀ : ℝ) :
    ⟪ψ ξ, z ξ⟫ = ⟪ψ ξ₀, z ξ₀⟫ := by
  have hd0 : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪ψ s, z s⟫) 0 t := fun t ↦ by
    have hz0 : HasDerivAt z (L t (z t) + 0) t := by simpa using hz t
    simpa using hasDerivAt_inner_adjoint_inhom hψ hz0
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt)
    (fun t ↦ (hd0 t).deriv) ξ ξ₀

/-- **Fundamental-Theorem-of-Calculus Variational Pairing Identity**: if $\psi$ solves the adjoint
variational equation along $L$, $z$ solves $\dot{z}(\xi) = L(\xi) z(\xi) + h(\xi)$ on the unordered
closed interval $\mathrm{uIcc}(a, b)$, and $\xi \mapsto \langle \psi(\xi), h(\xi) \rangle$ is
interval-integrable on $[a, b]$, then
$\langle \psi(b), z(b) \rangle - \langle \psi(a), z(a) \rangle =
\int_a^b \langle \psi(\xi), h(\xi) \rangle \, \mathrm{d}\xi$. -/
theorem inner_adjoint_inhom_sub_eq_intervalIntegral {L : ℝ → E →L[ℝ] E} {h : ℝ → E}
    {ψ z : ℝ → E} {a b : ℝ} (hψ : IsAdjointVariationalSol L ψ)
    (hz : IsInhomVariationalSolOn L h (uIcc a b) z)
    (hint : IntervalIntegrable (fun ξ ↦ ⟪ψ ξ, h ξ⟫) volume a b) :
    ⟪ψ b, z b⟫ - ⟪ψ a, z a⟫ = ∫ ξ in a..b, ⟪ψ ξ, h ξ⟫ := by
  have hderiv : ∀ ξ ∈ uIcc a b,
      HasDerivWithinAt (fun t ↦ ⟪ψ t, z t⟫) ⟪ψ ξ, h ξ⟫ (uIcc a b) ξ :=
    fun ξ hξ ↦ hasDerivWithinAt_inner_adjoint_inhom hψ hz hξ
  have hcont : ContinuousOn (fun t ↦ ⟪ψ t, z t⟫) (uIcc a b) :=
    fun ξ hξ ↦ (hderiv ξ hξ).continuousWithinAt
  have hright : ∀ ξ ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt (fun t ↦ ⟪ψ t, z t⟫) ⟪ψ ξ, h ξ⟫ (Ioi ξ) ξ := fun ξ hξ ↦ by
    have hmem : ξ ∈ uIcc a b := ⟨hξ.1.le, hξ.2.le⟩
    have hd := (hderiv ξ hmem).mono (Ioo_subset_Icc_self : Ioo (min a b) (max a b) ⊆ uIcc a b)
    exact (hd.hasDerivAt (Ioo_mem_nhds hξ.1 hξ.2)).hasDerivWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hright hint).symm

end AdjointPairing

end VariationalEquations

/-! ### Complexified 3D operators, generalized eigenpairs, and translational zero mode -/

section ComplexifiedThreeDim

/-- Coordinatewise $\mathbb{R}$-linear inclusion of `EuclideanSpace ℝ (Fin 3)` into `Fin 3 → ℂ`. -/
def realToComplexThree (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  fun i ↦ (x i : ℂ)

/-- Definitional equality for `Dynamics.realToComplexThree`. -/
lemma realToComplexThree_def (x : EuclideanSpace ℝ (Fin 3)) :
    realToComplexThree x = fun i ↦ (x i : ℂ) := rfl

/-- Coordinate evaluation of `Dynamics.realToComplexThree`. -/
@[simp, grind =]
theorem realToComplexThree_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    realToComplexThree x i = (x i : ℂ) := rfl

@[simp]
theorem realToComplexThree_zero : realToComplexThree 0 = 0 := by
  ext i; simp

@[simp]
theorem realToComplexThree_add (x y : EuclideanSpace ℝ (Fin 3)) :
    realToComplexThree (x + y) = realToComplexThree x + realToComplexThree y := by
  ext i; simp

@[simp]
theorem realToComplexThree_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    realToComplexThree (r • x) = (r : ℂ) • realToComplexThree x := by
  ext i; simp

/-- Injectivity of `Dynamics.realToComplexThree`. -/
theorem realToComplexThree_injective : Function.Injective realToComplexThree := by
  intro x y hxy
  ext i
  exact Complex.ofReal_injective (congr_fun hxy i)

@[simp]
theorem realToComplexThree_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)} :
    realToComplexThree x = 0 ↔ x = 0 :=
  ⟨fun h ↦ realToComplexThree_injective (h.trans realToComplexThree_zero.symm),
    fun h ↦ h ▸ realToComplexThree_zero⟩

/-- Continuous $\mathbb{R}$-linear map realization of `Dynamics.realToComplexThree`. -/
noncomputable def realToComplexThreeCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := realToComplexThree
      map_add' := realToComplexThree_add
      map_smul' := fun r x ↦ by ext i; simp }

@[simp]
theorem realToComplexThreeCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    realToComplexThreeCLM x = realToComplexThree x := rfl

/-- Complexification of a continuous $\mathbb{R}$-linear operator on `EuclideanSpace ℝ (Fin 3)`,
acting on `Fin 3 → ℂ` via its standard matrix entries. -/
noncomputable def complexifyThree
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Y : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  fun i ↦ ∑ j : Fin 3, ((A (EuclideanSpace.single j 1) i : ℝ) : ℂ) * Y j

/-- Definitional equality for `Dynamics.complexifyThree`. -/
lemma complexifyThree_def
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Y : Fin 3 → ℂ) :
    complexifyThree A Y =
      fun i ↦ ∑ j : Fin 3, ((A (EuclideanSpace.single j 1) i : ℝ) : ℂ) * Y j := rfl

/-- Coordinate evaluation of `Dynamics.complexifyThree`. -/
@[simp, grind =]
theorem complexifyThree_apply
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Y : Fin 3 → ℂ) (i : Fin 3) :
    complexifyThree A Y i =
      ∑ j : Fin 3, ((A (EuclideanSpace.single j 1) i : ℝ) : ℂ) * Y j := rfl

@[simp]
theorem complexifyThree_zero_right
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    complexifyThree A 0 = 0 := by
  ext i; simp

@[simp]
theorem complexifyThree_zero_left (Y : Fin 3 → ℂ) :
    complexifyThree 0 Y = 0 := by
  ext i; simp

@[simp]
theorem complexifyThree_add
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Y₁ Y₂ : Fin 3 → ℂ) :
    complexifyThree A (Y₁ + Y₂) = complexifyThree A Y₁ + complexifyThree A Y₂ := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem complexifyThree_smul
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (c : ℂ) (Y : Fin 3 → ℂ) :
    complexifyThree A (c • Y) = c • complexifyThree A Y := by
  ext i
  simp only [complexifyThree_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Compatibility of `Dynamics.complexifyThree` with `Dynamics.realToComplexThree`:
$A_{\mathbb{C}}(\iota_{\mathbb{C}} x) = \iota_{\mathbb{C}}(A x)$. -/
@[simp]
theorem complexifyThree_realToComplexThree
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    complexifyThree A (realToComplexThree x) = realToComplexThree (A x) := by
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) +
      x 1 • EuclideanSpace.single 1 (1 : ℝ) +
      x 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  ext i
  rw [complexifyThree_apply, realToComplexThree_apply, Fin.sum_univ_three]
  conv_rhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [realToComplexThree_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Bounded $C^1$ generalized eigenpair $(Y, \lambda)$ on `Fin 3 → ℂ` for the linearized problem
$\dot{Y}(\xi) = L(\xi)_{\mathbb{C}} Y(\xi) + \lambda \mathcal{B}(\xi)_{\mathbb{C}} Y(\xi)$. -/
def IsBoundedGenEigenpair
    (L B : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)) : Prop :=
  ContDiff ℝ 1 Y ∧ Y ≠ 0 ∧ Bornology.IsBounded (Set.range Y) ∧
    ∀ ξ : ℝ, HasDerivAt Y
      (fun i ↦ complexifyThree (L ξ) (Y ξ) i + lam * complexifyThree (B ξ) (Y ξ) i) ξ

/-- Definitional equality for `Dynamics.IsBoundedGenEigenpair`. -/
lemma isBoundedGenEigenpair_def
    (L B : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)) :
    IsBoundedGenEigenpair L B lam Y =
      (ContDiff ℝ 1 Y ∧ Y ≠ 0 ∧ Bornology.IsBounded (Set.range Y) ∧
        ∀ ξ : ℝ, HasDerivAt Y
          (fun i ↦ complexifyThree (L ξ) (Y ξ) i + lam * complexifyThree (B ξ) (Y ξ) i) ξ) := rfl

/-- Characterization of `Dynamics.IsBoundedGenEigenpair`. -/
@[simp, grind =]
theorem isBoundedGenEigenpair_iff
    {L B : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {lam : ℂ} {Y : ℝ → (Fin 3 → ℂ)} :
    IsBoundedGenEigenpair L B lam Y ↔
      ContDiff ℝ 1 Y ∧ Y ≠ 0 ∧ Bornology.IsBounded (Set.range Y) ∧
        ∀ ξ : ℝ, HasDerivAt Y
          (fun i ↦ complexifyThree (L ξ) (Y ξ) i + lam * complexifyThree (B ξ) (Y ξ) i) ξ :=
  Iff.rfl

/-- **Universal Translational Zero-Eigenmode Theorem**: for any $C^2$ vector field $v$ on an open
domain $\Omega \subseteq \mathbb{R}^3$, any heteroclinic connection $\gamma$ of $v$ on $\Omega$,
and any operator family $\mathcal{B}$, the complexified velocity
$\iota_{\mathbb{C}} \circ \dot{\gamma}$ is a bounded $C^1$ generalized eigenmode at $\lambda = 0$
along $\xi \mapsto \mathrm{d}v_{\gamma(\xi)}$. -/
theorem IsHeteroclinicConnectionOn.isBoundedGenEigenpair_zero_deriv
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {xMinus xPlus : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsHeteroclinicConnectionOn v Ω xMinus xPlus γ) (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 2 v Ω)
    (B : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsBoundedGenEigenpair (fun ξ ↦ fderiv ℝ v (γ ξ)) B 0
      (realToComplexThree ∘ deriv γ) := by
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le one_le_two
  have hγ_cd1 : ContDiff ℝ 1 γ := hγ.isODEIntegralCurveOn.contDiff_one hv.continuousOn
  have hderiv_eq : deriv γ = v ∘ γ := funext hγ.isODEIntegralCurveOn.deriv_eq
  have hdγ_cd1 : ContDiff ℝ 1 (deriv γ) := by
    rw [hderiv_eq]
    exact hv1.comp_contDiff hγ_cd1 hγ.isODEIntegralCurveOn.1
  have hY_cd1 : ContDiff ℝ 1 (realToComplexThree ∘ deriv γ) :=
    realToComplexThreeCLM.contDiff.comp hdγ_cd1
  have hY_ne : realToComplexThree ∘ deriv γ ≠ 0 := by
    intro h0
    apply hγ.deriv_ne_zero
    ext ξ i
    have hξ : realToComplexThree (deriv γ ξ) = 0 := congr_fun h0 ξ
    simp [realToComplexThree_eq_zero_iff.mp hξ]
  have hY_bdd : Bornology.IsBounded (Set.range (realToComplexThree ∘ deriv γ)) := by
    rw [Set.range_comp]
    exact realToComplexThreeCLM.lipschitzWith.isBounded_image
      (hγ.isBounded_range_deriv hv.continuousOn)
  have hvar := hγ.isODEIntegralCurveOn.isVariationalSol_deriv hΩ hv1
  refine ⟨hY_cd1, hY_ne, hY_bdd, fun ξ ↦ ?_⟩
  have hd : HasDerivAt (realToComplexThreeCLM ∘ deriv γ)
      (realToComplexThreeCLM (fderiv ℝ v (γ ξ) (deriv γ ξ))) ξ :=
    realToComplexThreeCLM.hasFDerivAt.comp_hasDerivAt ξ (hvar ξ)
  simpa only [Function.comp_def, realToComplexThreeCLM_apply,
    complexifyThree_realToComplexThree, zero_mul, add_zero] using hd

end ComplexifiedThreeDim

/-! ### Orthogonal Poincaré sections, $N$-fronts/$N$-backs, and Sandstede return exponents -/

section SectionsAndExponents

section OrthoSectionAndMultiPulses

/-- Orthogonal affine hyperplane Poincaré section $\Sigma^{\perp}(p, n) = \{x \in E \mid \langle n,
x - p \rangle = 0\}$ through $p \in E$ normal to $n \in E$. -/
def orthoSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : E) : Set E :=
  {x : E | ⟪n, x - p⟫ = 0}

/-- Definitional equality for `Dynamics.orthoSection`. -/
lemma orthoSection_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p n : E) :
    orthoSection p n = {x : E | ⟪n, x - p⟫ = 0} := rfl

/-- Membership characterization for `Dynamics.orthoSection`. -/
@[simp, grind =]
theorem mem_orthoSection_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p n x : E} : x ∈ orthoSection p n ↔ ⟪n, x - p⟫ = 0 := Iff.rfl

/-- Every orthogonal Poincaré section contains its basepoint $p$. -/
theorem self_mem_orthoSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : E) : p ∈ orthoSection p n := by
  simp [orthoSection]

/-- Realization of `orthoSection p n` as `Dynamics.poincareSection` for $\ell = \langle n, \cdot
\rangle$ and level $c = \langle n, p \rangle$. -/
theorem orthoSection_eq_poincareSection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p n : E) :
    orthoSection p n = poincareSection (innerSL ℝ n).toLinearMap ⟪n, p⟫ := by
  ext x
  simp [inner_sub_right, sub_eq_zero]

/-- Every orthogonal Poincaré section is convex and closed in $E$. -/
theorem isClosed_orthoSection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n : E) : IsClosed (orthoSection p n) := by
  rw [orthoSection_eq_poincareSection]
  exact isClosed_poincareSection (innerSL ℝ n) ⟪n, p⟫

/-- Predicate that $\gamma \colon \mathbb{R} \to E$ is an $N$-front of $v$ on $\Omega$ between
$x_1$ and $x_2$ relative to $(\Sigma_f, \Sigma_b)$ with crossing times
$t_{\mathrm{cross}} \colon \mathrm{Fin}(2N + 1) \to \mathbb{R}$: $\gamma$ is a heteroclinic
connection from $x_1$ to $x_2$, $t_{\mathrm{cross}}$ is strictly increasing, $\gamma(\xi) \in
\Sigma_f$ iff $\xi = t_{\mathrm{cross}}(j)$ for some even $j$, and $\gamma(\xi) \in \Sigma_b$ iff
$\xi = t_{\mathrm{cross}}(j)$ for some odd $j$. -/
def IsNFrontBetween {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) (x₁ x₂ : E) (Secf Secb : Set E) (N : ℕ)
    (γ : ℝ → E) (tCross : Fin (2 * N + 1) → ℝ) : Prop :=
  IsHeteroclinicConnectionOn v Ω x₁ x₂ γ ∧ StrictMono tCross ∧
    (∀ ξ : ℝ, γ ξ ∈ Secf ↔ ∃ j : Fin (2 * N + 1), Even (j : ℕ) ∧ ξ = tCross j) ∧
    (∀ ξ : ℝ, γ ξ ∈ Secb ↔ ∃ j : Fin (2 * N + 1), Odd (j : ℕ) ∧ ξ = tCross j)

/-- Definitional equality for `Dynamics.IsNFrontBetween`. -/
lemma isNFrontBetween_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) (x₁ x₂ : E) (Secf Secb : Set E) (N : ℕ)
    (γ : ℝ → E) (tCross : Fin (2 * N + 1) → ℝ) :
    IsNFrontBetween v Ω x₁ x₂ Secf Secb N γ tCross =
      (IsHeteroclinicConnectionOn v Ω x₁ x₂ γ ∧ StrictMono tCross ∧
        (∀ ξ : ℝ, γ ξ ∈ Secf ↔ ∃ j : Fin (2 * N + 1), Even (j : ℕ) ∧ ξ = tCross j) ∧
        (∀ ξ : ℝ, γ ξ ∈ Secb ↔ ∃ j : Fin (2 * N + 1), Odd (j : ℕ) ∧ ξ = tCross j)) := rfl

/-- Characterization of `Dynamics.IsNFrontBetween`. -/
@[simp, grind =]
theorem isNFrontBetween_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₁ x₂ : E} {Secf Secb : Set E} {N : ℕ}
    {γ : ℝ → E} {tCross : Fin (2 * N + 1) → ℝ} :
    IsNFrontBetween v Ω x₁ x₂ Secf Secb N γ tCross ↔
      IsHeteroclinicConnectionOn v Ω x₁ x₂ γ ∧ StrictMono tCross ∧
        (∀ ξ : ℝ, γ ξ ∈ Secf ↔ ∃ j : Fin (2 * N + 1), Even (j : ℕ) ∧ ξ = tCross j) ∧
        (∀ ξ : ℝ, γ ξ ∈ Secb ↔ ∃ j : Fin (2 * N + 1), Odd (j : ℕ) ∧ ξ = tCross j) := Iff.rfl

/-- Predicate that $\gamma \colon \mathbb{R} \to E$ is an $N$-back of $v$ on $\Omega$ between $x_1$
and $x_2$ relative to $(\Sigma_f, \Sigma_b)$ with crossing times $t_{\mathrm{cross}}$: defined
symmetrically as `IsNFrontBetween v Ω x₂ x₁ Secb Secf N γ tCross` (connecting $x_2$ to $x_1$ with
$N + 1$ crossings of $\Sigma_b$ at even indices and $N$ crossings of $\Sigma_f$ at odd indices). -/
def IsNBackBetween {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) (x₁ x₂ : E) (Secf Secb : Set E) (N : ℕ)
    (γ : ℝ → E) (tCross : Fin (2 * N + 1) → ℝ) : Prop :=
  IsNFrontBetween v Ω x₂ x₁ Secb Secf N γ tCross

/-- Definitional equality for `Dynamics.IsNBackBetween`. -/
lemma isNBackBetween_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) (x₁ x₂ : E) (Secf Secb : Set E) (N : ℕ)
    (γ : ℝ → E) (tCross : Fin (2 * N + 1) → ℝ) :
    IsNBackBetween v Ω x₁ x₂ Secf Secb N γ tCross =
      IsNFrontBetween v Ω x₂ x₁ Secb Secf N γ tCross := rfl

/-- Characterization of `Dynamics.IsNBackBetween`. -/
@[simp, grind =]
theorem isNBackBetween_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₁ x₂ : E} {Secf Secb : Set E} {N : ℕ}
    {γ : ℝ → E} {tCross : Fin (2 * N + 1) → ℝ} :
    IsNBackBetween v Ω x₁ x₂ Secf Secb N γ tCross ↔
      IsNFrontBetween v Ω x₂ x₁ Secb Secf N γ tCross := Iff.rfl

/-- An $N$-front crosses the union $\Sigma_f \cup \Sigma_b$ exclusively at the $2N + 1$ times
$t_{\mathrm{cross}}(j)$ ($j \in \mathrm{Fin}(2N + 1)$). -/
theorem IsNFrontBetween.mem_union_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₁ x₂ : E} {Secf Secb : Set E} {N : ℕ}
    {γ : ℝ → E} {tCross : Fin (2 * N + 1) → ℝ}
    (h : IsNFrontBetween v Ω x₁ x₂ Secf Secb N γ tCross) (ξ : ℝ) :
    γ ξ ∈ Secf ∪ Secb ↔ ∃ j : Fin (2 * N + 1), ξ = tCross j := by
  rw [Set.mem_union, h.2.2.1 ξ, h.2.2.2 ξ]
  constructor
  · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    rcases Nat.even_or_odd (j : ℕ) with he | ho
    · exact Or.inl ⟨j, he, rfl⟩
    · exact Or.inr ⟨j, ho, rfl⟩

/-- An $N$-front crosses the opposite section $\Sigma_b$ at the $N$ odd indices $2k + 1$
($k \in \mathrm{Fin}\,N$). -/
theorem IsNFrontBetween.mem_opposite_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {x₁ x₂ : E} {Secf Secb : Set E} {N : ℕ}
    {γ : ℝ → E} {tCross : Fin (2 * N + 1) → ℝ}
    (h : IsNFrontBetween v Ω x₁ x₂ Secf Secb N γ tCross) (ξ : ℝ) :
    γ ξ ∈ Secb ↔ ∃ k : Fin N, ξ = tCross ⟨2 * (k : ℕ) + 1, by omega⟩ := by
  rw [h.2.2.2 ξ]
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨k, by omega⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨2 * (k : ℕ) + 1, by omega⟩, ⟨k, rfl⟩, rfl⟩

/-- The $j$-th inter-crossing flight time $\Delta t_j = t_{\mathrm{cross}}(j + 1) -
t_{\mathrm{cross}}(j)$ ($0 \le j < m$) of a crossing tuple $t_{\mathrm{cross}} \colon
\mathrm{Fin}(m + 1) \to \mathbb{R}$. -/
def interCrossingTime {m : ℕ} (tCross : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  tCross j.succ - tCross j.castSucc

/-- Definitional equality for `Dynamics.interCrossingTime`. -/
lemma interCrossingTime_def {m : ℕ} (tCross : Fin (m + 1) → ℝ) :
    interCrossingTime tCross = fun j : Fin m ↦ tCross j.succ - tCross j.castSucc := rfl

/-- Evaluation of `Dynamics.interCrossingTime`. -/
@[simp, grind =]
theorem interCrossingTime_apply {m : ℕ} (tCross : Fin (m + 1) → ℝ) (j : Fin m) :
    interCrossingTime tCross j = tCross j.succ - tCross j.castSucc := rfl

/-- Strict positivity of every inter-crossing flight time for a strictly increasing crossing
sequence. -/
theorem interCrossingTime_pos {m : ℕ} {tCross : Fin (m + 1) → ℝ} (hmono : StrictMono tCross)
    (j : Fin m) : 0 < interCrossingTime tCross j :=
  sub_pos.mpr (hmono j.castSucc_lt_succ)

end OrthoSectionAndMultiPulses

section SandstedeExponents

/-- Sandstede's return-time exponent sequence $\eta(\beta_1, \beta_2, N, k)$ defined by
$\eta_k = 0$ for $N \le k$ and $\eta_k = \beta_1 \eta_{k + 1} + (\beta_1 \beta_2 - 1)$ for
$k < N$. -/
def sandstedeEta (β₁ β₂ : ℝ) (N k : ℕ) : ℝ :=
  if N ≤ k then 0 else β₁ * sandstedeEta β₁ β₂ N (k + 1) + (β₁ * β₂ - 1)
termination_by N - k
decreasing_by omega

/-- Vanishing of `sandstedeEta` for $N \le k$. -/
@[simp, grind =]
theorem sandstedeEta_of_ge (β₁ β₂ : ℝ) {N k : ℕ} (h : N ≤ k) :
    sandstedeEta β₁ β₂ N k = 0 := by
  rw [sandstedeEta]; simp [h]

/-- Terminal condition $\eta_N = 0$. -/
@[grind =]
theorem sandstedeEta_self (β₁ β₂ : ℝ) (N : ℕ) :
    sandstedeEta β₁ β₂ N N = 0 :=
  sandstedeEta_of_ge β₁ β₂ le_rfl

/-- Backward recurrence $\eta_k = \beta_1 \eta_{k + 1} + (\beta_1 \beta_2 - 1)$ for $k < N$. -/
theorem sandstedeEta_of_lt (β₁ β₂ : ℝ) {N k : ℕ} (h : k < N) :
    sandstedeEta β₁ β₂ N k = β₁ * sandstedeEta β₁ β₂ N (k + 1) + (β₁ * β₂ - 1) := by
  rw [sandstedeEta]; simp [not_le.mpr h]

/-- Penultimate value $\eta_{N - 1} = \beta_1 \beta_2 - 1$ when $1 \le N$. -/
theorem sandstedeEta_pred (β₁ β₂ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    sandstedeEta β₁ β₂ N (N - 1) = β₁ * β₂ - 1 := by
  rw [sandstedeEta_of_lt β₁ β₂ (by omega), show N - 1 + 1 = N by omega, sandstedeEta_self,
    mul_zero, zero_add]

/-- Forward-index recurrence $\eta(N + 1, k + 1) = \eta(N, k)$. -/
theorem sandstedeEta_succ_rec (β₁ β₂ : ℝ) (N k : ℕ) :
    sandstedeEta β₁ β₂ (N + 1) (k + 1) = sandstedeEta β₁ β₂ N k := by
  by_cases h : N ≤ k
  · rw [sandstedeEta_of_ge β₁ β₂ (Nat.add_le_add_right h 1), sandstedeEta_of_ge β₁ β₂ h]
  · have hlt : k < N := not_le.mp h
    rw [sandstedeEta_of_lt β₁ β₂ (Nat.add_lt_add_right hlt 1), sandstedeEta_of_lt β₁ β₂ hlt,
      sandstedeEta_succ_rec β₁ β₂ N (k + 1)]
termination_by N - k
decreasing_by omega

/-- **Positivity of Sandstede Return Exponents**: if $0 \le \beta_1$ and $1 < \beta_1 \beta_2$,
then $\eta(\beta_1, \beta_2, N, k) > 0$ for every $k < N$. -/
theorem sandstedeEta_pos {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hmul : 1 < β₁ * β₂) {N k : ℕ}
    (hk : k < N) : 0 < sandstedeEta β₁ β₂ N k := by
  rw [sandstedeEta_of_lt β₁ β₂ hk]
  rcases eq_or_lt_of_le (show k + 1 ≤ N by omega) with heq | hlt
  · rw [heq, sandstedeEta_self, mul_zero, zero_add]
    linarith
  · have ih : 0 < sandstedeEta β₁ β₂ N (k + 1) := sandstedeEta_pos hβ₁ hmul hlt
    have h1 : 0 ≤ β₁ * sandstedeEta β₁ β₂ N (k + 1) := mul_nonneg hβ₁ ih.le
    linarith
termination_by N - k
decreasing_by omega

/-- Nonnegativity of `sandstedeEta` for all $k \in \mathbb{N}$ when $0 \le \beta_1$ and
$1 \le \beta_1 \beta_2$. -/
theorem sandstedeEta_nonneg {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hmul : 1 ≤ β₁ * β₂) (N k : ℕ) :
    0 ≤ sandstedeEta β₁ β₂ N k := by
  by_cases h : N ≤ k
  · simp [h]
  · rw [sandstedeEta_of_lt β₁ β₂ (not_le.mp h)]
    have ih := sandstedeEta_nonneg hβ₁ hmul N (k + 1)
    nlinarith
termination_by N - k
decreasing_by omega

/-- **Strict Monotonicity (Decrease) of Sandstede Return Exponents**: when $1 < \beta_1$ and
$1 < \beta_2$, $k \mapsto \eta(\beta_1, \beta_2, N, k)$ is strictly decreasing on
$\{0, 1, \dots, N\}$. -/
theorem strictAntiOn_sandstedeEta {β₁ β₂ : ℝ} (hβ₁ : 1 < β₁) (hβ₂ : 1 < β₂) (N : ℕ) :
    StrictAntiOn (sandstedeEta β₁ β₂ N) (Set.Iic N) := by
  have hmul : 1 < β₁ * β₂ := by nlinarith
  have hstep : ∀ k < N, sandstedeEta β₁ β₂ N (k + 1) < sandstedeEta β₁ β₂ N k := by
    intro k hk
    have hnonneg : 0 ≤ sandstedeEta β₁ β₂ N (k + 1) :=
      sandstedeEta_nonneg (by linarith) hmul.le N (k + 1)
    rw [sandstedeEta_of_lt β₁ β₂ hk]
    nlinarith
  intro i hi j hj hij
  have hij_le : i ≤ j := hij.le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij_le
  have hd : 0 < d := by omega
  clear hij hij_le
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simpa using hstep i (by simp only [mem_Iic] at hj; omega)
    · have hj' : i + (m + 1) ∈ Set.Iic N := by
        simp only [mem_Iic] at hj ⊢; omega
      have h1 := ih hj' (Nat.succ_pos m)
      have h2 := hstep (i + (m + 1)) (by simp only [mem_Iic] at hj; omega)
      exact lt_trans h2 h1

/-- **Sharpness of $\beta_1 \beta_2 > 1$ (Non-Positivity)**: when $0 \le \beta_1$ and
$\beta_1 \beta_2 \le 1$, every Sandstede exponent satisfies $\eta(\beta_1, \beta_2, N, k) \le 0$. -/
theorem sandstedeEta_nonpos_of_mul_le_one {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hmul : β₁ * β₂ ≤ 1)
    (N k : ℕ) : sandstedeEta β₁ β₂ N k ≤ 0 := by
  by_cases h : N ≤ k
  · simp [h]
  · rw [sandstedeEta_of_lt β₁ β₂ (not_le.mp h)]
    have ih := sandstedeEta_nonpos_of_mul_le_one hβ₁ hmul N (k + 1)
    nlinarith
termination_by N - k
decreasing_by omega

/-- **Sharpness of $\beta_1 \beta_2 > 1$ (Strict Negativity)**: when $0 \le \beta_1$ and
$\beta_1 \beta_2 < 1$, $\eta(\beta_1, \beta_2, N, k) < 0$ for every $k < N$. -/
theorem sandstedeEta_neg_of_mul_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hmul : β₁ * β₂ < 1)
    {N k : ℕ} (hk : k < N) : sandstedeEta β₁ β₂ N k < 0 := by
  rw [sandstedeEta_of_lt β₁ β₂ hk]
  have ih := sandstedeEta_nonpos_of_mul_le_one hβ₁ hmul.le N (k + 1)
  nlinarith

/-- **Sharpness of $\beta_1 \beta_2 > 1$ (Reversed Monotonicity)**: when $0 < \beta_1$ and
$\beta_1 \beta_2 < 1$, $k \mapsto \eta(\beta_1, \beta_2, N, k)$ is strictly *increasing* on
$\{0, 1, \dots, N\}$. -/
theorem strictMonoOn_sandstedeEta_of_mul_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hmul : β₁ * β₂ < 1) (N : ℕ) :
    StrictMonoOn (sandstedeEta β₁ β₂ N) (Set.Iic N) := by
  have hstep : ∀ k < N, sandstedeEta β₁ β₂ N k < sandstedeEta β₁ β₂ N (k + 1) := by
    intro k hk
    obtain ⟨m, hm⟩ : ∃ m, N - 1 - k = m := ⟨N - 1 - k, rfl⟩
    induction m generalizing k with
    | zero =>
      have hkN : k = N - 1 := by omega
      subst hkN
      rw [sandstedeEta_pred β₁ β₂ (by omega), show N - 1 + 1 = N by omega, sandstedeEta_self]
      linarith
    | succ m ih =>
      have hk1 : k + 1 < N := by omega
      have hnext : sandstedeEta β₁ β₂ N (k + 1) < sandstedeEta β₁ β₂ N (k + 1 + 1) :=
        ih (k + 1) hk1 (by omega)
      have hmul_lt : β₁ * sandstedeEta β₁ β₂ N (k + 1) <
          β₁ * sandstedeEta β₁ β₂ N (k + 1 + 1) := mul_lt_mul_of_pos_left hnext hβ₁
      have heq1 := sandstedeEta_of_lt β₁ β₂ hk
      have heq2 := sandstedeEta_of_lt β₁ β₂ hk1
      linarith
  intro i hi j hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hd : 0 < d := by omega
  clear hij
  induction d with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simpa using hstep i (by simp only [mem_Iic] at hj; omega)
    · have hj' : i + (m + 1) ∈ Set.Iic N := by
        simp only [mem_Iic] at hj ⊢; omega
      exact lt_trans (ih hj' (Nat.succ_pos m))
        (hstep (i + (m + 1)) (by simp only [mem_Iic] at hj; omega))

/-- Sandstede's asymptotic odd-to-even return-time ratio
$\sigma_{2k+1} = (-\lambda_2^2 / \lambda_3^1) (\eta(-\lambda_3^1 / \lambda_2^1,
-\lambda_3^2 / \lambda_2^2, N, k) + 1)$. -/
noncomputable def sandstedeReturnRatio (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ) (N k : ℕ) : ℝ :=
  (-lam2₂ / lam3₁) * (sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k + 1)

/-- Definitional equality for `Dynamics.sandstedeReturnRatio`. -/
lemma sandstedeReturnRatio_def (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ) (N : ℕ) :
    sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N = fun k ↦
      (-lam2₂ / lam3₁) * (sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k + 1) := rfl

/-- Evaluation of `Dynamics.sandstedeReturnRatio`. -/
@[simp, grind =]
theorem sandstedeReturnRatio_apply (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ) (N k : ℕ) :
    sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k =
      (-lam2₂ / lam3₁) * (sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k + 1) := rfl

private lemma shilnikov_beta_gt_one {lam2 lam3 : ℝ} (h2 : lam2 < 0) (hdom : -lam2 < lam3) :
    1 < -lam3 / lam2 := by
  have hpos : 0 < -lam2 := neg_pos.mpr h2
  have hdiv : -lam3 / lam2 = lam3 / (-lam2) := by ring
  rw [hdiv, one_lt_div hpos]
  exact hdom

/-- Lower bound $\sigma_{2k+1} > -\lambda_2^2 / \lambda_3^1$ for $k < N$ under Shilnikov
eigenvalue dominance. -/
theorem sandstedeReturnRatio_gt {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ}
    (h2₁ : lam2₁ < 0) (hdom₁ : -lam2₁ < lam3₁)
    (h2₂ : lam2₂ < 0) (hdom₂ : -lam2₂ < lam3₂)
    {N k : ℕ} (hk : k < N) :
    -lam2₂ / lam3₁ < sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k := by
  have h3₁ : 0 < lam3₁ := by linarith
  have hpref : 0 < -lam2₂ / lam3₁ := div_pos (neg_pos.mpr h2₂) h3₁
  have hb₁ : 1 < -lam3₁ / lam2₁ := shilnikov_beta_gt_one h2₁ hdom₁
  have hb₂ : 1 < -lam3₂ / lam2₂ := shilnikov_beta_gt_one h2₂ hdom₂
  have hprod : 1 < (-lam3₁ / lam2₁) * (-lam3₂ / lam2₂) :=
    lt_trans hb₁ (lt_mul_of_one_lt_right (lt_trans zero_lt_one hb₁) hb₂)
  have heta : 0 < sandstedeEta (-lam3₁ / lam2₁) (-lam3₂ / lam2₂) N k :=
    sandstedeEta_pos (le_trans zero_le_one hb₁.le) hprod hk
  rw [sandstedeReturnRatio_apply]
  exact lt_mul_of_one_lt_right hpref (by linarith)

/-- Strict positivity of `sandstedeReturnRatio` for $k < N$ under Shilnikov dominance. -/
theorem sandstedeReturnRatio_pos {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ}
    (h2₁ : lam2₁ < 0) (hdom₁ : -lam2₁ < lam3₁)
    (h2₂ : lam2₂ < 0) (hdom₂ : -lam2₂ < lam3₂)
    {N k : ℕ} (hk : k < N) :
    0 < sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N k := by
  have h3₁ : 0 < lam3₁ := by linarith
  have hpref : 0 < -lam2₂ / lam3₁ := div_pos (neg_pos.mpr h2₂) h3₁
  exact lt_trans hpref (sandstedeReturnRatio_gt h2₁ hdom₁ h2₂ hdom₂ hk)

/-- **Strict Decrease of Odd-to-Even Return-Time Ratios**: under Shilnikov eigenvalue dominance,
$k \mapsto \sigma_{2k+1}$ is strictly decreasing on $\{0, 1, \dots, N - 1\}$. -/
theorem strictAntiOn_sandstedeReturnRatio {lam2₁ lam3₁ lam2₂ lam3₂ : ℝ}
    (h2₁ : lam2₁ < 0) (hdom₁ : -lam2₁ < lam3₁)
    (h2₂ : lam2₂ < 0) (hdom₂ : -lam2₂ < lam3₂) (N : ℕ) :
    StrictAntiOn (sandstedeReturnRatio lam2₁ lam3₁ lam2₂ lam3₂ N) (Set.Iio N) := by
  have h3₁ : 0 < lam3₁ := by linarith
  have hpref : 0 < -lam2₂ / lam3₁ := div_pos (neg_pos.mpr h2₂) h3₁
  have hanti := strictAntiOn_sandstedeEta (shilnikov_beta_gt_one h2₁ hdom₁)
    (shilnikov_beta_gt_one h2₂ hdom₂) N
  intro i hi j hj hij
  have hi' : i ∈ Set.Iic N := mem_Iic.mpr (le_of_lt (mem_Iio.mp hi))
  have hj' : j ∈ Set.Iic N := mem_Iic.mpr (le_of_lt (mem_Iio.mp hj))
  have hlt := hanti hi' hj' hij
  simp only [sandstedeReturnRatio_apply]
  exact mul_lt_mul_of_pos_left (add_lt_add_left hlt 1) hpref

end SandstedeExponents

end SectionsAndExponents

/-! ### Sandstede's twisted heteroclinic loop hypotheses and index-swap symmetry -/

section SandstedeTwistedLoop

/-- First-parameter Melnikov integrand
$\xi \mapsto \langle \psi(\xi), \partial_{\omega_1}\mathcal{F}(\gamma(\xi), \omega^*) \rangle$
for a two-parameter vector field $\mathcal{F} \colon E \times (\mathbb{R} \times \mathbb{R}) \to
E$. -/
noncomputable def paramMelnikovIntegrand₁
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) (ξ : ℝ) : ℝ :=
  ⟪ψ ξ, deriv (fun s : ℝ ↦ F (γ ξ, (s, ωStar.2))) ωStar.1⟫

/-- Second-parameter Melnikov integrand
$\xi \mapsto \langle \psi(\xi), \partial_{\omega_2}\mathcal{F}(\gamma(\xi), \omega^*) \rangle$
for a two-parameter vector field $\mathcal{F} \colon E \times (\mathbb{R} \times \mathbb{R}) \to
E$. -/
noncomputable def paramMelnikovIntegrand₂
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) (ξ : ℝ) : ℝ :=
  ⟪ψ ξ, deriv (fun s : ℝ ↦ F (γ ξ, (ωStar.1, s))) ωStar.2⟫

/-- Two-dimensional parameter Melnikov vector
$\mathcal{M} = (\int_{\mathbb{R}} \langle \psi(\xi), \partial_{\omega_1}\mathcal{F}(\gamma(\xi),
\omega^*) \rangle \, \mathrm{d}\xi, \int_{\mathbb{R}} \langle \psi(\xi),
\partial_{\omega_2}\mathcal{F}(\gamma(\xi), \omega^*) \rangle \, \mathrm{d}\xi) \in \mathbb{R}
\times \mathbb{R}$. -/
noncomputable def paramMelnikovVec
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) : ℝ × ℝ :=
  (∫ ξ : ℝ, paramMelnikovIntegrand₁ F ωStar γ ψ ξ,
   ∫ ξ : ℝ, paramMelnikovIntegrand₂ F ωStar γ ψ ξ)

/-- Definitional equality for `Dynamics.paramMelnikovVec`. -/
lemma paramMelnikovVec_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) :
    paramMelnikovVec F ωStar γ ψ =
      (∫ ξ : ℝ, paramMelnikovIntegrand₁ F ωStar γ ψ ξ,
       ∫ ξ : ℝ, paramMelnikovIntegrand₂ F ωStar γ ψ ξ) := rfl

@[simp]
theorem paramMelnikovVec_fst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) :
    (paramMelnikovVec F ωStar γ ψ).1 = ∫ ξ : ℝ, paramMelnikovIntegrand₁ F ωStar γ ψ ξ := rfl

@[simp]
theorem paramMelnikovVec_snd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E × (ℝ × ℝ) → E) (ωStar : ℝ × ℝ) (γ ψ : ℝ → E) :
    (paramMelnikovVec F ωStar γ ψ).2 = ∫ ξ : ℝ, paramMelnikovIntegrand₂ F ωStar γ ψ ξ := rfl

/-- Determinant $u_1 v_2 - u_2 v_1$ of two planar vectors $u, v \in \mathbb{R} \times
\mathbb{R}$. -/
def twoByTwoDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Definitional equality for `Dynamics.twoByTwoDet`. -/
lemma twoByTwoDet_def (u v : ℝ × ℝ) : twoByTwoDet u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- Evaluation of `Dynamics.twoByTwoDet`. -/
@[simp, grind =]
theorem twoByTwoDet_apply (u v : ℝ × ℝ) : twoByTwoDet u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- Antisymmetry $\det(v, u) = -\det(u, v)$ of the planar $2 \times 2$ determinant. -/
theorem twoByTwoDet_swap (u v : ℝ × ℝ) : twoByTwoDet v u = -twoByTwoDet u v := by
  simp only [twoByTwoDet_apply]; ring

/-- Nonvanishing of `twoByTwoDet` is symmetric in its two planar arguments. -/
theorem twoByTwoDet_ne_zero_comm {u v : ℝ × ℝ} :
    twoByTwoDet u v ≠ 0 ↔ twoByTwoDet v u ≠ 0 := by
  rw [twoByTwoDet_swap, neg_ne_zero]

/-- Linearization $x \mapsto \mathrm{d}_x\mathcal{F}(\cdot, \omega^*)_x$ of a two-parameter vector
field at fixed parameter $\omega^*$. -/
noncomputable abbrev sandstedeLinOp
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (ωStar : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun y ↦ F (y, ωStar)) x

/-- Shilnikov real-spectrum condition $\lambda_1 < \lambda_2 < 0 < \lambda_3$ with
$-\lambda_2 < \lambda_3$ and $\lambda_1, \lambda_2, \lambda_3 \in \sigma_{\mathbb{C}}(L)$. -/
def IsShilnikovSpectrumAt
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (lam1 lam2 lam3 : ℝ) : Prop :=
  lam1 < lam2 ∧ lam2 < 0 ∧ 0 < lam3 ∧ -lam2 < lam3 ∧
    (lam1 : ℂ) ∈ complexifiedSpectrum L ∧
    (lam2 : ℂ) ∈ complexifiedSpectrum L ∧
    (lam3 : ℂ) ∈ complexifiedSpectrum L

/-- Strong inclination and positive twist asymptotic conditions `(H5)` of a Sandstede twisted
heteroclinic loop. -/
def IsSandstedeTwistAsymptotics
    (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)) : Prop :=
  Tendsto (fun ξ ↦ Real.exp (-lam3₁ * ξ) • deriv γf ξ) atBot (𝓝 vfMinus) ∧
    Tendsto (fun ξ ↦ Real.exp (-lam2₁ * ξ) • deriv γb ξ) atTop (𝓝 vbPlus) ∧
    Tendsto (fun ξ ↦ Real.exp (-lam3₂ * ξ) • deriv γb ξ) atBot (𝓝 vbMinus) ∧
    Tendsto (fun ξ ↦ Real.exp (-lam2₂ * ξ) • deriv γf ξ) atTop (𝓝 vfPlus) ∧
    Tendsto (fun ξ ↦ Real.exp (lam3₂ * ξ) • ψf ξ) atTop (𝓝 wfPlus) ∧
    Tendsto (fun ξ ↦ Real.exp (lam2₂ * ξ) • ψb ξ) atBot (𝓝 wbMinus) ∧
    Tendsto (fun ξ ↦ Real.exp (lam3₁ * ξ) • ψb ξ) atTop (𝓝 wbPlus) ∧
    Tendsto (fun ξ ↦ Real.exp (lam2₁ * ξ) • ψf ξ) atBot (𝓝 wfMinus) ∧
    0 < ⟪wfPlus, vbMinus⟫ ∧ 0 < ⟪wfMinus, vbPlus⟫ ∧
    0 < ⟪wbPlus, vfMinus⟫ ∧ 0 < ⟪wbMinus, vfPlus⟫

/-- Two-parameter Melnikov integrability and transversality condition `(H6)` of a Sandstede
twisted heteroclinic loop. -/
def IsSandstedeMelnikovTransverse
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (ωStar : ℝ × ℝ) (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Integrable (paramMelnikovIntegrand₁ F ωStar γf ψf) ∧
    Integrable (paramMelnikovIntegrand₂ F ωStar γf ψf) ∧
    Integrable (paramMelnikovIntegrand₁ F ωStar γb ψb) ∧
    Integrable (paramMelnikovIntegrand₂ F ωStar γb ψb) ∧
    twoByTwoDet (paramMelnikovVec F ωStar γf ψf) (paramMelnikovVec F ωStar γb ψb) ≠ 0

/-- **Sandstede's Twisted Heteroclinic Loop Hypotheses (H0)–(H6)** on `EuclideanSpace ℝ (Fin 3)`
for a two-parameter family $\mathcal{F} \colon \mathbb{R}^3 \times (\mathbb{R} \times \mathbb{R})
\to \mathbb{R}^3$ at $\omega^* \in W$:
* `(H0)` open domains $\Omega \subseteq \mathbb{R}^3$, $W \subseteq \mathbb{R} \times \mathbb{R}$
  with $\omega^* \in W$, $C^4$ smoothness of $\mathcal{F}$ on $\Omega \times W$, and $C^3$
  smoothness of $X_1, X_2$ on $W$;
* `(H1)` distinct equilibria $X_1(\omega), X_2(\omega) \in \Omega$ across $W$;
* `(H2)` Shilnikov real eigenvalues $\lambda_1^\iota < \lambda_2^\iota < 0 < \lambda_3^\iota$ with
  $-\lambda_2^\iota < \lambda_3^\iota$ in `Dynamics.complexifiedSpectrum` at $X_\iota(\omega^*)$;
* `(H3)` disjoint primary heteroclinic connections $\gamma_f$ ($X_1(\omega^*) \to X_2(\omega^*)$)
  and $\gamma_b$ ($X_2(\omega^*) \to X_1(\omega^*)$) in $\Omega$;
* `(H4)` nonzero bounded adjoint variational solutions $\psi_f, \psi_b$;
* `(H5)` rescaled tangent/adjoint asymptotic limits satisfying all four strict twist inequalities
  $\langle w_f^+, v_b^- \rangle > 0$, $\langle w_f^-, v_b^+ \rangle > 0$,
  $\langle w_b^+, v_f^- \rangle > 0$, and $\langle w_b^-, v_f^+ \rangle > 0$;
* `(H6)` integrable, linearly independent two-parameter Melnikov vectors. -/
def IsSandstedeTwistedLoop
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOpen Ω ∧ IsOpen W ∧ ωStar ∈ W ∧
    ContDiffOn ℝ 4 F (Ω ×ˢ W) ∧ ContDiffOn ℝ 3 X₁ W ∧ ContDiffOn ℝ 3 X₂ W ∧
    (∀ ω ∈ W, X₁ ω ∈ Ω ∧ X₂ ω ∈ Ω ∧ X₁ ω ≠ X₂ ω ∧
      F (X₁ ω, ω) = 0 ∧ F (X₂ ω, ω) = 0) ∧
    IsShilnikovSpectrumAt (sandstedeLinOp F ωStar (X₁ ωStar)).toLinearMap lam1₁ lam2₁ lam3₁ ∧
    IsShilnikovSpectrumAt (sandstedeLinOp F ωStar (X₂ ωStar)).toLinearMap lam1₂ lam2₂ lam3₂ ∧
    IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₁ ωStar) (X₂ ωStar) γf ∧
    IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₂ ωStar) (X₁ ωStar) γb ∧
    Disjoint (Set.range γf) (Set.range γb) ∧
    ψf ≠ 0 ∧ Bornology.IsBounded (Set.range ψf) ∧
    IsAdjointVariationalSol (fun ξ ↦ sandstedeLinOp F ωStar (γf ξ)) ψf ∧
    ψb ≠ 0 ∧ Bornology.IsBounded (Set.range ψb) ∧
    IsAdjointVariationalSol (fun ξ ↦ sandstedeLinOp F ωStar (γb ξ)) ψb ∧
    IsSandstedeTwistAsymptotics lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb
      vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus ∧
    IsSandstedeMelnikovTransverse F ωStar γf γb ψf ψb

/-- Explicit expanded characterization of `Dynamics.IsSandstedeTwistedLoop` exposing every
individual hypothesis `(H0)`–`(H6)`. -/
@[simp, grind =]
theorem isSandstedeTwistedLoop_iff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)} :
    IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
        γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus ↔
      IsOpen Ω ∧ IsOpen W ∧ ωStar ∈ W ∧
        ContDiffOn ℝ 4 F (Ω ×ˢ W) ∧ ContDiffOn ℝ 3 X₁ W ∧ ContDiffOn ℝ 3 X₂ W ∧
        (∀ ω ∈ W, X₁ ω ∈ Ω ∧ X₂ ω ∈ Ω ∧ X₁ ω ≠ X₂ ω ∧
          F (X₁ ω, ω) = 0 ∧ F (X₂ ω, ω) = 0) ∧
        (lam1₁ < lam2₁ ∧ lam2₁ < 0 ∧ 0 < lam3₁ ∧ -lam2₁ < lam3₁ ∧
          (lam1₁ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₁ ωStar)).toLinearMap ∧
          (lam2₁ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₁ ωStar)).toLinearMap ∧
          (lam3₁ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₁ ωStar)).toLinearMap) ∧
        (lam1₂ < lam2₂ ∧ lam2₂ < 0 ∧ 0 < lam3₂ ∧ -lam2₂ < lam3₂ ∧
          (lam1₂ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₂ ωStar)).toLinearMap ∧
          (lam2₂ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₂ ωStar)).toLinearMap ∧
          (lam3₂ : ℂ) ∈
            complexifiedSpectrum (fderiv ℝ (fun x ↦ F (x, ωStar)) (X₂ ωStar)).toLinearMap) ∧
        IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₁ ωStar) (X₂ ωStar) γf ∧
        IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₂ ωStar) (X₁ ωStar) γb ∧
        Disjoint (Set.range γf) (Set.range γb) ∧
        ψf ≠ 0 ∧ Bornology.IsBounded (Set.range ψf) ∧
        IsAdjointVariationalSol (fun ξ ↦ fderiv ℝ (fun x ↦ F (x, ωStar)) (γf ξ)) ψf ∧
        ψb ≠ 0 ∧ Bornology.IsBounded (Set.range ψb) ∧
        IsAdjointVariationalSol (fun ξ ↦ fderiv ℝ (fun x ↦ F (x, ωStar)) (γb ξ)) ψb ∧
        (Tendsto (fun ξ ↦ Real.exp (-lam3₁ * ξ) • deriv γf ξ) atBot (𝓝 vfMinus) ∧
          Tendsto (fun ξ ↦ Real.exp (-lam2₁ * ξ) • deriv γb ξ) atTop (𝓝 vbPlus) ∧
          Tendsto (fun ξ ↦ Real.exp (-lam3₂ * ξ) • deriv γb ξ) atBot (𝓝 vbMinus) ∧
          Tendsto (fun ξ ↦ Real.exp (-lam2₂ * ξ) • deriv γf ξ) atTop (𝓝 vfPlus) ∧
          Tendsto (fun ξ ↦ Real.exp (lam3₂ * ξ) • ψf ξ) atTop (𝓝 wfPlus) ∧
          Tendsto (fun ξ ↦ Real.exp (lam2₂ * ξ) • ψb ξ) atBot (𝓝 wbMinus) ∧
          Tendsto (fun ξ ↦ Real.exp (lam3₁ * ξ) • ψb ξ) atTop (𝓝 wbPlus) ∧
          Tendsto (fun ξ ↦ Real.exp (lam2₁ * ξ) • ψf ξ) atBot (𝓝 wfMinus) ∧
          0 < ⟪wfPlus, vbMinus⟫ ∧ 0 < ⟪wfMinus, vbPlus⟫ ∧
          0 < ⟪wbPlus, vfMinus⟫ ∧ 0 < ⟪wbMinus, vfPlus⟫) ∧
        (Integrable (paramMelnikovIntegrand₁ F ωStar γf ψf) ∧
          Integrable (paramMelnikovIntegrand₂ F ωStar γf ψf) ∧
          Integrable (paramMelnikovIntegrand₁ F ωStar γb ψb) ∧
          Integrable (paramMelnikovIntegrand₂ F ωStar γb ψb) ∧
          twoByTwoDet (paramMelnikovVec F ωStar γf ψf) (paramMelnikovVec F ωStar γb ψb) ≠ 0) := by
  simp only [IsSandstedeTwistedLoop, IsShilnikovSpectrumAt, IsSandstedeTwistAsymptotics,
    IsSandstedeMelnikovTransverse, sandstedeLinOp]

/-- Definitional equality for `Dynamics.IsSandstedeTwistedLoop`. -/
lemma isSandstedeTwistedLoop_def
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ)) (ωStar : ℝ × ℝ)
    (F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3))
    (X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ)
    (γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3))
    (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)) :
    IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
        γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus =
      (IsOpen Ω ∧ IsOpen W ∧ ωStar ∈ W ∧
        ContDiffOn ℝ 4 F (Ω ×ˢ W) ∧ ContDiffOn ℝ 3 X₁ W ∧ ContDiffOn ℝ 3 X₂ W ∧
        (∀ ω ∈ W, X₁ ω ∈ Ω ∧ X₂ ω ∈ Ω ∧ X₁ ω ≠ X₂ ω ∧
          F (X₁ ω, ω) = 0 ∧ F (X₂ ω, ω) = 0) ∧
        IsShilnikovSpectrumAt (sandstedeLinOp F ωStar (X₁ ωStar)).toLinearMap lam1₁ lam2₁ lam3₁ ∧
        IsShilnikovSpectrumAt (sandstedeLinOp F ωStar (X₂ ωStar)).toLinearMap lam1₂ lam2₂ lam3₂ ∧
        IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₁ ωStar) (X₂ ωStar) γf ∧
        IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₂ ωStar) (X₁ ωStar) γb ∧
        Disjoint (Set.range γf) (Set.range γb) ∧
        ψf ≠ 0 ∧ Bornology.IsBounded (Set.range ψf) ∧
        IsAdjointVariationalSol (fun ξ ↦ sandstedeLinOp F ωStar (γf ξ)) ψf ∧
        ψb ≠ 0 ∧ Bornology.IsBounded (Set.range ψb) ∧
        IsAdjointVariationalSol (fun ξ ↦ sandstedeLinOp F ωStar (γb ξ)) ψb ∧
        IsSandstedeTwistAsymptotics lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb
          vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus ∧
        IsSandstedeMelnikovTransverse F ωStar γf γb ψf ψb) := rfl

/-- **Equilibrium- and Pulse-Swap Symmetry of Sandstede Twisted Loops**: exchanging
$(X_1, \lambda_\bullet^1, \gamma_f, \psi_f)$ with $(X_2, \lambda_\bullet^2, \gamma_b, \psi_b)$ and
permuting the asymptotic tangent/adjoint vectors accordingly preserves
`Dynamics.IsSandstedeTwistedLoop`. -/
theorem IsSandstedeTwistedLoop.symm
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)}
    (h : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus) :
    IsSandstedeTwistedLoop Ω W ωStar F X₂ X₁ lam1₂ lam2₂ lam3₂ lam1₁ lam2₁ lam3₁
      γb γf ψb ψf vbMinus vfPlus vfMinus vbPlus wbPlus wfMinus wfPlus wbMinus := by
  rcases h with ⟨hΩ, hW, hω, hF, hX₁, hX₂, hEq, hS₁, hS₂, hγf, hγb, hdisj,
    hψf_ne, hψf_bdd, hψf_adj, hψb_ne, hψb_bdd, hψb_adj,
    ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hip1, hip2, hip3, hip4⟩,
    ⟨hintf1, hintf2, hintb1, hintb2, hdet⟩⟩
  refine ⟨hΩ, hW, hω, hF, hX₂, hX₁, ?_, hS₂, hS₁, hγb, hγf, hdisj.symm,
    hψb_ne, hψb_bdd, hψb_adj, hψf_ne, hψf_bdd, hψf_adj,
    ⟨ht3, ht4, ht1, ht2, ht7, ht8, ht5, ht6, hip3, hip4, hip1, hip2⟩,
    ⟨hintb1, hintb2, hintf1, hintf2, twoByTwoDet_ne_zero_comm.mp hdet⟩⟩
  intro ω hωW
  rcases hEq ω hωW with ⟨hx1, hx2, hne, hf1, hf2⟩
  exact ⟨hx2, hx1, hne.symm, hf2, hf1⟩

/-- Along a Sandstede twisted heteroclinic loop, $x \mapsto \mathcal{F}(x, \omega^*)$ is $C^2$ on
$\Omega$, so both $\iota_{\mathbb{C}} \circ \dot{\gamma}_f$ and $\iota_{\mathbb{C}} \circ
\dot{\gamma}_b$ are bounded $C^1$ generalized eigenmodes at $\lambda = 0$ for any operator family
$\mathcal{B}$. -/
theorem IsSandstedeTwistedLoop.isBoundedGenEigenpair_zero_front_and_back
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      EuclideanSpace ℝ (Fin 3)}
    (h : IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂
      γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus)
    (Bf Bb : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsBoundedGenEigenpair (fun ξ ↦ fderiv ℝ (fun x ↦ F (x, ωStar)) (γf ξ)) Bf 0
        (realToComplexThree ∘ deriv γf) ∧
      IsBoundedGenEigenpair (fun ξ ↦ fderiv ℝ (fun x ↦ F (x, ωStar)) (γb ξ)) Bb 0
        (realToComplexThree ∘ deriv γb) := by
  have hF_slice : ContDiffOn ℝ 2 (fun x ↦ F (x, ωStar)) Ω := by
    have hF2 : ContDiffOn ℝ 2 F (Ω ×ˢ W) := h.2.2.2.1.of_le (by norm_num)
    exact hF2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x hx ↦ ⟨hx, h.2.2.1⟩)
  have hγf : IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₁ ωStar) (X₂ ωStar) γf :=
    h.2.2.2.2.2.2.2.2.2.1
  have hγb : IsHeteroclinicConnectionOn (fun x ↦ F (x, ωStar)) Ω (X₂ ωStar) (X₁ ωStar) γb :=
    h.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hγf.isBoundedGenEigenpair_zero_deriv h.1 hF_slice Bf,
    hγb.isBoundedGenEigenpair_zero_deriv h.1 hF_slice Bb⟩

end SandstedeTwistedLoop

end Dynamics
