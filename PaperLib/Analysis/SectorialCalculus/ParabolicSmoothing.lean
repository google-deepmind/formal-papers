module

public import PaperLib.Analysis.SectorialCalculus.AnalyticSemigroupEquiv

import PaperLib.Analysis.SectorialCalculus.SectorMeanValue
import Mathlib.Analysis.Complex.Liouville

/-!
# Parabolic Smoothing of Bounded Analytic Semigroups

This module establishes domain smoothing and parabolic smoothing estimates for bounded analytic
$C_0$-semigroups $S$ on complex Banach spaces `X`:

1. **Domain smoothing**: for every $t > 0$ and $x \in X$, $S(t) x$ lies in the complex generator
   domain $D(G)$ (`realOperator_mem_complexDomain`, `complexLinearOperator_mem_complexDomain`).
2. **Canonical bounded operator $G S(t)$**: for every $t > 0$, `generatorCompRealOperator`
   bundles $x \mapsto G(S(t) x)$ as a bounded $\mathbb{C}$-linear operator `X →L[ℂ] X` via the
   complex derivative $T_{\mathrm{ext}}'(t)$, proved independent of the chosen bounded analytic
   extension `T_ext` (`generatorCompRealOperator_eq_deriv`) and satisfying the full semigroup and
   resolvent identities (`generatorCompRealOperator_apply`,
   `generatorCompRealOperator_apply_of_mem_domain`, `generatorCompRealOperator_add_left`,
   `generatorCompRealOperator_add_right`,
   `generatorCompRealOperator_comp_neg_resolvent_zero`).
3. **Parabolic smoothing** ([Engel–Nagel, Theorem II.4.6(c)]): Cauchy's derivative estimate on
   inscribed discs gives $\|T_{\mathrm{ext}}'(t)\| \le \frac{2 M_0}{t \sin \alpha}$
   (`norm_deriv_le_of_isBoundedAnalyticExtension`), yielding a uniform constant $M > 0$ with
   $t \|G S(t)\| \le M$ for all $t > 0$ (`exists_parabolicSmoothing`,
   `exists_uniform_bound_and_parabolicSmoothing`, `norm_complexGenerator_realOperator_le`).
4. **Non-vacuity and sharpness witnesses**: explicit coordinate formula and sharp bound
   $t \|G S(t)\| \le 1$ for `diagDecaySemigroup`, and failure of global $O(1/t)$ parabolic
   smoothing for the bounded unitary group `unitaryPhaseSemigroup` (complementing
   `not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup`).

## Main declarations

- `TauCeti.Semigroups.StronglyContinuousSemigroup.IsBoundedAnalyticSemigroup`:
  `realOperator_mem_complexDomain`, `complexLinearOperator_mem_complexDomain`,
  `generatorCompRealOperator`, `generatorCompRealOperator_def`, `generatorCompRealOperator_apply`,
  `generatorCompRealOperator_eq_deriv`, `generatorCompRealOperator_apply_of_mem_domain`,
  `generatorCompRealOperator_add_left`, `generatorCompRealOperator_add_right`,
  `generatorCompRealOperator_neg_resolvent_zero_apply`,
  `generatorCompRealOperator_comp_neg_resolvent_zero`, `exists_parabolicSmoothing`,
  `exists_uniform_bound_and_parabolicSmoothing`, `norm_complexGenerator_realOperator_le`.
- `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_deriv_le_of_isBoundedAnalyticExtension`
- Witnesses: `generatorCompRealOperator_diagDecaySemigroup_apply`,
  `parabolicSmoothing_diagDecaySemigroup`, `unitaryPhaseSemigroup_not_parabolicSmoothing`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal Real

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Cauchy derivative estimate on sectors -/

section CauchyDerivativeBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Cauchy derivative estimate on an inscribed closed disc inside $\Sigma_\alpha$: if `T_ext` is a
bounded analytic extension of `S` on $\Sigma_\alpha$ ($0 < \alpha < \pi / 2$) bounded by $M_0$,
then $\|T_{\mathrm{ext}}'(t)\| \le (2 M_0 / \sin \alpha) / t$ for all $t > 0$. -/
theorem norm_deriv_le_of_isBoundedAnalyticExtension
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {α M₀ : ℝ}
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    (hα : α < Real.pi / 2)
    (hbound : ∀ w ∈ Complex.openSector α, ‖T_ext w‖ ≤ M₀)
    {t : ℝ} (ht : 0 < t) :
    ‖deriv T_ext (t : ℂ)‖ ≤ (2 * M₀ / Real.sin α) / t := by
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hT.pos (by linarith [Real.pi_pos])
  let R : ℝ := t * Real.sin α / 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_lt : R < t * Real.sin α := by
    dsimp only [R]
    linarith [mul_pos ht hsin_pos]
  have hsub : Metric.closedBall (t : ℂ) R ⊆ Complex.openSector α :=
    Complex.closedBall_mul_sin_subset_openSector hT.pos hα ht hR_lt
  have hdiff : DiffContOnCl ℂ T_ext (Metric.ball (t : ℂ) R) :=
    ⟨hT.differentiableOn.mono (Metric.ball_subset_closedBall.trans hsub),
      (hT.differentiableOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)).continuousOn⟩
  have hsphere : ∀ w ∈ Metric.sphere (t : ℂ) R, ‖T_ext w‖ ≤ M₀ := fun w hw ↦
    hbound w (hsub (Metric.sphere_subset_closedBall hw))
  have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiff hsphere
  refine hle.trans_eq ?_
  dsimp only [R]
  field_simp [hsin_pos.ne', ht.ne']

end CauchyDerivativeBound

/-! ### Domain smoothing and the canonical bounded operator $G S(t)$ -/

section ParabolicOperatorDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}

/-- For a bounded analytic $C_0$-semigroup `S` and $t > 0$, the canonical bounded complex-linear
operator $G S(t) \in \mathcal{L}(X)$, defined as the complex derivative at $t$ of the chosen
analytic extension of `S` (and proved independent of the extension in
`generatorCompRealOperator_eq_deriv`). -/
def IsBoundedAnalyticSemigroup.generatorCompRealOperator
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t) : X →L[ℂ] X :=
  let hex := (isBoundedAnalyticSemigroup_iff S hS).mp hba
  let α := hex.choose
  let T_ext := hex.choose_spec.2.choose
  let hT := hex.choose_spec.2.choose_spec
  let M₀ := hT.exists_norm_le.choose
  LinearMap.mkContinuous
    (deriv T_ext (t : ℂ)).toLinearMap
    ((2 * M₀ / Real.sin α) / t)
    fun x ↦ ((deriv T_ext (t : ℂ)).le_opNorm x).trans <|
      mul_le_mul_of_nonneg_right
        (norm_deriv_le_of_isBoundedAnalyticExtension hT hex.choose_spec.1.2
          hT.exists_norm_le.choose_spec.2 ht)
        (norm_nonneg x)

/-- Definitional characterization of `IsBoundedAnalyticSemigroup.generatorCompRealOperator` as the
complex derivative of the chosen analytic extension. -/
lemma IsBoundedAnalyticSemigroup.generatorCompRealOperator_def
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t) :
    hba.generatorCompRealOperator ht =
      deriv ((isBoundedAnalyticSemigroup_iff S hS).mp hba).choose_spec.2.choose (t : ℂ) := by
  ext x
  rfl

end ParabolicOperatorDef

section ParabolicOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}

/-- For a bounded analytic $C_0$-semigroup `S`, every orbit value `S.realOperator t x` at positive
time $t > 0$ lies in the complex generator domain. -/
theorem IsBoundedAnalyticSemigroup.realOperator_mem_complexDomain
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t) (x : X) :
    S.realOperator t x ∈ (S.complexGenerator hS).domain := by
  obtain ⟨α, ⟨hα0, hαπ⟩, T_ext, hT⟩ := (isBoundedAnalyticSemigroup_iff S hS).mp hba
  have hmem := hT.apply_mem_neg_complexGenerator_domainPow hαπ.le
    (Complex.ofReal_mem_openSector ht hα0) 1 x
  rw [LinearPMap.domainPow_one, LinearPMap.neg_domain,
    hT.eq_complexLinearOperator_of_pos ht, S.complexLinearOperator_apply hS,
    ← S.realOperator_def] at hmem
  exact hmem

/-- For a bounded analytic $C_0$-semigroup `S`, every value `S.complexLinearOperator hS t x` at
positive time $t > 0$ lies in the complex generator domain. -/
theorem IsBoundedAnalyticSemigroup.complexLinearOperator_mem_complexDomain
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ≥0} (ht : 0 < t) (x : X) :
    S.complexLinearOperator hS t x ∈ (S.complexGenerator hS).domain := by
  rw [S.complexLinearOperator_apply hS, ← Real.toNNReal_coe (r := t), ← S.realOperator_def]
  exact hba.realOperator_mem_complexDomain (NNReal.coe_pos.mpr ht) x

/-- Extension-independence of `generatorCompRealOperator`: for any bounded analytic extension
`T_ext` of `S` on an open sector $\Sigma_\alpha$ ($\alpha \in (0, \pi / 2)$),
`hba.generatorCompRealOperator ht = deriv T_ext (t : ℂ)`. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_eq_deriv
    (hba : S.IsBoundedAnalyticSemigroup hS) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2))
    {T_ext : ℂ → X →L[ℂ] X} (hT : S.IsBoundedAnalyticExtension hS α T_ext)
    {t : ℝ} (ht : 0 < t) :
    hba.generatorCompRealOperator ht = deriv T_ext (t : ℂ) := by
  have hex := (isBoundedAnalyticSemigroup_iff S hS).mp hba
  have hα₀ : hex.choose ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := hex.choose_spec.1
  have hT₀ : S.IsBoundedAnalyticExtension hS hex.choose hex.choose_spec.2.choose :=
    hex.choose_spec.2.choose_spec
  let γ : ℝ := min hex.choose α
  have hγ0 : 0 < γ := lt_min hα₀.1 hα.1
  have hev : hex.choose_spec.2.choose =ᶠ[𝓝 (t : ℂ)] T_ext := by
    filter_upwards [(Complex.isOpen_openSector γ).mem_nhds
      (Complex.ofReal_mem_openSector ht hγ0)] with z hz
    exact (hT₀.mono hγ0 (min_le_left _ _)).eq_of_mem_openSector
      (hT.mono hγ0 (min_le_right _ _)) hz
  rw [hba.generatorCompRealOperator_def ht]
  exact hev.deriv_eq

/-- Evaluation of `generatorCompRealOperator` equals applying the complex generator $G$ to
`S.realOperator t x`. -/
@[simp, grind =]
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_apply
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t) (x : X) :
    hba.generatorCompRealOperator ht x =
      S.complexGenerator hS ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩ := by
  obtain ⟨α, ⟨hα0, hαπ⟩, T_ext, hT⟩ := (isBoundedAnalyticSemigroup_iff S hS).mp hba
  have hz : (t : ℂ) ∈ Complex.openSector α := Complex.ofReal_mem_openSector ht hα0
  have hmem_pow := hT.apply_mem_neg_complexGenerator_domainPow hαπ.le hz 1 x
  have hmem_dom : T_ext (t : ℂ) x ∈ (-S.complexGenerator hS).domain := by
    rwa [← LinearPMap.domainPow_one]
  have hpow := hT.neg_complexGenerator_pow_apply_eq_iteratedDeriv hαπ.le hz 1 x
  rw [(LinearPMap.ext_iff.mp (LinearPMap.pow_one (-S.complexGenerator hS))).2
      (x := T_ext (t : ℂ) x) (hf := hmem_pow) (hg := hmem_dom),
    LinearPMap.neg_apply, _root_.pow_one, neg_one_smul, iteratedDeriv_one,
    hT.deriv_T_ext_apply_eq hz x] at hpow
  have heq : T_ext (t : ℂ) x = S.realOperator t x := by
    rw [hT.eq_complexLinearOperator_of_pos ht, S.complexLinearOperator_apply hS,
      ← S.realOperator_def]
  have hgen : S.complexGenerator hS
        ⟨T_ext (t : ℂ) x, (by rwa [LinearPMap.neg_domain] at hmem_dom :
          T_ext (t : ℂ) x ∈ (S.complexGenerator hS).domain)⟩ =
      S.complexGenerator hS ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩ :=
    congrArg (S.complexGenerator hS) (Subtype.ext heq)
  rw [hba.generatorCompRealOperator_eq_deriv ⟨hα0, hαπ⟩ hT ht]
  exact neg_inj.mp (hpow.symm.trans (congrArg Neg.neg hgen))

/-- On the complex generator domain $D(G)$, `generatorCompRealOperator` commutes with $G$:
$(G S(t)) x = S(t) (G x)$. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_apply_of_mem_domain
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t)
    {x : X} (hx : x ∈ (S.complexGenerator hS).domain) :
    hba.generatorCompRealOperator ht x = S.realOperator t (S.complexGenerator hS ⟨x, hx⟩) := by
  obtain ⟨hmem, hcomm⟩ := S.complexGenerator_commute hS (S.complexLinearOperator hS t.toNNReal)
    (fun s y ↦ by
      rw [S.complexLinearOperator_apply hS, S.complexLinearOperator_apply hS,
        ← S.map_add_apply, add_comm, S.map_add_apply])
    ⟨x, hx⟩
  have hval : S.realOperator t x = S.complexLinearOperator hS t.toNNReal x := by
    rw [S.complexLinearOperator_apply hS, S.realOperator_def]
  calc hba.generatorCompRealOperator ht x
      = S.complexGenerator hS ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩ :=
        hba.generatorCompRealOperator_apply ht x
    _ = S.complexGenerator hS ⟨S.complexLinearOperator hS t.toNNReal x, hmem⟩ :=
        congrArg (S.complexGenerator hS) (Subtype.ext hval)
    _ = S.complexLinearOperator hS t.toNNReal (S.complexGenerator hS ⟨x, hx⟩) := hcomm
    _ = S.realOperator t (S.complexGenerator hS ⟨x, hx⟩) := by
        rw [S.complexLinearOperator_apply hS, S.realOperator_def]

/-- Left semigroup factorization: for $t > 0$ and $s \ge 0$,
$G S(t + s) = (G S(t)) \circ S(s)$. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_add_left
    (hba : S.IsBoundedAnalyticSemigroup hS) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    hba.generatorCompRealOperator (by linarith : 0 < t + s) =
      (hba.generatorCompRealOperator ht).comp (S.complexLinearOperator hS s.toNNReal) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, hba.generatorCompRealOperator_apply,
    hba.generatorCompRealOperator_apply ht]
  refine congrArg (S.complexGenerator hS) (Subtype.ext ?_)
  dsimp only
  rw [S.complexLinearOperator_apply hS, S.realOperator_def, S.realOperator_def,
    Real.toNNReal_add ht.le hs, S.map_add_apply]

/-- Right semigroup factorization: for $t > 0$ and $s \ge 0$,
$G S(t + s) = S(s) \circ (G S(t))$. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_add_right
    (hba : S.IsBoundedAnalyticSemigroup hS) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    hba.generatorCompRealOperator (by linarith : 0 < t + s) =
      (S.complexLinearOperator hS s.toNNReal).comp (hba.generatorCompRealOperator ht) := by
  ext x
  rw [ContinuousLinearMap.comp_apply]
  have hts : S.realOperator (t + s) x =
      S.complexLinearOperator hS s.toNNReal (S.realOperator t x) := by
    rw [S.complexLinearOperator_apply hS, S.realOperator_def, S.realOperator_def,
      add_comm t s, Real.toNNReal_add hs ht.le, S.map_add_apply]
  obtain ⟨hmem, hcomm⟩ := S.complexGenerator_commute hS (S.complexLinearOperator hS s.toNNReal)
    (fun r y ↦ by
      rw [S.complexLinearOperator_apply hS, S.complexLinearOperator_apply hS,
        ← S.map_add_apply, add_comm, S.map_add_apply])
    ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩
  calc hba.generatorCompRealOperator (by linarith : 0 < t + s) x
      = S.complexGenerator hS ⟨S.realOperator (t + s) x,
          hba.realOperator_mem_complexDomain (by linarith : 0 < t + s) x⟩ :=
        hba.generatorCompRealOperator_apply _ x
    _ = S.complexGenerator hS
          ⟨S.complexLinearOperator hS s.toNNReal (S.realOperator t x), hmem⟩ :=
        congrArg (S.complexGenerator hS) (Subtype.ext hts)
    _ = S.complexLinearOperator hS s.toNNReal
          (S.complexGenerator hS
            ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩) :=
        hcomm
    _ = S.complexLinearOperator hS s.toNNReal (hba.generatorCompRealOperator ht x) := by
        rw [hba.generatorCompRealOperator_apply ht x]

/-- Pointwise resolvent inversion at $0$: when $0 \in \rho(G)$,
$(G S(t)) (-R(0, G) x) = S(t) x$. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_neg_resolvent_zero_apply
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) (x : X) :
    hba.generatorCompRealOperator ht (-((S.complexGenerator hS).resolvent 0 x)) =
      S.realOperator t x := by
  have hmem : (S.complexGenerator hS).resolvent 0 x ∈ (S.complexGenerator hS).domain :=
    LinearPMap.resolvent_mem_domain h0 x
  have hmem_neg : -((S.complexGenerator hS).resolvent 0 x) ∈ (S.complexGenerator hS).domain :=
    (S.complexGenerator hS).domain.neg_mem hmem
  rw [hba.generatorCompRealOperator_apply_of_mem_domain ht hmem_neg]
  have happly : S.complexGenerator hS ⟨-((S.complexGenerator hS).resolvent 0 x), hmem_neg⟩ = x := by
    have hmk : (⟨-((S.complexGenerator hS).resolvent 0 x), hmem_neg⟩ :
        (S.complexGenerator hS).domain) =
        -⟨(S.complexGenerator hS).resolvent 0 x, hmem⟩ := Subtype.ext rfl
    rw [hmk, (S.complexGenerator hS).map_neg, LinearPMap.apply_resolvent h0 x, zero_smul,
      zero_sub, neg_neg]
  rw [happly]

/-- Operator-level resolvent inversion at $0$: when $0 \in \rho(G)$,
$(G S(t)) \circ (-R(0, G)) = S(t)$. -/
theorem IsBoundedAnalyticSemigroup.generatorCompRealOperator_comp_neg_resolvent_zero
    (hba : S.IsBoundedAnalyticSemigroup hS) {t : ℝ} (ht : 0 < t)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet) :
    (hba.generatorCompRealOperator ht).comp (-(S.complexGenerator hS).resolvent 0) =
      S.complexLinearOperator hS t.toNNReal := by
  ext x
  rw [ContinuousLinearMap.comp_apply, neg_apply,
    hba.generatorCompRealOperator_neg_resolvent_zero_apply ht h0 x,
    S.complexLinearOperator_apply hS, ← S.realOperator_def]

end ParabolicOperator

/-! ### Parabolic smoothing bounds ([Engel–Nagel, Theorem II.4.6(c)]) -/

section ParabolicSmoothing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}

/-- **Parabolic smoothing** ([Engel–Nagel, Theorem II.4.6(c)]): for every bounded analytic
$C_0$-semigroup `S`, there exists $M > 0$ such that $t \|G S(t)\| \le M$ for all $t > 0$. -/
theorem IsBoundedAnalyticSemigroup.exists_parabolicSmoothing
    (hba : S.IsBoundedAnalyticSemigroup hS) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ} (ht : 0 < t), t * ‖hba.generatorCompRealOperator ht‖ ≤ M := by
  obtain ⟨α, ⟨hα0, hαπ⟩, T_ext, hT⟩ := (isBoundedAnalyticSemigroup_iff S hS).mp hba
  obtain ⟨M₀, _, hbound⟩ := hT.exists_norm_le
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  refine ⟨max 1 (2 * M₀ / Real.sin α), by positivity, fun {t} ht ↦ ?_⟩
  rw [hba.generatorCompRealOperator_eq_deriv ⟨hα0, hαπ⟩ hT ht]
  have hderiv := norm_deriv_le_of_isBoundedAnalyticExtension hT hαπ hbound ht
  have hle : ‖deriv T_ext (t : ℂ)‖ ≤ max 1 (2 * M₀ / Real.sin α) / t :=
    hderiv.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
  exact (le_div_iff₀' ht).mp hle

/-- Combined uniform boundedness and parabolic smoothing for a bounded analytic $C_0$-semigroup:
there exists $M > 0$ such that $\|S(t)\| \le M$ for all $t \ge 0$ and $t \|G S(t)\| \le M$ for all
$t > 0$. -/
theorem IsBoundedAnalyticSemigroup.exists_uniform_bound_and_parabolicSmoothing
    (hba : S.IsBoundedAnalyticSemigroup hS) :
    ∃ M : ℝ, 0 < M ∧ (∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M) ∧
      (∀ {t : ℝ} (ht : 0 < t), t * ‖hba.generatorCompRealOperator ht‖ ≤ M) := by
  obtain ⟨M₁, hM₁, hb⟩ := hba.exists_hasGrowthBound_zero
  obtain ⟨M₂, hM₂, hsm⟩ := hba.exists_parabolicSmoothing
  refine ⟨max M₁ M₂, lt_of_lt_of_le zero_lt_one (hM₁.trans (le_max_left _ _)),
    fun t ht ↦ ?_, fun {t} ht ↦ (hsm ht).trans (le_max_right _ _)⟩
  have hbt : ‖S.realOperator t‖ ≤ M₁ := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht
  exact hbt.trans (le_max_left M₁ M₂)

/-- Pointwise parabolic smoothing estimate: $t \|G S(t)\| \le M$ implies
$\|G(S(t) x)\| \le (M / t) \|x\|$ for all $x \in X$. -/
theorem IsBoundedAnalyticSemigroup.norm_complexGenerator_realOperator_le
    (hba : S.IsBoundedAnalyticSemigroup hS) {M t : ℝ} (ht : 0 < t)
    (hM : t * ‖hba.generatorCompRealOperator ht‖ ≤ M) (x : X) :
    ‖S.complexGenerator hS ⟨S.realOperator t x, hba.realOperator_mem_complexDomain ht x⟩‖ ≤
      (M / t) * ‖x‖ := by
  rw [← hba.generatorCompRealOperator_apply ht x]
  refine ((hba.generatorCompRealOperator ht).le_opNorm x).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' ht).mpr hM) (norm_nonneg x)

end ParabolicSmoothing

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness formula: for the diagonal contraction semigroup `diagDecaySemigroup` on
`EuclideanSpace ℂ (Fin 2)` with eigenvalues $\lambda_0 = 1$ and $\lambda_1 = 2$,
`(G S(t) x)_i = -\lambda_i e^{-\lambda_i t} x_i`. -/
theorem generatorCompRealOperator_diagDecaySemigroup_apply
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator ht x i =
      -((![(1 : ℝ), 2] i : ℝ) : ℂ) *
        Complex.exp (-(((![(1 : ℝ), 2] i : ℝ) : ℂ) * (t : ℂ))) * x i := by
  have hα_mem : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hT := isBoundedAnalyticExtension_diagDecaySemigroup hα_mem.1 hα_mem.2.le
  have hz_mem : (t : ℂ) ∈ Complex.openSector (Real.pi / 4) :=
    Complex.ofReal_mem_openSector ht hα_mem.1
  rw [isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator_eq_deriv
      hα_mem hT ht,
    ← hT.deriv_T_ext_apply_eq hz_mem x]
  let c : ℂ := ((![(1 : ℝ), 2] i : ℝ) : ℂ)
  let ev : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj i
  have hev_deriv : ev (deriv (fun ζ : ℂ ↦ diagDecayExt ζ x) (t : ℂ)) =
      deriv (fun ζ : ℂ ↦ ev (diagDecayExt ζ x)) (t : ℂ) := by
    have hda : HasDerivAt (fun ζ : ℂ ↦ diagDecayExt ζ x)
        (deriv (fun ζ : ℂ ↦ diagDecayExt ζ x) (t : ℂ)) (t : ℂ) := by
      have hd := (hT.differentiableOn.differentiableAt
        ((Complex.isOpen_openSector (Real.pi / 4)).mem_nhds hz_mem)).hasDerivAt.clm_apply
        (hasDerivAt_const (t : ℂ) x)
      rw [ContinuousLinearMap.map_zero, add_zero, ← hT.deriv_T_ext_apply_eq hz_mem x] at hd
      exact hd
    exact (ev.hasFDerivAt.comp_hasDerivAt (t : ℂ) hda).deriv.symm
  change ev (deriv (fun ζ : ℂ ↦ diagDecayExt ζ x) (t : ℂ)) =
    -c * Complex.exp (-(c * (t : ℂ))) * x i
  rw [hev_deriv, show (fun ζ : ℂ ↦ ev (diagDecayExt ζ x)) =
      fun ζ ↦ Complex.exp (-(c * ζ)) * x i from funext fun ζ ↦ diagDecayExt_apply ζ x i]
  have hlin : HasDerivAt (fun ζ : ℂ ↦ -(c * ζ)) (-c) (t : ℂ) := by
    simpa only [mul_one, neg_mul] using
      ((hasDerivAt_id (t : ℂ)).const_mul (-c)).congr_of_eventuallyEq
        (Eventually.of_forall fun ζ ↦ by dsimp only [id_eq]; ring)
  rw [((hlin.cexp).mul_const (x i)).deriv]
  ring

/-- Positive witness bound: for `diagDecaySemigroup`, $t \|G S(t)\| \le 1$ for all $t > 0$. -/
theorem parabolicSmoothing_diagDecaySemigroup {t : ℝ} (ht : 0 < t) :
    t * ‖isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator ht‖ ≤ 1 := by
  refine (le_div_iff₀' ht).mp
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_)
  have hsq : t ^ 2 *
      ‖isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator ht x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [generatorCompRealOperator_diagDecaySemigroup_apply ht x i]
    let c : ℝ := ![(1 : ℝ), 2] i
    have hc_pos : 0 < c := by fin_cases i <;> norm_num [c]
    have hnorm : ‖-((c : ℂ)) * Complex.exp (-((c : ℂ) * (t : ℂ))) * x i‖ =
        (c * Real.exp (-(c * t))) * ‖x i‖ := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
    have hscalar : t * (c * Real.exp (-(c * t))) ≤ 1 := by
      have hexp : c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
      rw [Real.exp_neg, show t * (c * (Real.exp (c * t))⁻¹) = (c * t) / Real.exp (c * t) by ring]
      exact (div_le_one (Real.exp_pos _)).mpr hexp
    have hsq_scalar : (t * (c * Real.exp (-(c * t)))) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg ht.le (mul_nonneg hc_pos.le (Real.exp_nonneg (-(c * t))))]
    rw [hnorm, mul_pow, ← mul_assoc, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right hsq_scalar (sq_nonneg ‖x i‖)).trans_eq (one_mul _)
  have hprod : t * ‖isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator ht x‖ ≤
      ‖x‖ := by
    nlinarith [norm_nonneg
        (isBoundedAnalyticSemigroup_diagDecaySemigroup.generatorCompRealOperator ht x),
      norm_nonneg x]
  exact ((le_div_iff₀' ht).mpr hprod).trans_eq (by ring)

/-- Negative/sharpness witness: although `unitaryPhaseSemigroup` is a bounded complex-linear
$C_0$-semigroup (`hasGrowthBound_unitaryPhaseSemigroup`) whose operators map into the generator
domain, it is not a bounded analytic semigroup
(`not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup`) and fails the global $O(1/t)$ parabolic
smoothing estimate as $t \to \infty$. -/
theorem unitaryPhaseSemigroup_not_parabolicSmoothing :
    ¬ ∃ M : ℝ, ∀ {t : ℝ}, 0 < t → ∀ x : ℂ,
      ∃ hx : unitaryPhaseSemigroup.realOperator t x ∈
          (unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup).domain,
        t * ‖unitaryPhaseSemigroup.complexGenerator
          isComplexLinear_unitaryPhaseSemigroup ⟨unitaryPhaseSemigroup.realOperator t x, hx⟩‖ ≤
          M * ‖x‖ := by
  rintro ⟨M, hM⟩
  let t : ℝ := max 1 (M + 1)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M + 1))
  obtain ⟨hx, hbound⟩ := hM ht 1
  have horb : HasDerivWithinAt (fun s : ℝ ↦ unitaryPhaseSemigroup.realOperator s (1 : ℂ))
      Complex.I (Set.Ici 0) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using
        (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    refine ((hlin.cexp.hasDerivWithinAt (s := Set.Ici 0)).congr_deriv (by simp)).congr ?_ ?_
    · intro s (hs : 0 ≤ s)
      rw [unitaryPhaseSemigroup.realOperator_def,
        ← unitaryPhaseSemigroup.complexLinearOperator_apply isComplexLinear_unitaryPhaseSemigroup]
      simp [unitaryPhaseSemigroup_apply, Real.coe_toNNReal s hs]
    · simp
  obtain ⟨h1_dom, hgen1⟩ :=
    (unitaryPhaseSemigroup.realOperator_hasDerivWithinAt_zero_iff 1 Complex.I).mp horb
  let y : ℂ := unitaryPhaseSemigroup.realOperator t 1
  have hy_eq : y = Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp only [y]
    rw [unitaryPhaseSemigroup.realOperator_def,
      ← unitaryPhaseSemigroup.complexLinearOperator_apply isComplexLinear_unitaryPhaseSemigroup]
    simp [unitaryPhaseSemigroup_apply, Real.coe_toNNReal t ht.le]
  have hmk : (⟨y, hx⟩ : (unitaryPhaseSemigroup.complexGenerator
      isComplexLinear_unitaryPhaseSemigroup).domain) =
      y • ⟨1, by rwa [complexGenerator_domain, mem_complexDomain_iff]⟩ :=
    Subtype.ext (by simp)
  have hgen_y : unitaryPhaseSemigroup.complexGenerator isComplexLinear_unitaryPhaseSemigroup
      ⟨y, hx⟩ = y * Complex.I := by
    rw [hmk, (unitaryPhaseSemigroup.complexGenerator
        isComplexLinear_unitaryPhaseSemigroup).map_smul,
      complexGenerator_apply, hgen1, smul_eq_mul]
  rw [hgen_y, hy_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one,
    norm_one, mul_one, mul_one] at hbound
  linarith [le_max_right (1 : ℝ) (M + 1)]

end Witnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
