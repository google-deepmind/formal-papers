module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Geometry.Metric.PtolemaicSpace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Metric Negative Type, Copositive Schur Closure, and Ptolemaic Exponents

This module develops Schoenberg's $q$-negative-type quadratic forms and predicates on
pseudo-metric spaces (`Metric.HasNegType` and `Metric.HasStrictNegType`), anchored and bipartite
generalized roundness identities, Bernstein monotonicity under exponent compression $0 < q \le q_0$,
the copositive Schur-closure lemma, and the universal Ptolemaic negative-type exponent
`Metric.universalPtolemaicNegTypeExp` ($P(m)$).

## Main declarations

- `Metric.negTypeForm`, `Metric.negTypeFormSelf`, `Metric.HasNegType`, `Metric.HasStrictNegType`:
  Schoenberg's $q$-negative-type quadratic form and predicates, finite-domain characterizations,
  and isometric invariance.
- `Metric.negTypeForm_eq_anchored`, `Metric.negTypeForm_bipartite_gap`,
  `Metric.negTypeForm_bipartite_gap_ordered`, `Metric.HasNegType.bipartite_ineq`,
  `Metric.HasNegType.bipartite_ineq_ordered`: anchored and bipartite generalized roundness
  identities and inequalities.
- `Metric.HasNegType.mono`, `Metric.HasNegType.of_innerProductSpace`, `Metric.hasNegType_real`:
  Schoenberg--Bernstein monotonicity of $q$-negative type for $0 < q \le q_0$ and negative type on
  real inner-product spaces for $q \in (0, 2]$.
- `Metric.copositive_schur_identity`, `Metric.copositive_of_schur_bound`: copositive Schur-closure
  identity and sufficient criterion for quadratic forms on the nonnegative orthant.
- `Metric.ptolemaicNegTypeExpSet`, `Metric.universalPtolemaicNegTypeExp`,
  `Metric.hasNegType_of_mem_ptolemaicNegTypeExpSet`, `Metric.ptolemaicNegTypeExpSet_antitone`,
  `Metric.le_two_of_mem_ptolemaicNegTypeExpSet`, `Metric.universalPtolemaicNegTypeExp_antitone`,
  `Metric.mem_ptolemaicNegTypeExpSet_of_lt`: universal Ptolemaic negative-type exponents $P(m)$.
- `Metric.card_le_three_hasNegType`, `Metric.three_point_hasNegType`,
  `Metric.universalPtolemaicNegTypeExp_three`: every pseudo-metric space on at most $3$ points has
  negative type for $q \in (0, 2]$, yielding $P(3) = 2$.
- `Metric.completeSplitWeights`, `Metric.completeSplit_negTypeForm_weights`,
  `Metric.not_hasNegType_completeSplit_of_gt`,
  `Metric.universalPtolemaicNegTypeExp_le_logb_completeSplit`,
  `Metric.tendsto_universalPtolemaicNegTypeExp_atTop`: complete split graph obstruction
  $CS(p, r)$, implying $P(p + r) \le \log_2\bigl((p + 1)r / (p(r - 1))\bigr)$ and $P(m) \to 0$.

## References

* Eren Ercan, *Ptolemaic negative type and the values q(6) and q(7)*, arXiv:2608.20606 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Metric

/-! ### Schoenberg $q$-negative-type quadratic forms and predicates -/

section NegTypeDefs

/-- Schoenberg's $q$-negative-type quadratic form associated with a kernel `d : X → X → ℝ`,
exponent `q : ℝ`, sample family `x : ι → X`, and weight vector `c : ι → ℝ`. -/
noncomputable def negTypeForm {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ)
    (x : ι → X) (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * d (x i) (x j) ^ q

/-- Definitional unfolding of `Metric.negTypeForm`. -/
theorem negTypeForm_def {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ)
    (x : ι → X) (c : ι → ℝ) :
    negTypeForm d q x c = ∑ i, ∑ j, c i * c j * d (x i) (x j) ^ q := by
  rfl

/-- Evaluating `Metric.negTypeForm` at zero weights yields `0`. -/
@[simp, grind =]
theorem negTypeForm_zero {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ) (x : ι → X) :
    negTypeForm d q x 0 = 0 := by
  simp [negTypeForm_def]

/-- Negating the weight vector leaves `Metric.negTypeForm` invariant. -/
@[simp, grind =]
theorem negTypeForm_neg {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ)
    (x : ι → X) (c : ι → ℝ) :
    negTypeForm d q x (-c) = negTypeForm d q x c := by
  simp only [negTypeForm_def, Pi.neg_apply, neg_mul_neg]

/-- Scaling the weight vector by `r` scales `Metric.negTypeForm` by `r ^ 2`. -/
theorem negTypeForm_smul {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ)
    (x : ι → X) (r : ℝ) (c : ι → ℝ) :
    negTypeForm d q x (r • c) = r ^ 2 * negTypeForm d q x c := by
  simp only [negTypeForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Reindexing sample points and weights by an equivalence preserves `Metric.negTypeForm`. -/
theorem negTypeForm_equiv {X ι ι' : Type*} [Fintype ι] [Fintype ι'] (d : X → X → ℝ)
    (q : ℝ) (x : ι → X) (c : ι → ℝ) (e : ι' ≃ ι) :
    negTypeForm d q (x ∘ e) (c ∘ e) = negTypeForm d q x c := by
  simp only [negTypeForm_def, Function.comp_apply]
  refine Fintype.sum_equiv e _ (fun i ↦ ∑ j, c i * c j * d (x i) (x j) ^ q) fun i' ↦ ?_
  exact Fintype.sum_equiv e _ (fun j ↦ c (e i') * c j * d (x (e i')) (x j) ^ q) fun _ ↦ rfl

/-- Pullback of `Metric.negTypeForm` along a map `f : X → Y`. -/
theorem negTypeForm_comp {X Y ι : Type*} [Fintype ι] (d : Y → Y → ℝ) (q : ℝ)
    (f : X → Y) (x : ι → X) (c : ι → ℝ) :
    negTypeForm (fun u v ↦ d (f u) (f v)) q x c = negTypeForm d q (f ∘ x) c := by
  rfl

/-- Schoenberg's $q$-negative-type quadratic form evaluated on all points of a finite
pseudo-metric space `X`. -/
noncomputable def negTypeFormSelf (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (c : X → ℝ) : ℝ :=
  ∑ x, ∑ y, c x * c y * dist x y ^ q

/-- Definitional unfolding of `Metric.negTypeFormSelf`. -/
theorem negTypeFormSelf_def (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (c : X → ℝ) :
    negTypeFormSelf X q c = ∑ x, ∑ y, c x * c y * dist x y ^ q := by
  rfl

/-- `Metric.negTypeFormSelf` coincides with `Metric.negTypeForm` applied to `id : X → X`. -/
theorem negTypeFormSelf_eq_negTypeForm (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (c : X → ℝ) :
    negTypeFormSelf X q c = negTypeForm dist q id c := by
  rfl

/-- Evaluating `Metric.negTypeFormSelf` at zero weights yields `0`. -/
@[simp, grind =]
theorem negTypeFormSelf_zero (X : Type*) [PseudoMetricSpace X] [Fintype X] (q : ℝ) :
    negTypeFormSelf X q 0 = 0 := by
  simp [negTypeFormSelf_def]

/-- Negating the weight vector leaves `Metric.negTypeFormSelf` invariant. -/
@[simp, grind =]
theorem negTypeFormSelf_neg (X : Type*) [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (c : X → ℝ) :
    negTypeFormSelf X q (-c) = negTypeFormSelf X q c := by
  simp only [negTypeFormSelf_def, Pi.neg_apply, neg_mul_neg]

/-- A pseudo-metric space `X` has *negative type of exponent `q`* if the kernel
`(x, y) ↦ dist x y ^ q` is conditionally negative definite. -/
def HasNegType (X : Type*) [PseudoMetricSpace X] (q : ℝ) : Prop :=
  TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ q)

/-- Definitional unfolding of `Metric.HasNegType`. -/
theorem hasNegType_def (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    HasNegType X q = TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ q) := by
  rfl

/-- Characterization of `Metric.HasNegType` via `TauCeti.IsConditionallyNegDef`. -/
@[simp, grind =]
theorem hasNegType_iff_isConditionallyNegDef {X : Type*} [PseudoMetricSpace X] {q : ℝ} :
    HasNegType X q ↔ TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ q) := by
  rfl

/-- A pseudo-metric space `X` has *strict negative type of exponent `q`* if every injective finite
configuration with nonzero zero-sum weights has strictly negative `Metric.negTypeForm`. -/
def HasStrictNegType (X : Type*) [PseudoMetricSpace X] (q : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
    ∀ c : Fin n → ℝ, ∑ i, c i = 0 → c ≠ 0 → negTypeForm dist q x c < 0

/-- Definitional unfolding of `Metric.HasStrictNegType`. -/
theorem hasStrictNegType_def (X : Type*) [PseudoMetricSpace X] (q : ℝ) :
    HasStrictNegType X q =
      (∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
        ∀ c : Fin n → ℝ, ∑ i, c i = 0 → c ≠ 0 → negTypeForm dist q x c < 0) := by
  rfl

end NegTypeDefs

/-! ### Finite characterizations, invariance, and strict negative type -/

section NegTypeBasic

private lemma sum_fiber_apply {X ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq X]
    {x : ι → X} {y : ι' → X} (hy : Function.Injective y)
    (hmem : ∀ i, ∃ a, x i = y a) (c : ι → ℝ) (f : X → ℝ) :
    ∑ a : ι', (∑ i : ι, if x i = y a then c i else 0) * f (y a) = ∑ i : ι, c i * f (x i) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨a₀, ha₀⟩ := hmem i
  have hcongr : (∑ a : ι', (if x i = y a then c i else 0) * f (y a)) =
      ∑ a : ι', if a = a₀ then c i * f (y a) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : x i = y a ↔ a = a₀ := by
      rw [ha₀]
      exact ⟨fun h ↦ (hy h).symm, fun h ↦ by subst h; rfl⟩
    simp only [hiff, ite_mul, zero_mul]
  simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← ha₀]

private lemma sum_fiber_quad {X ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq X]
    {x : ι → X} {y : ι' → X} (hy : Function.Injective y)
    (hmem : ∀ i, ∃ a, x i = y a) (c : ι → ℝ) (F : X → X → ℝ) :
    ∑ a : ι', ∑ b : ι',
        (∑ i : ι, if x i = y a then c i else 0) *
          (∑ j : ι, if x j = y b then c j else 0) * F (y a) (y b) =
      ∑ i : ι, ∑ j : ι, c i * c j * F (x i) (x j) := by
  let w : ι' → ℝ := fun a ↦ ∑ i : ι, if x i = y a then c i else 0
  have h1 (a : ι') :
      (∑ b : ι', w a * w b * F (y a) (y b)) = w a * ∑ j : ι, c j * F (y a) (x j) := by
    have hrew : (∑ b : ι', w a * w b * F (y a) (y b)) =
        w a * ∑ b : ι', w b * F (y a) (y b) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, sum_fiber_apply hy hmem c (fun z ↦ F (y a) z)]
  change ∑ a : ι', ∑ b : ι', w a * w b * F (y a) (y b) = _
  simp_rw [h1]
  rw [sum_fiber_apply hy hmem c (fun z ↦ ∑ j : ι, c j * F z (x j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma negTypeForm_fiber_sum {X ι : Type*} [PseudoMetricSpace X] [Fintype X] [Fintype ι]
    (q : ℝ) (x : ι → X) (c : ι → ℝ) :
    let w : X → ℝ := by classical exact fun u ↦ ∑ i : ι, if x i = u then c i else 0
    ∑ u, w u = ∑ i, c i ∧ negTypeFormSelf X q w = negTypeForm dist q x c := by
  classical
  intro w
  refine ⟨?_, ?_⟩
  · have h1 := sum_fiber_apply (x := x) (y := id) Function.injective_id
      (fun i ↦ ⟨x i, rfl⟩) c (fun _ ↦ (1 : ℝ))
    simpa only [id_eq, mul_one, w] using h1
  · simp only [negTypeFormSelf_def, negTypeForm_def, w]
    exact sum_fiber_quad Function.injective_id (fun i ↦ ⟨x i, rfl⟩) c
      (fun u v ↦ dist u v ^ q)

/-- Characterization of `Metric.HasNegType` by nonpositivity of `Metric.negTypeForm` on all
finite configurations with zero-sum weights. -/
theorem hasNegType_iff_forall_fin {X : Type*} [PseudoMetricSpace X] {q : ℝ} :
    HasNegType X q ↔ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      ∑ i, c i = 0 → negTypeForm dist q x c ≤ 0 := by
  rw [hasNegType_iff_isConditionallyNegDef, TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun ⟨_, h⟩ n x c hc ↦ h n x c hc, fun h ↦ ⟨fun x y ↦ by rw [dist_comm], h⟩⟩

/-- Nonpositivity of `Metric.negTypeForm` over any finite index type when `Metric.HasNegType`
holds and weights sum to zero. -/
theorem HasNegType.negTypeForm_nonpos {X ι : Type*} [PseudoMetricSpace X] [Fintype ι] {q : ℝ}
    (h : HasNegType X q) (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    negTypeForm dist q x c ≤ 0 :=
  (hasNegType_iff_isConditionallyNegDef.mp h).sum_nonpos x hc

/-- On a finite pseudo-metric space `X`, `Metric.HasNegType X q` holds iff
`Metric.negTypeFormSelf X q c ≤ 0` for all zero-sum weights `c : X → ℝ`. -/
theorem hasNegType_iff_forall_fintype {X : Type*} [PseudoMetricSpace X] [Fintype X] {q : ℝ} :
    HasNegType X q ↔ ∀ c : X → ℝ, ∑ x, c x = 0 → negTypeFormSelf X q c ≤ 0 := by
  refine ⟨fun h c hc ↦ h.negTypeForm_nonpos id hc, fun h ↦ ?_⟩
  rw [hasNegType_iff_forall_fin]
  intro n x c hc
  obtain ⟨hw_sum, hform⟩ := negTypeForm_fiber_sum q x c
  rw [← hform]
  exact h _ (hw_sum.trans hc)

/-- Pulling back `Metric.HasNegType` along an isometry. -/
theorem HasNegType.of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {q : ℝ} (hY : HasNegType Y q) : HasNegType X q := by
  rw [hasNegType_iff_isConditionallyNegDef] at hY ⊢
  exact (hY.comp f).congr fun x y ↦ by simp only [hf.dist_eq]

/-- Pushing forward `Metric.HasNegType` along an isometric equivalence. -/
theorem HasNegType.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {q : ℝ} (hX : HasNegType X q) : HasNegType Y q :=
  HasNegType.of_isometry e.symm.isometry hX

/-- Invariance of `Metric.HasNegType` under isometric equivalences. -/
theorem HasNegType.isometryEquiv_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {q : ℝ} : HasNegType X q ↔ HasNegType Y q :=
  ⟨fun h ↦ HasNegType.of_isometryEquiv e h, fun h ↦ HasNegType.of_isometryEquiv e.symm h⟩

/-- Every subsingleton pseudo-metric space has `Metric.HasNegType` for every exponent `q : ℝ`. -/
theorem HasNegType.of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X]
    {q : ℝ} : HasNegType X q := by
  rw [hasNegType_iff_isConditionallyNegDef]
  refine (TauCeti.isConditionallyNegDef_const ((0 : ℝ) ^ q)).congr fun x y ↦ ?_
  rw [Subsingleton.elim x y, dist_self]

/-- Every pseudo-metric space has `Metric.HasNegType` at exponent `q = 0`. -/
theorem hasNegType_zero {X : Type*} [PseudoMetricSpace X] : HasNegType X 0 := by
  rw [hasNegType_iff_isConditionallyNegDef]
  exact (TauCeti.isConditionallyNegDef_const (1 : ℝ)).congr fun x y ↦ (Real.rpow_zero _).symm

/-- Strict negativity of `Metric.negTypeForm` over any finite index type for an injective
configuration with nonzero zero-sum weights under `Metric.HasStrictNegType`. -/
theorem HasStrictNegType.negTypeForm_neg {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {q : ℝ} (h : HasStrictNegType X q) {x : ι → X} (hx : Function.Injective x)
    {c : ι → ℝ} (hc : ∑ i, c i = 0) (hc0 : c ≠ 0) :
    negTypeForm dist q x c < 0 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hc_sum : ∑ i : Fin (Fintype.card ι), c (e i) = 0 := by
    rw [Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl, hc]
  have hc_ne : (c ∘ e) ≠ 0 := by
    intro h0
    apply hc0
    ext i
    have := congrFun h0 (e.symm i)
    simpa [Function.comp_apply] using this
  have hlt := h (Fintype.card ι) (x ∘ e) (hx.comp e.injective) (c ∘ e) hc_sum hc_ne
  rwa [negTypeForm_equiv] at hlt

/-- On a finite pseudo-metric space `X`, `Metric.HasStrictNegType X q` holds iff
`Metric.negTypeFormSelf X q c < 0` for all nonzero zero-sum weights `c : X → ℝ`. -/
theorem hasStrictNegType_iff_forall_fintype {X : Type*} [PseudoMetricSpace X] [Fintype X]
    {q : ℝ} :
    HasStrictNegType X q ↔ ∀ c : X → ℝ, ∑ x, c x = 0 → c ≠ 0 → negTypeFormSelf X q c < 0 := by
  constructor
  · intro h c hc hc0
    exact h.negTypeForm_neg Function.injective_id hc hc0
  · intro h n x hx c hc hc0
    classical
    obtain ⟨hw_sum, hform⟩ := negTypeForm_fiber_sum q x c
    have hw_ne : (fun u : X ↦ ∑ i : Fin n, if x i = u then c i else 0) ≠ 0 := by
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc0 (funext hall)
      intro h0
      have hval := congrFun h0 (x i₀)
      have heq : (∑ i : Fin n, if x i = x i₀ then c i else 0) = c i₀ := by
        have hcongr : (∑ i : Fin n, if x i = x i₀ then c i else 0) =
            ∑ i : Fin n, if i = i₀ then c i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [hx.eq_iff]
        simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [heq] at hval
      exact hi₀ hval
    rw [← hform]
    exact h _ (hw_sum.trans hc) hw_ne

/-- Strict negative type implies negative type on any pseudo-metric space. -/
theorem HasStrictNegType.hasNegType {X : Type*} [PseudoMetricSpace X] {q : ℝ}
    (h : HasStrictNegType X q) : HasNegType X q := by
  classical
  rw [hasNegType_iff_forall_fin]
  intro n x c hc
  let S : Finset X := Finset.univ.image x
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let y : Fin (Fintype.card S) → X := fun a ↦ (e a).val
  have hy_inj : Function.Injective y := Subtype.coe_injective.comp e.injective
  have hmem (i : Fin n) : ∃ a, x i = y a := by
    let s₀ : S := ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
    exact ⟨e.symm s₀, by simp [y, s₀]⟩
  let w : Fin (Fintype.card S) → ℝ := fun a ↦ ∑ i : Fin n, if x i = y a then c i else 0
  have hw_sum : ∑ a : Fin (Fintype.card S), w a = 0 := by
    have h1 := sum_fiber_apply hy_inj hmem c (fun _ ↦ (1 : ℝ))
    simpa only [mul_one, hc, w] using h1
  have hform : negTypeForm dist q y w = negTypeForm dist q x c := by
    simp only [negTypeForm_def, w]
    exact sum_fiber_quad hy_inj hmem c (fun u v ↦ dist u v ^ q)
  rw [← hform]
  by_cases hw0 : w = 0
  · rw [hw0, negTypeForm_zero]
  · exact (h (Fintype.card S) y hy_inj w hw_sum hw0).le

/-- Pulling back `Metric.HasStrictNegType` along an isometry from a metric space. -/
theorem HasStrictNegType.of_isometry {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {q : ℝ} (hY : HasStrictNegType Y q) :
    HasStrictNegType X q := by
  intro n x hx c hc hc0
  have hlt := hY n (f ∘ x) (hf.injective.comp hx) c hc hc0
  simpa only [← negTypeForm_comp, hf.dist_eq] using hlt

/-- Pushing forward `Metric.HasStrictNegType` along an isometric equivalence. -/
theorem HasStrictNegType.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {q : ℝ} (hX : HasStrictNegType X q) :
    HasStrictNegType Y q := by
  intro n y hy c hc hc0
  have hlt := hX n (e.symm ∘ y) (e.symm.injective.comp hy) c hc hc0
  simpa only [← negTypeForm_comp, e.symm.isometry.dist_eq] using hlt

/-- Invariance of `Metric.HasStrictNegType` under isometric equivalences. -/
theorem HasStrictNegType.isometryEquiv_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) {q : ℝ} :
    HasStrictNegType X q ↔ HasStrictNegType Y q :=
  ⟨fun h ↦ HasStrictNegType.of_isometryEquiv e h,
    fun h ↦ HasStrictNegType.of_isometryEquiv e.symm h⟩

end NegTypeBasic

/-! ### Anchoring and bipartite generalized roundness identities -/

section Roundness

/-- Anchored representation of `Metric.negTypeForm` for zero-sum weights at an arbitrary
basepoint `o : X`. -/
theorem negTypeForm_eq_anchored {X ι : Type*} [Fintype ι] (d : X → X → ℝ) (q : ℝ)
    (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) (o : X) :
    -(negTypeForm d q x c) / 2 =
      ∑ i, ∑ j, c i * c j * ((d o (x i) ^ q + d o (x j) ^ q - d (x i) (x j) ^ q) / 2) := by
  have h1 : (∑ i, ∑ j, c i * c j * d o (x i) ^ q) = 0 := by
    have hfac : (∑ i, ∑ j, c i * c j * d o (x i) ^ q) =
        (∑ i, c i * d o (x i) ^ q) * (∑ j, c j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, hc, mul_zero]
  have h2 : (∑ i, ∑ j, c i * c j * d o (x j) ^ q) = 0 := by
    have hfac : (∑ i, ∑ j, c i * c j * d o (x j) ^ q) =
        (∑ i, c i) * (∑ j, c j * d o (x j) ^ q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, hc, zero_mul]
  have hsplit :
      (∑ i, ∑ j, c i * c j * ((d o (x i) ^ q + d o (x j) ^ q - d (x i) (x j) ^ q) / 2)) =
        ((∑ i, ∑ j, c i * c j * d o (x i) ^ q) + (∑ i, ∑ j, c i * c j * d o (x j) ^ q) -
          negTypeForm d q x c) / 2 := by
    simp only [negTypeForm_def, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, h1, h2, zero_add, zero_sub]

/-- Bipartite generalized roundness identity splitting `Metric.negTypeForm` over two weight blocks
`a` and `-b` for any symmetric kernel `d`. -/
theorem negTypeForm_bipartite_gap {X ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {d : X → X → ℝ} (hsym : ∀ u v, d u v = d v u) (q : ℝ)
    (x : ι₁ → X) (y : ι₂ → X) (a : ι₁ → ℝ) (b : ι₂ → ℝ) :
    (1 / 2 : ℝ) * (-negTypeForm d q (Sum.elim x y) (Sum.elim a (-b))) =
      (∑ i, ∑ j, a i * b j * d (x i) (y j) ^ q) -
        (1 / 2 : ℝ) * (∑ i, ∑ i', a i * a i' * d (x i) (x i') ^ q) -
        (1 / 2 : ℝ) * (∑ j, ∑ j', b j * b j' * d (y j) (y j') ^ q) := by
  have hform :
      negTypeForm d q (Sum.elim x y) (Sum.elim a (-b)) =
        (∑ i, ∑ i', a i * a i' * d (x i) (x i') ^ q) +
          (∑ j, ∑ j', b j * b j' * d (y j) (y j') ^ q) -
          2 * (∑ i, ∑ j, a i * b j * d (x i) (y j) ^ q) := by
    simp only [negTypeForm_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Finset.sum_add_distrib]
    have hcross :
        (∑ j : ι₂, ∑ i : ι₁, (-b j) * a i * d (y j) (x i) ^ q) =
          -(∑ i : ι₁, ∑ j : ι₂, a i * b j * d (x i) (y j) ^ q) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym (y j) (x i)]; ring
    have hcross' :
        (∑ i : ι₁, ∑ j : ι₂, a i * (-b j) * d (x i) (y j) ^ q) =
          -(∑ i : ι₁, ∑ j : ι₂, a i * b j * d (x i) (y j) ^ q) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbb :
        (∑ j : ι₂, ∑ j' : ι₂, (-b j) * (-b j') * d (y j) (y j') ^ q) =
          ∑ j : ι₂, ∑ j' : ι₂, b j * b j' * d (y j) (y j') ^ q :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [hcross, hcross', hbb]
    ring
  rw [hform]
  ring

private lemma sum_symm_eq_two_mul_sum_Ioi {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] {f : ι → ι → ℝ} (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  classical
  have hpart (i : ι) :
      ∑ j, f i j =
        f i i + (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.univ.filter (· < i), f i j := by
    have hsplit : (Finset.univ : Finset ι) =
        insert i (Finset.Ioi i ∪ Finset.univ.filter (· < i)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj1 : i ∉ Finset.Ioi i ∪ Finset.univ.filter (· < i) := by
      simp
    have hdisj2 : Disjoint (Finset.Ioi i) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_Ioi.mp hj1).asymm (Finset.mem_filter.mp hj2).2
    calc ∑ j, f i j
        = ∑ j ∈ insert i (Finset.Ioi i ∪ Finset.univ.filter (· < i)), f i j :=
          Finset.sum_congr hsplit fun _ _ ↦ rfl
      _ = f i i + (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.univ.filter (· < i), f i j := by
          rw [Finset.sum_insert hdisj1, Finset.sum_union hdisj2]; ring
  simp_rw [hpart, hdiag, zero_add, Finset.sum_add_distrib]
  have hswap :
      (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
        ∑ j : ι, ∑ i ∈ Finset.Ioi j, f j i := by
    have hrewrite (i : ι) :
        (∑ j ∈ Finset.univ.filter (· < i), f i j) = ∑ j : ι, if j < i then f i j else 0 :=
      Finset.sum_filter (fun j ↦ j < i) (fun j ↦ f i j)
    have hrewrite' (j : ι) :
        (∑ i ∈ Finset.Ioi j, f j i) = ∑ i : ι, if j < i then f j i else 0 := by
      have hfil : Finset.Ioi j = Finset.univ.filter (j < ·) := by
        ext i; simp [Finset.mem_Ioi]
      rw [hfil, Finset.sum_filter]
    simp_rw [hrewrite, hrewrite']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hji
    · exact hsym i j
    · rfl
  rw [hswap]
  ring

/-- Ordered-pair (`<`) form of the bipartite generalized roundness identity on a pseudo-metric
space for `q ≠ 0`. -/
theorem negTypeForm_bipartite_gap_ordered {X ι₁ ι₂ : Type*} [PseudoMetricSpace X]
    [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    [LocallyFiniteOrderTop ι₁] [LocallyFiniteOrderTop ι₂]
    {q : ℝ} (hq : q ≠ 0) (x : ι₁ → X) (y : ι₂ → X) (a : ι₁ → ℝ) (b : ι₂ → ℝ) :
    (1 / 2 : ℝ) * (-negTypeForm dist q (Sum.elim x y) (Sum.elim a (-b))) =
      (∑ i, ∑ j, a i * b j * dist (x i) (y j) ^ q) -
        (∑ i, ∑ i' ∈ Finset.Ioi i, a i * a i' * dist (x i) (x i') ^ q) -
        (∑ j, ∑ j' ∈ Finset.Ioi j, b j * b j' * dist (y j) (y j') ^ q) := by
  have hbase := negTypeForm_bipartite_gap (d := (dist : X → X → ℝ))
    (fun u v ↦ dist_comm u v) q x y a b
  have h1 : (∑ i, ∑ i', a i * a i' * dist (x i) (x i') ^ q) =
      2 * ∑ i, ∑ i' ∈ Finset.Ioi i, a i * a i' * dist (x i) (x i') ^ q :=
    sum_symm_eq_two_mul_sum_Ioi (fun i i' ↦ by rw [dist_comm (x i) (x i')]; ring)
      (fun i ↦ by simp [Real.zero_rpow hq])
  have h2 : (∑ j, ∑ j', b j * b j' * dist (y j) (y j') ^ q) =
      2 * ∑ j, ∑ j' ∈ Finset.Ioi j, b j * b j' * dist (y j) (y j') ^ q :=
    sum_symm_eq_two_mul_sum_Ioi (fun j j' ↦ by rw [dist_comm (y j) (y j')]; ring)
      (fun j ↦ by simp [Real.zero_rpow hq])
  rw [hbase, h1, h2]
  ring

/-- Generalized roundness inequality for balanced bipartite weight blocks in a space with
`Metric.HasNegType`. -/
theorem HasNegType.bipartite_ineq {X ι₁ ι₂ : Type*} [PseudoMetricSpace X]
    [Fintype ι₁] [Fintype ι₂] {q : ℝ} (h : HasNegType X q)
    (x : ι₁ → X) (y : ι₂ → X) {a : ι₁ → ℝ} {b : ι₂ → ℝ} (hab : ∑ i, a i = ∑ j, b j) :
    (1 / 2 : ℝ) * (∑ i, ∑ i', a i * a i' * dist (x i) (x i') ^ q) +
        (1 / 2 : ℝ) * (∑ j, ∑ j', b j * b j' * dist (y j) (y j') ^ q) ≤
      ∑ i, ∑ j, a i * b j * dist (x i) (y j) ^ q := by
  have hsum : ∑ u : ι₁ ⊕ ι₂, Sum.elim a (-b) u = 0 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Finset.sum_neg_distrib]
    linarith
  have hnonpos := h.negTypeForm_nonpos (Sum.elim x y) hsum
  have hgap := negTypeForm_bipartite_gap (d := (dist : X → X → ℝ))
    (fun u v ↦ dist_comm u v) q x y a b
  linarith

/-- Ordered-pair generalized roundness inequality for balanced bipartite weight blocks in a space
with `Metric.HasNegType` for `q ≠ 0`. -/
theorem HasNegType.bipartite_ineq_ordered {X ι₁ ι₂ : Type*} [PseudoMetricSpace X]
    [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    [LocallyFiniteOrderTop ι₁] [LocallyFiniteOrderTop ι₂]
    {q : ℝ} (hq : q ≠ 0) (h : HasNegType X q)
    (x : ι₁ → X) (y : ι₂ → X) {a : ι₁ → ℝ} {b : ι₂ → ℝ} (hab : ∑ i, a i = ∑ j, b j) :
    (∑ i, ∑ i' ∈ Finset.Ioi i, a i * a i' * dist (x i) (x i') ^ q) +
        (∑ j, ∑ j' ∈ Finset.Ioi j, b j * b j' * dist (y j) (y j') ^ q) ≤
      ∑ i, ∑ j, a i * b j * dist (x i) (y j) ^ q := by
  have hsum : ∑ u : ι₁ ⊕ ι₂, Sum.elim a (-b) u = 0 := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Finset.sum_neg_distrib]
    linarith
  have hnonpos := h.negTypeForm_nonpos (Sum.elim x y) hsum
  have hgap := negTypeForm_bipartite_gap_ordered hq x y a b
  linarith

end Roundness

/-! ### Bernstein monotonicity and inner-product spaces -/

section SchoenbergMonotonicity

/-- Schoenberg monotonicity (1938): if a pseudo-metric space has `Metric.HasNegType X q₀` and
`0 < q ≤ q₀`, then it has `Metric.HasNegType X q`. -/
theorem HasNegType.mono {X : Type*} [PseudoMetricSpace X] {q q₀ : ℝ}
    (hq : 0 < q) (hq₀ : q ≤ q₀) (h : HasNegType X q₀) : HasNegType X q := by
  have hq₀_pos : 0 < q₀ := hq.trans_le hq₀
  have hs0 : 0 ≤ q / q₀ := div_nonneg hq.le hq₀_pos.le
  have hs1 : q / q₀ ≤ 1 := (div_le_one hq₀_pos).mpr hq₀
  have hbern : TauCeti.IsBernsteinFunction (fun t : ℝ ↦ t ^ (q / q₀)) :=
    TauCeti.isBernsteinFunction_rpow hs0 hs1
  rw [hasNegType_iff_isConditionallyNegDef] at h ⊢
  refine (hbern.isConditionallyNegDef_comp h fun x y ↦
    Real.rpow_nonneg dist_nonneg q₀).congr fun x y ↦ ?_
  rw [← Real.rpow_mul dist_nonneg, mul_div_cancel₀ _ hq₀_pos.ne']

/-- Every real inner-product space has `Metric.HasNegType` for every exponent `q ∈ (0, 2]`. -/
theorem HasNegType.of_innerProductSpace {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : ℝ} (hq₀ : 0 < q) (hq₂ : q ≤ 2) : HasNegType E q := by
  rw [hasNegType_iff_isConditionallyNegDef]
  exact (TauCeti.isConditionallyNegDef_norm_sub_rpow hq₀ hq₂).congr fun x y ↦ by
    rw [dist_eq_norm]

/-- The real line $\mathbb{R}$ has `Metric.HasNegType` for every exponent `q ∈ (0, 2]`. -/
theorem hasNegType_real {q : ℝ} (hq₀ : 0 < q) (hq₂ : q ≤ 2) : HasNegType ℝ q :=
  HasNegType.of_innerProductSpace hq₀ hq₂

end SchoenbergMonotonicity

/-! ### Copositive Schur closure -/

section CopositiveSchur

/-- Algebraic Schur-closure identity decomposing a quadratic form `∑ i j, c i * c j * S i j`
into a diagonal square sum, a pairwise difference-square sum, and off-diagonal Schur-margin
terms with `x i = c i * Real.sqrt (S i i)`. -/
theorem copositive_schur_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → ι → ℝ) (θ : ℝ) (c : ι → ℝ) (hdiag : ∀ i, 0 ≤ S i i) :
    ∑ i, ∑ j, c i * c j * S i j =
      (1 - ((Fintype.card ι : ℝ) - 1) * θ) * ∑ i, (c i * Real.sqrt (S i i)) ^ 2 +
        (θ / 2) * ∑ i, ∑ j, (c i * Real.sqrt (S i i) - c j * Real.sqrt (S j j)) ^ 2 +
        ∑ i, ∑ j, (if i = j then 0
          else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j))) := by
  let x : ι → ℝ := fun i ↦ c i * Real.sqrt (S i i)
  have hx_sq (i : ι) : x i ^ 2 = c i * c i * S i i := by
    dsimp only [x]
    rw [mul_pow, Real.sq_sqrt (hdiag i)]
    ring
  have hdiff :
      (∑ i, ∑ j, (x i - x j) ^ 2) =
        2 * (Fintype.card ι : ℝ) * (∑ i, x i ^ 2) - 2 * ∑ i, ∑ j, x i * x j := by
    have hexp (i j : ι) : (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * (x i * x j) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, ∑ _j : ι, x i ^ 2) = (Fintype.card ι : ℝ) * ∑ i : ι, x i ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : (∑ _i : ι, ∑ j : ι, x j ^ 2) = (Fintype.card ι : ℝ) * ∑ j : ι, x j ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : (∑ i : ι, ∑ j : ι, 2 * (x i * x j)) = 2 * ∑ i : ι, ∑ j : ι, x i * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h1, h2, h3]
    ring
  have hsplit_xy :
      ∑ i, ∑ j, x i * x j =
        (∑ i, x i ^ 2) + ∑ i, ∑ j, if i = j then 0 else x i * x j := by
    have hterm (i j : ι) : x i * x j = (if i = j then x i ^ 2 else 0) +
        (if i = j then 0 else x i * x j) := by
      split_ifs with h
      · subst h; ring
      · ring
    have hsum_eq :
        ∑ i, ∑ j, x i * x j =
          ∑ i, ∑ j, ((if i = j then x i ^ 2 else 0) + (if i = j then 0 else x i * x j)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    rw [hsum_eq]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hoff :
      (∑ i, ∑ j, if i = j then 0 else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j))) =
        (∑ i, ∑ j, if i = j then 0 else c i * c j * S i j) +
          θ * ∑ i, ∑ j, if i = j then 0 else x i * x j := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · ring
    · dsimp only [x]
      rw [Real.sqrt_mul (hdiag i)]
      ring
  have hsplit_S :
      ∑ i, ∑ j, c i * c j * S i j =
        (∑ i, x i ^ 2) + ∑ i, ∑ j, if i = j then 0 else c i * c j * S i j := by
    have hterm (i j : ι) : c i * c j * S i j =
        (if i = j then c i * c i * S i i else 0) + (if i = j then 0 else c i * c j * S i j) := by
      split_ifs with h
      · subst h; ring
      · ring
    have hsum_eq :
        ∑ i, ∑ j, c i * c j * S i j =
          ∑ i, ∑ j, ((if i = j then c i * c i * S i i else 0) +
            (if i = j then 0 else c i * c j * S i j)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    rw [hsum_eq]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hx_sq i]
  change ∑ i, ∑ j, c i * c j * S i j =
    (1 - ((Fintype.card ι : ℝ) - 1) * θ) * ∑ i, x i ^ 2 +
      (θ / 2) * ∑ i, ∑ j, (x i - x j) ^ 2 +
      ∑ i, ∑ j, (if i = j then 0 else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j)))
  rw [hdiff, hsplit_xy, hoff, hsplit_S]
  ring

/-- Copositive Schur-closure criterion: if `0 ≤ S i i`, `S i j ≥ -θ * √(S i i * S j j)` off the
diagonal for `0 ≤ θ` with `(card ι - 1) * θ ≤ 1`, then `S` is copositive on the nonnegative
orthant. -/
theorem copositive_of_schur_bound {ι : Type*} [Fintype ι]
    {S : ι → ι → ℝ} {θ : ℝ} (hdiag : ∀ i, 0 ≤ S i i)
    (hoff : ∀ i j, i ≠ j → -θ * Real.sqrt (S i i * S j j) ≤ S i j)
    (hθ : 0 ≤ θ) (hrθ : ((Fintype.card ι : ℝ) - 1) * θ ≤ 1)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ ∑ i, ∑ j, c i * c j * S i j := by
  classical
  rw [copositive_schur_identity S θ c hdiag]
  have h1 : 0 ≤ (1 - ((Fintype.card ι : ℝ) - 1) * θ) * ∑ i, (c i * Real.sqrt (S i i)) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hrθ) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (θ / 2) * ∑ i, ∑ j, (c i * Real.sqrt (S i i) - c j * Real.sqrt (S j j)) ^ 2 :=
    mul_nonneg (div_nonneg hθ zero_le_two)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have h3 : 0 ≤ ∑ i, ∑ j, (if i = j then 0
      else c i * c j * (S i j + θ * Real.sqrt (S i i * S j j))) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hij
    · exact le_rfl
    · refine mul_nonneg (mul_nonneg (hc i) (hc j)) ?_
      linarith [hoff i j hij]
  linarith

end CopositiveSchur

/-! ### Universal Ptolemaic negative-type exponent $P(m)$ -/

section UniversalExponent

/-- The set of positive exponents `q > 0` for which every Ptolemaic metric space of cardinality
`m` has `Metric.HasNegType X q`. -/
def ptolemaicNegTypeExpSet (m : ℕ) : Set ℝ :=
  { q : ℝ | 0 < q ∧ ∀ (X : Type) [Fintype X] [MetricSpace X] [IsPtolemaic X],
    Fintype.card X = m → HasNegType X q }

/-- Definitional unfolding of `Metric.ptolemaicNegTypeExpSet`. -/
theorem ptolemaicNegTypeExpSet_def (m : ℕ) :
    ptolemaicNegTypeExpSet m =
      { q : ℝ | 0 < q ∧ ∀ (X : Type) [Fintype X] [MetricSpace X] [IsPtolemaic X],
        Fintype.card X = m → HasNegType X q } := by
  rfl

/-- Membership characterization for `Metric.ptolemaicNegTypeExpSet`. -/
@[simp, grind =]
theorem mem_ptolemaicNegTypeExpSet_iff {m : ℕ} {q : ℝ} :
    q ∈ ptolemaicNegTypeExpSet m ↔
      0 < q ∧ ∀ (X : Type) [Fintype X] [MetricSpace X] [IsPtolemaic X],
        Fintype.card X = m → HasNegType X q := by
  rfl

/-- The universal Ptolemaic negative-type exponent $P(m)$: the supremum of all exponents `q > 0`
at which every $m$-point Ptolemaic metric space has $q$-negative type. -/
noncomputable def universalPtolemaicNegTypeExp (m : ℕ) : ℝ :=
  sSup (ptolemaicNegTypeExpSet m)

/-- Definitional unfolding of `Metric.universalPtolemaicNegTypeExp`. -/
theorem universalPtolemaicNegTypeExp_def (m : ℕ) :
    universalPtolemaicNegTypeExp m = sSup (ptolemaicNegTypeExpSet m) := by
  rfl

/-- Universe-polymorphic transfer of `Metric.ptolemaicNegTypeExpSet` membership to an arbitrary
`m`-point Ptolemaic metric space `X : Type*`. -/
theorem hasNegType_of_mem_ptolemaicNegTypeExpSet {m : ℕ} {q : ℝ}
    (hq : q ∈ ptolemaicNegTypeExpSet m) {X : Type*} [Fintype X] [MetricSpace X]
    [IsPtolemaic X] (hcard : Fintype.card X = m) : HasNegType X q := by
  let e : X ≃ Fin m := (Fintype.equivFin X).trans (finCongr hcard)
  let inst : MetricSpace (Fin m) := MetricSpace.induced e.symm e.symm.injective inferInstance
  let eIso : X ≃ᵢ Fin m :=
    { toEquiv := e
      isometry_toFun := fun x y ↦ by
        simp only [edist_dist]
        congr 1
        change @dist (Fin m) inst.toDist (e x) (e y) = dist x y
        change dist (e.symm (e x)) (e.symm (e y)) = dist x y
        simp }
  have hptol : @IsPtolemaic (Fin m) inst.toPseudoMetricSpace :=
    @IsPtolemaic.of_isometryEquiv X (Fin m) inferInstance inst.toPseudoMetricSpace eIso
      inferInstance
  have hneg : @HasNegType (Fin m) inst.toPseudoMetricSpace q :=
    hq.2 (Fin m) (Fintype.card_fin m)
  exact @HasNegType.of_isometryEquiv (Fin m) X inst.toPseudoMetricSpace inferInstance
    eIso.symm q hneg

/-- For `1 ≤ m₁ ≤ m₂`, `Metric.ptolemaicNegTypeExpSet` is antitone in the cardinality. -/
theorem ptolemaicNegTypeExpSet_antitone {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ptolemaicNegTypeExpSet m₂ ⊆ ptolemaicNegTypeExpSet m₁ := by
  intro q hq
  refine ⟨hq.1, fun X _ _ _ hcard ↦ ?_⟩
  have h1X : 1 ≤ Fintype.card X := hcard.symm ▸ h1
  have hmX : Fintype.card X ≤ m₂ := hcard.symm ▸ hm
  obtain ⟨inst, hptol, f, hf⟩ := IsPtolemaic.exists_isometry_card_eq h1X hmX
  have hneg : @HasNegType (Fin m₂) inst.toPseudoMetricSpace q :=
    @hq.2 (Fin m₂) inferInstance inst hptol (Fintype.card_fin m₂)
  exact @HasNegType.of_isometry X (Fin m₂) inferInstance inst.toPseudoMetricSpace f hf q hneg

/-- Downward closure in the exponent on `Metric.ptolemaicNegTypeExpSet`. -/
theorem ptolemaicNegTypeExpSet_mono_exponent {m : ℕ} {q q₀ : ℝ}
    (hq : 0 < q) (hq₀ : q ≤ q₀) (h : q₀ ∈ ptolemaicNegTypeExpSet m) :
    q ∈ ptolemaicNegTypeExpSet m :=
  ⟨hq, fun X _ _ _ hcard ↦ (h.2 X hcard).mono hq hq₀⟩

/-- Every exponent in `Metric.ptolemaicNegTypeExpSet m` for `3 ≤ m` is at most `2`, proved by
testing `{0, 1, 2}` in the real line with weights `(1, -2, 1)`. -/
theorem le_two_of_mem_ptolemaicNegTypeExpSet {m : ℕ} (hm : 3 ≤ m) {q : ℝ}
    (hq : q ∈ ptolemaicNegTypeExpSet m) : q ≤ 2 := by
  let f : Fin m → ℝ := fun i ↦ (i.val : ℝ)
  have hf_inj : Function.Injective f := fun i j h ↦ Fin.ext (Nat.cast_injective h)
  let inst : MetricSpace (Fin m) := MetricSpace.induced f hf_inj inferInstance
  have hf_iso : @Isometry (Fin m) ℝ inst.toPseudoEMetricSpace inferInstance f :=
    fun i j ↦ rfl
  have hptol : @IsPtolemaic (Fin m) inst.toPseudoMetricSpace :=
    @Isometry.isPtolemaic (Fin m) ℝ inst.toPseudoMetricSpace inferInstance f hf_iso
      isPtolemaic_real
  have hneg : @HasNegType (Fin m) inst.toPseudoMetricSpace q :=
    @hq.2 (Fin m) inferInstance inst hptol (Fintype.card_fin m)
  let p₀ : Fin m := ⟨0, by omega⟩
  let p₁ : Fin m := ⟨1, by omega⟩
  let p₂ : Fin m := ⟨2, by omega⟩
  let c : Fin m → ℝ := fun i ↦
    (if i = p₀ then 1 else 0) + (if i = p₁ then -2 else 0) + (if i = p₂ then 1 else 0)
  have hc_sum : ∑ i : Fin m, c i = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  have hnonpos := @HasNegType.negTypeForm_nonpos (Fin m) (Fin m) inst.toPseudoMetricSpace _ q
    hneg id c hc_sum
  have hlin (g : Fin m → ℝ) : ∑ i : Fin m, c i * g i = g p₀ - 2 * g p₁ + g p₂ := by
    simp only [c, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hform :
      @negTypeForm (Fin m) (Fin m) _ (@dist (Fin m) inst.toDist) q id c =
        2 * ((2 : ℝ) ^ q - 4) := by
    simp only [negTypeForm_def, id_eq]
    have houter (i : Fin m) :
        ∑ j : Fin m, c i * c j * (@dist (Fin m) inst.toDist i j) ^ q =
          c i * ∑ j : Fin m, c j * (@dist (Fin m) inst.toDist i j) ^ q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [houter, hlin]
    have hd (i j : Fin m) :
        @dist (Fin m) inst.toDist i j = |(i.val : ℝ) - (j.val : ℝ)| :=
      Real.dist_eq (i.val : ℝ) (j.val : ℝ)
    have hdiag (i : Fin m) : (@dist (Fin m) inst.toDist i i) ^ q = 0 := by
      rw [hd]
      simp [Real.zero_rpow hq.1.ne']
    have hd01 : (@dist (Fin m) inst.toDist p₀ p₁) ^ q = 1 := by simp [hd, p₀, p₁]
    have hd10 : (@dist (Fin m) inst.toDist p₁ p₀) ^ q = 1 := by
      rw [hd]; norm_num [p₀, p₁]
    have hd12 : (@dist (Fin m) inst.toDist p₁ p₂) ^ q = 1 := by
      rw [hd]; norm_num [p₁, p₂]
    have hd21 : (@dist (Fin m) inst.toDist p₂ p₁) ^ q = 1 := by
      rw [hd]; norm_num [p₁, p₂]
    have hd02 : (@dist (Fin m) inst.toDist p₀ p₂) ^ q = (2 : ℝ) ^ q := by
      rw [hd]; norm_num [p₀, p₂]
    have hd20 : (@dist (Fin m) inst.toDist p₂ p₀) ^ q = (2 : ℝ) ^ q := by
      rw [hd]; norm_num [p₀, p₂]
    rw [hdiag p₀, hdiag p₁, hdiag p₂, hd01, hd10, hd12, hd21, hd02, hd20]
    ring
  rw [hform] at hnonpos
  have hle : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num; linarith
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp hle

/-- For `3 ≤ m`, `Metric.ptolemaicNegTypeExpSet m` is bounded above by `2`. -/
theorem ptolemaicNegTypeExpSet_bddAbove {m : ℕ} (hm : 3 ≤ m) :
    BddAbove (ptolemaicNegTypeExpSet m) :=
  ⟨2, fun _ hq ↦ le_two_of_mem_ptolemaicNegTypeExpSet hm hq⟩

/-- Nonnegativity of `Metric.universalPtolemaicNegTypeExp m` for all `m : ℕ`. -/
theorem universalPtolemaicNegTypeExp_nonneg (m : ℕ) :
    0 ≤ universalPtolemaicNegTypeExp m := by
  by_cases hne : (ptolemaicNegTypeExpSet m).Nonempty
  · by_cases hbdd : BddAbove (ptolemaicNegTypeExpSet m)
    · obtain ⟨q, hq⟩ := hne
      exact hq.1.le.trans (le_csSup hbdd hq)
    · simp [universalPtolemaicNegTypeExp_def, Real.sSup_of_not_bddAbove hbdd]
  · simp [universalPtolemaicNegTypeExp_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- For `3 ≤ m`, `Metric.universalPtolemaicNegTypeExp m ≤ 2`. -/
theorem universalPtolemaicNegTypeExp_le_two {m : ℕ} (hm : 3 ≤ m) :
    universalPtolemaicNegTypeExp m ≤ 2 := by
  by_cases hne : (ptolemaicNegTypeExpSet m).Nonempty
  · exact csSup_le hne fun _ hq ↦ le_two_of_mem_ptolemaicNegTypeExpSet hm hq
  · rw [universalPtolemaicNegTypeExp_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- Antitonicity of `Metric.universalPtolemaicNegTypeExp` for `3 ≤ m₁ ≤ m₂`. -/
theorem universalPtolemaicNegTypeExp_antitone {m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (hm : m₁ ≤ m₂) :
    universalPtolemaicNegTypeExp m₂ ≤ universalPtolemaicNegTypeExp m₁ := by
  by_cases hne : (ptolemaicNegTypeExpSet m₂).Nonempty
  · exact csSup_le_csSup (ptolemaicNegTypeExpSet_bddAbove h1) hne
      (ptolemaicNegTypeExpSet_antitone (by omega) hm)
  · rw [universalPtolemaicNegTypeExp_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact universalPtolemaicNegTypeExp_nonneg m₁

/-- Every exponent `0 < q < Metric.universalPtolemaicNegTypeExp m` belongs to
`Metric.ptolemaicNegTypeExpSet m` when `3 ≤ m`. -/
theorem mem_ptolemaicNegTypeExpSet_of_lt {m : ℕ} (hm : 3 ≤ m) {q : ℝ} (hq : 0 < q)
    (hqt : q < universalPtolemaicNegTypeExp m) : q ∈ ptolemaicNegTypeExpSet m := by
  have hne : (ptolemaicNegTypeExpSet m).Nonempty := by
    by_contra hemp
    rw [universalPtolemaicNegTypeExp_def, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
      at hqt
    linarith
  obtain ⟨q₀, hq₀_mem, hq₀_lt⟩ := (lt_csSup_iff (ptolemaicNegTypeExpSet_bddAbove hm) hne).mp hqt
  exact ptolemaicNegTypeExpSet_mono_exponent hq hq₀_lt.le hq₀_mem

/-- Every `m`-point Ptolemaic metric space (`3 ≤ m`) has `Metric.HasNegType X q` whenever
`0 < q < Metric.universalPtolemaicNegTypeExp m`. -/
theorem hasNegType_of_lt_universalPtolemaicNegTypeExp {m : ℕ} (hm : 3 ≤ m) {q : ℝ}
    (hq : 0 < q) (hqt : q < universalPtolemaicNegTypeExp m) {X : Type*} [Fintype X]
    [MetricSpace X] [IsPtolemaic X] (hcard : Fintype.card X = m) : HasNegType X q :=
  hasNegType_of_mem_ptolemaicNegTypeExpSet (mem_ptolemaicNegTypeExpSet_of_lt hm hq hqt) hcard

end UniversalExponent

/-! ### Three-point negative type and $P(3) = 2$ -/

section ThreePoint

private lemma three_point_quadratic_nonneg {a b c w₀ w₁ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a ≤ b + c) (hbca : b ≤ a + c) (hcab : c ≤ a + b) :
    0 ≤ b ^ 2 * w₀ ^ 2 + (a ^ 2 + b ^ 2 - c ^ 2) * w₀ * w₁ + a ^ 2 * w₁ ^ 2 := by
  by_cases hb0 : b = 0
  · subst hb0
    have hac : a = c := le_antisymm (by linarith) (by linarith)
    subst hac
    nlinarith [sq_nonneg (a * w₁)]
  · have hpos : 0 < 4 * b ^ 2 := by positivity
    have hid :
        4 * b ^ 2 * (b ^ 2 * w₀ ^ 2 + (a ^ 2 + b ^ 2 - c ^ 2) * w₀ * w₁ + a ^ 2 * w₁ ^ 2) =
          (2 * b ^ 2 * w₀ + (a ^ 2 + b ^ 2 - c ^ 2) * w₁) ^ 2 +
            (c - a + b) * (c + a - b) * (a + b - c) * (a + b + c) * w₁ ^ 2 := by
      ring
    have hf1 : 0 ≤ c - a + b := by linarith
    have hf2 : 0 ≤ c + a - b := by linarith
    have hf3 : 0 ≤ a + b - c := by linarith
    have hf4 : 0 ≤ a + b + c := by linarith
    have hprod : 0 ≤ 4 * b ^ 2 *
        (b ^ 2 * w₀ ^ 2 + (a ^ 2 + b ^ 2 - c ^ 2) * w₀ * w₁ + a ^ 2 * w₁ ^ 2) := by
      rw [hid]
      positivity
    exact nonneg_of_mul_nonneg_right hprod hpos

/-- Every finite pseudo-metric space of cardinality at most `3` has `Metric.HasNegType X q` for
every exponent `q ∈ (0, 2]`. -/
theorem card_le_three_hasNegType {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 3) {q : ℝ} (hq₀ : 0 < q) (hq₂ : q ≤ 2) : HasNegType X q := by
  rw [hasNegType_iff_forall_fintype]
  intro c hc
  by_cases hsub : Fintype.card X ≤ 1
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hsub
    exact (HasNegType.of_subsingleton (X := X) (q := q)).negTypeForm_nonpos id hc
  have hcard_ge2 : 2 ≤ Fintype.card X := by omega
  by_cases hcard2 : Fintype.card X = 2
  · let e : Fin 2 ≃ X := ((Fintype.equivFin X).trans (finCongr hcard2)).symm
    have hc' : c (e 0) + c (e 1) = 0 := by
      have := Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl
      rw [hc, Fin.sum_univ_two] at this
      exact this
    have heq : negTypeFormSelf X q c =
        ∑ i : Fin 2, ∑ j : Fin 2, c (e i) * c (e j) * dist (e i) (e j) ^ q := by
      simp only [negTypeFormSelf_def]
      refine (Fintype.sum_equiv e _ (fun u ↦ ∑ v, c u * c v * dist u v ^ q) fun i ↦ ?_).symm
      exact Fintype.sum_equiv e _ (fun v ↦ c (e i) * c v * dist (e i) v ^ q) fun _ ↦ rfl
    rw [heq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, dist_self, Real.zero_rpow hq₀.ne', mul_zero, zero_add, add_zero,
      dist_comm (e 1) (e 0)]
    have hce1 : c (e 1) = -c (e 0) := by linarith
    rw [hce1]
    have hnn : 0 ≤ dist (e 0) (e 1) ^ q := Real.rpow_nonneg dist_nonneg q
    nlinarith [sq_nonneg (c (e 0))]
  · have hcard3 : Fintype.card X = 3 := by omega
    let e : Fin 3 ≃ X := ((Fintype.equivFin X).trans (finCongr hcard3)).symm
    have hc' : c (e 0) + c (e 1) + c (e 2) = 0 := by
      have := Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl
      rw [hc, Fin.sum_univ_three] at this
      linarith
    have heq : negTypeFormSelf X q c =
        ∑ i : Fin 3, ∑ j : Fin 3, c (e i) * c (e j) * dist (e i) (e j) ^ q := by
      simp only [negTypeFormSelf_def]
      refine (Fintype.sum_equiv e _ (fun u ↦ ∑ v, c u * c v * dist u v ^ q) fun i ↦ ?_).symm
      exact Fintype.sum_equiv e _ (fun v ↦ c (e i) * c v * dist (e i) v ^ q) fun _ ↦ rfl
    let p : ℝ := q / 2
    have hp₀ : 0 ≤ p := by dsimp [p]; linarith
    have hp₁ : p ≤ 1 := by dsimp [p]; linarith
    let a : ℝ := dist (e 1) (e 2) ^ p
    let b : ℝ := dist (e 0) (e 2) ^ p
    let d01 : ℝ := dist (e 0) (e 1) ^ p
    have ha : 0 ≤ a := Real.rpow_nonneg dist_nonneg p
    have hb : 0 ≤ b := Real.rpow_nonneg dist_nonneg p
    have hd01 : 0 ≤ d01 := Real.rpow_nonneg dist_nonneg p
    have htri (u v w : X) : dist u w ^ p ≤ dist u v ^ p + dist v w ^ p :=
      (Real.rpow_le_rpow dist_nonneg (dist_triangle u v w) hp₀).trans
        (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hp₀ hp₁)
    have habc : a ≤ b + d01 := by
      simpa only [a, b, d01, dist_comm (e 1) (e 0), add_comm] using htri (e 1) (e 0) (e 2)
    have hbca : b ≤ a + d01 := by
      simpa only [a, b, d01, add_comm] using htri (e 0) (e 1) (e 2)
    have hcab : d01 ≤ a + b := by
      simpa only [a, b, d01, dist_comm (e 2) (e 1), add_comm] using htri (e 0) (e 2) (e 1)
    have hsq (u v : X) : dist u v ^ q = (dist u v ^ p) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul dist_nonneg]
      congr 1
      dsimp [p]
      ring
    have hquad := three_point_quadratic_nonneg ha hb hd01 habc hbca hcab
      (w₀ := c (e 0)) (w₁ := c (e 1))
    have hc2 : c (e 2) = -(c (e 0) + c (e 1)) := by linarith
    rw [heq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, dist_self, Real.zero_rpow hq₀.ne', mul_zero, zero_add,
      add_zero, dist_comm (e 1) (e 0), dist_comm (e 2) (e 0), dist_comm (e 2) (e 1)]
    rw [hsq (e 0) (e 1), hsq (e 0) (e 2), hsq (e 1) (e 2), hc2]
    change 0 ≥ _
    nlinarith

/-- Every `3`-point pseudo-metric space has `Metric.HasNegType X q` for `q ∈ (0, 2]`. -/
theorem three_point_hasNegType {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (hcard : Fintype.card X = 3) {q : ℝ} (hq₀ : 0 < q) (hq₂ : q ≤ 2) : HasNegType X q :=
  card_le_three_hasNegType hcard.le hq₀ hq₂

/-- The universal Ptolemaic negative-type exponent at cardinality `3` equals `2`: $P(3) = 2$. -/
theorem universalPtolemaicNegTypeExp_three : universalPtolemaicNegTypeExp 3 = 2 := by
  have h2 : (2 : ℝ) ∈ ptolemaicNegTypeExpSet 3 :=
    ⟨zero_lt_two, fun _ _ _ _ hcard ↦ three_point_hasNegType hcard zero_lt_two le_rfl⟩
  exact le_antisymm (universalPtolemaicNegTypeExp_le_two le_rfl)
    (le_csSup (ptolemaicNegTypeExpSet_bddAbove le_rfl) h2)

end ThreePoint

/-! ### Complete split graph obstruction and asymptotic decay -/

section CompleteSplitObstruction

/-- Balanced test weight vector on the complete split space `Metric.CompleteSplit p r`: `1 / p`
on the clique `Fin p` and `-(1 / r)` on the independent set `Fin r`. -/
noncomputable def completeSplitWeights (p r : ℕ) (u : CompleteSplit p r) : ℝ :=
  match u.toSum with
  | Sum.inl _ => (1 : ℝ) / p
  | Sum.inr _ => -((1 : ℝ) / r)

/-- Definitional unfolding of `Metric.completeSplitWeights`. -/
theorem completeSplitWeights_def (p r : ℕ) (u : CompleteSplit p r) :
    completeSplitWeights p r u =
      match u.toSum with | Sum.inl _ => (1 : ℝ) / p | Sum.inr _ => -((1 : ℝ) / r) := by
  rfl

/-- Evaluation of `Metric.completeSplitWeights` on a clique vertex. -/
@[simp, grind =]
theorem completeSplitWeights_inl (p r : ℕ) (i : Fin p) :
    completeSplitWeights p r (CompleteSplit.mk (Sum.inl i)) = (1 : ℝ) / p := by
  rfl

/-- Evaluation of `Metric.completeSplitWeights` on an independent-set vertex. -/
@[simp, grind =]
theorem completeSplitWeights_inr (p r : ℕ) (j : Fin r) :
    completeSplitWeights p r (CompleteSplit.mk (Sum.inr j)) = -((1 : ℝ) / r) := by
  rfl

/-- `Metric.completeSplitWeights p r` has total weight `0` whenever `1 ≤ p` and `1 ≤ r`. -/
theorem sum_completeSplitWeights {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∑ u : CompleteSplit p r, completeSplitWeights p r u = 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [(Fintype.sum_equiv (completeSplitEquiv p r).symm
    (fun s ↦ completeSplitWeights p r ((completeSplitEquiv p r).symm s))
    (completeSplitWeights p r) fun _ ↦ rfl).symm]
  simp only [Fintype.sum_sum_type, completeSplitEquiv_symm_apply, completeSplitWeights_inl,
    completeSplitWeights_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hp0, hr0]
  ring

/-- Exact formula for `Metric.negTypeFormSelf` on `Metric.CompleteSplit p r` evaluated at
`Metric.completeSplitWeights p r` for `q ≠ 0`. -/
theorem completeSplit_negTypeForm_weights {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {q : ℝ} (hq : q ≠ 0) :
    negTypeFormSelf (CompleteSplit p r) q (completeSplitWeights p r) =
      ((r : ℝ) - 1) / r * (2 : ℝ) ^ q - ((p : ℝ) + 1) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  let e : Fin p ⊕ Fin r ≃ CompleteSplit p r := (completeSplitEquiv p r).symm
  have hsum_eq : negTypeFormSelf (CompleteSplit p r) q (completeSplitWeights p r) =
      ∑ s : Fin p ⊕ Fin r, ∑ t : Fin p ⊕ Fin r,
        completeSplitWeights p r (e s) * completeSplitWeights p r (e t) *
          dist (e s) (e t) ^ q := by
    simp only [negTypeFormSelf_def]
    refine (Fintype.sum_equiv e _ (fun u ↦ ∑ v, completeSplitWeights p r u *
      completeSplitWeights p r v * dist u v ^ q) fun s ↦ ?_).symm
    exact Fintype.sum_equiv e _ (fun v ↦ completeSplitWeights p r (e s) *
      completeSplitWeights p r v * dist (e s) v ^ q) fun _ ↦ rfl
  rw [hsum_eq]
  simp only [e, Fintype.sum_sum_type, completeSplitEquiv_symm_apply, completeSplitWeights_inl,
    completeSplitWeights_inr, dist_completeSplit, completeSplitDist_inl_inl,
    completeSplitDist_inl_inr, completeSplitDist_inr_inl, completeSplitDist_inr_inr,
    Real.one_rpow, Finset.sum_add_distrib]
  have h11 : (∑ i : Fin p, ∑ i' : Fin p,
      ((1 : ℝ) / p) * ((1 : ℝ) / p) * (if i = i' then (0 : ℝ) else 1) ^ q) =
        ((p : ℝ) - 1) / p := by
    have hinner (i : Fin p) :
        (∑ i' : Fin p, ((1 : ℝ) / p) * ((1 : ℝ) / p) * (if i = i' then (0 : ℝ) else 1) ^ q) =
          ((1 : ℝ) / p) * ((1 : ℝ) / p) * ((p : ℝ) - 1) := by
      have hterm (i' : Fin p) :
          ((1 : ℝ) / p) * ((1 : ℝ) / p) * (if i = i' then (0 : ℝ) else 1) ^ q =
            ((1 : ℝ) / p) * ((1 : ℝ) / p) * (1 - if i' = i then (1 : ℝ) else 0) := by
        by_cases hii : i = i'
        · subst hii; simp [Real.zero_rpow hq]
        · have hii' : i' ≠ i := Ne.symm hii
          simp [hii, hii']
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp0]
  have h12 : (∑ _i : Fin p, ∑ _j : Fin r,
      ((1 : ℝ) / p) * -((1 : ℝ) / r) * (1 : ℝ)) = -1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp0, hr0]
  have h21 : (∑ _j : Fin r, ∑ _i : Fin p,
      -((1 : ℝ) / r) * ((1 : ℝ) / p) * (1 : ℝ)) = -1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp0, hr0]
  have h22 : (∑ j : Fin r, ∑ j' : Fin r,
      -((1 : ℝ) / r) * -((1 : ℝ) / r) * (if j = j' then (0 : ℝ) else 2) ^ q) =
        ((r : ℝ) - 1) / r * (2 : ℝ) ^ q := by
    have hinner (j : Fin r) :
        (∑ j' : Fin r, -((1 : ℝ) / r) * -((1 : ℝ) / r) * (if j = j' then (0 : ℝ) else 2) ^ q) =
          ((1 : ℝ) / r) * ((1 : ℝ) / r) * ((2 : ℝ) ^ q * ((r : ℝ) - 1)) := by
      have hterm (j' : Fin r) :
          -((1 : ℝ) / r) * -((1 : ℝ) / r) * (if j = j' then (0 : ℝ) else 2) ^ q =
            ((1 : ℝ) / r) * ((1 : ℝ) / r) * ((2 : ℝ) ^ q *
              (1 - if j' = j then (1 : ℝ) else 0)) := by
        by_cases hjj : j = j'
        · subst hjj; simp [Real.zero_rpow hq]
        · have hjj' : j' ≠ j := Ne.symm hjj
          simp [hjj, hjj']
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr0]
  rw [h11, h12, h21, h22]
  field_simp [hp0, hr0]
  ring

private lemma one_lt_completeSplit_ratio {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    1 < ((p : ℝ) + 1) * r / (p * (r - 1)) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [one_lt_div (mul_pos hp_pos hr1_pos)]
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-- Whenever $p \ge 1$, $r \ge 2$, and $q > \log_2\bigl((p + 1)r / (p(r - 1))\bigr)$, the
complete split Ptolemaic space $CS(p, r)$ fails to have $q$-negative type. -/
theorem not_hasNegType_completeSplit_of_gt {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) {q : ℝ}
    (hq : Real.logb 2 (((p : ℝ) + 1) * r / (p * (r - 1))) < q) :
    ¬ HasNegType (CompleteSplit p r) q := by
  intro hneg
  let A : ℝ := ((p : ℝ) + 1) * r / (p * (r - 1))
  have hA1 : 1 < A := one_lt_completeSplit_ratio hp hr
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hlog_pos : 0 < Real.logb 2 A := Real.logb_pos one_lt_two hA1
  have hq0 : 0 < q := hlog_pos.trans hq
  have hpow : A < (2 : ℝ) ^ q := by
    calc A = (2 : ℝ) ^ (Real.logb 2 A) := (Real.rpow_logb zero_lt_two (by norm_num) hA0).symm
      _ < (2 : ℝ) ^ q := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq
  have hform := completeSplit_negTypeForm_weights hp (by omega : 1 ≤ r) hq0.ne'
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpos_form : 0 < negTypeFormSelf (CompleteSplit p r) q (completeSplitWeights p r) := by
    rw [hform]
    have hmul : ((r : ℝ) - 1) / r * A = ((p : ℝ) + 1) / p := by
      dsimp only [A]
      field_simp [hp_pos.ne', hr_pos.ne', hr1_pos.ne']
    nlinarith [div_pos hr1_pos hr_pos]
  have hnonpos :=
    (hasNegType_iff_forall_fintype.mp hneg) _ (sum_completeSplitWeights hp (by omega))
  linarith

/-- Upper bound on the universal Ptolemaic negative-type exponent from complete split spaces:
$P(p + r) \le \log_2\bigl((p + 1)r / (p(r - 1))\bigr)$ for $p \ge 1$ and $r \ge 2$. -/
theorem universalPtolemaicNegTypeExp_le_logb_completeSplit {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    universalPtolemaicNegTypeExp (p + r) ≤
      Real.logb 2 (((p : ℝ) + 1) * r / (p * (r - 1))) := by
  have hA1 : 1 < ((p : ℝ) + 1) * r / (p * (r - 1)) := one_lt_completeSplit_ratio hp hr
  have hlog_pos : 0 < Real.logb 2 (((p : ℝ) + 1) * r / (p * (r - 1))) :=
    Real.logb_pos one_lt_two hA1
  by_cases hne : (ptolemaicNegTypeExpSet (p + r)).Nonempty
  · refine csSup_le hne fun q hq ↦ ?_
    by_contra hgt
    push Not at hgt
    exact not_hasNegType_completeSplit_of_gt hp hr hgt
      (hq.2 (CompleteSplit p r) (card_completeSplit p r))
  · rw [universalPtolemaicNegTypeExp_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hlog_pos.le

/-- At $m = 4$, $P(4) \le \log_2 3$. -/
theorem universalPtolemaicNegTypeExp_four_le :
    universalPtolemaicNegTypeExp 4 ≤ Real.logb 2 3 := by
  have h := universalPtolemaicNegTypeExp_le_logb_completeSplit (p := 1) (r := 3) le_rfl (by omega)
  norm_num at h
  exact h

/-- At $m = 6$, $P(6) \le 1$. -/
theorem universalPtolemaicNegTypeExp_six_le_one :
    universalPtolemaicNegTypeExp 6 ≤ 1 := by
  have h := universalPtolemaicNegTypeExp_le_logb_completeSplit (p := 3) (r := 3) (by omega)
    (by omega)
  norm_num at h
  simpa only [Real.logb_self_eq_one one_lt_two] using h

/-- As $m \to \infty$, the universal Ptolemaic negative-type exponent converges to $0$:
$\lim_{m \to \infty} P(m) = 0$. -/
theorem tendsto_universalPtolemaicNegTypeExp_atTop :
    Filter.Tendsto universalPtolemaicNegTypeExp Filter.atTop (nhds 0) := by
  have hhalf : Filter.Tendsto (fun m : ℕ ↦ m / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
  have hrat_nat :
      Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) - 1)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    have hden : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (k : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have hdiv :
        Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) + 1 / (k : ℝ)) / ((1 : ℝ) - 1 / (k : ℝ)))
          Filter.atTop (nhds 1) := by
      simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp [hk_ne, hk1_ne]
  have hrat :
      Filter.Tendsto (fun m : ℕ ↦ (((m / 2 : ℕ) : ℝ) + 1) / (((m / 2 : ℕ) : ℝ) - 1))
        Filter.atTop (nhds 1) :=
    hrat_nat.comp hhalf
  have hlog :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.logb 2 ((((m / 2 : ℕ) : ℝ) + 1) / (((m / 2 : ℕ) : ℝ) - 1)))
        Filter.atTop (nhds 0) := by
    have hlog_at : ContinuousAt (fun t : ℝ ↦ Real.log t / Real.log 2) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const (Real.log 2)
    have htend := hlog_at.tendsto.comp hrat
    simpa only [Function.comp_def, Real.log_div_log, Real.log_one, zero_div] using htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (Filter.Eventually.of_forall universalPtolemaicNegTypeExp_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with m hm
  have h2n_le : m / 2 + m / 2 ≤ m := by omega
  have h3_le : 3 ≤ m / 2 + m / 2 := by omega
  have h1 : 1 ≤ m / 2 := by omega
  have h2 : 2 ≤ m / 2 := by omega
  have hant := universalPtolemaicNegTypeExp_antitone h3_le h2n_le
  have hcs := universalPtolemaicNegTypeExp_le_logb_completeSplit h1 h2
  have hn_pos : (((m / 2 : ℕ) : ℝ) ≠ 0) := by positivity
  have hrat_eq :
      ((((m / 2 : ℕ) : ℝ) + 1) * ((m / 2 : ℕ) : ℝ)) /
          (((m / 2 : ℕ) : ℝ) * (((m / 2 : ℕ) : ℝ) - 1)) =
        (((m / 2 : ℕ) : ℝ) + 1) / (((m / 2 : ℕ) : ℝ) - 1) := by
    field_simp [hn_pos]
  rw [hrat_eq] at hcs
  exact hant.trans hcs

end CompleteSplitObstruction

end Metric
