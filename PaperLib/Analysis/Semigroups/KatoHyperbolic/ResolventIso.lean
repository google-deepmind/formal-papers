module

public import PaperLib.Analysis.Semigroups.EvolutionFamily
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Semigroups.Generator.Invariance

/-!
# Graph-Space Resolvent Isomorphism and Intertwining Perturbations

Graph-space functional-analytic tools for Kato's hyperbolic evolution-family construction on a
real Hilbert space `H` with constant generator domain `GraphSpace (A 0)`:

* Every `C₀`-semigroup in a Kato-stable family inherits the stability growth bound `(m, C)`.
* For a closed operator `A` sharing the domain of a closed reference operator `A₀`, the shifted
  operator `graphLambdaL hA₀ hA hdom λ = λ I - A : GraphSpace A₀ →L[ℝ] H` is bounded; when `A`
  generates a `C₀`-semigroup `S` with growth bound `(m, C)` and `m < λ`, it upgrades to a
  continuous linear isomorphism `graphResolventEquiv : GraphSpace A₀ ≃L[ℝ] H` whose inverse lifts
  the resolvent `S.resolvent hb λ hlam` to `GraphSpace A₀`.
* Under Kato stability and strong `L¹`-Lipschitz generator variation (`HasLipschitzGeneratorDeriv`),
  both `t ↦ Λ(t)` and `t ↦ Λ(t)⁻¹` are uniformly bounded and Lipschitz continuous in operator norm
  on `[0, T]`.
* Conjugating `S.realOperator r` by `Λ` produces the strongly continuous graph-space semigroup
  `graphSemigroupOp : GraphSpace A₀ →L[ℝ] GraphSpace A₀` satisfying `graphInclL A₀ ∘ S_Z(r) =
  S(r) ∘ graphInclL A₀` and intertwining `Λ`.
* A general Bochner-integrability lemma `integrableOn_clm_apply_continuousOn` for strongly
  integrable, uniformly bounded operator families applied to continuous curves, specialized to the
  intertwining perturbation `intertwiningPerturb T B Λ t = -B(t) ∘ Λ(t)⁻¹`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearEvolution.IsKatoStableFamily.hasGrowthBound`: single-time growth bound from Kato
  stability.
* `PaperLib.LinearEvolution.graphLambdaL`, `PaperLib.LinearEvolution.graphResolventEquiv`: shifted
  graph-space operator and continuous linear equivalence `GraphSpace A₀ ≃L[ℝ] H`.
* `PaperLib.LinearEvolution.exists_graphResolventEquiv_bounds`: uniform bounds and Lipschitz
  operator-norm estimates for `Λ(t)` and `Λ(t)⁻¹` on `[0, T]`.
* `PaperLib.LinearEvolution.graphSemigroupOp`: strongly continuous restriction of `S` to
  `GraphSpace A₀` and its commutation with `graphResolventEquiv`.
* `PaperLib.LinearEvolution.integrableOn_clm_apply_continuousOn`: Bochner integrability of
  `t ↦ K t (g t)` on `[a, b]` for strongly integrable bounded `K` and continuous `g`.
* `PaperLib.LinearEvolution.intertwiningPerturb`,
  `PaperLib.LinearEvolution.norm_intertwiningPerturb_le`,
  `PaperLib.LinearEvolution.integrableOn_intertwiningPerturb_apply`: intertwining perturbation
  `B₀(t) = -B(t) ∘ Λ(t)⁻¹`, its operator-norm bound, and strong Bochner integrability.

## References

* Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo
  Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay*,
  arXiv:2305.15532 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open TauCeti.Semigroups MeasureTheory Filter Set TopologicalSpace LinearEvolution
open scoped Topology

namespace PaperLib.LinearEvolution

universe u

section GrowthBound

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every semigroup `S t ht` in a Kato-stable family with stability constants `(C, m)` satisfies
the single-semigroup exponential growth bound `HasGrowthBound m C`. -/
theorem IsKatoStableFamily.hasGrowthBound {T C m t : ℝ}
    {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    (hstable : IsKatoStableFamily T S C m) (ht : t ∈ Icc (0 : ℝ) T) :
    (S t ht).HasGrowthBound m C := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hstable.1 fun r hr ↦ ?_
  have hC : 0 ≤ C := (zero_le_one : (0 : ℝ) ≤ 1).trans hstable.1
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.exp_nonneg _)) fun x ↦ ?_
  have hstep := hstable.2 [(⟨t, ht⟩, r)] (by simp) (by simp [hr]) x
  simpa using hstep

end GrowthBound

section ResolventIso

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma linearPMap_apply_eq_of_eq {A B : H →ₗ.[ℝ] H} (hAB : A = B)
    {x : H} (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) :
    A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB
  rfl

/-- The shifted bounded operator `λ • graphInclL A₀ - operatorOnGraphL hA₀ hA hdom` acting from
`GraphSpace A₀` to `H`. -/
def graphLambdaL {A₀ A : H →ₗ.[ℝ] H} (hA₀ : A₀.IsClosed) (hA : A.IsClosed)
    (hdom : A.domain = A₀.domain) (lam : ℝ) : GraphSpace A₀ →L[ℝ] H :=
  lam • graphInclL A₀ - operatorOnGraphL hA₀ hA hdom

/-- Unfolding equality for `graphLambdaL`. -/
theorem graphLambdaL_def {A₀ A : H →ₗ.[ℝ] H} (hA₀ : A₀.IsClosed) (hA : A.IsClosed)
    (hdom : A.domain = A₀.domain) (lam : ℝ) :
    graphLambdaL hA₀ hA hdom lam = lam • graphInclL A₀ - operatorOnGraphL hA₀ hA hdom := by
  rfl

/-- Pointwise evaluation of `graphLambdaL`. -/
@[simp]
theorem graphLambdaL_apply {A₀ A : H →ₗ.[ℝ] H} (hA₀ : A₀.IsClosed) (hA : A.IsClosed)
    (hdom : A.domain = A₀.domain) (lam : ℝ) (z : GraphSpace A₀) :
    graphLambdaL hA₀ hA hdom lam z =
      lam • (z.val : H) - A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩ := by
  rfl

private theorem graphLambdaL_sub {A₀ A₁ A₂ : H →ₗ.[ℝ] H}
    (hA₀ : A₀.IsClosed) (hA₁ : A₁.IsClosed) (hA₂ : A₂.IsClosed)
    (hdom₁ : A₁.domain = A₀.domain) (hdom₂ : A₂.domain = A₀.domain) (lam : ℝ) :
    graphLambdaL hA₀ hA₂ hdom₂ lam - graphLambdaL hA₀ hA₁ hdom₁ lam =
      -(operatorOnGraphL hA₀ hA₂ hdom₂ - operatorOnGraphL hA₀ hA₁ hdom₁) := by
  ext z
  simp only [sub_apply, neg_apply, graphLambdaL_apply, operatorOnGraphL_apply, graphInclL_apply]
  abel

/-- Continuous linear isomorphism `λ I - A : GraphSpace A₀ ≃L[ℝ] H` induced by a `C₀`-semigroup
`S` with generator `A`, common domain `A.domain = A₀.domain`, growth bound `(m, C)`, and spectral
shift `lam > m`. Its inverse lifts the resolvent `S.resolvent hb lam hlam` to `GraphSpace A₀`. -/
def graphResolventEquiv {A₀ A : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hgen : S.generator = A) (hdom : A.domain = A₀.domain)
    {m C : ℝ} (hb : S.HasGrowthBound m C) {lam : ℝ} (hlam : m < lam) :
    GraphSpace A₀ ≃L[ℝ] H :=
  let _inst : CompleteSpace (GraphSpace A₀) := GraphSpace.completeSpace_of_isClosed hA₀
  let hA : A.IsClosed := hgen ▸ S.isClosed_generator
  let fwd : GraphSpace A₀ →L[ℝ] H := graphLambdaL hA₀ hA hdom lam
  let hmem : ∀ x : H, S.resolvent hb lam hlam x ∈ A₀.domain := fun x ↦ by
    have hx : S.resolvent hb lam hlam x ∈ S.generator.domain := by
      rw [S.generator_domain]
      exact S.resolvent_mem_domain hb lam hlam x
    rwa [hgen, hdom] at hx
  let invLin : H →ₗ[ℝ] GraphSpace A₀ :=
    { toFun := fun x ↦ ⟨⟨S.resolvent hb lam hlam x, hmem x⟩⟩
      map_add' := fun x y ↦ GraphSpace.ext <| Subtype.ext <| map_add _ x y
      map_smul' := fun c x ↦ GraphSpace.ext <| Subtype.ext <| map_smul _ c x }
  have hclosed : IsClosed (invLin.graph : Set (H × GraphSpace A₀)) := by
    have hpre : (invLin.graph : Set (H × GraphSpace A₀)) =
        {p : H × GraphSpace A₀ | S.resolvent hb lam hlam p.1 = graphInclL A₀ p.2} := by
      ext ⟨x, z⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ (graphInclL_injective A₀ h).symm⟩
    rw [hpre]
    exact isClosed_eq ((S.resolvent hb lam hlam).continuous.comp continuous_fst)
      ((graphInclL A₀).continuous.comp continuous_snd)
  let inv : H →L[ℝ] GraphSpace A₀ := ContinuousLinearMap.ofIsClosedGraph hclosed
  ContinuousLinearEquiv.ofContinuousLinearMap fwd inv
    (ContinuousLinearMap.ext fun x ↦ by
      have hRxS : S.resolvent hb lam hlam x ∈ S.generator.domain := by
        rw [S.generator_domain]
        exact S.resolvent_mem_domain hb lam hlam x
      have hgen_eq :
          A ⟨S.resolvent hb lam hlam x, hdom.symm ▸ hmem x⟩ =
            S.generator ⟨S.resolvent hb lam hlam x, hRxS⟩ :=
        linearPMap_apply_eq_of_eq hgen.symm _ _
      change lam • S.resolvent hb lam hlam x -
        A ⟨S.resolvent hb lam hlam x, hdom.symm ▸ hmem x⟩ = x
      rw [hgen_eq]
      exact S.resolventRightInv hb lam hlam x)
    (ContinuousLinearMap.ext fun z ↦ by
      apply graphInclL_injective A₀
      have hzS : (z.val : H) ∈ S.domain := by
        rw [← S.generator_domain, hgen, hdom]
        exact z.val.property
      have hgen_eq :
          A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩ =
            S.generator ⟨(z.val : H), by rw [S.generator_domain]; exact hzS⟩ :=
        linearPMap_apply_eq_of_eq hgen.symm _ _
      change S.resolvent hb lam hlam (lam • (z.val : H) -
          A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩) =
        (z.val : H)
      rw [hgen_eq]
      exact S.resolventLeftInv hb lam hlam ⟨(z.val : H), hzS⟩)

/-- The underlying continuous linear map of `graphResolventEquiv` is `graphLambdaL`. -/
theorem graphResolventEquiv_toContinuousLinearMap {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed) (hgen : S.generator = A)
    (hdom : A.domain = A₀.domain) {m C : ℝ} (hb : S.HasGrowthBound m C)
    {lam : ℝ} (hlam : m < lam) :
    (graphResolventEquiv hA₀ hgen hdom hb hlam).toContinuousLinearMap =
      graphLambdaL hA₀ (hgen ▸ S.isClosed_generator) hdom lam := by
  rfl

/-- Pointwise evaluation of `graphResolventEquiv` equals `graphLambdaL`. -/
@[simp]
theorem graphResolventEquiv_apply {A₀ A : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hgen : S.generator = A) (hdom : A.domain = A₀.domain)
    {m C : ℝ} (hb : S.HasGrowthBound m C) {lam : ℝ} (hlam : m < lam) (z : GraphSpace A₀) :
    graphResolventEquiv hA₀ hgen hdom hb hlam z =
      lam • (z.val : H) - A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩ := by
  rfl

/-- Composing the inverse of `graphResolventEquiv` with the inclusion `graphInclL A₀` recovers
the semigroup resolvent `S.resolvent hb lam hlam`. -/
theorem graphInclL_graphResolventEquiv_symm {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed) (hgen : S.generator = A)
    (hdom : A.domain = A₀.domain) {m C : ℝ} (hb : S.HasGrowthBound m C)
    {lam : ℝ} (hlam : m < lam) (x : H) :
    graphInclL A₀ ((graphResolventEquiv hA₀ hgen hdom hb hlam).symm x) =
      S.resolvent hb lam hlam x := by
  rfl

private lemma norm_symm_le_two_mul_of_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e₀ e : E ≃L[ℝ] F)
    (hsub : ‖e.toContinuousLinearMap - e₀.toContinuousLinearMap‖ ≤
      1 / (2 * (‖e₀.symm.toContinuousLinearMap‖ + 1))) :
    ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ‖e₀.symm.toContinuousLinearMap‖ := by
  set M := ‖e₀.symm.toContinuousLinearMap‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set z : E := e.symm y
  have hz_eq : z = e₀.symm (y + (e₀.toContinuousLinearMap - e.toContinuousLinearMap) z) := by
    have h1 : y + (e₀.toContinuousLinearMap - e.toContinuousLinearMap) z = e₀ z := by simp [z]
    rw [h1, e₀.symm_apply_apply]
  have hnorm_sub : ‖e₀.toContinuousLinearMap - e.toContinuousLinearMap‖ ≤ 1 / (2 * (M + 1)) := by
    rwa [← norm_neg, neg_sub]
  have hcoef : M * (1 / (2 * (M + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hstep : ‖z‖ ≤ M * ‖y‖ + (1 / 2) * ‖z‖ := by
    calc ‖z‖
        = ‖e₀.symm.toContinuousLinearMap
            (y + (e₀.toContinuousLinearMap - e.toContinuousLinearMap) z)‖ := by
          simpa using congrArg norm hz_eq
      _ ≤ M * ‖y + (e₀.toContinuousLinearMap - e.toContinuousLinearMap) z‖ :=
          e₀.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ M * (‖y‖ + ‖(e₀.toContinuousLinearMap - e.toContinuousLinearMap) z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hM_nn
      _ ≤ M * (‖y‖ + ‖e₀.toContinuousLinearMap - e.toContinuousLinearMap‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right ((e₀.toContinuousLinearMap - e.toContinuousLinearMap).le_opNorm z) _)
            hM_nn
      _ ≤ M * (‖y‖ + (1 / (2 * (M + 1))) * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_right hnorm_sub (norm_nonneg z)) _) hM_nn
      _ = M * ‖y‖ + (M * (1 / (2 * (M + 1)))) * ‖z‖ := by ring
      _ ≤ M * ‖y‖ + (1 / 2) * ‖z‖ := by gcongr
  change ‖z‖ ≤ 2 * M * ‖y‖
  linarith

private lemma symm_sub_symm_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e₁ e₂ : E ≃L[ℝ] F) :
    e₂.symm.toContinuousLinearMap - e₁.symm.toContinuousLinearMap =
      e₂.symm.toContinuousLinearMap.comp
        ((e₁.toContinuousLinearMap - e₂.toContinuousLinearMap).comp
          e₁.symm.toContinuousLinearMap) := by
  ext x; simp

/-- Uniform operator-norm bounds and Lipschitz continuity on `[0, T]` for both the graph-space
resolvent isomorphisms `Λ(t) = λ I - A(t)` and their inverses `Λ(t)⁻¹`. -/
theorem exists_graphResolventEquiv_bounds {T C m lam : ℝ}
    {A : ℝ → H →ₗ.[ℝ] H} {S : ∀ t ∈ Icc (0 : ℝ) T, StronglyContinuousSemigroup H}
    {hA₀ : (A 0).IsClosed} {hA : ∀ t ∈ Icc (0 : ℝ) T, (A t).IsClosed}
    {hdom : ∀ t ∈ Icc (0 : ℝ) T, (A t).domain = (A 0).domain}
    (hT : 0 ≤ T)
    (hgen : ∀ t (ht : t ∈ Icc (0 : ℝ) T), (S t ht).generator = A t)
    (hstable : IsKatoStableFamily T S C m)
    (hderiv : HasLipschitzGeneratorDeriv T A hA₀ hA hdom)
    (hlam : m < lam) :
    let Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace (A 0) ≃L[ℝ] H :=
      fun t ht ↦ graphResolventEquiv hA₀ (hgen t ht) (hdom t ht)
        (IsKatoStableFamily.hasGrowthBound hstable ht) hlam
    ∃ K₀ K₁ L : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ L ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).toContinuousLinearMap‖ ≤ K₀) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).symm.toContinuousLinearMap‖ ≤ K₁) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
        ‖(Λ t ht).toContinuousLinearMap - (Λ s hs).toContinuousLinearMap‖ ≤ L * |t - s|) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
        ‖(Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap‖ ≤
          K₁ ^ 2 * L * |t - s|) := by
  intro Λ
  obtain ⟨L, hL, hLipA⟩ := hderiv.exists_opNorm_sub_le
  have hLipΛ : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(Λ t ht).toContinuousLinearMap - (Λ s hs).toContinuousLinearMap‖ ≤ L * |t - s| := by
    intro s hs t ht
    rw [graphResolventEquiv_toContinuousLinearMap, graphResolventEquiv_toContinuousLinearMap,
      graphLambdaL_sub, norm_neg]
    exact hLipA s hs t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  set K₀ : ℝ := ‖(Λ 0 h0).toContinuousLinearMap‖ + L * T
  have hK₀_nn : 0 ≤ K₀ := add_nonneg (norm_nonneg _) (mul_nonneg hL hT)
  have hbd₀ : ∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).toContinuousLinearMap‖ ≤ K₀ := by
    intro t ht
    have htri := norm_le_norm_sub_add (Λ t ht).toContinuousLinearMap (Λ 0 h0).toContinuousLinearMap
    have hstep := hLipΛ 0 h0 t ht
    rw [sub_zero, abs_of_nonneg ht.1] at hstep
    linarith [mul_le_mul_of_nonneg_left ht.2 hL]
  let δ : Icc (0 : ℝ) T → ℝ := fun p ↦
    1 / (2 * (‖(Λ p.val p.property).symm.toContinuousLinearMap‖ + 1) * (L + 1))
  have hδ_pos : ∀ p : Icc (0 : ℝ) T, 0 < δ p := fun p ↦ by
    have h1 : 0 < ‖(Λ p.val p.property).symm.toContinuousLinearMap‖ + 1 := by
      linarith [norm_nonneg (Λ p.val p.property).symm.toContinuousLinearMap]
    have h2 : 0 < L + 1 := by linarith
    dsimp [δ]; positivity
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Icc (0 : ℝ) T ↦ Metric.ball p.val (δ p)) (fun _ ↦ Metric.isOpen_ball)
    fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos ⟨t, ht⟩)⟩
  set K₁ : ℝ := ∑ p ∈ F, 2 * ‖(Λ p.val p.property).symm.toContinuousLinearMap‖
  have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun p _ ↦ mul_nonneg two_pos.le (norm_nonneg _)
  have hbd₁ : ∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).symm.toContinuousLinearMap‖ ≤ K₁ := by
    intro t ht
    obtain ⟨p, hpF, hball⟩ := Set.mem_iUnion₂.mp (hF ht)
    have hdist : |t - p.val| < δ p := by simpa [Real.dist_eq] using Metric.mem_ball.mp hball
    have hsub : ‖(Λ t ht).toContinuousLinearMap - (Λ p.val p.property).toContinuousLinearMap‖ ≤
        1 / (2 * (‖(Λ p.val p.property).symm.toContinuousLinearMap‖ + 1)) := by
      have h1 : 0 < 2 * (‖(Λ p.val p.property).symm.toContinuousLinearMap‖ + 1) := by
        linarith [norm_nonneg (Λ p.val p.property).symm.toContinuousLinearMap]
      have hL1 : 0 < L + 1 := by linarith
      calc ‖(Λ t ht).toContinuousLinearMap - (Λ p.val p.property).toContinuousLinearMap‖
          ≤ L * |t - p.val| := hLipΛ p.val p.property t ht
        _ ≤ (L + 1) * |t - p.val| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (L + 1) * δ p := mul_le_mul_of_nonneg_left hdist.le hL1.le
        _ = 1 / (2 * (‖(Λ p.val p.property).symm.toContinuousLinearMap‖ + 1)) := by
            dsimp [δ]; field_simp
    exact (norm_symm_le_two_mul_of_norm_sub_le (Λ p.val p.property) (Λ t ht) hsub).trans <|
      Finset.single_le_sum
        (f := fun q : Icc (0 : ℝ) T ↦ 2 * ‖(Λ q.val q.property).symm.toContinuousLinearMap‖)
        (fun q _ ↦ mul_nonneg two_pos.le (norm_nonneg _)) hpF
  have hLipInv : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap‖ ≤
        K₁ ^ 2 * L * |t - s| := by
    intro s hs t ht
    rw [symm_sub_symm_eq]
    have hdiff : ‖(Λ s hs).toContinuousLinearMap - (Λ t ht).toContinuousLinearMap‖ ≤
        L * |t - s| := by simpa [abs_sub_comm] using hLipΛ t ht s hs
    have hmid :
        ‖((Λ s hs).toContinuousLinearMap - (Λ t ht).toContinuousLinearMap).comp
          (Λ s hs).symm.toContinuousLinearMap‖ ≤ (L * |t - s|) * K₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul hdiff (hbd₁ s hs) (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))
    calc ‖(Λ t ht).symm.toContinuousLinearMap.comp
            (((Λ s hs).toContinuousLinearMap - (Λ t ht).toContinuousLinearMap).comp
              (Λ s hs).symm.toContinuousLinearMap)‖
        ≤ ‖(Λ t ht).symm.toContinuousLinearMap‖ *
            ‖((Λ s hs).toContinuousLinearMap - (Λ t ht).toContinuousLinearMap).comp
              (Λ s hs).symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K₁ * ((L * |t - s|) * K₁) := mul_le_mul (hbd₁ t ht) hmid (norm_nonneg _) hK₁_nn
      _ = K₁ ^ 2 * L * |t - s| := by ring
  exact ⟨K₀, K₁, L, hK₀_nn, hK₁_nn, hL, hbd₀, hbd₁, hLipΛ, hLipInv⟩

/-! ### Graph-Space Semigroup Restriction -/

omit [CompleteSpace H] in
private lemma realOperator_mem_domain_of_eq {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hgen : S.generator = A) (hdom : A.domain = A₀.domain)
    (r : ℝ) (z : GraphSpace A₀) : S.realOperator r (z.val : H) ∈ A₀.domain := by
  let x : H := (z.val : H)
  have hxS : x ∈ S.domain := by
    have hxA₀ : x ∈ A₀.domain := z.val.property
    rwa [← hdom, ← hgen, S.generator_domain] at hxA₀
  have hSx : S.realOperator r x ∈ S.domain := S.realOperator_mem_domain hxS
  rwa [← S.generator_domain, hgen, hdom] at hSx

private lemma graphResolventEquiv_realOperator_eq {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed) (hgen : S.generator = A)
    (hdom : A.domain = A₀.domain) {m C : ℝ} (hb : S.HasGrowthBound m C)
    {lam : ℝ} (hlam : m < lam) (r : ℝ) (z : GraphSpace A₀) :
    graphResolventEquiv hA₀ hgen hdom hb hlam
        ⟨⟨S.realOperator r (z.val : H), realOperator_mem_domain_of_eq hgen hdom r z⟩⟩ =
      S.realOperator r (graphResolventEquiv hA₀ hgen hdom hb hlam z) := by
  have hzS : (z.val : H) ∈ S.domain := by
    have hxA₀ : (z.val : H) ∈ A₀.domain := z.val.property
    rw [← S.generator_domain, hgen, hdom]
    exact hxA₀
  rw [graphResolventEquiv_apply, graphResolventEquiv_apply]
  have h1 : A ⟨S.realOperator r (z.val : H),
        hdom.symm ▸ realOperator_mem_domain_of_eq hgen hdom r z⟩ =
      S.generator ⟨S.realOperator r (z.val : H), by
        rw [S.generator_domain]; exact S.realOperator_mem_domain hzS⟩ :=
    linearPMap_apply_eq_of_eq hgen.symm _ _
  have h2 : A ⟨(z.val : H), hdom.symm ▸ z.val.property⟩ =
      S.generator ⟨(z.val : H), by rw [S.generator_domain]; exact hzS⟩ :=
    linearPMap_apply_eq_of_eq hgen.symm _ _
  rw [h1, h2, S.realOperator_generator_map ⟨(z.val : H), hzS⟩, map_sub, map_smul]

/-- The restriction of a `C₀`-semigroup `S` to `GraphSpace A₀` when `S.generator.domain =
A₀.domain`, constructed by conjugating `S.realOperator r` through a graph-space resolvent
isomorphism. -/
def graphSemigroupOp {A₀ : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hdom : S.generator.domain = A₀.domain) (r : ℝ) :
    GraphSpace A₀ →L[ℝ] GraphSpace A₀ :=
  let ω := S.existsGrowthBound.choose
  let hb := S.existsGrowthBound.choose_spec.choose_spec
  let Λ := graphResolventEquiv hA₀ rfl hdom hb (lt_add_one ω)
  Λ.symm.toContinuousLinearMap.comp ((S.realOperator r).comp Λ.toContinuousLinearMap)

/-- The inclusion `graphInclL A₀` intertwines `graphSemigroupOp` with `S.realOperator r`. -/
theorem graphInclL_graphSemigroupOp {A₀ : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hdom : S.generator.domain = A₀.domain) (r : ℝ) (z : GraphSpace A₀) :
    graphInclL A₀ (graphSemigroupOp hA₀ hdom r z) = S.realOperator r (graphInclL A₀ z) := by
  let ω := S.existsGrowthBound.choose
  let hb := S.existsGrowthBound.choose_spec.choose_spec
  let Λ := graphResolventEquiv hA₀ rfl hdom hb (lt_add_one ω)
  have hSrA₀ : S.realOperator r (z.val : H) ∈ A₀.domain :=
    realOperator_mem_domain_of_eq rfl hdom r z
  have hΛ : Λ ⟨⟨S.realOperator r (z.val : H), hSrA₀⟩⟩ = S.realOperator r (Λ z) :=
    graphResolventEquiv_realOperator_eq hA₀ rfl hdom hb (lt_add_one ω) r z
  have hsymm : graphSemigroupOp hA₀ hdom r z = ⟨⟨S.realOperator r (z.val : H), hSrA₀⟩⟩ := by
    change Λ.symm (S.realOperator r (Λ z)) = _
    rw [← hΛ, Λ.symm_apply_apply]
  rw [hsymm]
  rfl

/-- At `r = 0`, `graphSemigroupOp` is the identity operator on `GraphSpace A₀`. -/
@[simp]
theorem graphSemigroupOp_zero {A₀ : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hdom : S.generator.domain = A₀.domain) :
    graphSemigroupOp hA₀ hdom 0 = ContinuousLinearMap.id ℝ (GraphSpace A₀) :=
  ContinuousLinearMap.ext fun z ↦ graphInclL_injective A₀ <| by
    rw [graphInclL_graphSemigroupOp, ContinuousLinearMap.id_apply, S.realOperator_zero_apply]

/-- Semigroup property of `graphSemigroupOp` for nonnegative durations `r₁, r₂ ≥ 0`. -/
theorem graphSemigroupOp_add {A₀ : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hdom : S.generator.domain = A₀.domain)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    graphSemigroupOp hA₀ hdom (r₁ + r₂) =
      (graphSemigroupOp hA₀ hdom r₁).comp (graphSemigroupOp hA₀ hdom r₂) :=
  ContinuousLinearMap.ext fun z ↦ graphInclL_injective A₀ <| by
    rw [graphInclL_graphSemigroupOp, ContinuousLinearMap.comp_apply,
      graphInclL_graphSemigroupOp, graphInclL_graphSemigroupOp,
      S.realOperator_add_apply r₁ r₂ hr₁ hr₂]

/-- Strong continuity of `r ↦ graphSemigroupOp hA₀ hdom r z` in the graph norm of `A₀`. -/
theorem graphSemigroupOp_continuous {A₀ : H →ₗ.[ℝ] H} {S : StronglyContinuousSemigroup H}
    (hA₀ : A₀.IsClosed) (hdom : S.generator.domain = A₀.domain) (z : GraphSpace A₀) :
    Continuous (fun r ↦ graphSemigroupOp hA₀ hdom r z) := by
  let ω := S.existsGrowthBound.choose
  let hb := S.existsGrowthBound.choose_spec.choose_spec
  let Λ := graphResolventEquiv hA₀ rfl hdom hb (lt_add_one ω)
  exact Λ.symm.continuous.comp (S.continuous_realOperator_apply (Λ z))

/-- Any graph-space resolvent isomorphism `Λ = λ I - A` intertwines `graphSemigroupOp` with
`S.realOperator r`. -/
theorem graphResolventEquiv_comp_graphSemigroupOp {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed) (hgen : S.generator = A)
    (hdom : A.domain = A₀.domain) {m C : ℝ} (hb : S.HasGrowthBound m C)
    {lam : ℝ} (hlam : m < lam) (r : ℝ) (z : GraphSpace A₀) :
    graphResolventEquiv hA₀ hgen hdom hb hlam (graphSemigroupOp hA₀ (hgen ▸ hdom) r z) =
      S.realOperator r (graphResolventEquiv hA₀ hgen hdom hb hlam z) := by
  have heq : graphSemigroupOp hA₀ (hgen ▸ hdom) r z =
      ⟨⟨S.realOperator r (z.val : H), realOperator_mem_domain_of_eq hgen hdom r z⟩⟩ := by
    apply graphInclL_injective A₀
    exact graphInclL_graphSemigroupOp hA₀ (hgen ▸ hdom) r z
  rw [heq]
  exact graphResolventEquiv_realOperator_eq hA₀ hgen hdom hb hlam r z

/-- Equivalent intertwining form for the inverse `Λ⁻¹`:
`graphSemigroupOp r (Λ⁻¹ x) = Λ⁻¹ (S.realOperator r x)`. -/
theorem graphSemigroupOp_apply_graphResolventEquiv_symm {A₀ A : H →ₗ.[ℝ] H}
    {S : StronglyContinuousSemigroup H} (hA₀ : A₀.IsClosed) (hgen : S.generator = A)
    (hdom : A.domain = A₀.domain) {m C : ℝ} (hb : S.HasGrowthBound m C)
    {lam : ℝ} (hlam : m < lam) (r : ℝ) (x : H) :
    graphSemigroupOp hA₀ (hgen ▸ hdom) r
        ((graphResolventEquiv hA₀ hgen hdom hb hlam).symm x) =
      (graphResolventEquiv hA₀ hgen hdom hb hlam).symm (S.realOperator r x) := by
  set Λ := graphResolventEquiv hA₀ hgen hdom hb hlam
  apply Λ.injective
  rw [graphResolventEquiv_comp_graphSemigroupOp, Λ.apply_symm_apply, Λ.apply_symm_apply]

end ResolventIso

section BochnerIntegrability

/-- If `K : ℝ → E →L[ℝ] F` is uniformly bounded on `[a, b]` and strongly Bochner integrable on
`[a, b]`, and `g : ℝ → E` is continuous on `[a, b]`, then `t ↦ K t (g t)` is Bochner integrable on
`[a, b]`. -/
theorem integrableOn_clm_apply_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) {K : ℝ → E →L[ℝ] F}
    (hK_bd : ∀ t ∈ Icc a b, ‖K t‖ ≤ L)
    (hK_int : ∀ x : E, IntegrableOn (fun t ↦ K t x) (Icc a b) volume)
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun t ↦ K t (g t)) (Icc a b) volume := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hμ : volume (Icc a a) = 0 := by simp
    exact IntegrableOn.of_measure_zero hμ
  have hbm_pos : 0 < b - a := sub_pos.mpr hlt
  -- Uniform norm bound on the continuous curve `g` over compact `[a, b]`.
  obtain ⟨M, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hdom_const : IntegrableOn (fun _ : ℝ ↦ L * M₀) (Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  -- Uniform-mesh piecewise-constant approximations on `[a, b)`.
  let h : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h n := fun n ↦ div_pos hbm_pos (by positivity)
  let seg : (n : ℕ) → Fin (n + 1) → Set ℝ := fun n k ↦
    Ico (a + (k : ℝ) * h n) (a + ((k : ℝ) + 1) * h n)
  let approx : ℕ → ℝ → F := fun n t ↦
    ∑ k : Fin (n + 1), (seg n k).indicator (fun s ↦ K s (g (a + (k : ℝ) * h n))) t
  have hmeas_approx : ∀ n : ℕ, AEStronglyMeasurable (approx n) (volume.restrict (Icc a b)) := by
    intro n
    exact Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin (n + 1))) fun k _ ↦
      (hK_int (g (a + (k : ℝ) * h n))).aestronglyMeasurable.indicator measurableSet_Ico
  have happrox_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Ico a b →
      approx n t = K t (g (a + (⌊(t - a) / h n⌋₊ : ℝ) * h n)) := by
    intro n t ht
    have hq_nn : 0 ≤ (t - a) / h n := div_nonneg (sub_nonneg.mpr ht.1) (hh_pos n).le
    have hq_lt : (t - a) / h n < (n : ℝ) + 1 := by
      rw [div_lt_iff₀ (hh_pos n)]
      have hmul : ((n : ℝ) + 1) * h n = b - a := by dsimp [h]; field_simp
      linarith [ht.2]
    have hk_lt : ⌊(t - a) / h n⌋₊ < n + 1 := by
      exact_mod_cast (Nat.floor_lt hq_nn).mpr (by exact_mod_cast hq_lt)
    let k₀ : Fin (n + 1) := ⟨⌊(t - a) / h n⌋₊, hk_lt⟩
    have hmem_k₀ : t ∈ seg n k₀ := by
      refine ⟨?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) (hh_pos n).le
        rw [div_mul_cancel₀ _ (hh_pos n).ne'] at hmul; linarith
      · have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - a) / h n)) (hh_pos n)
        rw [div_mul_cancel₀ _ (hh_pos n).ne'] at hmul; linarith
    have hnotmem : ∀ j : Fin (n + 1), j ≠ k₀ → t ∉ seg n j := by
      intro j hj hmem
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hjk | hkj
      · have hsucc : (j : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        have hmul := mul_le_mul_of_nonneg_right hsucc (hh_pos n).le
        linarith [hmem.2, hmem_k₀.1]
      · have hsucc : (k₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
        have hmul := mul_le_mul_of_nonneg_right hsucc (hh_pos n).le
        linarith [hmem.1, hmem_k₀.2]
    dsimp [approx]
    rw [Finset.sum_eq_single k₀]
    · simp [Set.indicator_of_mem hmem_k₀, k₀]
    · intro j _ hj; exact Set.indicator_of_notMem (hnotmem j hj) _
    · intro hne; exact absurd (Finset.mem_univ k₀) hne
  have htendsto : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ approx n t) atTop (𝓝 (K t (g t))) := by
    have hae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ico a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b from by rw [ae_iff]; simp] with t htb ht
      exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    filter_upwards [hae] with t ht
    let s : ℕ → ℝ := fun n ↦ a + (⌊(t - a) / h n⌋₊ : ℝ) * h n
    have hs_mem : ∀ n, s n ∈ Icc a b := fun n ↦ by
      have hq_nn : 0 ≤ (t - a) / h n := div_nonneg (sub_nonneg.mpr ht.1) (hh_pos n).le
      have hmul := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) (hh_pos n).le
      rw [div_mul_cancel₀ _ (hh_pos n).ne'] at hmul
      exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌊(t - a) / h n⌋₊) (hh_pos n).le],
        by linarith [ht.2]⟩
    have hs_tendsto : Tendsto s atTop (𝓝 t) := by
      have hh_zero : Tendsto h atTop (𝓝 0) := by
        simpa [h] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdiff : Tendsto (fun n ↦ s n - t) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_) hh_zero
        have hq_nn : 0 ≤ (t - a) / h n := div_nonneg (sub_nonneg.mpr ht.1) (hh_pos n).le
        have hle : (⌊(t - a) / h n⌋₊ : ℝ) * h n ≤ t - a := by
          have := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) (hh_pos n).le
          rwa [div_mul_cancel₀ _ (hh_pos n).ne'] at this
        have hlt' : t - a < ((⌊(t - a) / h n⌋₊ : ℝ) + 1) * h n := by
          have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((t - a) / h n)) (hh_pos n)
          rwa [div_mul_cancel₀ _ (hh_pos n).ne'] at this
        rw [Real.norm_eq_abs, abs_of_nonpos (by dsimp [s]; linarith)]
        dsimp [s]; linarith
      simpa [sub_add_cancel] using hdiff.add_const t
    have hg_tendsto : Tendsto (fun n ↦ g (s n)) atTop (𝓝 (g t)) :=
      (hg t ⟨ht.1, ht.2.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tendsto
          (Eventually.of_forall hs_mem))
    exact ((K t).continuous.continuousAt.tendsto.comp hg_tendsto).congr
      fun n ↦ (happrox_eq n ht).symm
  have hmeas : AEStronglyMeasurable (fun t ↦ K t (g t)) (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_approx htendsto
  refine hdom_const.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ((K t).le_opNorm (g t)).trans <|
    mul_le_mul (hK_bd t ht) ((hM_bd t ht).trans (le_max_left M 0)) (norm_nonneg _) hL

end BochnerIntegrability

section IntertwiningPerturbation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The intertwining perturbation `B₀(t) = -B(t) ∘ Λ(t)⁻¹` on `[0, T]`, extended by `0` outside
`[0, T]`. -/
def intertwiningPerturb {A₀ : H →ₗ.[ℝ] H} (T : ℝ)
    (B : ℝ → GraphSpace A₀ →L[ℝ] H)
    (Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  if ht : t ∈ Icc (0 : ℝ) T then
    -(B t).comp (Λ t ht).symm.toContinuousLinearMap
  else 0

/-- Unfolding equality for `intertwiningPerturb` on `[0, T]`. -/
theorem intertwiningPerturb_of_mem {A₀ : H →ₗ.[ℝ] H} {T : ℝ}
    {B : ℝ → GraphSpace A₀ →L[ℝ] H}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    intertwiningPerturb T B Λ t = -(B t).comp (Λ t ht).symm.toContinuousLinearMap := by
  simp [intertwiningPerturb, ht]

/-- Pointwise evaluation of `intertwiningPerturb` for `t ∈ [0, T]`. -/
@[simp]
theorem intertwiningPerturb_apply_of_mem {A₀ : H →ₗ.[ℝ] H} {T : ℝ}
    {B : ℝ → GraphSpace A₀ →L[ℝ] H}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : H) :
    intertwiningPerturb T B Λ t x = -(B t ((Λ t ht).symm x)) := by
  simp [intertwiningPerturb, ht]

/-- Outside `[0, T]`, `intertwiningPerturb` vanishes. -/
theorem intertwiningPerturb_of_notMem {A₀ : H →ₗ.[ℝ] H} {T : ℝ}
    {B : ℝ → GraphSpace A₀ →L[ℝ] H}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    {t : ℝ} (ht : t ∉ Icc (0 : ℝ) T) :
    intertwiningPerturb T B Λ t = 0 := by
  simp [intertwiningPerturb, ht]

/-- Operator-norm bound `‖intertwiningPerturb T B Λ t‖ ≤ L * K₁` on `[0, T]`. -/
theorem norm_intertwiningPerturb_le {A₀ : H →ₗ.[ℝ] H} {T L K₁ : ℝ}
    {B : ℝ → GraphSpace A₀ →L[ℝ] H}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    (hL : 0 ≤ L) (hB : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L)
    (hΛ : ∀ t (ht : t ∈ Icc (0 : ℝ) T), ‖(Λ t ht).symm.toContinuousLinearMap‖ ≤ K₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖intertwiningPerturb T B Λ t‖ ≤ L * K₁ := by
  rw [intertwiningPerturb_of_mem ht, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_mul (hB t ht) (hΛ t ht) (norm_nonneg _) hL

/-- Lipschitz operator-norm continuity of `t ↦ (Λ t ht)⁻¹` implies strong continuity on `[0, T]`
of the extended curve `t ↦ (Λ t ht)⁻¹ x`. -/
theorem continuousOn_symm_apply_of_lipschitz {A₀ : H →ₗ.[ℝ] H} {T M : ℝ}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H} (hM : 0 ≤ M)
    (hLip : ∀ s (hs : s ∈ Icc (0 : ℝ) T) t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap‖ ≤
        M * |t - s|) (x : H) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (Λ t ht).symm x else 0)
      (Icc (0 : ℝ) T) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (M * ‖x‖ + 1), div_pos hε (by positivity), fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  simp only [ht, hs, ↓reduceDIte]
  have hsub : (Λ t ht).symm x - (Λ s hs).symm x =
      ((Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap) x := rfl
  rw [hsub]
  have hpos : 0 < M * ‖x‖ + 1 := by positivity
  calc ‖((Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap) x‖
      ≤ ‖(Λ t ht).symm.toContinuousLinearMap - (Λ s hs).symm.toContinuousLinearMap‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ ≤ (M * |t - s|) * ‖x‖ := mul_le_mul_of_nonneg_right (hLip s hs t ht) (norm_nonneg x)
    _ ≤ (M * ‖x‖ + 1) * |t - s| := by
        have : M * |t - s| * ‖x‖ = M * ‖x‖ * |t - s| := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (M * ‖x‖ + 1) * (ε / (M * ‖x‖ + 1)) := mul_lt_mul_of_pos_left hdist hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Strong Bochner integrability of `t ↦ intertwiningPerturb T B Λ t x` on `[0, T]`. -/
theorem integrableOn_intertwiningPerturb_apply {A₀ : H →ₗ.[ℝ] H} {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L)
    {B : ℝ → GraphSpace A₀ →L[ℝ] H}
    {Λ : ∀ t ∈ Icc (0 : ℝ) T, GraphSpace A₀ ≃L[ℝ] H}
    (hB_bd : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ L)
    (hB_int : ∀ z : GraphSpace A₀, IntegrableOn (fun t ↦ B t z) (Icc (0 : ℝ) T) volume)
    (hΛ_cont : ∀ x : H,
      ContinuousOn (fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (Λ t ht).symm x else 0)
        (Icc (0 : ℝ) T))
    (x : H) :
    IntegrableOn (fun t ↦ intertwiningPerturb T B Λ t x) (Icc (0 : ℝ) T) volume := by
  let g : ℝ → GraphSpace A₀ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (Λ t ht).symm x else 0
  have hint : IntegrableOn (fun t ↦ -(B t (g t))) (Icc (0 : ℝ) T) volume :=
    (integrableOn_clm_apply_continuousOn hT hL hB_bd hB_int (hΛ_cont x)).neg
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
  simp only [g, intertwiningPerturb_apply_of_mem ht, ht, ↓reduceDIte]

end IntertwiningPerturbation

end PaperLib.LinearEvolution
