/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Fabian Separable Reduction and Horizontal Epigraph Normal Approximation

Reusable infinite-dimensional Asplund-space infrastructure under standard Lean axioms: Asplund
permanence for
`X × ℝ`, Fabian's two-set separable extension theorem (both operator-invariant and standard forms),
the epigraph-to-analytic subgradient bridge, and exponential horizontal normal approximation on
Fréchet-smooth Banach spaces.

## Main declarations

- `VariationalAnalysis.isAsplundSpace_prod_real`
- `VariationalAnalysis.exists_separable_two_set_extension_invariant`
- `VariationalAnalysis.exists_separable_two_set_extension`
- `VariationalAnalysis.smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph_ereal`
- `VariationalAnalysis.smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph`
- `VariationalAnalysis.exists_pos_lambda_approx_of_horizontal_epigraph_normal_ereal`
- `VariationalAnalysis.exists_pos_lambda_approx_of_horizontal_epigraph_normal`
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace VariationalAnalysis

section ProductAsplund

private noncomputable def pairDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) : StrongDual ℝ (E × ℝ) :=
  ξ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ

private lemma pairDual_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) (c : ℝ) (p : E × ℝ) : pairDual ξ c p = ξ p.1 + c * p.2 := rfl

private lemma pairDual_eq_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ : StrongDual ℝ (E × ℝ)) :
    pairDual (ζ.comp (ContinuousLinearMap.inl ℝ E ℝ)) (ζ (0, 1)) = ζ := by
  refine ContinuousLinearMap.ext fun ⟨x, t⟩ ↦ ?_
  conv_rhs => rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) by ext <;> simp]
  simp only [pairDual_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    map_add, map_smul, smul_eq_mul, mul_comm]

private lemma opNorm_le_of_le_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : StrongDual ℝ E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ v : E, ξ v ≤ C * ‖v‖) : ‖ξ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h' := h (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, h v⟩

private lemma separableSpace_strongDual_of_surj_precomp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ F)] (L : E →L[ℝ] F)
    (hsurj : Function.Surjective (fun f : StrongDual ℝ F ↦ f.comp L)) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
  hsurj.denseRange.separableSpace <|
    (LipschitzWith.of_dist_le_mul (K := ⟨‖L‖, norm_nonneg L⟩) fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le (f - g) L).continuous

/-- If `X` is an Asplund space, then `X × ℝ` is also an Asplund space. -/
theorem isAsplundSpace_prod_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsAsplundSpace X) : IsAsplundSpace (X × ℝ) := by
  intro W hW
  let Y : Submodule ℝ X := W.map (LinearMap.fst ℝ X ℝ)
  let proj : W → Y := fun w ↦ ⟨w.val.1, ⟨w.val, w.property, rfl⟩⟩
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    (show Function.Surjective proj from fun ⟨x, ⟨⟨x', t⟩, hw, hx⟩⟩ ↦ by
      dsimp at hx; subst hx; exact ⟨⟨(x', t), hw⟩, rfl⟩).denseRange.separableSpace
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk _)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y) := hX Y hY_sep
  let toPD : StrongDual ℝ Y × ℝ → StrongDual ℝ (Y × ℝ) := fun p ↦ pairDual p.1 p.2
  have htoPD_cont : Continuous toPD := by
    let fstY := ContinuousLinearMap.fst ℝ Y ℝ
    have h1 : Continuous (fun f : StrongDual ℝ Y ↦ f.comp fstY) :=
      (LipschitzWith.of_dist_le_mul (K := ⟨‖fstY‖, norm_nonneg _⟩) fun f g ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp, mul_comm]
        exact ContinuousLinearMap.opNorm_comp_le (f - g) _).continuous
    exact (h1.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Y × ℝ)) :=
    (show Function.Surjective toPD from fun ζ ↦
      ⟨(ζ.comp (ContinuousLinearMap.inl ℝ Y ℝ), ζ (0, 1)),
        pairDual_eq_self ζ⟩).denseRange.separableSpace htoPD_cont
  let emb : W →ₗᵢ[ℝ] Y × ℝ :=
    { toLinearMap := ⟨⟨fun w ↦ (proj w, w.val.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      norm_map' := fun _ ↦ rfl }
  refine separableSpace_strongDual_of_surj_precomp emb.toContinuousLinearMap fun g ↦ ?_
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (LinearMap.range emb.toLinearMap)
    (g.comp emb.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨G, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have h1 := hG ⟨emb w, ⟨w, rfl⟩⟩
  have h2 : emb.equivRange.symm ⟨emb w, ⟨w, rfl⟩⟩ = w := emb.equivRange.symm_apply_apply w
  simpa [h2] using h1

end ProductAsplund

section FabianExtension

private structure FabianWit (Z : Type*) [NormedAddCommGroup Z] (r : ℝ) where
  n : ℕ
  lam : Fin n → ℝ
  h : Fin n → Z
  mu : Fin n → ℝ
  k : Fin n → Z
  hlam : ∀ i, 0 ≤ lam i
  hh : ∀ i, ‖h i‖ ≤ r
  hmu : ∀ i, 0 ≤ mu i
  hk : ∀ i, ‖k i‖ ≤ r

section FabianNormedGroup

variable {Z : Type*} [NormedAddCommGroup Z]

private def emptyWit (r : ℝ) : FabianWit Z r :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

private noncomputable def fabianTerm (S : Set Z) (y : Z) (M ε δ : ℝ) {n : ℕ}
    (c : Fin n → ℝ) (v : Fin n → Z) : ℝ :=
  ∑ i, c i * (M * (Metric.infDist (y + v i) S + δ) + ε * ‖v i‖)

private lemma fabianTerm_nonneg {S : Set Z} {y : Z} {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    0 ≤ fabianTerm S y M ε δ c v :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i)
    (add_nonneg (mul_nonneg hM (add_nonneg Metric.infDist_nonneg hδ))
      (mul_nonneg hε (norm_nonneg _)))

private lemma fabianTerm_sum_le {S : Set Z} {y : Z} {M ε δ : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    (∑ i, c i) * (M * δ) ≤ fabianTerm S y M ε δ c v := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc i)
  linarith [mul_nonneg hM (Metric.infDist_nonneg (x := y + v i) (s := S)),
    mul_nonneg hε (norm_nonneg (v i))]

private lemma fabianTerm_shift_le {S : Set Z} {y y' : Z} {M ε δ ρ : ℝ} (hM : 0 ≤ M)
    (hy : ‖y - y'‖ ≤ ρ) {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (v : Fin n → Z) :
    fabianTerm S y M ε δ c v ≤ fabianTerm S y' M ε δ c v + (∑ i, c i) * M * ρ := by
  rw [fabianTerm, fabianTerm, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinf := Metric.infDist_le_infDist_add_dist (x := y + v i) (y := y' + v i) (s := S)
  have hdist : dist (y + v i) (y' + v i) ≤ ρ := by simpa [dist_eq_norm] using hy
  linarith [mul_le_mul_of_nonneg_left (show M * (Metric.infDist (y + v i) S + δ) + ε * ‖v i‖ ≤
    M * (Metric.infDist (y' + v i) S + δ) + ε * ‖v i‖ + M * ρ by
      linarith [mul_le_mul_of_nonneg_left (by linarith :
        Metric.infDist (y + v i) S ≤ Metric.infDist (y' + v i) S + ρ) hM]) (hc i)]

end FabianNormedGroup

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private noncomputable def fabianRem {r : ℝ} (w : Z) (u : FabianWit Z r) : Z :=
  w - (∑ i, u.lam i • u.h i) + (∑ i, u.mu i • u.k i)

private noncomputable def fabianCost (S₁ S₂ : Set Z) (y₁ y₂ : Z)
    (M r ε₁ ε₂ K δ : ℝ) (w : Z) (u : FabianWit Z r) : ℝ :=
  K * ‖fabianRem w u‖ + fabianTerm S₁ y₁ M ε₁ δ u.lam u.h + fabianTerm S₂ y₂ M ε₂ δ u.mu u.k

private noncomputable def fabianSublinear (S₁ S₂ : Set Z) (y₁ y₂ : Z)
    (M r ε₁ ε₂ K δ : ℝ) (w : Z) : ℝ :=
  sInf (Set.range (fabianCost S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w))

private lemma fabianCost_nonneg {S₁ S₂ : Set Z} {y₁ y₂ : Z} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (w : Z) (u : FabianWit Z r) : 0 ≤ fabianCost S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w u :=
  add_nonneg (add_nonneg (mul_nonneg hK (norm_nonneg _))
    (fabianTerm_nonneg hM hε₁ hδ u.hlam u.h)) (fabianTerm_nonneg hM hε₂ hδ u.hmu u.k)

private lemma fabianSublinear_le_cost {S₁ S₂ : Set Z} {y₁ y₂ : Z} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (w : Z)
    (u : FabianWit Z r) :
    fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w ≤ fabianCost S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w u :=
  csInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact fabianCost_nonneg hM hε₁ hε₂ hK hδ w v⟩ ⟨u, rfl⟩

private lemma fabianSublinear_pos_hom {S₁ S₂ : Set Z} {y₁ y₂ : Z} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) (hδ : 0 ≤ δ) {c : ℝ}
    (hc : 0 < c) (w : Z) :
    fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ (c • w) =
      c * fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w := by
  have hle : ∀ (t : ℝ), 0 < t → ∀ v : Z,
      fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ (t • v) ≤
        t * fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ v := fun t ht v ↦ by
    rw [← div_le_iff₀' ht]
    refine le_csInf ⟨_, ⟨emptyWit r, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩; rw [div_le_iff₀' ht]
    let u' : FabianWit Z r := ⟨u.n, fun i ↦ t * u.lam i, u.h, fun i ↦ t * u.mu i, u.k,
      fun i ↦ mul_nonneg ht.le (u.hlam i), u.hh, fun i ↦ mul_nonneg ht.le (u.hmu i), u.hk⟩
    refine (fabianSublinear_le_cost hM hε₁ hε₂ hK hδ (t • v) u').trans_eq ?_
    have hrem : fabianRem (t • v) u' = t • fabianRem v u := by
      simp only [fabianRem, u', mul_smul, ← Finset.smul_sum, smul_add, smul_sub]
    have ht1 : fabianTerm S₁ y₁ M ε₁ δ u'.lam u'.h = t * fabianTerm S₁ y₁ M ε₁ δ u.lam u.h := by
      simp only [fabianTerm, u', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht2 : fabianTerm S₂ y₂ M ε₂ δ u'.mu u'.k = t * fabianTerm S₂ y₂ M ε₂ δ u.mu u.k := by
      simp only [fabianTerm, u', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [fabianCost, hrem, norm_smul, Real.norm_of_nonneg ht.le, ht1, ht2]; ring
  refine le_antisymm (hle c hc w) ?_
  have hback := hle c⁻¹ (inv_pos.mpr hc) (c • w)
  rw [inv_smul_smul₀ hc.ne'] at hback; exact (le_inv_mul_iff₀ hc).mp hback

private lemma fabianSublinear_subadd {S₁ S₂ : Set Z} {y₁ y₂ : Z} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (w₁ w₂ : Z) :
    fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ (w₁ + w₂) ≤
      fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w₁ +
        fabianSublinear S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w₂ := by
  have hne : ∀ w : Z, (Set.range (fabianCost S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w)).Nonempty :=
    fun _ ↦ ⟨_, ⟨emptyWit r, rfl⟩⟩
  rw [← sub_le_iff_le_add]; refine le_csInf (hne w₁) ?_; rintro _ ⟨u₁, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (hne w₂) ?_; rintro _ ⟨u₂, rfl⟩; rw [sub_le_iff_le_add']
  let u : FabianWit Z r := ⟨u₁.n + u₂.n,
    Fin.append u₁.lam u₂.lam, Fin.append u₁.h u₂.h, Fin.append u₁.mu u₂.mu, Fin.append u₁.k u₂.k,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hlam a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hlam b) i,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hh a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hh b) i,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hmu a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hmu b) i,
    fun i ↦ Fin.addCases (fun a ↦ by simpa [Fin.append_left] using u₁.hk a)
      (fun b ↦ by simpa [Fin.append_right] using u₂.hk b) i⟩
  refine (fabianSublinear_le_cost hM hε₁ hε₂ hK hδ (w₁ + w₂) u).trans ?_
  have hrem : fabianRem (w₁ + w₂) u = fabianRem w₁ u₁ + fabianRem w₂ u₂ := by
    simp only [fabianRem, u, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; abel
  have hc1 : fabianTerm S₁ y₁ M ε₁ δ u.lam u.h =
      fabianTerm S₁ y₁ M ε₁ δ u₁.lam u₁.h + fabianTerm S₁ y₁ M ε₁ δ u₂.lam u₂.h := by
    dsimp only [fabianTerm, u]; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  have hc2 : fabianTerm S₂ y₂ M ε₂ δ u.mu u.k =
      fabianTerm S₂ y₂ M ε₂ δ u₁.mu u₁.k + fabianTerm S₂ y₂ M ε₂ δ u₂.mu u₂.k := by
    dsimp only [fabianTerm, u]; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  dsimp only [fabianCost]; rw [hrem, hc1, hc2]
  linarith [mul_le_mul_of_nonneg_left (norm_add_le (fabianRem w₁ u₁) (fabianRem w₂ u₂)) hK]

private def qSpanSet (B : Set Z) : Set Z :=
  Set.range fun f : B →₀ ℚ ↦ f.sum fun x q ↦ (q : ℝ) • x.val

private lemma qSpanSet_countable {B : Set Z} (hB : B.Countable) : (qSpanSet B).Countable :=
  have : Countable B := hB.to_subtype; Set.countable_range _

private lemma qSpanSet_subset_span (B : Set Z) : qSpanSet B ⊆ (Submodule.span ℝ B : Set Z) := by
  rintro _ ⟨f, rfl⟩
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span x.property)

private lemma qSpanSet_mono {B₁ B₂ : Set Z} (h : B₁ ⊆ B₂) : qSpanSet B₁ ⊆ qSpanSet B₂ := by
  rintro _ ⟨f, rfl⟩; refine ⟨f.mapDomain (Set.inclusion h), ?_⟩
  dsimp only; rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]

private lemma qSpanSet_dense_closure_span {B : Set Z} :
    ∀ x ∈ (Submodule.span ℝ B).topologicalClosure, ∀ ε > (0 : ℝ),
      ∃ y ∈ qSpanSet B, ‖x - y‖ < ε := by
  classical
  intro x hx ε hε
  obtain ⟨u, hu_span, hu_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [show Submodule.span ℝ B = Submodule.span ℝ (Set.range (Subtype.val : B → Z)) by simp]
    at hu_span
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu_span
  let η : ℝ := (ε / 2) / ((c.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  choose q hq using fun i : B ↦ show ∃ q : ℚ, |((q : ℝ) - c i)| * ‖i.val‖ < η by
    by_cases hi : ‖i.val‖ = 0
    · exact ⟨0, by simp [hi, hη]⟩
    · have hpos : 0 < ‖i.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (c i) (div_pos hη hpos))
      exact ⟨q, (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  let qf : B →₀ ℚ := Finsupp.onFinset c.support (fun i ↦ if i ∈ c.support then q i else 0)
    fun i hi ↦ by by_contra h; simp [h] at hi
  refine ⟨qf.sum fun i r ↦ (r : ℝ) • i.val, ⟨qf, rfl⟩, ?_⟩
  rw [← dist_eq_norm]; refine (dist_triangle x (c.sum fun i r ↦ r • i.val) _).trans_lt ?_
  have hsub : (qf.sum fun i r ↦ (r : ℝ) • i.val) - (c.sum fun i r ↦ r • i.val) =
      ∑ i ∈ c.support, (((q i : ℝ) - c i) • i.val) := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
      Finsupp.sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp only [Finsupp.onFinset_apply, hi, ↓reduceIte, sub_smul]
  have hdiff : dist (c.sum fun i r ↦ r • i.val) (qf.sum fun i r ↦ (r : ℝ) • i.val) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, hsub]
    have h1 : ‖∑ i ∈ c.support, ((q i : ℝ) - c i) • i.val‖ ≤
        ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.val‖ :=
      (norm_sum_le c.support fun i ↦ ((q i : ℝ) - c i) • i.val).trans_eq
        (by simp [norm_smul, Real.norm_eq_abs])
    have h2 : ∑ i ∈ c.support, |(q i : ℝ) - c i| * ‖i.val‖ ≤ (c.support.card : ℝ) * η := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ c.support) ↦ (hq i).le
    have hlt : (c.support.card : ℝ) * η < ((c.support.card : ℝ) + 1) * η := by nlinarith
    exact (h1.trans h2).trans_lt (hlt.trans_eq (by dsimp [η]; field_simp))
  linarith

private lemma mem_epsNormalSet_dist_bound {W : Submodule ℝ Z} {S : Set Z} {y : W}
    {wStar : StrongDual ℝ W} {ε M ε' : ℝ}
    (hinf : ∀ z ∈ W, Metric.infDist z (S ∩ (W : Set Z)) = Metric.infDist z S)
    (hε : 0 < ε) (hε'1 : 3 * ε / 4 < ε') (hε'2 : ε' < ε) (hM : ‖wStar‖ + ε < M)
    (hw : wStar ∈ epsNormalSet (ε / 4) (Subtype.val ⁻¹' S) y) :
    ∃ ρ > (0 : ℝ), ∀ h : W, ‖h‖ ≤ ρ →
      wStar h ≤ M * Metric.infDist (y.val + h.val) S + (ε' / 2) * ‖h‖ := by
  have hyS : y.val ∈ S := (mem_epsNormalSet_iff.1 hw).2.1
  obtain ⟨ρ₁, hρ₁, hball⟩ := (mem_epsNormalSet_iff_exists_pos.1 hw).2.2 _
    (show 0 < (ε' / 2 - ε / 4) / 2 by linarith)
  refine ⟨ρ₁ / 4, by positivity, fun h hh ↦ le_of_forall_pos_le_add fun τ hτ ↦ ?_⟩
  have hd_eq := hinf (y.val + h.val) (W.add_mem y.property h.property)
  have hM_pos : 0 < M := lt_of_le_of_lt (by linarith [norm_nonneg wStar]) hM
  let σ : ℝ := min (ρ₁ / 4) (τ / M)
  obtain ⟨u, ⟨huS, huW⟩, hu_dist⟩ :=
    (Metric.infDist_lt_iff (x := y.val + h.val) (s := S ∩ (W : Set Z)) ⟨y.val, hyS, y.property⟩).1
      (lt_add_of_pos_right _ (lt_min (by positivity) (div_pos hτ hM_pos) : 0 < σ))
  let uW : W := ⟨u, huW⟩
  have hu_norm : ‖y.val + h.val - u‖ < Metric.infDist (y.val + h.val) S + σ := by
    simpa [dist_eq_norm, hd_eq] using hu_dist
  have hd_le : Metric.infDist (y.val + h.val) (S ∩ (W : Set Z)) ≤ ‖h‖ := by
    simpa [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := y.val + h.val) (s := S ∩ (W : Set Z)) ⟨hyS, y.property⟩
  have htri : ‖uW - y‖ ≤ ‖h‖ + ‖y.val + h.val - u‖ := by
    change ‖u - y.val‖ ≤ ‖h.val‖ + ‖y.val + h.val - u‖; rw [add_comm]
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub u (y.val + h.val) y.val
  have h1 := hball uW huS (by linarith [min_le_left (ρ₁ / 4) (τ / M)])
  have h2 : wStar (h - (uW - y)) ≤ ‖wStar‖ * ‖y.val + h.val - u‖ := by
    have hsub : (h - (uW - y)).val = y.val + h.val - u := by simp [uW]; abel
    simpa [hsub] using (Real.le_norm_self _).trans (wStar.le_opNorm (h - (uW - y)))
  have hw_split : wStar h = wStar (uW - y) + wStar (h - (uW - y)) := by
    rw [← map_add]; congr 1; abel
  have hσ2 : M * σ ≤ τ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
    (mul_div_cancel₀ τ hM_pos.ne')
  nlinarith [norm_nonneg h, norm_nonneg (y.val + h.val - u),
    Metric.infDist_nonneg (x := y.val + h.val) (s := S)]

private lemma fabian_sum_mul_le {S₁ S₂ : Set Z} {y₁ y₂ : Z} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 ≤ M) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hK : 0 ≤ K) (hδ : 0 < δ)
    (w : Z) (u : FabianWit Z r) :
    ((∑ i, u.lam i) * M + (∑ i, u.mu i) * M) ≤
      2 * fabianCost S₁ S₂ y₁ y₂ M r ε₁ ε₂ K δ w u / δ := by
  have h1 := fabianTerm_sum_le hM hε₁ u.hlam u.h (S := S₁) (y := y₁) (δ := δ)
  have h2 := fabianTerm_sum_le hM hε₂ u.hmu u.k (S := S₂) (y := y₂) (δ := δ)
  have h3 := fabianTerm_nonneg hM hε₁ hδ.le u.hlam u.h (S := S₁) (y := y₁)
  have h4 := fabianTerm_nonneg hM hε₂ hδ.le u.hmu u.k (S := S₂) (y := y₂)
  rw [le_div_iff₀ hδ]; dsimp only [fabianCost]
  linarith [mul_nonneg hK (norm_nonneg (fabianRem w u))]

private lemma fabian_dom_of_approx {W : Submodule ℝ Z} {S₁ S₂ : Set Z} {y₁ y₂ : W}
    {wStar : StrongDual ℝ W} {M r ε₁ ε₂ K δ : ℝ}
    (hM : 0 < M) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hK : ‖wStar‖ < K) (hδ : 0 < δ)
    (hbd₁ : ∀ h : W, ‖h‖ ≤ r → wStar h ≤ M * Metric.infDist (y₁.val + h.val) S₁ + (ε₁ / 2) * ‖h‖)
    (hbd₂ : ∀ k : W, ‖k‖ ≤ r → (-wStar) k ≤ M * Metric.infDist (y₂.val + k.val) S₂ + (ε₂ / 2) * ‖k‖)
    (happrox : ∀ (w : W) (ρ : ℝ), 0 < ρ → ∀ m : ℕ,
      ∃ y₁d y₂d wd : Z, ∃ u' : FabianWit Z r,
        ‖y₁.val - y₁d‖ < ρ ∧ ‖y₂.val - y₂d‖ < ρ ∧ ‖w.val - wd‖ < ρ ∧
        (∀ i, u'.h i ∈ W) ∧ (∀ i, u'.k i ∈ W) ∧
        fabianCost S₁ S₂ y₁d y₂d M r ε₁ ε₂ K δ wd u' <
          fabianSublinear S₁ S₂ y₁d y₂d M r ε₁ ε₂ K δ wd + 1 / (m + 1 : ℝ))
    (w : W) : wStar w ≤ fabianSublinear S₁ S₂ y₁.val y₂.val M r ε₁ ε₂ K δ w.val := by
  have hK_pos : 0 < K := lt_of_le_of_lt (norm_nonneg wStar) hK
  refine le_csInf ⟨_, ⟨emptyWit r, rfl⟩⟩ ?_; rintro _ ⟨u, rfl⟩
  set T : ℝ := fabianCost S₁ S₂ y₁.val y₂.val M r ε₁ ε₂ K δ w.val u
  have hT_nn : 0 ≤ T := fabianCost_nonneg hM.le hε₁.le hε₂.le hK_pos.le hδ.le _ _
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < τ / 2 by positivity)
  let C₀ : ℝ := K + 2 * (T + K + 2 * T / δ + 1) / δ + 1
  have hC₀_pos : 0 < C₀ := by positivity
  let ρ : ℝ := min 1 ((τ / 4) / C₀)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos (by positivity) hC₀_pos)
  obtain ⟨y₁d, y₂d, wd, u', hd₁, hd₂, hdw, hh'_W, hk'_W, hu'⟩ := happrox w ρ hρ_pos m
  have hshift : fabianCost S₁ S₂ y₁d y₂d M r ε₁ ε₂ K δ wd u ≤ T + (K + 2 * T / δ) * ρ := by
    have hsumM := fabian_sum_mul_le hM.le hε₁.le hε₂.le hK_pos.le hδ w.val u
      (S₁ := S₁) (S₂ := S₂) (y₁ := y₁.val) (y₂ := y₂.val)
    have hn : ‖fabianRem wd u‖ ≤ ‖fabianRem w.val u‖ + ρ := by
      have htri := norm_add_le (fabianRem w.val u) (wd - w.val)
      rw [show fabianRem w.val u + (wd - w.val) = fabianRem wd u by dsimp [fabianRem]; abel,
        norm_sub_rev] at htri; linarith
    have hs1 := fabianTerm_shift_le (S := S₁) (y := y₁d) (y' := y₁.val) (ε := ε₁) (δ := δ) (ρ := ρ)
      hM.le (by rw [norm_sub_rev]; exact hd₁.le) u.hlam u.h
    have hs2 := fabianTerm_shift_le (S := S₂) (y := y₂d) (y' := y₂.val) (ε := ε₂) (δ := δ) (ρ := ρ)
      hM.le (by rw [norm_sub_rev]; exact hd₂.le) u.hmu u.k
    dsimp only [T, fabianCost] at *
    linarith [mul_le_mul_of_nonneg_left hn hK_pos.le, mul_le_mul_of_nonneg_right hsumM hρ_pos.le]
  set T' : ℝ := fabianCost S₁ S₂ y₁d y₂d M r ε₁ ε₂ K δ wd u'
  have hT'_le : T' ≤ T + (K + 2 * T / δ) * ρ + 1 / (m + 1 : ℝ) := by
    have h2 := fabianSublinear_le_cost (S₁ := S₁) (S₂ := S₂) (y₁ := y₁d) (y₂ := y₂d)
      hM.le hε₁.le hε₂.le hK_pos.le hδ.le wd u
    dsimp only [T'] at *; linarith
  let h'W : Fin u'.n → W := fun i ↦ ⟨u'.h i, hh'_W i⟩
  let k'W : Fin u'.n → W := fun i ↦ ⟨u'.k i, hk'_W i⟩
  let remW : W := w - (∑ i, u'.lam i • h'W i) + (∑ i, u'.mu i • k'W i)
  have hw_decomp : wStar w = wStar remW +
      (∑ i, u'.lam i * wStar (h'W i)) + (∑ i, u'.mu i * (-wStar) (k'W i)) := by
    conv_lhs => rw [show w = remW + (∑ i, u'.lam i • h'W i) - (∑ i, u'.mu i • k'W i) by
      dsimp [remW]; abel]
    rw [map_sub, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  have hrem_bd : wStar remW ≤ K * ‖fabianRem wd u'‖ + K * ρ := by
    have htri : ‖remW‖ ≤ ‖fabianRem wd u'‖ + ρ := by
      change ‖remW.val‖ ≤ _
      have hrv : remW.val = fabianRem w.val u' := by simp [remW, fabianRem, h'W, k'W]
      rw [hrv]; have htr := norm_add_le (fabianRem wd u') (w.val - wd)
      rw [show fabianRem wd u' + (w.val - wd) =
          fabianRem w.val u' by dsimp [fabianRem]; abel] at htr
      linarith
    linarith [(Real.le_norm_self _).trans (wStar.le_opNorm remW),
      mul_le_mul_of_nonneg_left htri hK_pos.le, mul_le_mul_of_nonneg_right hK.le (norm_nonneg remW)]
  have hsum1_bd : ∑ i, u'.lam i * wStar (h'W i) ≤
      fabianTerm S₁ y₁d M ε₁ δ u'.lam u'.h + (∑ i, u'.lam i) * M * ρ := by
    refine le_trans ?_ (fabianTerm_shift_le (S := S₁) (y := y₁.val) (y' := y₁d) (ε := ε₁) (δ := δ)
      (ρ := ρ) hM.le hd₁.le u'.hlam u'.h)
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (u'.hlam i)
    have h1 : wStar (h'W i) ≤ M * Metric.infDist (y₁.val + u'.h i) S₁ + (ε₁ / 2) * ‖u'.h i‖ :=
      hbd₁ (h'W i) (u'.hh i)
    nlinarith [mul_nonneg hM.le hδ.le, norm_nonneg (u'.h i)]
  have hsum2_bd : ∑ i, u'.mu i * (-wStar) (k'W i) ≤
      fabianTerm S₂ y₂d M ε₂ δ u'.mu u'.k + (∑ i, u'.mu i) * M * ρ := by
    refine le_trans ?_ (fabianTerm_shift_le (S := S₂) (y := y₂.val) (y' := y₂d) (ε := ε₂) (δ := δ)
      (ρ := ρ) hM.le hd₂.le u'.hmu u'.k)
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (u'.hmu i)
    have h1 : (-wStar) (k'W i) ≤ M * Metric.infDist (y₂.val + u'.k i) S₂ + (ε₂ / 2) * ‖u'.k i‖ :=
      hbd₂ (k'W i) (u'.hk i)
    nlinarith [mul_nonneg hM.le hδ.le, norm_nonneg (u'.k i)]
  have hw_le_T' : wStar w ≤ T' + (K + 2 * T' / δ) * ρ := by
    have hsum'M := fabian_sum_mul_le hM.le hε₁.le hε₂.le hK_pos.le hδ wd u'
      (S₁ := S₁) (S₂ := S₂) (y₁ := y₁d) (y₂ := y₂d)
    dsimp only [T', fabianCost] at *; linarith [mul_le_mul_of_nonneg_right hsum'M hρ_pos.le]
  have hT'_cap : T' ≤ T + K + 2 * T / δ + 1 := by
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hm1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith [show 0 ≤ K + 2 * T / δ by positivity]
  have hC₀_err : (K + 2 * T / δ) * ρ + (K + 2 * T' / δ) * ρ ≤ τ / 2 := by
    have hsum_le : (K + 2 * T / δ) + (K + 2 * T' / δ) ≤ 2 * C₀ := by
      have h1 : 2 * T / δ ≤ 2 * (T + K + 2 * T / δ + 1) / δ :=
        div_le_div_of_nonneg_right (by linarith [show 0 ≤ K + 2 * T / δ + 1 by positivity]) hδ.le
      have h2 : 2 * T' / δ ≤ 2 * (T + K + 2 * T / δ + 1) / δ :=
        div_le_div_of_nonneg_right (by linarith) hδ.le
      dsimp only [C₀]; linarith
    have hρ_bd : C₀ * ρ ≤ τ / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le).trans_eq
        (mul_div_cancel₀ _ hC₀_pos.ne')
    nlinarith
  linarith

private lemma fabian_extend_from_dom (hZ : IsAsplundSpace Z) {W : Submodule ℝ Z}
    {S₁ S₂ : Set Z} {y₁ y₂ : W} {wStar : StrongDual ℝ W} {M r ε₁ ε₂ ε₁' ε₂' K : ℝ}
    (hM : 0 < M) (hr : 0 < r) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₁'0 : 0 < ε₁')
    (hε₁'2 : ε₁' < ε₁) (hε₂'0 : 0 < ε₂') (hε₂'2 : ε₂' < ε₂) (hK0 : 0 < K)
    (hK2 : K ≤ ‖wStar‖ + 2) (hy₁S : y₁.val ∈ S₁) (hy₂S : y₂.val ∈ S₂)
    (hdom : ∀ n : ℕ, ∀ w : W,
      wStar w ≤ fabianSublinear S₁ S₂ y₁.val y₂.val M r ε₁' ε₂' K (1 / (n + 1 : ℝ)) w.val) :
    ∃ zStar : StrongDual ℝ Z, (∀ w : W, zStar w = wStar w) ∧ ‖zStar‖ ≤ ‖wStar‖ + 2 ∧
      zStar ∈ epsNormalSet ε₁ S₁ y₁.val ∧ -zStar ∈ epsNormalSet ε₂ S₂ y₂.val := by
  have hseq : ∀ n : ℕ, ∃ zStar : StrongDual ℝ Z,
      (∀ w : W, zStar w = wStar w) ∧ ‖zStar‖ ≤ K ∧
      (∀ h : Z, ‖h‖ ≤ r → zStar h ≤
        M * (Metric.infDist (y₁.val + h) S₁ + 1 / (n + 1 : ℝ)) + ε₁' * ‖h‖) ∧
      (∀ k : Z, ‖k‖ ≤ r → -zStar k ≤
        M * (Metric.infDist (y₂.val + k) S₂ + 1 / (n + 1 : ℝ)) + ε₂' * ‖k‖) := fun n ↦ by
    have hδ : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    let p := fabianSublinear S₁ S₂ y₁.val y₂.val M r ε₁' ε₂' K (1 / (n + 1 : ℝ))
    obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear ⟨W, wStar.toLinearMap⟩ p
      (fun c hc x ↦ fabianSublinear_pos_hom hM.le hε₁'0.le hε₂'0.le hK0.le hδ.le hc x)
      (fun x y ↦ fabianSublinear_subadd hM.le hε₁'0.le hε₂'0.le hK0.le hδ.le x y) (hdom n)
    have hpK : ∀ x : Z, p x ≤ K * ‖x‖ := fun x ↦
      (fabianSublinear_le_cost hM.le hε₁'0.le hε₂'0.le hK0.le hδ.le x (emptyWit r)).trans_eq
        (by unfold fabianCost fabianRem emptyWit fabianTerm; simp [Finset.univ_eq_empty])
    have hg_bdd : ∀ x : Z, ‖g x‖ ≤ K * ‖x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have h2 := (hg_le (-x)).trans (hpK (-x)); rw [map_neg, norm_neg] at h2
      exact ⟨by linarith, (hg_le x).trans (hpK x)⟩
    refine ⟨g.mkContinuous K hg_bdd, fun w ↦ hg_ext w,
      ContinuousLinearMap.opNorm_le_bound _ hK0.le hg_bdd, fun h hh ↦ ?_, fun k hk ↦ ?_⟩
    · let u : FabianWit Z r := ⟨1, fun _ ↦ 1, fun _ ↦ h, fun _ ↦ 0, fun _ ↦ 0,
        fun _ ↦ zero_le_one, fun _ ↦ hh, fun _ ↦ le_rfl, fun _ ↦ by simp [hr.le]⟩
      simpa [fabianCost, fabianRem, fabianTerm, u] using (hg_le h).trans
        (fabianSublinear_le_cost hM.le hε₁'0.le hε₂'0.le hK0.le hδ.le h u)
    · let u : FabianWit Z r := ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ k,
        fun _ ↦ le_rfl, fun _ ↦ by simp [hr.le], fun _ ↦ zero_le_one, fun _ ↦ hk⟩
      simpa [fabianCost, fabianRem, fabianTerm, u, map_neg] using (hg_le (-k)).trans
        (fabianSublinear_le_cost hM.le hε₁'0.le hε₂'0.le hK0.le hδ.le (-k) u)
  choose zSeq hz_ext hz_norm hz₁ hz₂ using hseq
  obtain ⟨φ, zStar, hφ, hweak⟩ :=
    exists_subseq_tendsto_weakDual_of_isAsplundSpace hZ ⟨K, hz_norm⟩
  have heval : ∀ z : Z, Tendsto (fun n ↦ zSeq (φ n) z) atTop (𝓝 (zStar z)) :=
    WeakDual.tendsto_iff_forall_eval_tendsto.1 hweak
  have hinv0 : Tendsto (fun n ↦ (1 : ℝ) / (φ n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hcone : ∀ {S : Set Z} {y : Z} {ε ε' : ℝ} {ζ : StrongDual ℝ Z} (gSeq : ℕ → Z → ℝ),
      0 < ε → ε' < ε → y ∈ S → (∀ z : Z, Tendsto (fun n ↦ gSeq n z) atTop (𝓝 (ζ z))) →
      (∀ n, ∀ v : Z, ‖v‖ ≤ r → gSeq n v ≤
        M * (Metric.infDist (y + v) S + 1 / (φ n + 1 : ℝ)) + ε' * ‖v‖) →
      ζ ∈ epsNormalSet ε S y := by
    intro S y ε ε' ζ gSeq hε hε' hyS hev hbd
    rw [mem_epsNormalSet_iff_exists_pos]
    refine ⟨hε.le, hyS, fun η hη ↦ ⟨r, hr, fun u huS hu ↦ ?_⟩⟩
    have hinf0 : Metric.infDist (y + (u - y)) S = 0 := by
      simpa [add_sub_cancel] using Metric.infDist_zero_of_mem huS
    have hlim : Tendsto (fun n ↦ M * (Metric.infDist (y + (u - y)) S + 1 / (φ n + 1 : ℝ)) +
        ε' * ‖u - y‖) atTop (𝓝 (ε' * ‖u - y‖)) := by
      simp only [hinf0, zero_add]; simpa using (hinv0.const_mul M).add_const (ε' * ‖u - y‖)
    nlinarith [le_of_tendsto_of_tendsto (hev (u - y)) hlim
      (Eventually.of_forall fun n ↦ hbd n (u - y) hu.le), norm_nonneg (u - y)]
  refine ⟨zStar, fun w ↦ tendsto_nhds_unique (heval w.val) (by simp [hz_ext]),
    (ContinuousLinearMap.opNorm_le_bound _ hK0.le fun z ↦ le_of_tendsto (heval z).norm
      (Eventually.of_forall fun n ↦ ((zSeq (φ n)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hz_norm (φ n)) (norm_nonneg z)))).trans hK2,
    hcone (fun n z ↦ zSeq (φ n) z) hε₁ hε₁'2 hy₁S heval (fun n v hv ↦ hz₁ (φ n) v hv),
    hcone (fun n z ↦ -zSeq (φ n) z) hε₂ hε₂'2 hy₂S (fun z ↦ (heval z).neg)
      (fun n v hv ↦ hz₂ (φ n) v hv)⟩

private abbrev QPos := {q : ℚ // 0 < q}

private abbrev FabianParam := QPos × QPos × QPos × QPos × QPos × QPos

private lemma exists_fabian_subspace_data {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] (P : Z →L[ℝ] Z) :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧ TopologicalSpace.SeparableSpace W ∧
      (∀ z ∈ W, P z ∈ W) ∧
      (∀ z ∈ W, Metric.infDist z (S₁ ∩ (W : Set Z)) = Metric.infDist z S₁) ∧
      (∀ z ∈ W, Metric.infDist z (S₂ ∩ (W : Set Z)) = Metric.infDist z S₂) ∧
      ∀ (y₁ y₂ w : W) (q : FabianParam) (ρ : ℝ), 0 < ρ → ∀ m : ℕ,
        ∃ y₁d y₂d wd : Z, ∃ u' : FabianWit Z (q.2.1.val : ℝ),
          ‖y₁.val - y₁d‖ < ρ ∧ ‖y₂.val - y₂d‖ < ρ ∧ ‖w.val - wd‖ < ρ ∧
          (∀ i, u'.h i ∈ W) ∧ (∀ i, u'.k i ∈ W) ∧
          fabianCost S₁ S₂ y₁d y₂d q.1.val q.2.1.val q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.1.val
            q.2.2.2.2.2.val wd u' <
          fabianSublinear S₁ S₂ y₁d y₂d q.1.val q.2.1.val q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.1.val
            q.2.2.2.2.2.val wd + 1 / (m + 1 : ℝ) := by
  classical
  have hnear₁ : ∀ (u : Z) (m : ℕ), ∃ a ∈ S₁, dist u a < Metric.infDist u S₁ + 1 / (m + 1 : ℝ) :=
    fun u m ↦ (Metric.infDist_lt_iff hS₁).1 (lt_add_of_pos_right _ (by positivity))
  have hnear₂ : ∀ (u : Z) (m : ℕ), ∃ a ∈ S₂, dist u a < Metric.infDist u S₂ + 1 / (m + 1 : ℝ) :=
    fun u m ↦ (Metric.infDist_lt_iff hS₂).1 (lt_add_of_pos_right _ (by positivity))
  choose a₁ ha₁_mem ha₁_dist using hnear₁
  choose a₂ ha₂_mem ha₂_dist using hnear₂
  have hwit : ∀ (y₁ y₂ w : Z) (q : FabianParam) (m : ℕ),
      ∃ u : FabianWit Z (q.2.1.val : ℝ),
        fabianCost S₁ S₂ y₁ y₂ q.1.val q.2.1.val q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.1.val
          q.2.2.2.2.2.val w u <
        fabianSublinear S₁ S₂ y₁ y₂ q.1.val q.2.1.val q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.1.val
          q.2.2.2.2.2.val w + 1 / (m + 1 : ℝ) := fun y₁ y₂ w q m ↦ by
    have hne : (Set.range (fabianCost S₁ S₂ y₁ y₂ q.1.val q.2.1.val q.2.2.1.val q.2.2.2.1.val
        q.2.2.2.2.1.val q.2.2.2.2.2.val w)).Nonempty := ⟨_, ⟨emptyWit _, rfl⟩⟩
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne (by positivity : (0 : ℝ) < 1 / (m + 1))
    exact ⟨u, hlt⟩
  choose witSel hwitSel using hwit
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense W₀
  let stepSet : Set Z → Set Z := fun B ↦
    let D := qSpanSet B
    B ∪ (P '' D) ∪ (⋃ u : D, ⋃ m : ℕ, {a₁ u.val m, a₂ u.val m}) ∪
      (⋃ y₁ : D, ⋃ y₂ : D, ⋃ w : D, ⋃ q : FabianParam, ⋃ m : ℕ,
        Set.range (witSel y₁.val y₂.val w.val q m).h ∪ Set.range (witSel y₁.val y₂.val w.val q m).k)
  let A : ℕ → Set Z := Nat.rec (Subtype.val '' D₀) (fun _ B ↦ stepSet B)
  have hA_cnt : ∀ k, (A k).Countable := fun k ↦ by
    induction k with
    | zero => exact hD₀_cnt.image Subtype.val
    | succ k ih =>
      have hD := qSpanSet_countable ih; have : Countable (qSpanSet (A k)) := hD.to_subtype
      exact ((ih.union (hD.image P)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          (Set.countable_singleton _).union (Set.countable_singleton _))).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
            Set.countable_iUnion fun _ ↦ (Set.countable_range _).union (Set.countable_range _))
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl (Or.inl (Or.inl hx))
  let Ainf : Set Z := ⋃ k, A k
  let W : Submodule ℝ Z := (Submodule.span ℝ Ainf).topologicalClosure
  have hW_closed : IsClosed (W : Set Z) := Submodule.isClosed_topologicalClosure _
  have hA_sub_W : ∀ k, A k ⊆ W := fun k _ hx ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨k, hx⟩))
  have hD_dense : ∀ x ∈ W, ∀ ρ > (0 : ℝ), ∃ k, ∃ d ∈ qSpanSet (A k), ‖x - d‖ < ρ :=
    fun x hx ρ hρ ↦ by
      obtain ⟨y, ⟨f, rfl⟩, hy⟩ := qSpanSet_dense_closure_span x hx ρ hρ
      choose idx hidx using fun b : Ainf ↦ Set.mem_iUnion.1 b.property
      let k := f.support.sup idx
      have hk : ∀ b ∈ f.support, b.val ∈ A k := fun b hb ↦ hA_mono (Finset.le_sup hb) (hidx b)
      let sA : Finset ↥(A k) := f.support.attach.image fun b ↦ ⟨b.val.val, hk b.val b.property⟩
      let g : ↥(A k) →₀ ℚ := Finsupp.onFinset sA
        (fun a ↦ f ⟨a.val, Set.mem_iUnion.2 ⟨k, a.property⟩⟩) fun a ha ↦
          Finset.mem_image.2 ⟨⟨⟨a.val, Set.mem_iUnion.2 ⟨k, a.property⟩⟩,
              Finsupp.mem_support_iff.2 ha⟩,
            Finset.mem_attach _ _, rfl⟩
      have hgf : (g.sum fun a r ↦ (r : ℝ) • a.val) = f.sum fun b r ↦ (r : ℝ) • b.val := by
        rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (by simp),
          Finset.sum_image (by
            rintro ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h
            simp only [Subtype.mk.injEq] at h; ext; exact h),
          Finsupp.sum, ← Finset.sum_attach f.support]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      exact ⟨k, _, ⟨g, rfl⟩, by simpa [hgf] using hy⟩
  have hW₀_le : W₀ ≤ W := fun x hx ↦ by
    change x ∈ (W : Set Z); rw [← hW_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨⟨y, hyW₀⟩, hyD₀, hdist⟩ := Metric.mem_closure_iff.1 (hD₀_dense ⟨x, hx⟩) ε hε
    exact ⟨y, hA_sub_W 0 ⟨⟨y, hyW₀⟩, hyD₀, rfl⟩, hdist⟩
  have hW_sep : TopologicalSpace.SeparableSpace W := by
    have : Countable (qSpanSet Ainf) :=
      (qSpanSet_countable (Set.countable_iUnion hA_cnt)).to_subtype
    exact TopologicalSpace.SeparableSpace.of_denseRange
      (fun u : qSpanSet Ainf ↦
        (⟨u.val, Submodule.le_topologicalClosure _ (qSpanSet_subset_span Ainf u.property)⟩ : W))
      (Metric.denseRange_iff.2 fun ⟨x, hx⟩ ε hε ↦ by
        obtain ⟨y, hy, hxy⟩ := qSpanSet_dense_closure_span x hx ε hε
        exact ⟨⟨y, hy⟩, by simpa [dist_eq_norm] using hxy⟩)
  have hP_inv : ∀ z ∈ W, P z ∈ W := fun z hz ↦ by
    change P z ∈ (W : Set Z); rw [← hW_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, d, hd, hzd⟩ := hD_dense z hz (ε / (‖P‖ + 1)) (div_pos hε (by positivity))
    refine ⟨P d, hA_sub_W (k + 1) (Or.inl (Or.inl (Or.inr ⟨d, hd, rfl⟩))), ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (P.le_opNorm _).trans_lt <| (mul_le_mul_of_nonneg_left hzd.le (norm_nonneg P)).trans_lt <|
      (mul_lt_mul_of_pos_right (lt_add_one ‖P‖) (div_pos hε (by positivity))).trans_eq
        (mul_div_cancel₀ ε (by positivity))
  have hinf_eq : ∀ {S : Set Z},
      (∀ k (u : qSpanSet (A k)) (m : ℕ),
        ∃ a ∈ S ∩ (W : Set Z), dist u.val a < Metric.infDist u.val S + 1 / (m + 1 : ℝ)) →
      ∀ y ∈ W, Metric.infDist y (S ∩ (W : Set Z)) = Metric.infDist y S :=
    fun {S} happrox y hy ↦ by
      obtain ⟨a₀, ha₀, _⟩ := happrox 0 ⟨0, ⟨0, by simp⟩⟩ 0
      refine le_antisymm (le_of_forall_pos_le_add fun τ hτ ↦ ?_)
        (Metric.infDist_le_infDist_of_subset Set.inter_subset_left ⟨a₀, ha₀⟩)
      obtain ⟨k, u, hu, hyu⟩ := hD_dense y hy (τ / 3) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < τ / 3 by positivity)
      obtain ⟨a, ha, hua⟩ := happrox k ⟨u, hu⟩ m
      have h1 := Metric.infDist_le_dist_of_mem (x := y) ha
      have h2 : dist y a ≤ ‖y - u‖ + dist u a := by
        simpa [dist_eq_norm] using dist_triangle y u a
      have h3 : Metric.infDist u S ≤ Metric.infDist y S + ‖y - u‖ := by
        simpa [dist_comm u y, dist_eq_norm] using
          Metric.infDist_le_infDist_add_dist (x := u) (y := y) (s := S)
      dsimp only at hua; linarith
  refine ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv,
    hinf_eq fun k u m ↦ ⟨a₁ u.val m, ⟨ha₁_mem u.val m, hA_sub_W (k + 1) (Or.inl (Or.inr
      (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨m, Or.inl rfl⟩⟩)))⟩, ha₁_dist u.val m⟩,
    hinf_eq fun k u m ↦ ⟨a₂ u.val m, ⟨ha₂_mem u.val m, hA_sub_W (k + 1) (Or.inl (Or.inr
      (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨m, Or.inr rfl⟩⟩)))⟩, ha₂_dist u.val m⟩,
    fun y₁ y₂ v q ρ hρ m ↦ ?_⟩
  obtain ⟨k₁, d₁, hd₁, hr₁⟩ := hD_dense y₁.val y₁.property ρ hρ
  obtain ⟨k₂, d₂, hd₂, hr₂⟩ := hD_dense y₂.val y₂.property ρ hρ
  obtain ⟨k₃, d₃, hd₃, hr₃⟩ := hD_dense v.val v.property ρ hρ
  let k := max k₁ (max k₂ k₃)
  have hd₁' := qSpanSet_mono (hA_mono (le_max_left k₁ (max k₂ k₃))) hd₁
  have hd₂' := qSpanSet_mono (hA_mono ((le_max_left k₂ k₃).trans (le_max_right k₁ (max k₂ k₃)))) hd₂
  have hd₃' :=
    qSpanSet_mono (hA_mono ((le_max_right k₂ k₃).trans (le_max_right k₁ (max k₂ k₃)))) hd₃
  refine ⟨d₁, d₂, d₃, witSel d₁ d₂ d₃ q m, hr₁, hr₂, hr₃,
    fun i ↦ hA_sub_W (k + 1) (Or.inr (Set.mem_iUnion.2 ⟨⟨d₁, hd₁'⟩,
      Set.mem_iUnion.2 ⟨⟨d₂, hd₂'⟩, Set.mem_iUnion.2 ⟨⟨d₃, hd₃'⟩,
        Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨m, Or.inl ⟨i, rfl⟩⟩⟩⟩⟩⟩)),
    fun i ↦ hA_sub_W (k + 1) (Or.inr (Set.mem_iUnion.2 ⟨⟨d₁, hd₁'⟩,
      Set.mem_iUnion.2 ⟨⟨d₂, hd₂'⟩, Set.mem_iUnion.2 ⟨⟨d₃, hd₃'⟩,
        Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨m, Or.inr ⟨i, rfl⟩⟩⟩⟩⟩⟩)),
    hwitSel d₁ d₂ d₃ q m⟩

/-- Operator-invariant Fabian two-set separable extension theorem: in an Asplund space `Z`, any
separable subspace `W₀` is contained in a closed separable `P`-invariant subspace `W` such that
opposing `ε`-normals to two nonempty sets `S₁, S₂` on `W` extend simultaneously to opposing
`ε`-normals on `Z` with `‖zStar‖ ≤ ‖wStar‖ + 2`. -/
theorem exists_separable_two_set_extension_invariant
    (hZ : IsAsplundSpace Z) {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] (P : Z →L[ℝ] Z) :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧
      TopologicalSpace.SeparableSpace W ∧ (∀ z ∈ W, P z ∈ W) ∧
      ∀ (y₁ y₂ : W) (wStar : StrongDual ℝ W) (ε₁ ε₂ : ℝ),
        0 < ε₁ → 0 < ε₂ →
        wStar ∈ epsNormalSet (ε₁ / 4) (Subtype.val ⁻¹' S₁) y₁ →
        -wStar ∈ epsNormalSet (ε₂ / 4) (Subtype.val ⁻¹' S₂) y₂ →
        ∃ zStar : StrongDual ℝ Z,
          (∀ w : W, zStar w = wStar w) ∧ ‖zStar‖ ≤ ‖wStar‖ + 2 ∧
          zStar ∈ epsNormalSet ε₁ S₁ y₁.val ∧ -zStar ∈ epsNormalSet ε₂ S₂ y₂.val := by
  obtain ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv, hinf₁, hinf₂, hwit_approx⟩ :=
    exists_fabian_subspace_data hS₁ hS₂ W₀ P
  refine ⟨W, hW₀_le, hW_closed, hW_sep, hP_inv,
    fun y₁ y₂ wStar ε₁ ε₂ hε₁ hε₂ hw₁ hw₂ ↦ ?_⟩
  obtain ⟨Mq, hMq1, _⟩ := exists_rat_btwn
    (show ‖wStar‖ + max ε₁ ε₂ + 1 < ‖wStar‖ + max ε₁ ε₂ + 2 by linarith)
  obtain ⟨Kq, hKq1, hKq2⟩ :=
    exists_rat_btwn (show ‖wStar‖ + 1 < ‖wStar‖ + 2 by linarith)
  obtain ⟨ε₁q, hε₁q1, hε₁q2⟩ := exists_rat_btwn (show 3 * ε₁ / 4 < ε₁ by linarith)
  obtain ⟨ε₂q, hε₂q1, hε₂q2⟩ := exists_rat_btwn (show 3 * ε₂ / 4 < ε₂ by linarith)
  have hM_pos : (0 : ℝ) < Mq := by linarith [norm_nonneg wStar, le_max_left ε₁ ε₂]
  have hK_pos : (0 : ℝ) < Kq := by linarith [norm_nonneg wStar]
  have hε₁q_pos : (0 : ℝ) < ε₁q := by linarith
  have hε₂q_pos : (0 : ℝ) < ε₂q := by linarith
  obtain ⟨ρ₁, hρ₁, hbd₁⟩ := mem_epsNormalSet_dist_bound (M := Mq)
    hinf₁ hε₁ hε₁q1 hε₁q2 (by linarith [le_max_left ε₁ ε₂]) hw₁
  obtain ⟨ρ₂, hρ₂, hbd₂⟩ := mem_epsNormalSet_dist_bound (M := Mq)
    hinf₂ hε₂ hε₂q1 hε₂q2 (by rw [norm_neg]; linarith [le_max_right ε₁ ε₂]) hw₂
  obtain ⟨rq, hrq_pos, hrq_le⟩ :=
    exists_rat_btwn (show (0 : ℝ) < min ρ₁ ρ₂ by positivity)
  refine fabian_extend_from_dom hZ hM_pos hrq_pos hε₁ hε₂ hε₁q_pos hε₁q2
    hε₂q_pos hε₂q2 hK_pos hKq2.le (mem_epsNormalSet_iff.1 hw₁).2.1
    (mem_epsNormalSet_iff.1 hw₂).2.1 fun n w ↦ ?_
  let δq : QPos := ⟨(1 : ℚ) / (n + 1 : ℚ), by positivity⟩
  let q : FabianParam := (⟨Mq, by exact_mod_cast hM_pos⟩, ⟨rq, by exact_mod_cast hrq_pos⟩,
    ⟨ε₁q, by exact_mod_cast hε₁q_pos⟩, ⟨ε₂q, by exact_mod_cast hε₂q_pos⟩,
    ⟨Kq, by exact_mod_cast hK_pos⟩, δq)
  rw [show 1 / (n + 1 : ℝ) = (δq.val : ℝ) by simp [δq]]
  exact fabian_dom_of_approx hM_pos hε₁q_pos hε₂q_pos (by linarith) (by exact_mod_cast δq.property)
    (fun h hh ↦ hbd₁ h (hh.trans (hrq_le.le.trans (min_le_left _ _))))
    (fun k hk ↦ hbd₂ k (hk.trans (hrq_le.le.trans (min_le_right _ _))))
    (fun v ρ hρ m ↦ hwit_approx y₁ y₂ v q ρ hρ m) w

/-- Fabian two-set separable extension theorem: in an Asplund space `Z`, any separable subspace
`W₀` is contained in a closed separable subspace `W` such that opposing `ε`-normals to two
nonempty sets `S₁, S₂` on `W` extend simultaneously to opposing `ε`-normals on `Z` with
`‖zStar‖ ≤ ‖wStar‖ + 2`. -/
theorem exists_separable_two_set_extension
    (hZ : IsAsplundSpace Z) {S₁ S₂ : Set Z} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (W₀ : Submodule ℝ Z) [TopologicalSpace.SeparableSpace W₀] :
    ∃ W : Submodule ℝ Z, W₀ ≤ W ∧ IsClosed (W : Set Z) ∧
      TopologicalSpace.SeparableSpace W ∧
      ∀ (y₁ y₂ : W) (wStar : StrongDual ℝ W) (ε₁ ε₂ : ℝ),
        0 < ε₁ → 0 < ε₂ →
        wStar ∈ epsNormalSet (ε₁ / 4) (Subtype.val ⁻¹' S₁) y₁ →
        -wStar ∈ epsNormalSet (ε₂ / 4) (Subtype.val ⁻¹' S₂) y₂ →
        ∃ zStar : StrongDual ℝ Z,
          (∀ w : W, zStar w = wStar w) ∧ ‖zStar‖ ≤ ‖wStar‖ + 2 ∧
          zStar ∈ epsNormalSet ε₁ S₁ y₁.val ∧ -zStar ∈ epsNormalSet ε₂ S₂ y₂.val := by
  obtain ⟨W, hW₀, hcl, hsep, _, hext⟩ :=
    exists_separable_two_set_extension_invariant hZ hS₁ hS₂ W₀ (ContinuousLinearMap.id ℝ Z)
  exact ⟨W, hW₀, hcl, hsep, hext⟩

end FabianExtension

section EpigraphBridge

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Any non-horizontal $\varepsilon$-normal `(xStar, -lam)` (`0 < lam`, `0 ≤ ε < lam / 2`) to the
epigraph of an extended-real function `f : X → EReal` avoiding `⊥`, finite and lower
semicontinuous at `x₁`, yields an analytic subgradient `lam⁻¹ • xStar` of `f` at `x₁` with
precision `(2 * ε / lam ^ 2) * (‖xStar‖ + lam)`. -/
theorem smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph_ereal
    {f : X → EReal} {x₁ : X} {xStar : StrongDual ℝ X} {lam ε : ℝ}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f x₁ ≠ ⊤) (hf : LowerSemicontinuousAt f x₁)
    (hlam : 0 < lam) (hε0 : 0 ≤ ε) (hε : ε < lam / 2)
    (hmem : xStar.comp (ContinuousLinearMap.fst ℝ X ℝ) +
        (-lam) • ContinuousLinearMap.snd ℝ X ℝ ∈
        epsNormalSet ε (epigraphSet f) (x₁, (f x₁).toReal)) :
    lam⁻¹ • xStar ∈ analyticEpsSubdiff ((2 * ε / lam ^ 2) * (‖xStar‖ + lam)) f x₁ := by
  rw [mem_analyticEpsSubdiff_iff]
  refine ⟨by positivity, hf_bot x₁, hf_top, fun η hη ↦ ?_⟩
  let η₁ : ℝ := min ((lam / 2 - ε) / 2) (η * lam ^ 2 / (2 * (‖xStar‖ + lam)))
  have hη₁_pos : 0 < η₁ := lt_min (by linarith) (div_pos (by positivity) (by positivity))
  have hη₁_half : ε + η₁ < lam / 2 := by
    have : η₁ ≤ (lam / 2 - ε) / 2 := min_le_left _ _; linarith
  have hη₁_err : (2 * (ε + η₁) / lam ^ 2) * (‖xStar‖ + lam) ≤
      (2 * ε / lam ^ 2) * (‖xStar‖ + lam) + η := by
    have h1 : η₁ ≤ η * lam ^ 2 / (2 * (‖xStar‖ + lam)) := min_le_right _ _
    have hpos : 0 < 2 * (‖xStar‖ + lam) := by positivity
    have h2 : 2 * η₁ * (‖xStar‖ + lam) ≤ η * lam ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
    have h3 : (2 * η₁ / lam ^ 2) * (‖xStar‖ + lam) ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hlam)]; linarith
    linarith [show (2 * (ε + η₁) / lam ^ 2) * (‖xStar‖ + lam) =
      (2 * ε / lam ^ 2) * (‖xStar‖ + lam) +
        (2 * η₁ / lam ^ 2) * (‖xStar‖ + lam) by ring]
  obtain ⟨δ, hδ, hball⟩ := (mem_epsNormalSet_iff_exists_pos.1 hmem).2.2 η₁ hη₁_pos
  have hrad : 0 < min δ (lam * δ / (‖xStar‖ + 1)) :=
    lt_min hδ (div_pos (mul_pos hlam hδ) (by positivity))
  let r₁ : ℝ := (f x₁).toReal
  have hlt_lsc : ((r₁ - δ : ℝ) : EReal) < f x₁ := by
    rw [← EReal.coe_toReal hf_top (hf_bot x₁), EReal.coe_lt_coe_iff]; dsimp [r₁]; linarith
  filter_upwards [Metric.ball_mem_nhds x₁ hrad, hf ((r₁ - δ : ℝ) : EReal) hlt_lsc] with
    y hy_norm hy_lsc
  rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_top
  · rw [hfy_top]; exact le_top
  let ry : ℝ := (f y).toReal
  have hfy_eq : f y = (ry : EReal) := (EReal.coe_toReal hfy_top (hf_bot y)).symm
  have hy_lsc_real : r₁ - δ < ry := by
    change ((r₁ - δ : ℝ) : EReal) < f y at hy_lsc
    rwa [hfy_eq, EReal.coe_lt_coe_iff] at hy_lsc
  have hy_min : ‖y - x₁‖ < min δ (lam * δ / (‖xStar‖ + 1)) := by
    simpa [dist_eq_norm] using hy_norm
  have hy_δ : ‖y - x₁‖ < δ := hy_min.trans_le (min_le_left _ _)
  have hy_big : ‖y - x₁‖ < lam * δ / (‖xStar‖ + 1) := hy_min.trans_le (min_le_right _ _)
  let C₁ : ℝ := (2 * (ε + η₁) / lam) * (‖xStar‖ + lam)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  rw [hfy_eq, EReal.coe_le_coe_iff]
  suffices hmul : xStar (y - x₁) - lam * (ry - r₁) ≤ C₁ * ‖y - x₁‖ by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hlam.le)
    have hl : lam⁻¹ * (xStar (y - x₁) - lam * (ry - r₁)) =
        lam⁻¹ * xStar (y - x₁) - (ry - r₁) := by field_simp
    have hr : lam⁻¹ * (C₁ * ‖y - x₁‖) =
        ((2 * (ε + η₁) / lam ^ 2) * (‖xStar‖ + lam)) * ‖y - x₁‖ := by
      dsimp [C₁]; field_simp
    have hstep := mul_le_mul_of_nonneg_right hη₁_err (norm_nonneg (y - x₁))
    change r₁ + lam⁻¹ * xStar (y - x₁) - _ ≤ ry; linarith
  by_cases hup : r₁ + δ ≤ ry
  · have h1 := (Real.le_norm_self _).trans (xStar.le_opNorm (y - x₁))
    have h2 : (‖xStar‖ + 1) * ‖y - x₁‖ ≤ lam * δ :=
      ((lt_div_iff₀' (by positivity)).1 hy_big).le
    nlinarith [mul_nonneg hC₁_nn (norm_nonneg (y - x₁)), norm_nonneg (y - x₁)]
  push Not at hup
  have hpn : ‖((y, ry) : X × ℝ) - (x₁, r₁)‖ < δ := by
    change max ‖y - x₁‖ ‖ry - r₁‖ < δ; rw [Real.norm_eq_abs, max_lt_iff, abs_lt]
    exact ⟨hy_δ, by linarith, by linarith⟩
  have hraw' : xStar (y - x₁) - lam * (ry - r₁) ≤ (ε + η₁) * max ‖y - x₁‖ |ry - r₁| := by
    simpa [Prod.norm_def, Real.norm_eq_abs, r₁] using
      hball (y, ry) (mem_epigraphSet_iff.2 (by rw [hfy_eq])) hpn
  by_cases hge : r₁ ≤ ry
  · rw [abs_of_nonneg (sub_nonneg.2 hge)] at hraw'
    by_cases hmax : ry - r₁ ≤ ‖y - x₁‖
    · rw [max_eq_left hmax] at hraw'
      have hc : ε + η₁ ≤ C₁ := by
        dsimp [C₁]; rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; nlinarith [norm_nonneg xStar]
      exact hraw'.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    · rw [max_eq_right (le_of_not_ge hmax)] at hraw'
      by_cases hxneg : xStar (y - x₁) ≤ 0
      · linarith [mul_nonneg hC₁_nn (norm_nonneg (y - x₁)),
          mul_nonneg hlam.le (sub_nonneg.2 hge)]
      push Not at hxneg
      have hden : 0 < lam + (ε + η₁) := by positivity
      have hΔ : xStar (y - x₁) / (lam + (ε + η₁)) ≤ ry - r₁ :=
        (div_le_iff₀ hden).2 (by linarith)
      have hsub : xStar (y - x₁) - lam * (ry - r₁) ≤
          ((ε + η₁) / (lam + (ε + η₁))) * xStar (y - x₁) := by
        have h1 := mul_le_mul_of_nonneg_left hΔ hlam.le
        linarith [show xStar (y - x₁) - lam * (xStar (y - x₁) / (lam + (ε + η₁))) =
          ((ε + η₁) / (lam + (ε + η₁))) * xStar (y - x₁) by field_simp; ring]
      have hx_le := (Real.le_norm_self _).trans (xStar.le_opNorm (y - x₁))
      have hfrac : (ε + η₁) / (lam + (ε + η₁)) ≤ 2 * (ε + η₁) / lam := by
        rw [div_le_div_iff₀ hden hlam]; nlinarith
      have hfin : ((ε + η₁) / (lam + (ε + η₁))) * (‖xStar‖ * ‖y - x₁‖) ≤
          C₁ * ‖y - x₁‖ := by
        dsimp [C₁]
        have h1 := mul_le_mul_of_nonneg_right hfrac
          (mul_nonneg (norm_nonneg xStar) (norm_nonneg (y - x₁)))
        linarith [show 0 ≤ (2 * (ε + η₁) / lam) * lam * ‖y - x₁‖ by positivity]
      exact hsub.trans ((mul_le_mul_of_nonneg_left hx_le (by positivity)).trans hfin)
  · push Not at hge
    set Δ : ℝ := r₁ - ry
    have habs : |ry - r₁| = Δ := by rw [abs_of_neg (by linarith)]; dsimp [Δ]; ring
    have hfΔ : ry - r₁ = -Δ := by dsimp [Δ]; ring
    rw [habs, hfΔ] at hraw'
    have hmax_le : max ‖y - x₁‖ Δ ≤ ‖y - x₁‖ + Δ :=
      max_le (by linarith) (by linarith [norm_nonneg (y - x₁)])
    have h1 : xStar (y - x₁) + lam * Δ ≤ (ε + η₁) * (‖y - x₁‖ + Δ) :=
      (by linarith : xStar (y - x₁) + lam * Δ ≤ _).trans
        (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    have hx_neg : -xStar (y - x₁) ≤ ‖xStar‖ * ‖y - x₁‖ := by
      have hle := (Real.le_norm_self _).trans (xStar.le_opNorm (-(y - x₁)))
      rwa [map_neg, norm_neg] at hle
    have hΔ_bd : Δ ≤ (2 / lam) * (‖xStar‖ + lam / 2) * ‖y - x₁‖ := by
      have h2 : (lam / 2) * Δ ≤ (‖xStar‖ + lam / 2) * ‖y - x₁‖ := by
        nlinarith [norm_nonneg (y - x₁)]
      linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / lam by positivity),
        show (2 / lam) * ((lam / 2) * Δ) = Δ by field_simp]
    have hsum : ‖y - x₁‖ + Δ ≤ (2 / lam) * (‖xStar‖ + lam) * ‖y - x₁‖ := by
      linarith [show ‖y - x₁‖ + (2 / lam) * (‖xStar‖ + lam / 2) * ‖y - x₁‖ =
        (2 / lam) * (‖xStar‖ + lam) * ‖y - x₁‖ by field_simp; ring]
    have hcomb : (ε + η₁) * (‖y - x₁‖ + Δ) ≤ C₁ * ‖y - x₁‖ := by
      dsimp [C₁]; exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
    rw [hfΔ]; linarith

private lemma lowerSemicontinuousAt_coe_ereal {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} (hf : LowerSemicontinuousAt f x) :
    LowerSemicontinuousAt (fun y ↦ (f y : EReal)) x := fun a ha ↦ by
  cases a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact False.elim (not_top_lt ha)
  | coe a₀ =>
    exact (hf a₀ (EReal.coe_lt_coe_iff.1 ha)).mono fun _ hy ↦ EReal.coe_lt_coe_iff.2 hy

/-- Any non-horizontal $\varepsilon$-normal `(xStar, -lam)` (`0 < lam`, `0 ≤ ε < lam / 2`) to the
epigraph of a function `f : X → ℝ` lower semicontinuous at `x₁` yields an analytic subgradient
`lam⁻¹ • xStar` of `f` at `x₁` with precision `(2 * ε / lam ^ 2) * (‖xStar‖ + lam)`. -/
theorem smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph
    {f : X → ℝ} {x₁ : X} {xStar : StrongDual ℝ X} {lam ε : ℝ}
    (hf : LowerSemicontinuousAt f x₁) (hlam : 0 < lam) (hε0 : 0 ≤ ε) (hε : ε < lam / 2)
    (hmem : xStar.comp (ContinuousLinearMap.fst ℝ X ℝ) +
        (-lam) • ContinuousLinearMap.snd ℝ X ℝ ∈
        epsNormalSet ε (epigraphSet (fun x ↦ (f x : EReal))) (x₁, f x₁)) :
    lam⁻¹ • xStar ∈ analyticEpsSubdiff ((2 * ε / lam ^ 2) * (‖xStar‖ + lam))
      (fun x ↦ (f x : EReal)) x₁ :=
  smul_mem_analyticEpsSubdiff_of_mem_epsNormalSet_epigraph_ereal (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (lowerSemicontinuousAt_coe_ereal hf) hlam hε0 hε
    (by simpa [EReal.toReal_coe] using hmem)

end EpigraphBridge

section HorizontalApprox

private lemma lsc_closedBall_ereal_ext {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsClosed s) {h : α → ℝ} {g : ℝ → ℝ} {f : α → EReal}
    (hh : Continuous h) (hg : Continuous g) (hg_mono : Monotone g)
    (hg_top : Tendsto g atTop atTop) (hf_bot : ∀ u, f u ≠ ⊥)
    (hf : ∀ u ∈ s, LowerSemicontinuousAt f u)
    {Φ : α → EReal}
    (hΦ_in : ∀ u ∈ s, Φ u = if f u = ⊤ then ⊤ else ((h u + g (f u).toReal : ℝ) : EReal))
    (hΦ_out : ∀ u ∉ s, Φ u = ⊤) : LowerSemicontinuous Φ := fun u a ha ↦ by
  change a < Φ u at ha
  by_cases hu : u ∈ s
  · rw [hΦ_in u hu] at ha
    by_cases hfu : f u = ⊤
    · simp only [hfu, ↓reduceIte] at ha
      obtain ⟨b, hab⟩ : ∃ b : ℝ, a < (b : EReal) := by
        cases a using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | top => exact False.elim (not_top_lt ha)
        | coe a₀ => exact ⟨a₀ + 1, EReal.coe_lt_coe_iff.2 (lt_add_one a₀)⟩
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hg_top.eventually_gt_atTop (b - (h u - 1)))
      have hfu_gt : (M : EReal) < f u := hfu ▸ EReal.coe_lt_top M
      filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (h u) zero_lt_one)),
        hf u hu (M : EReal) hfu_gt] with y hyh hyf
      change a < Φ y
      by_cases hy : y ∈ s
      · rw [hΦ_in y hy]
        by_cases hfy : f y = ⊤
        · simp only [hfy, ↓reduceIte]; exact hab.trans (EReal.coe_lt_top b)
        · simp only [hfy, ↓reduceIte]
          have hMy : M ≤ (f y).toReal := by
            change (M : EReal) < f y at hyf
            rw [← EReal.coe_toReal hfy (hf_bot y), EReal.coe_lt_coe_iff] at hyf
            exact hyf.le
          have hgy : b - (h u - 1) < g (f y).toReal := hM _ hMy
          exact hab.trans (EReal.coe_lt_coe_iff.2 (by linarith))
      · rw [hΦ_out y hy]; exact hab.trans (EReal.coe_lt_top b)
    · simp only [hfu, ↓reduceIte] at ha
      let ru : ℝ := (f u).toReal
      obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < h u + g ru := by
        cases a using EReal.rec with
        | bot => exact ⟨h u + g ru - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => exact False.elim (not_top_lt ha)
        | coe a₀ =>
          rw [EReal.coe_lt_coe_iff] at ha
          exact ⟨(a₀ + (h u + g ru)) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
      let τ : ℝ := (h u + g ru - b) / 2
      have hτ : 0 < τ := by dsimp [τ]; linarith
      obtain ⟨δg, hδg, hgball⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := ru)) τ hτ
      have hlt_u : ((ru - δg : ℝ) : EReal) < f u := by
        rw [← EReal.coe_toReal hfu (hf_bot u), EReal.coe_lt_coe_iff]; dsimp [ru]; linarith
      filter_upwards [hh.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (h u) hτ)),
        hf u hu ((ru - δg : ℝ) : EReal) hlt_u] with y hyh hyf
      change a < Φ y
      by_cases hy : y ∈ s
      · rw [hΦ_in y hy]
        by_cases hfy : f y = ⊤
        · simp only [hfy, ↓reduceIte]; exact hab.trans (EReal.coe_lt_top b)
        · simp only [hfy, ↓reduceIte]
          have hyf_real : ru - δg < (f y).toReal := by
            change ((ru - δg : ℝ) : EReal) < f y at hyf
            rwa [← EReal.coe_toReal hfy (hf_bot y), EReal.coe_lt_coe_iff] at hyf
          have hgy : g ru - τ < g (f y).toReal := by
            by_cases hle : ru ≤ (f y).toReal
            · linarith [hg_mono hle]
            · have := hgball (show dist (f y).toReal ru < δg by
                rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
              rw [Real.dist_eq, abs_lt] at this; linarith
          exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))
      · rw [hΦ_out y hy]; exact hab.trans (EReal.coe_lt_top b)
  · filter_upwards [hs.isOpen_compl.mem_nhds hu] with y hy
    change a < Φ y; rw [hΦ_out y hy]; rwa [hΦ_out u hu] at ha

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma continuous_of_norm_equiv {N : Y → ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hN_ub : ∀ y : Y, N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂) : Continuous N :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂.le⟩) fun x y ↦ by
    change dist (N x) (N y) ≤ c₂ * dist x y; rw [Real.dist_eq, dist_eq_norm, abs_le]
    have h1 : N x ≤ N y + N (x - y) := by simpa [add_sub_cancel] using hN_add y (x - y)
    have h2 : N y ≤ N x + N (y - x) := by simpa [add_sub_cancel] using hN_add x (y - x)
    have hneg : N (y - x) = N (x - y) := by
      rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN_smul]; simp
    rw [hneg] at h2
    exact ⟨by linarith [hN_ub (x - y)], by linarith [hN_ub (x - y)]⟩).continuous

private lemma norm_fderiv_sq_le {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y) (y : Y) :
    ‖fderiv ℝ (fun z ↦ (N z) ^ 2) y‖ ≤ 2 * c₂ * N y := by
  have hN_nn : ∀ z, 0 ≤ N z := fun z ↦
    (mul_nonneg hc₁.le (norm_nonneg z)).trans (hN_equiv z).1
  refine opNorm_le_of_le_mul_norm (by nlinarith [hN_nn y]) fun v ↦ ?_
  let L := fderiv ℝ (fun z ↦ (N z) ^ 2) y
  have h1 : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h2 : HasFDerivAt (fun z ↦ (N z) ^ 2) L (y + (0 : ℝ) • v) := by
    simpa [L] using (hN_diff y).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ (N (y + t • v)) ^ 2) (L v) 0 := by
    have h := h2.comp_hasDerivAt (0 : ℝ) h1
    exact h
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2)) (𝓝[>] 0)
      (𝓝 (L v)) := by simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * ((N (y + t • v)) ^ 2 - (N y) ^ 2) ≤ 2 * N y * N v + t * (N v) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri := (hN_add y (t • v)).trans_eq (by rw [hN_smul, abs_of_pos ht])
    have hsq := pow_le_pow_left₀ (hN_nn _) htri 2
    have hsub : (N (y + t • v)) ^ 2 - (N y) ^ 2 ≤ t * (2 * N y * N v + t * (N v) ^ 2) := by
      nlinarith
    simpa [inv_mul_cancel_left₀ ht.ne'] using mul_le_mul_of_nonneg_left hsub (inv_nonneg.2 ht.le)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * N y * N v + t * (N v) ^ 2) (𝓝[>] 0)
      (𝓝 (2 * N y * N v)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t * (N v) ^ 2) (𝓝[>] 0) (𝓝 (0 * (N v) ^ 2)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const ((N v) ^ 2)
    simpa using (tendsto_const_nhds (x := 2 * N y * N v)).add h0
  nlinarith [le_of_tendsto_of_tendsto hslope hlim hbound, hN_nn y, (hN_equiv v).2]

private lemma smul_mem_frechetSubdiff_of_comp_hasDerivAt_ereal {f : Y → EReal} {g : ℝ → ℝ}
    {uHat : Y} {uHatStar : StrongDual ℝ Y} {lamHat : ℝ}
    (hf_bot : ∀ u, f u ≠ ⊥) (hf_top : f uHat ≠ ⊤)
    (hf : LowerSemicontinuousAt f uHat) (hlam : 0 < lamHat)
    (hg : HasDerivAt g lamHat (f uHat).toReal)
    (hmem : uHatStar ∈ frechetSubdiff
      (fun u ↦ if f u = ⊤ then ⊤ else ((g (f u).toReal : ℝ) : EReal)) uHat) :
    lamHat⁻¹ • uHatStar ∈ frechetSubdiff f uHat := by
  classical
  rw [mem_frechetSubdiff_iff] at hmem ⊢
  refine ⟨hf_bot uHat, hf_top, fun τ hτ ↦ ?_⟩
  let rHat : ℝ := (f uHat).toReal
  let M₁ : ℝ := ‖uHatStar‖ + lamHat * τ + 1
  have hM₁ : 0 < M₁ := by positivity
  let α : ℝ := min (lamHat / 2) (lamHat ^ 2 * τ / (4 * M₁))
  have hα_pos : 0 < α := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hα1 : α ≤ lamHat / 2 := min_le_left _ _
  have hα2 : α ≤ lamHat ^ 2 * τ / (4 * M₁) := min_le_right _ _
  obtain ⟨s₀, hs₀, hgd⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.bound hα_pos)
  have hlt_lsc : ((rHat - s₀ : ℝ) : EReal) < f uHat := by
    rw [← EReal.coe_toReal hf_top (hf_bot uHat), EReal.coe_lt_coe_iff]; dsimp [rHat]; linarith
  filter_upwards [hmem.2.2 (lamHat * τ / 2) (by positivity),
    Metric.ball_mem_nhds uHat (div_pos (mul_pos hlam hs₀) (by positivity) :
      0 < lamHat * s₀ / (‖uHatStar‖ + 1)),
    hf ((rHat - s₀ : ℝ) : EReal) hlt_lsc] with u hsub hball hlsc
  rcases eq_or_ne (f u) ⊤ with hfu_top | hfu_top
  · rw [hfu_top]; exact le_top
  let ru : ℝ := (f u).toReal
  have hfu_eq : f u = (ru : EReal) := (EReal.coe_toReal hfu_top (hf_bot u)).symm
  have hlsc_real : rHat - s₀ < ru := by
    change ((rHat - s₀ : ℝ) : EReal) < f u at hlsc
    rwa [hfu_eq, EReal.coe_lt_coe_iff] at hlsc
  have hsub_real : g rHat + uHatStar (u - uHat) - lamHat * τ / 2 * ‖u - uHat‖ ≤ g ru := by
    simp only [hf_top, hfu_top, ↓reduceIte, EReal.toReal_coe, EReal.coe_le_coe_iff] at hsub
    exact hsub
  have hu_norm : ‖u - uHat‖ < lamHat * s₀ / (‖uHatStar‖ + 1) := by
    simpa [dist_eq_norm] using hball
  rw [hfu_eq, EReal.coe_le_coe_iff]
  suffices hmul : uHatStar (u - uHat) - lamHat * (ru - rHat) ≤ lamHat * τ * ‖u - uHat‖ by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hlam.le)
    have hl : lamHat⁻¹ * (uHatStar (u - uHat) - lamHat * (ru - rHat)) =
        lamHat⁻¹ * uHatStar (u - uHat) - (ru - rHat) := by field_simp
    have hr : lamHat⁻¹ * (lamHat * τ * ‖u - uHat‖) = τ * ‖u - uHat‖ := by field_simp
    change rHat + lamHat⁻¹ * uHatStar (u - uHat) - τ * ‖u - uHat‖ ≤ ru; linarith
  by_cases hbig : rHat + s₀ ≤ ru
  · have h1 := (Real.le_norm_self _).trans (uHatStar.le_opNorm (u - uHat))
    have h2 : (‖uHatStar‖ + 1) * ‖u - uHat‖ ≤ lamHat * s₀ :=
      ((lt_div_iff₀' (by positivity)).1 hu_norm).le
    nlinarith [norm_nonneg (u - uHat), show 0 ≤ lamHat * τ * ‖u - uHat‖ by positivity]
  push Not at hbig
  have hgt : g ru - g rHat ≤ lamHat * (ru - rHat) + α * |ru - rHat| := by
    have h0 := hgd (show dist ru rHat < s₀ by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (ru - rHat) lamHat] at h0
    linarith [(abs_le.1 h0).2]
  have hαM : α * M₁ ≤ lamHat ^ 2 * τ / 4 := by
    have := mul_le_mul_of_nonneg_right hα2 (show 0 ≤ 4 * M₁ by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
  by_cases hge : rHat ≤ ru
  · rw [abs_of_nonneg (sub_nonneg.2 hge)] at hgt
    by_cases hpos : uHatStar (u - uHat) - (lamHat * τ / 2) * ‖u - uHat‖ ≤ 0
    · linarith [mul_nonneg hlam.le (sub_nonneg.2 hge),
        show 0 ≤ (lamHat * τ / 2) * ‖u - uHat‖ by positivity]
    push Not at hpos
    have hden : 0 < lamHat + α := by positivity
    have h1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hden).2 (by linarith) :
        (uHatStar (u - uHat) - (lamHat * τ / 2) * ‖u - uHat‖) / (lamHat + α) ≤ ru - rHat)
      hlam.le
    have h2 : uHatStar (u - uHat) - lamHat * ((uHatStar (u - uHat) -
        (lamHat * τ / 2) * ‖u - uHat‖) / (lamHat + α)) =
        (α / (lamHat + α)) * uHatStar (u - uHat) +
        (lamHat / (lamHat + α)) * ((lamHat * τ / 2) * ‖u - uHat‖) := by field_simp; ring
    have h3 : (α / (lamHat + α)) * uHatStar (u - uHat) ≤
        (lamHat * τ / 4) * ‖u - uHat‖ := by
      have hu : uHatStar (u - uHat) ≤ M₁ * ‖u - uHat‖ := by
        dsimp only [M₁]; linarith [(Real.le_norm_self _).trans (uHatStar.le_opNorm (u - uHat)),
          show 0 ≤ (lamHat * τ + 1) * ‖u - uHat‖ by positivity]
      have hfrac : α / (lamHat + α) ≤ α / lamHat :=
        div_le_div_of_nonneg_left hα_pos.le hlam (by linarith)
      have hdiv : (α / lamHat) * M₁ ≤ lamHat * τ / 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlam]; linarith
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans <|
        (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans <| by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have h4 := mul_le_of_le_one_left (show 0 ≤ (lamHat * τ / 2) * ‖u - uHat‖ by positivity)
      ((div_le_one hden).2 (by linarith) : lamHat / (lamHat + α) ≤ 1)
    linarith [show 0 ≤ (lamHat * τ / 4) * ‖u - uHat‖ by positivity]
  · push Not at hge
    set Δ : ℝ := rHat - ru
    have hΔ_pos : 0 < Δ := sub_pos.2 hge
    rw [abs_of_neg (by linarith)] at hgt
    have hgt' : g ru - g rHat ≤ -(lamHat - α) * Δ := by dsimp [Δ] at *; linarith
    have hu_neg : -uHatStar (u - uHat) ≤ ‖uHatStar‖ * ‖u - uHat‖ := by
      have hle := (Real.le_norm_self _).trans (uHatStar.le_opNorm (-(u - uHat)))
      rwa [map_neg, norm_neg] at hle
    have hΔ_bd : Δ ≤ (2 * M₁ / lamHat) * ‖u - uHat‖ := by
      have hhalf := mul_le_mul_of_nonneg_right (by linarith : lamHat / 2 ≤ lamHat - α) hΔ_pos.le
      have h1 : (lamHat / 2) * Δ ≤ M₁ * ‖u - uHat‖ := by
        dsimp only [M₁]
        linarith [show 0 ≤ ((lamHat * τ / 2) + 1) * ‖u - uHat‖ by positivity]
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / lamHat by positivity),
        show (2 / lamHat) * ((lamHat / 2) * Δ) = Δ by field_simp,
        show (2 / lamHat) * (M₁ * ‖u - uHat‖) = (2 * M₁ / lamHat) * ‖u - uHat‖ by ring]
    have hαΔ : α * Δ ≤ (lamHat * τ / 2) * ‖u - uHat‖ := by
      have h2 : α * (2 * M₁ / lamHat) ≤ lamHat * τ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hlam]; linarith
      exact (mul_le_mul_of_nonneg_left hΔ_bd hα_pos.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    linarith [show ru - rHat = -Δ by dsimp [Δ]; ring,
      show 0 ≤ (lamHat * τ / 2) * ‖u - uHat‖ by positivity]

private lemma exp_penalty_lower_bound_ereal {N : Y → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hN_lb : ∀ y : Y, c₁ * ‖y‖ ≤ N y) {f : Y → EReal} {x₀ : Y}
    (hf_bot : ∀ y, f y ≠ ⊥)
    {uStar : StrongDual ℝ Y} {η δ₁ r γ : ℝ} (hη : 0 < η) (hδ₁ : 0 < δ₁) (hr_δ1 : r < δ₁)
    (hγ : 0 < γ) (hγ_cap : γ ≤ η * δ₁ ^ 2 / (2 * (‖uStar‖ * r + 1)))
    (hhor_ball : ∀ p ∈ epigraphSet f,
      ‖p - (x₀, (f x₀).toReal)‖ < δ₁ → uStar (p.1 - x₀) ≤ η * ‖p - (x₀, (f x₀).toReal)‖)
    {u : Y} (hu : u ∈ Metric.closedBall x₀ r) (hfu : f u ≠ ⊤) :
    -(γ / 2) * (η / c₁) ^ 2 ≤
      -uStar (u - x₀) + (1 / (2 * γ)) * (N (u - x₀)) ^ 2 +
        γ * η * Real.exp (((f u).toReal - (f x₀).toReal) / γ) := by
  let r₀v : ℝ := (f x₀).toReal
  let ru : ℝ := (f u).toReal
  have hfu_eq : f u = (ru : EReal) := (EReal.coe_toReal hfu (hf_bot u)).symm
  have hu_norm : ‖u - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hr_nn : 0 ≤ r := (norm_nonneg _).trans hu_norm
  have hu_δ1 : ‖u - x₀‖ < δ₁ := hu_norm.trans_lt hr_δ1
  have hamgm : -(γ / 2) * (η / c₁) ^ 2 ≤
      -(η / c₁) * N (u - x₀) + (1 / (2 * γ)) * (N (u - x₀)) ^ 2 := by
    let term := N (u - x₀) / Real.sqrt (2 * γ) - Real.sqrt (2 * γ) * (η / (2 * c₁))
    have hsq := sq_nonneg term
    have h2γ : (Real.sqrt (2 * γ)) ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
    have hsq_pos : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.2 (by positivity)
    linarith [show term ^ 2 = (1 / (2 * γ)) * (N (u - x₀)) ^ 2 - (η / c₁) * N (u - x₀) +
      (γ / 2) * (η / c₁) ^ 2 by dsimp [term]; field_simp; rw [h2γ]; ring]
  have huN : η * ‖u - x₀‖ ≤ (η / c₁) * N (u - x₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; nlinarith [hN_lb (u - x₀)]
  by_cases hle : ru ≤ r₀v
  · have htest := hhor_ball (u, r₀v) (mem_epigraphSet_iff.2 (by
      rw [hfu_eq, EReal.coe_le_coe_iff]; exact hle)) (by
      change max ‖u - x₀‖ ‖r₀v - r₀v‖ < δ₁; simpa using hu_δ1)
    have hu1 : uStar (u - x₀) ≤ η * ‖u - x₀‖ := by simpa [Prod.norm_def, r₀v] using htest
    linarith [show 0 ≤ γ * η * Real.exp ((ru - r₀v) / γ) by positivity]
  push Not at hle
  by_cases hmid : ru < r₀v + δ₁
  · have htest := hhor_ball (u, ru) (mem_epigraphSet_iff.2 (by rw [hfu_eq])) (by
      change max ‖u - x₀‖ ‖ru - r₀v‖ < δ₁
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hle), max_lt_iff]
      exact ⟨hu_δ1, by linarith⟩)
    have hmax : max ‖u - x₀‖ |ru - r₀v| ≤ ‖u - x₀‖ + (ru - r₀v) := by
      rw [abs_of_pos (sub_pos.2 hle)]
      exact max_le (by linarith) (by linarith [norm_nonneg (u - x₀)])
    have hu1 : uStar (u - x₀) ≤ η * (‖u - x₀‖ + (ru - r₀v)) :=
      (by simpa [Prod.norm_def, Real.norm_eq_abs, r₀v] using htest :
        uStar (u - x₀) ≤ η * max ‖u - x₀‖ |ru - r₀v|).trans
        (mul_le_mul_of_nonneg_left hmax hη.le)
    have hexp : η * (ru - r₀v) ≤ γ * η * Real.exp ((ru - r₀v) / γ) := by
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((ru - r₀v) / γ))
        (show 0 ≤ γ * η by positivity)
      linarith [mul_pos hγ hη,
        show γ * η * ((ru - r₀v) / γ + 1) = η * (ru - r₀v) + γ * η by field_simp]
    linarith
  · push Not at hmid
    have hexp1 : (δ₁ / γ) ^ 2 / 2 ≤ Real.exp (δ₁ / γ) := by
      have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ δ₁ / γ by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
      linarith [show 0 ≤ δ₁ / γ by positivity]
    have hexp2 : Real.exp (δ₁ / γ) ≤ Real.exp ((ru - r₀v) / γ) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hγ.le)
    have hg_big : ‖uStar‖ * r ≤ γ * η * Real.exp ((ru - r₀v) / γ) := by
      have hpos : 0 < 2 * (‖uStar‖ * r + 1) := by positivity
      have h1 : 2 * γ * (‖uStar‖ * r + 1) ≤ η * δ₁ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hγ_cap hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at this; linarith
      have h2 : ‖uStar‖ * r ≤ γ * η * ((δ₁ / γ) ^ 2 / 2) := by
        rw [show γ * η * ((δ₁ / γ) ^ 2 / 2) = η * δ₁ ^ 2 / (2 * γ) by field_simp,
          le_div_iff₀ (by positivity)]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity))
    have hu_le : uStar (u - x₀) ≤ ‖uStar‖ * r :=
      ((Real.le_norm_self _).trans (uStar.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _))
    nlinarith [sq_nonneg (η / c₁), show 0 ≤ (1 / (2 * γ)) * (N (u - x₀)) ^ 2 by positivity]

/-- Exponential horizontal normal approximation on a Fréchet-smooth Banach space `Y` for an
extended-real function `f : Y → EReal`: any horizontal Fréchet normal `(uStar, 0)` to the epigraph
of `f` (avoiding `⊥`, finite at `x₀`, and locally lower semicontinuous on `closedBall x₀ r₀`) is
approximated in primal point, finite value, and dual norm by non-horizontal epigraph Fréchet
normals `(uHatStar, -lamHat)` with `0 < lamHat ≤ ε`. -/
theorem exists_pos_lambda_approx_of_horizontal_epigraph_normal_ereal [CompleteSpace Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {f : Y → EReal} {x₀ : Y} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_bot : ∀ y, f y ≠ ⊥) (hf_top : f x₀ ≠ ⊤)
    (hf_lsc : ∀ y ∈ Metric.closedBall x₀ r₀, LowerSemicontinuousAt f y)
    {uStar : StrongDual ℝ Y}
    (hhor : uStar.comp (ContinuousLinearMap.fst ℝ Y ℝ) ∈
      frechetNormalCone (epigraphSet f) (x₀, (f x₀).toReal))
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ (uHat : Y) (uHatStar : StrongDual ℝ Y) (lamHat : ℝ),
      f uHat ≠ ⊤ ∧ ‖uHat - x₀‖ < δ₀ ∧ |(f uHat).toReal - (f x₀).toReal| < δ₀ ∧
      0 < lamHat ∧ lamHat ≤ ε ∧
      uHatStar.comp (ContinuousLinearMap.fst ℝ Y ℝ) +
        (-lamHat) • ContinuousLinearMap.snd ℝ Y ℝ ∈
        frechetNormalCone (epigraphSet f) (uHat, (f uHat).toReal) ∧
      ‖uHatStar - uStar‖ ≤ ε := by
  classical
  let fx₀ : ℝ := (f x₀).toReal
  have hN_neg : ∀ y, N (-y) = N y := fun y ↦ by simpa [neg_one_smul] using hN_smul (-1) y
  have hN_cont := continuous_of_norm_equiv hc₂ (fun y ↦ (hN_equiv y).2) hN_smul hN_add
  set Kη : ℝ := 1 + ‖uStar‖ / c₁ + 67 * c₂ / 3; have hKη : 0 < Kη := by positivity
  set sη : ℝ := min 1 (min (Real.sqrt (2 * c₁ ^ 2)) (ε / Kη))
  have hsη_pos : 0 < sη :=
    lt_min zero_lt_one (lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity))
  set η : ℝ := sη ^ 2; have hη_pos : 0 < η := sq_pos_of_pos hsη_pos
  have hη_le_c1 : η ≤ 2 * c₁ ^ 2 :=
    (pow_le_pow_left₀ hsη_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have hη_eps : η + (‖uStar‖ / c₁) * sη ≤ ε ∧ (67 * c₂ / 3) * sη ≤ ε := by
    have h1 : sη ≤ 1 := min_le_left _ _
    have h3 : (1 + ‖uStar‖ / c₁ + 67 * c₂ / 3) * sη ≤ ε := (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) hKη.le).trans_eq (mul_div_cancel₀ _ hKη.ne')
    have h4 : η ≤ sη := by nlinarith
    exact ⟨by linarith [show 0 ≤ (67 * c₂ / 3) * sη by positivity],
      by linarith [show 0 ≤ (‖uStar‖ / c₁) * sη by positivity]⟩
  obtain ⟨δ₁, hδ₁, hhor_ball⟩ :=
    (mem_frechetNormalCone_iff_exists_pos.1 hhor).2 η hη_pos
  have hlt_x₀ : ((fx₀ - δ₀ : ℝ) : EReal) < f x₀ := by
    rw [← EReal.coe_toReal hf_top (hf_bot x₀), EReal.coe_lt_coe_iff]; dsimp [fx₀]; linarith
  obtain ⟨r₁, hr₁, hlsc_x₀⟩ := Metric.eventually_nhds_iff.1
    (hf_lsc x₀ (Metric.mem_closedBall_self hr₀.le) ((fx₀ - δ₀ : ℝ) : EReal) hlt_x₀)
  set r : ℝ := min (r₀ / 2) (min (δ₀ / 2) (min (δ₁ / 2) (r₁ / 2)))
  have hr_pos : 0 < r := by positivity
  have hr_r0 : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_δ0 : r < δ₀ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
  have hr_δ1 : r < δ₁ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hδ₁)
  have hr_r1 : r < r₁ :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hr₁)
  set γ : ℝ := min (η * δ₁ ^ 2 / (2 * (‖uStar‖ * r + 1)))
    (min (c₁ * r / (2 * sη)) (δ₀ / (2 * (‖uStar‖ / (c₁ * sη) + 1))))
  have hγ_pos : 0 < γ := by positivity
  let q : Y → ℝ := fun u ↦ (1 / (2 * γ)) * (N (u - x₀)) ^ 2
  let g : ℝ → ℝ := fun t ↦ γ * η * Real.exp ((t - fx₀) / γ)
  let h : Y → ℝ := fun u ↦ -uStar (u - x₀) + q u
  let Φ : Y → EReal := fun u ↦
    if u ∈ Metric.closedBall x₀ r then
      if f u = ⊤ then ⊤ else ((h u + g (f u).toReal : ℝ) : EReal)
    else ⊤
  have hΦ_in : ∀ u ∈ Metric.closedBall x₀ r,
      Φ u = if f u = ⊤ then ⊤ else ((h u + g (f u).toReal : ℝ) : EReal) :=
    fun u hu ↦ by simp only [Φ, hu, ↓reduceIte]
  have hΦ_out : ∀ u ∉ Metric.closedBall x₀ r, Φ u = ⊤ :=
    fun u hu ↦ by simp only [Φ, hu, ↓reduceIte]
  have hg_top : Tendsto g atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hγ_pos hη_pos)
      (Real.tendsto_exp_atTop.comp
        ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hγ_pos))
  have hΦ_lsc : LowerSemicontinuous Φ := lsc_closedBall_ereal_ext Metric.isClosed_closedBall
    (((uStar.continuous.comp (continuous_id.sub continuous_const)).neg).add
      (continuous_const.mul ((hN_cont.comp (continuous_id.sub continuous_const)).pow 2)))
    (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const γ)))
    (fun _ _ hab ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hγ_pos.le))
      (by positivity))
    hg_top hf_bot (fun u hu ↦ hf_lsc u (Metric.closedBall_subset_closedBall hr_r0.le hu))
    hΦ_in hΦ_out
  have hΦ_lb : ∀ u : Y, ((-(γ / 2) * (η / c₁) ^ 2 : ℝ) : EReal) ≤ Φ u := fun u ↦ by
    by_cases hu : u ∈ Metric.closedBall x₀ r
    · rw [hΦ_in u hu]
      by_cases hfu : f u = ⊤
      · simp only [hfu, ↓reduceIte]; exact le_top
      · simp only [hfu, ↓reduceIte, EReal.coe_le_coe_iff]
        exact exp_penalty_lower_bound_ereal hc₁ (fun y ↦ (hN_equiv y).1) hf_bot hη_pos hδ₁
          hr_δ1 hγ_pos (min_le_left _ _) (fun p hp hp_lt ↦ by simpa using hhor_ball p hp hp_lt)
          hu hfu
    · rw [hΦ_out u hu]; exact le_top
  have hΦ_x₀ : Φ x₀ = ((γ * η : ℝ) : EReal) := by
    rw [hΦ_in x₀ (Metric.mem_closedBall_self hr_pos.le)]
    simp [hf_top, h, q, g, fx₀, hN_zero]
  have hΦ_min : ∀ u : Y, Φ x₀ ≤ Φ u + ((2 * γ * η : ℝ) : EReal) := fun u ↦ by
    refine le_trans ?_ (add_le_add (hΦ_lb u) le_rfl)
    rw [hΦ_x₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsq : (η / c₁) ^ 2 ≤ 2 * η := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc₁)]; nlinarith
    nlinarith
  obtain ⟨uHat, ψ, gBP, hN_uHat, hψ_nn, hΦ_uHat, hmin_uHat, hψ_deriv, hgBP_norm⟩ :=
    exists_borwein_preiss_min hc₁ hc₂ hN_equiv hN_zero hN_neg hN_add hN_diff hΦ_lsc
      ⟨-(γ / 2) * (η / c₁) ^ 2, hΦ_lb⟩ (show 0 < 2 * γ * η by positivity)
      (show 0 < γ * sη by positivity) (by rw [hΦ_x₀]; exact EReal.coe_ne_top _) hΦ_min
  have huHat_norm : ‖uHat - x₀‖ ≤ (γ * sη) / c₁ :=
    (le_div_iff₀ hc₁).2 (by linarith [(hN_equiv (uHat - x₀)).1])
  have huHat_ball : ‖uHat - x₀‖ < r := by
    have hγ2 : γ ≤ c₁ * r / (2 * sη) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : γ * sη ≤ c₁ * r / 2 := by
      have := mul_le_mul_of_nonneg_right hγ2 (show 0 ≤ 2 * sη by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    have h2 : (γ * sη) / c₁ ≤ r / 2 := (div_le_iff₀ hc₁).2 (by linarith)
    linarith
  have huHat_cl : uHat ∈ Metric.closedBall x₀ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using huHat_ball.le
  have hΦ_uHat_le : Φ uHat ≤ ((γ * η : ℝ) : EReal) := by
    have h1 := (le_add_of_nonneg_right (EReal.coe_nonneg.2 hψ_nn)).trans hΦ_uHat
    rwa [hΦ_x₀] at h1
  have huHat_top : f uHat ≠ ⊤ := fun ht ↦ by
    rw [hΦ_in uHat huHat_cl] at hΦ_uHat_le
    simp only [ht, ↓reduceIte] at hΦ_uHat_le
    exact (not_le_of_gt (EReal.coe_lt_top (γ * η))) hΦ_uHat_le
  let fuHat : ℝ := (f uHat).toReal
  have hval_le : h uHat + g fuHat ≤ γ * η := by
    rw [hΦ_in uHat huHat_cl] at hΦ_uHat_le
    simpa only [huHat_top, ↓reduceIte, EReal.coe_le_coe_iff] using hΦ_uHat_le
  set lamHat : ℝ := η * Real.exp ((fuHat - fx₀) / γ)
  have hlam_pos : 0 < lamHat := mul_pos hη_pos (Real.exp_pos _)
  have hlam_le : lamHat ≤ η + (‖uStar‖ / c₁) * sη := by
    have hu1 : -(‖uStar‖ * ((γ * sη) / c₁)) ≤ -uStar (uHat - x₀) := by
      linarith [((Real.le_norm_self _).trans (uStar.le_opNorm (uHat - x₀))).trans
        (mul_le_mul_of_nonneg_left huHat_norm (norm_nonneg _))]
    refine (mul_le_mul_iff_right₀ hγ_pos).1 ?_
    change -uStar (uHat - x₀) + q uHat + g fuHat ≤ γ * η at hval_le
    linarith [show 0 ≤ q uHat by dsimp [q]; positivity,
      show g fuHat = γ * lamHat by dsimp [g, lamHat]; ring,
      show ‖uStar‖ * ((γ * sη) / c₁) = γ * ((‖uStar‖ / c₁) * sη) by ring]
  have hfu_abs : |fuHat - fx₀| < δ₀ := by
    rw [abs_lt]; refine ⟨?_, ?_⟩
    · have hl := hlsc_x₀ (by rw [dist_eq_norm]; exact huHat_ball.trans hr_r1)
      change ((fx₀ - δ₀ : ℝ) : EReal) < f uHat at hl
      rw [← EReal.coe_toReal huHat_top (hf_bot uHat), EReal.coe_lt_coe_iff] at hl; linarith
    · have hexp_le : Real.exp ((fuHat - fx₀) / γ) ≤ 1 + ‖uStar‖ / (c₁ * sη) := by
        have h1 := mul_le_mul_of_nonneg_left hlam_le (inv_nonneg.2 hη_pos.le)
        linarith [show η⁻¹ * lamHat = Real.exp ((fuHat - fx₀) / γ) by
            dsimp [lamHat]; field_simp,
          show η⁻¹ * (η + (‖uStar‖ / c₁) * sη) = 1 + ‖uStar‖ / (c₁ * sη) by
            have : η = sη ^ 2 := rfl; rw [this]; field_simp]
      have hlin := (Real.add_one_le_exp ((fuHat - fx₀) / γ)).trans hexp_le
      have hdiff : fuHat - fx₀ ≤ γ * (‖uStar‖ / (c₁ * sη)) := by
        have := mul_le_mul_of_nonneg_left
          (by linarith : (fuHat - fx₀) / γ ≤ ‖uStar‖ / (c₁ * sη)) hγ_pos.le
        rwa [mul_div_cancel₀ _ hγ_pos.ne'] at this
      have hγ3 : γ ≤ δ₀ / (2 * (‖uStar‖ / (c₁ * sη) + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hbd : γ * (‖uStar‖ / (c₁ * sη) + 1) ≤ δ₀ / 2 := by
        have := mul_le_mul_of_nonneg_right hγ3
          (show 0 ≤ 2 * (‖uStar‖ / (c₁ * sη) + 1) by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      linarith
  let Lq : StrongDual ℝ Y := fderiv ℝ (fun z ↦ (N z) ^ 2) (uHat - x₀)
  let q' : StrongDual ℝ Y := (1 / (2 * γ)) • Lq
  have hq_deriv : HasFDerivAt q q' uHat :=
    (Lq.comp_id ▸ (hN_diff (uHat - x₀)).hasFDerivAt.comp uHat
      ((hasFDerivAt_id uHat).sub_const x₀)).const_mul _
  have hq'_norm : ‖q'‖ ≤ c₂ * sη := by
    have hLq := norm_fderiv_sq_le hc₁ hc₂ hN_equiv hN_smul hN_add hN_diff (uHat - x₀)
    have hsm : ‖q'‖ = (1 / (2 * γ)) * ‖Lq‖ := by
      dsimp [q']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left
      (hLq.trans (mul_le_mul_of_nonneg_left hN_uHat (by positivity)))
      (show 0 ≤ 1 / (2 * γ) by positivity)
    linarith [show (1 / (2 * γ)) * (2 * c₂ * (γ * sη)) = c₂ * sη by field_simp]
  have hgBP_le : ‖gBP‖ ≤ (64 * c₂ / 3) * sη := by
    linarith [show (32 * c₂ * (2 * γ * η)) / (3 * (γ * sη)) = (64 * c₂ / 3) * sη by
      have : η = sη ^ 2 := rfl; rw [this]; field_simp; ring]
  let uHatStar : StrongDual ℝ Y := uStar - q' - gBP
  have hdist_star : ‖uHatStar - uStar‖ ≤ ε := by
    rw [show uHatStar - uStar = -(q' + gBP) by dsimp [uHatStar]; abel, norm_neg]
    exact (norm_add_le q' gBP).trans (by linarith [hη_eps.2])
  have hhψ_deriv : HasFDerivAt (fun u ↦ h u + ψ u) (-uHatStar) uHat := by
    have htot := (((uStar.comp_id ▸ uStar.hasFDerivAt.comp uHat
      ((hasFDerivAt_id uHat).sub_const x₀)).neg).add hq_deriv).add hψ_deriv
    rwa [show -uStar + q' + gBP = -uHatStar by dsimp [uHatStar]; abel] at htot
  let gf : Y → EReal := fun u ↦ if f u = ⊤ then ⊤ else ((g (f u).toReal : ℝ) : EReal)
  have h0_sub : (0 : StrongDual ℝ Y) ∈
      frechetSubdiff (fun u ↦ gf u + ((h u + ψ u : ℝ) : EReal)) uHat := by
    rw [mem_frechetSubdiff_iff]
    have hfin : gf uHat + ((h uHat + ψ uHat : ℝ) : EReal) =
        (((g fuHat + (h uHat + ψ uHat) : ℝ)) : EReal) := by
      simp [gf, huHat_top, fuHat, EReal.coe_add]
    refine ⟨by rw [hfin]; exact EReal.coe_ne_bot _, by rw [hfin]; exact EReal.coe_ne_top _,
      fun τ hτ ↦ ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (by simpa [dist_eq_norm] using huHat_ball : uHat ∈ Metric.ball x₀ r)] with u hu
    by_cases hfu : f u = ⊤
    · simp [gf, hfu]
    · have hmin := hmin_uHat u
      rw [hΦ_in uHat huHat_cl, hΦ_in u (Metric.ball_subset_closedBall hu)] at hmin
      simp only [huHat_top, hfu, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      rw [hfin, EReal.toReal_coe, show gf u + ((h u + ψ u : ℝ) : EReal) =
        (((g (f u).toReal + (h u + ψ u) : ℝ)) : EReal) by simp [gf, hfu, EReal.coe_add],
        EReal.coe_le_coe_iff]
      simp only [zero_apply, add_zero]; linarith [mul_nonneg hτ.le (norm_nonneg (u - uHat))]
  have huHat_gf : uHatStar ∈ frechetSubdiff gf uHat := by
    simpa using (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hhψ_deriv).1 h0_sub
  have hg_deriv : HasDerivAt g lamHat fuHat := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - fx₀) / γ) (1 / γ) fuHat := by
      simpa using ((hasDerivAt_id fuHat).sub_const fx₀).div_const γ
    have h2 := ((Real.hasDerivAt_exp _).comp fuHat h1).const_mul (γ * η)
    rwa [show γ * η * (Real.exp ((fuHat - fx₀) / γ) * (1 / γ)) = lamHat by
      dsimp [lamHat]; field_simp] at h2
  have huHat_f := smul_mem_frechetSubdiff_of_comp_hasDerivAt_ereal hf_bot huHat_top
    (hf_lsc uHat (Metric.closedBall_subset_closedBall hr_r0.le huHat_cl))
    hlam_pos hg_deriv huHat_gf
  have hscaled := smul_mem_epsNormalSet hlam_pos.le
    (show epigraphLinear (lamHat⁻¹ • uHatStar) ∈
      epsNormalSet 0 (epigraphSet f) (uHat, fuHat) from by
        rw [epsNormalSet_zero_eq_frechetNormalCone]
        exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone
          (f := f) (r := fuHat) (EReal.coe_toReal huHat_top (hf_bot uHat)).symm).1 huHat_f)
  rw [mul_zero, epsNormalSet_zero_eq_frechetNormalCone,
    show lamHat • epigraphLinear (lamHat⁻¹ • uHatStar) =
      uHatStar.comp (ContinuousLinearMap.fst ℝ Y ℝ) +
        (-lamHat) • ContinuousLinearMap.snd ℝ Y ℝ from
      ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ by
        change lamHat * (lamHat⁻¹ * uHatStar y - t) = uHatStar y + (-lamHat) * t
        field_simp; ring] at hscaled
  exact ⟨uHat, uHatStar, lamHat, huHat_top, huHat_ball.trans hr_δ0, hfu_abs, hlam_pos,
    hlam_le.trans hη_eps.1, hscaled, hdist_star⟩

/-- Exponential horizontal normal approximation on a Fréchet-smooth Banach space `Y`: any
horizontal Fréchet normal `(uStar, 0)` to the epigraph of a locally lower semicontinuous
`f : Y → ℝ` at `(x₀, f x₀)` is approximated in primal point, value, and dual norm by
non-horizontal epigraph Fréchet normals `(uHatStar, -lamHat)` with `0 < lamHat ≤ ε`. -/
theorem exists_pos_lambda_approx_of_horizontal_epigraph_normal [CompleteSpace Y]
    {N : Y → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN_equiv : ∀ y : Y, c₁ * ‖y‖ ≤ N y ∧ N y ≤ c₂ * ‖y‖) (hN_zero : N 0 = 0)
    (hN_smul : ∀ c : ℝ, ∀ y : Y, N (c • y) = |c| * N y)
    (hN_add : ∀ y₁ y₂ : Y, N (y₁ + y₂) ≤ N y₁ + N y₂)
    (hN_diff : ∀ y : Y, DifferentiableAt ℝ (fun z ↦ (N z) ^ 2) y)
    {f : Y → ℝ} {x₀ : Y} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_lsc : ∀ y ∈ Metric.closedBall x₀ r₀, LowerSemicontinuousAt f y)
    {uStar : StrongDual ℝ Y}
    (hhor : uStar.comp (ContinuousLinearMap.fst ℝ Y ℝ) ∈
      frechetNormalCone (epigraphSet (fun y ↦ (f y : EReal))) (x₀, f x₀))
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    ∃ (uHat : Y) (uHatStar : StrongDual ℝ Y) (lamHat : ℝ),
      ‖uHat - x₀‖ < δ₀ ∧ |f uHat - f x₀| < δ₀ ∧ 0 < lamHat ∧ lamHat ≤ ε ∧
      uHatStar.comp (ContinuousLinearMap.fst ℝ Y ℝ) +
        (-lamHat) • ContinuousLinearMap.snd ℝ Y ℝ ∈
        frechetNormalCone (epigraphSet (fun y ↦ (f y : EReal))) (uHat, f uHat) ∧
      ‖uHatStar - uStar‖ ≤ ε := by
  obtain ⟨uHat, uHatStar, lamHat, _, h1, h2, h3, h4, h5, h6⟩ :=
    exists_pos_lambda_approx_of_horizontal_epigraph_normal_ereal hc₁ hc₂ hN_equiv hN_zero hN_smul
      hN_add hN_diff hr₀ (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (fun y hy ↦ lowerSemicontinuousAt_coe_ereal (hf_lsc y hy))
      (by simpa [EReal.toReal_coe] using hhor) hε hδ₀
  exact ⟨uHat, uHatStar, lamHat, h1, by simpa [EReal.toReal_coe] using h2, h3, h4,
    by simpa [EReal.toReal_coe] using h5, h6⟩

end HorizontalApprox

end VariationalAnalysis
