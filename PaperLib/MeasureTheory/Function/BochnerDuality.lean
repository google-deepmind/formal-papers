module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Bochner $L^1$–$L^\infty$ Duality and Reflexive Vector-Measure Differentiation

This module establishes the bounded integral pairing between $L^\infty(\mu; E)$ and
$L^1(\mu; F)$, Rieffel–Phillips Radon–Nikodým differentiation for Lipschitz-bounded vector
measures valued in a reflexive real Banach space, and the representation of
$L^1(\mu; Y)^*$ by $L^\infty(\mu; Y^*)$ when $Y$ is reflexive (Diestel–Uhl, *Vector Measures*,
Chapter III–IV):

1. **Bounded bilinear integral pairing (`MeasureTheory.Lp.bochnerDualPairing`)**:
   Every continuous bilinear map $B : E \to_L F \to_L \mathbb{R}$ induces a continuous linear
   operator $L^\infty(\mu; E) \to_L L^1(\mu; F)^*$ of norm at most $\lVert B \rVert$.
2. **Rieffel–Phillips Radon–Nikodým differentiation
   (`MeasureTheory.exists_stronglyMeasurable_radonNikodym_of_le`)**:
   On a finite measure space $(\Omega, \Sigma, \mu)$, every vector measure $\nu : \Sigma \to Z$
   into a reflexive real Banach space satisfying $\lVert \nu(S) \rVert \le C\,\mu(S)$ admits a
   strongly measurable density $g : \Omega \to Z$ with $\lVert g(\omega) \rVert \le C$ everywhere
   and $\int_S g\,d\mu = \nu(S)$ for all $S \in \Sigma$, proved via dentability of weakly
   compact convex sets and measurable exhaustion.
3. **Bochner $L^1$–$L^\infty$ duality for reflexive Banach spaces
   (`MeasureTheory.Lp.exists_bochnerDual_eq_of_isReflexive`)**:
   When $Y$ is a reflexive real Banach space and $\mu$ is finite, every
   $\Phi \in L^1(\mu; Y)^*$ is represented by integration against some
   $G \in L^\infty(\mu; Y^*)$.

## Main declarations

* `MeasureTheory.Lp.bochnerDualPairing`
* `MeasureTheory.Lp.bochnerDualPairing_apply`
* `MeasureTheory.Lp.norm_bochnerDualPairing_le`
* `MeasureTheory.exists_stronglyMeasurable_radonNikodym_of_le`
* `MeasureTheory.Lp.exists_bochnerDual_eq_of_isReflexive`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma exists_nat_strongRec_seq {α : Type*} (P : ∀ n : ℕ, (Fin n → α) → α → Prop)
    (hstep : ∀ (n : ℕ) (prev : Fin n → α),
      (∀ i : Fin n, P i.val (fun j : Fin i.val ↦ prev ⟨j.val, lt_trans j.isLt i.isLt⟩) (prev i)) →
      ∃ a : α, P n prev a) :
    ∃ u : ℕ → α, ∀ n : ℕ, P n (fun i : Fin n ↦ u i.val) (u n) := by
  classical
  let a₀ : α := Classical.choose (hstep 0 Fin.elim0 fun i ↦ Fin.elim0 i)
  let u : ℕ → α := Nat.strongRec fun n ih ↦
    if h : ∀ i : Fin n,
      P i.val (fun j : Fin i.val ↦ ih j.val (lt_trans j.isLt i.isLt)) (ih i.val i.isLt) then
      Classical.choose (hstep n (fun i : Fin n ↦ ih i.val i.isLt) h)
    else a₀
  refine ⟨u, fun n ↦ Nat.strong_induction_on n fun n ih ↦ ?_⟩
  have hp : ∀ i : Fin n, P i.val (fun j : Fin i.val ↦ u j.val) (u i.val) := fun i ↦ ih i.val i.isLt
  have heq : u n = Classical.choose (hstep n (fun i : Fin n ↦ u i.val) hp) := by
    unfold u; rw [Nat.strongRec_eq]; exact dite_eq_left hp
  rw [heq]; exact Classical.choose_spec (hstep n (fun i : Fin n ↦ u i.val) hp)

private lemma dist_eq_norm_sub {Z : Type*} [NormedAddCommGroup Z] (x y : Z) :
    dist x y = ‖x - y‖ := by
  rw [SeminormedAddGroup.dist_eq, neg_add_eq_sub, norm_sub_rev]

private lemma integrable_norm_lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : Integrable (fun ω ↦ ‖g ω‖) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp g)).norm

private lemma lp_one_norm_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : ‖g‖ = ∫ ω, ‖g ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]

private lemma aestronglyMeasurable_dual_apply {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {g : Ω → E} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ φ ω (g ω)) μ :=
  (ContinuousLinearMap.apply ℝ ℝ).flip.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
    (hφ.prodMk hg)

private lemma integrable_dual_apply_of_bound {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C)
    (g : Lp E 1 μ) :
    Integrable (fun ω ↦ φ ω (g ω)) μ := by
  refine ((integrable_norm_lp g).const_mul C).mono'
    (aestronglyMeasurable_dual_apply hφ (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hφ_norm] with ω hω
  exact ((φ ω).le_opNorm (g ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private def dualIntegralFunctional {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (_hC : 0 ≤ C)
    (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) : StrongDual ℝ (Lp E 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ ω, φ ω (g ω) ∂μ
      map_add' := fun f g ↦ by
        have h_ae : (fun ω ↦ φ ω ((f + g) ω)) =ᵐ[μ] fun ω ↦ φ ω (f ω) + φ ω (g ω) := by
          filter_upwards [Lp.coeFn_add f g] with ω hω; rw [hω, Pi.add_apply, map_add]
        rw [integral_congr_ae h_ae,
          integral_add (integrable_dual_apply_of_bound hφ hφ_norm f)
            (integrable_dual_apply_of_bound hφ hφ_norm g)]
      map_smul' := fun c f ↦ by
        have h_ae : (fun ω ↦ φ ω ((c • f) ω)) =ᵐ[μ] fun ω ↦ c • φ ω (f ω) := by
          filter_upwards [Lp.coeFn_smul c f] with ω hω; rw [hω, Pi.smul_apply, map_smul]
        rw [integral_congr_ae h_ae, integral_smul, RingHom.id_apply] }
    C fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, lp_one_norm_eq_integral, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans
        (integral_mono_ae (integrable_dual_apply_of_bound hφ hφ_norm g).norm
          ((integrable_norm_lp g).const_mul C) ?_)
      filter_upwards [hφ_norm] with ω hω
      exact ((φ ω).le_opNorm (g ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

private lemma dualIntegralFunctional_apply {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {C : ℝ} (hC : 0 ≤ C)
    (hφ_norm : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ C) (g : Lp E 1 μ) :
    dualIntegralFunctional hφ hC hφ_norm g = ∫ ω, φ ω (g ω) ∂μ := by
  rw [dualIntegralFunctional, LinearMap.mkContinuous_apply]; rfl

private lemma ae_norm_le_lp_top {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E ⊤ μ) : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ ‖g‖ := by
  have h1 : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ eLpNorm (g : Ω → E) ⊤ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact ae_le_eLpNormEssSup
  filter_upwards [h1] with ω hω
  rw [Lp.norm_def]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    ((ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)).symm ▸ (ofReal_norm (g ω) ▸ hω))

private lemma aestronglyMeasurable_bilin_apply {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {g : Ω → E} (hg : AEStronglyMeasurable g μ)
    {f : Ω → F} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun ω ↦ B (g ω) (f ω)) μ :=
  B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable (hg.prodMk hf)

private lemma integrable_bilin_lp_top_lp_one {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) (g : Lp E ⊤ μ) (f : Lp F 1 μ) :
    Integrable (fun ω ↦ B (g ω) (f ω)) μ := by
  refine ((integrable_norm_lp f).const_mul (‖B‖ * ‖g‖)).mono'
    (aestronglyMeasurable_bilin_apply B (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_norm_le_lp_top g] with ω hω
  calc ‖B (g ω) (f ω)‖ ≤ ‖B‖ * ‖g ω‖ * ‖f ω‖ := B.le_opNorm₂ (g ω) (f ω)
    _ ≤ ‖B‖ * ‖g‖ * ‖f ω‖ := by gcongr

end Helpers

/-! ### 1. Bounded Bilinear Pairing Between $L^\infty$ and $L^1$ -/

namespace Lp

/-- Integration against a continuous bilinear pairing `B : E →L[ℝ] F →L[ℝ] ℝ` embeds
`Lp E ⊤ μ` boundedly into `StrongDual ℝ (Lp F 1 μ)`. -/
def bochnerDualPairing {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) : Lp E ⊤ μ →L[ℝ] StrongDual ℝ (Lp F 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        dualIntegralFunctional
          (B.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
          (mul_nonneg (norm_nonneg B) (norm_nonneg g))
          ((ae_norm_le_lp_top g).mono fun ω hω ↦
            (B.le_opNorm (g ω)).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg B)))
      map_add' := fun g₁ g₂ ↦ by
        ext f; simp only [dualIntegralFunctional_apply, add_apply]
        have h_ae : (fun ω ↦ B ((g₁ + g₂) ω) (f ω)) =ᵐ[μ]
            fun ω ↦ B (g₁ ω) (f ω) + B (g₂ ω) (f ω) := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with ω hω
          rw [hω, Pi.add_apply, map_add, add_apply]
        rw [integral_congr_ae h_ae,
          integral_add (integrable_bilin_lp_top_lp_one B g₁ f)
            (integrable_bilin_lp_top_lp_one B g₂ f)]
      map_smul' := fun c g ↦ by
        ext f; simp only [dualIntegralFunctional_apply, smul_apply, RingHom.id_apply]
        have h_ae : (fun ω ↦ B ((c • g) ω) (f ω)) =ᵐ[μ] fun ω ↦ c • B (g ω) (f ω) := by
          filter_upwards [Lp.coeFn_smul c g] with ω hω
          rw [hω, Pi.smul_apply, map_smul, smul_apply]
        rw [integral_congr_ae h_ae, integral_smul] }
    ‖B‖ fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (LinearMap.mkContinuous_norm_le _
        (mul_nonneg (norm_nonneg B) (norm_nonneg g)) _).trans_eq (by ring)

/-- Evaluation formula for `bochnerDualPairing`. -/
@[simp]
theorem bochnerDualPairing_apply {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) (g : Lp E ⊤ μ) (f : Lp F 1 μ) :
    bochnerDualPairing B g f = ∫ ω, B (g ω) (f ω) ∂μ := by
  rw [bochnerDualPairing, LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [dualIntegralFunctional_apply]

/-- The operator norm of `bochnerDualPairing B` is at most `‖B‖`. -/
theorem norm_bochnerDualPairing_le {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) :
    ‖bochnerDualPairing (μ := μ) B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

end Lp

/-! ### 2. Dentability and Reflexive Radon–Nikodým Differentiation -/

section ReflexiveRadonNikodym

private lemma tendsto_toWeakSpace_iff_forall_dual {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {u : ℕ → Z} {z : Z} :
    Tendsto (fun n ↦ toWeakSpace ℝ Z (u n)) atTop (𝓝 (toWeakSpace ℝ Z z)) ↔
      ∀ Λ : StrongDual ℝ Z, Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (Λ z)) := by
  rw [(NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ Z).tendsto_nhds_iff,
    (WeakDual.withSeminorms ℝ (StrongDual ℝ Z)).tendsto_nhds]
  refine forall_congr' fun Λ ↦ ?_
  exact (Metric.tendsto_nhds (α := ℝ)).symm

private lemma isCompact_convexHull_union {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {A B : Set V} (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_conv : Convex ℝ A) (hB_conv : Convex ℝ B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rw [hA_conv.convexHull_union hB_conv hA_ne hB_ne]
  let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1}
  have hΔ_comp : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      ?_ fun p hp ↦ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_eq (continuous_fst.add continuous_snd) continuous_const))
    · rcases hp with ⟨hp1, hp2, hp12⟩
      exact ⟨⟨hp1, by linarith⟩, ⟨hp2, by linarith⟩⟩
  have h_eq : convexJoin ℝ A B =
      (fun q : (ℝ × ℝ) × V × V ↦ q.1.1 • q.2.1 + q.1.2 • q.2.2) '' (Δ ×ˢ (A ×ˢ B)) := by
    ext x
    simp only [mem_convexJoin, Set.mem_image, Set.mem_prod, Δ, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, u, v, hu, hv, huv, rfl⟩
      exact ⟨u, v, a, b, ⟨⟨hu, hv, huv⟩, ha, hb⟩, rfl⟩
    · rintro ⟨u, v, a, b, ⟨⟨hu, hv, huv⟩, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, u, v, hu, hv, huv, rfl⟩
  rw [h_eq]
  exact (hΔ_comp.prod (hA_comp.prod hB_comp)).image
    (((continuous_fst.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).add
      ((continuous_snd.comp continuous_fst).smul (continuous_snd.comp continuous_snd)))

private lemma isSeparable_closure_convexHull_of_countable {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {D : Set Z} (hD : D.Countable) :
    TopologicalSpace.IsSeparable (closure (convexHull ℝ D)) := by
  refine TopologicalSpace.IsSeparable.closure ?_
  have : Countable D := hD.to_subtype
  let Q : Set Z := ⋃ (s : Finset D) (q : s → ℚ), {∑ i : s, (q i : ℝ) • (i.val.val : Z)}
  refine ⟨Q, Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _,
    fun x hx ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ι, _, w, z, _, _, hz_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  classical
  let s : Finset D := Finset.univ.image fun i : ι ↦ (⟨z i, hz_mem i⟩ : D)
  let w' : D → ℝ := fun d ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ (⟨z i, hz_mem i⟩ : D) = d), w i
  have h_sum_eq : ∑ i : ι, w i • z i = ∑ d ∈ s, w' d • (d.val : Z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s)
      (g := fun i : ι ↦ (⟨z i, hz_mem i⟩ : D))
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun i ↦ w i • z i)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [w']; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hd : z i = d.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2; rw [hd]
  rw [h_sum_eq]
  let M : ℝ := (∑ d ∈ s, ‖(d.val : Z)‖) + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let δ : ℝ := ε / ((s.card + 1 : ℝ) * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  choose q hq_lt using fun d : s ↦ exists_rat_btwn (sub_lt_self (w' d.val) hδ_pos)
  refine ⟨∑ i : s, (q i : ℝ) • (i.val.val : Z),
    Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨q, rfl⟩⟩, ?_⟩
  have h_lhs : ∑ d ∈ s, w' d • (d.val : Z) = ∑ i : s, w' i.val • (i.val.val : Z) :=
    (Finset.sum_coe_sort s (fun d : D ↦ w' d • (d.val : Z))).symm
  rw [dist_eq_norm_sub, h_lhs, ← Finset.sum_sub_distrib]
  calc ‖∑ i : s, (w' i.val • (i.val.val : Z) - (q i : ℝ) • (i.val.val : Z))‖
    _ ≤ ∑ i : s, ‖(w' i.val - (q i : ℝ)) • (i.val.val : Z)‖ := by
        simpa only [sub_smul] using norm_sum_le Finset.univ _
    _ = ∑ i : s, |w' i.val - (q i : ℝ)| * ‖(i.val.val : Z)‖ := by
        simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : s, δ * M := Finset.sum_le_sum fun i _ ↦ by
        have h1 : |w' i.val - (q i : ℝ)| ≤ δ :=
          abs_le.mpr ⟨by linarith [(hq_lt i).2], by linarith [(hq_lt i).1]⟩
        have h2 : ‖(i.val.val : Z)‖ ≤ M := by
          have := Finset.single_le_sum (s := s) (f := fun d' : D ↦ ‖(d'.val : Z)‖)
            (fun _ _ ↦ norm_nonneg _) i.property
          linarith
        exact mul_le_mul h1 h2 (norm_nonneg _) hδ_pos.le
    _ = ε * ((s.card : ℝ) / (s.card + 1 : ℝ)) := by simp [δ]; field_simp
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
    _ = ε := mul_one _

private lemma exists_slice_diam_le_of_isReflexive {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {K : Set Z} (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (zStar : StrongDual ℝ Z) (α : ℝ),
      (∃ x ∈ K, α < zStar x) ∧
      ∀ x ∈ K, α < zStar x → ∀ y ∈ K, α < zStar y → ‖x - y‖ ≤ ε := by
  by_contra! H
  have h_tri : ∀ a b c : Z, ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
    simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)
  have h_hull_mem : ∀ x ∈ K, x ∈ closure (convexHull ℝ (K \ Metric.closedBall x (ε / 3))) := by
    intro x hxK; by_contra hx_not
    obtain ⟨zStar, α, h_sep, h_gt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _).closure isClosed_closure hx_not
    obtain ⟨y₁, hy₁K, hy₁α, y₂, hy₂K, hy₂α, h_far⟩ := H zStar α ⟨x, hxK, h_gt⟩
    have hy₁_ball : y₁ ∈ Metric.closedBall x (ε / 3) := by
      by_contra hnot
      exact (h_sep y₁ (subset_closure (subset_convexHull ℝ _ ⟨hy₁K, hnot⟩))).not_gt hy₁α
    have hy₂_ball : y₂ ∈ Metric.closedBall x (ε / 3) := by
      by_contra hnot
      exact (h_sep y₂ (subset_closure (subset_convexHull ℝ _ ⟨hy₂K, hnot⟩))).not_gt hy₂α
    rw [Metric.mem_closedBall, dist_eq_norm_sub] at hy₁_ball hy₂_ball
    have h1 := h_tri y₁ x y₂; rw [norm_sub_rev x y₂] at h1; linarith
  obtain ⟨x₀, hx₀K⟩ := hK_ne
  classical
  have hex_fin : ∀ (x : Z) (m : ℕ), ∃ G : Finset Z,
      x ∈ K → (↑G : Set Z) ⊆ K \ Metric.closedBall x (ε / 3) ∧
        ∃ w ∈ convexHull ℝ (↑G : Set Z), ‖x - w‖ < 1 / (m + 1 : ℝ) := by
    intro x m; by_cases hxK : x ∈ K
    · obtain ⟨w, hw_hull, hw_dist⟩ :=
        Metric.mem_closure_iff.mp (h_hull_mem x hxK) (1 / (m + 1 : ℝ)) (by positivity)
      obtain ⟨ι, hfin, t, y, ht_nonneg, ht_sum, hy_mem, rfl⟩ :=
        mem_convexHull_iff_exists_fintype.mp hw_hull
      refine ⟨Finset.univ.image y, fun _ ↦ ⟨?_, ⟨∑ i, t i • y i, ?_, by
        rwa [dist_eq_norm_sub] at hw_dist⟩⟩⟩
      · intro z hz
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨i, _, rfl⟩
        exact hy_mem i
      · exact mem_convexHull_iff_exists_fintype.mpr ⟨ι, hfin, t, y, ht_nonneg, ht_sum,
          fun i ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩
    · exact ⟨∅, fun h ↦ absurd h hxK⟩
  choose G hG_spec using hex_fin
  let F : ℕ → Finset Z := Nat.rec {x₀} fun n prev ↦
    prev ∪ prev.biUnion fun x ↦ (Finset.range (n + 1)).biUnion fun m ↦ G x m
  have hF_sub : ∀ n, {z | z ∈ F n} ⊆ K := by
    intro n; induction n with
    | zero => simp [F, hx₀K]
    | succ n ih =>
      intro z hz
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · exact ih hz₁
      · rcases Finset.mem_biUnion.mp hz₂ with ⟨x, hx_prev, hz₃⟩
        rcases Finset.mem_biUnion.mp hz₃ with ⟨m, _, hz₄⟩
        exact ((hG_spec x m (ih hx_prev)).1 (Finset.mem_coe.mpr hz₄)).1
  let D : Set Z := ⋃ n, {z | z ∈ F n}
  have hD_sub : D ⊆ K := Set.iUnion_subset hF_sub
  let K₀ : Set Z := closure (convexHull ℝ D)
  have hK₀_sub : K₀ ⊆ K := hK_closed.closure_subset_iff.mpr (convexHull_min hD_sub hK_conv)
  have hK₀_sep : TopologicalSpace.IsSeparable K₀ :=
    isSeparable_closure_convexHull_of_countable (Set.countable_iUnion fun n ↦ (F n).countable_toSet)
  have hK₀_slice : ∀ z ∈ K₀, z ∈ closure (convexHull ℝ (K₀ \ Metric.closedBall z (ε / 6))) := by
    intro z hzK₀; rw [Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨w, hw_hull, hw_dist⟩ :=
      Metric.mem_closure_iff.mp hzK₀ (min (δ / 2) (ε / 12)) (lt_min (half_pos hδ) (by positivity))
    obtain ⟨ι, hfin, t, x, ht_nonneg, ht_sum, hx_mem, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hw_hull
    obtain ⟨m, hm_lt⟩ := exists_nat_gt (2 / δ)
    have hm_inv : 1 / (m + 1 : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      have h1 : 2 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm_lt; nlinarith
    have hex_y : ∀ i : ι, ∃ y : Z,
        y ∈ convexHull ℝ (K₀ \ Metric.closedBall z (ε / 6)) ∧ ‖x i - y‖ ≤ δ / 2 := by
      intro i; by_cases hfar : ε / 6 < ‖z - x i‖
      · refine ⟨x i, subset_convexHull ℝ _ ⟨subset_closure (subset_convexHull ℝ _ (hx_mem i)), ?_⟩,
          by simpa using (half_pos hδ).le⟩
        rw [Metric.mem_closedBall, dist_eq_norm_sub, norm_sub_rev]; exact not_le.mpr hfar
      · push Not at hfar
        rcases Set.mem_iUnion.mp (hx_mem i) with ⟨n, hxn⟩
        obtain ⟨y, hy_hull, hy_dist⟩ := (hG_spec (x i) m (hD_sub (hx_mem i))).2
        have hG_sub : (↑(G (x i) m) : Set Z) ⊆ K₀ \ Metric.closedBall z (ε / 6) := by
          intro u hu
          have hu_F : u ∈ F (max n m + 1) := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x i, ?_, ?_⟩)
            · have hle : n ≤ max n m := le_max_left n m
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
              rw [hd]; clear * - hxn
              induction d with
              | zero => simpa using hxn
              | succ d ih => exact Finset.mem_union_left _ ih
            · exact Finset.mem_biUnion.mpr
                ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right n m)), hu⟩
          refine ⟨subset_closure (subset_convexHull ℝ _
            (Set.mem_iUnion.mpr ⟨max n m + 1, hu_F⟩)), ?_⟩
          have hu_not := ((hG_spec (x i) m (hD_sub (hx_mem i))).1 hu).2
          rw [Metric.mem_closedBall, dist_eq_norm_sub, not_le] at hu_not ⊢
          have h1 := h_tri u z (x i); linarith
        exact ⟨y, convexHull_mono hG_sub hy_hull, hy_dist.le.trans hm_inv.le⟩
    choose y hy_hull hy_dist using hex_y
    refine ⟨∑ i, t i • y i,
      (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ht_nonneg i) ht_sum (fun i _ ↦ hy_hull i), ?_⟩
    rw [dist_eq_norm_sub] at hw_dist ⊢
    have h_sub : z - ∑ i, t i • y i = (z - ∑ i, t i • x i) + ∑ i, t i • (x i - y i) := by
      calc z - ∑ i, t i • y i
        _ = (z - ∑ i, t i • x i) + (∑ i, t i • x i - ∑ i, t i • y i) := by abel
        _ = (z - ∑ i, t i • x i) + ∑ i, t i • (x i - y i) := by
            rw [← Finset.sum_sub_distrib]; simp_rw [smul_sub]
    rw [h_sub]
    calc ‖(z - ∑ i, t i • x i) + ∑ i, t i • (x i - y i)‖
      _ ≤ ‖z - ∑ i, t i • x i‖ + ∑ i, ‖t i • (x i - y i)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      _ = ‖z - ∑ i, t i • x i‖ + ∑ i, t i * ‖x i - y i‖ := by
          simp_rw [norm_smul, Real.norm_of_nonneg (ht_nonneg _)]
      _ ≤ ‖z - ∑ i, t i • x i‖ + ∑ i, t i * (δ / 2) :=
          add_le_add_right (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hy_dist i) (ht_nonneg i)) _
      _ = ‖z - ∑ i, t i • x i‖ + δ / 2 := by rw [← Finset.sum_mul, ht_sum, one_mul]
      _ < δ / 2 + δ / 2 := add_lt_add_left (lt_of_lt_of_le hw_dist (min_le_left _ _)) _
      _ = δ := add_halves δ
  let W₀ : Set (WeakSpace ℝ Z) := toWeakSpace ℝ Z '' K₀
  have hW₀_comp : IsCompact W₀ :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hZ isClosed_closure
      (convex_convexHull ℝ D).closure (hK_bdd.subset hK₀_sub)
  have hW₀_conv : Convex ℝ W₀ :=
    (convex_convexHull ℝ D).closure.linear_image (toWeakSpace ℝ Z).toLinearMap
  have hW₀_ne : W₀.Nonempty := ⟨toWeakSpace ℝ Z x₀, x₀,
    subset_closure (subset_convexHull ℝ D (Set.mem_iUnion.mpr ⟨0, by simp [F]⟩)), rfl⟩
  have : MetrizableSpace W₀ :=
    TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hK₀_sep hW₀_comp
  obtain ⟨S_dense, hS_count, hS_dense⟩ := hK₀_sep
  have hS_ne : S_dense.Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    rcases hW₀_ne with ⟨_, x, hx, rfl⟩; have := hS_dense hx; simp [h_emp] at this
  obtain ⟨d, hd_surj⟩ := hS_count.exists_eq_range hS_ne
  let B : ℕ → Set (WeakSpace ℝ Z) :=
    fun k ↦ toWeakSpace ℝ Z '' (K₀ ∩ Metric.closedBall (d k) (ε / 24))
  have hB_comp : ∀ k, IsCompact (B k) := fun k ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hZ
      (isClosed_closure.inter Metric.isClosed_closedBall)
      ((convex_convexHull ℝ D).closure.inter (convex_closedBall _ _))
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hB_conv : ∀ k, Convex ℝ (B k) := fun k ↦
    ((convex_convexHull ℝ D).closure.inter (convex_closedBall _ _)).linear_image
      (toWeakSpace ℝ Z).toLinearMap
  have hW₀_cover : W₀ ⊆ ⋃ k, B k := by
    rintro _ ⟨x, hxK₀, rfl⟩
    obtain ⟨y, hyS, hy_dist⟩ :=
      Metric.mem_closure_iff.mp (hS_dense hxK₀) (ε / 24) (by positivity)
    rw [hd_surj] at hyS; rcases hyS with ⟨k, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, x, ⟨hxK₀, hy_dist.le⟩, rfl⟩
  let : LocallyConvexSpace ℝ (WeakSpace ℝ Z) := WeakBilin.locallyConvexSpace
  let E₀ : Set (WeakSpace ℝ Z) := W₀.extremePoints ℝ
  have hE₀_hull : closure (convexHull ℝ E₀) = W₀ :=
    closure_convexHull_extremePoints hW₀_comp hW₀_conv
  let W : Set (WeakSpace ℝ Z) := closure E₀
  have hW_sub : W ⊆ W₀ := hW₀_comp.isClosed.closure_subset_iff.mpr extremePoints_subset
  have hW_comp : IsCompact W := hW₀_comp.of_isClosed_subset isClosed_closure hW_sub
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW_comp
  have : MetrizableSpace W := (Topology.IsEmbedding.inclusion hW_sub).metrizableSpace
  let : MetricSpace W := TopologicalSpace.metrizableSpaceMetric W
  have hW_ne : W.Nonempty := by
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty] at h_emp
    have hE₀_emp : E₀ = ∅ := Set.eq_empty_of_subset subset_closure h_emp
    rw [hE₀_emp, convexHull_empty, closure_empty] at hE₀_hull
    exact hW₀_ne.ne_empty hE₀_hull.symm
  have : Nonempty W := hW_ne.to_subtype
  obtain ⟨k₀, h_int_ne⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun k ↦ ((↑) : W → WeakSpace ℝ Z) ⁻¹' B k)
    (fun k ↦ (hB_comp k).isClosed.preimage continuous_subtypeVal)
    (Set.eq_univ_iff_forall.mpr fun w ↦
      Set.mem_iUnion.mpr (by
        simpa using hW₀_cover (hW_sub w.property)))
  rcases h_int_ne with ⟨w₀, hw₀_int⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hw₀_int
  rcases hw₀_int with ⟨U, hU_nhds, hU_sub⟩
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hw₀V⟩
  obtain ⟨e₀, he₀V, he₀E⟩ : (V ∩ E₀).Nonempty := mem_closure_iff.mp w₀.property V hV_open hw₀V
  have hEV_sub : E₀ ∩ V ⊆ B k₀ := fun e ⟨heE, heV⟩ ↦
    @hU_sub ⟨e, subset_closure heE⟩ (hVU heV)
  let S₁ : Set (WeakSpace ℝ Z) := E₀ \ V
  let S₂ : Set (WeakSpace ℝ Z) := E₀ ∩ V
  let z₀ : Z := (toWeakSpace ℝ Z).symm e₀
  have hz₀K₀ : z₀ ∈ K₀ := by
    rcases extremePoints_subset he₀E with ⟨x, hx, hxe⟩
    have hx_eq : x = z₀ :=
      (toWeakSpace ℝ Z).injective (hxe.trans (LinearEquiv.apply_symm_apply _ _).symm)
    exact hx_eq ▸ hx
  by_cases hS₁_emp : S₁ = ∅
  · have hE₀_eq : E₀ = S₂ := Set.Subset.antisymm
      (fun e he ↦ by
        by_contra hnot
        have : e ∈ S₁ := ⟨he, fun hv ↦ hnot ⟨he, hv⟩⟩
        simp [hS₁_emp] at this)
      Set.inter_subset_left
    have hW₀_sub_B : W₀ ⊆ B k₀ := by
      rw [← hE₀_hull, hE₀_eq]
      exact (hB_comp k₀).isClosed.closure_subset_iff.mpr
        ((hB_conv k₀).convexHull_subset_iff.mpr hEV_sub)
    obtain ⟨_, hu_hull, _⟩ :=
      Metric.mem_closure_iff.mp (hK₀_slice z₀ hz₀K₀) (ε / 12) (by positivity)
    have h_empty : K₀ \ Metric.closedBall z₀ (ε / 6) = ∅ := by
      ext x; simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm_sub, not_le,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hxK₀
      rcases hW₀_sub_B ⟨x, hxK₀, rfl⟩ with ⟨x', hx', hxx'⟩
      rcases hW₀_sub_B (extremePoints_subset he₀E) with ⟨y', hy', hy'e⟩
      have h1 := hx'.2; have h2 := hy'.2
      have hy'_eq : y' = z₀ :=
        (toWeakSpace ℝ Z).injective (hy'e.trans (LinearEquiv.apply_symm_apply _ _).symm)
      rw [(toWeakSpace ℝ Z).injective hxx', Metric.mem_closedBall, dist_eq_norm_sub] at h1
      rw [hy'_eq, Metric.mem_closedBall, dist_eq_norm_sub] at h2
      have h3 := h_tri x (d k₀) z₀; rw [norm_sub_rev (d k₀) z₀] at h3; linarith
    rw [h_empty] at hu_hull; simp at hu_hull
  · push Not at hS₁_emp
    let C₁ : Set (WeakSpace ℝ Z) := closure (convexHull ℝ S₁)
    let C₂ : Set (WeakSpace ℝ Z) := closure (convexHull ℝ S₂)
    have hC₁_sub : C₁ ⊆ W₀ := hW₀_comp.isClosed.closure_subset_iff.mpr
      (hW₀_conv.convexHull_subset_iff.mpr fun _ h ↦ extremePoints_subset h.1)
    have hC₂_sub_B : C₂ ⊆ B k₀ :=
      (hB_comp k₀).isClosed.closure_subset_iff.mpr ((hB_conv k₀).convexHull_subset_iff.mpr hEV_sub)
    have hC₁_comp : IsCompact C₁ := hW₀_comp.of_isClosed_subset isClosed_closure hC₁_sub
    have hC₂_comp : IsCompact C₂ := (hB_comp k₀).isClosed.closure_subset_iff.mpr
      ((hB_conv k₀).convexHull_subset_iff.mpr hEV_sub) |> fun h ↦
        (hB_comp k₀).of_isClosed_subset isClosed_closure h
    have hC₁_conv : Convex ℝ C₁ := (convex_convexHull ℝ S₁).closure
    have hC₂_conv : Convex ℝ C₂ := (convex_convexHull ℝ S₂).closure
    have hC₁_ne : C₁.Nonempty := hS₁_emp.mono fun _ h ↦ subset_closure (subset_convexHull ℝ S₁ h)
    have hC₂_ne : C₂.Nonempty := ⟨e₀, subset_closure (subset_convexHull ℝ S₂ ⟨he₀E, he₀V⟩)⟩
    have h_join_eq : convexJoin ℝ C₁ C₂ = W₀ := by
      rw [← hC₁_conv.convexHull_union hC₂_conv hC₁_ne hC₂_ne]
      have h_join_comp : IsCompact (convexHull ℝ (C₁ ∪ C₂)) :=
        isCompact_convexHull_union hC₁_comp hC₂_comp hC₁_conv hC₂_conv hC₁_ne hC₂_ne
      refine Set.Subset.antisymm (convexHull_min
        (Set.union_subset hC₁_sub
          (hC₂_sub_B.trans (Set.image_mono Set.inter_subset_left))) hW₀_conv) ?_
      rw [← hE₀_hull]
      refine h_join_comp.isClosed.closure_subset_iff.mpr (convexHull_mono fun e heE ↦ ?_)
      by_cases heV : e ∈ V
      · exact Set.mem_union_right _ (subset_closure (subset_convexHull ℝ S₂ ⟨heE, heV⟩))
      · exact Set.mem_union_left _ (subset_closure (subset_convexHull ℝ S₁ ⟨heE, heV⟩))
    have h_eval_cont : ∀ φ : StrongDual ℝ Z,
        Continuous fun v : WeakSpace ℝ Z ↦ φ ((toWeakSpace ℝ Z).symm v) :=
      fun φ ↦ LinearMap.IsWeak.continuous_eval (WeakBilin.pairing (topDualPairing ℝ Z).flip) φ
    have he₀_not_C₁ : e₀ ∉ C₁ := by
      intro he₀_C₁
      have he₀_ext_C₁ : e₀ ∈ C₁.extremePoints ℝ :=
        ⟨he₀_C₁, fun x hx y hy hseg ↦ he₀E.2 (hC₁_sub hx) (hC₁_sub hy) hseg⟩
      let T : Set (WeakSpace ℝ Z) := closure S₁
      have hT_sub : T ⊆ C₁ := closure_mono (subset_convexHull ℝ S₁)
      have hT_comp : IsCompact T := hC₁_comp.of_isClosed_subset isClosed_closure hT_sub
      have hT_ne : T.Nonempty := hS₁_emp.mono subset_closure
      have he₀_not_T : e₀ ∉ T := fun he₀T ↦
        (hV_open.isClosed_compl.closure_subset_iff.mpr (fun _ (h : _ ∈ E₀ \ V) ↦ h.2) he₀T) he₀V
      have hex_piece : ∀ t : T, ∃ (U_t K_t : Set (WeakSpace ℝ Z)),
          IsOpen U_t ∧ t.val ∈ U_t ∧ IsCompact K_t ∧ Convex ℝ K_t ∧
          K_t.Nonempty ∧ K_t ⊆ C₁ ∧ C₁ ∩ U_t ⊆ K_t ∧ e₀ ∉ K_t := by
        rintro ⟨t, htT⟩
        let d_t : Z := (toWeakSpace ℝ Z).symm t - z₀
        have h_diff_ne : d_t ≠ 0 := fun h0 ↦ he₀_not_T (by
          have ht_eq : t = e₀ := (toWeakSpace ℝ Z).symm.injective (sub_eq_zero.mp h0)
          exact ht_eq ▸ htT)
        obtain ⟨Λ, _, hΛ_val⟩ := exists_dual_vector ℝ d_t (norm_ne_zero_iff.mpr h_diff_ne)
        let δ_t : ℝ := ‖d_t‖ / 2
        have hδ_pos : 0 < δ_t := half_pos (norm_pos_iff.mpr h_diff_ne)
        let f_t : WeakSpace ℝ Z →ₗ[ℝ] ℝ :=
          Λ.toLinearMap.comp (toWeakSpace ℝ Z).symm.toLinearMap
        have hf_cont : Continuous f_t := h_eval_cont Λ
        refine ⟨{v | |f_t v - f_t t| < δ_t}, C₁ ∩ {v | |f_t v - f_t t| ≤ δ_t},
          isOpen_lt (hf_cont.sub continuous_const).abs continuous_const, ?_, ?_, ?_, ?_,
          Set.inter_subset_left, ?_, ?_⟩
        · simp [f_t, hδ_pos]
        · exact hC₁_comp.of_isClosed_subset
            (isClosed_closure.inter
              (isClosed_le (hf_cont.sub continuous_const).abs continuous_const))
            Set.inter_subset_left
        · refine hC₁_conv.inter fun x hx y hy a b ha hb hab ↦ ?_
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          have h_lin : f_t (a • x + b • y) - f_t t =
              a * (f_t x - f_t t) + b * (f_t y - f_t t) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            calc a * f_t x + b * f_t y - f_t t
              _ = a * f_t x + b * f_t y - (a + b) * f_t t := by rw [hab, one_mul]
              _ = a * (f_t x - f_t t) + b * (f_t y - f_t t) := by ring
          rw [h_lin]
          calc |a * (f_t x - f_t t) + b * (f_t y - f_t t)|
            _ ≤ |a * (f_t x - f_t t)| + |b * (f_t y - f_t t)| := abs_add_le _ _
            _ = a * |f_t x - f_t t| + b * |f_t y - f_t t| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * δ_t + b * δ_t := add_le_add
                (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
            _ = δ_t := by rw [← add_mul, hab, one_mul]
        · exact ⟨t, hT_sub htT, by simp [f_t, hδ_pos.le]⟩
        · exact fun v ⟨hv1, hv2⟩ ↦ ⟨hv1, (le_of_lt hv2 : |f_t v - f_t t| ≤ δ_t)⟩
        · rintro ⟨_, he₀_le⟩
          simp only [Set.mem_ofPred_eq, f_t, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
            Function.comp_apply, ContinuousLinearMap.coe_coe] at he₀_le
          have h_eq : Λ ((toWeakSpace ℝ Z).symm e₀) - Λ ((toWeakSpace ℝ Z).symm t) = -Λ d_t := by
            have hsub : (toWeakSpace ℝ Z).symm e₀ - (toWeakSpace ℝ Z).symm t = -d_t := by
              dsimp [d_t, z₀]; abel
            rw [← map_sub, hsub, map_neg]
          have hΛd : Λ d_t = ‖d_t‖ := by simpa using hΛ_val
          rw [h_eq, hΛd, abs_neg, abs_of_nonneg (norm_nonneg _)] at he₀_le
          dsimp only [δ_t] at he₀_le hδ_pos
          linarith
      choose U_t K_t hU_open htU hK_comp hK_conv hK_ne hKC₁ hUK h_not_e₀ using hex_piece
      obtain ⟨s, hs_cov⟩ := hT_comp.elim_finite_subcover (fun t : T ↦ U_t t)
        (fun t ↦ hU_open t) (fun x hxT ↦ Set.mem_iUnion.mpr ⟨⟨x, hxT⟩, htU ⟨x, hxT⟩⟩)
      have hs_ne : s.Nonempty := by
        by_contra h_emp; rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        rcases hT_ne with ⟨x, hxT⟩; have := hs_cov hxT; simp [h_emp] at this
      have hH_props : ∀ s' : Finset T, s'.Nonempty →
          IsCompact (convexHull ℝ (⋃ t ∈ s', K_t t)) ∧
          Convex ℝ (convexHull ℝ (⋃ t ∈ s', K_t t)) ∧
          (convexHull ℝ (⋃ t ∈ s', K_t t)).Nonempty := by
        intro s'; induction s' using Finset.induction_on with
        | empty => intro hne; simp at hne
        | insert a s₀ ha ih =>
          intro _
          by_cases hs₀ : s₀.Nonempty
          · obtain ⟨hc₀, hv₀, hne₀⟩ := ih hs₀
            have h_eq : (⋃ t ∈ insert a s₀, K_t t) = K_t a ∪ ⋃ t ∈ s₀, K_t t := by
              ext x; simp
            have h_hull_eq : convexHull ℝ (K_t a ∪ ⋃ t ∈ s₀, K_t t) =
                convexHull ℝ (K_t a ∪ convexHull ℝ (⋃ t ∈ s₀, K_t t)) :=
              Set.Subset.antisymm
                (convexHull_mono (Set.union_subset_union_right _ (subset_convexHull ℝ _)))
                (convexHull_min (Set.union_subset (subset_convexHull ℝ _ |>.trans
                  (convexHull_mono Set.subset_union_left))
                  (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
            rw [h_eq, h_hull_eq]
            exact ⟨isCompact_convexHull_union (hK_comp a) hc₀ (hK_conv a) hv₀ (hK_ne a) hne₀,
              convex_convexHull ℝ _, (hK_ne a).mono
                (Set.subset_union_left.trans (subset_convexHull ℝ _))⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hs₀; subst hs₀
            have h_eq : (⋃ t ∈ insert a (∅ : Finset T), K_t t) = K_t a := by simp
            rw [h_eq, (hK_conv a).convexHull_eq]
            exact ⟨hK_comp a, hK_conv a, hK_ne a⟩
      obtain ⟨hH_comp, hH_conv, _⟩ := hH_props s hs_ne
      have hT_sub_H : T ⊆ convexHull ℝ (⋃ t ∈ s, K_t t) := fun x hxT ↦ by
        rcases Set.mem_iUnion₂.mp (hs_cov hxT) with ⟨t, hts, hxU⟩
        exact subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨t, hts, hUK t ⟨hT_sub hxT, hxU⟩⟩)
      have he₀_H : e₀ ∈ convexHull ℝ (⋃ t ∈ s, K_t t) :=
        hH_comp.isClosed.closure_subset_iff.mpr
          (convexHull_min (subset_closure.trans hT_sub_H) hH_conv) he₀_C₁
      obtain ⟨ι, _, w, y, hw_nonneg, hw_sum, hy_mem, hy_eq⟩ :=
        mem_convexHull_iff_exists_fintype.mp he₀_H
      have hex_pos : ∃ i₀ : ι, 0 < w i₀ := by
        by_contra! hall
        have hsum0 : ∑ i : ι, w i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw_nonneg i)
        linarith
      obtain ⟨i₀, hwi₀⟩ := hex_pos
      have hy_C₁ : ∀ i : ι, y i ∈ C₁ := fun i ↦ by
        rcases Set.mem_iUnion₂.mp (hy_mem i) with ⟨t, _, hyt⟩; exact hKC₁ t hyt
      have hyi₀_eq : y i₀ = e₀ := by
        by_cases hw1 : w i₀ = 1
        · have hother : ∀ i : ι, i ≠ i₀ → w i = 0 := fun i hne ↦ by
            by_contra hne0
            have hpos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hne0)
            have hsum_ge : w i₀ + w i ≤ ∑ j : ι, w j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
              gcongr
              exact Finset.single_le_sum (fun j _ ↦ hw_nonneg j)
                (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
            linarith
          have hsum_single : ∑ i : ι, w i • y i = w i₀ • y i₀ :=
            Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hother i hne]) (by simp)
          rw [← hy_eq, hsum_single, hw1, one_smul]
        · have hwi₀_lt : w i₀ < 1 := lt_of_le_of_ne (by
            have := Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i₀); linarith) hw1
          let r : ℝ := 1 - w i₀
          have hr_pos : 0 < r := sub_pos.mpr hwi₀_lt
          let z_rem : WeakSpace ℝ Z := ∑ i ∈ Finset.univ.erase i₀, (w i / r) • y i
          have hz_r : ∑ i ∈ Finset.univ.erase i₀, w i = r := by
            have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
            dsimp [r]; linarith
          have hz_sum : ∑ i ∈ Finset.univ.erase i₀, w i / r = 1 := by
            rw [← Finset.sum_div, hz_r, div_self hr_pos.ne']
          have hz_C₁ : z_rem ∈ C₁ := hC₁_conv.sum_mem
            (fun i _ ↦ div_nonneg (hw_nonneg i) hr_pos.le) hz_sum (fun i _ ↦ hy_C₁ i)
          have hcomb_e₀ : w i₀ • y i₀ + r • z_rem = e₀ := by
            dsimp [z_rem]; rw [Finset.smul_sum]
            have h_term : ∀ i ∈ Finset.univ.erase i₀, r • ((w i / r) • y i) = w i • y i :=
              fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']
            rw [Finset.sum_congr rfl h_term,
              Finset.add_sum_erase Finset.univ (fun i ↦ w i • y i) (Finset.mem_univ i₀), hy_eq]
          exact he₀_ext_C₁.2 (hy_C₁ i₀) hz_C₁
            ⟨w i₀, r, hwi₀, hr_pos, by dsimp [r]; ring, hcomb_e₀⟩
      rcases Set.mem_iUnion₂.mp (hy_mem i₀) with ⟨t, _, hyt⟩
      exact h_not_e₀ t (hyi₀_eq ▸ hyt)
    let K₁ : Set Z := (toWeakSpace ℝ Z) ⁻¹' C₁
    have hz₀_not_K₁ : z₀ ∉ K₁ := fun hmem ↦ he₀_not_C₁ (by
      have : toWeakSpace ℝ Z z₀ = e₀ := by simp [z₀]
      exact this ▸ hmem)
    obtain ⟨zStar, α, h_sep, h_gt⟩ := geometric_hahn_banach_closed_point
      (hC₁_conv.linear_preimage (toWeakSpace ℝ Z).toLinearMap)
      (hC₁_comp.isClosed.preimage (toWeakSpaceCLM ℝ Z).continuous) hz₀_not_K₁
    have h_img_comp : ∀ {W' : Set (WeakSpace ℝ Z)}, IsCompact W' →
        IsCompact (zStar '' ((toWeakSpace ℝ Z) ⁻¹' W')) := fun {W'} hW' ↦ by
      have h_eq : zStar '' ((toWeakSpace ℝ Z) ⁻¹' W') =
          (fun v : WeakSpace ℝ Z ↦ zStar ((toWeakSpace ℝ Z).symm v)) '' W' := by
        ext r; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨toWeakSpace ℝ Z x, hx, by simp⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨(toWeakSpace ℝ Z).symm v, by simpa using hv, rfl⟩
      rw [h_eq]; exact hW'.image (h_eval_cont zStar)
    have hK₀_pre : K₀ = (toWeakSpace ℝ Z) ⁻¹' W₀ := by
      ext x; simp [W₀, (toWeakSpace ℝ Z).injective.eq_iff]
    have hK₁_sub : K₁ ⊆ K₀ := fun x hx ↦ hK₀_pre ▸ hC₁_sub hx
    have h_img₁_comp : IsCompact (zStar '' K₁) := h_img_comp hC₁_comp
    have h_img₀_comp : IsCompact (zStar '' K₀) := hK₀_pre ▸ h_img_comp hW₀_comp
    have hK₁_ne : K₁.Nonempty := ⟨(toWeakSpace ℝ Z).symm hC₁_ne.some, by
      simpa [K₁] using hC₁_ne.some_mem⟩
    let m₁ : ℝ := sSup (zStar '' K₁)
    have hm₁_lt : m₁ < α := by
      obtain ⟨x₁, hx₁, hx₁_eq⟩ :=
        h_img₁_comp.isClosed.csSup_mem (hK₁_ne.image zStar) h_img₁_comp.bddAbove
      change sSup (zStar '' K₁) < α
      rw [← hx₁_eq]
      exact h_sep x₁ hx₁
    let M : ℝ := sSup (zStar '' K₀)
    have hM_gt : α < M := lt_of_lt_of_le h_gt
      (le_csSup h_img₀_comp.bddAbove (Set.mem_image_of_mem zStar hz₀K₀))
    let m_low : ℝ := max α m₁
    have hm_low_lt : m_low < M := max_lt hM_gt (hm₁_lt.trans hM_gt)
    have h_diff_pos : 0 < m_low - m₁ := sub_pos.mpr (hm₁_lt.trans_le (le_max_left α m₁))
    obtain ⟨R₀, hR₀⟩ := (hK_bdd.subset hK₀_sub).subset_closedBall (0 : Z)
    let D_bnd : ℝ := 2 * max R₀ 0 + 1
    have hD_pos : 0 < D_bnd := by positivity
    let δ_β : ℝ := min ((M - m_low) / 2) ((ε / 24) * (m_low - m₁) / (D_bnd + 1))
    have hδ_β_pos : 0 < δ_β := lt_min (half_pos (sub_pos.mpr hm_low_lt)) (by positivity)
    let β : ℝ := M - δ_β
    have hβ_gt : m_low < β := by
      have := min_le_left ((M - m_low) / 2) ((ε / 24) * (m_low - m₁) / (D_bnd + 1))
      dsimp [β]; linarith
    obtain ⟨_, ⟨x_star, hx_star, rfl⟩, hx_star_gt⟩ :=
      exists_lt_of_lt_csSup ⟨zStar z₀, Set.mem_image_of_mem zStar hz₀K₀⟩ (sub_lt_self M hδ_β_pos)
    have h_near_ball : ∀ x ∈ K₀, β < zStar x → ‖x - d k₀‖ ≤ ε / 12 := by
      intro x hxK₀ hxβ
      have hxW₀ : toWeakSpace ℝ Z x ∈ W₀ := ⟨x, hxK₀, rfl⟩
      rw [← h_join_eq, mem_convexJoin] at hxW₀
      rcases hxW₀ with ⟨a, haC₁, b, hbC₂, u₁, t, _, ht0, hut, h_comb⟩
      have hu₁_eq : u₁ = 1 - t := by linarith
      have ht1 : t ≤ 1 := by linarith
      let x₁ : Z := (toWeakSpace ℝ Z).symm a
      let x₂ : Z := (toWeakSpace ℝ Z).symm b
      have hx₁K₁ : x₁ ∈ K₁ := by simpa [K₁, x₁] using haC₁
      have hx₁_le : zStar x₁ ≤ m₁ :=
        le_csSup h_img₁_comp.bddAbove (Set.mem_image_of_mem zStar hx₁K₁)
      rcases hC₂_sub_B hbC₂ with ⟨y₂, hy₂, hy₂b⟩
      have hx₂_eq : y₂ = x₂ := (toWeakSpace ℝ Z).injective (by simp [x₂, hy₂b])
      have hx₂K₀ : x₂ ∈ K₀ := hx₂_eq ▸ hy₂.1
      have hx₂_ball : ‖x₂ - d k₀‖ ≤ ε / 24 := by
        have h := hy₂.2; rw [hx₂_eq, Metric.mem_closedBall, dist_eq_norm_sub] at h; exact h
      have hx₂_le : zStar x₂ ≤ M :=
        le_csSup h_img₀_comp.bddAbove (Set.mem_image_of_mem zStar hx₂K₀)
      have hx_eq_comb : x = (1 - t) • x₁ + t • x₂ := (toWeakSpace ℝ Z).injective (by
        simp only [map_add, map_smul, x₁, x₂, LinearEquiv.apply_symm_apply, ← hu₁_eq]
        exact h_comb.symm)
      have hz_val : zStar x = (1 - t) * zStar x₁ + t * zStar x₂ := by
        rw [hx_eq_comb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1t_le : 1 - t ≤ δ_β / (m_low - m₁) := by
        rw [le_div_iff₀ h_diff_pos]
        have h1 : (1 - t) * zStar x₁ + t * zStar x₂ ≤ (1 - t) * m₁ + t * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁_le (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left hx₂_le ht0)
        have h3 : (1 - t) * (m_low - m₁) ≤ (1 - t) * (β - m₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht1)
        have h4 : t * (M - β) ≤ 1 * δ_β :=
          mul_le_mul ht1 (by dsimp [β]; linarith) (by dsimp [β]; linarith) zero_le_one
        linarith
      have h_dist_x₂ : ‖x - x₂‖ ≤ ε / 24 := by
        have h_sub_eq : x - x₂ = (1 - t) • (x₁ - x₂) := by
          rw [hx_eq_comb, sub_smul, one_smul, smul_sub]; module
        rw [h_sub_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        have h_x₁_norm : ‖x₁‖ ≤ max R₀ 0 := by
          have h := hR₀ (hK₁_sub hx₁K₁)
          rw [Metric.mem_closedBall, dist_zero_right] at h; exact h.trans (le_max_left R₀ 0)
        have h_x₂_norm : ‖x₂‖ ≤ max R₀ 0 := by
          have h := hR₀ hx₂K₀
          rw [Metric.mem_closedBall, dist_zero_right] at h; exact h.trans (le_max_left R₀ 0)
        have h_diff_bnd : ‖x₁ - x₂‖ ≤ D_bnd := (norm_sub_le _ _).trans (by dsimp [D_bnd]; linarith)
        calc (1 - t) * ‖x₁ - x₂‖ ≤ (δ_β / (m_low - m₁)) * D_bnd :=
              mul_le_mul h1t_le h_diff_bnd (norm_nonneg _) (div_nonneg hδ_β_pos.le h_diff_pos.le)
          _ ≤ (((ε / 24) * (m_low - m₁) / (D_bnd + 1)) / (m_low - m₁)) * D_bnd := by
              gcongr; exact min_le_right _ _
          _ = (ε / 24) * (D_bnd / (D_bnd + 1)) := by field_simp
          _ ≤ (ε / 24) * 1 :=
              mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = ε / 24 := mul_one _
      linarith [h_tri x x₂ (d k₀)]
    have h_sub_ball : K₀ \ Metric.closedBall x_star (ε / 6) ⊆ {x | zStar x ≤ β} := by
      intro x ⟨hxK₀, hx_not⟩; by_contra hgt_β
      have hgt_β' : β < zStar x := not_le.mp hgt_β
      rw [Metric.mem_closedBall, dist_eq_norm_sub, not_le] at hx_not
      have h1 := h_near_ball x hxK₀ hgt_β'
      have h2 := h_near_ball x_star hx_star hx_star_gt
      have h3 := h_tri x (d k₀) x_star; rw [norm_sub_rev (d k₀) x_star] at h3; linarith
    have h_cl_sub : closure (convexHull ℝ (K₀ \ Metric.closedBall x_star (ε / 6))) ⊆
        {x | zStar x ≤ β} :=
      (isClosed_le zStar.continuous continuous_const).closure_subset_iff.mpr
        (((convex_Iic β).linear_preimage zStar.toLinearMap).convexHull_subset_iff.mpr h_sub_ball)
    exact not_le.mpr hx_star_gt (h_cl_sub (hK₀_slice x_star hx_star))

private lemma exists_subset_diam_averageRange_le
    {Ω Z : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {C : ℝ} (_hC : 0 ≤ C) (ν : @VectorMeasure Ω m Z _ _)
    (hν_bound : ∀ S, MeasurableSet[m] S → ‖ν S‖ ≤ C * (μ S).toReal)
    {A : Set Ω} (hA : MeasurableSet[m] A) (hμA : 0 < μ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ E ⊆ A, MeasurableSet[m] E ∧ 0 < μ E ∧
      ∀ B ⊆ E, MeasurableSet[m] B → 0 < μ B →
        ‖(μ E).toReal⁻¹ • ν E - (μ B).toReal⁻¹ • ν B‖ ≤ ε := by
  let R : Set Z :=
    {z | ∃ B ⊆ A, MeasurableSet[m] B ∧ 0 < μ B ∧ z = (μ B).toReal⁻¹ • ν B}
  have hR_ne : R.Nonempty := ⟨(μ A).toReal⁻¹ • ν A, A, Subset.rfl, hA, hμA, rfl⟩
  have hR_ball : R ⊆ Metric.closedBall (0 : Z) C := fun z ⟨B, _, hB, hμB, hz⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hz]
    have hpos : 0 < (μ B).toReal := ENNReal.toReal_pos hμB.ne' (measure_ne_top μ B)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
    exact (hν_bound B hB).trans_eq (mul_comm C _)
  let K : Set Z := closure (convexHull ℝ R)
  have hK_ne : K.Nonempty := hR_ne.mono fun _ h ↦ subset_closure (subset_convexHull ℝ R h)
  obtain ⟨zStar, α₀, ⟨x₀, hx₀K, hx₀_gt⟩, h_diam⟩ :=
    exists_slice_diam_le_of_isReflexive hZ hK_ne
      ((Metric.isBounded_closedBall (x := (0 : Z)) (r := C)).subset
        (convexHull_min hR_ball (convex_closedBall (0 : Z) C))).closure
      isClosed_closure (convex_convexHull ℝ R).closure (half_pos hε)
  have hex_B₀ : ∃ B₀ ⊆ A, MeasurableSet[m] B₀ ∧ 0 < μ B₀ ∧
      α₀ < zStar ((μ B₀).toReal⁻¹ • ν B₀) := by
    rcases mem_closure_iff.mp hx₀K {x | α₀ < zStar x}
      (isOpen_lt continuous_const zStar.continuous) hx₀_gt with ⟨w, hw_gt, hw_hull⟩
    obtain ⟨ι, _, t, y, ht_nonneg, ht_sum, hyR, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hw_hull
    have hex_i : ∃ i : ι, α₀ < zStar (y i) := by
      by_contra! h_all; change α₀ < zStar (∑ i, t i • y i) at hw_gt
      have h_le : zStar (∑ i, t i • y i) ≤ α₀ := by
        rw [map_sum]
        calc ∑ i, zStar (t i • y i)
          _ = ∑ i, t i * zStar (y i) := by simp [map_smul, smul_eq_mul]
          _ ≤ ∑ i, t i * α₀ := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (h_all i) (ht_nonneg i)
          _ = α₀ := by rw [← Finset.sum_mul, ht_sum, one_mul]
      linarith
    rcases hex_i with ⟨i₀, hi₀⟩
    rcases hyR i₀ with ⟨B₀, hB₀A, hB₀, hμB₀, hy_eq⟩
    exact ⟨B₀, hB₀A, hB₀, hμB₀, hy_eq ▸ hi₀⟩
  obtain ⟨B₀, hB₀A, hB₀, hμB₀, hB₀_gt⟩ := hex_B₀
  let α : ℝ := (α₀ + zStar ((μ B₀).toReal⁻¹ • ν B₀)) / 2
  have hα₀_lt : α₀ < α := by dsimp [α]; linarith
  have hα_lt : α < zStar ((μ B₀).toReal⁻¹ • ν B₀) := by dsimp [α]; linarith
  classical
  let s : @SignedMeasure Ω m :=
    { measureOf' := fun S ↦
        if MeasurableSet[m] S then zStar (ν (S ∩ B₀)) - α * (μ (S ∩ B₀)).toReal else 0
      empty' := by simp
      not_measurable' := fun _ hS ↦ ite_eq_right hS
      m_iUnion' := fun f hf hdisj ↦ by
        have h_u : MeasurableSet[m] (⋃ i, f i) := MeasurableSet.iUnion hf
        simp only [h_u, hf, ↓reduceIte]
        have hfB : ∀ i, MeasurableSet[m] (f i ∩ B₀) := fun i ↦ (hf i).inter hB₀
        have hdisjB : Pairwise (Disjoint on fun i ↦ f i ∩ B₀) :=
          fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
        have h_eq : (⋃ i, f i) ∩ B₀ = ⋃ i, f i ∩ B₀ := Set.iUnion_inter _ _
        have h1 : HasSum (fun i ↦ zStar (ν (f i ∩ B₀))) (zStar (ν ((⋃ i, f i) ∩ B₀))) := by
          rw [h_eq]
          exact (ν.m_iUnion hfB hdisjB).map zStar.toLinearMap.toAddMonoidHom zStar.continuous
        have h_summ : Summable (fun i ↦ (μ (f i ∩ B₀)).toReal) :=
          ENNReal.summable_toReal (by rw [← measure_iUnion hdisjB hfB]; exact measure_ne_top μ _)
        have h2 : HasSum (fun i ↦ (μ (f i ∩ B₀)).toReal) ((μ ((⋃ i, f i) ∩ B₀)).toReal) := by
          have h_tsum : ∑' i, (μ (f i ∩ B₀)).toReal = (μ ((⋃ i, f i) ∩ B₀)).toReal := by
            rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top μ _),
              ← measure_iUnion hdisjB hfB, h_eq]
          exact h_tsum ▸ h_summ.hasSum
        exact h1.sub (h2.mul_left α) }
  obtain ⟨P, hP, hP_pos, hP_neg⟩ := SignedMeasure.exists_compl_positive_negative s
  rw [VectorMeasure.restrict_le_restrict_iff 0 s hP] at hP_pos
  rw [VectorMeasure.restrict_le_restrict_iff s 0 hP.compl] at hP_neg
  let E : Set Ω := B₀ ∩ P
  have hEA : E ⊆ A := inter_subset_left.trans hB₀A
  have hE : MeasurableSet[m] E := hB₀.inter hP
  have hs_val : ∀ S, MeasurableSet[m] S → s S = zStar (ν (S ∩ B₀)) - α * (μ (S ∩ B₀)).toReal :=
    fun S hS ↦ ite_eq_left hS
  have hs_B₀ : 0 < s B₀ := by
    have hpos : 0 < (μ B₀).toReal := ENNReal.toReal_pos hμB₀.ne' (measure_ne_top μ B₀)
    have h2 := mul_lt_mul_of_pos_right hα_lt hpos; rw [map_smul, smul_eq_mul] at h2
    have h3 : (μ B₀).toReal⁻¹ * zStar (ν B₀) * (μ B₀).toReal = zStar (ν B₀) := by
      field_simp [hpos.ne']
    rw [hs_val B₀ hB₀, inter_self]; linarith
  have hs_E : 0 < s E := by
    have h_split : B₀ = E ∪ (B₀ ∩ Pᶜ) := by ext ω; simp [E]
    have h_add : s B₀ = s E + s (B₀ ∩ Pᶜ) := by
      conv_lhs => rw [h_split]
      exact VectorMeasure.of_union (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2)
        hE (hB₀.inter hP.compl)
    have h_le : s (B₀ ∩ Pᶜ) ≤ 0 := by
      simpa only [zero_apply] using hP_neg (hB₀.inter hP.compl) inter_subset_right
    linarith
  have hμE : 0 < μ E := by
    by_contra! h_zero; have hμ0 : μ E = 0 := nonpos_iff_eq_zero.mp h_zero
    have hν0 : ν E = 0 := norm_le_zero_iff.mp
      ((hν_bound E hE).trans_eq (by rw [hμ0, ENNReal.toReal_zero, mul_zero]))
    have hs0 : s E = 0 := by
      rw [hs_val E hE, inter_eq_left.mpr inter_subset_left, hμ0, hν0,
        map_zero, ENNReal.toReal_zero, mul_zero, sub_self]
    linarith
  have h_mem_slice : ∀ B ⊆ E, MeasurableSet[m] B → 0 < μ B →
      (μ B).toReal⁻¹ • ν B ∈ K ∧ α₀ < zStar ((μ B).toReal⁻¹ • ν B) := fun B hBE hB hμB ↦ by
    refine ⟨subset_closure (subset_convexHull ℝ R ⟨B, hBE.trans hEA, hB, hμB, rfl⟩), ?_⟩
    have hsB : 0 ≤ s B := by simpa only [zero_apply] using hP_pos hB (hBE.trans inter_subset_right)
    rw [hs_val B hB, inter_eq_left.mpr (hBE.trans inter_subset_left)] at hsB
    have hpos : 0 < (μ B).toReal := ENNReal.toReal_pos hμB.ne' (measure_ne_top μ B)
    have h1 : α ≤ zStar ((μ B).toReal⁻¹ • ν B) := by
      rw [map_smul, smul_eq_mul, mul_comm, le_mul_inv_iff₀ hpos]; linarith
    linarith
  refine ⟨E, hEA, hE, hμE, fun B hBE hB hμB ↦ ?_⟩
  obtain ⟨hE_K, hE_gt⟩ := h_mem_slice E Subset.rfl hE hμE
  obtain ⟨hB_K, hB_gt⟩ := h_mem_slice B hBE hB hμB
  exact (h_diam _ hE_K hE_gt _ hB_K hB_gt).trans (half_le_self hε.le)

/-- **Rieffel–Phillips Radon–Nikodým differentiation for reflexive Banach spaces**: on a finite
measure space `(Ω, m, μ)`, every vector measure `ν : @VectorMeasure Ω m Z _ _` into a reflexive
real Banach space `Z` satisfying `‖ν S‖ ≤ C * (μ S).toReal` admits a strongly measurable density
`g : Ω → Z` bounded everywhere by `C` with `∫ ω in S, g ω ∂μ = ν S`. -/
theorem exists_stronglyMeasurable_radonNikodym_of_le
    {Ω Z : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {C : ℝ} (hC : 0 ≤ C) (ν : @VectorMeasure Ω m Z _ _)
    (hν_bound : ∀ S, MeasurableSet[m] S → ‖ν S‖ ≤ C * (μ S).toReal) :
    ∃ g : Ω → Z, StronglyMeasurable[m] g ∧ (∀ ω, ‖g ω‖ ≤ C) ∧
      ∀ S, MeasurableSet[m] S → ∫ ω in S, g ω ∂μ = ν S := by
  have : CompleteSpace Z := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hZ
  let Good : ℝ → Set Ω → Prop := fun ε E ↦
    MeasurableSet[m] E ∧ 0 < μ E ∧ ∀ B ⊆ E, MeasurableSet[m] B → 0 < μ B →
      ‖(μ E).toReal⁻¹ • ν E - (μ B).toReal⁻¹ • ν B‖ ≤ ε
  have hex_exhaust : ∀ {ε : ℝ}, 0 < ε →
      ∃ E_seq : ℕ → Set Ω,
        (∀ n, MeasurableSet[m] (E_seq n)) ∧
        Pairwise (Disjoint on E_seq) ∧
        (∀ n, (E_seq n).Nonempty → Good ε (E_seq n)) ∧
        μ (univ \ ⋃ n, E_seq n) = 0 := by
    intro ε hε
    obtain ⟨E_seq, hE_spec⟩ := exists_nat_strongRec_seq
      (fun (n : ℕ) (prev : Fin n → Set Ω) (E : Set Ω) ↦
        MeasurableSet[m] E ∧
        E ⊆ univ \ ⋃ i : Fin n, prev i ∧
        (E.Nonempty → Good ε E) ∧
        (∀ R, R = univ \ ⋃ i : Fin n, prev i → MeasurableSet[m] R → 0 < μ R →
          sSup {r | ∃ F ⊆ R, Good ε F ∧ (μ F).toReal = r} / 2 ≤ (μ E).toReal))
      fun n prev _ ↦ by
        let R := univ \ ⋃ i : Fin n, prev i
        by_cases hR : MeasurableSet[m] R ∧ 0 < μ R
        · let S_vals : Set ℝ := {r | ∃ F ⊆ R, Good ε F ∧ (μ F).toReal = r}
          obtain ⟨F₀, hF₀R, hF₀_good⟩ :=
            exists_subset_diam_averageRange_le hZ hC ν hν_bound hR.1 hR.2 hε
          have hS_bdd : BddAbove S_vals := ⟨(μ univ).toReal, by
            rintro _ ⟨F, _, _, rfl⟩
            exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ F))⟩
          have hs_pos : 0 < sSup S_vals :=
            lt_of_lt_of_le (ENNReal.toReal_pos hF₀_good.2.1.ne' (measure_ne_top μ F₀))
              (le_csSup hS_bdd ⟨F₀, hF₀R, hF₀_good, rfl⟩)
          obtain ⟨_, ⟨E, hER, hE_good, rfl⟩, hE_gt⟩ :=
            exists_lt_of_lt_csSup (s := S_vals) ⟨(μ F₀).toReal, F₀, hF₀R, hF₀_good, rfl⟩
              (half_lt_self hs_pos)
          exact ⟨E, hE_good.1, hER, fun _ ↦ hE_good, fun R' hR'_eq _ _ ↦ by
            rw [hR'_eq]; exact hE_gt.le⟩
        · exact ⟨∅, MeasurableSet.empty, empty_subset _, fun h ↦ absurd h Set.not_nonempty_empty,
            fun R' hR'_eq hR'_m hR'_pos ↦ by
              rw [hR'_eq] at hR'_m hR'_pos; exact absurd ⟨hR'_m, hR'_pos⟩ hR⟩
    have hE_meas : ∀ n, MeasurableSet[m] (E_seq n) := fun n ↦ (hE_spec n).1
    have hE_disj : Pairwise (Disjoint on E_seq) := by
      intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [Function.onFun, disjoint_left]
        exact fun ω hωi hωj ↦ ((hE_spec j).2.1 hωj).2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hωi⟩)
      · rw [Function.onFun, disjoint_left]
        exact fun ω hωi hωj ↦ ((hE_spec i).2.1 hωi).2 (mem_iUnion.mpr ⟨⟨j, hgt⟩, hωj⟩)
    refine ⟨E_seq, hE_meas, hE_disj, fun n ↦ (hE_spec n).2.2.1, ?_⟩
    by_contra h_ne_zero
    obtain ⟨E_star, hE_star_sub, hE_star_good⟩ :=
      exists_subset_diam_averageRange_le hZ hC ν hν_bound
        (MeasurableSet.univ.diff (MeasurableSet.iUnion hE_meas))
        (pos_iff_ne_zero.mpr h_ne_zero) hε
    have h_tendsto_zero : Tendsto (fun n ↦ (μ (E_seq n)).toReal) atTop (𝓝 0) :=
      (ENNReal.summable_toReal
        (by rw [← measure_iUnion hE_disj hE_meas]; exact measure_ne_top μ _)).tendsto_atTop_zero
    have h_le_all : ∀ n, (μ E_star).toReal / 2 ≤ (μ (E_seq n)).toReal := fun n ↦ by
      let R_n := univ \ ⋃ i : Fin n, E_seq i.val
      have hE_star_Rn : E_star ⊆ R_n := hE_star_sub.trans fun ω hω ↦
        ⟨trivial, fun hmem ↦ by
          rcases mem_iUnion.mp hmem with ⟨i, hωi⟩; exact hω.2 (mem_iUnion.mpr ⟨i.val, hωi⟩)⟩
      have hS_bdd : BddAbove {r | ∃ F ⊆ R_n, Good ε F ∧ (μ F).toReal = r} := ⟨(μ univ).toReal, by
        rintro _ ⟨F, _, _, rfl⟩
        exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ F))⟩
      exact (div_le_div_of_nonneg_right
        (le_csSup hS_bdd ⟨E_star, hE_star_Rn, hE_star_good, rfl⟩) zero_le_two).trans
        ((hE_spec n).2.2.2 R_n rfl
          (MeasurableSet.univ.diff (MeasurableSet.iUnion fun i ↦ hE_meas i.val))
          (hE_star_good.2.1.trans_le (measure_mono hE_star_Rn)))
    have h_star_pos : 0 < (μ E_star).toReal / 2 :=
      half_pos (ENNReal.toReal_pos hE_star_good.2.1.ne' (measure_ne_top μ E_star))
    linarith [ge_of_tendsto' h_tendsto_zero h_le_all]
  choose E_seq hE_meas hE_disj hE_good hE_null using
    fun k : ℕ ↦ hex_exhaust (ε := (2⁻¹ : ℝ) ^ (k + 1)) (by positivity)
  let val : ℕ → ℕ → Z := fun k n ↦
    if 0 < μ (E_seq k n) then (μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n) else 0
  have hval_norm : ∀ k n, ‖val k n‖ ≤ C := fun k n ↦ by
    dsimp [val]; split_ifs with hpos
    · have hp : 0 < (μ (E_seq k n)).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp]
      exact (hν_bound _ (hE_meas k n)).trans_eq (mul_comm C _)
    · simpa using hC
  let g_approx : ℕ → Ω → Z := fun k ω ↦ ∑' n : ℕ, (E_seq k n).indicator (fun _ ↦ val k n) ω
  have hg_approx_eq_of_mem : ∀ k n {ω}, ω ∈ E_seq k n → g_approx k ω = val k n := by
    intro k n ω hω; dsimp [g_approx]
    rw [tsum_eq_single n (fun m hmn ↦
      indicator_of_notMem (fun hωm ↦ disjoint_left.mp (hE_disj k hmn) hωm hω) _),
      indicator_of_mem hω]
  have hg_approx_eq_zero : ∀ k {ω}, (∀ n, ω ∉ E_seq k n) → g_approx k ω = 0 := by
    intro k ω hnot; dsimp [g_approx]; simp only [indicator_of_notMem (hnot _), tsum_zero]
  have hg_approx_meas : ∀ k, StronglyMeasurable[m] (g_approx k) := fun k ↦ by
    refine stronglyMeasurable_of_tendsto (u := atTop)
      (f := fun N ↦ ∑ n ∈ Finset.range N, (E_seq k n).indicator (fun _ ↦ val k n))
      (fun N ↦ Finset.stronglyMeasurable_sum (Finset.range N) fun n _ ↦
        stronglyMeasurable_const.indicator (hE_meas k n))
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases h_ex : ∃ n, ω ∈ E_seq k n
    · obtain ⟨n₀, hn₀⟩ := h_ex
      have h_summ : Summable (fun n ↦ (E_seq k n).indicator (fun _ ↦ val k n) ω) :=
        summable_of_ne_finset_zero (s := ({n₀} : Finset ℕ)) fun n hn ↦ by
          have hne : n ≠ n₀ := Finset.notMem_singleton.mp hn
          exact indicator_of_notMem (fun hωn ↦ disjoint_left.mp (hE_disj k hne) hωn hn₀) _
      simpa only [Finset.sum_apply, g_approx] using h_summ.hasSum.tendsto_sum_nat
    · push Not at h_ex
      have h_sum_zero : ∀ N,
          (∑ n ∈ Finset.range N, (E_seq k n).indicator (fun _ ↦ val k n)) ω = 0 := fun N ↦ by
        rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun n _ ↦ indicator_of_notMem (h_ex n) _
      simp_rw [h_sum_zero, hg_approx_eq_zero k h_ex]; exact tendsto_const_nhds
  have hg_approx_norm : ∀ k ω, ‖g_approx k ω‖ ≤ C := fun k ω ↦ by
    by_cases h_ex : ∃ n, ω ∈ E_seq k n
    · obtain ⟨n₀, hn₀⟩ := h_ex; rw [hg_approx_eq_of_mem k n₀ hn₀]; exact hval_norm k n₀
    · push Not at h_ex; rw [hg_approx_eq_zero k h_ex]; simpa using hC
  let S_null : Set (ℕ × ℕ × ℕ × ℕ) :=
    {p | μ (E_seq p.1 p.2.1 ∩ E_seq p.2.2.1 p.2.2.2) = 0}
  let N₀ : Set Ω :=
    (⋃ k, (univ \ ⋃ n, E_seq k n)) ∪
    ⋃ p ∈ S_null, (E_seq p.1 p.2.1 ∩ E_seq p.2.2.1 p.2.2.2)
  have hN₀_meas : MeasurableSet[m] N₀ :=
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.univ.diff (MeasurableSet.iUnion (hE_meas k))).union
      (MeasurableSet.biUnion (Set.to_countable S_null) fun p _ ↦
        (hE_meas p.1 p.2.1).inter (hE_meas p.2.2.1 p.2.2.2))
  have hN₀_null : μ N₀ = 0 :=
    measure_union_null (measure_iUnion_null hE_null)
      ((measure_biUnion_null_iff (Set.to_countable S_null)).mpr fun _ hp ↦ hp)
  have h_cauchy_outside : ∀ {ω}, ω ∉ N₀ → ∀ k l : ℕ,
      ‖g_approx k ω - g_approx l ω‖ ≤ (2⁻¹ : ℝ) ^ (k + 1) + (2⁻¹ : ℝ) ^ (l + 1) := by
    intro ω hωN₀ k l
    have hk_mem : ∃ n, ω ∈ E_seq k n := by
      by_contra hnot
      exact hωN₀ (Or.inl (mem_iUnion.mpr ⟨k, trivial, fun h ↦ hnot (mem_iUnion.mp h)⟩))
    have hl_mem : ∃ r, ω ∈ E_seq l r := by
      by_contra hnot
      exact hωN₀ (Or.inl (mem_iUnion.mpr ⟨l, trivial, fun h ↦ hnot (mem_iUnion.mp h)⟩))
    obtain ⟨n, hωn⟩ := hk_mem; obtain ⟨r, hωr⟩ := hl_mem
    let B := E_seq k n ∩ E_seq l r
    have hB_meas : MeasurableSet[m] B := (hE_meas k n).inter (hE_meas l r)
    have hμB_pos : 0 < μ B := by
      by_contra! h_zero
      exact hωN₀ (Or.inr (mem_iUnion₂.mpr ⟨(k, n, l, r), nonpos_iff_eq_zero.mp h_zero, hωn, hωr⟩))
    have hgood_k := hE_good k n ⟨ω, hωn⟩
    have hgood_l := hE_good l r ⟨ω, hωr⟩
    rw [hg_approx_eq_of_mem k n hωn, hg_approx_eq_of_mem l r hωr]
    simp only [val, hgood_k.2.1, hgood_l.2.1]
    have h1 := hgood_k.2.2 B inter_subset_left hB_meas hμB_pos
    have h2 := hgood_l.2.2 B inter_subset_right hB_meas hμB_pos
    rw [norm_sub_rev] at h2
    calc ‖(μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n) - (μ (E_seq l r)).toReal⁻¹ • ν (E_seq l r)‖
      _ ≤ ‖(μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n) - (μ B).toReal⁻¹ • ν B‖ +
          ‖(μ B).toReal⁻¹ • ν B - (μ (E_seq l r)).toReal⁻¹ • ν (E_seq l r)‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le ((μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n) - (μ B).toReal⁻¹ • ν B)
              ((μ B).toReal⁻¹ • ν B - (μ (E_seq l r)).toReal⁻¹ • ν (E_seq l r))
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) + (2⁻¹ : ℝ) ^ (l + 1) := add_le_add h1 h2
  have h_cauchy_seq : ∀ {ω}, ω ∉ N₀ → CauchySeq (fun k ↦ g_approx k ω) := by
    intro ω hωN₀; rw [Metric.cauchySeq_iff]; intro δ hδ
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨K, fun k hk l hl ↦ ?_⟩; rw [dist_eq_norm_sub]
    have hk_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hl_le : (2⁻¹ : ℝ) ^ (l + 1) ≤ (2⁻¹ : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    linarith [h_cauchy_outside hωN₀ k l]
  classical
  let g : Ω → Z := fun ω ↦ if ω ∈ N₀ then 0 else limUnder atTop fun k ↦ g_approx k ω
  have hg_tendsto : ∀ ω, Tendsto (fun k ↦ N₀ᶜ.indicator (g_approx k) ω) atTop (𝓝 (g ω)) :=
    fun ω ↦ by
      by_cases hω : ω ∈ N₀
      · simp [g, hω]
      · simp only [g, hω, ↓reduceIte, indicator_of_mem (mem_compl hω)]
        exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h_cauchy_seq hω))
  refine ⟨g, stronglyMeasurable_of_tendsto atTop
      (fun k ↦ (hg_approx_meas k).indicator hN₀_meas.compl) (tendsto_pi_nhds.mpr hg_tendsto),
    fun ω ↦ le_of_tendsto' (hg_tendsto ω).norm fun k ↦ by
      by_cases hω : ω ∈ N₀ <;> simp [hω, hC, hg_approx_norm k ω],
    fun S hS ↦ ?_⟩
  have h_tendsto_int :
      Tendsto (fun k ↦ ∫ ω in S, g_approx k ω ∂μ) atTop (𝓝 (∫ ω in S, g ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (hg_approx_meas k).aestronglyMeasurable.restrict)
      (integrableOn_const (hs := measure_ne_top μ S) (hC := ENNReal.coe_ne_top))
      (fun k ↦ Eventually.of_forall fun ω ↦ hg_approx_norm k ω) ?_
    rw [ae_restrict_iff' hS]
    have hN₀_ae : ∀ᵐ ω ∂μ, ω ∉ N₀ :=
      ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hN₀_null)
    exact hN₀_ae.mono fun ω hωN₀ _ ↦ by simpa [hωN₀] using hg_tendsto ω
  have h_tendsto_nu : Tendsto (fun k ↦ ∫ ω in S, g_approx k ω ∂μ) atTop (𝓝 (ν S)) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    let M_s := (μ S).toReal + 1
    have hMs_pos : 0 < M_s := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hδ hMs_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩; rw [dist_eq_norm_sub]
    have h_pieces : ∀ n, MeasurableSet[m] (S ∩ E_seq k n) := fun n ↦ hS.inter (hE_meas k n)
    have h_pieces_disj : Pairwise (Disjoint on fun n ↦ S ∩ E_seq k n) :=
      fun i j hij ↦ (hE_disj k hij).mono inter_subset_right inter_subset_right
    have h_rem_null : μ (S \ ⋃ n, (S ∩ E_seq k n)) = 0 :=
      measure_mono_null (s := S \ ⋃ n, (S ∩ E_seq k n)) (t := univ \ ⋃ n, E_seq k n)
        (fun ω hω ↦ ⟨trivial, fun hmem ↦ hω.2 (by
          rcases mem_iUnion.mp hmem with ⟨n, hωn⟩; exact mem_iUnion.mpr ⟨n, hω.1, hωn⟩)⟩)
        (hE_null k)
    have h_ae_eq : S =ᵐ[μ] ⋃ n, (S ∩ E_seq k n) :=
      ae_iff.mpr (measure_mono_null
        (s := {ω | ¬(ω ∈ S ↔ ω ∈ ⋃ n, S ∩ E_seq k n)})
        (t := S \ ⋃ n, (S ∩ E_seq k n))
        (fun ω hω ↦ by
          by_cases hωS : ω ∈ S
          · exact ⟨hωS, fun hmem ↦ hω ⟨fun _ ↦ hmem, fun _ ↦ hωS⟩⟩
          · exact False.elim (hω ⟨fun h ↦ absurd h hωS,
              fun hmem ↦ absurd (iUnion_subset (fun _ ↦ inter_subset_left) hmem) hωS⟩))
        h_rem_null)
    have h_int_tsum : HasSum (fun n ↦ ∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ)
        (∫ ω in S, g_approx k ω ∂μ) := by
      rw [setIntegral_congr_set h_ae_eq]
      exact hasSum_integral_iUnion h_pieces h_pieces_disj
        ((integrableOn_const (hs := measure_ne_top μ _) (hC := ENNReal.coe_ne_top)).mono'
          (hg_approx_meas k).aestronglyMeasurable.restrict
          (Eventually.of_forall (hg_approx_norm k)))
    have h_nu_tsum : HasSum (fun n ↦ ν (S ∩ E_seq k n)) (ν S) := by
      have h_nu_eq : ν S = ν (⋃ n, S ∩ E_seq k n) := by
        have h_sdiff_eq : S = (⋃ n, S ∩ E_seq k n) ∪ (S \ ⋃ n, S ∩ E_seq k n) := by
          ext ω; simp only [mem_union, mem_iUnion, mem_inter_iff, Set.mem_sdiff]; tauto
        have h_nu_null : ν (S \ ⋃ n, S ∩ E_seq k n) = 0 := norm_le_zero_iff.mp
          ((hν_bound _ (hS.diff (MeasurableSet.iUnion h_pieces))).trans_eq
            (by rw [h_rem_null, ENNReal.toReal_zero, mul_zero]))
        conv_lhs => rw [h_sdiff_eq]
        rw [VectorMeasure.of_union disjoint_sdiff_self_right (MeasurableSet.iUnion h_pieces)
          (hS.diff (MeasurableSet.iUnion h_pieces)), h_nu_null, add_zero]
      rw [h_nu_eq]; exact ν.m_iUnion h_pieces h_pieces_disj
    have h_term_le : ∀ n,
        ‖(∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ) - ν (S ∩ E_seq k n)‖ ≤
          (2⁻¹ : ℝ) ^ (k + 1) * (μ (S ∩ E_seq k n)).toReal := fun n ↦ by
      have h_const : ∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ =
          (μ (S ∩ E_seq k n)).toReal • val k n := by
        rw [setIntegral_congr_fun (h_pieces n) (fun _ hω ↦ hg_approx_eq_of_mem k n hω.2),
          setIntegral_const, Measure.real]
      rw [h_const]
      by_cases hμB : 0 < μ (S ∩ E_seq k n)
      · have h_nonempty : (E_seq k n).Nonempty :=
          ⟨(nonempty_of_measure_ne_zero (pos_iff_ne_zero.mp hμB)).some,
            (nonempty_of_measure_ne_zero (pos_iff_ne_zero.mp hμB)).some_mem.2⟩
        have hgood := hE_good k n h_nonempty
        simp only [val, hgood.2.1, ↓reduceIte]
        have hpB : 0 < (μ (S ∩ E_seq k n)).toReal :=
          ENNReal.toReal_pos hμB.ne' (measure_ne_top μ _)
        have h_id : (μ (S ∩ E_seq k n)).toReal • ((μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n)) -
            ν (S ∩ E_seq k n) =
            (μ (S ∩ E_seq k n)).toReal •
              ((μ (E_seq k n)).toReal⁻¹ • ν (E_seq k n) -
                (μ (S ∩ E_seq k n)).toReal⁻¹ • ν (S ∩ E_seq k n)) := by
          rw [smul_sub]; congr 1; rw [smul_smul, mul_inv_cancel₀ hpB.ne', one_smul]
        rw [h_id, norm_smul, Real.norm_of_nonneg hpB.le, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (hgood.2.2 _ inter_subset_right (h_pieces n) hμB) hpB.le
      · push Not at hμB; have hμ0 : μ (S ∩ E_seq k n) = 0 := nonpos_iff_eq_zero.mp hμB
        have hν0 : ν (S ∩ E_seq k n) = 0 := norm_le_zero_iff.mp
          ((hν_bound _ (h_pieces n)).trans_eq (by rw [hμ0, ENNReal.toReal_zero, mul_zero]))
        simp [hμ0, hν0]
    have h_summ_bound : Summable (fun n ↦ (2⁻¹ : ℝ) ^ (k + 1) * (μ (S ∩ E_seq k n)).toReal) :=
      (ENNReal.summable_toReal
        (by rw [← measure_iUnion h_pieces_disj h_pieces]; exact measure_ne_top μ _)).mul_left _
    have h_tsum_le :
        ∑' n, ‖(∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ) - ν (S ∩ E_seq k n)‖ ≤
          (2⁻¹ : ℝ) ^ (k + 1) * (μ S).toReal := by
      refine (Summable.tsum_le_tsum h_term_le
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le h_summ_bound)
        h_summ_bound).trans ?_
      rw [tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top μ _),
        ← measure_iUnion h_pieces_disj h_pieces]
      exact ENNReal.toReal_mono (measure_ne_top μ S)
        (measure_mono (iUnion_subset fun _ ↦ inter_subset_left))
    rw [← (h_int_tsum.sub h_nu_tsum).tsum_eq]
    have hk_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h1 : (2⁻¹ : ℝ) ^ (k + 1) * (μ S).toReal ≤ (2⁻¹ : ℝ) ^ K * (μ S).toReal :=
      mul_le_mul_of_nonneg_right hk_le ENNReal.toReal_nonneg
    have h2 : (2⁻¹ : ℝ) ^ K * (μ S).toReal < (2⁻¹ : ℝ) ^ K * M_s :=
      mul_lt_mul_of_pos_left (by dsimp [M_s]; linarith) (by positivity)
    calc ‖∑' n, ((∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ) - ν (S ∩ E_seq k n))‖
      _ ≤ ∑' n, ‖(∫ ω in S ∩ E_seq k n, g_approx k ω ∂μ) - ν (S ∩ E_seq k n)‖ :=
          norm_tsum_le_tsum_norm
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le h_summ_bound)
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) * (μ S).toReal := h_tsum_le
      _ < (2⁻¹ : ℝ) ^ K * M_s := by linarith
      _ < δ := (lt_div_iff₀ hMs_pos).mp hK
  exact tendsto_nhds_unique h_tendsto_int h_tendsto_nu

end ReflexiveRadonNikodym

/-! ### 3. Bochner $L^1$–$L^\infty$ Duality for Reflexive Banach Spaces -/

namespace Lp

/-- **Bochner $L^1$–$L^\infty$ duality for reflexive Banach spaces**: on a finite measure space
`(Ω, Σ, μ)`, every continuous linear functional `Φ : StrongDual ℝ (Lp Y 1 μ)` with reflexive
Banach target `Y` is represented by integration against a Bochner-measurable density
`G : Lp (StrongDual ℝ Y) ⊤ μ`. -/
theorem exists_bochnerDual_eq_of_isReflexive {Ω Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (Φ : StrongDual ℝ (Lp Y 1 μ)) :
    ∃ G : Lp (StrongDual ℝ Y) ⊤ μ, ∀ f : Lp Y 1 μ, Φ f = ∫ ω, G ω (f ω) ∂μ := by
  have : CompleteSpace Y := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hY
  have hYStar : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hY
  classical
  have h_ind_smul : ∀ {S : Set Ω} (hS : MeasurableSet S) (c : ℝ) (y : Y),
      indicatorConstLp 1 hS (measure_ne_top μ S) (c • y) =
        c • indicatorConstLp 1 hS (measure_ne_top μ S) y := fun {S} hS c y ↦ by
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hS)
        (hμs := measure_ne_top μ S) (c := c • y),
      Lp.coeFn_smul c (indicatorConstLp 1 hS (measure_ne_top μ S) y),
      indicatorConstLp_coeFn (p := 1) (hs := hS)
        (hμs := measure_ne_top μ S) (c := y)] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; by_cases hω : ω ∈ S <;> simp [hω]
  let setFunc : ∀ S : Set Ω, MeasurableSet S → StrongDual ℝ Y := fun S hS ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ Φ (indicatorConstLp 1 hS (measure_ne_top μ S) y)
        map_add' := fun y₁ y₂ ↦ by rw [← indicatorConstLp_add, map_add]
        map_smul' := fun c y ↦ by rw [h_ind_smul hS c y, map_smul, RingHom.id_apply] }
      (‖Φ‖ * (μ S).toReal) fun y ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
        calc |Φ (indicatorConstLp 1 hS (measure_ne_top μ S) y)|
          _ ≤ ‖Φ‖ * ‖indicatorConstLp 1 hS (measure_ne_top μ S) y‖ := Φ.le_opNorm _
          _ = ‖Φ‖ * (μ S).toReal * ‖y‖ := by
              rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one,
                div_self one_ne_zero, Real.rpow_one, Measure.real]; ring
  let ν : VectorMeasure Ω (StrongDual ℝ Y) :=
    { measureOf' := fun S ↦ if hS : MeasurableSet S then setFunc S hS else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte]
        ext y; simp [setFunc, indicatorConstLp_empty]
      not_measurable' := fun _ hS ↦ dite_eq_right hS
      m_iUnion' := fun f hf hdisj ↦ by
        have h_u : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
        simp only [h_u, hf, ↓reduceDIte]
        have h_summ : Summable (fun i ↦ setFunc (f i) (hf i)) :=
          Summable.of_norm_bounded
            ((ENNReal.summable_toReal
              (by rw [← measure_iUnion hdisj hf]; exact measure_ne_top μ _)).mul_left ‖Φ‖)
            fun i ↦ LinearMap.mkContinuous_norm_le _
              (mul_nonneg (norm_nonneg Φ) ENNReal.toReal_nonneg) _
        suffices h_eq : (∑' i, setFunc (f i) (hf i)) = setFunc (⋃ i, f i) h_u by
          rw [← h_eq]; exact h_summ.hasSum
        ext y
        change (ContinuousLinearMap.apply ℝ ℝ y) (∑' i, setFunc (f i) (hf i)) = _
        rw [(ContinuousLinearMap.apply ℝ ℝ y).map_tsum h_summ]
        dsimp only [ContinuousLinearMap.apply_apply, setFunc, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        let t : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
        have ht_meas : ∀ N, MeasurableSet (t N) := fun N ↦
          MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦ hf i
        have ht_sum : ∀ N,
            (∑ i ∈ Finset.range N, indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) y) =
              indicatorConstLp 1 (ht_meas N) (measure_ne_top μ (t N)) y := fun N ↦ by
          induction N with
          | zero =>
            have ht0 : t 0 = ∅ := by simp [t]
            rw [Finset.sum_range_zero]; simp only [ht0, indicatorConstLp_empty]
          | succ N ih =>
            have ht_succ : t (N + 1) = t N ∪ f N := by
              ext ω; simp only [t, mem_iUnion, Finset.mem_range, mem_union]
              exact ⟨fun ⟨i, hi, hω⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hi).elim
                (fun hlt ↦ Or.inl ⟨i, hlt, hω⟩) (fun heq ↦ Or.inr (heq ▸ hω)),
                fun h ↦ h.elim (fun ⟨i, hi, hω⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hω⟩)
                  (fun hω ↦ ⟨N, Nat.lt_succ_self N, hω⟩)⟩
            have hdisj_N : Disjoint (t N) (f N) := by
              simp only [t, disjoint_iUnion₂_left, Finset.mem_range]
              exact fun _ hi ↦ hdisj (ne_of_lt hi)
            have hcongr : indicatorConstLp 1 (ht_meas (N + 1)) (measure_ne_top μ (t (N + 1))) y =
                indicatorConstLp 1 ((ht_meas N).union (hf N))
                  (measure_ne_top μ (t N ∪ f N)) y := by simp only [ht_succ]
            rw [Finset.sum_range_succ, ih, hcongr,
              indicatorConstLp_disjoint_union (ht_meas N) (hf N)
                (measure_ne_top μ _) (measure_ne_top μ _) hdisj_N y]
        have ht_iUnion : ⋃ N, t N = ⋃ i, f i := by
          ext ω; simp only [t, mem_iUnion, Finset.mem_range]
          exact ⟨fun ⟨_, i, _, hω⟩ ↦ ⟨i, hω⟩, fun ⟨i, hω⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hω⟩⟩
        have hsymm_tendsto : Tendsto (fun N ↦ μ (symmDiff (t N) (⋃ i, f i))) atTop (𝓝 0) := by
          have hsub : ∀ N, t N ⊆ ⋃ i, f i := fun N ↦ ht_iUnion ▸ subset_iUnion t N
          have heq_diff : ∀ N, μ (symmDiff (t N) (⋃ i, f i)) = μ (⋃ i, f i) - μ (t N) := fun N ↦ by
            rw [symmDiff_of_le (hsub N), measure_sdiff (hsub N) (ht_meas N).nullMeasurableSet
              (measure_ne_top μ (t N))]
          simp_rw [heq_diff, ← tsub_self (μ (⋃ i, f i))]
          exact ENNReal.Tendsto.sub tendsto_const_nhds
            (ht_iUnion ▸ tendsto_measure_iUnion_atTop fun _ _ hN ↦
              biUnion_subset_biUnion_left (Finset.range_mono hN)) (.inl (measure_ne_top μ _))
        have h_lim_lp : Tendsto
            (fun N ↦ ∑ i ∈ Finset.range N, indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) y)
            atTop (𝓝 (indicatorConstLp 1 h_u (measure_ne_top μ (⋃ i, f i)) y)) := by
          simp_rw [ht_sum]
          exact tendsto_indicatorConstLp_set (ht := ht_meas)
            (hμt := fun N ↦ measure_ne_top μ (t N)) (hs := h_u)
            (hμs := measure_ne_top μ _) (c := y) ENNReal.one_ne_top hsymm_tendsto
        have h_cont_lim : Tendsto
            (fun N ↦ ∑ i ∈ Finset.range N, Φ (indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) y))
            atTop (𝓝 (Φ (indicatorConstLp 1 h_u (measure_ne_top μ (⋃ i, f i)) y))) := by
          simpa only [Function.comp_def, map_sum] using (Φ.continuous.tendsto _).comp h_lim_lp
        exact (((ContinuousLinearMap.apply ℝ ℝ y).summable h_summ).hasSum_iff_tendsto_nat.mpr
          h_cont_lim).tsum_eq }
  obtain ⟨g, hg_meas, hg_bound, hg_int⟩ := exists_stronglyMeasurable_radonNikodym_of_le hYStar
    (norm_nonneg Φ) ν fun S hS ↦ by
      simp only [ν, VectorMeasure.coe_mk, hS, ↓reduceDIte]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Φ) ENNReal.toReal_nonneg) _
  let G : Lp (StrongDual ℝ Y) ⊤ μ :=
    (memLp_top_of_bound hg_meas.aestronglyMeasurable ‖Φ‖ (Eventually.of_forall hg_bound)).toLp g
  refine ⟨G, fun f ↦ ?_⟩
  let Ψ : StrongDual ℝ (Lp Y 1 μ) :=
    bochnerDualPairing (ContinuousLinearMap.id ℝ (StrongDual ℝ Y)) G
  suffices h_eq_clm : Φ = Ψ by
    have h1 := congrArg (fun L ↦ L f) h_eq_clm
    simpa [Ψ, bochnerDualPairing_apply] using h1
  ext f
  refine Lp.induction ENNReal.one_ne_top
    (fun h : Lp Y 1 μ ↦ Φ h = Ψ h) ?_ ?_ (isClosed_eq Φ.continuous Ψ.continuous) f
  · intro y S hS hμS
    rw [simpleFunc.coe_indicatorConst]
    have h_ind_ae := indicatorConstLp_coeFn (p := 1) (hs := hS) (hμs := hμS.ne) (c := y)
    have hG_ae : (G : Ω → StrongDual ℝ Y) =ᵐ[μ] g := MemLp.coeFn_toLp _
    have hg_int_S : IntegrableOn g S μ :=
      (integrableOn_const (hs := measure_ne_top μ S) (hC := ENNReal.coe_ne_top)).mono'
        hg_meas.aestronglyMeasurable.restrict (Eventually.of_forall hg_bound)
    have h_rhs : Ψ (indicatorConstLp 1 hS hμS.ne y) = (∫ ω in S, g ω ∂μ) y := by
      change ∫ ω, G ω ((indicatorConstLp 1 hS hμS.ne y : Ω → Y) ω) ∂μ = _
      have h_ae : (fun ω ↦ G ω ((indicatorConstLp 1 hS hμS.ne y : Ω → Y) ω)) =ᵐ[μ]
          S.indicator fun ω ↦ g ω y := by
        filter_upwards [hG_ae, h_ind_ae] with ω hGω hindω
        rw [hGω, hindω]; by_cases hω : ω ∈ S <;> simp [hω]
      rw [integral_congr_ae h_ae, integral_indicator hS,
        ContinuousLinearMap.integral_apply hg_int_S y]
    rw [h_rhs, hg_int S hS]; simp [ν, setFunc, hS]
  · intro f₁ f₂ _ _ _ h₁ h₂; rw [map_add, map_add, h₁, h₂]

end Lp

end MeasureTheory

end
