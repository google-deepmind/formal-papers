/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.SmoothDiffOp
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Compactness.SigmaCompact
public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic

import PaperLib.Analysis.FunctionSpace.ContDiffSpace.ArzelaAscoli
import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Completeness
import PaperLib.Analysis.LocallyConvex.Completion
import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Weak Hypoellipticity and Sequential Compactness of Smooth Solutions

This module formalizes Christian Bär's interior $C^k$-by-$L^1$ estimate and sequential compactness
theorem for smooth solutions of weakly hypoelliptic operators (Bär 2013, Lemma 2 and Theorem 4),
together with base-case weak hypoellipticity proofs for the identity and one-dimensional derivative
operators, all proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.IsWeaklyHypoelliptic.exists_c_k_bound_of_isCompact`,
  `MeasureTheory.IsWeaklyHypoelliptic.exists_subseq_tendsto_contDiff`: Bär's interior
  $C^k$-by-$L^1$ bound and sequential compactness in $C^\infty(\Omega, E)$.
- `MeasureTheory.isWeaklyHypoelliptic_id`, `MeasureTheory.isWeaklyHypoelliptic_deriv1D`:
  base-case weakly hypoelliptic operators.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter LineDeriv Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions InnerProductSpace NNReal Pointwise Uniformity

namespace MeasureTheory

open PaperLib (ContDiffCompactMap)
open scoped PaperLib.ContDiffCompactMap

private lemma contDiffOn_of_infty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : EuclideanSpace ℝ (Fin n) → E}
    (hu : ContDiffOn ℝ ∞ u Ω) (k : ℕ) : ContDiffOn ℝ k u Ω :=
  hu.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

private lemma integrableOn_inner_testFunc {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin n) → G} (hg : ContinuousOn g Ω) (ψ : 𝓓(Ω, G)) :
    IntegrableOn (fun x ↦ ⟪g x, ψ x⟫_ℝ) Ω volume := by
  rw [← Set.union_sdiff_cancel ψ.tsupport_subset]
  exact (((hg.mono ψ.tsupport_subset).inner ψ.continuous.continuousOn).integrableOn_compact
    ψ.hasCompactSupport.isCompact).union ((integrableOn_zero (μ := volume)
      (s := Ω \ tsupport ψ)).congr_fun (fun _ hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx.2])
      (Ω.isOpen.measurableSet.diff (isClosed_tsupport _).measurableSet))

private structure OpenCoverBall (n : ℕ) where
  center : EuclideanSpace ℝ (Fin n)
  radius : ℝ
  pos : 0 < radius

private noncomputable def OpenCoverBall.closedBall {n : ℕ} (b : OpenCoverBall n) :
    Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall b.center b.radius

private lemma OpenCoverBall.isCompact {n : ℕ} (b : OpenCoverBall n) :
    IsCompact b.closedBall := isCompact_closedBall _ _

private lemma OpenCoverBall.convex {n : ℕ} (b : OpenCoverBall n) :
    Convex ℝ b.closedBall := convex_closedBall _ _

private lemma OpenCoverBall.ball_subset {n : ℕ} (b : OpenCoverBall n) :
    Metric.ball b.center b.radius ⊆ b.closedBall := Metric.ball_subset_closedBall

private lemma OpenCoverBall.center_mem_interior {n : ℕ} (b : OpenCoverBall n) :
    b.center ∈ interior b.closedBall :=
  Metric.ball_subset_interior_closedBall (Metric.mem_ball_self b.pos)

private lemma OpenCoverBall.uniqueDiffOn {n : ℕ} (b : OpenCoverBall n) :
    UniqueDiffOn ℝ b.closedBall := uniqueDiffOn_convex b.convex ⟨b.center, b.center_mem_interior⟩

private noncomputable instance instCompactSpaceOpenCoverBall {n : ℕ} (b : OpenCoverBall n) :
    CompactSpace b.closedBall := isCompact_iff_compactSpace.mp b.isCompact

private instance instFactConvexOpenCoverBall {n : ℕ} (b : OpenCoverBall n) :
    Fact (Convex ℝ b.closedBall) := ⟨b.convex⟩

private instance instFactNonemptyInteriorOpenCoverBall {n : ℕ} (b : OpenCoverBall n) :
    Fact (interior b.closedBall).Nonempty := ⟨⟨b.center, b.center_mem_interior⟩⟩

private lemma exists_countable_ball_cover {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    ∃ b : ℕ → OpenCoverBall n, (∀ i, (b i).closedBall ⊆ Ω) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, Metric.ball (b i).center (b i).radius := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  let S : Set (EuclideanSpace ℝ (Fin n) × ℚ) :=
    { p | p.1 ∈ D ∧ 0 < p.2 ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ Ω }
  have hcov : ∀ x ∈ Ω, ∃ p ∈ S, x ∈ Metric.ball p.1 (p.2 : ℝ) := fun x hx ↦ by
    obtain ⟨δ, hδ, hδΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn (div_pos hδ (by norm_num : (0 : ℝ) < 3))
    obtain ⟨d, hdx, hdD⟩ := hDd.inter_open_nonempty (Metric.ball x (q : ℝ)) Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self hq0⟩
    refine ⟨(d, q), ⟨hdD, Rat.cast_pos.mp hq0, fun y hy ↦ hδΩ ?_⟩, ?_⟩
    · rw [Metric.mem_ball] at hdx ⊢; rw [Metric.mem_closedBall] at hy
      linarith [dist_triangle y d x]
    · rw [Metric.mem_ball] at hdx ⊢; rw [dist_comm]; exact hdx
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨p₀, hp₀, _⟩ := hcov x₀ hx₀
  have : Nonempty S := ⟨⟨p₀, hp₀⟩⟩
  have : Countable S := ((hDc.prod Set.countable_univ).mono
    fun _ (hp : _ ∈ S) ↦ Set.mk_mem_prod hp.1 (Set.mem_univ _)).to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  refine ⟨fun i ↦ ⟨(f i).val.1, ((f i).val.2 : ℝ), Rat.cast_pos.mpr (f i).property.2.1⟩,
    fun i ↦ (f i).property.2.2, fun x hx ↦ ?_⟩
  obtain ⟨p, hpS, hxp⟩ := hcov x hx; obtain ⟨i, hi⟩ := hf ⟨p, hpS⟩
  exact Set.mem_iUnion.mpr ⟨i, by simpa [hi] using hxp⟩

private lemma tendsto_eval_of_tendsto {n k : ℕ} {α : Type*} {U : Set (EuclideanSpace ℝ (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace U]
    [Fact (k = 0 ∨ UniqueDiffOn ℝ U)] {ℱ : Filter α} {f : α → ContDiffCompactMap k U E}
    {L : ContDiffCompactMap k U E} (hf : Tendsto f ℱ (𝓝 L)) (x : U) :
    Tendsto (fun a ↦ f a x) ℱ (𝓝 (L x)) :=
  (ContDiffCompactMap.continuous_eval.comp
    (continuous_id.prodMk (continuous_const (y := x)))).continuousAt.tendsto.comp hf

private lemma exists_contDiffOn_of_ball_compat {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℕ → OpenCoverBall n} (hb_sub : ∀ i, (b i).closedBall ⊆ Ω)
    (hb_cov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ i, Metric.ball (b i).center (b i).radius)
    (g : ∀ i k : ℕ, ContDiffCompactMap k (b i).closedBall E)
    (hcompat : ∀ i k j l (x : EuclideanSpace ℝ (Fin n))
      (hi : x ∈ (b i).closedBall) (hj : x ∈ (b j).closedBall), g i k ⟨x, hi⟩ = g j l ⟨x, hj⟩) :
    ∃ v : EuclideanSpace ℝ (Fin n) → E, ContDiffOn ℝ ∞ v Ω ∧ (∀ x ∉ Ω, v x = 0) ∧
      ∀ i k (x : (b i).closedBall), v x.val = g i k x := by
  classical
  let idx {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) := (Set.mem_iUnion.mp (hb_cov hx)).choose
  let v : EuclideanSpace ℝ (Fin n) → E := fun x ↦ if hx : x ∈ Ω then g (idx hx) 0
    ⟨x, (b (idx hx)).ball_subset (Set.mem_iUnion.mp (hb_cov hx)).choose_spec⟩ else 0
  have hv_eq : ∀ i k (x : (b i).closedBall), v x.val = g i k x := fun i k ⟨x, hx⟩ ↦ by
    have hxΩ : x ∈ Ω := hb_sub i hx; dsimp only [v]; rw [dite_eq_left hxΩ]
    exact hcompat _ 0 i k x _ hx
  refine ⟨v, ?_, fun x hx ↦ by simp [v, hx], hv_eq⟩
  rw [contDiffOn_infty]; intro k; refine contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb_cov hx)
  refine ⟨Metric.ball (b i).center (b i).radius, Metric.isOpen_ball, hi,
    ((g i k).contDiffOn.mono (Set.inter_subset_right.trans
      (b i).ball_subset)).congr fun y hy ↦ ?_⟩
  have hyB := (b i).ball_subset hy.2
  exact (hv_eq i k ⟨y, hyB⟩).trans
    (Subtype.val_injective.extend_apply (g i k : (b i).closedBall → E) 0 ⟨y, hyB⟩).symm

section FrechetFunctionSpaces

private structure SmoothFunOn {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : EuclideanSpace ℝ (Fin n) → E
  contDiff' : ContDiffOn ℝ ∞ toFun Ω
  zero_out' : ∀ x ∉ Ω, toFun x = 0

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma SmoothFunOn.ext {f g : SmoothFunOn Ω E} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private noncomputable instance instAddCommGroupSmoothFunOn : AddCommGroup (SmoothFunOn Ω E) where
  zero := ⟨0, contDiffOn_const, fun _ _ ↦ rfl⟩
  add f g := ⟨f.toFun + g.toFun, f.contDiff'.add g.contDiff',
    fun x hx ↦ by simp [f.zero_out' x hx, g.zero_out' x hx]⟩
  neg f := ⟨-f.toFun, f.contDiff'.neg, fun x hx ↦ by simp [f.zero_out' x hx]⟩
  sub f g := ⟨f.toFun - g.toFun, f.contDiff'.sub g.contDiff',
    fun x hx ↦ by simp [f.zero_out' x hx, g.zero_out' x hx]⟩
  nsmul k f := ⟨k • f.toFun, (contDiffOn_const (c := (k : ℝ))).smul f.contDiff' |>.congr
    fun _ _ ↦ (Nat.cast_smul_eq_nsmul ℝ k _).symm, fun x hx ↦ by simp [f.zero_out' x hx]⟩
  zsmul k f := ⟨k • f.toFun, (contDiffOn_const (c := (k : ℝ))).smul f.contDiff' |>.congr
    fun _ _ ↦ (Int.cast_smul_eq_zsmul ℝ k _).symm, fun x hx ↦ by simp [f.zero_out' x hx]⟩
  add_assoc _ _ _ := SmoothFunOn.ext (add_assoc _ _ _)
  zero_add _ := SmoothFunOn.ext (zero_add _); add_zero _ := SmoothFunOn.ext (add_zero _)
  sub_eq_add_neg _ _ := SmoothFunOn.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SmoothFunOn.ext (zero_nsmul _); zsmul_zero' _ := SmoothFunOn.ext (zero_zsmul _)
  nsmul_succ _ _ := SmoothFunOn.ext (succ_nsmul _ _)
  zsmul_succ' n f := SmoothFunOn.ext (SubNegMonoid.zsmul_succ' n f.toFun)
  zsmul_neg' n f := SmoothFunOn.ext (SubNegMonoid.zsmul_neg' n f.toFun)
  neg_add_cancel _ := SmoothFunOn.ext (neg_add_cancel _)
  add_comm _ _ := SmoothFunOn.ext (add_comm _ _)

private noncomputable instance instModuleSmoothFunOn : Module ℝ (SmoothFunOn Ω E) where
  smul c f := ⟨c • f.toFun, contDiffOn_const.smul f.contDiff',
    fun x hx ↦ by simp [f.zero_out' x hx]⟩
  one_smul _ := SmoothFunOn.ext (one_smul ℝ _); smul_zero _ := SmoothFunOn.ext (smul_zero _)
  mul_smul _ _ _ := SmoothFunOn.ext (mul_smul _ _ _)
  zero_smul _ := SmoothFunOn.ext (zero_smul ℝ _)
  smul_add _ _ _ := SmoothFunOn.ext (smul_add _ _ _)
  add_smul _ _ _ := SmoothFunOn.ext (add_smul _ _ _)

private noncomputable def exhaustionSet (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  have := Ω.isOpen.locallyCompactSpace; Subtype.val '' ((CompactExhaustion.choice Ω) m)

private lemma isCompact_exhaustionSet (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    IsCompact (exhaustionSet Ω m) :=
  have := Ω.isOpen.locallyCompactSpace
  ((CompactExhaustion.choice Ω).isCompact m).image continuous_subtypeVal

private lemma exhaustionSet_subset (Ω : Opens (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    exhaustionSet Ω m ⊆ Ω := have := Ω.isOpen.locallyCompactSpace; Subtype.coe_image_subset _ _

private lemma exhaustionSet_mono (Ω : Opens (EuclideanSpace ℝ (Fin n))) {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) : exhaustionSet Ω m₁ ⊆ exhaustionSet Ω m₂ :=
  have := Ω.isOpen.locallyCompactSpace; image_mono ((CompactExhaustion.choice Ω).subset h)

private lemma exists_exhaustionSet_superset (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ m : ℕ, C ⊆ exhaustionSet Ω m := by
  have := Ω.isOpen.locallyCompactSpace
  obtain ⟨m, hm⟩ := (CompactExhaustion.choice Ω).exists_superset_of_isCompact
    (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hC (by simpa using hCΩ))
  exact ⟨m, fun x hx ↦ ⟨⟨x, hCΩ hx⟩, hm hx, rfl⟩⟩

private lemma bddAbove_image_norm_iteratedFDeriv (f : SmoothFunOn Ω E) (m k : ℕ) :
    BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ k f.toFun x‖) '' exhaustionSet Ω m) :=
  ((isCompact_exhaustionSet Ω m).image_of_continuousOn
    (((ContinuousOn.continuousOn_iteratedFDeriv (contDiffOn_of_infty f.contDiff' k)
      Ω.isOpen le_rfl).mono (exhaustionSet_subset Ω m)).norm)).bddAbove

end

private noncomputable def smoothSeminorm {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℕ × ℕ) :
    Seminorm ℝ (SmoothFunOn Ω E) :=
  Seminorm.of (fun f ↦ sSup ((fun x ↦ ‖iteratedFDeriv ℝ i.2 f.toFun x‖) '' exhaustionSet Ω i.1))
    (fun f g ↦ by
      refine Real.sSup_le ?_ (add_nonneg
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _))
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)))
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      have hcat (h : SmoothFunOn Ω E) := (contDiffOn_of_infty h.contDiff' i.2).contDiffAt
        (Ω.isOpen.mem_nhds (exhaustionSet_subset Ω i.1 hx))
      change ‖iteratedFDeriv ℝ i.2 (f.toFun + g.toFun) x‖ ≤ _
      rw [iteratedFDeriv_add_apply (hcat f) (hcat g)]
      exact (norm_add_le _ _).trans (add_le_add
        (le_csSup (bddAbove_image_norm_iteratedFDeriv f i.1 i.2) (mem_image_of_mem _ hx))
        (le_csSup (bddAbove_image_norm_iteratedFDeriv g i.1 i.2) (mem_image_of_mem _ hx))))
    (fun c f ↦ by
      have himg : (fun x ↦ ‖iteratedFDeriv ℝ i.2 (c • f).toFun x‖) '' exhaustionSet Ω i.1 =
          ‖c‖ • ((fun x ↦ ‖iteratedFDeriv ℝ i.2 f.toFun x‖) '' exhaustionSet Ω i.1) := by
        rw [← Set.image_smul, Set.image_image]; refine Set.image_congr fun x hx ↦ ?_
        change ‖iteratedFDeriv ℝ i.2 (c • f.toFun) x‖ = _
        rw [iteratedFDeriv_const_smul_apply ((contDiffOn_of_infty f.contDiff' i.2).contDiffAt
          (Ω.isOpen.mem_nhds (exhaustionSet_subset Ω i.1 hx))), norm_smul, smul_eq_mul]
      rw [himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul])

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_iteratedFDeriv_le_smoothSeminorm (f : SmoothFunOn Ω E) {m k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ exhaustionSet Ω m) :
    ‖iteratedFDeriv ℝ k f.toFun x‖ ≤ smoothSeminorm Ω E (m, k) f :=
  le_csSup (bddAbove_image_norm_iteratedFDeriv f m k) (mem_image_of_mem _ hx)

private noncomputable instance instUniformSpaceSmoothFunOn : UniformSpace (SmoothFunOn Ω E) :=
  ⨅ i : ℕ × ℕ, (smoothSeminorm Ω E i).toSeminormedAddCommGroup.toUniformSpace

private lemma isUniformAddGroup_smoothFunOn : IsUniformAddGroup (SmoothFunOn Ω E) :=
  isUniformAddGroup_iInf fun i ↦
    (smoothSeminorm Ω E i).toSeminormedAddCommGroup.to_isUniformAddGroup

private lemma withSeminorms_smoothFunOn : WithSeminorms (smoothSeminorm Ω E) :=
  have := isUniformAddGroup_smoothFunOn (Ω := Ω) (E := E)
  (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf (smoothSeminorm Ω E)).mpr rfl

private lemma t2Space_smoothFunOn : T2Space (SmoothFunOn Ω E) := by
  have := isUniformAddGroup_smoothFunOn (Ω := Ω) (E := E); have := Ω.isOpen.locallyCompactSpace
  have : T1Space (SmoothFunOn Ω E) :=
    (withSeminorms_smoothFunOn (Ω := Ω) (E := E)).separating_iff_T1.mp fun f hf ↦ by
      by_contra! h0; refine hf (SmoothFunOn.ext (funext fun x ↦ ?_))
      by_cases hx : x ∈ Ω
      · have hle := norm_iteratedFDeriv_le_smoothSeminorm f (k := 0)
          ⟨⟨x, hx⟩, (CompactExhaustion.choice Ω).mem_find _, rfl⟩
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map,
          h0 _] at hle
        exact norm_le_zero_iff.mp hle
      · exact f.zero_out' x hx
  exact inferInstance

private noncomputable def restrictBall (b : OpenCoverBall n) (hB : b.closedBall ⊆ Ω) (k : ℕ) :
    SmoothFunOn Ω E →ₗ[ℝ] ContDiffCompactMap k b.closedBall E where
  toFun f := ContDiffCompactMap.mkOfContDiffOn k b.closedBall
    ((contDiffOn_of_infty f.contDiff' k).mono hB)
  map_add' _ _ := by ext ⟨x, hx⟩; rfl
  map_smul' _ _ := by ext ⟨x, hx⟩; rfl

private lemma restrictBall_derivWithin {b : OpenCoverBall n} (hB : b.closedBall ⊆ Ω)
    (k j : ℕ) (f : SmoothFunOn Ω E) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ b.closedBall) :
    (restrictBall b hB k f).derivWithin j ⟨x, hx⟩ = iteratedFDeriv ℝ j f.toFun x := by
  change (ContDiffCompactMap.mkOfContDiffOn k b.closedBall
    ((contDiffOn_of_infty f.contDiff' k).mono hB)).derivWithin j ⟨x, hx⟩ = _
  rw [ContDiffCompactMap.derivWithin_mkOfContDiffOn]
  exact iteratedFDerivWithin_eq_iteratedFDeriv b.uniqueDiffOn
    ((contDiffOn_of_infty f.contDiff' j).contDiffAt (Ω.isOpen.mem_nhds (hB hx))) hx

private lemma exists_tendsto_restrictBall_of_cauchy [CompleteSpace E]
    {ℱ : Filter (SmoothFunOn Ω E)} (hℱ : Cauchy ℱ) (b : OpenCoverBall n) (hB : b.closedBall ⊆ Ω)
    (k : ℕ) :
    ∃ L : ContDiffCompactMap k b.closedBall E, Tendsto (restrictBall b hB k) ℱ (𝓝 L) := by
  have := isUniformAddGroup_smoothFunOn (Ω := Ω) (E := E)
  obtain ⟨m, hBm⟩ := exists_exhaustionSet_superset Ω b.isCompact hB
  let s : Finset (ℕ × ℕ) := (Finset.range (k + 1)).image (m, ·)
  have hcont : Continuous (restrictBall b hB k) :=
    (withSeminorms_smoothFunOn (Ω := Ω) (E := E)).continuous_normedSpace_rng
      (ContDiffCompactMap k b.closedBall E) (restrictBall b hB k) ⟨s, k + 1, fun f ↦ by
        refine (ContDiffCompactMap.norm_le_sum_bound _
          (fun j _ ↦ apply_nonneg (smoothSeminorm Ω E (m, j)) f) ?_).trans ?_
        · rintro j _ ⟨x, hx⟩
          rw [restrictBall_derivWithin]; exact norm_iteratedFDeriv_le_smoothSeminorm f (hBm hx)
        · have hsum : ∑ j ∈ Finset.range (k + 1), smoothSeminorm Ω E (m, j) f ≤
              ∑ _j ∈ Finset.range (k + 1), (s.sup (smoothSeminorm Ω E)) f :=
            Finset.sum_le_sum fun j hj ↦
              (Finset.le_sup (f := smoothSeminorm Ω E) (Finset.mem_image_of_mem _ hj)) f
          simpa [s, smul_apply, NNReal.smul_def, smul_eq_mul, Finset.sum_const, nsmul_eq_mul]
            using hsum⟩
  exact CompleteSpace.complete (hℱ.map (uniformContinuous_of_continuousAt_zero
    (restrictBall b hB k).toAddMonoidHom hcont.continuousAt))

private lemma completeSpace_smoothFunOn [CompleteSpace E] : CompleteSpace (SmoothFunOn Ω E) := by
  refine CompleteSpace.mk fun {ℱ} hℱ ↦ ?_; have : NeBot ℱ := hℱ.1
  rcases (Ω : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, fun U hU ↦ ?_⟩; have h0 : (0 : SmoothFunOn Ω E) ∈ U := mem_of_mem_nhds hU
    filter_upwards with f; rwa [show f = 0 from SmoothFunOn.ext (funext fun x ↦ f.zero_out' x
      fun hx ↦ (Set.ext_iff.mp hemp x).mp hx)]
  obtain ⟨b, hb_sub, hb_cov⟩ := exists_countable_ball_cover Ω hne
  classical
  choose L hL using fun i k ↦ exists_tendsto_restrictBall_of_cauchy hℱ (b i) (hb_sub i) k
  obtain ⟨gFun, hg_smooth, hg_out, hg_eq⟩ := exists_contDiffOn_of_ball_compat hb_sub hb_cov L
    fun i k j l x hi hj ↦ tendsto_nhds_unique (tendsto_eval_of_tendsto (hL i k) ⟨x, hi⟩)
      (tendsto_eval_of_tendsto (hL j l) ⟨x, hj⟩)
  let g : SmoothFunOn Ω E := ⟨gFun, hg_smooth, hg_out⟩
  have := isUniformAddGroup_smoothFunOn (Ω := Ω) (E := E)
  refine ⟨g, ((withSeminorms_smoothFunOn (Ω := Ω) (E := E)).tendsto_nhds id g).mpr ?_⟩
  rintro ⟨m, k⟩ ε hε
  obtain ⟨t, ht_cov⟩ := (isCompact_exhaustionSet Ω m).elim_finite_subcover
    (fun i ↦ Metric.ball (b i).center (b i).radius) (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ hb_cov (exhaustionSet_subset Ω m hx)
  have hg_ball (i : ℕ) : restrictBall (b i) (hb_sub i) k g = L i k := by
    ext ⟨z, hz⟩; exact hg_eq i k ⟨z, hz⟩
  refine (t.eventually_all.mpr fun i _ ↦
      (hL i k) (Metric.ball_mem_nhds (L i k) (half_pos hε))).mono fun f hf ↦ ?_
  change smoothSeminorm Ω E (m, k) (f - g) < ε
  refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
  rintro _ ⟨y, hyK, rfl⟩; obtain ⟨i, hit, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov hyK)
  have hyB := (b i).ball_subset hyb; change ‖iteratedFDeriv ℝ k (f - g).toFun y‖ ≤ _
  rw [← restrictBall_derivWithin (hb_sub i) k k (f - g) hyB]
  refine le_trans (ContDiffCompactMap.norm_derivWithin_le _ le_rfl ⟨y, hyB⟩) ?_
  rw [map_sub, hg_ball i, ← dist_eq_norm]; exact (hf i hit).le

end
end FrechetFunctionSpaces

/-! ### Bär's interior $C^k$-by-$L^1$ estimate -/

section BarLemma2

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def SmoothFunOn.ofIndicator {v : EuclideanSpace ℝ (Fin n) → E}
    (hv : ContDiffOn ℝ ∞ v Ω) : SmoothFunOn Ω E :=
  ⟨Set.indicator Ω v, hv.congr fun _ hx ↦ Set.indicator_of_mem hx _,
    fun _ hx ↦ Set.indicator_of_notMem hx _⟩

private noncomputable instance instIsFrechetSpaceSmoothFunOn [CompleteSpace E] :
    IsFrechetSpace ℝ (SmoothFunOn Ω E) :=
  have := isUniformAddGroup_smoothFunOn (Ω := Ω) (E := E)
  have := t2Space_smoothFunOn (Ω := Ω) (E := E)
  have := completeSpace_smoothFunOn (Ω := Ω) (E := E)
  IsFrechetSpace.of_withSeminorms (withSeminorms_smoothFunOn (Ω := Ω) (E := E))

end

private abbrev L1LocProd {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*)
    [NormedAddCommGroup E] := ∀ m : ℕ, Lp E 1 (volume.restrict (exhaustionSet Ω m))

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable instance instIsFrechetSpaceL1LocProd [CompleteSpace E] :
    IsFrechetSpace ℝ (L1LocProd Ω E) :=
  have : ∀ m, IsFrechetSpace ℝ (Lp E 1 (volume.restrict (exhaustionSet Ω m))) :=
    fun _ ↦ IsFrechetSpace.of_normed
  IsFrechetSpace.pi

private lemma smoothFunOn_memLp_exhaustionSet (f : SmoothFunOn Ω E) (m : ℕ) :
    MemLp f.toFun 1 (volume.restrict (exhaustionSet Ω m)) :=
  memLp_one_iff_integrable.mpr ((f.contDiff'.continuousOn.mono
    (exhaustionSet_subset Ω m)).integrableOn_compact (isCompact_exhaustionSet Ω m))

private noncomputable def toL1LocProd : SmoothFunOn Ω E →ₗ[ℝ] L1LocProd Ω E where
  toFun f m := (smoothFunOn_memLp_exhaustionSet f m).toLp f.toFun
  map_add' f g := funext fun m ↦
    (smoothFunOn_memLp_exhaustionSet f m).toLp_add (smoothFunOn_memLp_exhaustionSet g m)
  map_smul' c f := funext fun m ↦ (smoothFunOn_memLp_exhaustionSet f m).toLp_const_smul c

private lemma toL1LocProd_coeFn (f : SmoothFunOn Ω E) (m : ℕ) :
    (toL1LocProd f m : EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict (exhaustionSet Ω m)]
      f.toFun := MemLp.coeFn_toLp (smoothFunOn_memLp_exhaustionSet f m)

private lemma norm_toL1LocProd_apply (f : SmoothFunOn Ω E) (m : ℕ) :
    ‖toL1LocProd f m‖ = ∫ x in exhaustionSet Ω m, ‖f.toFun x‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (by filter_upwards [toL1LocProd_coeFn f m] with x hx; rw [hx])

private lemma continuous_toL1LocProd :
    Continuous (toL1LocProd : SmoothFunOn Ω E → L1LocProd Ω E) := by
  refine continuous_pi fun m ↦
    (withSeminorms_smoothFunOn (Ω := Ω) (E := E)).continuous_normedSpace_rng
      (Lp E 1 (volume.restrict (exhaustionSet Ω m))) ((LinearMap.proj m).comp toL1LocProd)
      ⟨{(m, 0)}, Real.toNNReal (volume.real (exhaustionSet Ω m)), fun f ↦ ?_⟩
  rw [Seminorm.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, coe_normSeminorm,
    smul_apply, Finset.sup_singleton, NNReal.smul_def,
    Real.coe_toNNReal _ MeasureTheory.measureReal_nonneg, smul_eq_mul, norm_toL1LocProd_apply,
    ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on
    (memLp_one_iff_integrable.mp (smoothFunOn_memLp_exhaustionSet f m)).norm
    (integrableOn_const (isCompact_exhaustionSet Ω m).measure_lt_top.ne)
    (isCompact_exhaustionSet Ω m).isClosed.measurableSet fun x hx ↦ ?_
  have h0 := norm_iteratedFDeriv_le_smoothSeminorm f (k := 0) hx
  rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map] at h0

private noncomputable def lpRestrict {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Lp E 1 (volume.restrict (exhaustionSet Ω m₂)) →L[ℝ]
      Lp E 1 (volume.restrict (exhaustionSet Ω m₁)) :=
  let hμ := Measure.restrict_mono (μ := volume) (exhaustionSet_mono Ω hm) le_rfl
  let mem (w : Lp E 1 (volume.restrict (exhaustionSet Ω m₂))) := (Lp.memLp w).mono_measure hμ
  LinearMap.mkContinuous
    { toFun := fun w ↦ (mem w).toLp w
      map_add' := fun w₁ w₂ ↦ ((MemLp.toLp_eq_toLp_iff (mem (w₁ + w₂))
        ((mem w₁).add (mem w₂))).mpr (ae_restrict_of_ae_restrict_of_subset
          (exhaustionSet_mono Ω hm) (Lp.coeFn_add w₁ w₂))).trans ((mem w₁).toLp_add (mem w₂))
      map_smul' := fun c w ↦ ((MemLp.toLp_eq_toLp_iff (mem (c • w))
        ((mem w).const_smul c)).mpr (ae_restrict_of_ae_restrict_of_subset
          (exhaustionSet_mono Ω hm) (Lp.coeFn_smul c w))).trans ((mem w).toLp_const_smul c) }
    1 fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hμ)

private lemma lpRestrict_coeFn {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (w : Lp E 1 (volume.restrict (exhaustionSet Ω m₂))) :
    (lpRestrict hm w : EuclideanSpace ℝ (Fin n) → E) =ᵐ[volume.restrict (exhaustionSet Ω m₁)] w :=
  MemLp.coeFn_toLp
    ((Lp.memLp w).mono_measure (Measure.restrict_mono (exhaustionSet_mono Ω hm) le_rfl))

end

private lemma testFunc_norm_bound {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : 𝓓(Ω, G)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖ψ x‖ ≤ M := by
  obtain ⟨C, hC⟩ := (ψ.hasCompactSupport.isCompact.image ψ.continuous.norm).bddAbove
  refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hC (mem_image_of_mem _ hx)).trans ((le_max_left C 0).trans (by linarith))
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; positivity

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma setIntegral_inner_testFunc_eq_of_tsupport_subset
    (g : EuclideanSpace ℝ (Fin n) → E) (ψ : 𝓓(Ω, E))
    {s : Set (EuclideanSpace ℝ (Fin n))} (hsΩ : s ⊆ Ω) (hψ : tsupport ψ ⊆ s) :
    ∫ x in Ω, ⟪g x, ψ x⟫_ℝ = ∫ x in s, ⟪g x, ψ x⟫_ℝ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hsΩ fun _ hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hψ h)), inner_zero_right]

private lemma integrableOn_inner_lp_testFunc {s : Set (EuclideanSpace ℝ (Fin n))}
    (w : Lp E 1 (volume.restrict s)) (ψ : 𝓓(Ω, E)) :
    IntegrableOn (fun x ↦ ⟪w x, ψ x⟫_ℝ) s volume := by
  obtain ⟨M, hM, hbd⟩ := testFunc_norm_bound ψ
  refine ((L1.integrable_coeFn w).norm.mul_const M).mono
    (continuous_inner.comp_aestronglyMeasurable₂ (Lp.aestronglyMeasurable w)
      ψ.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs, abs_of_nonneg hM.le] using
    (abs_real_inner_le_norm (w x) (ψ x)).trans (mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _))

private noncomputable def pairingCLM (m : ℕ) (ψ : 𝓓(Ω, E)) :
    Lp E 1 (volume.restrict (exhaustionSet Ω m)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in exhaustionSet Ω m, ⟪w x, ψ x⟫_ℝ
      map_add' := fun w₁ w₂ ↦ (integral_congr_ae ((Lp.coeFn_add w₁ w₂).mono fun _ hx ↦ by
        simp only [Pi.add_apply] at *; rw [hx, inner_add_left])).trans (integral_add
          (integrableOn_inner_lp_testFunc w₁ ψ) (integrableOn_inner_lp_testFunc w₂ ψ))
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c w).mono fun _ hx ↦ by
          dsimp [Pi.smul_apply] at *; rw [hx, real_inner_smul_left]) }
    (testFunc_norm_bound ψ).choose fun w ↦ by
      rw [Real.norm_eq_abs, L1.norm_eq_integral_norm, ← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono_ae
        (integrableOn_inner_lp_testFunc w ψ).abs ((L1.integrable_coeFn w).norm.const_mul _)
        (ae_of_all _ fun x ↦ ((abs_real_inner_le_norm (w x) (ψ x)).trans
          (mul_le_mul_of_nonneg_left ((testFunc_norm_bound ψ).choose_spec.2 x)
            (norm_nonneg _))).trans_eq (mul_comm _ _)))

end

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private noncomputable def weakSolSubmodule (P : SmoothLinearDiffOp Ω E F) :
    Submodule ℝ (L1LocProd Ω E) where
  carrier := { u | (∀ (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂), lpRestrict hm (u m₂) = u m₁) ∧
    (∀ (m : ℕ) (φ : 𝓓(Ω, F)), tsupport (P.formalAdjoint φ) ⊆ exhaustionSet Ω m →
      pairingCLM m (P.formalAdjoint φ) (u m) = 0) }
  zero_mem' := ⟨fun _ _ _ ↦ map_zero _, fun _ _ _ ↦ map_zero _⟩
  add_mem' {u v} hu hv :=
    ⟨fun m₁ m₂ hm ↦ by dsimp only [Pi.add_apply]; rw [map_add, hu.1 m₁ m₂ hm, hv.1 m₁ m₂ hm],
     fun m φ hφ ↦ by dsimp only [Pi.add_apply]; rw [map_add, hu.2 m φ hφ, hv.2 m φ hφ, add_zero]⟩
  smul_mem' c {u} hu :=
    ⟨fun m₁ m₂ hm ↦ by dsimp only [Pi.smul_apply]; rw [map_smul, hu.1 m₁ m₂ hm],
     fun m φ hφ ↦ by dsimp only [Pi.smul_apply]; rw [map_smul, hu.2 m φ hφ, smul_zero]⟩

private lemma isClosed_weakSolSubmodule (P : SmoothLinearDiffOp Ω E F) :
    IsClosed (weakSolSubmodule P : Set (L1LocProd Ω E)) :=
  have h1 : IsClosed { u : L1LocProd Ω E |
      ∀ (m₁ m₂ : ℕ) (hm : m₁ ≤ m₂), lpRestrict hm (u m₂) = u m₁ } := by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun m₁ ↦ isClosed_iInter fun m₂ ↦
      isClosed_iInter fun hm ↦ isClosed_eq
        ((lpRestrict hm).continuous.comp (continuous_apply m₂)) (continuous_apply m₁)
  have h2 : IsClosed { u : L1LocProd Ω E |
      ∀ (m : ℕ) (φ : 𝓓(Ω, F)), tsupport (P.formalAdjoint φ) ⊆ exhaustionSet Ω m →
        pairingCLM m (P.formalAdjoint φ) (u m) = 0 } := by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun m ↦ isClosed_iInter fun φ ↦
      isClosed_iInter fun _ ↦ isClosed_eq
        ((pairingCLM m (P.formalAdjoint φ)).continuous.comp (continuous_apply m)) continuous_const
  h1.inter h2

private noncomputable def smoothKernelSubmodule (P : SmoothLinearDiffOp Ω E F) :
    Submodule ℝ (SmoothFunOn Ω E) where
  carrier := { f | ∀ x ∈ Ω, P.apply f.toFun x = 0 }
  zero_mem' _ hx := P.apply_zero_on hx
  add_mem' {f g} hf hg x hx :=
    (P.apply_add_on f.contDiff' g.contDiff' hx).trans (by rw [hf x hx, hg x hx, add_zero])
  smul_mem' c {f} hf x hx :=
    (P.apply_smul_on c f.contDiff' hx).trans (by rw [hf x hx, smul_zero])

private lemma smoothKernelSubmodule_eq_preimage (P : SmoothLinearDiffOp Ω E F) :
    (smoothKernelSubmodule P : Set (SmoothFunOn Ω E)) =
      toL1LocProd ⁻¹' (weakSolSubmodule P : Set (L1LocProd Ω E)) := by
  ext f; simp only [SetLike.mem_coe, Set.mem_preimage]
  have heq_ibp (m : ℕ) (φ : 𝓓(Ω, F)) (hφ : tsupport (P.formalAdjoint φ) ⊆ exhaustionSet Ω m) :
      pairingCLM m (P.formalAdjoint φ) (toL1LocProd f m) =
        ∫ x in Ω, ⟪P.apply f.toFun x, φ x⟫_ℝ := by
    change ∫ x in exhaustionSet Ω m, ⟪toL1LocProd f m x, P.formalAdjoint φ x⟫_ℝ = _
    rw [integral_congr_ae (by filter_upwards [toL1LocProd_coeFn f m] with _ hx; rw [hx]),
      ← setIntegral_inner_testFunc_eq_of_tsupport_subset f.toFun (P.formalAdjoint φ)
        (exhaustionSet_subset Ω m) hφ,
      P.integral_inner_apply_eq_integral_inner_formalAdjoint f.contDiff' φ]
  refine ⟨fun hf ↦ ⟨fun m₁ m₂ hm ↦ Lp.ext ?_, fun m φ hφ ↦ ?_⟩, fun ⟨_, hweak⟩ ↦ ?_⟩
  · filter_upwards [lpRestrict_coeFn hm (toL1LocProd f m₂), ae_restrict_of_ae_restrict_of_subset
      (exhaustionSet_mono Ω hm) (toL1LocProd_coeFn f m₂), toL1LocProd_coeFn f m₁]
      with _ h0 h2 h1; rw [h0, h2, h1]
  · rw [heq_ibp m φ hφ]; exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hf x hx]
  · refine eq_zero_on_of_continuousOn_of_forall_integral_inner_eq_zero
      (P.contDiffOn_apply f.contDiff').continuousOn fun φ ↦ ?_
    obtain ⟨m, hm⟩ := exists_exhaustionSet_superset Ω
      (P.formalAdjoint φ).hasCompactSupport.isCompact (P.formalAdjoint φ).tsupport_subset
    rw [← heq_ibp m φ hm]; exact hweak m φ hm

private lemma exists_glue_weakSol_ae_eq {P : SmoothLinearDiffOp Ω E F} (w : weakSolSubmodule P) :
    ∃ u : EuclideanSpace ℝ (Fin n) → E,
      ∀ m : ℕ, u =ᵐ[volume.restrict (exhaustionSet Ω m)] w.val m := by
  classical
  have := Ω.isOpen.locallyCompactSpace
  let u : EuclideanSpace ℝ (Fin n) → E := fun x ↦
    if hx : x ∈ Ω then w.val ((CompactExhaustion.choice Ω).find ⟨x, hx⟩) x else 0
  refine ⟨u, fun m ↦ ?_⟩
  have hle_ae {a b : ℕ} (hab : a ≤
      b) : w.val b =ᵐ[volume.restrict (exhaustionSet Ω a)] w.val a := by
    filter_upwards [lpRestrict_coeFn hab (w.val b)] with x hx; rw [← hx, w.property.1 a b hab]
  have hae : ∀ᵐ x ∂volume, ∀ k : ℕ, (x ∈ exhaustionSet Ω k → w.val (max m k) x = w.val k x) ∧
      (x ∈ exhaustionSet Ω m → w.val (max m k) x = w.val m x) := ae_all_iff.mpr fun k ↦
    ((ae_restrict_iff' (isCompact_exhaustionSet Ω k).isClosed.measurableSet).mp
      (hle_ae (le_max_right m k))).and ((ae_restrict_iff'
        (isCompact_exhaustionSet Ω m).isClosed.measurableSet).mp (hle_ae (le_max_left m k)))
  rw [Filter.EventuallyEq, ae_restrict_iff' (isCompact_exhaustionSet Ω m).isClosed.measurableSet]
  filter_upwards [hae] with x hx hxm; have hxΩ : x ∈ Ω := exhaustionSet_subset Ω m hxm
  dsimp only [u]; rw [dite_eq_left hxΩ]
  exact ((hx _).1 ⟨⟨x, hxΩ⟩, (CompactExhaustion.choice Ω).mem_find _, rfl⟩).symm.trans
    ((hx _).2 hxm)

private noncomputable def toWeakSolSubmodule (P : SmoothLinearDiffOp Ω E F) :
    smoothKernelSubmodule P →ₗ[ℝ] weakSolSubmodule P where
  toFun f := ⟨toL1LocProd f.val, by
    have hf := f.property; rwa [← SetLike.mem_coe, smoothKernelSubmodule_eq_preimage] at hf⟩
  map_add' f g := Subtype.ext (toL1LocProd.map_add f.val g.val)
  map_smul' c f := Subtype.ext (toL1LocProd.map_smul c f.val)

private lemma injective_toWeakSolSubmodule (P : SmoothLinearDiffOp Ω E F) :
    Function.Injective (toWeakSolSubmodule P) := fun f g hfg ↦ by
  have hfg' : toL1LocProd (f.val - g.val) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hfg
  suffices f.val - g.val = 0 from Subtype.ext (sub_eq_zero.mp this)
  refine SmoothFunOn.ext (funext fun x ↦ ?_); by_cases hx : x ∈ Ω
  · refine eq_zero_on_of_continuousOn_of_forall_integral_inner_eq_zero
      (f.val - g.val).contDiff'.continuousOn (fun φ ↦ ?_) x hx
    obtain ⟨m, hm⟩ :=
      exists_exhaustionSet_superset Ω φ.hasCompactSupport.isCompact φ.tsupport_subset
    rw [setIntegral_inner_testFunc_eq_of_tsupport_subset (f.val - g.val).toFun φ
        (exhaustionSet_subset Ω m) hm, integral_congr_ae (by
        filter_upwards [toL1LocProd_coeFn (f.val - g.val) m] with _ hy; rw [← hy]),
      hfg', Pi.zero_apply]
    exact integral_eq_zero_of_ae ((Lp.coeFn_zero E 1 _).mono fun _ hy ↦ by
      dsimp only [Pi.zero_apply]; rw [hy, Pi.zero_apply, inner_zero_left])
  · exact (f.val - g.val).zero_out' x hx

private lemma surjective_toWeakSolSubmodule {P : SmoothLinearDiffOp Ω E F}
    (hP : IsWeaklyHypoelliptic P) : Function.Surjective (toWeakSolSubmodule P) := fun w ↦ by
  obtain ⟨u, hu_m⟩ := exists_glue_weakSol_ae_eq w
  have hu_weak : IsWeakSolution P u := by
    refine ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
    · obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
      obtain ⟨m, hm⟩ := exists_exhaustionSet_superset Ω (isCompact_closedBall x (r / 2))
        fun _ hy ↦ hrΩ (Metric.closedBall_subset_ball (half_lt_self hr) hy)
      exact ⟨Metric.closedBall x (r / 2), nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x
          (half_pos hr)), ((L1.integrable_coeFn (w.val m)).mono_measure
          (Measure.restrict_mono hm le_rfl)).congr
          (ae_restrict_of_ae_restrict_of_subset hm (hu_m m).symm)⟩
    · obtain ⟨m, hm⟩ := exists_exhaustionSet_superset Ω
        (P.formalAdjoint φ).hasCompactSupport.isCompact (P.formalAdjoint φ).tsupport_subset
      rw [setIntegral_inner_testFunc_eq_of_tsupport_subset u (P.formalAdjoint φ)
          (exhaustionSet_subset Ω m) hm,
        integral_congr_ae (by filter_upwards [hu_m m] with _ hx; rw [hx])]
      exact w.property.2 m φ hm
  obtain ⟨v, hv, huv⟩ := hP u hu_weak; let f := SmoothFunOn.ofIndicator hv
  have hf_prod : toL1LocProd f = w.val := by
    ext1 m; refine Lp.ext ?_
    have hvm : ∀ᵐ x ∂volume.restrict (exhaustionSet Ω m), f.toFun x = v x :=
      ae_restrict_of_forall_mem (isCompact_exhaustionSet Ω m).isClosed.measurableSet
        fun x hx ↦ Set.indicator_of_mem (exhaustionSet_subset Ω m hx) v
    filter_upwards [toL1LocProd_coeFn f m, hvm,
      ae_restrict_of_ae_restrict_of_subset (exhaustionSet_subset Ω m) huv, hu_m m]
      with _ hfx hvx huvx hux; rw [hfx, hvx, ← huvx, hux]
  refine ⟨⟨f, ?_⟩, Subtype.ext hf_prod⟩
  rw [← SetLike.mem_coe, smoothKernelSubmodule_eq_preimage, Set.mem_preimage, hf_prod]; exact
      w.property

end

/-- **Bär's interior $C^k$-by-$L^1$ estimate**: for a weakly hypoelliptic smooth-coefficient
linear differential operator `P` on `Ω`, every compact subset `K ⊆ Ω` and derivative order `k : ℕ`
admit a compact subset `L ⊆ Ω` containing `K` and a constant `C > 0` such that
`‖iteratedFDeriv ℝ j u x‖ ≤ C * ∫ y in L, ‖u y‖` for every `u ∈ hypoellipticKernel P`,
every `j ≤ k`, and every `x ∈ K`. -/
theorem IsWeaklyHypoelliptic.exists_c_k_bound_of_isCompact {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : SmoothLinearDiffOp Ω E F} (hP : IsWeaklyHypoelliptic P)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ L, IsCompact L ∧ L ⊆ Ω ∧ K ⊆ L ∧ ∃ C > 0, ∀ u : hypoellipticKernel P,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u.val.val x‖ ≤ C * ∫ y in L, ‖u.val.val y‖ := by
  have hS_frechet := IsFrechetSpace.submodule_of_isClosed (by
    rw [show (smoothKernelSubmodule P : Set (SmoothFunOn Ω E)) = _ from
      smoothKernelSubmodule_eq_preimage P]
    exact (isClosed_weakSolSubmodule P).preimage continuous_toL1LocProd)
  have hW_frechet := IsFrechetSpace.submodule_of_isClosed (isClosed_weakSolSubmodule P)
  have := hW_frechet.baireSpace; have := hW_frechet.firstCountableTopology
  have := hW_frechet.t2Space; have := hW_frechet.isUniformAddGroup
  have := hW_frechet.locallyConvexSpace; let T := toWeakSolSubmodule P
  have hT_open : IsOpenMap T := T.isOpenMap_of_not_isMeagre_range_frechet
    (Continuous.subtype_mk (continuous_toL1LocProd.comp continuous_subtypeVal) _) <| by
      rw [(surjective_toWeakSolSubmodule hP).range_eq]
      exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
  obtain ⟨m₀, hm₀⟩ := exists_exhaustionSet_superset Ω hK hKΩ
  let U : Set (smoothKernelSubmodule P) :=
    ⋂ j ∈ Finset.Iic k, { f | smoothSeminorm Ω E (m₀, j) f.val < 1 }
  have hU_open : IsOpen U := isOpen_biInter_finset fun j _ ↦ isOpen_lt
    (((withSeminorms_smoothFunOn (Ω := Ω) (E := E)).continuous_seminorm (m₀, j)).comp
      continuous_subtypeVal) continuous_const
  have hTU_nhds : T '' U ∈ 𝓝 (0 : weakSolSubmodule P) :=
    (hT_open U hU_open).mem_nhds ⟨0, by simp [U], map_zero T⟩
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hTU_nhds
  obtain ⟨W, hW_nhds, hW_sub⟩ := hTU_nhds
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds; obtain ⟨s, t, ht_nhds, hpi_sub⟩ := hW_nhds
  have hrad : ∀ m ∈ s, ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Lp E 1 _) r ⊆ t m := fun m _ ↦
    Metric.mem_nhds_iff.mp (ht_nhds m)
  classical
  let rad (m : ℕ) : ℝ := if hm : m ∈ s then (hrad m hm).choose else 1
  let S₀ : Finset ℕ := insert m₀ s; let m₁ : ℕ := S₀.sup id
  let δ : ℝ := S₀.inf' ⟨m₀, Finset.mem_insert_self m₀ s⟩ rad
  have hδ : 0 < δ := (Finset.lt_inf'_iff ⟨m₀, Finset.mem_insert_self m₀ s⟩).mpr fun m _ ↦ by
    dsimp only [rad]; split_ifs with hm; exacts [(hrad m hm).choose_spec.1, one_pos]
  have hball_U : ∀ f : smoothKernelSubmodule P, ‖(T f).val m₁‖ < δ → f ∈ U := fun f hf_norm ↦ by
    obtain ⟨g, hgU, hgf⟩ := hW_sub <| hpi_sub fun m hm ↦ by
      have hle_m : ‖(T f).val m‖ ≤ ‖(T f).val m₁‖ := by
        change ‖toL1LocProd f.val m‖ ≤ ‖toL1LocProd f.val m₁‖
        rw [norm_toL1LocProd_apply, norm_toL1LocProd_apply]
        exact setIntegral_mono_set
          (memLp_one_iff_integrable.mp (smoothFunOn_memLp_exhaustionSet f.val m₁)).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ h ↦
            exhaustionSet_mono Ω (Finset.le_sup (f := id) (Finset.mem_insert_of_mem hm)) h)
      have hms : m ∈ s := hm
      refine (hrad m hms).choose_spec.2 ?_
      simpa [rad, hms, dist_zero_right] using
        hle_m.trans_lt (hf_norm.trans_le (Finset.inf'_le rad (Finset.mem_insert_of_mem hm)))
    exact (injective_toWeakSolSubmodule P hgf) ▸ hgU
  refine ⟨exhaustionSet Ω m₁, isCompact_exhaustionSet Ω m₁, exhaustionSet_subset Ω m₁,
    hm₀.trans (exhaustionSet_mono Ω (Finset.le_sup (f := id) (Finset.mem_insert_self m₀ s))),
    2 / δ, by positivity, fun u j hj x hxK ↦ ?_⟩
  let fu := SmoothFunOn.ofIndicator u.val.property
  have hfu : ∀ y ∈ Ω, fu.toFun y = u.val.val y := fun _ hy ↦ Set.indicator_of_mem hy _
  let vu : smoothKernelSubmodule P := ⟨fu, fun y hy ↦ by
    rw [SmoothLinearDiffOp.apply_def]
    exact (Finset.sum_congr rfl fun α _ ↦
      congrArg (P.coeff α.val y) (coordIteratedDeriv_congr_on _ hfu hy)).trans
      ((SmoothLinearDiffOp.apply_def P _ y).symm.trans (u.property y hy))⟩
  let I : ℝ := ∫ y in exhaustionSet Ω m₁, ‖u.val.val y‖
  have hI : ‖(T vu).val m₁‖ = I := (norm_toL1LocProd_apply fu m₁).trans <|
    setIntegral_congr_fun (isCompact_exhaustionSet Ω m₁).isClosed.measurableSet fun y hy ↦ by
      rw [hfu y (exhaustionSet_subset Ω m₁ hy)]
  have hsem : ‖iteratedFDeriv ℝ j u.val.val x‖ ≤ smoothSeminorm Ω E (m₀, j) fu := by
    rw [← ((eventuallyEq_of_mem (Ω.isOpen.mem_nhds (hKΩ hxK)) fun z hz ↦
      hfu z hz).iteratedFDeriv ℝ j).eq_of_nhds]
    exact norm_iteratedFDeriv_le_smoothSeminorm fu (hm₀ hxK)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := ε / (2 / δ); let t : ℝ := (δ / 2) / (I + η)
  have hη : 0 < η := div_pos hε (by positivity)
  have hIη : 0 < I + η := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) hη
  have ht : 0 < t := div_pos (half_pos hδ) hIη
  have hball_t : ‖(T (t • vu)).val m₁‖ < δ := by
    rw [map_smul, Submodule.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le, hI]
    exact ((div_mul_eq_mul_div _ _ _).trans_le
      ((div_le_iff₀ hIη).mpr (by nlinarith [half_pos hδ, hη]))).trans_lt (half_lt_self hδ)
  have hsm := Set.mem_iInter₂.mp (hball_U (t • vu) hball_t) j (Finset.mem_Iic.mpr hj)
  change smoothSeminorm Ω E (m₀, j) (t • fu) < 1 at hsm
  rw [map_smul_eq_mul, Real.norm_of_nonneg ht.le] at hsm
  exact ((le_div_iff₀' ht).mpr ((mul_le_mul_of_nonneg_left hsem ht.le).trans
    hsm.le)).trans_eq (by have := hδ.ne'; simp only [t, η, I]; field_simp)

end BarLemma2

/-! ### Bär's sequential compactness theorem -/

section BarTheorem4

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendstoUniformlyOn_of_ball_tendsto
    (u : ℕ → { f : EuclideanSpace ℝ (Fin n) → E // ContDiffOn ℝ ∞ f Ω }) (φ : ℕ → ℕ)
    (b : ℕ → OpenCoverBall n) (hb_sub : ∀ i, (b i).closedBall ⊆ Ω)
    (hb_cov : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
      ⋃ i, Metric.ball (b i).center (b i).radius)
    (gLim : ∀ i k : ℕ, ContDiffCompactMap k (b i).closedBall E)
    (hg_conv : ∀ i k : ℕ, Tendsto (fun j ↦ ContDiffCompactMap.mkOfContDiffOn k (b i).closedBall
      ((contDiffOn_of_infty (u (φ j)).property k).mono (hb_sub i))) atTop (𝓝 (gLim i k)))
    {v : EuclideanSpace ℝ (Fin n) → E} (hv_smooth : ContDiffOn ℝ ∞ v Ω)
    (hv_eq : ∀ i k (x : (b i).closedBall), v x.val = gLim i k x)
    (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).val x)
      (iteratedFDeriv ℝ k v) atTop K := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i ↦ Metric.ball (b i).center (b i).radius)
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ hb_cov (hKΩ hx)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  refine (t.eventually_all.mpr fun i _ ↦ (hg_conv i k)
    (Metric.ball_mem_nhds (gLim i k) hε)).mono fun j hj x hxK ↦ ?_
  obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht hxK)
  have hxB := (b i).ball_subset hxi; have hxΩ := Ω.isOpen.mem_nhds (hb_sub i hxB)
  rw [dist_eq_norm, show iteratedFDeriv ℝ k v x = (gLim i k).derivWithin k ⟨x, hxB⟩ from by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv (b i).uniqueDiffOn
        ((contDiffOn_of_infty hv_smooth k).contDiffAt hxΩ) hxB,
        (gLim i k).derivWithin_eq_iteratedFDerivWithin (hv_eq i k) k ⟨x, hxB⟩],
    show iteratedFDeriv ℝ k (u (φ j)).val x = (ContDiffCompactMap.mkOfContDiffOn k (b i).closedBall
        ((contDiffOn_of_infty (u (φ j)).property k).mono (hb_sub i))).derivWithin k ⟨x, hxB⟩ from by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv (b i).uniqueDiffOn
        ((contDiffOn_of_infty (u (φ j)).property k).contDiffAt hxΩ) hxB,
        ContDiffCompactMap.derivWithin_mkOfContDiffOn],
    ← ContDiffCompactMap.derivWithin_sub le_rfl]
  exact (ContDiffCompactMap.norm_derivWithin_le _ le_rfl ⟨x, hxB⟩).trans_lt
    (by simpa [dist_eq_norm, norm_sub_rev] using hj i hit)

end

section
variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private lemma ball_lipschitzBound_of_c_k_bound {P : SmoothLinearDiffOp Ω E F}
    (hP : IsWeaklyHypoelliptic P) (u : ℕ → hypoellipticKernel P)
    (hL1 : ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ Ω →
      ∃ M : ℝ, ∀ j : ℕ, ∫ x in L, ‖(u j).val.val x‖ ≤ M)
    (b : OpenCoverBall n) (hb : b.closedBall ⊆ Ω) (k : ℕ) :
    ∃ R L : ℝ, ∀ j : ℕ, ContDiffCompactMap.mkOfContDiffOn k b.closedBall
      ((contDiffOn_of_infty (u j).val.property k).mono hb) ∈
        ContDiffCompactMap.lipschitzBall k b.closedBall E R L := by
  obtain ⟨L₀, hL₀, hL₀Ω, _, C, hC, hbd⟩ := hP.exists_c_k_bound_of_isCompact b.isCompact hb (k + 1)
  obtain ⟨M, hM⟩ := hL1 L₀ hL₀ hL₀Ω; let M' : ℝ := max M 0
  have hdb : ∀ j m, m ≤ k + 1 → ∀ x ∈ b.closedBall,
      ‖iteratedFDerivWithin ℝ m (u j).val.val b.closedBall x‖ ≤ C * M' := fun j m hm x hx ↦ by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv b.uniqueDiffOn
      ((contDiffOn_of_infty (u j).val.property m).contDiffAt (Ω.isOpen.mem_nhds (hb hx))) hx]
    exact (hbd (u j) m hm x hx).trans (mul_le_mul_of_nonneg_left
      ((hM j).trans (le_max_left M 0)) hC.le)
  refine ⟨((k + 1 : ℕ) : ℝ) * (C * M'), C * M', fun j ↦ ?_⟩
  rw [ContDiffCompactMap.mem_lipschitzBall_iff]; constructor
  · refine (ContDiffCompactMap.norm_le_sum_bound _ (C := fun _ ↦ C * M')
      (fun _ _ ↦ mul_nonneg hC.le (le_max_right M 0)) fun m hm ⟨x, hx⟩ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
    rw [ContDiffCompactMap.derivWithin_mkOfContDiffOn]
    exact hdb j m (hm.trans (Nat.le_succ k)) x hx
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hft := ((contDiffOn_of_infty (u j).val.property (k + 1)).mono hb).ftaylorSeriesWithin
      b.uniqueDiffOn
    have hmvt := b.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ hft.fderivWithin k (by exact_mod_cast Nat.lt_succ_self k) z hz)
      (fun z hz ↦ by
        rw [ContinuousMultilinearMap.curryLeft_norm]; exact hdb j (k + 1) le_rfl z hz) hy hx
    dsimp only [ftaylorSeriesWithin] at hmvt
    simpa only [ContDiffCompactMap.derivWithin_mkOfContDiffOn, Subtype.dist_eq,
      dist_eq_norm] using hmvt

private lemma apply_eq_zero_of_tendstoUniformlyOn_zero {P : SmoothLinearDiffOp Ω E F}
    (u : ℕ → hypoellipticKernel P) (φ : ℕ → ℕ)
    {v : EuclideanSpace ℝ (Fin n) → E} (hv_smooth : ContDiffOn ℝ ∞ v Ω)
    (hconv0 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ 0 (u (φ j)).val.val x)
        (iteratedFDeriv ℝ 0 v) atTop K) : ∀ x ∈ Ω, P.apply v x = 0 := by
  refine eq_zero_on_of_continuousOn_of_forall_integral_inner_eq_zero
    (P.contDiffOn_apply hv_smooth).continuousOn fun ψ ↦ ?_
  rw [P.integral_inner_apply_eq_integral_inner_formalAdjoint hv_smooth ψ]
  let ψ' := P.formalAdjoint ψ; let K := tsupport ψ'
  have hK_cpt := ψ'.hasCompactSupport.isCompact; have hK_sub := ψ'.tsupport_subset
  obtain ⟨M, hM, hbd⟩ := testFunc_norm_bound ψ'
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]; let δ : ℝ := ε / (M * (volume.real K + 1))
  have hδ : 0 < δ := div_pos hε (mul_pos hM (by positivity))
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp (hconv0 K hK_cpt hK_sub) δ hδ).exists
  have hu0 : ∫ x in Ω, ⟪(u (φ j)).val.val x, ψ' x⟫_ℝ = 0 := by
    rw [← P.integral_inner_apply_eq_integral_inner_formalAdjoint (u (φ j)).val.property ψ]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(u (φ j)).property x hx]
  have hinv := (integrableOn_inner_testFunc hv_smooth.continuousOn ψ').mono_set hK_sub
  have hinu := (integrableOn_inner_testFunc (u (φ j)).val.property.continuousOn ψ').mono_set hK_sub
  rw [← sub_zero (∫ x in Ω, ⟪v x, ψ' x⟫_ℝ), ← hu0,
    setIntegral_inner_testFunc_eq_of_tsupport_subset v ψ' hK_sub le_rfl,
    setIntegral_inner_testFunc_eq_of_tsupport_subset (u (φ j)).val.val ψ' hK_sub le_rfl,
    ← integral_sub hinv hinu]
  simp_rw [← inner_sub_left]
  have hle : |∫ x in K, ⟪v x - (u (φ j)).val.val x, ψ' x⟫_ℝ| ≤ volume.real K * (δ * M) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((hinv.sub hinu).congr_fun (fun _ _ ↦ (inner_sub_left _ _ _).symm)
        hK_cpt.isClosed.measurableSet |>.abs)
      (integrableOn_const hK_cpt.measure_lt_top.ne) hK_cpt.isClosed.measurableSet fun x hx ↦ ?_)
    have hdx := hj x hx; rw [dist_eq_norm] at hdx
    simp_rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at hdx
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at hdx
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hdx.le (hbd x) (norm_nonneg _) hδ.le)
  exact (hle.trans (mul_le_mul_of_nonneg_right (show volume.real K ≤ volume.real K + 1 by linarith)
    (mul_nonneg hδ.le hM.le))).trans_eq (by dsimp only [δ]; field_simp)

end

/-- **Bär's sequential compactness theorem**: if `P` is weakly hypoelliptic on `Ω`, then every
locally $L^1$-bounded sequence `u : ℕ → hypoellipticKernel P` admits a strictly increasing
subsequence `φ : ℕ → ℕ` and a limit `uLim : hypoellipticKernel P` such that `u (φ j)` and all
its iterated Fréchet derivatives converge uniformly on every compact subset `K ⊆ Ω` to `uLim`. -/
theorem IsWeaklyHypoelliptic.exists_subseq_tendsto_contDiff {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {P : SmoothLinearDiffOp Ω E F} (hP : IsWeaklyHypoelliptic P)
    (u : ℕ → hypoellipticKernel P)
    (hL1 : ∀ L : Set (EuclideanSpace ℝ (Fin n)), IsCompact L → L ⊆ Ω →
      ∃ M : ℝ, ∀ j : ℕ, ∫ x in L, ‖(u j).val.val x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (uLim : hypoellipticKernel P), StrictMono φ ∧
      ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).val.val x)
          (iteratedFDeriv ℝ k uLim.val.val) atTop K := by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin n))).eq_empty_or_nonempty with hemp | hne
  · refine ⟨id, 0, strictMono_id, fun k K _ hKΩ ↦ ?_⟩
    rw [hemp, Set.subset_empty_iff] at hKΩ; subst hKΩ; exact tendstoUniformlyOn_empty
  obtain ⟨b, hb_sub, hb_cov⟩ := exists_countable_ball_cover Ω hne
  choose R L hRL using fun p : ℕ × ℕ ↦
    ball_lipschitzBound_of_c_k_bound hP u hL1 (b p.1) (hb_sub p.1) p.2
  let f (p : ℕ × ℕ) (j : ℕ) := ContDiffCompactMap.mkOfContDiffOn p.2 (b p.1).closedBall
    ((contDiffOn_of_infty (u j).val.property p.2).mono (hb_sub p.1))
  obtain ⟨gLim, _, φ, hφ, hgLim⟩ := (isCompact_univ_pi fun p : ℕ × ℕ ↦
    ContDiffCompactMap.isCompact_lipschitzBall p.2 (b p.1).closedBall E (R p) (L p)).isSeqCompact
    (x := fun j p ↦ f p j) fun j p _ ↦ hRL p j
  have hg_conv (i k) : Tendsto (fun j ↦ f (i, k) (φ j)) atTop (𝓝 (gLim (i, k))) :=
    (tendsto_pi_nhds.mp hgLim) (i, k)
  obtain ⟨v, hv_smooth, -, hv_eq⟩ := exists_contDiffOn_of_ball_compat hb_sub hb_cov
    (fun i k ↦ gLim (i, k)) fun i k j l x hi hj ↦ tendsto_nhds_unique
      ((tendsto_eval_of_tendsto (hg_conv i k) ⟨x, hi⟩).congr fun _ ↦ rfl)
      ((tendsto_eval_of_tendsto (hg_conv j l) ⟨x, hj⟩).congr fun _ ↦ rfl)
  have hconv (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      TendstoUniformlyOn (fun j x ↦ iteratedFDeriv ℝ k (u (φ j)).val.val x)
        (iteratedFDeriv ℝ k v) atTop K :=
    tendstoUniformlyOn_of_ball_tendsto (fun j ↦ (u j).val) φ b hb_sub hb_cov
      (fun i k ↦ gLim (i, k)) hg_conv hv_smooth hv_eq k hK hKΩ
  exact ⟨φ, ⟨⟨v, hv_smooth⟩, apply_eq_zero_of_tendstoUniformlyOn_zero u φ hv_smooth (hconv 0)⟩,
    hφ, hconv⟩

end BarTheorem4

/-! ### Concrete weakly hypoelliptic operators -/

section Examples

/-- The identity operator on any open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` is weakly hypoelliptic.
-/
theorem isWeaklyHypoelliptic_id {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsWeaklyHypoelliptic (SmoothLinearDiffOp.id Ω E) := fun _ ⟨hu_loc, hu_weak⟩ ↦ by
  refine ⟨0, contDiffOn_const, ae_eq_zero_of_locallyIntegrableOn_of_forall_integral_inner_eq_zero
    hu_loc fun φ ↦ ?_⟩
  simpa only [SmoothLinearDiffOp.formalAdjoint_id] using hu_weak φ

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 1))} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ae_eq_const_on_ball_of_isWeakSolution_deriv1D
    {u : EuclideanSpace ℝ (Fin 1) → E} (hu : IsWeakSolution (SmoothLinearDiffOp.deriv1D Ω E) u)
    {c : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 < r) (hB : Metric.ball c r ⊆ Ω) :
    ∃ a : E, u =ᵐ[volume.restrict (Metric.ball c r)] fun _ ↦ a := by
  let B : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball c r, Metric.isOpen_ball⟩
  let T : 𝓓'(B, E) := Distribution.ofFun B u volume ⊤
  have huB : LocallyIntegrableOn u B volume := hu.1.mono_set hB
  have hT : ∀ v : EuclideanSpace ℝ (Fin 1), ∂_{v} T = 0 := fun v ↦ by
    ext ψ; simp only [zero_apply]
    let e : E := (∂_{v} T) ψ; suffices ⟪e, e⟫_ℝ = 0 from inner_self_eq_zero.mp this
    let e₁ := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let L := ContinuousLinearMap.toSpanSingleton ℝ e
    have hv : v = (v 0) • e₁ := by ext i; fin_cases i; simp [e₁]
    let ψE : 𝓓(B, E) := TestFunction.postcompCLM L ψ
    let φ : 𝓓(Ω, E) := TestFunction.monoCLM ℝ (Ω₂ := Ω) (n₂ := ⊤) ψE
    have hφ_coe : (φ : EuclideanSpace ℝ (Fin 1) → E) = ψE := by
      simp [φ, TestFunction.monoCLM_apply, show B ≤ Ω from hB]
    have hφ_adj : ∀ x, (SmoothLinearDiffOp.deriv1D Ω E).formalAdjoint φ x =
        - (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₁) • e := fun x ↦ by
      rw [SmoothLinearDiffOp.formalAdjoint_deriv1D_apply Ω E,
        show (φ : EuclideanSpace ℝ (Fin 1) → E) = L ∘ ψ from
          funext fun y ↦ by rw [hφ_coe]; simp [ψE, TestFunction.postcompCLM_apply],
        (L.hasFDerivAt.comp x (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp [L, e₁, ContinuousLinearMap.toSpanSingleton_apply]
    have hcomm := (((innerSL ℝ).flip e).integral_comp_comm
      (TestFunction.integrable_smul (∂_{v} ψ) huB)).symm
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply] at hcomm
    have hin : (fun x ↦ ⟪(∂_{v} ψ) x • u x, e⟫_ℝ) =
        fun x ↦ (- v 0) * ⟪u x, (SmoothLinearDiffOp.deriv1D Ω E).formalAdjoint φ x⟫_ℝ := by
      ext x; rw [hφ_adj, real_inner_smul_left, real_inner_smul_right,
        TestFunction.lineDerivOp_apply_eq_fderiv]
      conv_lhs => rw [hv, map_smul, smul_eq_mul]
      ring
    change ⟪(∂_{v} T) ψ, e⟫_ℝ = 0
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply huB,
      inner_neg_left, hcomm, hin, integral_const_mul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [SmoothLinearDiffOp.formalAdjoint_deriv1D_apply Ω E,
          fderiv_of_notMem_tsupport (𝕜 := ℝ)
            fun h ↦ hx (hB (ψE.tsupport_subset (by rwa [hφ_coe] at h)))]; simp),
      hu.2 φ, mul_zero, neg_zero]
  obtain ⟨a, ha, -⟩ := T.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero volume
    ⟨Metric.nonempty_ball.mpr hr, (convex_ball c r).isPreconnected⟩ hT
  exact ⟨a, Distribution.ofFun_injective huB (locallyIntegrableOn_const a) ha⟩

end

private lemma eq_of_ae_eq_on_open_inter {n : ℕ} {G : Type*}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hV : IsOpen V)
    (hne : (U ∩ V).Nonempty) {u : EuclideanSpace ℝ (Fin n) → G} {a b : G}
    (ha : u =ᵐ[volume.restrict U] fun _ ↦ a) (hb : u =ᵐ[volume.restrict V] fun _ ↦ b) :
    a = b := by
  by_contra hne_ab
  have hae : ∀ᵐ x ∂volume, x ∈ U ∩ V → a = b := (ae_restrict_iff' (hU.inter hV).measurableSet).mp
    (((ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left ha).and
      (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hb)).mono
      fun _ h ↦ h.1.symm.trans h.2)
  rw [ae_iff] at hae; exact ((hU.inter hV).measure_pos volume hne).ne'
    (le_antisymm (hae ▸ measure_mono fun _ hz himpl ↦ hne_ab (himpl hz)) (by positivity))

/-- The first-order derivative operator `d/dx` on any open subset `Ω` of
`EuclideanSpace ℝ (Fin 1)` is weakly hypoelliptic. -/
theorem isWeaklyHypoelliptic_deriv1D (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsWeaklyHypoelliptic (SmoothLinearDiffOp.deriv1D Ω E) := fun u hu ↦ by
  rcases (Ω : Set (EuclideanSpace ℝ (Fin 1))).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, contDiffOn_const, by rw [hemp, Measure.restrict_empty]; simp [Filter.EventuallyEq]⟩
  obtain ⟨b, hb_sub, hb_cov⟩ := exists_countable_ball_cover Ω hne
  choose a ha using fun i : ℕ ↦ ae_eq_const_on_ball_of_isWeakSolution_deriv1D hu (b i).pos
    ((b i).ball_subset.trans (hb_sub i))
  classical
  let idx {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Ω) := (Set.mem_iUnion.mp (hb_cov hx)).choose
  let v : EuclideanSpace ℝ (Fin 1) → E := fun x ↦ if hx : x ∈ Ω then a (idx hx) else 0
  have hv_eq (i : ℕ) : ∀ y ∈ Metric.ball (b i).center (b i).radius, v y = a i := fun y hy ↦ by
    have hyΩ : y ∈ Ω := hb_sub i ((b i).ball_subset hy)
    dsimp only [v]; rw [dite_eq_left hyΩ]
    exact eq_of_ae_eq_on_open_inter Metric.isOpen_ball Metric.isOpen_ball
      ⟨y, (Set.mem_iUnion.mp (hb_cov hyΩ)).choose_spec, hy⟩ (ha (idx hyΩ)) (ha i)
  refine ⟨v, contDiffOn_infty.mpr fun _ ↦ contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb_cov hx)
    exact ⟨Metric.ball (b i).center (b i).radius, Metric.isOpen_ball, hi,
      contDiffOn_const.congr fun y hy ↦ hv_eq i y hy.2⟩
  · rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [ae_all_iff.mpr fun i ↦
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (ha i)] with x hx hxΩ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb_cov hxΩ); exact (hx i hi).trans (hv_eq i x hi).symm

end Examples

end MeasureTheory
end
