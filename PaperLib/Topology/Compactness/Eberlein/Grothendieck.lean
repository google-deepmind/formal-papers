module

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Compactness.Eberlein.DualJordan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Grothendieck's Weak-Compactness Theorem on $C(Z, \mathbb{R})$ and Pointwise Compacta

This module establishes Grothendieck's weak-compactness theorem on $C(Z, \mathbb{R})$ for compact
Hausdorff spaces $Z$ (without metrizability assumptions), the homeomorphism between weak and
pointwise topologies on norm-bounded compacta, the two-way topological embedding equivalence
between compact subsets of $C_p(Z, \mathbb{R})$ and weakly compact subsets of real normed spaces
(via $\arctan$ postcomposition, Stone–Čech extension, and Banach–Alaoglu evaluation on dual unit
balls), and shrinking-tent positive and unbounded sharpness witnesses on `unitInterval`.

## Main declarations

* `ContinuousMap.tendsto_toWeakSpace_of_forall_norm_le_of_tendsto_eval`,
  `ContinuousMap.isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap`,
  `ContinuousMap.isCompact_toWeakSpace_iff`
* `ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap`,
  `ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap_apply`,
  `ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap_symm_apply`
* `PointwiseContinuousMap.exists_banach_isEmbedding_of_isCompact`,
  `PointwiseContinuousMap.exists_banach_isEmbedding_of_compactSpace`,
  `WeakSpace.exists_compact_pointwiseContinuousMap_isEmbedding_of_isCompact`
* `ContinuousMap.exists_grothendieck_witness_unitInterval`,
  `ContinuousMap.exists_unbounded_pointwiseCompact_not_weakCompact_unitInterval`

## Source correspondence

* Classical functional analysis and Eberlein compacta references:
  - A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*, Amer. J.
    Math. 74 (1952), 168–186.
  - D. Amir and J. Lindenstrauss, *The structure of weakly compact sets in Banach spaces*, Ann.
    of Math. (2) 88 (1968), 35–46.
  - A. V. Arhangel'skiĭ, *Topological Function Spaces*, Kluwer, 1992.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Topology

/-! ### 1. Grothendieck's $C(Z, \mathbb{R})$ weak-compactness theorem -/

namespace ContinuousMap

section GrothendieckTheorem

/-- **Lebesgue weak-convergence criterion on `C(Z, ℝ)`**: on a compact Hausdorff space `Z`, any
uniformly norm-bounded sequence in `C(Z, ℝ)` that converges pointwise to `g : C(Z, ℝ)` converges
weakly to `g`. -/
theorem tendsto_toWeakSpace_of_forall_norm_le_of_tendsto_eval
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {f : ℕ → C(Z, ℝ)} {g : C(Z, ℝ)} {C : ℝ} (hf_bd : ∀ n, ‖f n‖ ≤ C)
    (hf_lim : ∀ z : Z, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ toWeakSpace ℝ C(Z, ℝ) (f n)) atTop (𝓝 (toWeakSpace ℝ C(Z, ℝ) g)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let _ : MeasurableSpace Z := borel Z
  have _ : BorelSpace Z := ⟨rfl⟩
  obtain ⟨μ₁, μ₂, hfin₁, hfin₂, _, _, hrep⟩ := exists_regular_measures_dual_eq φ
  have hconv (μ : Measure Z) (hfin : IsFiniteMeasure μ) :
      Tendsto (fun n ↦ ∫ z, f n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (f n).continuous.measurable.aestronglyMeasurable)
      (integrable_const C)
      (fun n ↦ Filter.Eventually.of_forall fun z ↦
        (f n).norm_coe_le_norm z |>.trans (hf_bd n))
      (Filter.Eventually.of_forall hf_lim)
  simp_rw [hrep]
  exact (hconv μ₁ hfin₁).sub (hconv μ₂ hfin₂)

/-- **Grothendieck's $C(Z)$ weak-compactness theorem**: on any compact Hausdorff space `Z`, a
norm-bounded subset `K ⊆ C(Z, ℝ)` whose image in `PointwiseContinuousMap Z ℝ` is compact is
weakly compact in `WeakSpace ℝ C(Z, ℝ)`. -/
theorem isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set C(Z, ℝ)} (hK_bd : Bornology.IsBounded K)
    (hK_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' K)) :
    IsCompact (toWeakSpace ℝ C(Z, ℝ) '' K) := by
  rw [TauCeti.isCompact_toWeakSpace_iff_isSeqCompact]
  intro u hu
  choose f hfK hfu using hu
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK_bd
  -- Factor `f` through the compact separable metrizable quotient `Q ⊆ (ℕ → ℝ)`.
  let γ₀ : Z → (ℕ → ℝ) := fun z n ↦ f n z
  have hγ₀_cont : Continuous γ₀ := continuous_pi fun n ↦ (f n).continuous
  let Q : Set (ℕ → ℝ) := Set.range γ₀
  let γ : Z → ↥Q := Set.rangeFactorization γ₀
  have hγ_cont : Continuous γ := hγ₀_cont.subtype_mk _
  have hγ_surj : Function.Surjective γ := Set.rangeFactorization_surjective
  have hQ_cpt : CompactSpace ↥Q := isCompact_iff_compactSpace.mp (isCompact_range hγ₀_cont)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ↥Q
  -- Pull back `C_p(↥Q, ℝ)` into `C_p(Z, ℝ)` via `γ`.
  let Φ : PointwiseContinuousMap ↥Q ℝ → PointwiseContinuousMap Z ℝ :=
    fun h ↦ PointwiseContinuousMap.ofContinuousMap (h.toContinuousMap.comp ⟨γ, hγ_cont⟩)
  have hΦ_cont : Continuous Φ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun z ↦
      PointwiseContinuousMap.continuous_eval_const (γ z)
  have hΦ_inj : Function.Injective Φ := by
    intro h₁ h₂ heq
    ext q
    obtain ⟨z, rfl⟩ := hγ_surj q
    exact DFunLike.congr_fun heq z
  have hΦ_emb : IsEmbedding Φ := by
    refine ⟨isInducing_iff_nhds.mpr fun h₀ ↦
      le_antisymm (tendsto_iff_comap.mp hΦ_cont.continuousAt) ?_, hΦ_inj⟩
    change Tendsto id (comap Φ (𝓝 (Φ h₀))) (𝓝 h₀)
    rw [PointwiseContinuousMap.tendsto_iff_forall_eval]
    intro q
    obtain ⟨z, rfl⟩ := hγ_surj q
    exact (PointwiseContinuousMap.continuous_eval_const z).continuousAt.tendsto.comp
      Filter.tendsto_comap
  have hΦ_range :
      Set.range Φ =
        {g : PointwiseContinuousMap Z ℝ | ∀ z₁ z₂, γ z₁ = γ z₂ → g z₁ = g z₂} := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩ z₁ z₂ hz
      change h (γ z₁) = h (γ z₂)
      rw [hz]
    · intro hfac
      obtain ⟨β, ⟨hβ_cont, hβ_comp⟩, -⟩ :=
        g.continuous.existsUnique_comp_eq_of_surjective_of_compactSpace hγ_cont hγ_surj hfac
      refine ⟨PointwiseContinuousMap.ofContinuousMap ⟨β, hβ_cont⟩, ?_⟩
      ext z
      exact (congrFun hβ_comp z).symm
  have hΦ_closed : IsClosed (Set.range Φ) := by
    rw [hΦ_range]
    have hEq :
        {g : PointwiseContinuousMap Z ℝ | ∀ z₁ z₂, γ z₁ = γ z₂ → g z₁ = g z₂} =
          ⋂ z₁ : Z, ⋂ z₂ : Z, ⋂ (_ : γ z₁ = γ z₂),
            {g : PointwiseContinuousMap Z ℝ | g z₁ = g z₂} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hEq]
    refine isClosed_iInter fun z₁ ↦ isClosed_iInter fun z₂ ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (PointwiseContinuousMap.continuous_eval_const z₁)
      (PointwiseContinuousMap.continuous_eval_const z₂)
  let K_Q : Set (PointwiseContinuousMap ↥Q ℝ) :=
    Φ ⁻¹' (PointwiseContinuousMap.ofContinuousMap '' K)
  have hKQ_cpt : IsCompact K_Q := by
    rw [hΦ_emb.isCompact_iff, Set.image_preimage_eq_inter_range]
    exact hK_cpt.inter_right hΦ_closed
  -- `K_Q` embeds into `↥D → ℝ`, hence is second-countable and sequentially compact.
  have hKQ_seq : SeqCompactSpace ↥K_Q := by
    have hKQ_space : CompactSpace ↥K_Q := isCompact_iff_compactSpace.mp hKQ_cpt
    let resD : ↥K_Q → (↥D → ℝ) := fun h d ↦ h.val d.val
    have hres_cont : Continuous resD :=
      continuous_pi fun d ↦ (PointwiseContinuousMap.continuous_eval_const d.val).comp
        continuous_subtypeVal
    have hres_inj : Function.Injective resD := by
      intro h₁ h₂ heq
      exact Subtype.ext (DFunLike.coe_injective (Continuous.ext_on hDd h₁.val.continuous
        h₂.val.continuous fun d hd ↦ congrFun heq ⟨d, hd⟩))
    have hD_count : Countable ↥D := Set.Countable.to_subtype hDc
    have hKQ_sc : SecondCountableTopology ↥K_Q :=
      (hres_cont.isClosedEmbedding hres_inj).isEmbedding.secondCountableTopology
    infer_instance
  let fQ : ℕ → PointwiseContinuousMap ↥Q ℝ := fun n ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun q : ↥Q ↦ q.val n, (continuous_apply n).comp continuous_subtypeVal⟩
  have hfQ_mem (n : ℕ) : fQ n ∈ K_Q := by
    change Φ (fQ n) ∈ PointwiseContinuousMap.ofContinuousMap '' K
    have hΦ_eq : Φ (fQ n) = PointwiseContinuousMap.ofContinuousMap (f n) := by
      ext z
      rfl
    rw [hΦ_eq]
    exact mem_image_of_mem _ (hfK n)
  obtain ⟨⟨h, hhKQ⟩, σ, hσ, hlim_sub⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n ↦ (⟨fQ n, hfQ_mem n⟩ : ↥K_Q))
  have hlim : Tendsto (fun n ↦ fQ (σ n)) atTop (𝓝 h) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hlim_sub
  obtain ⟨g, hgK, hg_eq⟩ := hhKQ
  have h_ptwise (z : Z) : Tendsto (fun n ↦ f (σ n) z) atTop (𝓝 (g z)) := by
    have hlim_z := PointwiseContinuousMap.tendsto_iff_forall_eval.mp hlim (γ z)
    have h_eq_g : h (γ z) = g z := by
      have hg_z := DFunLike.congr_fun hg_eq z
      simpa [Φ] using hg_z.symm
    rw [h_eq_g] at hlim_z
    simpa [fQ, γ, γ₀] using hlim_z
  refine ⟨toWeakSpace ℝ C(Z, ℝ) g, mem_image_of_mem _ hgK, σ, hσ, ?_⟩
  change Tendsto (fun n ↦ u (σ n)) atTop (𝓝 (toWeakSpace ℝ C(Z, ℝ) g))
  have h_seq_eq : (fun n ↦ u (σ n)) = (fun n ↦ toWeakSpace ℝ C(Z, ℝ) (f (σ n))) := by
    ext n
    exact (hfu (σ n)).symm
  rw [h_seq_eq]
  exact tendsto_toWeakSpace_of_forall_norm_le_of_tendsto_eval
    (fun n ↦ hC _ (hfK (σ n))) h_ptwise

private lemma continuous_toPointwiseContinuousMap
    {Z : Type*} [TopologicalSpace Z] :
    Continuous (fun w : WeakSpace ℝ C(Z, ℝ) ↦
      PointwiseContinuousMap.ofContinuousMap ((toWeakSpace ℝ C(Z, ℝ)).symm w)) :=
  PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun z ↦
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ C(Z, ℝ)) (ContinuousMap.evalCLM ℝ z)

/-- **Grothendieck's weak-compactness characterization on `C(Z, ℝ)`**: on a compact Hausdorff
space `Z`, a subset `K ⊆ C(Z, ℝ)` is weakly compact if and only if it is norm-bounded and compact
in `PointwiseContinuousMap Z ℝ`. -/
theorem isCompact_toWeakSpace_iff
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {K : Set C(Z, ℝ)} :
    IsCompact (toWeakSpace ℝ C(Z, ℝ) '' K) ↔
      Bornology.IsBounded K ∧ IsCompact (PointwiseContinuousMap.ofContinuousMap '' K) := by
  refine ⟨fun hK ↦ ⟨?_, ?_⟩, fun ⟨hbd, hcpt⟩ ↦
    isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap hbd hcpt⟩
  · simpa only [Set.preimage_image_eq _ (toWeakSpace ℝ C(Z, ℝ)).injective] using
      hK.isBounded_toWeakSpace_preimage
  · have himg : PointwiseContinuousMap.ofContinuousMap '' K =
        (fun w : WeakSpace ℝ C(Z, ℝ) ↦
          PointwiseContinuousMap.ofContinuousMap ((toWeakSpace ℝ C(Z, ℝ)).symm w)) ''
          (toWeakSpace ℝ C(Z, ℝ) '' K) := by
      ext g
      simp [Set.mem_image]
    rw [himg]
    exact hK.image continuous_toPointwiseContinuousMap

/-- On any norm-bounded subset `K ⊆ C(Z, ℝ)` that is compact in `PointwiseContinuousMap Z ℝ`,
the natural correspondence between `toWeakSpace ℝ C(Z, ℝ) '' K` and
`PointwiseContinuousMap.ofContinuousMap '' K` is a homeomorphism. -/
def weakSpaceHomeomorphPointwiseContinuousMap
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set C(Z, ℝ)} (hK_bd : Bornology.IsBounded K)
    (hK_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' K)) :
    (toWeakSpace ℝ C(Z, ℝ) '' K) ≃ₜ (PointwiseContinuousMap.ofContinuousMap '' K) :=
  let hK_weak : IsCompact (toWeakSpace ℝ C(Z, ℝ) '' K) :=
    isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap hK_bd hK_cpt
  let hWeakSpace : CompactSpace ↥(toWeakSpace ℝ C(Z, ℝ) '' K) :=
    isCompact_iff_compactSpace.mp hK_weak
  let e : ↥(toWeakSpace ℝ C(Z, ℝ) '' K) ≃ ↥(PointwiseContinuousMap.ofContinuousMap '' K) :=
    { toFun := fun w ↦
        ⟨PointwiseContinuousMap.ofContinuousMap ((toWeakSpace ℝ C(Z, ℝ)).symm w.val), by
          obtain ⟨f, hf, hfw⟩ := w.property
          exact ⟨f, hf, by rw [← hfw, LinearEquiv.symm_apply_apply]⟩⟩
      invFun := fun g ↦ ⟨toWeakSpace ℝ C(Z, ℝ) g.val.toContinuousMap, by
        obtain ⟨f, hf, hfg⟩ := g.property
        refine ⟨f, hf, ?_⟩
        rw [← hfg, PointwiseContinuousMap.toContinuousMap_ofContinuousMap]⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ Subtype.ext (by simp) }
  let he_cont : Continuous e :=
    (continuous_toPointwiseContinuousMap.comp continuous_subtypeVal).subtype_mk _
  @Equiv.toHomeomorphOfContinuousClosed _ _ _ _ e he_cont
    (@Continuous.isClosedMap _ _ _ _ hWeakSpace inferInstance e he_cont)

/-- Forward evaluation of `ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap`. -/
@[simp, grind =]
theorem weakSpaceHomeomorphPointwiseContinuousMap_apply
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set C(Z, ℝ)} (hK_bd : Bornology.IsBounded K)
    (hK_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' K))
    (w : ↥(toWeakSpace ℝ C(Z, ℝ) '' K)) :
    (weakSpaceHomeomorphPointwiseContinuousMap hK_bd hK_cpt w :
        PointwiseContinuousMap Z ℝ) =
      PointwiseContinuousMap.ofContinuousMap ((toWeakSpace ℝ C(Z, ℝ)).symm w.val) := by
  rfl

/-- Inverse evaluation of `ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap`. -/
@[simp, grind =]
theorem weakSpaceHomeomorphPointwiseContinuousMap_symm_apply
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set C(Z, ℝ)} (hK_bd : Bornology.IsBounded K)
    (hK_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' K))
    (g : ↥(PointwiseContinuousMap.ofContinuousMap '' K)) :
    ((weakSpaceHomeomorphPointwiseContinuousMap hK_bd hK_cpt).symm g :
        WeakSpace ℝ C(Z, ℝ)) =
      toWeakSpace ℝ C(Z, ℝ) g.val.toContinuousMap := by
  rfl

end GrothendieckTheorem

end ContinuousMap

/-! ### 2. Two-way equivalence between `C_p(Z)` compacta and `WeakSpace` compacta -/

namespace PointwiseContinuousMap

private def arctanContinuousMap {Z : Type*} [TopologicalSpace Z]
    (f : PointwiseContinuousMap Z ℝ) : C(Z, ℝ) where
  toFun z := Real.arctan (f z)
  continuous_toFun := Real.continuous_arctan.comp f.continuous

private lemma norm_arctanContinuousMap_le {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : PointwiseContinuousMap Z ℝ) : ‖arctanContinuousMap f‖ ≤ Real.pi / 2 := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan (f z)).le, (Real.arctan_lt_pi_div_two (f z)).le⟩

/-- Every compact subset `K ⊆ PointwiseContinuousMap Z ℝ` over a compact Hausdorff space `Z`
embeds homeomorphically as a compact subset of `WeakSpace ℝ C(Z, ℝ)` via `Real.arctan`
postcomposition. -/
theorem exists_banach_isEmbedding_of_isCompact
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {K : Set (PointwiseContinuousMap Z ℝ)} (hK : IsCompact K) :
    ∃ φ : ↥K → WeakSpace ℝ C(Z, ℝ), IsEmbedding φ ∧ IsCompact (Set.range φ) := by
  let Φ : PointwiseContinuousMap Z ℝ → PointwiseContinuousMap Z ℝ :=
    fun f ↦ ofContinuousMap (arctanContinuousMap f)
  have hΦ_cont : Continuous Φ := continuous_iff_forall_eval.mpr fun z ↦
    Real.continuous_arctan.comp (continuous_eval_const z)
  have hΦ_inj : Function.Injective Φ := fun f g h ↦
    ext fun z ↦ Real.arctan_injective (DFunLike.congr_fun h z)
  have hK_space : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let K_C : Set C(Z, ℝ) := arctanContinuousMap '' K
  have hK_C_bd : Bornology.IsBounded K_C :=
    isBounded_iff_forall_norm_le.mpr
      ⟨Real.pi / 2, fun _ ⟨f, _, hf⟩ ↦ hf ▸ norm_arctanContinuousMap_le f⟩
  have himg_eq : ofContinuousMap '' K_C = Φ '' K := by
    ext g
    simp [K_C, Φ]
  have hK_C_cpt : IsCompact (ofContinuousMap '' K_C) := by
    rw [himg_eq]
    exact hK.image hΦ_cont
  let φ₀ : ↥K → ↥(ofContinuousMap '' K_C) := fun f ↦
    ⟨ofContinuousMap (arctanContinuousMap f.val), mem_image_of_mem _
        (mem_image_of_mem _ f.property)⟩
  have hφ₀_bij : Function.Bijective φ₀ := by
    refine ⟨fun f₁ f₂ heq ↦ Subtype.ext (hΦ_inj (congrArg Subtype.val heq)), fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨f, ⟨k, hk, rfl⟩, rfl⟩ := hg
    exact ⟨⟨k, hk⟩, rfl⟩
  let eqv₁ : ↥K ≃ ↥(ofContinuousMap '' K_C) := Equiv.ofBijective φ₀ hφ₀_bij
  have heqv₁_cont : Continuous eqv₁ :=
    (hΦ_cont.comp continuous_subtypeVal).subtype_mk _
  let e₁ : ↥K ≃ₜ ↥(ofContinuousMap '' K_C) :=
    @Equiv.toHomeomorphOfContinuousClosed _ _ _ _ eqv₁ heqv₁_cont
      (@Continuous.isClosedMap _ _ _ _ hK_space inferInstance eqv₁ heqv₁_cont)
  let e₂ := (ContinuousMap.weakSpaceHomeomorphPointwiseContinuousMap
    hK_C_bd hK_C_cpt).symm
  let φ : ↥K → WeakSpace ℝ C(Z, ℝ) := fun f ↦ (e₂ (e₁ f)).val
  have hφ_emb : IsEmbedding φ :=
    IsEmbedding.subtypeVal.comp (e₂.isEmbedding.comp e₁.isEmbedding)
  have hφ_range : Set.range φ = toWeakSpace ℝ C(Z, ℝ) '' K_C := by
    change Set.range (Subtype.val ∘ ⇑e₂ ∘ ⇑e₁) = _
    rw [Set.range_comp, Set.range_comp, e₁.surjective.range_eq, Set.image_univ,
      e₂.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  refine ⟨φ, hφ_emb, ?_⟩
  rw [hφ_range]
  exact ContinuousMap.isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap hK_C_bd hK_C_cpt

/-- Every compact subset `K ⊆ PointwiseContinuousMap Z ℝ` over an arbitrary compact space `Z`
(without Hausdorff separation) embeds homeomorphically as a compact subset of
`WeakSpace ℝ C(StoneCech Z, ℝ)`. -/
theorem exists_banach_isEmbedding_of_compactSpace
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {K : Set (PointwiseContinuousMap Z ℝ)} (hK : IsCompact K) :
    ∃ φ : ↥K → WeakSpace ℝ C(StoneCech Z, ℝ), IsEmbedding φ ∧ IsCompact (Set.range φ) := by
  have hsurj : Function.Surjective (stoneCechUnit : Z → StoneCech Z) := by
    have hclosed : IsClosed (Set.range (stoneCechUnit : Z → StoneCech Z)) := by
      simpa only [Set.image_univ] using (isCompact_univ.image continuous_stoneCechUnit).isClosed
    have hdense : DenseRange (stoneCechUnit : Z → StoneCech Z) := denseRange_stoneCechUnit
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]
    exact hdense.closure_range
  let I_bd : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hI_cpt : CompactSpace ↥I_bd := isCompact_iff_compactSpace.mp isCompact_Icc
  let liftI (f : PointwiseContinuousMap Z ℝ) : C(Z, ↥I_bd) :=
    ⟨fun z ↦ ⟨Real.arctan (f z),
        (Real.neg_pi_div_two_lt_arctan (f z)).le, (Real.arctan_lt_pi_div_two (f z)).le⟩,
      (Real.continuous_arctan.comp f.continuous).subtype_mk _⟩
  let Θ : PointwiseContinuousMap Z ℝ → PointwiseContinuousMap (StoneCech Z) ℝ := fun f ↦
    ofContinuousMap
      ⟨fun w ↦ (stoneCechExtend (β := ↥I_bd) (liftI f).continuous w : ℝ),
        continuous_subtypeVal.comp
          (continuous_stoneCechExtend (β := ↥I_bd) (liftI f).continuous)⟩
  have hΘ_unit (f : PointwiseContinuousMap Z ℝ) (z : Z) :
      Θ f (stoneCechUnit z) = Real.arctan (f z) := by
    change (stoneCechExtend (β := ↥I_bd) (liftI f).continuous (stoneCechUnit z) : ℝ) =
      Real.arctan (f z)
    rw [stoneCechExtend_stoneCechUnit]
    rfl
  have hΘ_cont : Continuous Θ := by
    refine continuous_iff_forall_eval.mpr fun w ↦ ?_
    obtain ⟨z, rfl⟩ := hsurj w
    simp_rw [hΘ_unit]
    exact Real.continuous_arctan.comp (continuous_eval_const z)
  have hΘ_inj : Function.Injective Θ := by
    intro f₁ f₂ heq
    ext z
    apply Real.arctan_injective
    have hz := DFunLike.congr_fun heq (stoneCechUnit z)
    rw [hΘ_unit f₁ z, hΘ_unit f₂ z] at hz
    exact hz
  have hK_space : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let Θ₀ : ↥K → ↥(Θ '' K) := fun f ↦ ⟨Θ f.val, mem_image_of_mem Θ f.property⟩
  have hΘ₀_bij : Function.Bijective Θ₀ :=
    ⟨fun _ _ h ↦ Subtype.ext (hΘ_inj (congrArg Subtype.val h)),
      fun ⟨_, ⟨f, hf, rfl⟩⟩ ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  let eqv : ↥K ≃ ↥(Θ '' K) := Equiv.ofBijective Θ₀ hΘ₀_bij
  have heqv_cont : Continuous eqv :=
    (hΘ_cont.comp continuous_subtypeVal).subtype_mk _
  let e : ↥K ≃ₜ ↥(Θ '' K) :=
    @Equiv.toHomeomorphOfContinuousClosed _ _ _ _ eqv heqv_cont
      (@Continuous.isClosedMap _ _ _ _ hK_space inferInstance eqv heqv_cont)
  obtain ⟨ψ, hψ_emb, hψ_cpt⟩ := exists_banach_isEmbedding_of_isCompact (hK.image hΘ_cont)
  refine ⟨ψ ∘ e, hψ_emb.comp e.isEmbedding, ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  exact hψ_cpt

end PointwiseContinuousMap

namespace WeakSpace

universe u

/-- For any real normed space `E : Type u`, every compact subset `K ⊆ WeakSpace ℝ E` embeds
homeomorphically as a compact subset of `PointwiseContinuousMap T ℝ` for a compact Hausdorff
space `T : Type u` (explicitly, the weak-$\star$ closed unit ball of `StrongDual ℝ E`). -/
theorem exists_compact_pointwiseContinuousMap_isEmbedding_of_isCompact
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (WeakSpace ℝ E)} (hK : IsCompact K) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
      (φ : ↥K → PointwiseContinuousMap T ℝ),
      IsEmbedding φ ∧ IsCompact (Set.range φ) := by
  let T : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hTcpt : CompactSpace ↥T :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1)
  let evalBall : WeakSpace ℝ E → PointwiseContinuousMap ↥T ℝ := fun x ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun f : ↥T ↦ f.val ((toWeakSpace ℝ E).symm x),
        WeakDual.continuous_eval continuous_subtypeVal _⟩
  have hev_cont : Continuous evalBall :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun f ↦
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (WeakDual.toStrongDual f.val)
  have hev_inj : Function.Injective evalBall := by
    intro x₁ x₂ heq
    by_contra hne
    have hy_ne : (toWeakSpace ℝ E).symm x₁ - (toWeakSpace ℝ E).symm x₂ ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne ((toWeakSpace ℝ E).symm.injective h))
    obtain ⟨g, hg_norm, hg_val⟩ :=
      exists_dual_vector'' ℝ ((toWeakSpace ℝ E).symm x₁ - (toWeakSpace ℝ E).symm x₂)
    have hgT : StrongDual.toWeakDual g ∈ T := by
      simpa [T, Metric.mem_closedBall, dist_zero_right] using hg_norm
    have h12 := DFunLike.congr_fun heq ⟨StrongDual.toWeakDual g, hgT⟩
    change g ((toWeakSpace ℝ E).symm x₁) = g ((toWeakSpace ℝ E).symm x₂) at h12
    have h0 : g ((toWeakSpace ℝ E).symm x₁ - (toWeakSpace ℝ E).symm x₂) = 0 := by
      rw [map_sub, h12, sub_self]
    rw [h0] at hg_val
    exact (norm_ne_zero_iff.mpr hy_ne) hg_val.symm
  have hev_emb : IsEmbedding evalBall := by
    refine ⟨isInducing_iff_nhds.mpr fun x₀ ↦
      le_antisymm (tendsto_iff_comap.mp hev_cont.continuousAt) ?_, hev_inj⟩
    change Tendsto id (comap evalBall (𝓝 (evalBall x₀))) (𝓝 x₀)
    have hid : (id : WeakSpace ℝ E → WeakSpace ℝ E) =
        fun x ↦ toWeakSpace ℝ E ((toWeakSpace ℝ E).symm x) := rfl
    rw [hid]
    nth_rw 2 [← (toWeakSpace ℝ E).apply_symm_apply x₀]
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    let c : ℝ := ‖g‖ + 1
    have hc_pos : 0 < c := by positivity
    let g₁ : StrongDual ℝ E := c⁻¹ • g
    have hg₁T : StrongDual.toWeakDual g₁ ∈ T := by
      rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
        dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
      exact inv_mul_le_one_of_le₀ (by linarith) hc_pos.le
    let f : ↥T := ⟨StrongDual.toWeakDual g₁, hg₁T⟩
    have hf_lim : Tendsto (fun x ↦ evalBall x f)
        (comap evalBall (𝓝 (evalBall x₀))) (𝓝 (evalBall x₀ f)) :=
      (PointwiseContinuousMap.continuous_eval_const f).continuousAt.tendsto.comp
        Filter.tendsto_comap
    have hmul := tendsto_const_nhds (x := c).mul hf_lim
    have h_eq (x : WeakSpace ℝ E) : c * evalBall x f = g ((toWeakSpace ℝ E).symm x) := by
      change c * (c⁻¹ * g ((toWeakSpace ℝ E).symm x)) = g ((toWeakSpace ℝ E).symm x)
      rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    simpa only [h_eq] using hmul
  refine ⟨↥T, inferInstance, hTcpt, inferInstance, fun x ↦ evalBall x.val,
    hev_emb.comp IsEmbedding.subtypeVal, ?_⟩
  have hrange : (Set.range fun x : ↥K ↦ evalBall x.val) = evalBall '' K := by
    ext y
    simp
  rw [hrange]
  exact hK.image hev_cont

end WeakSpace

/-! ### 3. Positive and sharpness witnesses on `unitInterval` -/

namespace ContinuousMap

section Witnesses

private def unitTent (n : ℕ) : C(unitInterval, ℝ) where
  toFun x := max 0 (1 - |((n : ℝ) + 2) * (x : ℝ) - 1|)
  continuous_toFun := continuous_const.max <| continuous_const.sub <|
    ((continuous_const.mul continuous_subtypeVal).sub continuous_const).abs

private lemma unitTent_nonneg (n : ℕ) (x : unitInterval) : 0 ≤ unitTent n x :=
  le_max_left 0 _

private lemma unitTent_le_one (n : ℕ) (x : unitInterval) : unitTent n x ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

private lemma norm_unitTent (n : ℕ) : ‖unitTent n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (unitTent_nonneg n x)]
    exact unitTent_le_one n x
  · let xₙ : unitInterval := ⟨1 / ((n : ℝ) + 2), by positivity, by
      rw [div_le_one (by positivity)]; linarith⟩
    have hxₙ : unitTent n xₙ = 1 := by
      have hmul : ((n : ℝ) + 2) * (xₙ : ℝ) - 1 = 0 := by
        change ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2)) - 1 = 0
        field_simp
        ring
      change max 0 (1 - |((n : ℝ) + 2) * (xₙ : ℝ) - 1|) = 1
      rw [hmul, abs_zero, sub_zero, max_eq_right zero_le_one]
    calc
      (1 : ℝ) = ‖unitTent n xₙ‖ := by rw [hxₙ, norm_one]
      _ ≤ ‖unitTent n‖ := (unitTent n).norm_coe_le_norm xₙ

private lemma eventually_unitTent_eq_zero (x : unitInterval) :
    ∀ᶠ n in atTop, unitTent n x = 0 := by
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hxpos
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    change max 0 (1 - |((n : ℝ) + 2) * (x : ℝ) - 1|) = 0
    rw [← hx0, mul_zero, zero_sub, abs_neg, abs_one, sub_self, max_self]
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x : ℝ))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hgt : 2 / (x : ℝ) < (n : ℝ) + 2 := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hprod : 2 < ((n : ℝ) + 2) * (x : ℝ) := (div_lt_iff₀ hxpos).mp hgt
    have hle : 1 - |((n : ℝ) + 2) * (x : ℝ) - 1| ≤ 0 := by
      have hpos : 0 ≤ ((n : ℝ) + 2) * (x : ℝ) - 1 := by linarith
      rw [abs_of_nonneg hpos]
      linarith
    change max 0 (1 - |((n : ℝ) + 2) * (x : ℝ) - 1|) = 0
    exact max_eq_left hle

private lemma tendsto_unitTent_eval (x : unitInterval) :
    Tendsto (fun n ↦ unitTent n x) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <| (eventually_unitTent_eq_zero x).mono fun _ h ↦ h.symm

/-- Positive witness for Grothendieck's theorem on `unitInterval`: the set `K = {0} ∪ {unitTent n}`
of unit-height shrinking tents is norm-bounded and compact in
`PointwiseContinuousMap unitInterval ℝ`, hence weakly compact in
`WeakSpace ℝ C(unitInterval, ℝ)`, even though it is not norm-compact in `C(unitInterval, ℝ)`. -/
theorem exists_grothendieck_witness_unitInterval :
    ∃ K : Set C(unitInterval, ℝ),
      Bornology.IsBounded K ∧
        IsCompact (PointwiseContinuousMap.ofContinuousMap '' K) ∧
        IsCompact (toWeakSpace ℝ C(unitInterval, ℝ) '' K) ∧
        ¬ IsCompact K := by
  let K : Set C(unitInterval, ℝ) := insert 0 (Set.range unitTent)
  have hK_bd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ (rfl | ⟨n, rfl⟩)
    · simp
    · exact (norm_unitTent n).le
  have hK_p_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' K) := by
    have htend : Tendsto (fun n ↦ PointwiseContinuousMap.ofContinuousMap (unitTent n)) atTop
        (𝓝 (0 : PointwiseContinuousMap unitInterval ℝ)) :=
      PointwiseContinuousMap.tendsto_iff_forall_eval.mpr tendsto_unitTent_eval
    have h_eq : PointwiseContinuousMap.ofContinuousMap '' K =
        insert (0 : PointwiseContinuousMap unitInterval ℝ)
          (Set.range fun n ↦ PointwiseContinuousMap.ofContinuousMap (unitTent n)) := by
      ext g
      simp [K, show PointwiseContinuousMap.ofContinuousMap (0 : C(unitInterval, ℝ)) = 0 from rfl]
    rw [h_eq]
    exact htend.isCompact_insert_range
  have hK_not_norm : ¬ IsCompact K := by
    intro hK_cpt
    obtain ⟨h, _, σ, hσ, hlim⟩ := hK_cpt.isSeqCompact fun n ↦ Or.inr (mem_range_self n)
    have hnorm : Tendsto (fun k ↦ ‖unitTent (σ k)‖) atTop (𝓝 ‖h‖) :=
      continuous_norm.continuousAt.tendsto.comp hlim
    have hnorm_eq : (fun k ↦ ‖unitTent (σ k)‖) = fun _ ↦ (1 : ℝ) := by
      ext k
      exact norm_unitTent (σ k)
    rw [hnorm_eq] at hnorm
    have hh_norm : ‖h‖ = 1 := tendsto_nhds_unique hnorm tendsto_const_nhds
    have hh_zero : h = 0 := by
      ext x
      have hev : Tendsto (fun k ↦ unitTent (σ k) x) atTop (𝓝 (h x)) :=
        (continuous_eval_const x).continuousAt.tendsto.comp hlim
      have hev0 : Tendsto (fun k ↦ unitTent (σ k) x) atTop (𝓝 0) :=
        (tendsto_unitTent_eval x).comp hσ.tendsto_atTop
      exact tendsto_nhds_unique hev hev0
    rw [hh_zero, norm_zero] at hh_norm
    exact zero_ne_one hh_norm
  exact ⟨K, hK_bd, hK_p_cpt,
    isCompact_toWeakSpace_of_isCompact_pointwiseContinuousMap hK_bd hK_p_cpt, hK_not_norm⟩

/-- Sharpness witness showing norm-boundedness cannot be dropped in Grothendieck's theorem: the
unbounded sequence `((n + 1) • unitTent n)` converges pointwise to `0` on `unitInterval`, so
`L = {0} ∪ {(n + 1) • unitTent n}` is compact in `PointwiseContinuousMap unitInterval ℝ`, yet `L`
is not norm-bounded and its image in `WeakSpace ℝ C(unitInterval, ℝ)` is not compact. -/
theorem exists_unbounded_pointwiseCompact_not_weakCompact_unitInterval :
    ∃ L : Set C(unitInterval, ℝ),
      IsCompact (PointwiseContinuousMap.ofContinuousMap '' L) ∧
        ¬ Bornology.IsBounded L ∧
        ¬ IsCompact (toWeakSpace ℝ C(unitInterval, ℝ) '' L) := by
  let spike : ℕ → C(unitInterval, ℝ) := fun n ↦ ((n : ℝ) + 1) • unitTent n
  let L : Set C(unitInterval, ℝ) := insert 0 (Set.range spike)
  have htend : Tendsto (fun n ↦ PointwiseContinuousMap.ofContinuousMap (spike n)) atTop
      (𝓝 (0 : PointwiseContinuousMap unitInterval ℝ)) := by
    rw [PointwiseContinuousMap.tendsto_iff_forall_eval]
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_unitTent_eq_zero x] with n hn
    change (0 : ℝ) = ((n : ℝ) + 1) * unitTent n x
    rw [hn, mul_zero]
  have hL_p_cpt : IsCompact (PointwiseContinuousMap.ofContinuousMap '' L) := by
    have h_eq : PointwiseContinuousMap.ofContinuousMap '' L =
        insert (0 : PointwiseContinuousMap unitInterval ℝ)
          (Set.range fun n ↦ PointwiseContinuousMap.ofContinuousMap (spike n)) := by
      ext g
      simp [L, show PointwiseContinuousMap.ofContinuousMap (0 : C(unitInterval, ℝ)) = 0 from rfl]
    rw [h_eq]
    exact htend.isCompact_insert_range
  have hL_not_bd : ¬ Bornology.IsBounded L := by
    intro hbd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hle := hC (spike N) (Or.inr (mem_range_self N))
    have hnorm : ‖spike N‖ = (N : ℝ) + 1 := by
      change ‖((N : ℝ) + 1) • unitTent N‖ = (N : ℝ) + 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_unitTent, mul_one]
    linarith
  have hL_not_weak : ¬ IsCompact (toWeakSpace ℝ C(unitInterval, ℝ) '' L) := by
    intro hcpt
    apply hL_not_bd
    simpa only [Set.preimage_image_eq _ (toWeakSpace ℝ C(unitInterval, ℝ)).injective] using
      hcpt.isBounded_toWeakSpace_preimage
  exact ⟨L, hL_p_cpt, hL_not_bd, hL_not_weak⟩

end Witnesses

end ContinuousMap
