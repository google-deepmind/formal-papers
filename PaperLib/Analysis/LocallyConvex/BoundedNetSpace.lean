module

public import PaperLib.Topology.UniformSpace.StatCauchy
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.UniformConvergence

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Spaces of Bounded Nets and Complete Statistical Subspaces

This module defines the topological vector space of von Neumann bounded nets
`PaperLib.UniformFun.boundedNetSubmodule 𝕜 D X` in a topological vector space `X` over `𝕜`
(`ℝ` or `ℂ` via `RCLike 𝕜`), endowed with the topology of uniform convergence on `D`, together
with its distinguished statistical submodules (`statCauchySubmodule`, `statConvergentSubmodule`,
`statNullSubmodule`), the uniform box neighborhoods `uniformBox`, the Minkowski gauge `netGauge`,
the extended reciprocal gauge `netRecipGauge`, equivalence of the three neighborhood bases at `0`
(together with the refutation showing `{x | netRecipGauge U x < 1}` is not a neighborhood of `0`),
continuity of scalar multiplication and Hausdorffness, completeness when `X` is complete, closedness
of the statistical subspaces, and concrete strict-inclusion examples.

## Main definitions

- `PaperLib.UniformFun.boundedNetSubmodule`: `Submodule 𝕜 (UniformFun D X)` of von Neumann bounded
  nets in `X` indexed by `D`.
- `PaperLib.UniformFun.statCauchySubmodule`, `PaperLib.UniformFun.statConvergentSubmodule`,
  `PaperLib.UniformFun.statNullSubmodule`: the linear submodules of statistically Cauchy,
  statistically convergent, and statistically null bounded nets inside
  `boundedNetSubmodule 𝕜 D X`.
- `PaperLib.UniformFun.uniformBox`, `PaperLib.UniformFun.netGauge`,
  `PaperLib.UniformFun.netRecipGauge`: uniform box neighborhoods `B_U`, Minkowski gauges
  `q_U : M → ℝ`, and extended reciprocal gauges `p_U : M → ℝ≥0∞` associated to balanced
  neighborhoods `U` of `0`.

## Main results

- `PaperLib.UniformFun.netGauge_smul`, `PaperLib.UniformFun.netRecipGauge_eq_inv`,
  `PaperLib.UniformFun.uniformBox_half_subset_netGauge_lt_one`,
  `PaperLib.UniformFun.netGauge_lt_one_eq_netRecipGauge`,
  `PaperLib.UniformFun.netGauge_lt_one_subset_uniformBox`,
  `PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_uniformBox`,
  `PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_netGauge`,
  `PaperLib.UniformFun.boundedNetSubmodule.hasBasis_nhds_zero_netRecipGauge`,
  `PaperLib.UniformFun.not_mem_netRecipGauge_lt_one_zero`: exact comparison and basis equivalence
  of `B_U`, `{q_U < 1}`, and `{p_U > 1}`, plus refutation of `{p_U < 1}`.
- `PaperLib.UniformFun.boundedNetSubmodule.instContinuousSMul`,
  `PaperLib.UniformFun.boundedNetSubmodule.instT2Space`,
  `PaperLib.UniformFun.boundedNetSubmodule.instCompleteSpace`,
  `PaperLib.UniformFun.isClosed_statCauchySubmodule`,
  `PaperLib.UniformFun.isClosed_statNullSubmodule`,
  `PaperLib.UniformFun.isClosed_statConvergentSubmodule`: TVS structure, completeness, and
  closedness of the statistical submodules.
- `PaperLib.UniformFun.statNullSubmodule_strict_inclusions`: explicit elements in
  `boundedNetSubmodule`, `statCauchySubmodule`, `statConvergentSubmodule`, and `statNullSubmodule`
  establishing the strict inclusions `M_0 ⊊ M_ct` and `M_ct ⊊ M` over `ℕ+ → ℝ`.

## References

- N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, Mass., 1966.
- N. Bourbaki, *Topological Vector Spaces, Chapters 1–5*, Springer-Verlag, Berlin, 1987.
- J. A. Fridy, *On statistical convergence*, Analysis **5** (1985), no. 4, 301–313,
  doi:10.1524/anly.1985.5.4.301.
- T. Šalát, *On statistically convergent sequences of real numbers*, Math. Slovaca **30** (1980),
  no. 2, 139–150.
- G. Di Maio and L. D. R. Kočinac, *Statistical convergence in topology*, Topology Appl. **156**
  (2008), no. 1, 28–45, doi:10.1016/j.topol.2008.01.015.
* AR. Murugan, J. Dianavinnarasi, C. Ganesa Moorthy, *Statistical convergence of nets through
  directed sets*, arXiv:1907.00777 (2019) (source licensed under CC BY 4.0).
-/

public section

open _root_.Filter _root_.Order Set
open PaperLib.Order PaperLib.Filter PaperLib.UniformSpace
open scoped Pointwise Topology Uniformity ENNReal _root_.Order PaperLib.Order

namespace PaperLib.UniformFun

/-! ### Bounded net submodule and statistical submodules -/

section Submodules

variable (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace X] [ContinuousSMul 𝕜 X]

/-- The `𝕜`-linear submodule of von Neumann bounded nets `D →ᵤ X`. -/
@[expose]
def boundedNetSubmodule [ContinuousAdd X] : Submodule 𝕜 (_root_.UniformFun D X) where
  carrier := {x : _root_.UniformFun D X |
    Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun x))}
  zero_mem' := by
    have hsub : Set.range (_root_.UniformFun.toFun (0 : _root_.UniformFun D X)) ⊆
        ({0} : Set X) := by
      rintro y ⟨α, rfl⟩
      simp
    have hsingle : Bornology.IsVonNBounded 𝕜 ({0} : Set X) := fun V hV ↦ by
      rw [absorbs_iff_norm]
      refine ⟨1, fun c _ z hz ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨0, mem_of_mem_nhds hV, smul_zero c⟩
    exact hsingle.subset hsub
  add_mem' {x y} hx hy := by
    have hsub : Set.range (_root_.UniformFun.toFun (x + y)) ⊆
        Set.range (_root_.UniformFun.toFun x) + Set.range (_root_.UniformFun.toFun y) := by
      rintro z ⟨α, rfl⟩
      exact ⟨_root_.UniformFun.toFun x α, ⟨α, rfl⟩,
        _root_.UniformFun.toFun y α, ⟨α, rfl⟩, rfl⟩
    exact (hx.add hy).subset hsub
  smul_mem' c x hx := by
    let f : X →L[𝕜] X := c • ContinuousLinearMap.id 𝕜 X
    have himg : Set.range (_root_.UniformFun.toFun (c • x)) =
        f '' Set.range (_root_.UniformFun.toFun x) := by
      ext z
      simp only [Set.mem_range, _root_.UniformFun.toFun_smul, Pi.smul_apply, Set.mem_image, f,
        smul_apply, ContinuousLinearMap.id_apply]
      exact ⟨fun ⟨α, hα⟩ ↦ ⟨_root_.UniformFun.toFun x α, ⟨α, rfl⟩, hα⟩,
        fun ⟨_, ⟨α, hy⟩, hz⟩ ↦ ⟨α, hy ▸ hz⟩⟩
    change Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun (c • x)))
    rw [himg]
    exact hx.image f

@[simp, grind =]
lemma mem_boundedNetSubmodule_iff [ContinuousAdd X] {x : _root_.UniformFun D X} :
    x ∈ boundedNetSubmodule 𝕜 D X ↔
      Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun x)) :=
  Iff.rfl

/-- Unfolding characterization for membership in `PaperLib.UniformFun.boundedNetSubmodule`. -/
lemma mem_boundedNetSubmodule_def [ContinuousAdd X] {x : _root_.UniformFun D X} :
    x ∈ boundedNetSubmodule 𝕜 D X ↔
      Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun x)) :=
  Iff.rfl

end Submodules

section TopologicalStructure

variable (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [_root_.UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]

/-- Canonical uniform space structure on `boundedNetSubmodule 𝕜 D X` induced from
`_root_.UniformFun D X`. -/
instance boundedNetSubmodule.instUniformSpace :
    _root_.UniformSpace (boundedNetSubmodule 𝕜 D X) :=
  inferInstanceAs
    (_root_.UniformSpace (↥(boundedNetSubmodule 𝕜 D X : Submodule 𝕜 (_root_.UniformFun D X))))

/-- Uniform additive group structure on `boundedNetSubmodule 𝕜 D X`. -/
instance boundedNetSubmodule.instIsUniformAddGroup :
    IsUniformAddGroup (boundedNetSubmodule 𝕜 D X) :=
  (boundedNetSubmodule 𝕜 D X).toAddSubgroup.isUniformAddGroup

/-- Continuous scalar multiplication on `boundedNetSubmodule 𝕜 D X` in the topology of uniform
convergence on `D`. -/
instance boundedNetSubmodule.instContinuousSMul : ContinuousSMul 𝕜 (boundedNetSubmodule 𝕜 D X) := by
  refine ContinuousSMul.mk ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  rw [ContinuousAt, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  have hbasis_U : (𝓝 (0 : _root_.UniformFun D X)).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X))
      fun V ↦ {f : _root_.UniformFun D X | ∀ α : D, _root_.UniformFun.toFun f α ∈ V} :=
    _root_.UniformFun.hasBasis_nhds_zero
  have hsub : _root_.Filter.Tendsto
      (fun p : 𝕜 × boundedNetSubmodule 𝕜 D X ↦
        (p.1 - a₀) • ((p.2 : _root_.UniformFun D X) - (x₀ : _root_.UniformFun D X)) +
          (a₀ • ((p.2 : _root_.UniformFun D X) - (x₀ : _root_.UniformFun D X)) +
            (p.1 - a₀) • (x₀ : _root_.UniformFun D X)))
      (𝓝 (a₀, x₀)) (𝓝 (0 : _root_.UniformFun D X)) := by
    have hbasis_bal : (𝓝 (0 : X)).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 V) id :=
      nhds_basis_balanced 𝕜 X
    have hbasis_M : (𝓝 (a₀, x₀)).HasBasis
        (fun p : ℝ × Set X ↦ 0 < p.1 ∧ p.2 ∈ 𝓝 (0 : X))
        fun p ↦ {q : 𝕜 × boundedNetSubmodule 𝕜 D X |
          dist q.1 a₀ < p.1 ∧ ∀ α : D, _root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
            _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ p.2} := by
      have h1 : (𝓝 a₀).HasBasis (fun δ : ℝ ↦ 0 < δ) fun δ ↦ {a : 𝕜 | dist a a₀ < δ} :=
        Metric.nhds_basis_ball
      have h2 : (𝓝 x₀).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X)) fun V ↦
          {y : boundedNetSubmodule 𝕜 D X | ∀ α : D,
            _root_.UniformFun.toFun (y : _root_.UniformFun D X) α -
              _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ V} := by
        rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,
          ← map_add_left_nhds_zero (x₀ : _root_.UniformFun D X)]
        have hcom : ((𝓝 (0 : _root_.UniformFun D X)).map fun f ↦ (x₀ : _root_.UniformFun D X) +
          f).HasBasis
            (fun V : Set X ↦ V ∈ 𝓝 (0 : X))
            fun V ↦ {f : _root_.UniformFun D X | ∀ α : D,
              _root_.UniformFun.toFun f α -
                _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ V} := by
          refine ((hbasis_U.map (fun f ↦ (x₀ : _root_.UniformFun D X) + f)).to_hasBasis ?_ ?_)
          · intro V hV
            refine ⟨V, hV, fun f hf ↦ ?_⟩
            exact ⟨f - (x₀ : _root_.UniformFun D X), fun α ↦ by
              simpa [_root_.UniformFun.toFun_sub] using hf α, add_sub_cancel _ _⟩
          · intro V hV
            refine ⟨V, hV, fun f hf α ↦ ?_⟩
            obtain ⟨g, hg, rfl⟩ := hf
            simpa [_root_.UniformFun.toFun_add] using hg α
        exact (hcom.comap Subtype.val).to_hasBasis
          (fun V hV ↦ ⟨V, hV, le_rfl⟩) (fun V hV ↦ ⟨V, hV, le_rfl⟩)
      exact (h1.prod_nhds h2).to_hasBasis
        (fun i hi ↦ ⟨i, hi, fun q hq ↦ ⟨hq.1, hq.2⟩⟩)
        (fun i hi ↦ ⟨i, hi, fun q hq ↦ ⟨hq.1, hq.2⟩⟩)
    rw [hbasis_M.tendsto_iff hbasis_U]
    intro U hU
    obtain ⟨V₁, hV₁, hV₁_add⟩ := exists_nhds_zero_half hU
    obtain ⟨V₂, hV₂, hV₂_add⟩ := exists_nhds_zero_half hV₁
    obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := hbasis_bal.mem_iff.mp hV₂
    have hx₀_bdd : Bornology.IsVonNBounded 𝕜
        (Set.range (_root_.UniformFun.toFun (x₀ : _root_.UniformFun D X))) :=
      x₀.property
    have hAbs : Absorbs 𝕜 V (Set.range (_root_.UniformFun.toFun (x₀ : _root_.UniformFun D X))) :=
      (Bornology.isVonNBounded_iff _).mp hx₀_bdd V hV_mem
    rw [absorbs_iff_norm] at hAbs
    obtain ⟨r₀, hr₀⟩ := hAbs
    let R : ℝ := max r₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := R⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr hR_pos
    let N : ℝ := max (‖a₀‖ + δ) 1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let N𝕜 : 𝕜 := (N : 𝕜)
    have hN𝕜_norm : ‖N𝕜‖ = N := by
      rw [RCLike.norm_ofReal, abs_of_pos hN_pos]
    have hN𝕜_ne : N𝕜 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hN𝕜_norm
      linarith
    have hW_mem : N𝕜⁻¹ • V ∈ 𝓝 (0 : X) := by
      have hmap : Continuous (fun z : X ↦ N𝕜 • z) := continuous_const_smul N𝕜
      have hpre : (fun z : X ↦ N𝕜 • z) ⁻¹' V ∈ 𝓝 (0 : X) := by
        apply hmap.continuousAt.preimage_mem_nhds
        simpa using hV_mem
      have h_eq : (fun z : X ↦ N𝕜 • z) ⁻¹' V = N𝕜⁻¹ • V := by
        ext z
        simp only [Set.mem_preimage]
        exact ⟨fun hz ↦ Set.mem_smul_set.mpr ⟨N𝕜 • z, hz, inv_smul_smul₀ hN𝕜_ne z⟩,
          fun hz ↦ by
            obtain ⟨w, hwV, hw⟩ := Set.mem_smul_set.mp hz
            rw [← hw, smul_inv_smul₀ hN𝕜_ne]
            exact hwV⟩
      exact h_eq ▸ hpre
    refine ⟨(δ, N𝕜⁻¹ • V), ⟨hδ_pos, hW_mem⟩, fun q ⟨hq₁, hq₂⟩ α ↦ ?_⟩
    have hdiff_mem : _root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
        _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ N𝕜⁻¹ • V := hq₂ α
    obtain ⟨v_α, hv_α, hv_eq⟩ := Set.mem_smul_set.mp hdiff_mem
    have hv_diff : _root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
        _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α = N𝕜⁻¹ • v_α := hv_eq.symm
    have hq₁_norm : ‖q.1 - a₀‖ < δ := by simpa [dist_eq_norm] using hq₁
    have ht₁ : ‖(q.1 - a₀) * N𝕜⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, hN𝕜_norm]
      have h1 : ‖q.1 - a₀‖ ≤ N := (hq₁_norm.le.trans (le_add_of_nonneg_left (norm_nonneg a₀))).trans
        (le_max_left _ _)
      exact (div_le_one hN_pos).mpr h1
    have ht₂ : ‖a₀ * N𝕜⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, hN𝕜_norm]
      have h1 : ‖a₀‖ ≤ N := (le_add_of_nonneg_right hδ_pos.le).trans (le_max_left _ _)
      exact (div_le_one hN_pos).mpr h1
    have hterm1 : (q.1 - a₀) • (N𝕜⁻¹ • v_α) ∈ V := by
      rw [← mul_smul]
      exact hV_bal.smul_mem ht₁ hv_α
    have hterm2 : a₀ • (N𝕜⁻¹ • v_α) ∈ V := by
      rw [← mul_smul]
      exact hV_bal.smul_mem ht₂ hv_α
    have hterm3 : (q.1 - a₀) • _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ V := by
      let R𝕜 : 𝕜 := (R : 𝕜)
      have hR𝕜_norm : ‖R𝕜‖ = R := by rw [RCLike.norm_ofReal, abs_of_pos hR_pos]
      have hsub_R : Set.range (_root_.UniformFun.toFun (x₀ : _root_.UniformFun D X)) ⊆ R𝕜 • V :=
        hr₀ R𝕜 (by rw [hR𝕜_norm]; exact le_max_left _ _)
      obtain ⟨w_α, hw_α, hw_eq⟩ := Set.mem_smul_set.mp (hsub_R ⟨α, rfl⟩)
      have ht₃ : ‖(q.1 - a₀) * R𝕜‖ ≤ 1 := by
        rw [norm_mul, hR𝕜_norm]
        have hmul : ‖q.1 - a₀‖ * R ≤ δ * R := mul_le_mul_of_nonneg_right hq₁_norm.le hR_pos.le
        have hδR : δ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
        linarith
      rw [← hw_eq, ← mul_smul]
      exact hV_bal.smul_mem ht₃ hw_α
    simp only [_root_.UniformFun.toFun_add, _root_.UniformFun.toFun_smul, Pi.add_apply,
      Pi.smul_apply,
      _root_.UniformFun.toFun_sub, Pi.sub_apply]
    have h12 : (q.1 - a₀) •
        (_root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) ∈
        V := by
      rw [hv_diff]
      exact hterm1
    have h23 : a₀ •
        (_root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) ∈
        V := by
      rw [hv_diff]
      exact hterm2
    have h12_V₁ : (q.1 - a₀) •
        (_root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) ∈
        V₁ := by
      have h0V₂ : (0 : X) ∈ V₂ := mem_of_mem_nhds hV₂
      simpa using hV₂_add _ (hV_sub h12) _ h0V₂
    have h23_sum : a₀ •
        (_root_.UniformFun.toFun (q.2 : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) +
        (q.1 - a₀) • _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α ∈ V₁ :=
      hV₂_add _ (hV_sub h23) _ (hV_sub hterm3)
    exact hV₁_add _ h12_V₁ _ h23_sum
  have hid : (fun p : 𝕜 × boundedNetSubmodule 𝕜 D X ↦
      ((p.1 • p.2 : boundedNetSubmodule 𝕜 D X) : _root_.UniformFun D X)) =
      fun p ↦ ((p.1 - a₀) • ((p.2 : _root_.UniformFun D X) - (x₀ : _root_.UniformFun D X)) +
        (a₀ • ((p.2 : _root_.UniformFun D X) - (x₀ : _root_.UniformFun D X)) +
          (p.1 - a₀) • (x₀ : _root_.UniformFun D X))) + (a₀ • (x₀ : _root_.UniformFun D X)) := by
    ext p : 1
    apply _root_.UniformFun.toFun.injective
    ext α
    change (p.1 • _root_.UniformFun.toFun (p.2 : _root_.UniformFun D X) α) =
      ((p.1 - a₀) • (_root_.UniformFun.toFun (p.2 : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) +
        (a₀ • (_root_.UniformFun.toFun (p.2 : _root_.UniformFun D X) α -
            _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α) +
          (p.1 - a₀) • _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α)) +
        a₀ • _root_.UniformFun.toFun (x₀ : _root_.UniformFun D X) α
    module
  change _root_.Filter.Tendsto (fun p : 𝕜 × boundedNetSubmodule 𝕜 D X ↦
    ((p.1 • p.2 : boundedNetSubmodule 𝕜 D X) : _root_.UniformFun D X)) (𝓝 (a₀, x₀))
    (𝓝 ((a₀ • x₀ : boundedNetSubmodule 𝕜 D X) : _root_.UniformFun D X))
  rw [hid]
  simpa using hsub.add_const (a₀ • (x₀ : _root_.UniformFun D X))

instance boundedNetSubmodule.instT2Space [T2Space X] : T2Space (boundedNetSubmodule 𝕜 D X) :=
  inferInstance

section StatisticalSubmodules

variable [Preorder D] [Order.HasFiniteIic D]

/-- The linear submodule of statistically Cauchy bounded nets in `boundedNetSubmodule 𝕜 D X`. -/
@[expose]
def statCauchySubmodule [Nonempty D] [IsDirectedOrder D] :
    Submodule 𝕜 (boundedNetSubmodule 𝕜 D X) where
  carrier := {x : boundedNetSubmodule 𝕜 D X |
    UniformSpace.IsStatCauchy (_root_.UniformFun.toFun (x : _root_.UniformFun D X))}
  zero_mem' := UniformSpace.IsStatCauchy.of_tendsto tendsto_const_nhds
  add_mem' {x y} hx hy := by
    change UniformSpace.IsStatCauchy (fun α ↦
      _root_.UniformFun.toFun (x : _root_.UniformFun D X) α +
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α)
    exact hx.add hy
  smul_mem' c x hx := by
    change UniformSpace.IsStatCauchy (fun α ↦
      c • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α)
    exact hx.const_smul c

@[simp, grind =]
lemma mem_statCauchySubmodule_iff [Nonempty D] [IsDirectedOrder D]
    {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statCauchySubmodule 𝕜 D X ↔
      UniformSpace.IsStatCauchy (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) :=
  Iff.rfl

/-- Unfolding characterization for membership in `PaperLib.UniformFun.statCauchySubmodule`. -/
lemma mem_statCauchySubmodule_def [Nonempty D] [IsDirectedOrder D]
    {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statCauchySubmodule 𝕜 D X ↔
      UniformSpace.IsStatCauchy (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) :=
  Iff.rfl

/-- The linear submodule of statistically convergent bounded nets in
`boundedNetSubmodule 𝕜 D X`. -/
@[expose]
def statConvergentSubmodule : Submodule 𝕜 (boundedNetSubmodule 𝕜 D X) where
  carrier := {x : boundedNetSubmodule 𝕜 D X |
    ∃ l : X, Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) l}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' {x y} hx hy := by
    obtain ⟨lx, hlx⟩ := hx
    obtain ⟨ly, hly⟩ := hy
    exact ⟨lx + ly, hlx.add hly⟩
  smul_mem' c x hx := by
    obtain ⟨lx, hlx⟩ := hx
    refine ⟨c • lx, ?_⟩
    have hc : Filter.TendstoStat (fun _ : D ↦ c) c := tendsto_const_nhds
    exact hc.smul hlx

@[grind =]
lemma mem_statConvergentSubmodule_iff {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statConvergentSubmodule 𝕜 D X ↔
      ∃ l : X, Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) l :=
  Iff.rfl

/-- Unfolding characterization for membership in `PaperLib.UniformFun.statConvergentSubmodule`. -/
lemma mem_statConvergentSubmodule_def {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statConvergentSubmodule 𝕜 D X ↔
      ∃ l : X, Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) l :=
  Iff.rfl

/-- The linear submodule of bounded nets statistically converging to `0` in `X`. -/
@[expose]
def statNullSubmodule : Submodule 𝕜 (boundedNetSubmodule 𝕜 D X) where
  carrier := {x : boundedNetSubmodule 𝕜 D X |
    Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) 0}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := by
    change Filter.TendstoStat (fun α ↦ _root_.UniformFun.toFun (x : _root_.UniformFun D X) α +
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α) 0
    simpa only [add_zero] using hx.add hy
  smul_mem' c x hx := by
    have hc : Filter.TendstoStat (fun _ : D ↦ c) c := tendsto_const_nhds
    change Filter.TendstoStat (fun α ↦ c • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α) 0
    simpa only [smul_zero] using hc.smul hx

@[simp, grind =]
lemma mem_statNullSubmodule_iff {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statNullSubmodule 𝕜 D X ↔
      Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) 0 :=
  Iff.rfl

/-- Unfolding characterization for membership in `PaperLib.UniformFun.statNullSubmodule`. -/
lemma mem_statNullSubmodule_def {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ statNullSubmodule 𝕜 D X ↔
      Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) 0 :=
  Iff.rfl

/-- `statNullSubmodule 𝕜 D X ≤ statConvergentSubmodule 𝕜 D X`. -/
lemma statNullSubmodule_le_statConvergentSubmodule :
    statNullSubmodule 𝕜 D X ≤ statConvergentSubmodule 𝕜 D X :=
  fun _ hx ↦ ⟨0, hx⟩

/-- `statConvergentSubmodule 𝕜 D X ≤ statCauchySubmodule 𝕜 D X`. -/
lemma statConvergentSubmodule_le_statCauchySubmodule [Nonempty D] [IsDirectedOrder D] :
    statConvergentSubmodule 𝕜 D X ≤ statCauchySubmodule 𝕜 D X :=
  fun _ ⟨_, hl⟩ ↦ hl.isStatCauchy

end StatisticalSubmodules

end TopologicalStructure

/-! ### Uniform boxes, Minkowski gauges, reciprocal gauges, and neighborhood bases -/

section GaugesAndBases

variable (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [_root_.UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]

/-- Uniform box neighborhood `B_U := {x ∈ M | ∀ α, x α ∈ U}` in
`boundedNetSubmodule 𝕜 D X`. -/
@[expose]
def uniformBox (U : Set X) : Set (boundedNetSubmodule 𝕜 D X) :=
  {x : boundedNetSubmodule 𝕜 D X | ∀ α : D,
    _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U}

/-- Unfolding characterization for `PaperLib.UniformFun.uniformBox`. -/
@[grind =]
lemma mem_uniformBox_iff {U : Set X} {x : boundedNetSubmodule 𝕜 D X} :
    x ∈ uniformBox 𝕜 D X U ↔ ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U :=
  Iff.rfl

/-- Unfolding definition of `PaperLib.UniformFun.uniformBox`. -/
lemma uniformBox_def (U : Set X) :
    uniformBox 𝕜 D X U =
      {x : boundedNetSubmodule 𝕜 D X | ∀ α : D,
        _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U} :=
  rfl

/-- Minkowski gauge `q_U(x) := inf {r > 0 | ∀ α, x α ∈ r • U}` on
`boundedNetSubmodule 𝕜 D X`. -/
@[expose]
noncomputable def netGauge (U : Set X) (x : boundedNetSubmodule 𝕜 D X) : ℝ :=
  sInf {r : ℝ | 0 < r ∧
    ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U}

/-- Unfolding formula for `PaperLib.UniformFun.netGauge`. -/
lemma netGauge_def (U : Set X) (x : boundedNetSubmodule 𝕜 D X) :
    netGauge 𝕜 D X U x =
      sInf {r : ℝ | 0 < r ∧
        ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U} :=
  rfl

/-- Extended reciprocal gauge `p_U(x) := sup {λ ≥ 0 | ∀ α, λ • x α ∈ U}` in `ℝ≥0∞` on
`boundedNetSubmodule 𝕜 D X`. -/
@[expose]
noncomputable def netRecipGauge (U : Set X) (x : boundedNetSubmodule 𝕜 D X) : ℝ≥0∞ :=
  ⨆ r ∈ {r : ℝ | 0 ≤ r ∧
    ∀ α : D, (r : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U},
    ENNReal.ofReal r

/-- Unfolding formula for `PaperLib.UniformFun.netRecipGauge`. -/
lemma netRecipGauge_def (U : Set X) (x : boundedNetSubmodule 𝕜 D X) :
    netRecipGauge 𝕜 D X U x =
      ⨆ r ∈ {r : ℝ | 0 ≤ r ∧
        ∀ α : D, (r : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U},
        ENNReal.ofReal r :=
  rfl

variable {𝕜 D X}

private lemma netGauge_set_nonempty {U : Set X} (hU : U ∈ 𝓝 (0 : X))
    (x : boundedNetSubmodule 𝕜 D X) :
    {r : ℝ | 0 < r ∧
      ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U}.Nonempty := by
  have hx_bdd : Bornology.IsVonNBounded 𝕜
      (Set.range (_root_.UniformFun.toFun (x : _root_.UniformFun D X))) :=
    x.property
  have hAbs : Absorbs 𝕜 U (Set.range (_root_.UniformFun.toFun (x : _root_.UniformFun D X))) :=
    (Bornology.isVonNBounded_iff _).mp hx_bdd U hU
  rw [absorbs_iff_norm] at hAbs
  obtain ⟨r₀, hr₀⟩ := hAbs
  let r : ℝ := max r₀ 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r, hr_pos, fun α ↦ ?_⟩
  have hrk : r₀ ≤ ‖(r : 𝕜)‖ := by
    rw [RCLike.norm_ofReal, abs_of_pos hr_pos]
    exact le_max_left _ _
  exact hr₀ (r : 𝕜) hrk ⟨α, rfl⟩

/-- Nonnegativity of `PaperLib.UniformFun.netGauge`. -/
lemma netGauge_nonneg {U : Set X} (x : boundedNetSubmodule 𝕜 D X) :
    0 ≤ netGauge 𝕜 D X U x := by
  rw [netGauge_def]
  exact Real.sInf_nonneg fun r hr ↦ hr.1.le

/-- `PaperLib.UniformFun.netGauge U 0 = 0` whenever `U ∈ 𝓝 0`. -/
@[simp]
lemma netGauge_zero {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    netGauge 𝕜 D X U 0 = 0 := by
  refine le_antisymm ?_ (netGauge_nonneg 0)
  rw [netGauge_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have h0U : (0 : X) ∈ U := mem_of_mem_nhds hU
  refine csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ ⟨hε, fun α ↦ ?_⟩
  refine ⟨0, h0U, ?_⟩
  simp

private lemma netGauge_lt_one_mem {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U)
    {x : boundedNetSubmodule 𝕜 D X} (hx : netGauge 𝕜 D X U x < 1) :
    x ∈ uniformBox 𝕜 D X U := by
  have hne := netGauge_set_nonempty hU x
  have hbdd : BddBelow {r : ℝ | 0 < r ∧ ∀ α : D,
      _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U} :=
    ⟨0, fun r hr ↦ hr.1.le⟩
  obtain ⟨r, ⟨hr0, hr_mem⟩, hr1⟩ :=
    (csInf_lt_iff hbdd hne).mp (by simpa [netGauge_def] using hx)
  intro α
  obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp (hr_mem α)
  rw [← hw]
  have hnr : ‖(r : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos hr0]
    exact hr1.le
  exact hUbal.smul_mem hnr hwU

/-- Positive absolute homogeneity of `PaperLib.UniformFun.netGauge`:
`netGauge 𝕜 D X U (c • x) = ‖c‖ * netGauge 𝕜 D X U x`. -/
lemma netGauge_smul {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) (c : 𝕜)
    (x : boundedNetSubmodule 𝕜 D X) :
    netGauge 𝕜 D X U (c • x) = ‖c‖ * netGauge 𝕜 D X U x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [netGauge_zero hU]
  have hnc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hset_eq :
      {r : ℝ | 0 < r ∧ ∀ α : D,
        _root_.UniformFun.toFun
          ((c • x : boundedNetSubmodule 𝕜 D X) : _root_.UniformFun D X) α ∈ (r : 𝕜) • U} =
      ‖c‖ •
        {r : ℝ | 0 < r ∧ ∀ α : D,
          _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U} := by
    obtain ⟨u, hu_norm, hu_eq⟩ := RCLike.exists_norm_eq_mul_self c
    have hcu : ‖c⁻¹ * (‖c‖ : 𝕜)‖ = 1 := by
      have hc_eq : (‖c‖ : 𝕜) * c⁻¹ = u := by
        calc
          (‖c‖ : 𝕜) * c⁻¹ = (u * c) * c⁻¹ := by rw [hu_eq]
          _ = u := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
      have hcomm : c⁻¹ * (‖c‖ : 𝕜) = (‖c‖ : 𝕜) * c⁻¹ := mul_comm _ _
      rw [hcomm, hc_eq, hu_norm]
    have heq_unit : ‖c * ((‖c‖ : 𝕜))⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnc_pos, mul_inv_cancel₀ hnc_pos.ne']
    have hu_mem : ∀ {r : ℝ} (_ : 0 < r) {z : X},
        c • z ∈ (r : 𝕜) • U ↔ z ∈ ((r / ‖c‖ : ℝ) : 𝕜) • U := by
      intro r _ z
      constructor
      · intro hz
        obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp hz
        refine Set.mem_smul_set.mpr ⟨(c⁻¹ * (‖c‖ : 𝕜)) • w, hUbal.smul_mem hcu.le hwU, ?_⟩
        have hmul : ((r / ‖c‖ : ℝ) : 𝕜) * (c⁻¹ * (‖c‖ : 𝕜)) = c⁻¹ * (r : 𝕜) := by
          rw [RCLike.ofReal_div]
          have hnc_k : (‖c‖ : 𝕜) ≠ 0 := by exact_mod_cast hnc_pos.ne'
          field_simp [hc, hnc_k]
        calc
          ((r / ‖c‖ : ℝ) : 𝕜) • ((c⁻¹ * (‖c‖ : 𝕜)) • w)
              = (((r / ‖c‖ : ℝ) : 𝕜) * (c⁻¹ * (‖c‖ : 𝕜))) • w := by rw [smul_smul]
          _ = (c⁻¹ * (r : 𝕜)) • w := by rw [hmul]
          _ = c⁻¹ • ((r : 𝕜) • w) := by rw [mul_smul]
          _ = c⁻¹ • (c • z) := by rw [hw]
          _ = z := inv_smul_smul₀ hc z
      · intro hz
        obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp hz
        refine Set.mem_smul_set.mpr ⟨(c * (‖c‖ : 𝕜)⁻¹) • w,
          hUbal.smul_mem heq_unit.le hwU, ?_⟩
        have hmul : (r : 𝕜) * (c * (‖c‖ : 𝕜)⁻¹) = c * ((r / ‖c‖ : ℝ) : 𝕜) := by
          rw [RCLike.ofReal_div]
          ring
        calc
          (r : 𝕜) • ((c * (‖c‖ : 𝕜)⁻¹) • w)
              = ((r : 𝕜) * (c * (‖c‖ : 𝕜)⁻¹)) • w := by rw [smul_smul]
          _ = (c * ((r / ‖c‖ : ℝ) : 𝕜)) • w := by rw [hmul]
          _ = c • (((r / ‖c‖ : ℝ) : 𝕜) • w) := by rw [mul_smul]
          _ = c • z := by rw [hw]
    ext r
    simp only [Set.mem_ofPred_eq]
    rw [Set.mem_smul_set]
    simp only [Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨hr, hα⟩
      refine ⟨r / ‖c‖, ⟨div_pos hr hnc_pos, fun α ↦ (hu_mem hr).mp ?_⟩,
        mul_div_cancel₀ r hnc_pos.ne'⟩
      simpa [_root_.UniformFun.toFun_smul] using hα α
    · rintro ⟨s, ⟨hs, hα⟩, rfl⟩
      refine ⟨mul_pos hnc_pos hs, fun α ↦ ?_⟩
      change c • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ ((‖c‖ * s : ℝ) : 𝕜) • U
      rw [hu_mem (mul_pos hnc_pos hs)]
      simpa only [mul_div_cancel_left₀ s hnc_pos.ne'] using hα α
  rw [netGauge_def, hset_eq, Real.sInf_smul_of_nonneg hnc_pos.le]
  rfl

/-- `PaperLib.UniformFun.netGauge U x` is the reciprocal of `PaperLib.UniformFun.netRecipGauge U x`,
i.e., `netRecipGauge 𝕜 D X U x = (ENNReal.ofReal (netGauge 𝕜 D X U x))⁻¹` in `ℝ≥0∞`. -/
theorem netRecipGauge_eq_inv {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U)
    (x : boundedNetSubmodule 𝕜 D X) :
    netRecipGauge 𝕜 D X U x = (ENNReal.ofReal (netGauge 𝕜 D X U x))⁻¹ := by
  let S : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U}
  have hne : S.Nonempty := netGauge_set_nonempty hU x
  have hbdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.le⟩
  have hmem_inv : ∀ {μ : ℝ} (_ : 0 < μ),
      (∀ α : D, (μ : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U) ↔
        ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ ((μ⁻¹ : ℝ) : 𝕜) • U := by
    intro μ hμ
    have hμk_ne : (μ : 𝕜) ≠ 0 := by exact_mod_cast hμ.ne'
    refine forall_congr' fun α ↦ ?_
    constructor
    · intro h
      refine Set.mem_smul_set.mpr ⟨(μ : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α,
        h, ?_⟩
      rw [← mul_smul, RCLike.ofReal_inv, inv_mul_cancel₀ hμk_ne, one_smul]
    · intro h
      obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp h
      rw [← hw, ← mul_smul, RCLike.ofReal_inv, mul_inv_cancel₀ hμk_ne, one_smul]
      exact hwU
  have hup : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₁ ∈ S → r₂ ∈ S := by
    intro r₁ r₂ hr₁ hr₁₂ hr₁_mem
    refine ⟨hr₁.trans_le hr₁₂, fun α ↦ ?_⟩
    have hnorm : ‖(r₁ : 𝕜)‖ ≤ ‖(r₂ : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hr₁, abs_of_pos (hr₁.trans_le hr₁₂)]
      exact hr₁₂
    exact hUbal.smul_mono hnorm (hr₁_mem.2 α)
  rcases eq_or_lt_of_le (netGauge_nonneg (U := U) x) with hq0 | hq_pos
  · rw [← hq0, ENNReal.ofReal_zero, ENNReal.inv_zero, netRecipGauge_def]
    by_contra hne_top
    have hlt : (⨆ r ∈ {r : ℝ | 0 ≤ r ∧ ∀ α : D,
        (r : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U},
          ENNReal.ofReal r) < ⊤ :=
      lt_top_iff_ne_top.mpr hne_top
    obtain ⟨M, _, hM_lt, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    let Mpos : ℝ := max M 1
    have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hq_lt : netGauge 𝕜 D X U x < Mpos⁻¹ := by
      rw [← hq0]
      exact inv_pos.mpr hMpos
    obtain ⟨r, ⟨hr_pos, hr_mem⟩, hr_lt⟩ :=
      (csInf_lt_iff hbdd hne).mp (by simpa [netGauge_def] using hq_lt)
    have hμ_mem : ∀ α : D,
      ((r⁻¹ : ℝ) : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U :=
      (hmem_inv (inv_pos.mpr hr_pos)).mpr (by simpa [RCLike.ofReal_inv, inv_inv] using hr_mem)
    have hle_sup : ENNReal.ofReal r⁻¹ ≤ ⨆ s ∈ {s : ℝ | 0 ≤ s ∧ ∀ α : D,
        (s : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U}, ENNReal.ofReal s :=
      le_iSup_of_le r⁻¹ (le_iSup_of_le ⟨(inv_pos.mpr hr_pos).le, hμ_mem⟩ le_rfl)
    have hM_le_rinv : M ≤ r⁻¹ := by
      have h1 : Mpos < r⁻¹ := (lt_inv_comm₀ hr_pos hMpos).mp hr_lt
      exact (le_max_left M 1).trans h1.le
    have hM_le_sup : ENNReal.ofReal M ≤ ENNReal.ofReal r⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr hr_pos).le).mpr hM_le_rinv
    exact not_lt_of_ge (hM_le_sup.trans hle_sup) hM_lt
  · rw [← ENNReal.ofReal_inv_of_pos hq_pos, netRecipGauge_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun r ⟨hr0, hr_mem⟩ ↦ ?_
      rcases eq_or_lt_of_le hr0 with rfl | hr_pos
      · simp
      · have hrinv_mem : r⁻¹ ∈ S := ⟨inv_pos.mpr hr_pos, (hmem_inv hr_pos).mp hr_mem⟩
        have hq_le : netGauge 𝕜 D X U x ≤ r⁻¹ := by
          rw [netGauge_def]
          exact csInf_le hbdd hrinv_mem
        have hr_le : r ≤ (netGauge 𝕜 D X U x)⁻¹ := (le_inv_comm₀ hq_pos hr_pos).mp hq_le
        exact (ENNReal.ofReal_le_ofReal_iff (inv_pos.mpr hq_pos).le).mpr hr_le
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := hε
      by_cases hlt_eps : (netGauge 𝕜 D X U x)⁻¹ ≤ (ε : ℝ)
      · have hle_coe : ENNReal.ofReal (netGauge 𝕜 D X U x)⁻¹ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_le_ofReal_iff hε_pos.le).mpr hlt_eps
        exact hle_coe.trans (le_add_self)
      · push Not at hlt_eps
        let t : ℝ := (netGauge 𝕜 D X U x)⁻¹ - (ε : ℝ)
        have ht_pos : 0 < t := sub_pos.mpr hlt_eps
        have hq_lt_tinv : netGauge 𝕜 D X U x < t⁻¹ := by
          have ht_lt : t < (netGauge 𝕜 D X U x)⁻¹ := sub_lt_self _ hε_pos
          exact (lt_inv_comm₀ ht_pos hq_pos).mp ht_lt
        obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff hbdd hne).mp
          (by simpa [netGauge_def] using hq_lt_tinv)
        have htinv_mem : t⁻¹ ∈ S := hup hr_mem.1 hr_lt.le hr_mem
        have hμ_mem : ∀ α : D,
          ((t : ℝ) : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U :=
          (hmem_inv ht_pos).mpr (by simpa [RCLike.ofReal_inv, inv_inv] using htinv_mem.2)
        have ht_le_sup : ENNReal.ofReal t ≤ ⨆ s ∈ {s : ℝ | 0 ≤ s ∧ ∀ α : D,
            (s : 𝕜) • _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ U},
              ENNReal.ofReal s :=
          le_iSup_of_le t (le_iSup_of_le ⟨ht_pos.le, hμ_mem⟩ le_rfl)
        have hinv_le : (netGauge 𝕜 D X U x)⁻¹ ≤ t + (ε : ℝ) := by
          dsimp [t]
          linarith
        have h_add : ENNReal.ofReal (netGauge 𝕜 D X U x)⁻¹ ≤ ENNReal.ofReal t + (ε : ℝ≥0∞) := by
          calc
            ENNReal.ofReal (netGauge 𝕜 D X U x)⁻¹ ≤ ENNReal.ofReal (t + (ε : ℝ)) :=
              (ENNReal.ofReal_le_ofReal_iff (add_pos ht_pos hε_pos).le).mpr hinv_le
            _ = ENNReal.ofReal t + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_add ht_pos.le hε_pos.le
            _ = ENNReal.ofReal t + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
        exact h_add.trans (add_le_add_left ht_le_sup (ε : ℝ≥0∞))

/-- `B_{(1/2) • U} ⊆ {x ∈ M | q_U(x) < 1}`. -/
theorem uniformBox_half_subset_netGauge_lt_one (U : Set X) :
    uniformBox 𝕜 D X (((2⁻¹ : ℝ) : 𝕜) • U) ⊆
      {x : boundedNetSubmodule 𝕜 D X | netGauge 𝕜 D X U x < 1} := by
  intro x hx
  have hmem : (1 / 2 : ℝ) ∈
      {r : ℝ | 0 < r ∧
        ∀ α : D, _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ (r : 𝕜) • U} :=
    ⟨by norm_num, fun α ↦ by simpa [one_div] using hx α⟩
  have hle : netGauge 𝕜 D X U x ≤ (1 / 2 : ℝ) :=
    csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ hmem
  exact lt_of_le_of_lt hle (by norm_num)

/-- `{x ∈ M | q_U(x) < 1} = {x ∈ M | 1 < p_U(x)}` whenever `U ∈ 𝓝 0` is balanced. -/
theorem netGauge_lt_one_eq_netRecipGauge {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    {x : boundedNetSubmodule 𝕜 D X | netGauge 𝕜 D X U x < 1} =
      {x : boundedNetSubmodule 𝕜 D X | (1 : ℝ≥0∞) < netRecipGauge 𝕜 D X U x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [netRecipGauge_eq_inv hU hUbal, ENNReal.one_lt_inv, ENNReal.ofReal_lt_one]

/-- `{x ∈ M | q_U(x) < 1} ⊆ B_U` whenever `U ∈ 𝓝 0` is balanced. -/
theorem netGauge_lt_one_subset_uniformBox {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    {x : boundedNetSubmodule 𝕜 D X | netGauge 𝕜 D X U x < 1} ⊆ uniformBox 𝕜 D X U :=
  fun _ hx ↦ netGauge_lt_one_mem hU hUbal hx

omit [IsUniformAddGroup X] in
private lemma nhds_mem_inv_two_smul {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    ((2⁻¹ : ℝ) : 𝕜) • U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 (((2⁻¹ : ℝ) : 𝕜) • U) := by
  let c : 𝕜 := ((2⁻¹ : ℝ) : 𝕜)
  have hc_ne : c ≠ 0 := by
    have h2 : c = (2 : 𝕜)⁻¹ := by
      dsimp [c]
      rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat]
    rw [h2]
    exact inv_ne_zero two_ne_zero
  constructor
  · have hmap : Continuous (fun z : X ↦ (2 : 𝕜) • z) := continuous_const_smul (2 : 𝕜)
    have hpre : (fun z : X ↦ (2 : 𝕜) • z) ⁻¹' U ∈ 𝓝 (0 : X) := by
      apply hmap.continuousAt.preimage_mem_nhds
      simpa using hU
    have h_eq : (fun z : X ↦ (2 : 𝕜) • z) ⁻¹' U = c • U := by
      ext z
      simp only [Set.mem_preimage]
      have hc2 : (2 : 𝕜) = c⁻¹ := by
        dsimp [c]
        rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat, inv_inv]
      rw [hc2]
      exact ⟨fun hz ↦ Set.mem_smul_set.mpr ⟨c⁻¹ • z, hz, smul_inv_smul₀ hc_ne z⟩,
        fun hz ↦ by
          obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp hz
          rw [← hw, inv_smul_smul₀ hc_ne]
          exact hwU⟩
    exact h_eq ▸ hpre
  · exact hUbal.smul c

variable (𝕜 D X)

/-- Basis of neighborhoods of `0` in `boundedNetSubmodule 𝕜 D X` given by uniform boxes `B_U`
over balanced neighborhoods `U` of `0` in `X`. -/
theorem boundedNetSubmodule.hasBasis_nhds_zero_uniformBox :
    (𝓝 (0 : boundedNetSubmodule 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U) (uniformBox 𝕜 D X) := by
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap, Submodule.coe_zero]
  have h1 : (𝓝 (0 : _root_.UniformFun D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
      fun U ↦ {f : _root_.UniformFun D X | ∀ α : D, _root_.UniformFun.toFun f α ∈ U} := by
    refine _root_.UniformFun.hasBasis_nhds_zero.to_hasBasis ?_ ?_
    · intro V hV
      obtain ⟨U, hU, hUV⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hV
      exact ⟨U, hU, fun f hf α ↦ hUV (hf α)⟩
    · intro U hU
      exact ⟨U, hU.1, le_rfl⟩
  have h2 := h1.comap (Subtype.val : boundedNetSubmodule 𝕜 D X → _root_.UniformFun D X)
  exact h2.to_hasBasis
    (fun U hU ↦ ⟨U, hU, fun x hx ↦ hx⟩)
    (fun U hU ↦ ⟨U, hU, fun x hx ↦ hx⟩)

/-- Basis of neighborhoods of `0` in `boundedNetSubmodule 𝕜 D X` given by Minkowski gauge sublevel
sets `{x | netGauge 𝕜 D X U x < 1}` over balanced neighborhoods `U` of `0`. -/
theorem boundedNetSubmodule.hasBasis_nhds_zero_netGauge :
    (𝓝 (0 : boundedNetSubmodule 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
      fun U ↦ {x : boundedNetSubmodule 𝕜 D X | netGauge 𝕜 D X U x < 1} := by
  refine (boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X).to_hasBasis ?_ ?_
  · intro U ⟨hU, hUbal⟩
    exact ⟨U, ⟨hU, hUbal⟩, netGauge_lt_one_subset_uniformBox hU hUbal⟩
  · intro U ⟨hU, hUbal⟩
    exact ⟨((2⁻¹ : ℝ) : 𝕜) • U, nhds_mem_inv_two_smul hU hUbal,
      uniformBox_half_subset_netGauge_lt_one U⟩

/-- Basis of neighborhoods of `0` in `boundedNetSubmodule 𝕜 D X` given by extended reciprocal gauge
superlevel sets `{x | 1 < netRecipGauge 𝕜 D X U x}` over balanced neighborhoods `U` of `0`. -/
theorem boundedNetSubmodule.hasBasis_nhds_zero_netRecipGauge :
    (𝓝 (0 : boundedNetSubmodule 𝕜 D X)).HasBasis
      (fun U : Set X ↦ U ∈ 𝓝 (0 : X) ∧ Balanced 𝕜 U)
      fun U ↦ {x : boundedNetSubmodule 𝕜 D X | (1 : ℝ≥0∞) < netRecipGauge 𝕜 D X U x} := by
  refine (boundedNetSubmodule.hasBasis_nhds_zero_netGauge 𝕜 D X).to_hasBasis ?_ ?_
  · intro U ⟨hU, hUbal⟩
    refine ⟨U, ⟨hU, hUbal⟩, ?_⟩
    rw [netGauge_lt_one_eq_netRecipGauge hU hUbal]
  · intro U ⟨hU, hUbal⟩
    refine ⟨U, ⟨hU, hUbal⟩, ?_⟩
    rw [netGauge_lt_one_eq_netRecipGauge hU hUbal]

variable {𝕜 D X}

/-- Refutation showing that `{x | netRecipGauge U x < 1}` is never a neighborhood of `0` (indeed
`0` does not belong to it since `netRecipGauge U 0 = ⊤`). -/
theorem not_mem_netRecipGauge_lt_one_zero {U : Set X} (hU : U ∈ 𝓝 (0 : X)) (hUbal : Balanced 𝕜 U) :
    netRecipGauge 𝕜 D X U 0 = ⊤ ∧
      (0 : boundedNetSubmodule 𝕜 D X) ∉
        {x : boundedNetSubmodule 𝕜 D X | netRecipGauge 𝕜 D X U x < 1} ∧
      {x : boundedNetSubmodule 𝕜 D X | netRecipGauge 𝕜 D X U x < 1} ∉
        𝓝 (0 : boundedNetSubmodule 𝕜 D X) := by
  have htop : netRecipGauge 𝕜 D X U 0 = ⊤ := by
    rw [netRecipGauge_eq_inv hU hUbal, netGauge_zero hU, ENNReal.ofReal_zero, ENNReal.inv_zero]
  have hnot : (0 : boundedNetSubmodule 𝕜 D X) ∉
      {x : boundedNetSubmodule 𝕜 D X | netRecipGauge 𝕜 D X U x < 1} := by
    simp [htop]
  exact ⟨htop, hnot, fun hnhds ↦ hnot (mem_of_mem_nhds hnhds)⟩

end GaugesAndBases

/-! ### Completeness and closedness of statistical subspaces -/

section CompletenessAndClosedness

variable (𝕜 D X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [_root_.UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul 𝕜 X]

/-- Completeness of `boundedNetSubmodule 𝕜 D X` when `X` is complete. -/
instance boundedNetSubmodule.instCompleteSpace [CompleteSpace X] :
    CompleteSpace (boundedNetSubmodule 𝕜 D X) := by
  have hclosed : IsClosed ((boundedNetSubmodule 𝕜 D X : Submodule 𝕜 (_root_.UniformFun D X)) :
      Set (_root_.UniformFun D X)) := by
    rw [isClosed_iff_nhds]
    intro x hx_nhds
    change Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun x))
    rw [Bornology.isVonNBounded_iff]
    intro U hU
    obtain ⟨V₁, hV₁, hV₁_add⟩ := exists_nhds_zero_half hU
    obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hV₁
    have hW_nhds : {f : _root_.UniformFun D X | ∀ α : D, _root_.UniformFun.toFun f α ∈ V} ∈
        𝓝 (0 : _root_.UniformFun D X) :=
      _root_.UniformFun.hasBasis_nhds_zero.mem_of_mem hV_mem
    have hWx : {f : _root_.UniformFun D X | ∀ α : D,
        _root_.UniformFun.toFun f α - _root_.UniformFun.toFun x α ∈ V} ∈ 𝓝 x := by
      rw [← map_add_left_nhds_zero x, _root_.Filter.mem_map]
      refine _root_.Filter.mem_of_superset hW_nhds fun g hg α ↦ ?_
      simpa [_root_.UniformFun.toFun_add] using hg α
    obtain ⟨y, hyW, hyM⟩ := hx_nhds _ hWx
    have hy_bdd : Bornology.IsVonNBounded 𝕜 (Set.range (_root_.UniformFun.toFun y)) := hyM
    have hAbs : Absorbs 𝕜 V (Set.range (_root_.UniformFun.toFun y)) :=
      (Bornology.isVonNBounded_iff _).mp hy_bdd V hV_mem
    rw [absorbs_iff_norm] at hAbs ⊢
    obtain ⟨r₀, hr₀⟩ := hAbs
    refine ⟨max r₀ 1, fun c hc z hz ↦ ?_⟩
    obtain ⟨α, rfl⟩ := hz
    have hy_in : _root_.UniformFun.toFun y α ∈ c • V :=
      hr₀ c (le_trans (le_max_left _ _) hc) ⟨α, rfl⟩
    have hdiff_in : _root_.UniformFun.toFun x α - _root_.UniformFun.toFun y α ∈ c • V := by
      have h1 : _root_.UniformFun.toFun y α - _root_.UniformFun.toFun x α ∈ V := hyW α
      have hneg : _root_.UniformFun.toFun x α - _root_.UniformFun.toFun y α ∈ V := by
        have h := hV_bal.neg_mem_iff.mpr h1
        simpa [neg_sub] using h
      have hnorm1 : ‖(1 : 𝕜)‖ ≤ ‖c‖ := by
        rw [norm_one]
        exact le_trans (le_max_right r₀ 1) hc
      exact hV_bal.smul_mono hnorm1 (by simpa [one_smul] using hneg)
    obtain ⟨w₁, hw₁V, hw₁⟩ := Set.mem_smul_set.mp hy_in
    obtain ⟨w₂, hw₂V, hw₂⟩ := Set.mem_smul_set.mp hdiff_in
    refine Set.mem_smul_set.mpr ⟨w₁ + w₂, hV₁_add _ (hV_sub hw₁V) _ (hV_sub hw₂V), ?_⟩
    rw [smul_add, hw₁, hw₂, add_sub_cancel]
  exact hclosed.completeSpace_coe

variable {𝕜 D X}

section ClosedSubmodules

variable [Preorder D] [Order.HasFiniteIic D]

/-- `statCauchySubmodule 𝕜 D X` is a closed linear subspace of `boundedNetSubmodule 𝕜 D X`. -/
theorem isClosed_statCauchySubmodule [Nonempty D] [IsDirectedOrder D] :
    IsClosed (statCauchySubmodule 𝕜 D X : Set (boundedNetSubmodule 𝕜 D X)) := by
  rw [isClosed_iff_nhds]
  intro x hx_nhds U hU
  obtain ⟨V₁, hV₁, _, hV₁_comp⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨V₂, hV₂, hV₂sym, hV₂_comp⟩ := comp_symm_mem_uniformity_sets hV₁
  obtain ⟨W, hW_mem, hW_sub⟩ :=
    (𝓝 (0 : X)).basis_sets.uniformity_of_nhds_zero_swapped.mem_iff.mp hV₂
  obtain ⟨Wbal, ⟨hWbal_mem, hWbal_bal⟩, hWbal_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hW_mem
  have hB_mem : uniformBox 𝕜 D X Wbal ∈ 𝓝 (0 : boundedNetSubmodule 𝕜 D X) :=
    (boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X).mem_of_mem ⟨hWbal_mem, hWbal_bal⟩
  have hNx : {y : boundedNetSubmodule 𝕜 D X | y - x ∈ uniformBox 𝕜 D X Wbal} ∈ 𝓝 x := by
    rw [← map_add_left_nhds_zero x, _root_.Filter.mem_map]
    refine _root_.Filter.mem_of_superset hB_mem fun g hg ↦ ?_
    simpa [sub_eq_add_neg, add_sub_cancel_left] using hg
  obtain ⟨y, hyN, hyC⟩ := hx_nhds _ hNx
  have hyC' : UniformSpace.IsStatCauchy (_root_.UniformFun.toFun (y : _root_.UniformFun D X)) := hyC
  obtain ⟨γ, hγ⟩ := hyC' V₂ hV₂
  refine ⟨γ, hγ.mono_zero fun α ⟨hγα, hαnot⟩ ↦ ⟨hγα, fun hnot ↦ hαnot ?_⟩⟩
  have hxy_α : (_root_.UniformFun.toFun (x : _root_.UniformFun D X) α,
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α) ∈ V₂ := by
    apply hV₂sym.symm
    apply hW_sub
    apply hWbal_sub
    simpa [_root_.UniformFun.toFun_sub] using hyN α
  have hyx_γ : (_root_.UniformFun.toFun (y : _root_.UniformFun D X) γ,
      _root_.UniformFun.toFun (x : _root_.UniformFun D X) γ) ∈ V₂ := by
    apply hW_sub
    apply hWbal_sub
    simpa [_root_.UniformFun.toFun_sub] using hyN γ
  have h12 : (_root_.UniformFun.toFun (x : _root_.UniformFun D X) α,
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) γ) ∈ V₁ :=
    hV₂_comp (SetRel.prodMk_mem_comp hxy_α hnot)
  have h34 : (_root_.UniformFun.toFun (y : _root_.UniformFun D X) γ,
      _root_.UniformFun.toFun (x : _root_.UniformFun D X) γ) ∈ V₁ :=
    hV₂_comp (SetRel.prodMk_mem_comp (refl_mem_uniformity hV₂) hyx_γ)
  exact hV₁_comp (SetRel.prodMk_mem_comp h12 h34)

/-- `statNullSubmodule 𝕜 D X` is a closed linear subspace of `boundedNetSubmodule 𝕜 D X`. -/
theorem isClosed_statNullSubmodule :
    IsClosed (statNullSubmodule 𝕜 D X : Set (boundedNetSubmodule 𝕜 D X)) := by
  rw [isClosed_iff_nhds]
  intro x hx_nhds
  change Filter.TendstoStat (_root_.UniformFun.toFun (x : _root_.UniformFun D X)) 0
  rw [Filter.tendstoStat_iff_forall_nhds]
  intro U hU
  obtain ⟨V₁, hV₁, hV₁_add⟩ := exists_nhds_zero_half hU
  obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hV₁
  have hB_mem : uniformBox 𝕜 D X V ∈ 𝓝 (0 : boundedNetSubmodule 𝕜 D X) :=
    (boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X).mem_of_mem ⟨hV_mem, hV_bal⟩
  have hNx : {y : boundedNetSubmodule 𝕜 D X | y - x ∈ uniformBox 𝕜 D X V} ∈ 𝓝 x := by
    rw [← map_add_left_nhds_zero x, _root_.Filter.mem_map]
    refine _root_.Filter.mem_of_superset hB_mem fun g hg ↦ ?_
    simpa [sub_eq_add_neg, add_sub_cancel_left] using hg
  obtain ⟨y, hyN, hy0⟩ := hx_nhds _ hNx
  have hy0_V : Order.HasAsymptoticDensity D
      {α : D | _root_.UniformFun.toFun (y : _root_.UniformFun D X) α ∉ V} 0 :=
    (Filter.tendstoStat_iff_forall_nhds _ 0).mp hy0 V hV_mem
  refine hy0_V.mono_zero fun α hαnot hnot ↦ hαnot ?_
  have hdiff : _root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α ∈ V := by
    have h1 := hyN α
    have h2 := hV_bal.neg_mem_iff.mpr h1
    simpa [_root_.UniformFun.toFun_sub, neg_sub] using h2
  have hsum := hV₁_add _ (hV_sub hdiff) _ (hV_sub hnot)
  simpa [sub_add_cancel] using hsum

/-- When `X` is complete, `statConvergentSubmodule 𝕜 D X` is a closed linear subspace of
`boundedNetSubmodule 𝕜 D X`. -/
theorem isClosed_statConvergentSubmodule [Nonempty D] [IsDirectedOrder D] [CompleteSpace X] :
    IsClosed (statConvergentSubmodule 𝕜 D X : Set (boundedNetSubmodule 𝕜 D X)) := by
  rw [isClosed_iff_nhds]
  intro x hx_nhds
  let hset : Set X → Set X := fun U ↦
    {l : X | ∃ y : boundedNetSubmodule 𝕜 D X,
      (y - x ∈ uniformBox 𝕜 D X U) ∧
      Filter.TendstoStat (_root_.UniformFun.toFun (y : _root_.UniformFun D X)) l}
  have hmono : Monotone hset := by
    intro U₁ U₂ hU l ⟨y, hyU, hyl⟩
    exact ⟨y, fun α ↦ hU (hyU α), hyl⟩
  let F : _root_.Filter X := _root_.Filter.lift' (𝓝 (0 : X)) hset
  have hCauchy : Cauchy F := by
    refine ⟨(_root_.Filter.lift'_neBot_iff hmono).mpr ?_, ?_⟩
    · intro U hU
      obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hU
      have hB_mem : uniformBox 𝕜 D X V ∈ 𝓝 (0 : boundedNetSubmodule 𝕜 D X) :=
        (boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X).mem_of_mem ⟨hV_mem, hV_bal⟩
      have hNx : {y : boundedNetSubmodule 𝕜 D X | y - x ∈ uniformBox 𝕜 D X V} ∈ 𝓝 x := by
        rw [← map_add_left_nhds_zero x, _root_.Filter.mem_map]
        refine _root_.Filter.mem_of_superset hB_mem fun g hg ↦ ?_
        simpa [sub_eq_add_neg, add_sub_cancel_left] using hg
      obtain ⟨y, hyN, ⟨l, hl⟩⟩ := hx_nhds _ hNx
      exact ⟨l, y, fun α ↦ hV_sub (hyN α), hl⟩
    · intro W hW
      obtain ⟨W₁, hW₁, hW₁_sub⟩ :=
        (𝓝 (0 : X)).basis_sets.uniformity_of_nhds_zero_swapped.mem_iff.mp hW
      obtain ⟨V₁, hV₁, hV₁_add⟩ := exists_nhds_zero_half hW₁
      obtain ⟨V₂, hV₂, hV₂_add⟩ := exists_nhds_zero_half hV₁
      obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hV₂
      refine _root_.Filter.mem_prod_iff.mpr
        ⟨hset V, _root_.Filter.mem_lift' hV_mem, hset V, _root_.Filter.mem_lift' hV_mem, ?_⟩
      rintro ⟨l₁, l₂⟩ ⟨⟨y₁, hy₁, hl₁⟩, ⟨y₂, hy₂, hl₂⟩⟩
      apply hW₁_sub
      have hV_op : {z : X | z ∈ l₁ +ᵥ V} ∈ 𝓝 l₁ := by
        rw [← map_add_left_nhds_zero l₁, _root_.Filter.mem_map]
        refine _root_.Filter.mem_of_superset hV_mem fun z hz ↦ ⟨z, hz, rfl⟩
      have h1_dens : Order.HasAsymptoticDensity D
          {α : D | _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α ∉ l₁ +ᵥ V} 0 :=
        (Filter.tendstoStat_iff_forall_nhds _ l₁).mp hl₁ _ hV_op
      have hV_op2 : {z : X | z ∈ l₂ +ᵥ V} ∈ 𝓝 l₂ := by
        rw [← map_add_left_nhds_zero l₂, _root_.Filter.mem_map]
        refine _root_.Filter.mem_of_superset hV_mem fun z hz ↦ ⟨z, hz, rfl⟩
      have h2_dens : Order.HasAsymptoticDensity D
          {α : D | _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α ∉ l₂ +ᵥ V} 0 :=
        (Filter.tendstoStat_iff_forall_nhds _ l₂).mp hl₂ _ hV_op2
      obtain ⟨α, hα⟩ := h1_dens.exists_not_mem_union_of_zero h2_dens
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hα
      obtain ⟨w₁, hw₁V, hw₁_eq⟩ := hα.1
      obtain ⟨w₂, hw₂V, hw₂_eq⟩ := hα.2
      dsimp only at hw₁_eq hw₂_eq
      have hterm1 : l₁ - _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α ∈ V := by
        have h : l₁ - _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α = -w₁ := by
          rw [← hw₁_eq, vadd_eq_add]
          abel
        rw [h]
        exact hV_bal.neg_mem_iff.mpr hw₁V
      have hterm2 : _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ V := hy₁ α
      have hterm3 : _root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
          _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α ∈ V := by
        have h := hV_bal.neg_mem_iff.mpr (hy₂ α)
        simpa [_root_.UniformFun.toFun_sub, neg_sub] using h
      have hterm4 : _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α - l₂ ∈ V := by
        have h : _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α - l₂ = w₂ := by
          rw [← hw₂_eq, vadd_eq_add]
          abel
        rw [h]
        exact hw₂V
      have h12 : (l₁ - _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α) +
          (_root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α -
            _root_.UniformFun.toFun (x : _root_.UniformFun D X) α) ∈ V₁ :=
        hV₂_add _ (hV_sub hterm1) _ (hV_sub hterm2)
      have h34 : (_root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
            _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α) +
          (_root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α - l₂) ∈ V₁ :=
        hV₂_add _ (hV_sub hterm3) _ (hV_sub hterm4)
      have hsum := hV₁_add _ h12 _ h34
      have heq : l₁ - l₂ =
          ((l₁ - _root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α) +
            (_root_.UniformFun.toFun (y₁ : _root_.UniformFun D X) α -
              _root_.UniformFun.toFun (x : _root_.UniformFun D X) α)) +
          ((_root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
            _root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α) +
            (_root_.UniformFun.toFun (y₂ : _root_.UniformFun D X) α - l₂)) := by abel
      change l₁ - l₂ ∈ W₁
      rwa [heq]
  obtain ⟨L, hFL⟩ := CompleteSpace.complete hCauchy
  refine ⟨L, (Filter.tendstoStat_iff_forall_nhds _ L).mpr fun W hW ↦ ?_⟩
  have hW₀ : {z : X | L + z ∈ W} ∈ 𝓝 (0 : X) := by
    have hcont : Continuous (fun z : X ↦ L + z) := continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨V₁, hV₁, hV₁_add⟩ := exists_nhds_zero_half hW₀
  obtain ⟨V₂, hV₂, hV₂_add⟩ := exists_nhds_zero_half hV₁
  obtain ⟨V, ⟨hV_mem, hV_bal⟩, hV_sub⟩ := (nhds_basis_balanced 𝕜 X).mem_iff.mp hV₂
  have hL_nhds : {z : X | L - z ∈ V} ∈ 𝓝 L := by
    have hcont : Continuous (fun z : X ↦ L - z) := continuous_const.sub continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hV_mem)
  have hL_mem_F : {z : X | L - z ∈ V} ∈ F := hFL hL_nhds
  rw [_root_.Filter.mem_lift'_sets hmono] at hL_mem_F
  obtain ⟨U, hU, hUL⟩ := hL_mem_F
  obtain ⟨U₀, ⟨hU₀_mem, hU₀_bal⟩, hU₀_sub⟩ :=
    (nhds_basis_balanced 𝕜 X).mem_iff.mp (_root_.Filter.inter_mem hU hV_mem)
  have hB_mem : uniformBox 𝕜 D X U₀ ∈ 𝓝 (0 : boundedNetSubmodule 𝕜 D X) :=
    (boundedNetSubmodule.hasBasis_nhds_zero_uniformBox 𝕜 D X).mem_of_mem ⟨hU₀_mem, hU₀_bal⟩
  have hNx : {y : boundedNetSubmodule 𝕜 D X | y - x ∈ uniformBox 𝕜 D X U₀} ∈ 𝓝 x := by
    rw [← map_add_left_nhds_zero x, _root_.Filter.mem_map]
    refine _root_.Filter.mem_of_superset hB_mem fun g hg ↦ ?_
    simpa [sub_eq_add_neg, add_sub_cancel_left] using hg
  obtain ⟨y, hyN, ⟨l_y, hly⟩⟩ := hx_nhds _ hNx
  have hly_U : l_y ∈ hset U := ⟨y, fun α ↦ (hU₀_sub (hyN α)).1, hly⟩
  have hl_V : L - l_y ∈ V := hUL hly_U
  have hV_op : {z : X | z ∈ l_y +ᵥ V} ∈ 𝓝 l_y := by
    rw [← map_add_left_nhds_zero l_y, _root_.Filter.mem_map]
    refine _root_.Filter.mem_of_superset hV_mem fun z hz ↦ ⟨z, hz, rfl⟩
  have hy_dens : Order.HasAsymptoticDensity D
      {α : D | _root_.UniformFun.toFun (y : _root_.UniformFun D X) α ∉ l_y +ᵥ V} 0 :=
    (Filter.tendstoStat_iff_forall_nhds _ l_y).mp hly _ hV_op
  refine hy_dens.mono_zero fun α hα_not hnot ↦ hα_not ?_
  have hxy : _root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α ∈ V := by
    have h1 := (hU₀_sub (hyN α)).2
    have h2 := hV_bal.neg_mem_iff.mpr h1
    simpa [_root_.UniformFun.toFun_sub, neg_sub] using h2
  obtain ⟨w, hwV, hw_eq⟩ := hnot
  dsimp only at hw_eq
  have hyl : _root_.UniformFun.toFun (y : _root_.UniformFun D X) α - l_y ∈ V := by
    have h : _root_.UniformFun.toFun (y : _root_.UniformFun D X) α - l_y = w := by
      rw [← hw_eq, vadd_eq_add]
      abel
    rw [h]
    exact hwV
  have hLl : l_y - L ∈ V := by
    have h := hV_bal.neg_mem_iff.mpr hl_V
    simpa [neg_sub] using h
  have h1_V₁ : _root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
      _root_.UniformFun.toFun (y : _root_.UniformFun D X) α ∈ V₁ := by
    simpa using hV₂_add _ (hV_sub hxy) _ (mem_of_mem_nhds hV₂)
  have h23 : (_root_.UniformFun.toFun (y : _root_.UniformFun D X) α - l_y) + (l_y - L) ∈ V₁ :=
    hV₂_add _ (hV_sub hyl) _ (hV_sub hLl)
  have h123 : (_root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
    _root_.UniformFun.toFun (y : _root_.UniformFun D X) α) +
      ((_root_.UniformFun.toFun (y : _root_.UniformFun D X) α - l_y) + (l_y - L)) ∈ {z : X | L +
        z ∈ W} :=
    hV₁_add _ h1_V₁ _ h23
  have heq : _root_.UniformFun.toFun (x : _root_.UniformFun D X) α =
      L + ((_root_.UniformFun.toFun (x : _root_.UniformFun D X) α -
        _root_.UniformFun.toFun (y : _root_.UniformFun D X) α) +
        ((_root_.UniformFun.toFun (y : _root_.UniformFun D X) α - l_y) + (l_y - L))) := by abel
  change _root_.UniformFun.toFun (x : _root_.UniformFun D X) α ∈ W
  rw [heq]
  exact h123

end ClosedSubmodules

end CompletenessAndClosedness

/-! ### Strict inclusions among statistical subspaces -/

section StrictInclusions

/-- Concrete elements inside `boundedNetSubmodule ℝ ℕ+ ℝ`, demonstrating strict
inclusions `statNullSubmodule ⊊ statConvergentSubmodule` and `statConvergentSubmodule ⊊
boundedNetSubmodule`:
1. `c₀` (constant `0`) and `(1 / (n : ℝ))` lie in `statNullSubmodule ℝ ℕ+ ℝ`;
2. `c₁` (constant `1`) lies in `statConvergentSubmodule ℝ ℕ+ ℝ \ statNullSubmodule ℝ ℕ+ ℝ`;
3. `a_n = (-1)^n` lies in `boundedNetSubmodule ℝ ℕ+ ℝ \ statCauchySubmodule ℝ ℕ+ ℝ` (and hence not
   in `statConvergentSubmodule ℝ ℕ+ ℝ`). -/
theorem statNullSubmodule_strict_inclusions :
    ∃ (x₀ x₁ x₂ : boundedNetSubmodule ℝ ℕ+ ℝ),
      x₀ ∈ statNullSubmodule ℝ ℕ+ ℝ ∧
      (x₀ : _root_.UniformFun ℕ+ ℝ) ≠ 0 ∧
      x₁ ∈ statConvergentSubmodule ℝ ℕ+ ℝ ∧
      x₁ ∉ statNullSubmodule ℝ ℕ+ ℝ ∧
      x₂ ∉ statCauchySubmodule ℝ ℕ+ ℝ := by
  have hbdd0 : Bornology.IsVonNBounded ℝ
      (Set.range (_root_.UniformFun.toFun (_root_.UniformFun.ofFun fun n : ℕ+ ↦ (n : ℝ)⁻¹))) := by
    refine (NormedSpace.isVonNBounded_ball ℝ ℝ 2).subset fun y ⟨n, hn⟩ ↦ ?_
    have hn' : (n : ℝ)⁻¹ = y := by simpa using hn
    rw [← hn', Metric.mem_ball, Real.dist_eq, sub_zero, abs_inv]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
    rw [abs_of_nonneg (by positivity)]
    exact (inv_le_one_of_one_le₀ hn1).trans_lt (by norm_num)
  let x₀ : boundedNetSubmodule ℝ ℕ+ ℝ := ⟨_root_.UniformFun.ofFun fun n : ℕ+ ↦ (n : ℝ)⁻¹, hbdd0⟩
  have hbdd1 : Bornology.IsVonNBounded ℝ
      (Set.range (_root_.UniformFun.toFun (_root_.UniformFun.ofFun fun _ : ℕ+ ↦ (1 : ℝ)))) :=
    (Bornology.isVonNBounded_singleton (1 : ℝ)).subset fun _ ⟨_, h⟩ ↦ h ▸ Set.mem_singleton 1
  let x₁ : boundedNetSubmodule ℝ ℕ+ ℝ := ⟨_root_.UniformFun.ofFun fun _ : ℕ+ ↦ (1 : ℝ), hbdd1⟩
  have hbdd2 : Bornology.IsVonNBounded ℝ
      (Set.range (_root_.UniformFun.toFun
        (_root_.UniformFun.ofFun fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ)))) := by
    refine (NormedSpace.isVonNBounded_ball ℝ ℝ 2).subset fun y ⟨n, hn⟩ ↦ ?_
    have hn' : (-1 : ℝ) ^ (n : ℕ) = y := by simpa using hn
    rw [← hn', Metric.mem_ball, Real.dist_eq, sub_zero, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
  let x₂ : boundedNetSubmodule ℝ ℕ+ ℝ :=
    ⟨_root_.UniformFun.ofFun fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ), hbdd2⟩
  refine ⟨x₀, x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · change Filter.TendstoStat (fun n : ℕ+ ↦ (n : ℝ)⁻¹) 0
    refine Filter.TendstoStat.of_tendsto_of_linearOrder ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N.succPNat, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hn1 : ((N : ℝ) + 1) ≤ (n : ℝ) := by
      have hnat : (N.succPNat : ℕ) ≤ (n : ℕ) := hn
      rw [Nat.succPNat_coe] at hnat
      exact_mod_cast hnat
    have hlt : (n : ℝ)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) hn1
    exact hlt.trans_lt hN
  · intro hzero
    have h1 := congrArg (fun f : _root_.UniformFun ℕ+ ℝ ↦ _root_.UniformFun.toFun f 1) hzero
    simp [x₀] at h1
  · exact ⟨(1 : ℝ), tendsto_const_nhds⟩
  · intro hnull
    have hlim0 : Filter.TendstoStat (fun _ : ℕ+ ↦ (1 : ℝ)) 0 := hnull
    have hlim1 : Filter.TendstoStat (fun _ : ℕ+ ↦ (1 : ℝ)) 1 := tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := hlim0.unique hlim1
    norm_num at h01
  · intro hC
    exact PaperLib.UniformSpace.isStatCauchy_prodMk_pnat_spineWithLeaves_and_not_fst.2 hC

end StrictInclusions

end PaperLib.UniformFun
