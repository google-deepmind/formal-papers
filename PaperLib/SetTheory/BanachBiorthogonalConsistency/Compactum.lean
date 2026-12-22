module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.TietzeExtension

/-!
# Transfinite Half-Biorthogonal Sequences and Kunen's Finite-Power Spread Obstruction

This module establishes the universal ZFC existence of $\omega_1$-indexed half-biorthogonal
systems in nonseparable normed spaces, Tietze lifting of discrete subspaces of compact Hausdorff
spaces to Auerbach systems in $C(K, \mathbb{R})$, and Kunen's finite-power weak$^*$ spread
obstruction to uncountable continuous biorthogonal systems:

1. **Universal ZFC $\omega_1$ half-biorthogonal construction**:
   in any nonseparable normed space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
   transfinite recursion along $\alpha < \omega_1$ paired with quotient Hahn–Banach extension
   produces $(x_\alpha, f_\alpha)_{\alpha < \omega_1}$ in $E \times E^*$ that is half-biorthogonal
   along $(\omega_1, <)$ with $1 \le \lVert x_\alpha \rVert \le 2$, $\lVert f_\alpha \rVert = 1$,
   and $1 \le \lVert x_\alpha - x_\beta \rVert$ for all $\alpha \ne \beta$.
2. **Lifting discrete subspaces of compacta to Auerbach systems**:
   for every discrete subspace $D \subseteq K$ of a compact Hausdorff space $K$, each singleton
   $\{t\}$ ($t \in D$) is clopen in $\overline{D}$, and Tietze extension of the indicator maps
   $1_{\{t\}} : \overline{D} \to [0, 1]$ paired with the Dirac evaluations $\delta_t \in
   C(K, \mathbb{R})^*$ produces an Auerbach system indexed by $D$ (hence an uncountable Auerbach
   system whenever $K$ contains an uncountable discrete subspace).
3. **Countable spread, hereditary separability, and Kunen's finite-power dual obstruction**:
   we formalize `TopologicalSpace.HasCountableSpread` and
   `TopologicalSpace.IsHereditarilySeparable`, prove that hereditary separability implies countable
   spread and both pull back under topological embeddings, and prove Kunen's dual theorem: if $E$
   is a real normed space and $K \subseteq E^*$ is norm-bounded with norm-dense real linear span,
   any uncountable continuous biorthogonal system in $E$ forces some finite weak$^*$ power $K^n$
   ($n \ge 1$) to contain an uncountable discrete subspace. Specializing to the homeomorphic Dirac
   image $X \simeq \{\delta_x : x \in X\} \subseteq C(X, \mathbb{R})^*$ shows that whenever a
   compact Hausdorff space $X$ has norm-dense Dirac span in $C(X, \mathbb{R})^*$ and every finite
   power $X^n$ ($n \ge 1$) has countable spread, every continuous biorthogonal system in
   $C(X, \mathbb{R})$ is countable even when $C(X, \mathbb{R})$ is nonseparable.

## Main declarations

- `NormedSpace.exists_omega_one_isHalfBiorthogonal`
- `ContinuousMap.isClopen_singleton_in_closure_of_discreteTopology`,
  `ContinuousMap.continuous_indicator_singleton_in_closure_of_discreteTopology`,
  `ContinuousMap.exists_isAuerbach_evalCLM_of_discreteTopology`,
  `ContinuousMap.exists_uncountable_isAuerbach_of_exists_uncountable_discrete`
- `TopologicalSpace.HasCountableSpread`, `TopologicalSpace.hasCountableSpread_iff`,
  `TopologicalSpace.IsHereditarilySeparable`, `TopologicalSpace.isHereditarilySeparable_iff`,
  `TopologicalSpace.IsHereditarilySeparable.hasCountableSpread`,
  `Topology.IsEmbedding.hasCountableSpread`, `Homeomorph.hasCountableSpread_iff`
- `NormedSpace.IsBiorthogonal.exists_uncountable_discrete_weakDual_power`,
  `NormedSpace.IsBiorthogonal.countable_of_forall_hasCountableSpread_weakDual_pi`,
  `NormedSpace.IsBiorthogonal.countable_of_forall_isHereditarilySeparable_weakDual_pi`
- `ContinuousMap.weakDualEval`, `ContinuousMap.weakDualEvalHomeomorph`,
  `ContinuousMap.countable_of_isBiorthogonal_of_forall_hasCountableSpread_pi`,
  `ContinuousMap.countable_of_isBiorthogonal_of_forall_isHereditarilySeparable_pi`,
  `ContinuousMap.exists_omega_one_isHalfBiorthogonal_and_forall_isBiorthogonal_countable`
-/

public section

open Filter Set Topology

universe u v w

/-! ### Universal ZFC `ω₁` half-biorthogonal construction -/

namespace NormedSpace

section OmegaOneHalfBiorthogonal

private lemma separableSpace_topologicalClosure_span {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : S.Countable) :
    TopologicalSpace.SeparableSpace (Submodule.span 𝕜 S).topologicalClosure := by
  have hsep : TopologicalSpace.IsSeparable
      ((Submodule.span 𝕜 S).topologicalClosure : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact (hS.isSeparable.span (R := 𝕜)).closure
  exact hsep.separableSpace

private lemma exists_halfBiorthogonal_step {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hns : ¬ TopologicalSpace.SeparableSpace E)
    {S : Set E} (hS : S.Countable) :
    ∃ p : E × StrongDual 𝕜 E,
      p.2 p.1 = 1 ∧ (∀ y ∈ S, p.2 y = 0) ∧ (1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2) ∧ ‖p.2‖ = 1 := by
  let W : Submodule 𝕜 E := (Submodule.span 𝕜 S).topologicalClosure
  have : TopologicalSpace.SeparableSpace W := separableSpace_topologicalClosure_span hS
  have hW_ne : (W : Set E) ≠ Set.univ := fun huniv ↦ hns <| by
    have : TopologicalSpace.SeparableSpace (Set.univ : Set E) := by rwa [← huniv]
    exact (Homeomorph.Set.univ E).surjective.denseRange.separableSpace
      (Homeomorph.Set.univ E).continuous
  obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr hW_ne
  have huW : u ∉ W := hu
  let π : E →L[𝕜] E ⧸ W := W.mkQL
  let d : ℝ := Metric.infDist u (W : Set E)
  have hd_ne : d ≠ 0 := fun hd0 ↦ huW <| by
    have hmem : u ∈ closure (Submodule.span 𝕜 S : Set E) := by
      rw [← Submodule.topologicalClosure_coe]
      have hcl : u ∈ closure (W : Set E) :=
        (Metric.mem_closure_iff_infDist_zero ⟨0, W.zero_mem⟩).mpr hd0
      rwa [(Submodule.span 𝕜 S).isClosed_topologicalClosure.closure_eq] at hcl
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have hd_pos : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
  obtain ⟨w₀, hw₀W, hdist_lt⟩ :=
    (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp (show d < 2 * d by linarith)
  rw [dist_eq_norm] at hdist_lt
  have hdist_le : d ≤ ‖u - w₀‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hw₀W
  let x₀ : E := ((d : 𝕜)⁻¹) • (u - w₀)
  have hx₀_norm : ‖x₀‖ = d⁻¹ * ‖u - w₀‖ := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hd_pos]
  have hx₀_ge : 1 ≤ ‖x₀‖ := by
    rw [hx₀_norm, ← div_eq_inv_mul, one_le_div hd_pos]
    exact hdist_le
  have hx₀_le : ‖x₀‖ ≤ 2 := by
    rw [hx₀_norm, ← div_eq_inv_mul, div_le_iff₀ hd_pos]
    linarith
  have hnorm_pi_u : ‖π u‖ = d := by
    change ‖(u : E ⧸ W.toAddSubgroup)‖ = d
    rw [QuotientAddGroup.norm_mk]
    rfl
  have hpi_sub : π (u - w₀) = π u := by
    have hw₀_zero : π w₀ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw₀W
    rw [map_sub, hw₀_zero, sub_zero]
  have hnorm_pi_x₀ : ‖π x₀‖ = 1 := by
    rw [map_smul, hpi_sub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hd_pos,
      hnorm_pi_u, inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨g, hg_norm, hg_val⟩ :=
    exists_dual_vector 𝕜 (π x₀) (hnorm_pi_x₀ ▸ one_ne_zero)
  let f₀ : StrongDual 𝕜 E := g.comp π
  have hf₀_self : f₀ x₀ = 1 := by
    simp only [f₀, ContinuousLinearMap.comp_apply, hg_val, hnorm_pi_x₀, RCLike.ofReal_one]
  have hf₀_S : ∀ y ∈ S, f₀ y = 0 := fun y hy ↦ by
    have hyW : y ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span hy)
    have hpy : π y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hyW
    simp [f₀, hpy]
  have hf₀_le : ‖f₀‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      calc
        ‖f₀ v‖ ≤ ‖g‖ * ‖π v‖ := g.le_opNorm (π v)
        _ = 1 * ‖(Submodule.Quotient.mk v : E ⧸ W)‖ := by rw [hg_norm]; rfl
        _ ≤ 1 * ‖v‖ := by gcongr; exact Submodule.Quotient.norm_mk_le W v
  have hf₀_ge : 1 ≤ ‖f₀‖ := by
    by_contra hlt
    push Not at hlt
    have hε : 0 < 1 - ‖f₀‖ := sub_pos.mpr hlt
    obtain ⟨z, hz_mk, hz_norm⟩ := Submodule.Quotient.norm_mk_lt (π x₀) hε
    have hpi_z : π z = π x₀ := hz_mk
    have hfz : f₀ z = 1 := by
      change g (π z) = 1
      rw [hpi_z]
      exact hf₀_self
    have h1 : (1 : ℝ) ≤ ‖f₀‖ * ‖z‖ :=
      calc
        (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
        _ = ‖f₀ z‖ := by rw [hfz]
        _ ≤ ‖f₀‖ * ‖z‖ := f₀.le_opNorm z
    rw [hnorm_pi_x₀] at hz_norm
    nlinarith [norm_nonneg f₀, sq_pos_of_pos hε]
  exact ⟨(x₀, f₀), hf₀_self, hf₀_S, ⟨hx₀_ge, hx₀_le⟩, le_antisymm hf₀_le hf₀_ge⟩

/-- **Universal ZFC `ω₁` half-biorthogonal construction**: every nonseparable normed space `E` over
an `RCLike` scalar field `𝕜` admits an `ω₁`-indexed family `(x, f)` in `E × StrongDual 𝕜 E` that is
half-biorthogonal along `(Set.Iio ω₁, <)` and satisfies `1 ≤ ‖x α‖ ≤ 2`, `‖f α‖ = 1`, and
`1 ≤ ‖x α - x β‖` for all `α ≠ β`. -/
theorem exists_omega_one_isHalfBiorthogonal {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hns : ¬ TopologicalSpace.SeparableSpace E) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{w}) → E)
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{w}) → StrongDual 𝕜 E),
      NormedSpace.IsHalfBiorthogonal x f ∧
        (∀ α, 1 ≤ ‖x α‖ ∧ ‖x α‖ ≤ 2) ∧
        (∀ α, ‖f α‖ = 1) ∧
        ∀ α β, α ≠ β → 1 ≤ ‖x α - x β‖ := by
  let Ω := Set.Iio (Ordinal.omega 1 : Ordinal.{w})
  have hS_cnt : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → E × StrongDual 𝕜 E),
      (Set.range fun p : {β : Ω // β < α} ↦ (ih p.val p.property).1).Countable := by
    intro α ih
    have : Countable (Set.Iio α.val) :=
        (Cardinal.countable_Iio_of_lt_omega_one α.property).to_subtype
    have hinj : Function.Injective (fun p : {β : Ω // β < α} ↦
        (⟨p.val.val, p.property⟩ : Set.Iio α.val)) := by
      intro p q hpq
      have hval : p.val.val = q.val.val := congrArg (Subtype.val : Set.Iio α.val → _) hpq
      exact Subtype.ext (Subtype.ext hval)
    have : Countable {β : Ω // β < α} := hinj.countable
    exact Set.countable_range _
  let step : ∀ (α : Ω), (∀ β : Ω, β < α → E × StrongDual 𝕜 E) → E × StrongDual 𝕜 E :=
    fun α ih ↦ (exists_halfBiorthogonal_step (𝕜 := 𝕜) hns (hS_cnt α ih)).choose
  let pair : Ω → E × StrongDual 𝕜 E := WellFounded.fix wellFounded_lt step
  have hpair : ∀ α : Ω,
      (pair α).2 (pair α).1 = 1 ∧
        (∀ (β : Ω), β < α → (pair α).2 (pair β).1 = 0) ∧
        (1 ≤ ‖(pair α).1‖ ∧ ‖(pair α).1‖ ≤ 2) ∧
        ‖(pair α).2‖ = 1 := by
    intro α
    have hfix : pair α = step α (fun β _ ↦ pair β) := WellFounded.fix_eq wellFounded_lt step α
    have hspec :=
      (exists_halfBiorthogonal_step (𝕜 := 𝕜) hns (hS_cnt α (fun β _ ↦ pair β))).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact ⟨hspec.1, fun β hβ ↦ hspec.2.1 (pair β).1 ⟨⟨β, hβ⟩, rfl⟩, hspec.2.2.1, hspec.2.2.2⟩
  have hhalf : NormedSpace.IsHalfBiorthogonal (fun α ↦ (pair α).1) (fun α ↦ (pair α).2) :=
    NormedSpace.isHalfBiorthogonal_iff.mpr
      ⟨fun α ↦ (hpair α).1, fun α β hβα ↦ (hpair α).2.1 β hβα⟩
  refine ⟨fun α ↦ (pair α).1, fun α ↦ (pair α).2, hhalf,
    fun α ↦ (hpair α).2.2.1, fun α ↦ (hpair α).2.2.2, fun α β hne ↦ ?_⟩
  exact hhalf.one_le_norm_sub_of_norm_le_one (fun γ ↦ ((hpair γ).2.2.2).le) hne

end OmegaOneHalfBiorthogonal

end NormedSpace

/-! ### Lifting discrete subspaces of compacta to Auerbach systems -/

namespace ContinuousMap

section DiscreteLift

/-- In a `T₁` topological space `K`, every point `t` of a discrete subspace `D : Set K` determines a
clopen singleton `{⟨t.1, subset_closure t.2⟩}` inside `closure D`. -/
theorem isClopen_singleton_in_closure_of_discreteTopology {K : Type*} [TopologicalSpace K]
    [T1Space K] {D : Set K} [DiscreteTopology D] (t : D) :
    IsClopen ({⟨t.val, subset_closure t.property⟩} : Set (closure D)) := by
  refine ⟨isClosed_singleton, ?_⟩
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({t} : Set D))
  have htU : t.val ∈ U := by
    have : t ∈ (Subtype.val : D → K) ⁻¹' U := hU_eq.symm ▸ Set.mem_singleton t
    exact this
  let V : Set K := U \ {t.val}
  have hV_open : IsOpen V := hU_open.sdiff isClosed_singleton
  have hD_compl : D ⊆ Vᶜ := by
    intro x hxD hxV
    have hxU : (⟨x, hxD⟩ : D) ∈ (Subtype.val : D → K) ⁻¹' U := hxV.1
    rw [hU_eq, Set.mem_singleton_iff, Subtype.ext_iff] at hxU
    exact hxV.2 hxU
  have hcl_compl : closure D ⊆ Vᶜ := closure_minimal hD_compl hV_open.isClosed_compl
  have hpre : (Subtype.val : closure D → K) ⁻¹' U = {⟨t.val, subset_closure t.property⟩} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    refine ⟨fun hyU ↦ ?_, fun hy ↦ hy ▸ htU⟩
    by_contra hne
    exact hcl_compl y.property ⟨hyU, hne⟩
  rw [← hpre]
  exact hU_open.preimage continuous_subtypeVal

/-- For any discrete subspace `D : Set K` of a `T₁` space `K` and `t : D`, the indicator map of
`{⟨t.1, subset_closure t.2⟩}` on `closure D` with value `1` is continuous. -/
theorem continuous_indicator_singleton_in_closure_of_discreteTopology {K : Type*}
    [TopologicalSpace K] [T1Space K] {D : Set K} [DiscreteTopology D] (t : D) :
    Continuous
      (Set.indicator ({⟨t.val, subset_closure t.property⟩} : Set (closure D)) (fun _ ↦ (1 : ℝ))) :=
  (isClopen_singleton_in_closure_of_discreteTopology t).continuous_indicator continuous_const

/-- **Tietze lifting of discrete subspaces to Auerbach systems**: for every discrete subspace `D` of
a compact Hausdorff space `K`, extending each clopen indicator `1_{t} : closure D → [0, 1]` via
Tietze extension produces continuous functions `g : D → C(K, ℝ)` valued in `[0, 1]` that agree with
`1_{t}` on `closure D` and form an Auerbach system with `fun t : D ↦ ContinuousMap.evalCLM ℝ t`. -/
theorem exists_isAuerbach_evalCLM_of_discreteTopology {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {D : Set K} [DiscreteTopology D] :
    ∃ g : D → C(K, ℝ),
      (∀ (t : D) (x : K), g t x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ (t : D) (y : closure D), g t y.val =
          Set.indicator ({⟨t.val, subset_closure t.property⟩} : Set (closure D)) (fun _ ↦
              (1 : ℝ)) y) ∧
        NormedSpace.IsAuerbach g (fun t : D ↦ ContinuousMap.evalCLM ℝ (t : K)) := by
  have hex : ∀ t : D, ∃ gt : C(K, ℝ),
      (∀ x : K, gt x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y : closure D, gt y.val =
        Set.indicator ({⟨t.val, subset_closure t.property⟩} : Set (closure D)) (fun _ ↦
            (1 : ℝ)) y) ∧
      gt t.val = 1 ∧ ∀ s : D, s ≠ t → gt s.val = 0 := by
    intro t
    let t' : closure D := ⟨t.val, subset_closure t.property⟩
    let ind : C(closure D, ℝ) :=
      ⟨Set.indicator ({t'} : Set (closure D)) (fun _ ↦ (1 : ℝ)),
        continuous_indicator_singleton_in_closure_of_discreteTopology t⟩
    have hind_mem : ∀ y : closure D, ind y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
      change Set.indicator ({t'} : Set (closure D)) (fun _ ↦ (1 : ℝ)) y ∈ Set.Icc (0 : ℝ) 1
      by_cases hy : y ∈ ({t'} : Set (closure D))
      · rw [Set.indicator_of_mem hy]
        exact Set.right_mem_Icc.mpr zero_le_one
      · rw [Set.indicator_of_notMem hy]
        exact Set.left_mem_Icc.mpr zero_le_one
    obtain ⟨gt, hgt_mem, hgt_rest⟩ :=
      ind.exists_restrict_eq_forall_mem_of_closed hind_mem
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ isClosed_closure
    refine ⟨gt, hgt_mem, fun y ↦ DFunLike.congr_fun hgt_rest y, ?_, fun s hst ↦ ?_⟩
    · simpa [ind, t'] using DFunLike.congr_fun hgt_rest t'
    · have hs_ne : (⟨s.val, subset_closure s.property⟩ : closure D) ≠ t' := fun h ↦ hst <| by
        have hval : s.val = t.val := congrArg (Subtype.val : closure D → K) h
        exact Subtype.ext hval
      simpa [ind, Set.mem_singleton_iff, hs_ne] using
        DFunLike.congr_fun hgt_rest ⟨s.val, subset_closure s.property⟩
  choose g hg_mem hg_ext hg_diag hg_off using hex
  refine ⟨g, hg_mem, hg_ext, NormedSpace.isAuerbach_iff.mpr
    ⟨NormedSpace.isBiorthogonal_iff.mpr ⟨hg_diag, fun t s hts ↦ hg_off s t hts⟩,
      fun t ↦ le_antisymm ?_ ?_, fun t ↦ le_antisymm ?_ ?_⟩⟩
  · refine (g t).norm_le zero_le_one |>.mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_mem t x).1]
    exact (hg_mem t x).2
  · calc
      (1 : ℝ) = ‖(1 : ℝ)‖ := norm_one.symm
      _ = ‖g t t.val‖ := by rw [hg_diag t]
      _ ≤ ‖g t‖ := (g t).norm_coe_le_norm t.val
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [one_mul, evalCLM_apply]
    exact h.norm_coe_le_norm t.val
  · have hgt_le : ‖g t‖ ≤ 1 := by
      refine (g t).norm_le zero_le_one |>.mpr fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_mem t x).1]
      exact (hg_mem t x).2
    let δt : StrongDual ℝ C(K, ℝ) := evalCLM ℝ (t : K)
    calc
      (1 : ℝ) = ‖(1 : ℝ)‖ := norm_one.symm
      _ = ‖δt (g t)‖ := by rw [show δt (g t) = g t t.val from rfl, hg_diag t]
      _ ≤ ‖δt‖ * ‖g t‖ := δt.le_opNorm (g t)
      _ ≤ ‖δt‖ * 1 := mul_le_mul_of_nonneg_left hgt_le (norm_nonneg δt)
      _ = ‖evalCLM ℝ (t : K)‖ := mul_one _

/-- Any compact Hausdorff space `K` containing an uncountable discrete subspace admits an
uncountable Auerbach system in `C(K, ℝ)` in ZFC. -/
theorem exists_uncountable_isAuerbach_of_exists_uncountable_discrete {K : Type u}
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hD : ∃ D : Set K, ¬ D.Countable ∧ DiscreteTopology D) :
    ∃ (ι : Type u) (g : ι → C(K, ℝ)) (φ : ι → StrongDual ℝ C(K, ℝ)),
      ¬ Countable ι ∧ NormedSpace.IsAuerbach g φ := by
  obtain ⟨D, hD_unc, hD_disc⟩ := hD
  have : DiscreteTopology D := hD_disc
  obtain ⟨g, -, -, hA⟩ := exists_isAuerbach_evalCLM_of_discreteTopology (D := D)
  exact ⟨D, g, fun t : D ↦ ContinuousMap.evalCLM ℝ (t : K),
    fun hcnt ↦ hD_unc (Set.countable_coe_iff.mp hcnt), hA⟩

end DiscreteLift

end ContinuousMap

/-! ### Countable spread and hereditary separability -/

namespace TopologicalSpace

/-- A topological space `X` has **countable spread** if every discrete subspace `D : Set X` is
countable. -/
class HasCountableSpread (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every discrete subspace of a space with countable spread is countable. -/
  countable_of_discreteTopology : ∀ (D : Set X) [DiscreteTopology D], D.Countable

@[simp, grind =]
theorem hasCountableSpread_iff {X : Type*} [TopologicalSpace X] :
    HasCountableSpread X ↔ ∀ (D : Set X) [DiscreteTopology D], D.Countable :=
  ⟨fun h ↦ h.countable_of_discreteTopology, fun h ↦ ⟨h⟩⟩

/-- A topological space `X` is **hereditarily separable** if every subspace `Y : Set X` is
separable in the subspace topology. -/
class IsHereditarilySeparable (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every subspace `Y : Set X` of a hereditarily separable space is separable. -/
  separableSpace_subtype : ∀ (Y : Set X), TopologicalSpace.SeparableSpace Y

@[simp, grind =]
theorem isHereditarilySeparable_iff {X : Type*} [TopologicalSpace X] :
    IsHereditarilySeparable X ↔ ∀ (Y : Set X), TopologicalSpace.SeparableSpace Y :=
  ⟨fun h ↦ h.separableSpace_subtype, fun h ↦ ⟨h⟩⟩

/-- Every hereditarily separable topological space is itself separable. -/
instance (priority := 100) IsHereditarilySeparable.instSeparableSpace {X : Type*}
    [TopologicalSpace X] [IsHereditarilySeparable X] : TopologicalSpace.SeparableSpace X :=
  have : TopologicalSpace.SeparableSpace (Set.univ : Set X) :=
    IsHereditarilySeparable.separableSpace_subtype Set.univ
  (Homeomorph.Set.univ X).surjective.denseRange.separableSpace
    (Homeomorph.Set.univ X).continuous

/-- Every hereditarily separable topological space has countable spread, because any countable dense
subset of a discrete subspace equals the entire discrete subspace. -/
theorem IsHereditarilySeparable.hasCountableSpread {X : Type*} [TopologicalSpace X]
    [IsHereditarilySeparable X] : HasCountableSpread X where
  countable_of_discreteTopology D _ := by
    have : TopologicalSpace.SeparableSpace D := IsHereditarilySeparable.separableSpace_subtype D
    have : Countable D := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    exact Set.countable_coe_iff.mp inferInstance

/-- Every hereditarily separable space automatically carries a `HasCountableSpread` instance. -/
instance (priority := 100) IsHereditarilySeparable.instHasCountableSpread {X : Type*}
    [TopologicalSpace X] [IsHereditarilySeparable X] : HasCountableSpread X :=
  IsHereditarilySeparable.hasCountableSpread

/-- Every second-countable topological space is hereditarily separable. -/
instance instIsHereditarilySeparableOfSecondCountableTopology {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] : IsHereditarilySeparable X where
  separableSpace_subtype _ := inferInstance

/-- Every countable topological space is hereditarily separable. -/
instance (priority := 100) instIsHereditarilySeparableOfCountable {X : Type*} [TopologicalSpace X]
    [Countable X] : IsHereditarilySeparable X where
  separableSpace_subtype _ := inferInstance

end TopologicalSpace

/-- Countable spread pulls back along any topological embedding `f : X → Y`. -/
theorem Topology.IsEmbedding.hasCountableSpread {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : TopologicalSpace.HasCountableSpread Y] {f : X → Y}
    (hf : Topology.IsEmbedding f) : TopologicalSpace.HasCountableSpread X where
  countable_of_discreteTopology D _ := by
    let g : D → Y := fun x ↦ f x.val
    have hg : Topology.IsEmbedding g := hf.comp Topology.IsEmbedding.subtypeVal
    have : DiscreteTopology (Set.range g) := hg.toHomeomorph.discreteTopology
    have hrange_cnt : (Set.range g).Countable :=
      hY.countable_of_discreteTopology (Set.range g)
    have himg : f '' D = Set.range g := by
      ext y
      simp [g]
    exact Set.countable_of_injective_of_countable_image hf.injective.injOn (himg ▸ hrange_cnt)

/-- Hereditary separability pulls back along any topological embedding `f : X → Y`. -/
theorem Topology.IsEmbedding.isHereditarilySeparable {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [hY : TopologicalSpace.IsHereditarilySeparable Y] {f : X → Y}
    (hf : Topology.IsEmbedding f) : TopologicalSpace.IsHereditarilySeparable X where
  separableSpace_subtype S := by
    let g : S → Y := fun x ↦ f x.val
    have hg : Topology.IsEmbedding g := hf.comp Topology.IsEmbedding.subtypeVal
    have : TopologicalSpace.SeparableSpace (Set.range g) :=
      hY.separableSpace_subtype (Set.range g)
    exact hg.toHomeomorph.symm.surjective.denseRange.separableSpace
      hg.toHomeomorph.symm.continuous

namespace TopologicalSpace

/-- Every subspace of a space with countable spread has countable spread. -/
instance instHasCountableSpreadSubtype {X : Type*} [TopologicalSpace X] [HasCountableSpread X]
    (S : Set X) : HasCountableSpread S :=
  Topology.IsEmbedding.subtypeVal.hasCountableSpread

/-- Every subspace of a hereditarily separable space is hereditarily separable. -/
instance instIsHereditarilySeparableSubtype {X : Type*} [TopologicalSpace X]
    [IsHereditarilySeparable X] (S : Set X) : IsHereditarilySeparable S :=
  Topology.IsEmbedding.subtypeVal.isHereditarilySeparable

end TopologicalSpace

/-- Countable spread is invariant under homeomorphisms. -/
theorem Homeomorph.hasCountableSpread_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.HasCountableSpread X ↔ TopologicalSpace.HasCountableSpread Y :=
  ⟨fun h ↦ have := h; e.symm.isEmbedding.hasCountableSpread,
    fun h ↦ have := h; e.isEmbedding.hasCountableSpread⟩

/-- Hereditary separability is invariant under homeomorphisms. -/
theorem Homeomorph.isHereditarilySeparable_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.IsHereditarilySeparable X ↔ TopologicalSpace.IsHereditarilySeparable Y :=
  ⟨fun h ↦ have := h; e.symm.isEmbedding.isHereditarilySeparable,
    fun h ↦ have := h; e.isEmbedding.isHereditarilySeparable⟩

/-! ### Kunen's finite-power dual spread obstruction -/

namespace NormedSpace

section KunenDualObstruction

/-- **Kunen's finite-power dual spread theorem (existence form)**: if `E` is a real normed space,
`K : Set (WeakDual ℝ E)` is operator-norm bounded and has norm-dense real linear span in
`StrongDual ℝ E`, and `E` admits an uncountable continuous biorthogonal system `(x, f)`, then for
some integer `n ≥ 1` the weak$^*$ product `Fin n → K` contains an uncountable discrete subspace. -/
theorem IsBiorthogonal.exists_uncountable_discrete_weakDual_power {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (WeakDual ℝ E)}
    (hKbdd : ∃ B : ℝ, ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B)
    (hKspan : (Submodule.span ℝ (WeakDual.toStrongDual '' K)).topologicalClosure = ⊤)
    {x : ι → E} {f : ι → StrongDual ℝ E} (hbi : NormedSpace.IsBiorthogonal x f)
    (hι : ¬ Countable ι) :
    ∃ (n : ℕ) (D : Set (Fin n → K)), 1 ≤ n ∧ ¬ D.Countable ∧ DiscreteTopology D := by
  obtain ⟨_, J₀, -, hJ₀_unc, hbio₀, hx'_unit, -⟩ :=
    hbi.exists_uncountable_unit_isBoundedBiorthogonal hι
  let x' : J₀ → E := fun i ↦ ((‖x i.val‖ : ℝ)⁻¹) • x i.val
  let f' : J₀ → StrongDual ℝ E := fun i ↦ (‖x i.val‖ : ℝ) • f i.val
  have hx'_norm : ∀ i : J₀, ‖x' i‖ = 1 := fun i ↦ by simpa [x'] using hx'_unit i
  have hbi' : NormedSpace.IsBiorthogonal x' f' := hbio₀.isBiorthogonal
  obtain ⟨B₀, hB₀⟩ := hKbdd
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hB : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B := fun k hk ↦
    (hB₀ k hk).trans (le_max_left B₀ 1)
  have happrox : ∀ i : J₀, ∃ p : (Σ n : ℕ, Fin n → ℚ), 1 ≤ p.1 ∧
      ∃ k : Fin p.1 → K,
        ‖f' i - ∑ m : Fin p.1, (p.2 m : ℝ) • WeakDual.toStrongDual (k m).val‖ < 1 / 3 := by
    intro i
    have hmem_cl : f' i ∈ closure (Submodule.span ℝ (WeakDual.toStrongDual '' K) :
        Set (StrongDual ℝ E)) := by
      rw [← Submodule.topologicalClosure_coe, hKspan]
      trivial
    obtain ⟨gi, hgi_span, hgi_dist⟩ :=
      Metric.mem_closure_iff.mp hmem_cl (1 / 6) (by norm_num)
    rw [dist_eq_norm] at hgi_dist
    have hgi_ne : gi ≠ 0 := by
      intro h0
      rw [h0, sub_zero] at hgi_dist
      have h1 : (1 : ℝ) ≤ ‖f' i‖ * ‖x' i‖ := hbi'.one_le_norm_mul_norm i
      rw [hx'_norm i, mul_one] at h1
      linarith
    obtain ⟨n, c, w, hw_sum⟩ := Submodule.mem_span_set'.mp hgi_span
    have hn_pos : 1 ≤ n := by
      refine Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ hgi_ne ?_
      subst hn0
      simpa using hw_sum.symm
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hδ_pos : 0 < (6 * (n : ℝ) * B)⁻¹ := by positivity
    have hrat : ∀ m : Fin n, ∃ qm : ℚ, |c m - (qm : ℝ)| < (6 * (n : ℝ) * B)⁻¹ := fun m ↦ by
      obtain ⟨qm, hqm₁, hqm₂⟩ :=
        exists_rat_btwn (show c m - (6 * (n : ℝ) * B)⁻¹ < c m by linarith)
      exact ⟨qm, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hrat
    have hk_ex : ∀ m : Fin n, ∃ km : K, WeakDual.toStrongDual km.val = (w m).val := fun m ↦ by
      obtain ⟨u, huK, hu_eq⟩ := (w m).property
      exact ⟨⟨u, huK⟩, hu_eq⟩
    choose k hk using hk_ex
    refine ⟨⟨n, q⟩, hn_pos, k, ?_⟩
    let hi : StrongDual ℝ E := ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k m).val
    have hgi_eq : gi = ∑ m : Fin n, c m • WeakDual.toStrongDual (k m).val := by
      rw [← hw_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hk m]
    have hdiff : f' i - hi =
        (f' i - gi) + ∑ m : Fin n, (c m - (q m : ℝ)) • WeakDual.toStrongDual (k m).val := by
      rw [hgi_eq]
      ext v
      simp only [hi, _root_.add_apply, sub_apply, sum_apply,
        _root_.smul_apply, smul_eq_mul, WeakDual.toStrongDual_apply]
      have hsum_eq : ∑ m : Fin n, (q m : ℝ) * ((k m).val : WeakDual ℝ E) v +
          ∑ m : Fin n, (c m - (q m : ℝ)) * ((k m).val : WeakDual ℝ E) v =
          ∑ m : Fin n, c m * ((k m).val : WeakDual ℝ E) v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      linarith
    have hsum_bound :
        ‖∑ m : Fin n, (c m - (q m : ℝ)) • WeakDual.toStrongDual (k m).val‖ ≤ 1 / 6 := by
      calc
        ‖∑ m : Fin n, (c m - (q m : ℝ)) • WeakDual.toStrongDual (k m).val‖
          ≤ ∑ m : Fin n, ‖(c m - (q m : ℝ)) • WeakDual.toStrongDual (k m).val‖ := norm_sum_le _ _
        _ = ∑ m : Fin n, |c m - (q m : ℝ)| * ‖WeakDual.toStrongDual (k m).val‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _m : Fin n, ((6 * (n : ℝ) * B)⁻¹ * B) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          exact mul_le_mul (hq m).le (hB (k m).val (k m).property) (norm_nonneg _) hδ_pos.le
        _ = (n : ℝ) * ((6 * (n : ℝ) * B)⁻¹ * B) := by simp
        _ = 1 / 6 := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_cast_pos.ne'
          have hB_ne : B ≠ 0 := hB_pos.ne'
          field_simp
    calc
      ‖f' i - hi‖ ≤ ‖f' i - gi‖ +
          ‖∑ m : Fin n, (c m - (q m : ℝ)) • WeakDual.toStrongDual (k m).val‖ := by
        rw [hdiff]
        exact norm_add_le _ _
      _ < 1 / 6 + 1 / 6 := add_lt_add_of_lt_of_le hgi_dist hsum_bound
      _ = 1 / 3 := by norm_num
  choose P hP_one hPk using happrox
  have huniv_unc : ¬ (Set.univ : Set J₀).Countable := fun hcnt ↦
    hJ₀_unc (Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hcnt))
  obtain ⟨⟨n, q⟩, hJ_unc⟩ := Set.exists_uncountable_fiber_of_countable huniv_unc P
  let J : Set J₀ := {i ∈ Set.univ | P i = ⟨n, q⟩}
  have hJ_nonempty : J.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
    have hJ_unc' : ¬ J.Countable := hJ_unc
    rw [hemp] at hJ_unc'
    exact hJ_unc' Set.countable_empty
  obtain ⟨i₀, hi₀⟩ := hJ_nonempty
  have hn1 : 1 ≤ n := by
    have h1 := hP_one i₀
    rwa [hi₀.2] at h1
  have hkJ : ∀ j : J, ∃ kj : Fin n → K,
      ‖f' j.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (kj m).val‖ < 1 / 3 := by
    intro j
    have hj := hPk j.val
    rwa [j.property.2] at hj
  choose k hk_lt using hkJ
  let Φ : J → (Fin n → K) → ℝ := fun i u ↦
    ∑ m : Fin n, (q m : ℝ) * ((u m).val : WeakDual ℝ E) (x' i.val)
  have hΦ_cont : ∀ i : J, Continuous (Φ i) := by
    intro i
    have hsum : ∀ s : Finset (Fin n),
        Continuous (fun u : Fin n → K ↦
          ∑ m ∈ s, (q m : ℝ) * ((u m).val : WeakDual ℝ E) (x' i.val)) := by
      intro s
      refine Finset.induction_on s continuous_const fun m s hms ih ↦ ?_
      simp_rw [Finset.sum_insert hms]
      exact (continuous_const.mul
        (WeakDual.continuous_eval (continuous_subtypeVal.comp (continuous_apply m))
          (x' i.val))).add ih
    exact hsum Finset.univ
  have hΦ_eval : ∀ i j : J,
      Φ i (k j) =
        (∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k j m).val) (x' i.val) := by
    intro i j
    simp [Φ, sum_apply]
  have hΦ_same : ∀ i : J, 1 / 2 < Φ i (k i) := by
    intro i
    have hdiff :
        |f' i.val (x' i.val) - Φ i (k i)| < 1 / 3 := by
      rw [hΦ_eval i i, ← sub_apply, ← Real.norm_eq_abs]
      calc
        ‖(f' i.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k i m).val) (x' i.val)‖
          ≤ ‖f' i.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k i m).val‖ * ‖x' i.val‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖f' i.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k i m).val‖ := by
            rw [hx'_norm i.val, mul_one]
        _ < 1 / 3 := hk_lt i
    rw [hbi'.apply_same i.val] at hdiff
    linarith [(abs_lt.mp hdiff).2]
  have hΦ_ne : ∀ i j : J, i ≠ j → Φ i (k j) < 1 / 2 := by
    intro i j hij
    have hij_val : j.val ≠ i.val := fun heq ↦ hij (Subtype.ext heq.symm)
    have hdiff : |f' j.val (x' i.val) - Φ i (k j)| < 1 / 3 := by
      rw [hΦ_eval i j, ← sub_apply, ← Real.norm_eq_abs]
      calc
        ‖(f' j.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k j m).val) (x' i.val)‖
          ≤ ‖f' j.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k j m).val‖ * ‖x' i.val‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖f' j.val - ∑ m : Fin n, (q m : ℝ) • WeakDual.toStrongDual (k j m).val‖ := by
            rw [hx'_norm i.val, mul_one]
        _ < 1 / 3 := hk_lt j
    rw [hbi'.apply_ne hij_val, zero_sub, abs_neg] at hdiff
    linarith [(abs_lt.mp hdiff).2]
  have hk_inj : Function.Injective k := by
    intro i j hij_eq
    by_contra hne
    have h1 := hΦ_same i
    rw [hij_eq] at h1
    linarith [hΦ_ne i j hne]
  refine ⟨n, Set.range k, hn1, ?_, ?_⟩
  · intro hD_cnt
    have : Countable (Set.range k) := hD_cnt.to_subtype
    have : Countable J := (Set.rangeFactorization_injective.mpr hk_inj).countable
    exact hJ_unc (Set.countable_coe_iff.mp inferInstance)
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, i, rfl⟩
    have hopen :
        IsOpen ((Subtype.val : Set.range k → Fin n → K) ⁻¹' (Φ i ⁻¹' Set.Ioi (1 / 2 : ℝ))) :=
      (isOpen_Ioi.preimage (hΦ_cont i)).preimage continuous_subtypeVal
    convert hopen using 1
    ext ⟨_, j, rfl⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioi, Subtype.ext_iff]
    refine ⟨fun hkj ↦ hkj ▸ hΦ_same i, fun hgt ↦ ?_⟩
    by_contra hkj
    have hne : i ≠ j := fun heq ↦ hkj (heq ▸ rfl)
    linarith [hΦ_ne i j hne]

/-- **Kunen's finite-power dual spread theorem (countable-spread contrapositive)**: if `K` is an
operator-norm-bounded subset of `WeakDual ℝ E` with norm-dense real linear span in `StrongDual ℝ E`
and every finite power `Fin n → K` (`n ≥ 1`) has countable spread, then every continuous
biorthogonal system in `E` is countable. -/
theorem IsBiorthogonal.countable_of_forall_hasCountableSpread_weakDual_pi {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (WeakDual ℝ E)}
    (hKbdd : ∃ B : ℝ, ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B)
    (hKspan : (Submodule.span ℝ (WeakDual.toStrongDual '' K)).topologicalClosure = ⊤)
    (hKspread : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → K))
    {x : ι → E} {f : ι → StrongDual ℝ E} (hbi : NormedSpace.IsBiorthogonal x f) :
    Countable ι := by
  by_contra hι
  obtain ⟨n, D, hn, hD_unc, hD_disc⟩ :=
    hbi.exists_uncountable_discrete_weakDual_power hKbdd hKspan hι
  have : DiscreteTopology D := hD_disc
  exact hD_unc ((hKspread n hn).countable_of_discreteTopology D)

/-- If `K : Set (WeakDual ℝ E)` is operator-norm bounded with norm-dense real linear span and every
finite power `Fin n → K` (`n ≥ 1`) is hereditarily separable, then every continuous biorthogonal
system in `E` is countable. -/
theorem IsBiorthogonal.countable_of_forall_isHereditarilySeparable_weakDual_pi {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (WeakDual ℝ E)}
    (hKbdd : ∃ B : ℝ, ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B)
    (hKspan : (Submodule.span ℝ (WeakDual.toStrongDual '' K)).topologicalClosure = ⊤)
    (hKhs : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.IsHereditarilySeparable (Fin n → K))
    {x : ι → E} {f : ι → StrongDual ℝ E} (hbi : NormedSpace.IsBiorthogonal x f) :
    Countable ι :=
  hbi.countable_of_forall_hasCountableSpread_weakDual_pi hKbdd hKspan fun n hn ↦
    have := hKhs n hn; inferInstance

end KunenDualObstruction

end NormedSpace

namespace ContinuousMap

section KunenCompactumObstruction

/-- The point-evaluation (Dirac) map `X → WeakDual ℝ C(X, ℝ)` sending `x : X` to
`StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x)`. -/
def weakDualEval (X : Type*) [TopologicalSpace X] (x : X) : WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x)

theorem weakDualEval_def (X : Type*) [TopologicalSpace X] (x : X) :
    weakDualEval X x = StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x) := by rfl

@[simp, grind =]
theorem weakDualEval_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℝ)) :
    weakDualEval X x f = f x := by rfl

@[simp, grind =]
theorem toStrongDual_weakDualEval {X : Type*} [TopologicalSpace X] (x : X) :
    WeakDual.toStrongDual (weakDualEval X x) = ContinuousMap.evalCLM ℝ x := by rfl

/-- The Dirac evaluation map `weakDualEval X : X → WeakDual ℝ C(X, ℝ)` is weak$^*$ continuous. -/
theorem continuous_weakDualEval (X : Type*) [TopologicalSpace X] :
    Continuous (weakDualEval X) :=
  WeakBilin.continuous_of_continuous_eval _ fun f ↦ f.continuous

/-- On any normal `T₁` space `X`, Urysohn's lemma implies that `weakDualEval X` is injective. -/
theorem injective_weakDualEval (X : Type*) [TopologicalSpace X] [NormalSpace X] [T1Space X] :
    Function.Injective (weakDualEval X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, hfx, hfy, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr hne)
  have h0 : f x = 0 := hfx (Set.mem_singleton x)
  have h1 : f y = 1 := hfy (Set.mem_singleton y)
  have heq : f x = f y := DFunLike.congr_fun hxy f
  exact zero_ne_one (h0 ▸ h1 ▸ heq)

/-- For every compact Hausdorff space `X`, the Dirac map `weakDualEval X` is a homeomorphism from
`X` onto its weak$^*$ image `Set.range (weakDualEval X)`. -/
noncomputable def weakDualEvalHomeomorph (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : X ≃ₜ Set.range (weakDualEval X) :=
  (continuous_weakDualEval X).rangeFactorization.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (weakDualEval X) (injective_weakDualEval X))

theorem weakDualEvalHomeomorph_def (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    weakDualEvalHomeomorph X =
      (continuous_weakDualEval X).rangeFactorization.homeoOfEquivCompactToT2
        (f := Equiv.ofInjective (weakDualEval X) (injective_weakDualEval X)) := by rfl

@[simp, grind =]
theorem coe_weakDualEvalHomeomorph_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x : X) :
    (weakDualEvalHomeomorph X x : WeakDual ℝ C(X, ℝ)) = weakDualEval X x := by rfl

@[simp]
theorem weakDualEvalHomeomorph_symm_apply_mk {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x : X) :
    (weakDualEvalHomeomorph X).symm ⟨weakDualEval X x, Set.mem_range_self x⟩ = x :=
  (weakDualEvalHomeomorph X).symm_apply_apply x

@[simp]
theorem weakDualEval_weakDualEvalHomeomorph_symm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (k : Set.range (weakDualEval X)) :
    weakDualEval X ((weakDualEvalHomeomorph X).symm k) = k.val :=
  congrArg Subtype.val ((weakDualEvalHomeomorph X).apply_symm_apply k)

/-- **Kunen's finite-power spread obstruction on `C(X, ℝ)`**: if `X` is a compact Hausdorff space
whose Dirac evaluation functionals have norm-dense real linear span in `StrongDual ℝ C(X, ℝ)` and
every finite power `Fin n → X` (`n ≥ 1`) has countable spread, then every continuous biorthogonal
system in `C(X, ℝ)` is countable. -/
theorem countable_of_isBiorthogonal_of_forall_hasCountableSpread_pi {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hspan : (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : X → StrongDual ℝ C(X, ℝ)))).topologicalClosure = ⊤)
    (hspread : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → X))
    {g : ι → C(X, ℝ)} {φ : ι → StrongDual ℝ C(X, ℝ)}
    (hbi : NormedSpace.IsBiorthogonal g φ) : Countable ι := by
  let K : Set (WeakDual ℝ C(X, ℝ)) := Set.range (weakDualEval X)
  have hKbdd : ∃ B : ℝ, ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ B := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [toStrongDual_weakDualEval]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, evalCLM_apply]
    exact f.norm_coe_le_norm x
  have himg : WeakDual.toStrongDual '' K =
      Set.range (ContinuousMap.evalCLM ℝ : X → StrongDual ℝ C(X, ℝ)) := by
    ext ψ
    simp [K]
  have hKspan : (Submodule.span ℝ (WeakDual.toStrongDual '' K)).topologicalClosure = ⊤ := by
    rwa [himg]
  have hKspread : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → K) := by
    intro n hn
    exact (Homeomorph.piCongrRight fun _ : Fin n ↦
      weakDualEvalHomeomorph X).hasCountableSpread_iff.mp (hspread n hn)
  exact hbi.countable_of_forall_hasCountableSpread_weakDual_pi hKbdd hKspan hKspread

/-- If `X` is a compact Hausdorff space with norm-dense Dirac span in `StrongDual ℝ C(X, ℝ)` and
every finite power `Fin n → X` (`n ≥ 1`) is hereditarily separable, then every continuous
biorthogonal system in `C(X, ℝ)` is countable. -/
theorem countable_of_isBiorthogonal_of_forall_isHereditarilySeparable_pi {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hspan : (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : X → StrongDual ℝ C(X, ℝ)))).topologicalClosure = ⊤)
    (hhs : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.IsHereditarilySeparable (Fin n → X))
    {g : ι → C(X, ℝ)} {φ : ι → StrongDual ℝ C(X, ℝ)}
    (hbi : NormedSpace.IsBiorthogonal g φ) : Countable ι :=
  countable_of_isBiorthogonal_of_forall_hasCountableSpread_pi hspan
    (fun n hn ↦ have := hhs n hn; inferInstance) hbi

/-- **Half-biorthogonality versus full biorthogonality on Kunen-type compacta**: whenever `X` is a
compact Hausdorff space with nonseparable `C(X, ℝ)`, norm-dense Dirac span in
`StrongDual ℝ C(X, ℝ)`, and countable spread on all finite powers `Fin n → X` (`n ≥ 1`), `C(X, ℝ)`
admits an `ω₁`-indexed unit-dual `1`-separated half-biorthogonal system in ZFC while every
continuous biorthogonal system in `C(X, ℝ)` is countable. -/
theorem exists_omega_one_isHalfBiorthogonal_and_forall_isBiorthogonal_countable
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hns : ¬ TopologicalSpace.SeparableSpace C(X, ℝ))
    (hspan : (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : X → StrongDual ℝ C(X, ℝ)))).topologicalClosure = ⊤)
    (hspread : ∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → X)) :
    (∃ (g : Set.Iio (Ordinal.omega 1 : Ordinal.{w}) → C(X, ℝ))
       (φ : Set.Iio (Ordinal.omega 1 : Ordinal.{w}) → StrongDual ℝ C(X, ℝ)),
       NormedSpace.IsHalfBiorthogonal g φ ∧
         (∀ α, 1 ≤ ‖g α‖ ∧ ‖g α‖ ≤ 2) ∧
         (∀ α, ‖φ α‖ = 1) ∧
         ∀ α β, α ≠ β → 1 ≤ ‖g α - g β‖) ∧
      ∀ (ι : Type v) (g : ι → C(X, ℝ)) (φ : ι → StrongDual ℝ C(X, ℝ)),
        NormedSpace.IsBiorthogonal g φ → Countable ι :=
  ⟨NormedSpace.exists_omega_one_isHalfBiorthogonal hns, fun _ _ _ hbi ↦
    countable_of_isBiorthogonal_of_forall_hasCountableSpread_pi hspan hspread hbi⟩

end KunenCompactumObstruction

end ContinuousMap

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

namespace TopologicalSpace

section SpreadWitnesses

/-- Positive `[Nontrivial]` witness: `ℝ` with its Euclidean topology is hereditarily separable. -/
theorem isHereditarilySeparable_real : IsHereditarilySeparable ℝ := inferInstance

/-- Positive `[Nontrivial]` witness: `ℝ` with its Euclidean topology has countable spread. -/
theorem hasCountableSpread_real : HasCountableSpread ℝ := inferInstance

/-- Any uncountable discrete topological space fails `HasCountableSpread`. -/
theorem not_hasCountableSpread_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (hX : ¬ Countable X) : ¬ HasCountableSpread X := fun h ↦
  hX (Set.countable_univ_iff.mp (h.countable_of_discreteTopology Set.univ))

/-- Any uncountable discrete topological space fails `IsHereditarilySeparable`. -/
theorem not_isHereditarilySeparable_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (hX : ¬ Countable X) : ¬ IsHereditarilySeparable X := fun h ↦
  have := h
  not_hasCountableSpread_of_discreteTopology hX inferInstance

/-- Negative `[Nontrivial]` witness: equipping `ℝ` with the discrete topology `⊥` yields a
nontrivial Hausdorff topological space failing both `HasCountableSpread` and
`IsHereditarilySeparable`. -/
theorem exists_nontrivial_not_hasCountableSpread :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ T2Space X ∧ DiscreteTopology X ∧
        ¬ HasCountableSpread X ∧ ¬ IsHereditarilySeparable X := by
  let _ : TopologicalSpace ℝ := ⊥
  have : DiscreteTopology ℝ := ⟨rfl⟩
  have hunc : ¬ Countable ℝ := fun hcnt ↦
    Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcnt)
  exact ⟨ℝ, ⊥, inferInstance, inferInstance, ‹DiscreteTopology ℝ›,
    not_hasCountableSpread_of_discreteTopology hunc,
    not_isHereditarilySeparable_of_discreteTopology hunc⟩

end SpreadWitnesses

end TopologicalSpace

namespace NormedSpace

/-- Active `[Nontrivial]` witness for `exists_omega_one_isHalfBiorthogonal`: the real Banach space
`ℓ^∞(ℝ, ℝ)` is nonseparable and therefore admits an `ω₁`-indexed unit-dual `1`-separated
half-biorthogonal system in ZFC. -/
theorem exists_nontrivial_omega_one_isHalfBiorthogonal :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      Nontrivial E ∧ ¬ TopologicalSpace.SeparableSpace E ∧
        ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) → E)
          (f : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) → StrongDual ℝ E),
          NormedSpace.IsHalfBiorthogonal x f ∧
            (∀ α, 1 ≤ ‖x α‖ ∧ ‖x α‖ ≤ 2) ∧
            (∀ α, ‖f α‖ = 1) ∧
            ∀ α β, α ≠ β → 1 ≤ ‖x α - x β‖ := by
  classical
  let E : Type := lp (fun _ : ℝ ↦ ℝ) ⊤
  let e : ℝ → E := fun t ↦ lp.single ⊤ t (1 : ℝ)
  let φ : ℝ → StrongDual ℝ E := fun t ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ v t
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ by
        rw [one_mul]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero v t
  have hbi : NormedSpace.IsBiorthogonal e φ :=
    NormedSpace.isBiorthogonal_iff.mpr
      ⟨fun t ↦ lp.single_apply_self ⊤ t 1, fun t s hts ↦ lp.single_apply_ne ⊤ s 1 hts⟩
  have hunc : ¬ Countable ℝ := fun hcnt ↦
    Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcnt)
  have hns : ¬ TopologicalSpace.SeparableSpace E := hbi.not_separableSpace_of_uncountable hunc
  have hnt : Nontrivial E := ⟨0, e 0, (hbi.toModule.ne_zero_left 0).symm⟩
  exact ⟨E, inferInstance, inferInstance, hnt, hns, exists_omega_one_isHalfBiorthogonal hns⟩

end NormedSpace

namespace ContinuousMap

/-- Active `[Nontrivial]` witness for discrete subspace lifting on the compact Hausdorff space
`Fin 2`: lifting `Set.univ : Set (Fin 2)` produces an `[0, 1]`-valued Auerbach system in
`C(Fin 2, ℝ)`. -/
theorem exists_isAuerbach_evalCLM_fin_two :
    ∃ g : ↥(Set.univ : Set (Fin 2)) → C(Fin 2, ℝ),
      Nontrivial C(Fin 2, ℝ) ∧
        (∀ (t : ↥(Set.univ : Set (Fin 2))) (x : Fin 2), g t x ∈ Set.Icc (0 : ℝ) 1) ∧
        NormedSpace.IsAuerbach g
          (fun t : ↥(Set.univ : Set (Fin 2)) ↦ evalCLM ℝ (t : Fin 2)) := by
  obtain ⟨g, hg_mem, -, hg_auer⟩ :=
    exists_isAuerbach_evalCLM_of_discreteTopology (K := Fin 2) (D := Set.univ)
  have hnt : Nontrivial C(Fin 2, ℝ) :=
    ⟨0, ContinuousMap.const (Fin 2) 1, fun h ↦ zero_ne_one (DFunLike.congr_fun h 0)⟩
  exact ⟨g, hnt, hg_mem, hg_auer⟩

/-- Active `[Nontrivial]` witness for the Dirac-span hypothesis on the finite scattered compactum
`Fin 2`: the real linear span of `{evalCLM ℝ x | x : Fin 2}` equals `⊤` (and thus has topological
closure `⊤`) in `StrongDual ℝ C(Fin 2, ℝ)`, while every finite power `Fin n → Fin 2` has countable
spread. -/
theorem topologicalClosure_span_range_evalCLM_fin_two :
    (Submodule.span ℝ
      (Set.range (evalCLM ℝ : Fin 2 → StrongDual ℝ C(Fin 2, ℝ)))).topologicalClosure = ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → TopologicalSpace.HasCountableSpread (Fin n → Fin 2) := by
  refine ⟨?_, fun _ _ ↦ inferInstance⟩
  rw [eq_top_iff]
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  intro ψ _
  let e₀ : C(Fin 2, ℝ) := ⟨Pi.single 0 1, continuous_of_discreteTopology⟩
  let e₁ : C(Fin 2, ℝ) := ⟨Pi.single 1 1, continuous_of_discreteTopology⟩
  have hψ : ψ = ψ e₀ • evalCLM ℝ (0 : Fin 2) + ψ e₁ • evalCLM ℝ (1 : Fin 2) := by
    ext f
    have hf : f = f 0 • e₀ + f 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hf]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      evalCLM_apply, smul_eq_mul]
    ring
  rw [hψ]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

end ContinuousMap

end
