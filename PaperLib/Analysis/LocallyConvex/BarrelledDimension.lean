module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.BanachLocalTheory.JosefsonNissenzweig
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.SetTheory.Cardinal.MeagerUniformity
import PaperLib.SetTheory.Cardinal.PolishMeagerUniformity
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The Hamel Dimension of Infinite-Dimensional Barrelled Normed Spaces

This module establishes the cardinal-invariant characterization of the minimum Hamel dimension
`NormedSpace.normBarrelledDim` of an infinite-dimensional barrelled normed space over `ℝ` or `ℂ`:

- **Upper bound (`≤ non(ℳ)`)**: Using the Lusin-scheme construction in
  `PaperLib.SetTheory.Cardinal.PolishMeagerUniformity`, every infinite-dimensional separable
  Banach space `E` contains a non-meager subset of cardinality `Cardinal.nonMeager`, whose linear
  span is an infinite-dimensional barrelled normed space (`BarrelledSpace.of_not_isMeagre`) of
  Hamel dimension at most `Cardinal.nonMeager`. Consequently `normBarrelledDim 𝕜 ≤ non(ℳ) ≤ 𝔠`.
- **Lower bound (`b ≤ dim`)**: Using `NormedSpace.josefson_nissenzweig` on the completion of any
  infinite-dimensional barrelled normed space `E` and the Uniform Boundedness Principle, every
  infinite-dimensional barrelled normed space has Hamel dimension at least the bounding number
  `Cardinal.boundingNumber` (hence at least `ℵ₁`).

## Main declarations

- `BarrelledSpace.of_not_isMeagre`: every non-meager linear subspace of a normed space
  is barrelled (standard Lean axioms).
- `NormedSpace.exists_barrelledSpace_submodule_rank_le_nonMeager`: existence of a barrelled
  infinite-dimensional subspace of any infinite-dimensional separable Banach space of Hamel
  dimension at most `Cardinal.nonMeager` (standard Lean axioms).
- `NormedSpace.normBarrelledDim`, `NormedSpace.normBarrelledDim_def`,
  `NormedSpace.normBarrelledDim_le_of_barrelledSpace`,
  `NormedSpace.normBarrelledDim_le_rank_of_barrelledSpace`,
  `NormedSpace.exists_barrelledSpace_rank_eq_normBarrelledDim`,
  `NormedSpace.normBarrelledDim_le_nonMeager`, `NormedSpace.normBarrelledDim_le_continuum`:
  minimum Hamel dimension of infinite-dimensional barrelled normed spaces and its upper
  bounds (standard Lean axioms).
- `NormedSpace.boundingNumber_le_rank_of_barrelledSpace`,
  `NormedSpace.boundingNumber_le_normBarrelledDim`,
  `NormedSpace.aleph_one_le_normBarrelledDim`: bounding-number and uncountability lower bounds
  under standard Lean axioms via `NormedSpace.josefson_nissenzweig`.

## References

- P. Pérez Carreras and J. Bonet, *Barrelled Locally Convex Spaces*, North-Holland Math. Studies
  131 (1987).
- I. Tweddle and S. A. Saxon, *The dimension of barrelled normed spaces* / Saxon–Sánchez Ruiz
  results relating the least dimension of infinite-dimensional barrelled normed spaces to
  `b` and `non(ℳ)`.
* Damian Sobota, *A small remark on small-dimensional normed barrelled spaces*, arXiv:2511.13355
  (2026) (source licensed under CC BY 4.0).
-/

open Filter Set Topology
open scoped Cardinal ComplexOrder Pointwise Topology

universe u v

/-! ### Non-meager subspaces of normed spaces are barrelled -/

namespace BarrelledSpace

public section

/-- Every non-meager linear subspace `Y` of a normed space `E` over `ℝ` or `ℂ` is barrelled. -/
theorem of_not_isMeagre
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {Y : Submodule 𝕜 E} (hnm : ¬ IsMeagre (Y : Set E)) :
    BarrelledSpace 𝕜 Y := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds]
  intro T hT
  let K : Set E := closure (Subtype.val '' T)
  have hK_closed : IsClosed K := isClosed_closure
  have hY_cov : (Y : Set E) ⊆ ⋃ n : ℕ, ((n : ℝ) + 1) • K := by
    intro y hy
    obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent ⟨y, hy⟩).exists_pos
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hnorm : r ≤ ‖(n : ℝ) + 1‖ := by
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    have hmem_smul : (⟨y, hy⟩ : Y) ∈ ((n : ℝ) + 1) • T := by
      have hsub := hr ((n : ℝ) + 1) hnorm (Set.mem_singleton (⟨y, hy⟩ : Y))
      exact hsub
    rcases hmem_smul with ⟨t, ht, hyt⟩
    refine mem_iUnion.mpr ⟨n, Subtype.val t, subset_closure (mem_image_of_mem _ ht), ?_⟩
    exact congrArg Subtype.val hyt
  have hex_int : ∃ n : ℕ, (interior (((n : ℝ) + 1) • K)).Nonempty := by
    by_contra h
    push Not at h
    have hmeagre : IsMeagre (⋃ n : ℕ, ((n : ℝ) + 1) • K) := by
      refine isMeagre_iUnion fun n ↦ IsNowhereDense.isMeagre ?_
      have hcl : IsClosed (((n : ℝ) + 1) • K) :=
        (Homeomorph.smulOfNeZero ((n : ℝ) + 1) (by positivity)).isClosedMap K hK_closed
      rw [hcl.isNowhereDense_iff]
      exact h n
    exact hnm (hmeagre.mono hY_cov)
  obtain ⟨n, x, hx⟩ := hex_int
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [interior_smul₀ hn0 K] at hx
  rcases hx with ⟨z, hz_int, rfl⟩
  have hT_real_conv : Convex ℝ T := convex_RCLike_iff_convex_real.mp hT.convex
  have hK_conv : Convex ℝ K := (hT_real_conv.linear_image (Y.subtype.restrictScalars ℝ)).closure
  have hK_neg : ∀ e ∈ K, -e ∈ K := by
    have hsub : Subtype.val '' T ⊆ Neg.neg ⁻¹' K := by
      rintro _ ⟨t, ht, rfl⟩
      refine subset_closure ⟨-t, ?_, rfl⟩
      have ht' : ((-1 : 𝕜) • t) ∈ T := hT.balanced.smul_mem (by simp) ht
      simpa using ht'
    exact closure_minimal hsub (hK_closed.preimage continuous_neg)
  have hnegz_int : -z ∈ interior K := by
    rw [mem_interior_iff_mem_nhds] at hz_int ⊢
    have hpre_nhds : Neg.neg ⁻¹' K ∈ 𝓝 (-z) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hz_int)
    exact Filter.mem_of_superset hpre_nhds fun e he ↦ by
      simpa using hK_neg (-e) he
  have hzero_int : (0 : E) ∈ interior K := by
    have hmid : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) ∈ interior K :=
      hK_conv.interior hz_int hnegz_int (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  have hK_nhds : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero_int
  have hpre : Subtype.val ⁻¹' K = T := by
    refine Subset.antisymm (fun y hy ↦ ?_) (fun t ht ↦ subset_closure ⟨t, ht, rfl⟩)
    by_contra hyT
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp hT.isClosed.isOpen_compl y hyT
    obtain ⟨e, ⟨t, htT, rfl⟩, het⟩ := Metric.mem_closure_iff.mp hy r hr_pos
    have hball : t ∈ Metric.ball y r := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_comm] using het
    exact hr_sub hball htT
  rw [← hpre]
  exact continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hK_nhds)

end

end BarrelledSpace

/-! ### Minimum Hamel dimension of infinite-dimensional barrelled normed spaces -/

namespace NormedSpace

public section

private lemma nontrivial_of_not_finiteDimensional
    {𝕜 : Type*} {E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) : Nontrivial E := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hinf inferInstance

private lemma empty_interior_of_finiteDimensional
    {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F] :
    interior (F : Set E) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have htop : F = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rcases eq_or_ne z 0 with rfl | hz
    · exact F.zero_mem
    · obtain ⟨c, hc_ne, hc_lt⟩ :=
        NormedField.exists_norm_lt 𝕜 (div_pos hr_pos (norm_pos_iff.mpr hz))
      have hc0 : c ≠ 0 := norm_pos_iff.mp hc_ne
      have hx_mem : x ∈ F := interior_subset hx
      have hxz_ball : x + c • z ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (lt_div_iff₀ (norm_pos_iff.mpr hz)).mp hc_lt
      have hxz_mem : x + c • z ∈ F := interior_subset (hr_sub hxz_ball)
      have hcz_mem : c • z ∈ F := by
        simpa using F.sub_mem hxz_mem hx_mem
      simpa [inv_smul_smul₀ hc0] using F.smul_mem c⁻¹ hcz_mem
  have : FiniteDimensional 𝕜 E := by
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := htop ▸ inferInstance
    exact Module.Finite.equiv Submodule.topEquiv
  exact hinf this

/-- Every infinite-dimensional separable Banach space over `ℝ` or `ℂ` contains an
infinite-dimensional barrelled linear subspace of Hamel dimension at most `Cardinal.nonMeager`. -/
theorem exists_barrelledSpace_submodule_rank_le_nonMeager
    {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ Y : Submodule 𝕜 E,
      BarrelledSpace 𝕜 Y ∧ ¬ FiniteDimensional 𝕜 Y ∧
        Module.rank 𝕜 Y ≤ Cardinal.lift.{v, 0} Cardinal.nonMeager := by
  have : Nontrivial E := nontrivial_of_not_finiteDimensional hinf
  have : Nonempty E := ⟨0⟩
  have : PerfectSpace E := perfectSpace_of_module 𝕜 E
  obtain ⟨S, hS_nm, hS_card⟩ := TopologicalSpace.exists_not_isMeagre_card_le_nonMeager_of_polish E
  let Y : Submodule 𝕜 E := Submodule.span 𝕜 S
  have hY_nm : ¬ IsMeagre (Y : Set E) := fun hY ↦ hS_nm (hY.mono Submodule.subset_span)
  have hY_bar : BarrelledSpace 𝕜 Y := BarrelledSpace.of_not_isMeagre hY_nm
  have hY_inf : ¬ FiniteDimensional 𝕜 Y := by
    intro hY_fin
    have hcl : IsClosed (Y : Set E) := Submodule.isClosed_of_finiteDimensional Y
    have hint : interior (Y : Set E) = ∅ := empty_interior_of_finiteDimensional hinf Y
    have hnwd : IsNowhereDense (Y : Set E) := hcl.isNowhereDense_iff.mpr hint
    exact hY_nm hnwd.isMeagre
  have hY_rank : Module.rank 𝕜 Y ≤ Cardinal.lift.{v, 0} Cardinal.nonMeager :=
    (rank_span_le S).trans_eq hS_card
  exact ⟨Y, hY_bar, hY_inf, hY_rank⟩

/-- The minimum Hamel dimension of an infinite-dimensional barrelled normed space over `𝕜`
(in `Cardinal.{0}`). -/
noncomputable def normBarrelledDim (𝕜 : Type) [RCLike 𝕜] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      BarrelledSpace 𝕜 E ∧ ¬ FiniteDimensional 𝕜 E ∧ Module.rank 𝕜 E = κ}

/-- Definitional unfolding of `NormedSpace.normBarrelledDim`. -/
theorem normBarrelledDim_def (𝕜 : Type) [RCLike 𝕜] :
    normBarrelledDim 𝕜 =
      sInf {κ : Cardinal.{0} |
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
          BarrelledSpace 𝕜 E ∧ ¬ FiniteDimensional 𝕜 E ∧ Module.rank 𝕜 E = κ} := by
  rfl

/-- Any infinite-dimensional barrelled normed space `E : Type` has Hamel dimension at least
`normBarrelledDim 𝕜`. -/
theorem normBarrelledDim_le_of_barrelledSpace
    {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [BarrelledSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    normBarrelledDim 𝕜 ≤ Module.rank 𝕜 E := by
  rw [normBarrelledDim_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨E, inferInstance, inferInstance, inferInstance, hinf, rfl⟩

/-- Every infinite-dimensional separable Banach space gives a barrelled subspace of dimension
at most `Cardinal.nonMeager`, so `normBarrelledDim 𝕜 ≤ Cardinal.nonMeager`. -/
theorem normBarrelledDim_le_nonMeager (𝕜 : Type) [RCLike 𝕜] :
    normBarrelledDim 𝕜 ≤ Cardinal.nonMeager := by
  let E := lp (fun _ : ℕ ↦ 𝕜) 2
  have : TopologicalSpace.SeparableSpace E :=
    lp.separableSpace (E := fun _ : ℕ ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top
  have hE_inf : ¬ FiniteDimensional 𝕜 E := lp.not_finite (ι := ℕ) (𝕜 := 𝕜) (p := 2)
  obtain ⟨Y, hY_bar, hY_inf, hY_rank⟩ := exists_barrelledSpace_submodule_rank_le_nonMeager hE_inf
  exact (normBarrelledDim_le_of_barrelledSpace (𝕜 := 𝕜) (E := Y) hY_inf).trans
    (by simpa using hY_rank)

/-- ZFC continuum upper bound `normBarrelledDim 𝕜 ≤ 𝔠`. -/
theorem normBarrelledDim_le_continuum (𝕜 : Type) [RCLike 𝕜] :
    normBarrelledDim 𝕜 ≤ Cardinal.continuum :=
  (normBarrelledDim_le_nonMeager 𝕜).trans Cardinal.nonMeager_le_continuum

/-- Attainment of `normBarrelledDim 𝕜`: there exists an infinite-dimensional barrelled normed
space `E : Type` with `Module.rank 𝕜 E = normBarrelledDim 𝕜`. -/
theorem exists_barrelledSpace_rank_eq_normBarrelledDim (𝕜 : Type) [RCLike 𝕜] :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      BarrelledSpace 𝕜 E ∧ ¬ FiniteDimensional 𝕜 E ∧
        Module.rank 𝕜 E = normBarrelledDim 𝕜 := by
  let E₀ := lp (fun _ : ℕ ↦ 𝕜) 2
  have : TopologicalSpace.SeparableSpace E₀ :=
    lp.separableSpace (E := fun _ : ℕ ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top
  have hE₀_inf : ¬ FiniteDimensional 𝕜 E₀ := lp.not_finite (ι := ℕ) (𝕜 := 𝕜) (p := 2)
  obtain ⟨Y, hY_bar, hY_inf, -⟩ := exists_barrelledSpace_submodule_rank_le_nonMeager hE₀_inf
  have hne : {κ : Cardinal.{0} |
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
        BarrelledSpace 𝕜 E ∧ ¬ FiniteDimensional 𝕜 E ∧ Module.rank 𝕜 E = κ}.Nonempty :=
    ⟨Module.rank 𝕜 Y, Y, inferInstance, inferInstance, hY_bar, hY_inf, rfl⟩
  rw [normBarrelledDim_def]
  exact csInf_mem hne

/-- Universe-polymorphic minimality: every infinite-dimensional barrelled normed space `E : Type v`
over `𝕜 : Type` has Hamel dimension at least `Cardinal.lift.{v, 0} (normBarrelledDim 𝕜)`. -/
theorem normBarrelledDim_le_rank_of_barrelledSpace
    {𝕜 : Type} [RCLike 𝕜] {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [BarrelledSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.lift.{v, 0} (normBarrelledDim 𝕜) ≤ Module.rank 𝕜 E := by
  by_cases hbig : Cardinal.lift.{v, 0} Cardinal.continuum ≤ Module.rank 𝕜 E
  · exact (Cardinal.lift_le.mpr (normBarrelledDim_le_continuum 𝕜)).trans hbig
  · have hlt : Module.rank 𝕜 E < Cardinal.lift.{v, 0} Cardinal.continuum := not_le.mp hbig
    obtain ⟨κ, _, hκ_eq⟩ := Cardinal.lt_lift_iff.mp hlt
    let I : Type := κ.out
    let b := Module.Basis.ofVectorSpace 𝕜 E
    have hcard_eq :
        Cardinal.lift.{v, 0} #I = Cardinal.lift.{0, v} #(Module.Basis.ofVectorSpaceIndex 𝕜 E) := by
      rw [Cardinal.mk_out, hκ_eq, b.mk_eq_rank'', Cardinal.lift_uzero]
    obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hcard_eq
    let b' : Module.Basis I 𝕜 E := b.reindex e.symm
    let L : (I →₀ 𝕜) ≃ₗ[𝕜] E := b'.repr.symm
    let E' : Type := I →₀ 𝕜
    let instSemi : SeminormedAddCommGroup E' :=
      SeminormedAddCommGroup.induced E' E L.toLinearMap
    let instNormed : NormedAddCommGroup E' :=
      NormedAddCommGroup.ofSeparation fun x hx ↦ by
        have hx' : ‖L x‖ = 0 := hx
        exact L.injective (norm_eq_zero.mp hx')
    let instSpace : NormedSpace 𝕜 E' :=
      NormedSpace.induced 𝕜 E' E L.toLinearMap
    have hL_isom : Isometry (L : E' → E) := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      change dist (L x) (L y) = @dist E' instNormed.toDist x y
      have hdist : @dist E' instNormed.toDist x y =
          @norm E' instNormed.toNorm (-x + y) := instNormed.dist_eq x y
      rw [hdist]
      change dist (L x) (L y) = ‖L (-x + y)‖
      rw [map_add, map_neg, dist_eq_norm', neg_add_eq_sub, sub_eq_neg_add]
    have hLsymm_isom : Isometry (L.symm : E → E') := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      have h := hL_isom.dist_eq (L.symm x) (L.symm y)
      simpa using h.symm
    let hHomeo : E ≃ₜ E' :=
      ⟨L.symm.toEquiv, hLsymm_isom.continuous, hL_isom.continuous⟩
    have instBar : BarrelledSpace 𝕜 E' :=
      BarrelledSpace.of_isOpenMap_surjective L.symm.toLinearMap
        hLsymm_isom.continuous hHomeo.isOpenMap L.symm.surjective
    have hE'_inf : ¬ FiniteDimensional 𝕜 E' := fun hfin ↦
      hinf (Module.Finite.equiv L)
    have hle : normBarrelledDim 𝕜 ≤ Module.rank 𝕜 E' :=
      normBarrelledDim_le_of_barrelledSpace (𝕜 := 𝕜) (E := E') hE'_inf
    have hrank_E' : Module.rank 𝕜 E' = κ := by
      simp [E', I]
    calc
      Cardinal.lift.{v, 0} (normBarrelledDim 𝕜)
          ≤ Cardinal.lift.{v, 0} (Module.rank 𝕜 E') := Cardinal.lift_le.mpr hle
      _ = Cardinal.lift.{v, 0} κ := by rw [hrank_E']
      _ = Module.rank 𝕜 E := hκ_eq

end

end NormedSpace

/-! ### Bounding-number lower bound via the Josefson–Nissenzweig theorem -/

namespace NormedSpace

public section

private lemma opNorm_comp_toComplₗᵢ
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ψ : StrongDual 𝕜 (UniformSpace.Completion E)) :
    ‖ψ.comp (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).toContinuousLinearMap‖ = ‖ψ‖ := by
  let ι := (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).toContinuousLinearMap
  have hle₁ : ‖ψ.comp ι‖ ≤ ‖ψ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun x ↦ ?_
    calc
      ‖(ψ.comp ι) x‖ = ‖ψ (ι x)‖ := rfl
      _ ≤ ‖ψ‖ * ‖ι x‖ := ψ.le_opNorm (ι x)
      _ = ‖ψ‖ * ‖x‖ := by
        congr 1
        exact (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E)).norm_map x
  have hle₂ : ‖ψ‖ ≤ ‖ψ.comp ι‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hclosed : IsClosed {z : UniformSpace.Completion E | ‖ψ z‖ ≤ ‖ψ.comp ι‖ * ‖z‖} :=
      isClosed_le ψ.continuous.norm (continuous_const.mul continuous_norm)
    have hdense : DenseRange ((↑) : E → UniformSpace.Completion E) :=
      UniformSpace.Completion.denseRange_coe
    refine hdense.induction_on y hclosed fun x ↦ ?_
    calc
      ‖ψ (x : UniformSpace.Completion E)‖ = ‖(ψ.comp ι) x‖ := rfl
      _ ≤ ‖ψ.comp ι‖ * ‖x‖ := (ψ.comp ι).le_opNorm x
      _ = ‖ψ.comp ι‖ * ‖(x : UniformSpace.Completion E)‖ := by
        rw [UniformSpace.Completion.norm_coe]
  exact le_antisymm hle₁ hle₂

private lemma nat_eventually_ge_find_bound
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℕ → StrongDual 𝕜 E} (hf : IsWeakStarNullUnitDualSeq f) :
    ∀ (x : E) (k : ℕ), ∃ N : ℕ, ∀ n ≥ N, ‖f n x‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
  intro x k
  have hlim : Tendsto (fun n ↦ ‖f n x‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using ((isWeakStarNullUnitDualSeq_iff.mp hf).2 x).norm
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (1 / ((k : ℝ) + 1)) hpos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
  exact hdist.le

/-- **Bounding-number lower bound for barrelled normed spaces**: every infinite-dimensional
barrelled normed space `E` over `ℝ` or `ℂ` has Hamel dimension at least the bounding number
`Cardinal.boundingNumber`. -/
theorem boundingNumber_le_rank_of_barrelledSpace
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [BarrelledSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    Cardinal.lift.{v, 0} Cardinal.boundingNumber ≤ Module.rank 𝕜 E := by
  classical
  let C := UniformSpace.Completion E
  let ι := (UniformSpace.Completion.toComplₗᵢ (𝕜 := 𝕜) (E := E))
  have hC_inf : ¬ FiniteDimensional 𝕜 C := by
    intro hC_fin
    exact hinf (Module.Finite.of_injective ι.toLinearMap ι.injective)
  obtain ⟨g, hg⟩ := josefson_nissenzweig (𝕜 := 𝕜) (E := C) hC_inf
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ (g n).comp ι.toContinuousLinearMap
  have hf_norm : ∀ n : ℕ, ‖f n‖ = 1 := fun n ↦
    (opNorm_comp_toComplₗᵢ (g n)).trans ((isWeakStarNullUnitDualSeq_iff.mp hg).1 n)
  have hf_weak : ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := fun x ↦
    (isWeakStarNullUnitDualSeq_iff.mp hg).2 (ι x)
  have hf : IsWeakStarNullUnitDualSeq f := isWeakStarNullUnitDualSeq_iff.mpr ⟨hf_norm, hf_weak⟩
  by_contra hnot
  have hlt : Module.rank 𝕜 E < Cardinal.lift.{v, 0} Cardinal.boundingNumber := not_le.mp hnot
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let B := Module.Basis.ofVectorSpaceIndex 𝕜 E
  have hB_lt : #B < Cardinal.lift.{v, 0} Cardinal.boundingNumber := by
    simpa [B, b.mk_eq_rank''] using hlt
  have hex : ∀ (w : B) (k : ℕ), ∃ N : ℕ, ∀ n ≥ N, ‖f n (b w)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
    fun w k ↦ nat_eventually_ge_find_bound hf (b w) k
  let φ : B → ℕ → ℕ := fun w k ↦ Nat.find (hex w k)
  let ℱ : Set (ℕ → ℕ) := Set.range φ
  have hℱ_lift : Cardinal.lift.{v, 0} #ℱ < Cardinal.lift.{v, 0} Cardinal.boundingNumber := by
    have hle : Cardinal.lift.{v, 0} #ℱ ≤ #B := by
      simpa [ℱ, Cardinal.lift_id] using (Cardinal.mk_range_le_lift (f := φ))
    exact hle.trans_lt hB_lt
  have hℱ_lt : #ℱ < Cardinal.boundingNumber := Cardinal.lift_lt.mp hℱ_lift
  obtain ⟨h, hh⟩ :=
    Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hℱ_lt)
  let u : ℕ → ℕ := Nat.rec (h 0 + 1) (fun k prev ↦ max (prev + 1) (h (k + 1) + 1))
  have hu_step : ∀ k : ℕ, u k < u (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (u k)) (le_max_left _ _)
  have hu_strict : StrictMono u := strictMono_nat_of_lt_succ hu_step
  have hu_gt_h : ∀ k : ℕ, h k < u k := by
    intro k
    cases k with
    | zero => exact Nat.lt_succ_self (h 0)
    | succ k => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (h (k + 1))) (le_max_right _ _)
  have hu_gt : ∀ n : ℕ, ∃ k : ℕ, n < u k := fun n ↦
    ⟨n + 1, Nat.lt_of_le_of_lt (hu_strict.id_le n) (hu_step n)⟩
  let a : ℕ → ℕ := fun n ↦ @Nat.find (fun k ↦ n < u k) (Classical.decPred _) (hu_gt n)
  have ha_tendsto : Tendsto a atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨u M, fun n hn ↦ ?_⟩
    by_contra hle
    have hlt' : a n < M := not_le.mp hle
    have hu_le : u (a n) ≤ u M := hu_strict.monotone hlt'.le
    have hspec : n < u (a n) :=
      @Nat.find_spec (fun k ↦ n < u k) (Classical.decPred _) (hu_gt n)
    omega
  have hbasis_bdd : ∀ w : B, ∃ Cw : ℝ, ∀ n : ℕ, ‖((a n : ℝ) : 𝕜) • f n (b w)‖ ≤ Cw := by
    intro w
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hh (φ w) (mem_range_self w))
    let M₀ : ℕ := u (K + 1)
    let S₀ : Finset ℕ := Finset.range (M₀ + 1)
    have hS₀ : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M₀)⟩
    let Cw : ℝ := max 1 (S₀.sup' hS₀ (fun n ↦ ‖((a n : ℝ) : 𝕜) • f n (b w)‖))
    refine ⟨Cw, fun n ↦ ?_⟩
    by_cases hn : n ≤ M₀
    · refine le_trans ?_ (le_max_right 1 _)
      exact Finset.le_sup' (f := fun m ↦ ‖((a m : ℝ) : 𝕜) • f m (b w)‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · have hM₀_lt : M₀ < n := not_le.mp hn
      have ha_gt : K + 1 < a n := by
        by_contra hle
        have hle' : a n ≤ K + 1 := not_lt.mp hle
        have hu_le : u (a n) ≤ u (K + 1) := hu_strict.monotone hle'
        have hspec : n < u (a n) :=
          @Nat.find_spec (fun k ↦ n < u k) (Classical.decPred _) (hu_gt n)
        dsimp [M₀] at hM₀_lt
        omega
      let k : ℕ := a n - 1
      have hak : a n = k + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hk_ge : K ≤ k := by omega
      have hk_lt : k < a n := by omega
      have huk_le : u k ≤ n :=
        not_lt.mp (@Nat.find_min (fun m ↦ n < u m) (Classical.decPred _) (hu_gt n) k hk_lt)
      have hφ_le : φ w k ≤ n := (hK k hk_ge).trans ((hu_gt_h k).le.trans huk_le)
      have hfn_le : ‖f n (b w)‖ ≤ (1 : ℝ) / ((k : ℝ) + 1) :=
        Nat.find_spec (hex w k) n hφ_le
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc
        ‖((a n : ℝ) : 𝕜) • f n (b w)‖
            = ((k : ℝ) + 1) * ‖f n (b w)‖ := by
              rw [hak, Nat.cast_add, Nat.cast_one, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
                abs_of_pos hk_pos]
        _ ≤ ((k : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) + 1)) := by gcongr
        _ = 1 := by field_simp [hk_pos.ne']
        _ ≤ Cw := le_max_left 1 _
  let gseq : ℕ → StrongDual 𝕜 E := fun n ↦ ((a n : ℝ) : 𝕜) • f n
  have hpointwise : ∀ x : E, BddAbove (Set.range fun n ↦ ‖gseq n x‖) := by
    intro x
    let supp := (b.repr x).support
    choose Cfun hCfun using hbasis_bdd
    refine ⟨∑ w ∈ supp, ‖b.repr x w‖ * Cfun w, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hx_eq : x = ∑ w ∈ supp, b.repr x w • b w := by
      have hlin := b.linearCombination_repr x
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    calc
      ‖gseq n x‖ = ‖∑ w ∈ supp, b.repr x w * gseq n (b w)‖ := by
        conv_lhs => rw [hx_eq]
        simp [map_sum, map_smul, smul_eq_mul]
      _ ≤ ∑ w ∈ supp, ‖b.repr x w * gseq n (b w)‖ := norm_sum_le _ _
      _ = ∑ w ∈ supp, ‖b.repr x w‖ * ‖gseq n (b w)‖ := by simp [norm_mul]
      _ ≤ ∑ w ∈ supp, ‖b.repr x w‖ * Cfun w := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hCfun w n) (norm_nonneg _)
  let p : ℕ → Seminorm 𝕜 E := fun n ↦ (normSeminorm 𝕜 𝕜).comp (gseq n).toLinearMap
  have hp_bdd : BddAbove (Set.range p) := Seminorm.bddAbove_range_iff.mpr hpointwise
  have hp_cont : ∀ n : ℕ, Continuous (p n) := fun n ↦ (gseq n).continuous.norm
  have hsup_cont : Continuous ⇑(⨆ n, p n) := by
    have h := Seminorm.continuous_iSup p hp_cont hp_bdd
    rwa [← Seminorm.coe_iSup_eq hp_bdd] at h
  obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := Seminorm.bound_of_continuous_normedSpace (⨆ n, p n) hsup_cont
  have hnorm_le : ∀ n : ℕ, (a n : ℝ) ≤ C₀ := by
    intro n
    have hg_le : ‖gseq n‖ ≤ C₀ := by
      refine ContinuousLinearMap.opNorm_le_bound (gseq n) hC₀_pos.le fun x ↦ ?_
      have h1 : p n x ≤ (⨆ m, p m) x := by
        rw [Seminorm.iSup_apply hp_bdd]
        exact le_ciSup (hpointwise x) n
      exact h1.trans (hC₀_le x)
    have hg_norm : ‖gseq n‖ = (a n : ℝ) := by
      simp [gseq, norm_smul, hf_norm n]
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt C₀
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop_atTop.mp ha_tendsto M)
  have hM_le : (M : ℝ) ≤ (a n : ℝ) := Nat.cast_le.mpr (hn n le_rfl)
  linarith [hnorm_le n]

/-- Bounding-number lower bound for `normBarrelledDim`:
`Cardinal.boundingNumber ≤ normBarrelledDim 𝕜`. -/
theorem boundingNumber_le_normBarrelledDim (𝕜 : Type) [RCLike 𝕜] :
    Cardinal.boundingNumber ≤ normBarrelledDim 𝕜 := by
  obtain ⟨E, _, _, hBar, hinf, hrank⟩ := exists_barrelledSpace_rank_eq_normBarrelledDim 𝕜
  have h := boundingNumber_le_rank_of_barrelledSpace (𝕜 := 𝕜) (E := E) hinf
  simpa [hrank] using h

/-- Standard uncountability lower bound: `ℵ₁ ≤ normBarrelledDim 𝕜`. -/
theorem aleph_one_le_normBarrelledDim (𝕜 : Type) [RCLike 𝕜] :
    Cardinal.aleph 1 ≤ normBarrelledDim 𝕜 :=
  Cardinal.aleph_one_le_boundingNumber.trans (boundingNumber_le_normBarrelledDim 𝕜)

end

end NormedSpace
