module

public import PaperLib.Analysis.BanachLocalTheory.CrudeRepresentability

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Mazur Perturbations, Finite-Codimensional Embeddings, and FDD Extraction

This module develops Mazur's finite-codimensional perturbation lemma, finite-dimensional embeddings
into closed subspaces of finite codimension, and Mazur's finite-dimensional decomposition (FDD)
extraction theorem:

1. **Mazur perturbations (`Submodule.exists_closed_cofg_mazur`):**
   Given a closed subspace `W ≤ X`, a finite-dimensional subspace `E ≤ X`, and `δ > 0`, constructs
   a closed finite-codimensional subspace `N ≤ W` satisfying `(1 - δ) * ‖x‖ ≤ ‖x + z‖` for all
   `x ∈ E` and `z ∈ N`.
2. **Finite-codimensional embeddings
   (`Submodule.exists_continuousLinearEquiv_cofg_of_not_finiteDimensional`):**
   Every finite-dimensional subspace `E ≤ X` of an infinite-dimensional normed space `X` embeds into
   any closed `CoFG` subspace `Z ≤ X` with distortion `≤ 25 ^ finrank 𝕜 (X ⧸ Z)`, and
   `Submodule.not_exists_continuousLinearEquiv_cofg_bound_twentyfive` shows that no uniform bound
   `25` independent of `finrank 𝕜 (X ⧸ Z)` can hold.
3. **Mazur FDD extraction (`NormedSpace.exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof`):**
   Extracts a sequence `(H j)` of finite-dimensional copies of `(F j)` inside `Y` with canonical
   projections `P j : Z →L[𝕜] Z` onto `⨆ i ≤ j, H i` inside `Z = (⨆ j, H j).topologicalClosure`
   satisfying `‖P j‖ ≤ 1 + γ`, `P j ∘L P k = P (min j k)`, and `P j z → z`.

## Main declarations

* `Submodule.exists_closed_cofg_mazur`, `Submodule.exists_closed_cofg_mazur_of_cofg`
* `Submodule.exists_continuousLinearEquiv_codim_le_one_of_not_finiteDimensional`,
  `Submodule.exists_continuousLinearEquiv_cofg_of_not_finiteDimensional`,
  `Submodule.not_exists_continuousLinearEquiv_cofg_bound_twentyfive`
* `NormedSpace.exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof`,
  `NormedSpace.IsFinitelyCrudelyRepresentableInCof.exists_mazur_fdd`

## References

* François Netillard, *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An
  extension of a theorem by M.I. Ostrovskii*, arXiv:2209.11828 (2022) (source licensed under CC
  BY 4.0).
-/

open Filter Set Topology
open scoped ENNReal NNReal

@[expose] public section

section Helpers

private def submoduleLIEOfEq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {A B : Submodule 𝕜 X} (h : A = B) :
    A ≃ₗᵢ[𝕜] B :=
  { LinearEquiv.ofEq A B h with norm_map' := fun _ ↦ rfl }

private lemma opNorm_comp_linearIsometryEquiv' {𝕜 E F F' : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F'] (T : E ≃L[𝕜] F) (e : F ≃ₗᵢ[𝕜] F') :
    ‖((T.trans e.toContinuousLinearEquiv : E ≃L[𝕜] F') : E →L[𝕜] F')‖ = ‖(T : E →L[𝕜] F)‖ ∧
      ‖((T.trans e.toContinuousLinearEquiv).symm : F' →L[𝕜] E)‖ = ‖(T.symm : F →L[𝕜] E)‖ := by
  let U := T.trans e.toContinuousLinearEquiv
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖e (T x)‖ ≤ _; rw [e.norm_map]; exact (T : E →L[𝕜] F).le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [U, e.norm_map] using (U : E →L[𝕜] F').le_opNorm x
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      change ‖T.symm (e.symm y)‖ ≤ _
      exact ((T.symm : F →L[𝕜] E).le_opNorm _).trans_eq (by rw [e.symm.norm_map])
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      calc ‖T.symm y‖ = ‖U.symm (e y)‖ := by simp [U]
        _ ≤ ‖(U.symm : F' →L[𝕜] E)‖ * ‖e y‖ := (U.symm : F' →L[𝕜] E).le_opNorm _
        _ = ‖(U.symm : F' →L[𝕜] E)‖ * ‖y‖ := by rw [e.norm_map]

end Helpers

/-! ### 1. Mazur Perturbation and Finite-Codimensional Embeddings -/

namespace Submodule

section MazurCofg

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Mazur perturbation lemma**: given a closed subspace `W ≤ X`, a finite-dimensional subspace
`E ≤ X`, and `δ > 0`, there exists a closed subspace `N ≤ W` of finite codimension in `W` such
that `(1 - δ) * ‖x‖ ≤ ‖x + z‖` for all `x ∈ E` and `z ∈ N`. -/
theorem exists_closed_cofg_mazur (W : Submodule 𝕜 X) (hW_closed : IsClosed (W : Set X))
    (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E] {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ N : Submodule 𝕜 X, N ≤ W ∧ IsClosed (N : Set X) ∧ (N.comap W.subtype).CoFG ∧
      ∀ x ∈ E, ∀ z ∈ N, (1 - δ) * ‖x‖ ≤ ‖x + z‖ := by
  classical
  have hE_proper : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ))
    (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hδ0))
  have hdual : ∀ y : E, y ∈ s → ∃ g : StrongDual 𝕜 X, ‖g‖ = 1 ∧ g (y : X) = 1 := fun y hy ↦ by
    have hyn : ‖(y : X)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs_sub hy
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector 𝕜 (y : X) (by rw [hyn]; norm_num)
    exact ⟨g, hg1, by rw [hg2, hyn, RCLike.ofReal_one]⟩
  choose g hg_norm hg_val using fun y : s ↦ hdual y.val y.property
  let N : Submodule 𝕜 X := W ⊓ ⨅ y : s, (g y).ker
  have hN_closed : IsClosed (N : Set X) := hW_closed.inter <| by
    rw [show ((⨅ y : s, (g y).ker : Submodule 𝕜 X) : Set X) = ⋂ y : s, ((g y).ker : Set X) by
      ext x; simp]
    exact isClosed_iInter fun y ↦ (g y).isClosed_ker
  have hN_cofg : (N.comap W.subtype).CoFG := by
    have hs_fintype : Fintype s := hs_fin.fintype
    have hker_cofg : ∀ y : s, (((g y).comp W.subtypeL).ker).CoFG := fun y ↦
      Module.Finite.equiv (((g y).comp W.subtypeL).toLinearMap).quotKerEquivRange.symm
    have hfin_inf : ∀ t : Finset s, (⨅ y ∈ t, ((g y).comp W.subtypeL).ker).CoFG := fun t ↦ by
      induction t using Finset.induction with
      | empty => simp [Submodule.CoFG.top]
      | insert a t' _ ih => rw [Finset.iInf_insert]; exact (hker_cofg a).inf ih
    rw [show N.comap W.subtype = ⨅ y ∈ (Finset.univ : Finset s), ((g y).comp W.subtypeL).ker by
      ext w; simp [N]]
    exact hfin_inf Finset.univ
  refine ⟨N, inf_le_left, hN_closed, hN_cofg, fun x hxE z hzN ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let x₀ : E := ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, E.smul_mem _ hxE⟩
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; change ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1
    simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀_sphere)
  have hxy_norm : ‖(x₀ : X) - (y : X)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hxy
  let ys : s := ⟨y, hys⟩
  have hgz : g ys z = 0 := (Submodule.mem_iInf _).mp hzN.2 ys
  have hgx0 : 1 - δ ≤ ‖g ys (x₀ : X)‖ := by
    have hdiff : ‖g ys ((x₀ : X) - (y : X))‖ ≤ δ :=
      ((g ys).le_opNorm _).trans (by rw [hg_norm ys, one_mul]; exact hxy_norm.le)
    have htri := norm_add_le (g ys (x₀ : X)) (-(g ys ((x₀ : X) - (y : X))))
    rw [← sub_eq_add_neg, ← map_sub, sub_sub_cancel, hg_val ys, norm_one, norm_neg] at htri
    linarith
  have hgx : (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := by
    have hscale : g ys (x₀ : X) = ((‖x‖⁻¹ : ℝ) : 𝕜) * g ys x := by
      change g ys (((‖x‖⁻¹ : ℝ) : 𝕜) • x) = _; rw [map_smul, smul_eq_mul]
    rw [hscale, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx_pos)] at hgx0
    calc (1 - δ) * ‖x‖ ≤ (‖x‖⁻¹ * ‖g ys x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hgx0 hx_pos.le
      _ = ‖g ys x‖ := by field_simp [hx_pos.ne']
  calc (1 - δ) * ‖x‖ ≤ ‖g ys x‖ := hgx
    _ = ‖g ys (x + z)‖ := by rw [map_add, hgz, add_zero]
    _ ≤ ‖g ys‖ * ‖x + z‖ := (g ys).le_opNorm _
    _ = ‖x + z‖ := by rw [hg_norm ys, one_mul]

/-- **Mazur perturbation lemma** specialized to a closed finite-codimensional subspace `W ≤ X`,
yielding `N.CoFG` directly in `X`. -/
theorem exists_closed_cofg_mazur_of_cofg (W : Submodule 𝕜 X) (hW_closed : IsClosed (W : Set X))
    (hW_cofg : W.CoFG) (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E] {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ N : Submodule 𝕜 X, N ≤ W ∧ IsClosed (N : Set X) ∧ N.CoFG ∧
      ∀ x ∈ E, ∀ z ∈ N, (1 - δ) * ‖x‖ ≤ ‖x + z‖ := by
  obtain ⟨N, hNW, hNc, hNcofg, hmaz⟩ := exists_closed_cofg_mazur W hW_closed E hδ0
  exact ⟨N, hNW, hNc, CoFG.of_comap_subtype hNW hW_cofg hNcofg, hmaz⟩

end MazurCofg

section CofgEmbedding

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma finrank_quotient_comap_le {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (Z E : Submodule 𝕜 X) [FiniteDimensional 𝕜 (X ⧸ Z)] :
    Module.finrank 𝕜 (E ⧸ (E ⊓ Z).comap E.subtype) ≤ Module.finrank 𝕜 (X ⧸ Z) := by
  let f : E →ₗ[𝕜] X ⧸ Z := Z.mkQ.comp E.subtype
  have hker : LinearMap.ker f = (E ⊓ Z).comap E.subtype := by ext x; simp [f]
  have he : (E ⧸ (E ⊓ Z).comap E.subtype) ≃ₗ[𝕜] LinearMap.range f := by
    rw [← hker]; exact f.quotKerEquivRange
  rw [he.finrank_eq]; exact Submodule.finrank_le _

/-- **Codimension-at-most-one Mazur embedding**: in an infinite-dimensional normed space `X`,
any finite-dimensional subspace `E ≤ X` intersecting a closed `CoFG` subspace `Z ≤ X` in
codimension at most `1` inside `E` (in particular whenever `Module.finrank 𝕜 (X ⧸ Z) ≤ 1`) embeds
into `Z` with distortion at most `25`. -/
theorem exists_continuousLinearEquiv_codim_le_one_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX_inf : ¬ FiniteDimensional 𝕜 X) {Z : Submodule 𝕜 X} (hZc : IsClosed (Z : Set X))
    (hZcofg : Z.CoFG) (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E]
    (hcodim : Module.finrank 𝕜 (E ⧸ (E ⊓ Z).comap E.subtype) ≤ 1) :
    ∃ F : Submodule 𝕜 Z, ∃ T : E ≃L[𝕜] F, ∀ x : E, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 25 * ‖x‖ := by
  let E₀ : Submodule 𝕜 E := (E ⊓ Z).comap E.subtype
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcodim with h0 | h1
  · have hE₀_top : E₀ = ⊤ := Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp h0)
    have hEZ : E ≤ Z := fun x hx ↦ (show (⟨x, hx⟩ : E) ∈ E₀ from hE₀_top ▸ trivial).2
    let F : Submodule 𝕜 Z := E.comap Z.subtype
    let T₀ : E ≃ₗᵢ[𝕜] F :=
      { toFun := fun x ↦ ⟨⟨x.val, hEZ x.property⟩, x.property⟩, invFun :=
          fun y ↦ ⟨y.val.val, y.property⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    refine ⟨F, T₀.toContinuousLinearEquiv, fun x ↦ ?_⟩
    rw [show ‖T₀.toContinuousLinearEquiv x‖ = ‖x‖ from T₀.norm_map x]
    exact ⟨le_rfl, by linarith [norm_nonneg x]⟩
  · have hE₀_ne_top : E₀ ≠ ⊤ := fun htop ↦ by
      have : Subsingleton (E ⧸ E₀) := Submodule.Quotient.subsingleton_iff.mpr htop
      have h0 : Module.finrank 𝕜 (E ⧸ E₀) = 0 := Module.finrank_zero_of_subsingleton
      exact absurd h0 (h1 ▸ one_ne_zero)
    obtain ⟨u, hu⟩ : ∃ u : E, u ∉ E₀ := by
      by_contra hnone; push Not at hnone; exact hE₀_ne_top (eq_top_iff.mpr fun x _ ↦ hnone x)
    obtain ⟨e₀, he₀_not, he₀_norm, he₀_dist⟩ :=
      riesz_lemma_of_lt_one E₀.isClosed_of_finiteDimensional ⟨u, hu⟩ (r := 1 / 2) (by norm_num)
    let v₀ : E ⧸ E₀ := E₀.mkQ e₀
    have hv₀ : v₀ ≠ 0 := by simpa [v₀, Submodule.Quotient.mk_eq_zero] using he₀_not
    let toSpan : 𝕜 →ₗ[𝕜] (E ⧸ E₀) := LinearMap.toSpanSingleton 𝕜 (E ⧸ E₀) v₀
    have htoSpan_inj : Function.Injective toSpan := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_toSpanSingleton 𝕜 hv₀]
    have htoSpan_surj : Function.Surjective toSpan := by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀, h1])
    let eQ : 𝕜 ≃ₗ[𝕜] (E ⧸ E₀) := LinearEquiv.ofBijective toSpan ⟨htoSpan_inj, htoSpan_surj⟩
    let φ : E →ₗ[𝕜] 𝕜 := eQ.symm.toLinearMap.comp E₀.mkQ
    have hφ_sub (x : E) : x - φ x • e₀ ∈ E₀ := by
      have hmk : E₀.mkQ (x - φ x • e₀) = 0 := by
        have hx_eq : E₀.mkQ x = eQ (φ x) := (eQ.apply_symm_apply (E₀.mkQ x)).symm
        change E₀.mkQ x - φ x • v₀ = 0; rw [hx_eq]; change toSpan (φ x) - φ x • v₀ = 0
        simp [toSpan]
      exact (Submodule.Quotient.mk_eq_zero E₀).mp hmk
    have hφ_bound (x : E) : ‖φ x‖ ≤ 2 * ‖x‖ := by
      by_cases h0 : φ x = 0
      · simp [h0, norm_nonneg]
      have hdist := he₀_dist _ (E₀.neg_mem (E₀.smul_mem (φ x)⁻¹ (hφ_sub x)))
      have hident : e₀ - -((φ x)⁻¹ • (x - φ x • e₀)) = (φ x)⁻¹ • x := by
        rw [sub_neg_eq_add, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul]; abel
      rw [hident, norm_smul, norm_inv] at hdist
      have hpos : 0 < ‖φ x‖ := norm_pos_iff.mpr h0
      calc ‖φ x‖ = 2 * ‖φ x‖ * (1 / 2 : ℝ) := by ring
        _ ≤ 2 * ‖φ x‖ * (‖φ x‖⁻¹ * ‖x‖) := by gcongr
        _ = 2 * ‖x‖ := by field_simp [hpos.ne']
    have hy_bound (x : E) : ‖x - φ x • e₀‖ ≤ 3 * ‖x‖ := by
      calc ‖x - φ x • e₀‖ ≤ ‖x‖ + ‖φ x • e₀‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖φ x‖ := by rw [norm_smul, he₀_norm, mul_one]
        _ ≤ ‖x‖ + 2 * ‖x‖ := by gcongr; exact hφ_bound x
        _ = 3 * ‖x‖ := by ring
    obtain ⟨N, hNZ, _, hNcofg, hmaz⟩ :=
      exists_closed_cofg_mazur Z hZc (E ⊓ Z) (δ := 1 / 2) (by norm_num)
    have hN_cofg : N.CoFG := CoFG.of_comap_subtype hNZ hZcofg hNcofg
    have hN_inf : ¬ FiniteDimensional 𝕜 N := fun _ ↦ hX_inf (Module.Finite.of_submodule_quotient N)
    obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := N) fun hbot ↦
      hN_inf (by rw [hbot]; infer_instance)
    let z₁ : X := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hz₁_N : z₁ ∈ N := N.smul_mem _ hwN
    have hz₁_norm : ‖z₁‖ = 1 := by
      simp [z₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    let S : E →ₗ[𝕜] Z :=
      { toFun := fun x ↦
          ⟨(5 : 𝕜) • (((x : X) - φ x • (e₀ : X)) + φ x • z₁),
            Z.smul_mem 5 (Z.add_mem (hφ_sub x).2 (Z.smul_mem _ (hNZ hz₁_N)))⟩
        map_add' := fun x₁ x₂ ↦ by ext; simp only [Submodule.coe_add, map_add, add_smul]; module
        map_smul' := fun c x ↦ by
          ext; simp only [SetLike.val_smul, map_smul, smul_eq_mul, RingHom.id_apply]; module }
    have hS_bounds (x : E) : ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ 25 * ‖x‖ := by
      let y : X := (x : X) - φ x • (e₀ : X); let z : X := φ x • z₁
      have hz_norm : ‖z‖ = ‖φ x‖ := by simp [z, norm_smul, hz₁_norm]
      have hS_norm : ‖S x‖ = 5 * ‖y + z‖ := by
        change ‖(5 : 𝕜) • (y + z)‖ = 5 * ‖y + z‖
        rw [norm_smul, show ‖(5 : 𝕜)‖ = 5 by norm_num]
      have hmaz_yz : (1 / 2 : ℝ) * ‖y‖ ≤ ‖y + z‖ := by
        linarith [hmaz y (hφ_sub x) z (N.smul_mem _ hz₁_N)]
      have hrev : ‖z‖ - ‖y‖ ≤ ‖y + z‖ := by
        have htri := norm_add_le (y + z) (-y); rw [add_neg_cancel_comm, norm_neg] at htri; linarith
      have hx_le_yz : ‖x‖ ≤ ‖y‖ + ‖φ x‖ := by
        have hx_eq : (x : X) = y + φ x • (e₀ : X) := by simp [y]
        calc ‖x‖ = ‖y + φ x • (e₀ : X)‖ := by rw [← Submodule.norm_coe, hx_eq]
          _ ≤ ‖y‖ + ‖φ x • (e₀ : X)‖ := norm_add_le _ _
          _ = ‖y‖ + ‖φ x‖ := by rw [norm_smul, show ‖(e₀ : X)‖ = 1 from he₀_norm, mul_one]
      refine ⟨by rw [hS_norm]; linarith, ?_⟩
      rw [hS_norm]
      calc 5 * ‖y + z‖ ≤ 5 * (‖y‖ + ‖z‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le y z) (by norm_num)
        _ = 5 * (‖y‖ + ‖φ x‖) := by rw [hz_norm]
        _ ≤ 5 * (3 * ‖x‖ + 2 * ‖x‖) := by gcongr <;> [exact hy_bound x; exact hφ_bound x]
        _ = 25 * ‖x‖ := by ring
    have hS_inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun x hx ↦
      norm_eq_zero.mp (le_antisymm (by have h := (hS_bounds x).1; rwa [hx, norm_zero] at h)
        (norm_nonneg x))
    let F : Submodule 𝕜 Z := LinearMap.range S
    let e₀S : E ≃ₗ[𝕜] F := LinearEquiv.ofInjective S hS_inj
    exact ⟨F, e₀S.toContinuousLinearEquivOfBounds 25 1 (fun x ↦ (hS_bounds x).2) (fun f ↦ by
      obtain ⟨x, rfl⟩ := e₀S.surjective f; rw [e₀S.symm_apply_apply, one_mul]
      exact (hS_bounds x).1), fun x ↦ hS_bounds x⟩

private lemma exists_continuousLinearEquiv_cofg_aux (d : ℕ) :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
      ¬ FiniteDimensional 𝕜 X → ∀ {Z : Submodule 𝕜 X}, IsClosed (Z : Set X) → Z.CoFG →
      Module.finrank 𝕜 (X ⧸ Z) = d → ∀ E : Submodule 𝕜 X, [FiniteDimensional 𝕜 E] →
      ∃ F : Submodule 𝕜 Z, ∃ T : E ≃L[𝕜] F,
        ∀ x : E, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (25 : ℝ) ^ d * ‖x‖ := by
  induction d with
  | zero =>
    intro X _ _ _ Z _ _ h0 E hE
    have hZ_top : Z = ⊤ := Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp h0)
    let F : Submodule 𝕜 Z := E.comap Z.subtype
    let T₀ : E ≃ₗᵢ[𝕜] F :=
      { toFun := fun x ↦ ⟨⟨x.val, hZ_top ▸ trivial⟩, x.property⟩, invFun :=
          fun y ↦ ⟨y.val.val, y.property⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    exact ⟨F, T₀.toContinuousLinearEquiv, fun x ↦ by simp [T₀.norm_map x]⟩
  | succ k ih =>
    intro X _ _ hX_inf Z hZc hZcofg hdim E hE
    let b := Module.finBasisOfFinrankEq 𝕜 (X ⧸ Z) hdim
    let H' : Submodule 𝕜 (X ⧸ Z) := Submodule.span 𝕜 (Set.range fun i : Fin k ↦ b i.castSucc)
    have hH'_fin : Module.finrank 𝕜 H' = k := by
      have hli : LinearIndependent 𝕜 (fun i : Fin k ↦ b i.castSucc) :=
        b.linearIndependent.comp Fin.castSucc (fun _ _ h ↦ Fin.castSucc_injective _ h)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let W : Submodule 𝕜 X := H'.comap Z.mkQ
    have hZW : Z ≤ W := fun z hz ↦ by
      change Z.mkQ z ∈ H'
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Z).mpr hz]; exact H'.zero_mem
    have hW_closed : IsClosed (W : Set X) := isClosed_mono_of_finiteDimensional_quotient hZc hZW
    have hW_map : W.map Z.mkQ = H' := Submodule.map_comap_eq_of_surjective Z.mkQ_surjective H'
    have hW_dim1 : Module.finrank 𝕜 (X ⧸ W) = 1 := by
      have heq := (Z.quotientQuotientEquivQuotient W hZW).finrank_eq
      rw [hW_map] at heq
      have hadd := Submodule.finrank_quotient_add_finrank H'
      rw [hH'_fin, hdim, heq] at hadd
      omega
    have hW_cofg : W.CoFG := Module.finite_of_finrank_eq_succ hW_dim1
    obtain ⟨F₁, T₁, hT₁⟩ :=
      exists_continuousLinearEquiv_codim_le_one_of_not_finiteDimensional hX_inf hW_closed hW_cofg
        E ((finrank_quotient_comap_le W E).trans_eq hW_dim1)
    have hW_inf : ¬ FiniteDimensional 𝕜 W := fun _ ↦ hX_inf (Module.Finite.of_submodule_quotient W)
    let Z' : Submodule 𝕜 W := Z.comap W.subtype
    let qWZ : W →ₗ[𝕜] H' :=
      (Z.mkQ.comp W.subtype).codRestrict H' fun w ↦ by rw [← hW_map]; exact ⟨w.val, w.property, rfl⟩
    have hqWZ_ker : LinearMap.ker qWZ = Z' := by ext w; simp [qWZ, Z']
    have hqWZ_surj : Function.Surjective qWZ := fun y ↦ by
      have hy : (y : X ⧸ Z) ∈ W.map Z.mkQ := hW_map.symm ▸ y.property
      obtain ⟨w, hwW, hwq⟩ := hy; exact ⟨⟨w, hwW⟩, Subtype.ext hwq⟩
    have hWZ'_equiv : (W ⧸ Z') ≃ₗ[𝕜] H' :=
      (Submodule.quotEquivOfEq _ _ hqWZ_ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective qWZ hqWZ_surj)
    have hF₁_fin : FiniteDimensional 𝕜 F₁ := T₁.toLinearEquiv.finiteDimensional
    obtain ⟨F₂, T₂, hT₂⟩ := ih hW_inf (hZc.preimage continuous_subtypeVal)
      (Module.Finite.equiv hWZ'_equiv.symm) (hWZ'_equiv.finrank_eq.trans hH'_fin) F₁
    let eZ : Z' ≃ₗᵢ[𝕜] Z :=
      { toFun := fun z ↦ ⟨z.val.val, z.property⟩, invFun :=
          fun z ↦ ⟨⟨z.val, hZW z.property⟩, z.property⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    let eF := F₂.mapLinearIsometryEquiv eZ.toLinearIsometry
    refine ⟨F₂.map eZ.toLinearIsometry.toLinearMap,
      T₁.trans (T₂.trans eF.toContinuousLinearEquiv), fun x ↦ ?_⟩
    rw [show ‖(T₁.trans (T₂.trans eF.toContinuousLinearEquiv)) x‖ = ‖T₂ (T₁ x)‖ from eF.norm_map _]
    refine ⟨(hT₁ x).1.trans (hT₂ (T₁ x)).1, (hT₂ (T₁ x)).2.trans ?_⟩
    rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (hT₁ x).2 (by positivity)

/-- **Iterated Mazur finite-codimensional embedding**: in an infinite-dimensional normed space `X`,
every finite-dimensional subspace `E ≤ X` embeds into any closed finite-codimensional subspace
`Z ≤ X` with distortion at most `25 ^ Module.finrank 𝕜 (X ⧸ Z)`. -/
theorem exists_continuousLinearEquiv_cofg_of_not_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX_inf : ¬ FiniteDimensional 𝕜 X) {Z : Submodule 𝕜 X} (hZc : IsClosed (Z : Set X))
    (hZcofg : Z.CoFG) (E : Submodule 𝕜 X) [FiniteDimensional 𝕜 E] :
    ∃ F : Submodule 𝕜 Z, ∃ T : E ≃L[𝕜] F,
      ∀ x : E, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (25 : ℝ) ^ Module.finrank 𝕜 (X ⧸ Z) * ‖x‖ :=
  exists_continuousLinearEquiv_cofg_aux (Module.finrank 𝕜 (X ⧸ Z)) hX_inf hZc hZcofg rfl E

/-- Sharpness obstruction for
`Submodule.exists_continuousLinearEquiv_cofg_of_not_finiteDimensional`: the uniform distortion
bound `25` fails across closed `CoFG` subspaces of arbitrary finite codimension (witnessed by
`PiLp 1 (Fin 1000 ↦ ℝ) × lp (fun _ : ℕ ↦ ℝ) 2`). -/
theorem not_exists_continuousLinearEquiv_cofg_bound_twentyfive :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      ¬ FiniteDimensional ℝ X ∧
      ∃ Z : Submodule ℝ X, IsClosed (Z : Set X) ∧ Z.CoFG ∧
      ∃ E : Submodule ℝ X, FiniteDimensional ℝ E ∧
      ¬ ∃ F : Submodule ℝ Z, ∃ T : E ≃L[ℝ] F, ∀ x : E, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 25 * ‖x‖ := by
  let A : Type := PiLp 1 (fun _ : Fin 1000 ↦ ℝ)
  let B : Type := lp (fun _ : ℕ ↦ ℝ) 2
  let X : Type := A × B
  let fstAB : X →L[ℝ] A := ContinuousLinearMap.fst ℝ A B
  let sndAB : X →L[ℝ] B := ContinuousLinearMap.snd ℝ A B
  let Z : Submodule ℝ X := LinearMap.ker (fstAB : X →ₗ[ℝ] A)
  let E : Submodule ℝ X := LinearMap.ker (sndAB : X →ₗ[ℝ] B)
  have hZc : IsClosed (Z : Set X) := fstAB.isClosed_ker
  let qZ : (X ⧸ Z) ≃ₗ[ℝ] A :=
    (Submodule.quotEquivOfEq Z _ rfl).trans
      (LinearMap.quotKerEquivOfSurjective (fstAB : X →ₗ[ℝ] A) fun a ↦ ⟨(a, 0), rfl⟩)
  have hZcofg : Z.CoFG := Module.Finite.equiv qZ.symm
  let eE : A ≃ₗᵢ[ℝ] E :=
    { toFun := fun a ↦ ⟨(a, 0), rfl⟩, invFun := fun x ↦ x.val.1,
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero (0 : B)).symm),
      map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm),
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm),
      norm_map' := fun a ↦ by
        change max ‖a‖ ‖(0 : B)‖ = ‖a‖; simp [norm_zero] }
  have hE_fin : FiniteDimensional ℝ E := eE.toLinearEquiv.finiteDimensional
  have hX_inf : ¬ FiniteDimensional ℝ X := fun hX_fin ↦ by
    let _ := hX_fin
    let _ : FiniteDimensional ℝ B := Module.Finite.of_injective (LinearMap.inr ℝ A B)
      LinearMap.inr_injective
    exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  refine ⟨X, inferInstance, inferInstance, hX_inf, Z, hZc, hZcofg, E, hE_fin, ?_⟩
  rintro ⟨F, T, hT⟩
  let eZ : Z ≃ₗᵢ[ℝ] B :=
    { toFun := fun z ↦ z.val.2, invFun := fun b ↦ ⟨(0, b), rfl⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl),
      right_inv := fun _ ↦ rfl,
      norm_map' := fun ⟨⟨a, b⟩, ha⟩ ↦ by
        have ha' : a = 0 := ha; change ‖b‖ = max ‖a‖ ‖b‖
        simp [ha', norm_zero] }
  let S : A →L[ℝ] B :=
    eZ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (F.subtypeL.comp ((T : E →L[ℝ] F).comp eE.toContinuousLinearEquiv.toContinuousLinearMap))
  let v : Fin 1000 → B := fun i ↦ S (PiLp.single 1 i (1 : ℝ))
  refine NormedSpace.not_exists_sign_lower_bound_inner (n := 1000) (by norm_num) (C := 25)
    (by norm_num) v (fun i ↦ ?_) (fun s hs ↦ ?_)
  · have h2 := (hT (eE (PiLp.single 1 i (1 : ℝ)))).2
    have hn1 : ‖(PiLp.single 1 i (1 : ℝ) : A)‖ = 1 := by simp
    simpa [v, S, eZ.norm_map, eE.norm_map, hn1] using h2
  · let x : A := WithLp.toLp 1 s
    have hx_norm : ‖x‖ = (1000 : ℝ) := by
      rw [PiLp.norm_eq_of_L1]
      have hterm : ∀ i : Fin 1000, ‖x i‖ = 1 := fun i ↦ by
        rcases hs i with hi | hi <;> simp [x, hi]
      simp [hterm]
    have hSx : S x = ∑ i : Fin 1000, s i • v i := by
      have hx_sum : x = ∑ i : Fin 1000, s i • PiLp.single 1 i (1 : ℝ) := by
        ext i; simp [x, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul S (s i) _
    have h1 := (hT (eE x)).1
    rw [← hSx]; simpa [S, eZ.norm_map, eE.norm_map, hx_norm] using h1

end CofgEmbedding

end Submodule

/-! ### 2. Mazur FDD Extraction (Paper Lemma 3.2) -/

namespace NormedSpace

section MazurFDD

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma exists_equiv_norm_le_one_of_mul_lt {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {C : ℝ} (hC : 1 < C) (T : E ≃L[𝕜] F)
    (hT : ‖(T : E →L[𝕜] F)‖ * ‖(T.symm : F →L[𝕜] E)‖ < C) :
    ∃ U : E ≃L[𝕜] F, ‖(U : E →L[𝕜] F)‖ ≤ 1 ∧ ‖(U.symm : F →L[𝕜] E)‖ < C := by
  by_cases h0 : ‖(T : E →L[𝕜] F)‖ = 0
  · have hTsymm : ‖(T.symm : F →L[𝕜] E)‖ ≤ 0 :=
      ContinuousLinearMap.opNorm_le_bound _ le_rfl fun y ↦ by
        have hy0 : ‖y‖ ≤ 0 := by
          calc ‖y‖ = ‖T (T.symm y)‖ := by simp
            _ ≤ ‖(T : E →L[𝕜] F)‖ * ‖T.symm y‖ := (T : E →L[𝕜] F).le_opNorm _
            _ = 0 := by rw [h0, zero_mul]
        calc ‖T.symm y‖ ≤ ‖(T.symm : F →L[𝕜] E)‖ * ‖y‖ := (T.symm : F →L[𝕜] E).le_opNorm y
          _ ≤ ‖(T.symm : F →L[𝕜] E)‖ * 0 := mul_le_mul_of_nonneg_left hy0 (norm_nonneg _)
          _ = 0 * ‖y‖ := by simp
    exact ⟨T, h0 ▸ zero_le_one, hTsymm.trans_lt (zero_lt_one.trans hC)⟩
  · have hpos : 0 < ‖(T : E →L[𝕜] F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let c : 𝕜 := RCLike.ofReal ‖(T : E →L[𝕜] F)‖⁻¹
    let u : 𝕜ˣ := Units.mk0 c (RCLike.ofReal_ne_zero.mpr (inv_ne_zero h0))
    let U : E ≃L[𝕜] F := u • T
    have hU : (U : E →L[𝕜] F) = c • (T : E →L[𝕜] F) := by ext x; rfl
    have hUs : (U.symm : F →L[𝕜] E) = c⁻¹ • (T.symm : F →L[𝕜] E) := by
      ext y; simp [U, u]
    refine ⟨U, ?_, ?_⟩
    · rw [hU, norm_smul]; dsimp only [c]
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h0]
    · rw [hUs, norm_smul, norm_inv]; dsimp only [c]
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_inv]
      exact hT

private lemma finiteDimensional_iSup_fin {n : ℕ} {H : Fin n → Submodule 𝕜 Y}
    (hH : ∀ i, FiniteDimensional 𝕜 (H i)) :
    FiniteDimensional 𝕜 (⨆ i : Fin n, H i : Submodule 𝕜 Y) := by
  induction n with
  | zero => rw [show (⨆ i : Fin 0, H i) = ⊥ from iSup_of_empty _]; infer_instance
  | succ n ih =>
    have hsup : (⨆ i : Fin (n + 1), H i) = (⨆ i : Fin n, H i.castSucc) ⊔ H (Fin.last n) := by
      refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_le fun j ↦ ?_) ?_)
      · exact Fin.lastCases le_sup_right
          (fun j ↦ le_sup_of_le_left (le_iSup (fun k : Fin n ↦ H k.castSucc) j)) i
      · exact le_iSup H j.castSucc
      · exact le_iSup H (Fin.last n)
    rw [hsup]; have ih' := ih (fun j ↦ hH j.castSucc); exact Submodule.finiteDimensional_sup _ _

private lemma exists_mazur_fdd_seq
    {C : ℝ} (hC : 1 < C)
    (hXY : ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
      IsFinitelyCrudelyRepresentableWith 𝕜 C X Z)
    {γ : ℝ} (hγ : 0 < γ) (F : ℕ → Submodule 𝕜 X) (hF : ∀ j, FiniteDimensional 𝕜 (F j)) :
    ∃ (H : ℕ → Submodule 𝕜 Y) (e : ∀ j, F j ≃L[𝕜] H j) (Ztail : ℕ → Submodule 𝕜 Y),
      (∀ j, FiniteDimensional 𝕜 (H j)) ∧
      (∀ j, ‖(e j : F j →L[𝕜] H j)‖ ≤ 1 ∧ ‖((e j).symm : H j →L[𝕜] F j)‖ < C) ∧
      (∀ j, IsClosed (Ztail j : Set Y) ∧ (Ztail j).CoFG ∧ H j ≤ Ztail j ∧
        Ztail (j + 1) ≤ Ztail j ∧
        ∀ y ∈ ⨆ i ≤ j, H i, ∀ z ∈ Ztail (j + 1), ‖y‖ ≤ (1 + γ) * ‖y + z‖) := by
  classical
  let δ : ℝ := γ / (1 + γ)
  have hγ1 : 0 < 1 + γ := by linarith
  have hδ : 0 < δ := div_pos hγ hγ1
  have hδ_inv : (1 - δ) * (1 + γ) = 1 := by dsimp [δ]; field_simp [hγ1.ne']; ring
  let StepData (n : ℕ) :=
    { d : (Σ H : Fin n → Submodule 𝕜 Y, ∀ i : Fin n, F i.val ≃L[𝕜] H i) × Submodule 𝕜 Y //
      (∀ i : Fin n, FiniteDimensional 𝕜 (d.1.1 i) ∧
        ‖(d.1.2 i : F i.val →L[𝕜] d.1.1 i)‖ ≤ 1 ∧
        ‖((d.1.2 i).symm : d.1.1 i →L[𝕜] F i.val)‖ < C) ∧
      IsClosed (d.2 : Set Y) ∧ d.2.CoFG ∧
      (∀ y ∈ ⨆ i : Fin n, d.1.1 i, ∀ z ∈ d.2, ‖y‖ ≤ (1 + γ) * ‖y + z‖) }
  have hinit : StepData 0 :=
    ⟨(⟨Fin.elim0, fun i ↦ i.elim0⟩, ⊤), fun i ↦ i.elim0, isClosed_univ, Submodule.CoFG.top,
      fun y hy z _ ↦ by
        rw [show (⨆ i : Fin 0, (Fin.elim0 : Fin 0 → Submodule 𝕜 Y) i) = ⊥ from iSup_of_empty _,
          Submodule.mem_bot] at hy
        rw [hy, norm_zero]; positivity⟩
  have hnext : ∀ n (s : StepData n), ∃ s' : StepData (n + 1),
      (∀ i : Fin n, s'.val.1.1 i.castSucc = s.val.1.1 i) ∧
      s'.val.1.1 (Fin.last n) ≤ s.val.2 ∧ s'.val.2 ≤ s.val.2 := by
    intro n ⟨⟨⟨Hn, en⟩, Zcur⟩, hHn, hZc, hZcofg, _⟩
    obtain ⟨H', T', hT'⟩ := hXY Zcur hZc hZcofg (F n) (hF n)
    let Hnew : Submodule 𝕜 Y := H'.map Zcur.subtype
    let eH := H'.mapLinearIsometryEquiv Zcur.subtypeₗᵢ
    let T : F n ≃L[𝕜] Hnew := T'.trans eH.toContinuousLinearEquiv
    have hnorm := opNorm_comp_linearIsometryEquiv' T' eH
    have hT_mul : ‖(T : F n →L[𝕜] Hnew)‖ * ‖(T.symm : Hnew →L[𝕜] F n)‖ < C := by
      have h1 : ‖(T : F n →L[𝕜] Hnew)‖ = ‖(T' : F n →L[𝕜] H')‖ := hnorm.1
      have h2 : ‖(T.symm : Hnew →L[𝕜] F n)‖ = ‖(T'.symm : H' →L[𝕜] F n)‖ := hnorm.2
      rw [h1, h2]; exact hT'
    obtain ⟨unew, hunew1, hunewC⟩ := exists_equiv_norm_le_one_of_mul_lt hC T hT_mul
    have hHnew_fin : FiniteDimensional 𝕜 Hnew :=
      let _ := hF n; unew.toLinearEquiv.finiteDimensional
    let H'seq : Fin (n + 1) → Submodule 𝕜 Y := Fin.snoc Hn Hnew
    let isoLast : Hnew ≃ₗᵢ[𝕜] H'seq (Fin.last n) :=
      submoduleLIEOfEq (by simp [H'seq] : Hnew = H'seq (Fin.last n))
    let isoCast (j : Fin n) : Hn j ≃ₗᵢ[𝕜] H'seq j.castSucc :=
      submoduleLIEOfEq (by simp [H'seq] : Hn j = H'seq j.castSucc)
    let e'seq : ∀ i : Fin (n + 1), F i.val ≃L[𝕜] H'seq i := Fin.lastCases
      (unew.trans isoLast.toContinuousLinearEquiv)
      (fun j ↦ (en j).trans (isoCast j).toContinuousLinearEquiv)
    have hH'seq_fin : ∀ i : Fin (n + 1), FiniteDimensional 𝕜 (H'seq i) :=
      Fin.lastCases (let _ := hHnew_fin; isoLast.toLinearEquiv.finiteDimensional)
        (fun j ↦ let _ := (hHn j).1; (isoCast j).toLinearEquiv.finiteDimensional)
    have hspan_fin : FiniteDimensional 𝕜 (⨆ i : Fin (n + 1), H'seq i : Submodule 𝕜 Y) :=
      finiteDimensional_iSup_fin hH'seq_fin
    obtain ⟨Znext, hZnext_le, hZnext_c, hZnext_cofg, hZnext_maz⟩ :=
      Submodule.exists_closed_cofg_mazur_of_cofg Zcur hZc hZcofg (⨆ i : Fin (n + 1), H'seq i) hδ
    have hmaz' : ∀ y ∈ ⨆ i : Fin (n + 1), H'seq i, ∀ z ∈ Znext,
        ‖y‖ ≤ (1 + γ) * ‖y + z‖ := fun y hy z hz ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hZnext_maz y hy z hz) hγ1.le
      have h2 : (1 + γ) * ((1 - δ) * ‖y‖) = ‖y‖ := by
        rw [← mul_assoc, mul_comm (1 + γ), hδ_inv, one_mul]
      linarith
    refine ⟨⟨(⟨H'seq, e'seq⟩, Znext), fun i ↦ ?_, hZnext_c, hZnext_cofg, hmaz'⟩,
      fun i ↦ by simp [H'seq], by simp [H'seq, Hnew, Submodule.map_subtype_le], hZnext_le⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hn_last := opNorm_comp_linearIsometryEquiv' unew isoLast
      exact ⟨hH'seq_fin (Fin.last n), by simpa [e'seq, hn_last.1] using hunew1,
        by simpa [e'seq, hn_last.2] using hunewC⟩
    · have hn_cast := opNorm_comp_linearIsometryEquiv' (en j) (isoCast j)
      exact ⟨hH'seq_fin j.castSucc, by simpa [e'seq, hn_cast.1] using (hHn j).2.1,
        by simpa [e'seq, hn_cast.2] using (hHn j).2.2⟩
  let seq : ∀ n : ℕ, StepData n := fun n ↦
    Nat.recOn n hinit fun k prev ↦ Classical.choose (hnext k prev)
  have hseq_ext : ∀ n (i : Fin n), (seq (n + 1)).val.1.1 i.castSucc = (seq n).val.1.1 i :=
    fun n i ↦ (Classical.choose_spec (hnext n (seq n))).1 i
  let H : ℕ → Submodule 𝕜 Y := fun j ↦ (seq (j + 1)).val.1.1 (Fin.last j)
  let e : ∀ j : ℕ, F j ≃L[𝕜] H j := fun j ↦ (seq (j + 1)).val.1.2 (Fin.last j)
  let Ztail : ℕ → Submodule 𝕜 Y := fun j ↦ (seq j).val.2
  have hH_agree : ∀ n (i : Fin n), (seq n).val.1.1 i = H i.val := fun n ↦ by
    induction n with
    | zero => exact fun i ↦ i.elim0
    | succ n ih => exact fun i ↦ Fin.lastCases rfl (fun j ↦ by rw [hseq_ext n j, ih j]; rfl) i
  have hSiSup_eq : ∀ j : ℕ, (⨆ i ≤ j, H i) = ⨆ i : Fin (j + 1), (seq (j + 1)).val.1.1 i := by
    intro j; refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup_le fun i ↦ ?_)
    · rw [← hH_agree (j + 1) ⟨i, Nat.lt_succ_of_le hi⟩]
      exact le_iSup (fun k : Fin (j + 1) ↦ (seq (j + 1)).val.1.1 k) ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [hH_agree (j + 1) i]; exact le_iSup₂ (f := fun k _ ↦ H k) i.val (Nat.le_of_lt_succ i.isLt)
  refine ⟨H, e, Ztail, fun j ↦ ((seq (j + 1)).property.1 (Fin.last j)).1,
    fun j ↦ ((seq (j +
        1)).property.1 (Fin.last j)).2, fun j ↦ ⟨(seq j).property.2.1, (seq j).property.2.2.1,
      (Classical.choose_spec (hnext j (seq j))).2.1,
      (Classical.choose_spec (hnext j (seq j))).2.2, fun y hy z hz ↦ ?_⟩⟩
  rw [hSiSup_eq j] at hy; exact (seq (j + 1)).property.2.2.2 y hy z hz

/-- **Mazur FDD extraction**: if `X` is `C`-finitely crudely representable in every closed `CoFG`
subspace of a Banach space `Y`, then for every `γ > 0` and sequence `(F j)` of finite-dimensional
subspaces of `X`, there exist finite-dimensional subspaces `(H j)` of `Y` with
`e j : F j ≃L[𝕜] H j` (`‖e j‖ ≤ 1`, `‖(e j).symm‖ < C`), decreasing closed `CoFG` tail subspaces
`(Ztail j)` with `H j ≤ Ztail j` and Mazur lower bounds `(1 + γ)⁻¹ ‖y‖ ≤ ‖y + z‖` between
`⨆ i ≤ j, H i` and `Ztail (j + 1)`, and canonical projections `P j : Z →L[𝕜] Z` onto
`⨆ i ≤ j, H i` inside `Z = (⨆ j, H j).topologicalClosure` with `‖P j‖ ≤ 1 + γ` and strong
convergence `P j z → z`. -/
theorem exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof [CompleteSpace Y]
    {C : ℝ} (hC : 1 < C)
    (hXY : ∀ Z : Submodule 𝕜 Y, IsClosed (Z : Set Y) → Z.CoFG →
      IsFinitelyCrudelyRepresentableWith 𝕜 C X Z)
    {γ : ℝ} (hγ : 0 < γ)
    (F : ℕ → Submodule 𝕜 X) (hF : ∀ j, FiniteDimensional 𝕜 (F j)) :
    ∃ (H : ℕ → Submodule 𝕜 Y) (e : ∀ j, F j ≃L[𝕜] H j)
      (Ztail : ℕ → Submodule 𝕜 Y)
      (P : ℕ → ((⨆ j, H j).topologicalClosure) →L[𝕜] ((⨆ j, H j).topologicalClosure)),
      (∀ j, FiniteDimensional 𝕜 (H j)) ∧
      (∀ j, ‖(e j : F j →L[𝕜] H j)‖ ≤ 1 ∧ ‖((e j).symm : H j →L[𝕜] F j)‖ < C) ∧
      (∀ j, IsClosed (Ztail j : Set Y) ∧ (Ztail j).CoFG ∧ H j ≤ Ztail j ∧
        Ztail (j + 1) ≤ Ztail j ∧
        ∀ y ∈ ⨆ i ≤ j, H i, ∀ z ∈ Ztail (j + 1), ‖y‖ ≤ (1 + γ) * ‖y + z‖) ∧
      (∀ j, ‖P j‖ ≤ 1 + γ) ∧
      (∀ j x, x ∈ ⨆ i ≤ j, H i →
        ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩) ∧
      (∀ j (z : (⨆ j, H j).topologicalClosure),
        ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i) ∧
      (∀ j k : ℕ, P j ∘L P k = P (min j k)) ∧
      (∀ j (z : (⨆ j, H j).topologicalClosure),
        P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure) ∧
      (∀ z : (⨆ j, H j).topologicalClosure, Tendsto (fun j ↦ P j z) atTop (𝓝 z)) := by
  obtain ⟨H, e, Ztail, hH_fin, he_bounds, hZtail_props⟩ :=
    exists_mazur_fdd_seq hC hXY hγ F hF
  have hγ1 : 0 < 1 + γ := by linarith
  have hZtail_antitone : Antitone Ztail :=
    antitone_nat_of_succ_le fun n ↦ (hZtail_props n).2.2.2.1
  let U : Submodule 𝕜 Y := ⨆ j, H j
  let Z : Submodule 𝕜 Y := U.topologicalClosure
  have hZ_complete : CompleteSpace Z := U.isClosed_topologicalClosure.completeSpace_coe
  have hUZ : U ≤ Z := U.le_topologicalClosure
  let U' : Submodule 𝕜 Z := U.comap Z.subtype
  have hU'_dense : DenseRange U'.subtype := by
    rw [DenseRange, Subtype.dense_iff]; intro y hy
    rw [Submodule.topologicalClosure_coe] at hy
    have himg : (Subtype.val : Z → Y) '' Set.range U'.subtype = (U : Set Y) := by
      ext x; simp only [Set.mem_image, Set.mem_range, Subtype.exists, U', Submodule.mem_comap]
      exact ⟨fun ⟨_, _, ⟨_, _, hbU, rfl⟩, rfl⟩ ↦ hbU,
        fun hxU ↦ ⟨x, hUZ hxU, ⟨x, hUZ hxU, hxU, rfl⟩, rfl⟩⟩
    exact himg.symm ▸ hy
  let S : ℕ → Submodule 𝕜 Y := fun j ↦ ⨆ i ≤ j, H i
  let TailSpan : ℕ → Submodule 𝕜 Y := fun j ↦ ⨆ i > j, H i
  have hTail_le_Ztail : ∀ j, TailSpan j ≤ Ztail (j + 1) := fun j ↦
    iSup₂_le fun i hi ↦ (hZtail_props i).2.2.1.trans (hZtail_antitone (Nat.succ_le_of_lt hi))
  have hST_disj : ∀ j, Disjoint (S j) (TailSpan j) := fun j ↦ by
    rw [Submodule.disjoint_def]; intro x hxS hxT
    have hmaz := (hZtail_props j).2.2.2.2 x hxS (-x)
      ((Ztail (j + 1)).neg_mem (hTail_le_Ztail j hxT))
    rw [add_neg_cancel, norm_zero, mul_zero] at hmaz
    exact norm_eq_zero.mp (le_antisymm hmaz (norm_nonneg x))
  have hST_sup : ∀ j, S j ⊔ TailSpan j = U := fun j ↦ by
    refine le_antisymm (sup_le (iSup₂_le fun i _ ↦ le_iSup H i)
        (iSup₂_le fun i _ ↦ le_iSup H i)) (iSup_le fun i ↦ ?_)
    rcases le_or_gt i j with hi | hi
    · exact le_sup_of_le_left (le_iSup₂ (f := fun k _ ↦ H k) i hi)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun k _ ↦ H k) i hi)
  have hS_le_U : ∀ j, S j ≤ U := fun j ↦ le_sup_left.trans (hST_sup j).le
  have hT_le_U : ∀ j, TailSpan j ≤ U := fun j ↦ le_sup_right.trans (hST_sup j).le
  have hU_compl : ∀ j, IsCompl ((S j).comap U.subtype) ((TailSpan j).comap U.subtype) := fun j ↦ by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; rintro ⟨x, _⟩ hxS hxT
      exact Subtype.ext (Submodule.disjoint_def.mp (hST_disj j) x hxS hxT)
    · rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, hxU⟩ _
      have hx_mem : x ∈ S j ⊔ TailSpan j := (hST_sup j).symm ▸ hxU
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx_mem
      have hsum : (⟨x, hxU⟩ : U) = ⟨y, hS_le_U j hy⟩ + ⟨z, hT_le_U j hz⟩ := Subtype.ext hyz.symm
      rw [hsum]; exact Submodule.add_mem_sup hy hz
  let eUZ : U ≃ₗ[𝕜] U' :=
    { toFun := fun u ↦ ⟨⟨u.val, hUZ u.property⟩, u.property⟩, invFun :=
        fun u ↦ ⟨u.val.val, u.property⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let p₀ : ∀ j : ℕ, U' →ₗ[𝕜] Z := fun j ↦
    { toFun := fun u ↦
        ⟨(((S j).comap U.subtype).projectionOnto ((TailSpan j).comap U.subtype) (hU_compl j)
          (eUZ.symm u) : U).val,
          hUZ (((S j).comap U.subtype).projectionOnto ((TailSpan j).comap U.subtype) (hU_compl j)
            (eUZ.symm u)).val.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hp₀_eq : ∀ j (y z : Y) (hy : y ∈ S j) (_ : z ∈ TailSpan j),
      ∀ hmem : y + z ∈ U, p₀ j ⟨⟨y + z, hUZ hmem⟩, hmem⟩ =
        ⟨y, hUZ (hS_le_U j hy)⟩ := fun j y z hy hz hmem ↦ by
    let y' : U := ⟨y, hS_le_U j hy⟩; let z' : U := ⟨z, hT_le_U j hz⟩
    have hsplit : eUZ.symm ⟨⟨y + z, hUZ hmem⟩, hmem⟩ = y' + z' := Subtype.ext rfl
    have hproj : ((S j).comap U.subtype).projectionOnto ((TailSpan j).comap U.subtype) (hU_compl j)
        (y' + z') = ⟨y', hy⟩ := by
      rw [map_add, Submodule.projectionOnto_apply_left (hU_compl j) ⟨y', hy⟩,
        Submodule.projectionOnto_apply_right (hU_compl j) ⟨z', hz⟩, add_zero]
    apply Subtype.ext
    change (((S j).comap U.subtype).projectionOnto ((TailSpan j).comap U.subtype) (hU_compl j)
      (eUZ.symm ⟨⟨y + z, hUZ hmem⟩, hmem⟩) : U).val = y
    rw [hsplit, hproj]
  have hp₀_bound : ∀ j (u : U'), ‖p₀ j u‖ ≤ (1 + γ) * ‖U'.subtype u‖ := fun j u ↦ by
    have huU : (u : Y) ∈ S j ⊔ TailSpan j := (hST_sup j).symm ▸ u.property
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp huU
    have hmem : y + z ∈ U := hyz ▸ u.property
    have hu_eq : u = ⟨⟨y + z, hUZ hmem⟩, hmem⟩ := Subtype.ext (Subtype.ext hyz.symm)
    rw [hu_eq, hp₀_eq j y z hy hz hmem]
    exact (hZtail_props j).2.2.2.2 y hy z (hTail_le_Ztail j hz)
  let P : ℕ → Z →L[𝕜] Z := fun j ↦ (p₀ j).extendOfNorm U'.subtype
  have hP_on_U' : ∀ j (u : U'), P j (U'.subtype u) = p₀ j u := fun j u ↦
    LinearMap.extendOfNorm_eq hU'_dense ⟨1 + γ, hp₀_bound j⟩ u
  have hP_norm : ∀ j, ‖P j‖ ≤ 1 + γ := fun j ↦
    LinearMap.opNorm_extendOfNorm_le hU'_dense hγ1.le (hp₀_bound j)
  have hP_fix : ∀ j x, x ∈ S j → ∀ hx : x ∈ Z, P j ⟨x, hx⟩ = ⟨x, hx⟩ := fun j x hxS hxZ ↦ by
    have hxU : x ∈ U := hS_le_U j hxS
    have hxU0 : x + 0 ∈ U := (add_zero x).symm ▸ hxU
    have h1 := hP_on_U' j ⟨⟨x, hxZ⟩, hxU⟩
    have h2 : p₀ j ⟨⟨x, hxZ⟩, hxU⟩ = ⟨x, hxZ⟩ := by
      simpa using hp₀_eq j x 0 hxS (TailSpan j).zero_mem hxU0
    exact h1.trans h2
  have hP_ran : ∀ j (z : Z), ((P j z : Z) : Y) ∈ S j := fun j z ↦ by
    have hS_fin : FiniteDimensional 𝕜 (S j) := by
      have hS_eq : S j = ⨆ i : Fin (j + 1), H i.val := by
        refine le_antisymm (iSup₂_le fun i hi ↦ le_iSup (fun k : Fin (j + 1) ↦ H k.val)
          ⟨i, Nat.lt_succ_of_le hi⟩) (iSup_le fun k ↦ le_iSup₂ (f := fun i _ ↦ H i) k.val
          (Nat.le_of_lt_succ k.isLt))
      rw [hS_eq]; exact finiteDimensional_iSup_fin fun i ↦ hH_fin i.val
    refine isClosed_property hU'_dense
      ((S j).isClosed_of_finiteDimensional.preimage (Z.subtypeL.comp (P j)).continuous)
      (fun u ↦ ?_) z
    change ((P j (U'.subtype u) : Z) : Y) ∈ S j; rw [hP_on_U' j u]
    exact (((S j).comap U.subtype).projectionOnto ((TailSpan j).comap U.subtype) (hU_compl j)
      (eUZ.symm u)).property
  have hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k) := fun j k ↦ by
    refine ContinuousLinearMap.ext fun z ↦ isClosed_property hU'_dense
      (isClosed_eq ((P j).comp (P k)).continuous (P (min j k)).continuous) (fun u ↦ ?_) z
    have huU : (u : Y) ∈ S k ⊔ TailSpan k := (hST_sup k).symm ▸ u.property
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp huU
    have hmem : y + w ∈ U := hyw ▸ u.property
    have hu_eq : U'.subtype u = ⟨y + w, hUZ hmem⟩ := Subtype.ext hyw.symm
    change P j (P k (U'.subtype u)) = P (min j k) (U'.subtype u)
    rw [hu_eq]
    have hPk : P k ⟨y + w, hUZ hmem⟩ = ⟨y, hUZ (hS_le_U k hy)⟩ := by
      rw [show (⟨y + w, hUZ hmem⟩ : Z) = U'.subtype ⟨⟨y + w, hUZ hmem⟩, hmem⟩ from rfl,
        hP_on_U' k, hp₀_eq k y w hy hw hmem]
    rcases le_total k j with hkj | hjk
    · rw [min_eq_right hkj, hPk]
      have hySj : y ∈ S j :=
        (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun m _ ↦ H m) i (hi.trans hkj)) hy
      exact hP_fix j y hySj (hUZ (hS_le_U k hy))
    · rw [min_eq_left hjk, hPk]
      have hyU : y ∈ S j ⊔ TailSpan j := (hST_sup j).symm ▸ (hS_le_U k hy)
      obtain ⟨y₁, hy₁, y₂, hy₂, hy₁₂⟩ := Submodule.mem_sup.mp hyU
      have hmem₁₂ : y₁ + y₂ ∈ U := hy₁₂ ▸ hS_le_U k hy
      have hw_tail : w ∈ TailSpan j :=
        (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun m _ ↦ H m) i (hjk.trans_lt hi)) hw
      have hy₂w_tail : y₂ + w ∈ TailSpan j := (TailSpan j).add_mem hy₂ hw_tail
      have hmem₁₂w : y₁ + (y₂ + w) ∈ U := by rw [← add_assoc, hy₁₂]; exact hmem
      have hLHS : P j ⟨y, hUZ (hS_le_U k hy)⟩ = ⟨y₁, hUZ (hS_le_U j hy₁)⟩ := by
        have hy_eq : (⟨y, hUZ (hS_le_U k hy)⟩ : Z) =
            U'.subtype ⟨⟨y₁ + y₂, hUZ hmem₁₂⟩, hmem₁₂⟩ := Subtype.ext hy₁₂.symm
        rw [hy_eq, hP_on_U' j, hp₀_eq j y₁ y₂ hy₁ hy₂ hmem₁₂]
      have hRHS : P j ⟨y + w, hUZ hmem⟩ = ⟨y₁, hUZ (hS_le_U j hy₁)⟩ := by
        have hyw_eq : (⟨y + w, hUZ hmem⟩ : Z) =
            U'.subtype ⟨⟨y₁ + (y₂ + w), hUZ hmem₁₂w⟩, hmem₁₂w⟩ :=
          Subtype.ext (by change y + w = y₁ + (y₂ + w); rw [← hy₁₂, add_assoc])
        rw [hyw_eq, hP_on_U' j, hp₀_eq j y₁ (y₂ + w) hy₁ hy₂w_tail hmem₁₂w]
      exact hLHS.trans hRHS.symm
  have hsub_mem : ∀ j (z : Z), ((z - P j z : Z) : Y) ∈ (TailSpan j).topologicalClosure := by
    intro j z
    refine isClosed_property hU'_dense
      ((TailSpan j).isClosed_topologicalClosure.preimage
        (Z.subtypeL.comp (ContinuousLinearMap.id 𝕜 Z - P j)).continuous)
      (fun u ↦ ?_) z
    have huU : (u : Y) ∈ S j ⊔ TailSpan j := (hST_sup j).symm ▸ u.property
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp huU
    have hmem : y + w ∈ U := hyw ▸ u.property
    have hu_eq : U'.subtype u = ⟨y + w, hUZ hmem⟩ := Subtype.ext hyw.symm
    change ((U'.subtype u - P j (U'.subtype u) : Z) : Y) ∈ (TailSpan j).topologicalClosure
    rw [hu_eq, show (⟨y + w, hUZ hmem⟩ : Z) = U'.subtype ⟨⟨y + w, hUZ hmem⟩, hmem⟩ from rfl,
      hP_on_U' j, hp₀_eq j y w hy hw hmem]
    change (y + w) - y ∈ (TailSpan j).topologicalClosure; rw [add_sub_cancel_left]
    exact (TailSpan j).le_topologicalClosure hw
  have hP_ker : ∀ j (z : Z), P j z = 0 ↔ (z : Y) ∈ (TailSpan j).topologicalClosure := by
    intro j z
    refine ⟨fun hz ↦ by simpa [hz] using hsub_mem j z, fun hz ↦ ?_⟩
    have h2 : ((P j z : Z) : Y) ∈ (TailSpan j).topologicalClosure := by
      simpa using (TailSpan j).topologicalClosure.sub_mem hz (hsub_mem j z)
    have hle : (TailSpan j).topologicalClosure ≤ Ztail (j + 1) :=
      Submodule.topologicalClosure_minimal _ (hTail_le_Ztail j) (hZtail_props (j + 1)).1
    have hmaz := (hZtail_props j).2.2.2.2 ((P j z : Z) : Y) (hP_ran j z)
      (-((P j z : Z) : Y)) ((Ztail (j + 1)).neg_mem (hle h2))
    rw [add_neg_cancel, norm_zero, mul_zero] at hmaz
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm hmaz (norm_nonneg _)))
  have hP_lim : ∀ z : Z, Tendsto (fun j ↦ P j z) atTop (𝓝 z) := by
    have hP_U' : ∀ u : U', Tendsto (fun j ↦ P j (U'.subtype u)) atTop (𝓝 (U'.subtype u)) := by
      intro u
      have hmono : Monotone S := fun j k hjk ↦ iSup₂_le fun i hi ↦
        le_iSup₂ (f := fun m _ ↦ H m) i (hi.trans hjk)
      have hU_eq : U = ⨆ j, S j := le_antisymm
        (iSup_le fun i ↦ le_iSup_of_le i (le_iSup₂ (f := fun m _ ↦ H m) i le_rfl))
        (iSup_le fun j ↦ hS_le_U j)
      have hu_sup : (u : Y) ∈ ⨆ j, S j := hU_eq ▸ u.property
      obtain ⟨j₀, hj₀⟩ := (Submodule.mem_iSup_of_directed S hmono.directed_le).mp hu_sup
      exact tendsto_atTop_of_eventually_const (i₀ := j₀) fun j hj ↦
        hP_fix j (U'.subtype u) (hmono hj hj₀) (U'.subtype u).property
    intro z; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hU'_dense z (ε / (2 * (2 + γ))) (by positivity)
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hP_U' u) (ε / 2) (half_pos hε)
    refine ⟨J, fun j hj ↦ ?_⟩; rw [dist_eq_norm]
    have htri : ‖P j z - z‖ ≤ ‖P j (z - U'.subtype u)‖ + ‖P j (U'.subtype u) - U'.subtype u‖ +
        ‖U'.subtype u - z‖ := by
      calc ‖P j z - z‖ = ‖(P j (z - U'.subtype u) + (P j (U'.subtype u) - U'.subtype u)) +
              (U'.subtype u - z)‖ := by rw [map_sub]; congr 1; abel
        _ ≤ ‖P j (z - U'.subtype u) + (P j (U'.subtype u) - U'.subtype u)‖ +
              ‖U'.subtype u - z‖ := norm_add_le _ _
        _ ≤ ‖P j (z - U'.subtype u)‖ + ‖P j (U'.subtype u) - U'.subtype u‖ +
              ‖U'.subtype u - z‖ := by gcongr; exact norm_add_le _ _
    have h1 : ‖P j (z - U'.subtype u)‖ ≤ (1 + γ) * ‖U'.subtype u - z‖ := by
      calc ‖P j (z - U'.subtype u)‖ ≤ ‖P j‖ * ‖z - U'.subtype u‖ := (P j).le_opNorm _
        _ ≤ (1 + γ) * ‖z - U'.subtype u‖ := mul_le_mul_of_nonneg_right (hP_norm j) (norm_nonneg _)
        _ = (1 + γ) * ‖U'.subtype u - z‖ := by rw [norm_sub_rev]
    have h2 : ‖P j (U'.subtype u) - U'.subtype u‖ < ε / 2 := by simpa [dist_eq_norm] using hJ j hj
    have h3 : ‖U'.subtype u - z‖ < ε / (2 * (2 + γ)) := by
      simpa [dist_eq_norm, norm_sub_rev] using hu
    have h2γ : (2 + γ) ≠ 0 := by linarith
    have halg : (2 + γ) * (ε / (2 * (2 + γ))) + ε / 2 = ε := by field_simp [h2γ]; ring
    calc ‖P j z - z‖
        ≤ (1 + γ) * ‖U'.subtype u - z‖ + ‖P j (U'.subtype u) - U'.subtype u‖ +
            ‖U'.subtype u - z‖ := by linarith
      _ = (2 + γ) * ‖U'.subtype u - z‖ + ‖P j (U'.subtype u) - U'.subtype u‖ := by ring
      _ < (2 + γ) * (ε / (2 * (2 + γ))) + ε / 2 := by gcongr
      _ = ε := halg
  exact ⟨H, e, Ztail, P, hH_fin, he_bounds, hZtail_props, hP_norm, hP_fix, hP_ran, hP_comp, hP_ker,
    hP_lim⟩

/-- Corollary of `NormedSpace.exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof` taking
`IsFinitelyCrudelyRepresentableInCof 𝕜 X Y` directly. -/
theorem IsFinitelyCrudelyRepresentableInCof.exists_mazur_fdd [CompleteSpace Y]
    (hXY : IsFinitelyCrudelyRepresentableInCof 𝕜 X Y) {γ : ℝ} (hγ : 0 < γ)
    (F : ℕ → Submodule 𝕜 X) (hF : ∀ j, FiniteDimensional 𝕜 (F j)) :
    ∃ C : ℝ, 1 < C ∧
      ∃ (H : ℕ → Submodule 𝕜 Y) (e : ∀ j, F j ≃L[𝕜] H j)
        (Ztail : ℕ → Submodule 𝕜 Y)
        (P : ℕ → ((⨆ j, H j).topologicalClosure) →L[𝕜] ((⨆ j, H j).topologicalClosure)),
        (∀ j, FiniteDimensional 𝕜 (H j)) ∧
        (∀ j, ‖(e j : F j →L[𝕜] H j)‖ ≤ 1 ∧ ‖((e j).symm : H j →L[𝕜] F j)‖ < C) ∧
        (∀ j, IsClosed (Ztail j : Set Y) ∧ (Ztail j).CoFG ∧ H j ≤ Ztail j ∧
          Ztail (j + 1) ≤ Ztail j ∧
          ∀ y ∈ ⨆ i ≤ j, H i, ∀ z ∈ Ztail (j + 1), ‖y‖ ≤ (1 + γ) * ‖y + z‖) ∧
        (∀ j, ‖P j‖ ≤ 1 + γ) ∧
        (∀ j x, x ∈ ⨆ i ≤ j, H i →
          ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩) ∧
        (∀ j (z : (⨆ j, H j).topologicalClosure),
          ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i) ∧
        (∀ j k : ℕ, P j ∘L P k = P (min j k)) ∧
        (∀ j (z : (⨆ j, H j).topologicalClosure),
          P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure) ∧
        (∀ z : (⨆ j, H j).topologicalClosure, Tendsto (fun j ↦ P j z) atTop (𝓝 z)) := by
  obtain ⟨C, hC, hXY'⟩ := hXY
  exact ⟨C, hC, exists_mazur_fdd_of_isFinitelyCrudelyRepresentableInCof hC hXY' hγ F hF⟩

end MazurFDD

end NormedSpace
