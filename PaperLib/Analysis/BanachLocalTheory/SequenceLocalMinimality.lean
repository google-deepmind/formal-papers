module

public import PaperLib.Analysis.BanachLocalTheory.CrudeRepresentability
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
import PaperLib.Analysis.UnconditionalBasisRigidity.PittGeneral
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.Bases.Perturbation.Ambient
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Local Minimality of Classical Sequence Spaces

This module establishes local minimality (`NormedSpace.IsLocallyMinimal`) for the classical Banach
sequence spaces $c_0(\mathbb{N}, \mathbb{K})$ (`C₀(ℕ, 𝕜)`) and $\ell_p(\mathbb{N}, \mathbb{K})$
for $1 \le p < \infty$ (`lp (fun _ : ℕ ↦ 𝕜) p` with `p ≠ ⊤`) over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, together with a general uniform-isomorphic-copy criterion and a product sharpness
witness:

* `NormedSpace.isLocallyMinimal_of_forall_closed_equiv_bound`: if every closed
  infinite-dimensional subspace `W ≤ X` contains a subspace `U ≤ W` isomorphic to `X` with uniform
  distortion `< K`, then `X` is locally minimal with constant `K`.
* `NormedSpace.isLocallyMinimal_of_blockEquivalent_unconditionalBasis`: quantitative Pełczyński
  gliding-hump block perturbation criterion yielding local minimality (with constant `K = 4`) for
  any Banach space with an `ℕ`-indexed unconditional Schauder basis of projection constant `≤ 1`
  whose seminormalized disjoint block sequences are `(1 / 2, 1)`-equivalent to the basis.
* `NormedSpace.isLocallyMinimal_zeroAtInfty`: $c_0(\mathbb{N}, \mathbb{K})$ is locally minimal.
* `NormedSpace.isLocallyMinimal_lp`: $\ell_p(\mathbb{N}, \mathbb{K})$ is locally minimal for every
  $1 \le p < \infty$.
* `NormedSpace.not_isLocallyMinimal_zeroAtInfty_prod_l2`: $c_0(\mathbb{N}, \mathbb{R}) \times
  \ell_2(\mathbb{N}, \mathbb{R})$ is not locally minimal.

## Main declarations

* `NormedSpace.isLocallyMinimal_of_forall_closed_equiv_bound`
* `NormedSpace.isLocallyMinimal_of_blockEquivalent_unconditionalBasis`
* `NormedSpace.isLocallyMinimal_zeroAtInfty`
* `NormedSpace.isLocallyMinimal_lp`
* `NormedSpace.not_isLocallyMinimal_zeroAtInfty_prod_l2`

## References

* François Netillard, *Almost bi-Lipschitz embeddings and proper subsets of a Banach space -- An
  extension of a theorem by M.I. Ostrovskii*, arXiv:2209.11828 (2022) (source licensed under CC
  BY 4.0).
-/

open Filter Finset Function Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

public section

namespace NormedSpace

section UniformEquivCriterion

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If there exists `K > 1` such that every closed infinite-dimensional subspace `W ≤ X` contains
a subspace `U ≤ W` continuously linearly isomorphic to `X` with distortion `‖T‖ * ‖T⁻¹‖ < K`,
then `X` is locally minimal (`NormedSpace.IsLocallyMinimal 𝕜 X`). -/
theorem isLocallyMinimal_of_forall_closed_equiv_bound
    (h : ∃ K : ℝ, 1 < K ∧ ∀ W : Submodule 𝕜 X, IsClosed (W : Set X) → ¬ FiniteDimensional 𝕜 W →
      ∃ U : Submodule 𝕜 W, ∃ T : X ≃L[𝕜] U,
        ‖(T : X →L[𝕜] U)‖ * ‖(T.symm : U →L[𝕜] X)‖ < K) :
    IsLocallyMinimal 𝕜 X := by
  obtain ⟨K, hK, hW⟩ := h
  refine ⟨K, hK, fun W hWc hW_inf E hE ↦ ?_⟩
  obtain ⟨U, T, hT⟩ := hW W hWc hW_inf
  let Tlin : X →ₗ[𝕜] W := U.subtypeL.comp (T : X →L[𝕜] U)
  have hTlin_inj : Function.Injective Tlin := Subtype.val_injective.comp T.injective
  let F : Submodule 𝕜 W := E.map Tlin
  let e₀ : E ≃ₗ[𝕜] F := E.equivMapOfInjective Tlin hTlin_inj
  have he₀_norm (x : E) : ‖e₀ x‖ = ‖T (x : X)‖ := rfl
  let e : E ≃L[𝕜] F :=
    e₀.toContinuousLinearEquivOfBounds ‖(T : X →L[𝕜] U)‖ ‖(T.symm : U →L[𝕜] X)‖
      (fun x ↦ by
        rw [he₀_norm]
        exact ((T : X →L[𝕜] U).le_opNorm (x : X)).trans_eq (by rw [Submodule.norm_coe]))
      (fun y ↦ by
        obtain ⟨x, rfl⟩ := e₀.surjective y
        rw [e₀.symm_apply_apply, he₀_norm, ← Submodule.norm_coe]
        calc ‖(x : X)‖ = ‖T.symm (T (x : X))‖ := by rw [T.symm_apply_apply]
          _ ≤ ‖(T.symm : U →L[𝕜] X)‖ * ‖T (x : X)‖ :=
              (T.symm : U →L[𝕜] X).le_opNorm (T (x : X)))
  have he1 : ‖(e : E →L[𝕜] F)‖ ≤ ‖(T : X →L[𝕜] U)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      change ‖e₀ x‖ ≤ _; rw [he₀_norm]
      exact ((T : X →L[𝕜] U).le_opNorm (x : X)).trans_eq (by rw [Submodule.norm_coe])
  have he2 : ‖(e.symm : F →L[𝕜] E)‖ ≤ ‖(T.symm : U →L[𝕜] X)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
      obtain ⟨x, rfl⟩ := e₀.surjective y
      change ‖e₀.symm (e₀ x)‖ ≤ _
      rw [e₀.symm_apply_apply, he₀_norm, ← Submodule.norm_coe]
      calc ‖(x : X)‖ = ‖T.symm (T (x : X))‖ := by rw [T.symm_apply_apply]
        _ ≤ ‖(T.symm : U →L[𝕜] X)‖ * ‖T (x : X)‖ :=
            (T.symm : U →L[𝕜] X).le_opNorm (T (x : X))
  refine ⟨F, e, ?_⟩
  exact (mul_le_mul he1 he2 (norm_nonneg _) (norm_nonneg _)).trans_lt hT

end UniformEquivCriterion

section BlockPerturbationHelpers

private lemma not_finite_inf_ker_of_not_finite {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ¬ Module.Finite 𝕜 (M ⊓ LinearMap.ker f : Submodule 𝕜 X) := fun _ ↦ by
  let g : M →ₗ[𝕜] Y := f.comp M.subtype
  have hker_eq : LinearMap.ker g ≃ₗ[𝕜] (M ⊓ LinearMap.ker f : Submodule 𝕜 X) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, invFun :=
        fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite 𝕜 (LinearMap.ker g) := Module.Finite.equiv hker_eq.symm
  have : Module.Finite 𝕜 (M ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact hM (Module.Finite.of_submodule_quotient (LinearMap.ker g))

private lemma exists_unit_mem_ker_of_not_finite {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ∃ u ∈ M, ‖u‖ = 1 ∧ f u = 0 := by
  have hinf := not_finite_inf_ker_of_not_finite hM f
  have hne : (M ⊓ LinearMap.ker f : Submodule 𝕜 X) ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hinf; exact hinf inferInstance
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨((‖x‖ : ℝ) : 𝕜)⁻¹ • x, M.smul_mem _ hx.1, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hnx]
  · rw [map_smul, LinearMap.mem_ker.1 hx.2, smul_zero]

private lemma exists_gliding_block_step {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) {M : Submodule 𝕜 Y} (hM_inf : ¬ Module.Finite 𝕜 M)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (x z : Y), n < m ∧ x ∈ M ∧ ‖x‖ = 1 ∧
      z = b.proj (Finset.Ico n m) x ∧ ‖x - z‖ < ε ∧ 1 / 2 ≤ ‖z‖ ∧
      ‖z‖ ≤ b.nnNormProjBound := by
  let f : Y →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun y i ↦ b.coord i.val y
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  obtain ⟨x, hxM, hxnorm, hfx⟩ := exists_unit_mem_ker_of_not_finite hM_inf f
  have hx_lt : ∀ i < n, b.coord i x = 0 := fun i hi ↦ congrFun hfx ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) x) atTop (𝓝 x) := by
    simpa [GeneralSchauderBasis.proj_apply] using (b.expansion x).tendsto_sum_nat
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend (min ε (1 / 2)) (lt_min hε (by norm_num))
  let m : ℕ := max (n + 1) m₀
  let z : Y := b.proj (Finset.Ico n m) x
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have hz_eq : z = b.proj (Finset.range m) x := by
    simp only [z, GeneralSchauderBasis.proj_apply]
    have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hzero : ∑ i ∈ Finset.range n, b.coord i x • b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx_lt i (Finset.mem_range.1 hi), zero_smul]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  have hdist : ‖x - z‖ < min ε (1 / 2) := by
    rw [hz_eq, norm_sub_rev, ← dist_eq_norm]; exact hm₀ m (le_max_right _ _)
  have hz_ge : 1 / 2 ≤ ‖z‖ := by
    linarith [norm_le_norm_sub_add x z, hdist.le.trans (min_le_right _ _)]
  refine ⟨m, x, z, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), hxM, hxnorm, rfl,
    hdist.trans_le (min_le_left _ _), hz_ge, ?_⟩
  calc ‖z‖ ≤ b.nnNormProjBound * ‖x‖ :=
        (b.proj (Finset.Ico n m)).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) x
    _ = b.nnNormProjBound := by rw [hxnorm, mul_one]

private lemma hasSum_geometric_eighth : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
    ((1 / 2 : ℝ) ^ 3) using 1
  · ext k; ring
  · norm_num

private lemma opNorm_equiv_bounds_of_sum_bounds {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X} {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (heq : b₁.IsEquivalent b₂) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbounds : ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      c * ‖∑ i ∈ A, a i • b₁ i‖ ≤ ‖∑ i ∈ A, a i • b₂ i‖ ∧
        ‖∑ i ∈ A, a i • b₂ i‖ ≤ C * ‖∑ i ∈ A, a i • b₁ i‖) :
    ‖(heq.equiv : X →L[𝕜] Y)‖ ≤ C ∧ ‖(heq.equiv.symm : Y →L[𝕜] X)‖ ≤ c⁻¹ := by
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_⟩
  · have hexp1 : Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₁.coord i x • b₁ i) atTop (𝓝 x) :=
      b₁.expansion x
    have hexp2 :
        Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₁.coord i x • b₂ i) atTop (𝓝 (heq.equiv x)) := by
      have hmap : Tendsto (fun A : Finset ℕ ↦ heq.equiv (∑ i ∈ A, b₁.coord i x • b₁ i))
          atTop (𝓝 (heq.equiv x)) :=
        (heq.equiv.continuous.tendsto x).comp hexp1
      refine hmap.congr fun A ↦ ?_
      simp [map_sum, map_smul, heq.equiv_apply_basis]
    exact le_of_tendsto_of_tendsto hexp2.norm (hexp1.norm.const_mul C)
      (Eventually.of_forall fun A ↦ (hbounds A fun i ↦ b₁.coord i x).2)
  · have hexp2 : Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₂.coord i y • b₂ i) atTop (𝓝 y) :=
      b₂.expansion y
    have hsymm_basis : ∀ i : ℕ, heq.equiv.symm (b₂ i) = b₁ i := fun i ↦
      heq.equiv.symm_apply_eq.mpr (heq.equiv_apply_basis i).symm
    have hexp1 :
        Tendsto (fun A : Finset ℕ ↦ ∑ i ∈ A, b₂.coord i y • b₁ i) atTop
          (𝓝 (heq.equiv.symm y)) := by
      have hmap : Tendsto (fun A : Finset ℕ ↦ heq.equiv.symm (∑ i ∈ A, b₂.coord i y • b₂ i))
          atTop (𝓝 (heq.equiv.symm y)) :=
        (heq.equiv.symm.continuous.tendsto y).comp hexp2
      refine hmap.congr fun A ↦ ?_
      simp [map_sum, map_smul, hsymm_basis]
    refine le_of_tendsto_of_tendsto hexp1.norm (hexp2.norm.const_mul c⁻¹)
      (Eventually.of_forall fun A ↦ ?_)
    rw [← inv_mul_le_iff₀ (inv_pos.mpr hc), inv_inv]
    exact (hbounds A fun i ↦ b₂.coord i y).1

end BlockPerturbationHelpers

section UnconditionalBlockMinimality

variable {𝕜 X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- If `X` is a Banach space over `ℝ` or `ℂ` with an `ℕ`-indexed unconditional Schauder basis `b`
of projection constant `≤ 1` such that every seminormalized disjoint block sequence (`1 / 2 ≤ ‖z k‖
≤ 1`) is `(1 / 2, 1)`-equivalent to `b`, then `X` is locally minimal (`NormedSpace.IsLocallyMinimal
𝕜 X` with constant `K = 4`). -/
theorem isLocallyMinimal_of_blockEquivalent_unconditionalBasis
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb_norm : b.nnNormProjBound ≤ 1)
    (hblock : ∀ (m : ℕ → ℕ) (z : ℕ → X),
      (∀ k, m k < m (k + 1)) →
      (∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k) →
      (∀ k, 1 / 2 ≤ ‖z k‖) → (∀ k, ‖z k‖ ≤ 1) →
      ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
        (1 / 2 : ℝ) * ‖∑ k ∈ A, a k • b k‖ ≤ ‖∑ k ∈ A, a k • z k‖ ∧
          ‖∑ k ∈ A, a k • z k‖ ≤ ‖∑ k ∈ A, a k • b k‖) :
    IsLocallyMinimal 𝕜 X := by
  classical
  refine isLocallyMinimal_of_forall_closed_equiv_bound ⟨4, by norm_num, fun W hWc hW_inf ↦ ?_⟩
  have hKpos : 0 < 2 * (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / (2 * (b.nnNormProjBound : ℝ) + 1)
  let step : ∀ k n : ℕ, { t : ℕ × X × X //
      n < t.1 ∧ t.2.1 ∈ W ∧ ‖t.2.1‖ = 1 ∧ t.2.2 = b.proj (Finset.Ico n t.1) t.2.1 ∧
      ‖t.2.1 - t.2.2‖ < ε k ∧ 1 / 2 ≤ ‖t.2.2‖ ∧ ‖t.2.2‖ ≤ b.nnNormProjBound } := fun k n ↦ by
    have hex := exists_gliding_block_step b hW_inf n (div_pos (by positivity) hKpos : 0 < ε k)
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (step k mk).val.1
  let x : ℕ → X := fun k ↦ (step k (m k)).val.2.1
  let z : ℕ → X := fun k ↦ (step k (m k)).val.2.2
  have hm : ∀ k, m k < m (k + 1) := fun k ↦ (step k (m k)).property.1
  have hz_ge : ∀ k, 1 / 2 ≤ ‖z k‖ := fun k ↦ (step k (m k)).property.2.2.2.2.2.1
  have hz_le1 : ∀ k, ‖z k‖ ≤ 1 := fun k ↦
    (step k (m k)).property.2.2.2.2.2.2.trans (mod_cast hb_norm)
  have hz_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := fun k ↦ by
    have hz_eq : z k = b.proj (Finset.Ico (m k) (m (k + 1))) (x k) :=
        (step k (m k)).property.2.2.2.1
    rw [hz_eq]; simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by congr 1; simp [b.ortho, Pi.single_apply, hi]
  obtain ⟨bz, hbz_coe, hbz_coord⟩ :=
    b.exists_block hm hz_proj (by norm_num : (0 : ℝ) < 1 / 2) hz_ge
  let Z : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] X := Z.subtypeₗᵢ
  have hterm_le : ∀ k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := fun k ↦ by
    rw [show jZ (bz k) = z k from hbz_coe k]
    have hcoord2 : ‖bz.coord k‖ ≤ 2 * b.nnNormProjBound := by
      simpa [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] using hbz_coord k
    have hxz : ‖x k - z k‖ < ε k := (step k (m k)).property.2.2.2.2.1
    calc ‖bz.coord k‖ * ‖x k - z k‖
        ≤ (2 * (b.nnNormProjBound : ℝ) + 1) * ε k :=
          (mul_le_mul hcoord2 hxz.le (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (div_pos (by positivity) hKpos).le)
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hs : Summable (fun k ↦ ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hasSum_geometric_eighth.summable
  have hsum_le : (∑' k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) ≤ 1 / 4 :=
    (hs.tsum_le_tsum hterm_le hasSum_geometric_eighth.summable).trans_eq
      hasSum_geometric_eighth.tsum_eq
  have hθ : (∑' k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) < 1 := hsum_le.trans_lt (by norm_num)
  let N : Submodule 𝕜 X := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hNW : N ≤ W := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (step k (m k)).property.2.1)) hWc
  let U : Submodule 𝕜 W := N.comap W.subtype
  let eNU : N ≃ₗᵢ[𝕜] U :=
    { toFun := fun y ↦ ⟨⟨y.val, hNW y.property⟩, y.property⟩, invFun :=
        fun y ↦ ⟨y.val.val, y.property⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  let eZN : Z ≃L[𝕜] N := bz.ambientSmallPerturbationEquiv jZ x hs hθ
  have heZN_norm : ‖(eZN : Z →L[𝕜] N)‖ ≤ 5 / 4 :=
    (bz.norm_ambientSmallPerturbationEquiv_le jZ x hs hθ).trans (by linarith)
  have heZN_symm : ‖(eZN.symm : N →L[𝕜] Z)‖ ≤ 4 / 3 := by
    refine (bz.norm_ambientSmallPerturbationEquiv_symm_le jZ x hs hθ).trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsum_bounds : ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      (1 / 2 : ℝ) * ‖∑ k ∈ A, a k • b k‖ ≤ ‖∑ k ∈ A, a k • bz k‖ ∧
        ‖∑ k ∈ A, a k • bz k‖ ≤ 1 * ‖∑ k ∈ A, a k • b k‖ := fun A a ↦ by
    have hcoe : ‖∑ k ∈ A, a k • bz k‖ = ‖∑ k ∈ A, a k • z k‖ := by
      rw [← Submodule.norm_coe]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbz_coe]
    rw [hcoe, one_mul]
    exact hblock m z hm hz_proj hz_ge hz_le1 A a
  have heq_bz : b.IsEquivalent bz :=
    (b.isEquivalent_iff_exists_norm_sum_bounds bz).mpr
      ⟨1 / 2, by norm_num, 1, zero_lt_one, hsum_bounds⟩
  obtain ⟨heq_norm, heq_symm⟩ :=
    opNorm_equiv_bounds_of_sum_bounds heq_bz (by norm_num) zero_lt_one hsum_bounds
  rw [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] at heq_symm
  let T : X ≃L[𝕜] U := (heq_bz.equiv.trans eZN).trans eNU.toContinuousLinearEquiv
  have hT_norm : ‖(T : X →L[𝕜] U)‖ ≤ 5 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ ?_
    change ‖eNU (eZN (heq_bz.equiv y))‖ ≤ _
    rw [eNU.norm_map]
    calc ‖eZN (heq_bz.equiv y)‖ ≤ ‖(eZN : Z →L[𝕜] N)‖ * ‖heq_bz.equiv y‖ :=
          (eZN : Z →L[𝕜] N).le_opNorm _
      _ ≤ (5 / 4) * (1 * ‖y‖) := by
          gcongr
          exact ((heq_bz.equiv : X →L[𝕜] Z).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right heq_norm (norm_nonneg y))
      _ = 5 / 4 * ‖y‖ := by ring
  have hT_symm : ‖(T.symm : U →L[𝕜] X)‖ ≤ 8 / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    change ‖heq_bz.equiv.symm (eZN.symm (eNU.symm u))‖ ≤ _
    calc ‖heq_bz.equiv.symm (eZN.symm (eNU.symm u))‖
        ≤ ‖(heq_bz.equiv.symm : Z →L[𝕜] X)‖ * ‖eZN.symm (eNU.symm u)‖ :=
          (heq_bz.equiv.symm : Z →L[𝕜] X).le_opNorm _
      _ ≤ 2 * ((4 / 3) * ‖eNU.symm u‖) := by
          gcongr
          exact ((eZN.symm : N →L[𝕜] Z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right heZN_symm (norm_nonneg _))
      _ = 8 / 3 * ‖u‖ := by rw [eNU.symm.norm_map]; ring
  refine ⟨U, T, ?_⟩
  calc ‖(T : X →L[𝕜] U)‖ * ‖(T.symm : U →L[𝕜] X)‖
      ≤ (5 / 4) * (8 / 3) := by gcongr
    _ < 4 := by norm_num

end UnconditionalBlockMinimality

section SequenceWitnesses

private lemma pairwiseDisjoint_Ico_of_strictMono' {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1))
    {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))) := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  rw [Finset.disjoint_left]; intro i hij hik
  rw [Finset.mem_Ico] at hij hik
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have : m (j + 1) ≤ m k := hmono.monotone (by omega); omega
  · have : m (k + 1) ≤ m j := hmono.monotone (by omega); omega

private lemma norm_sum_disjoint_lp' {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ι : Type*} (s : Finset ι) {u : ι → ℓ^p(ℕ, 𝕜)}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k, u i k = 0 ∨ u j k = 0) :
    ‖∑ i ∈ s, u i‖ ^ p.toReal = ∑ i ∈ s, ‖u i‖ ^ p.toReal := by
  classical
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lp.norm_rpow_eq_tsum hp0]
  have hpoint (k : ℕ) : ‖(∑ i ∈ s, u i) k‖ ^ p.toReal = ∑ i ∈ s, ‖u i k‖ ^ p.toReal := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    by_cases hex : ∃ i ∈ s, u i k ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun j hj hji ↦ (hdisj j hj i₀ hi₀ hji k).resolve_right hne)
            (fun h ↦ (h hi₀).elim),
          Finset.sum_eq_single i₀ (fun j hj hji ↦ by
            rw [(hdisj j hj i₀ hi₀ hji k).resolve_right hne, norm_zero, Real.zero_rpow hp0.ne'])
            (fun h ↦ (h hi₀).elim)]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi ↦ hex i hi, norm_zero, Real.zero_rpow hp0.ne',
        Finset.sum_eq_zero fun i hi ↦ by rw [hex i hi, norm_zero, Real.zero_rpow hp0.ne']]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum fun i _ ↦ (lp.memℓp (u i)).summable hp0]
  exact Finset.sum_congr rfl fun i _ ↦ (lp.norm_rpow_eq_tsum hp0 (u i)).symm

/-- Over `ℝ` or `ℂ`, the Banach sequence space `c₀(ℕ, 𝕜)` (`C₀(ℕ, 𝕜)`) is locally minimal. -/
theorem isLocallyMinimal_zeroAtInfty (𝕜 : Type*) [RCLike 𝕜] :
    IsLocallyMinimal 𝕜 C₀(ℕ, 𝕜) := by
  classical
  let bc0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  refine isLocallyMinimal_of_blockEquivalent_unconditionalBasis bc0
    (by rw [UnconditionalSchauderBasis.nnNormProjBound]; refine ciSup_le fun A ↦ ?_;
        exact_mod_cast ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le (ι := ℕ) (𝕜 := 𝕜) A)
    (fun m z hm hz_proj hz_ge hz_le A a ↦ ?_)
  have hz_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → z k i = 0 := fun k i hi ↦ by
    have h := congrArg (fun u : C₀(ℕ, 𝕜) ↦ u i) (hz_proj k).symm
    dsimp only [bc0] at h; rw [h, ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]; simp [hi]
  have heval_bc0 (k : ℕ) : (∑ j ∈ A, a j • bc0 j) k = if k ∈ A then a k else 0 := by
    rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) k, map_sum]
    simp [ZeroAtInftyContinuousMap.evalCLM_apply, bc0,
      ZeroAtInftyContinuousMap.unconditionalBasis_apply,
      ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq A k a]
  refine ⟨?_, ?_⟩
  · rw [mul_comm (1 / 2 : ℝ), ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun k ↦ ?_
    rw [heval_bc0]
    by_cases hkA : k ∈ A
    · simp only [hkA, ↓reduceIte]
      obtain ⟨idx, hidx⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm (z k)
      have hidx_mem : idx ∈ Finset.Ico (m k) (m (k + 1)) := by
        by_contra hnot; rw [hz_supp k idx hnot, norm_zero] at hidx; linarith [hz_ge k]
      have heval_idx : (∑ j ∈ A, a j • z j) idx = a k * z k idx := by
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) idx, map_sum,
          Finset.sum_eq_single k (fun j _ hjk ↦ by
            simp [ZeroAtInftyContinuousMap.evalCLM_apply, hz_supp j idx
              (Finset.disjoint_left.1 (pairwiseDisjoint_Ico_of_strictMono' hm hjk.symm) hidx_mem)])
            (fun hnot ↦ (hnot hkA).elim)]
        simp [ZeroAtInftyContinuousMap.evalCLM_apply]
      have hle_sup : ‖a k * z k idx‖ ≤ ‖∑ j ∈ A, a j • z j‖ := by
        rw [← heval_idx]; exact ZeroAtInftyContinuousMap.norm_coe_le_norm _ idx
      rw [norm_mul, hidx] at hle_sup
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (hz_ge k) (norm_nonneg _)).trans hle_sup
    · simp only [hkA, ↓reduceIte, norm_zero]; positivity
  · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun r ↦ ?_
    rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := 𝕜) r, map_sum]
    by_cases hex : ∃ k ∈ A, r ∈ Finset.Ico (m k) (m (k + 1))
    · obtain ⟨k₀, hk₀A, hrk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun j _ hjk₀ ↦ by
            simp [ZeroAtInftyContinuousMap.evalCLM_apply, hz_supp j r
              (Finset.disjoint_left.1 (pairwiseDisjoint_Ico_of_strictMono' hm hjk₀.symm) hrk₀)])
          (fun hnot ↦ (hnot hk₀A).elim)]
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply, map_smul, smul_eq_mul, norm_mul]
      have hak₀ : ‖a k₀‖ ≤ ‖∑ k ∈ A, a k • bc0 k‖ := by
        simpa [heval_bc0 k₀, hk₀A] using
          ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ k ∈ A, a k • bc0 k) k₀
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((ZeroAtInftyContinuousMap.norm_coe_le_norm (z k₀) r).trans (hz_le k₀))).trans hak₀
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [ZeroAtInftyContinuousMap.evalCLM_apply, hz_supp k r (hex k hk)]]; simp

/-- Over `ℝ` or `ℂ`, the Banach sequence space `ℓ^p(ℕ, 𝕜)` is locally minimal for every
`1 ≤ p < ∞`. -/
theorem isLocallyMinimal_lp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsLocallyMinimal 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := by
  classical
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let bp := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp
  refine isLocallyMinimal_of_blockEquivalent_unconditionalBasis bp
    (by rw [UnconditionalSchauderBasis.nnNormProjBound]; refine ciSup_le fun A ↦ ?_;
        exact_mod_cast lp.norm_unconditionalBasis_proj_le hp A)
    (fun m z hm hz_proj hz_ge hz_le A a ↦ ?_)
  have hz_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → z k i = 0 := fun k i hi ↦ by
    have h := congrArg (fun u : ℓ^p(ℕ, 𝕜) ↦ u i) (hz_proj k).symm
    dsimp only [bp] at h; rw [h, lp.unconditionalBasis_proj_apply]; simp [hi]
  have hnorm_bp : ‖∑ k ∈ A, a k • bp k‖ ^ p.toReal = ∑ k ∈ A, ‖a k‖ ^ p.toReal := by
    have h := norm_sum_disjoint_lp' hp A (u := fun k ↦ a k • bp k)
      fun i _ j _ hij r ↦
        if hri : r = i then
          Or.inr (by subst hri; simp [bp, lp.unconditionalBasis_apply, lp.single_apply, hij.symm])
        else Or.inl (by simp [bp, lp.unconditionalBasis_apply, lp.single_apply, hri])
    rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp [bp, lp.unconditionalBasis_apply, norm_smul,
        lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))]
  have hnorm_z : ‖∑ k ∈ A, a k • z k‖ ^ p.toReal = ∑ k ∈ A, (‖a k‖ * ‖z k‖) ^ p.toReal := by
    have h := norm_sum_disjoint_lp' hp A (u := fun k ↦ a k • z k)
      fun i _ j _ hij r ↦
        if hri : r ∈ Finset.Ico (m i) (m (i + 1)) then
          Or.inr (by simp [hz_supp j r (Finset.disjoint_left.1
            (pairwiseDisjoint_Ico_of_strictMono' hm hij) hri)])
        else Or.inl (by simp [hz_supp i r hri])
    rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul]
  refine ⟨?_, ?_⟩
  · have hpow : ((1 / 2 : ℝ) * ‖∑ k ∈ A, a k • bp k‖) ^ p.toReal ≤
        ‖∑ k ∈ A, a k • z k‖ ^ p.toReal := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _), hnorm_bp, hnorm_z, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm ((1 / 2 : ℝ) ^ p.toReal), ← Real.mul_rpow (norm_nonneg _) (by norm_num)]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (hz_ge k) (norm_nonneg _)) hp0.le
    exact (Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hp0).mp hpow
  · have hpow : ‖∑ k ∈ A, a k • z k‖ ^ p.toReal ≤ ‖∑ k ∈ A, a k • bp k‖ ^ p.toReal := by
      rw [hnorm_bp, hnorm_z]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) (hz_le k)) hp0.le
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hpow

/-- Sharpness witness: `c₀(ℕ, ℝ) × ℓ^2(ℕ, ℝ)` is not locally minimal. -/
theorem not_isLocallyMinimal_zeroAtInfty_prod_l2 :
    ¬ IsLocallyMinimal ℝ (C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2) := by
  rintro ⟨K, hK, hmin⟩
  let fstCLM : (C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] C₀(ℕ, ℝ) :=
    ContinuousLinearMap.fst ℝ C₀(ℕ, ℝ) (lp (fun _ : ℕ ↦ ℝ) 2)
  let Z : Submodule ℝ (C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2) := LinearMap.ker fstCLM.toLinearMap
  have hZc : IsClosed (Z : Set (C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2)) := fstCLM.isClosed_ker
  let eZ : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] Z :=
    { toFun := fun y ↦ ⟨(0, y), rfl⟩, invFun := fun z ↦ z.val.2,
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero (0 : C₀(ℕ, ℝ))).symm rfl),
      map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl),
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl),
      norm_map' := fun y ↦ by
        change max ‖(0 : C₀(ℕ, ℝ))‖ ‖y‖ = ‖y‖
        simp [norm_zero] }
  have hZ_inf : ¬ FiniteDimensional ℝ Z := fun hZ_fin ↦ by
    let _ := hZ_fin
    let _ : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := eZ.symm.toLinearEquiv.finiteDimensional
    exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  let m : ℕ := Nat.ceil (K ^ 2) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hK2_lt_m : K ^ 2 < m := by
    have hceil : K ^ 2 ≤ Nat.ceil (K ^ 2) := Nat.le_ceil _
    have hnat : ((Nat.ceil (K ^ 2) : ℕ) : ℝ) < m := by exact_mod_cast Nat.lt_succ_self _
    linarith
  let u : Fin m → C₀(ℕ, ℝ) := fun j ↦
    ∑ r : Fin (2 ^ m),
      (if r.val.testBit j.val then (1 : ℝ) else -1) • ZeroAtInftyContinuousMap.single r.val (1 : ℝ)
  have hu_norm : ∀ j : Fin m, ‖u j‖ ≤ 1 := fun j ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun k ↦ ?_
    dsimp [u]
    rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) k, map_sum]
    by_cases hk : k < 2 ^ m
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun r _ hr ↦ by
            have hne : k ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
            simp only [ZeroAtInftyContinuousMap.evalCLM_apply]
            split_ifs <;> simp [ZeroAtInftyContinuousMap.single_apply, hne])
          (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp only [ZeroAtInftyContinuousMap.evalCLM_apply, map_smul, smul_eq_mul,
        ZeroAtInftyContinuousMap.single_apply, ↓reduceIte, mul_one]
      split_ifs <;> norm_num
    · rw [Finset.sum_eq_zero fun r _ ↦ by
        have hne : k ≠ r.val := fun h ↦ hk (h ▸ r.isLt)
        simp only [ZeroAtInftyContinuousMap.evalCLM_apply]
        split_ifs <;> simp [ZeroAtInftyContinuousMap.single_apply, hne]]; simp
  let e : Fin m → C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ (u j, 0)
  let E : Submodule ℝ (C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2) := Submodule.span ℝ (Set.range e)
  have hE_fin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨F, T, hT⟩ := hmin Z hZc hZ_inf E hE_fin
  let eE : Fin m → E := fun j ↦ ⟨e j, Submodule.subset_span ⟨j, rfl⟩⟩
  let c : ℝ := ‖(T.symm : F →L[ℝ] E)‖
  let v : Fin m → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ c • eZ.symm (T (eE j))
  refine not_exists_sign_lower_bound_inner hm_pos hK2_lt_m v (fun j ↦ ?_) (fun s hs ↦ ?_)
  · have hc0 : 0 ≤ c := norm_nonneg (T.symm : F →L[ℝ] E)
    have hej : ‖eE j‖ ≤ 1 := by
      change max ‖u j‖ ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 1
      simpa [norm_zero] using hu_norm j
    calc ‖v j‖ = c * ‖T (eE j)‖ := by
          simp [v, norm_smul, abs_of_nonneg hc0, eZ.symm.norm_map]
      _ ≤ c * (‖(T : E →L[ℝ] F)‖ * ‖eE j‖) := by gcongr; exact (T : E →L[ℝ] F).le_opNorm _
      _ ≤ c * (‖(T : E →L[ℝ] F)‖ * 1) := by gcongr
      _ = ‖(T : E →L[ℝ] F)‖ * c := by ring
      _ ≤ K := hT.le
  · let r₀ : ℕ := ∑ j : Fin m, if s j = 1 then 2 ^ j.val else 0
    have hr₀_lt : r₀ < 2 ^ m := by
      have hsum_le : r₀ ≤ ∑ j : Fin m, 2 ^ j.val :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
      have hgeom : (∑ j : Fin m, 2 ^ j.val) = 2 ^ m - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hr₀_bit : ∀ j : Fin m, r₀.testBit j.val = decide (s j = 1) := by
      intro j
      let f : Fin m → ℕ := fun i ↦ if s i = 1 then 2 ^ i.val else 0
      let lo : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), f i
      let hi : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j.val < i.val), f i
      have hpart : r₀ = lo + f j + hi := by
        have h1 := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin m)) (fun i : Fin m ↦ i.val < j.val) f).symm
        have hnot : (Finset.univ.filter fun i : Fin m ↦ ¬ i.val < j.val) =
            insert j (Finset.univ.filter fun i : Fin m ↦ j.val < i.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hnot, Finset.sum_insert (by simp)] at h1
        change r₀ = lo + (f j + hi) at h1
        omega
      have hlo_lt : lo < 2 ^ j.val := by
        have hle1 : lo ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), 2 ^ i.val :=
          Finset.sum_le_sum fun i _ ↦ by dsimp [f]; split_ifs <;> simp
        have hle2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val), 2 ^ i.val) ≤
            ∑ k ∈ Finset.range j.val, 2 ^ k := by
          refine Finset.sum_le_sum_of_injOn (fun i : Fin m ↦ i.val)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ by
              rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ Nat.zero_le _)
        have hgeom : (∑ k ∈ Finset.range j.val, 2 ^ k) = 2 ^ j.val - 1 := by
          induction j.val with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
        have hpos : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
        omega
      obtain ⟨q, hq⟩ : 2 ^ (j.val + 1) ∣ hi :=
        Finset.dvd_sum fun i hi' ↦ by
          rw [Finset.mem_filter] at hi'
          dsimp [f]; split_ifs
          · exact Nat.pow_dvd_pow 2 (by omega)
          · exact dvd_zero _
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hsj : s j = 1
      · have hr_eq : r₀ = 2 ^ j.val * (2 * q + 1) + lo := by
          have hfj : f j = 2 ^ j.val := by simp [f, hsj]
          rw [hpart, hfj, hq, pow_succ]; ring
        rw [hr_eq, Nat.mul_add_div (Nat.two_pow_pos j.val), Nat.div_eq_of_lt hlo_lt, add_zero]
        simp [hsj]
      · have hr_eq : r₀ = 2 ^ j.val * (2 * q) + lo := by
          have hfj : f j = 0 := by simp [f, hsj]
          rw [hpart, hfj, hq, pow_succ]; ring
        rw [hr_eq, Nat.mul_add_div (Nat.two_pow_pos j.val), Nat.div_eq_of_lt hlo_lt, add_zero]
        simp [hsj]
    have hnorm_u : (m : ℝ) ≤ ‖∑ j : Fin m, s j • u j‖ := by
      have heval : (∑ j : Fin m, s j • u j) r₀ = (m : ℝ) := by
        rw [← ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℝ) r₀, map_sum]
        have hterm : ∀ j : Fin m,
            ZeroAtInftyContinuousMap.evalCLM ℝ r₀ (s j • u j) = 1 := fun j ↦ by
          rw [map_smul, smul_eq_mul]
          dsimp [u]
          rw [map_sum, Finset.sum_eq_single ⟨r₀, hr₀_lt⟩ (fun r _ hr ↦ by
                have hne : r₀ ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
                simp only [ZeroAtInftyContinuousMap.evalCLM_apply]
                split_ifs <;> simp [ZeroAtInftyContinuousMap.single_apply, hne])
              (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp only [ZeroAtInftyContinuousMap.evalCLM_apply, map_smul, smul_eq_mul,
            ZeroAtInftyContinuousMap.single_apply, ↓reduceIte, mul_one, hr₀_bit j]
          rcases hs j with h1 | hm1
          · simp [h1]
          · simp [hm1]
        simp [hterm]
      have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm (∑ j : Fin m, s j • u j) r₀
      rw [heval, Real.norm_of_nonneg (Nat.cast_nonneg m)] at hle
      exact hle
    have hnorm_e : (m : ℝ) ≤ ‖∑ j : Fin m, s j • eE j‖ := by
      have hval : ((∑ j : Fin m, s j • eE j : E) : C₀(ℕ, ℝ) × lp (fun _ : ℕ ↦ ℝ) 2).1 =
          ∑ j : Fin m, s j • u j := by
        simp [eE, e, Prod.fst_sum]
      rw [← Submodule.norm_coe]
      exact hnorm_u.trans (hval ▸ le_max_left _ _)
    have hsum_v : ∑ j, s j • v j = c • eZ.symm (T (∑ j, s j • eE j)) := by
      rw [map_sum, Submodule.coe_sum, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, SetLike.val_smul, map_smul, smul_comm]
    have hc0 : 0 ≤ c := norm_nonneg (T.symm : F →L[ℝ] E)
    rw [hsum_v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0, eZ.symm.norm_map]
    calc (m : ℝ) ≤ ‖∑ j : Fin m, s j • eE j‖ := hnorm_e
      _ = ‖T.symm (T (∑ j : Fin m, s j • eE j))‖ := by simp
      _ ≤ c * ‖T (∑ j : Fin m, s j • eE j)‖ := (T.symm : F →L[ℝ] E).le_opNorm _

end SequenceWitnesses

end NormedSpace

end
