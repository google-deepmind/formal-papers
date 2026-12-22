/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.CEllipticIdentity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Adjoint Kernel Spanning and Normal-Symbol Adjugate Differential Identity

For finite-dimensional real inner product spaces `E`, `V`, `W` and a homogeneous first-order
constant-coefficient symbol `A : E →L[ℝ] (V →L[ℝ] W)`, this module proves under standard Lean
axioms:

1. **Unit-sphere adjoint kernel spanning** (`PaperLib.OperatorBV.span_adjointSymbol_ker_eq_top`
   and `PaperLib.OperatorBV.exists_cancelling_adjoint_decomp`): when `A` is a cancelling symbol, `W`
   is spanned by vectors `w` satisfying `adjointSymbol A ν w = 0` for unit directions `‖ν‖ = 1`.
2. **Orthogonal hyperplane splitting**
   (`PaperLib.OperatorBV.exists_hyperplane_linearIsometryEquiv`): every unit vector `ν ∈ E`
   (`dim_ℝ E ≥ 2`) extends to a linear isometry equivalence
   `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ≃ₗᵢ[ℝ] E` mapping `(1, 0)` to
   `ν`.
3. **Cancelling normal-tangential adjugate PDE identity**
   (`PaperLib.OperatorBV.exists_cancelling_normal_tangential_pde`): on `E₀ = WithLp 2 (ℝ × H)` for
   an `ℝ`-elliptic symbol `A₀` and `w ∈ ker (A₀ (1, 0)*)`, the `2m`-th normal derivative
   `∂_t^{2m} ⟪A₀(D)u, w⟫` (`m = dim_ℝ V ≥ 1`) is a finite sum of mixed derivatives
   `∂_{x'}^β ∂_t^k (R_{k, β} (A₀(D)u))` with `k < 2m` and tangential order `|β| = 2m - k ≥ 1`.

## Main results

* `PaperLib.OperatorBV.span_adjointSymbol_ker_eq_top`
* `PaperLib.OperatorBV.exists_cancelling_adjoint_decomp`
* `PaperLib.OperatorBV.exists_hyperplane_linearIsometryEquiv`
* `PaperLib.OperatorBV.exists_cancelling_normal_tangential_pde`

## References

* J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
  differential operators*, J. Eur. Math. Soc. (JEMS) 15 (2013), no. 3, 877–921.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap OperatorBV TauCeti
open scoped ContDiff InnerProductSpace IsMulCommutative Matrix

namespace PaperLib.OperatorBV

/-! ### Section 1: Spanning of `W` by Unit-Sphere Adjoint Kernels -/

section AdjointKernelSpanning

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- For a cancelling symbol `A : E →L[ℝ] (V →L[ℝ] W)` on a normed space `E`, the union of the
adjoint kernels `ker (adjointSymbol A ν)` over unit vectors `‖ν‖ = 1` spans `W`. -/
theorem span_adjointSymbol_ker_eq_top {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCancellingSymbol A) :
    Submodule.span ℝ {w : W | ∃ ν : E, ‖ν‖ = 1 ∧ adjointSymbol A ν w = 0} = ⊤ := by
  set G : Set W := {w : W | ∃ ν : E, ‖ν‖ = 1 ∧ adjointSymbol A ν w = 0}
  set S : Submodule ℝ W := Submodule.span ℝ G
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro w₀ hw₀
  refine (isCancellingSymbol_iff A).mp hA w₀ fun ξ hξ ↦ ?_
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set ν : E := ‖ξ‖⁻¹ • ξ
  have hν_norm : ‖ν‖ = 1 := by simp [ν, norm_smul, hnξ.ne']
  set Rν : Submodule ℝ W := LinearMap.range (A ν).toLinearMap
  have hw₀_mem : w₀ ∈ Rν := by
    rw [← Submodule.orthogonal_orthogonal Rν]
    refine (Submodule.mem_orthogonal Rνᗮ w₀).mpr fun u hu ↦ ?_
    have hadj : adjointSymbol A ν u = 0 := by
      refine ext_inner_left ℝ fun v ↦ ?_
      rw [inner_zero_right, inner_adjointSymbol_right]
      exact (Submodule.mem_orthogonal Rν u).mp hu (A ν v) ⟨v, rfl⟩
    have huS : u ∈ S := Submodule.subset_span ⟨ν, hν_norm, hadj⟩
    exact (Submodule.mem_orthogonal S w₀).mp hw₀ u huS
  obtain ⟨v₀, hv₀⟩ := hw₀_mem
  refine ⟨‖ξ‖⁻¹ • v₀, ?_⟩
  have hξ_eq : ξ = ‖ξ‖ • ν := by simp [ν, smul_smul, hnξ.ne']
  have h1 : A ξ (‖ξ‖⁻¹ • v₀) = w₀ := by
    calc A ξ (‖ξ‖⁻¹ • v₀)
        = A (‖ξ‖ • ν) (‖ξ‖⁻¹ • v₀) := by rw [← hξ_eq]
      _ = (‖ξ‖ * ‖ξ‖⁻¹) • A ν v₀ := by rw [A.map_smul, smul_apply, (A ν).map_smul, smul_smul]
      _ = w₀ := by rw [mul_inv_cancel₀ hnξ.ne', one_smul]; exact hv₀
  exact h1

/-- Finite coordinate decomposition of `W` along unit-sphere adjoint kernel vectors of a cancelling
symbol `A`. -/
theorem exists_cancelling_adjoint_decomp {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCancellingSymbol A) :
    ∃ (L : ℕ) (ν : Fin L → E) (w : Fin L → W) (θ : Fin L → (W →L[ℝ] ℝ)),
      (∀ l, ‖ν l‖ = 1) ∧ (∀ l, adjointSymbol A (ν l) (w l) = 0) ∧
      ∀ y : W, ∑ l : Fin L, θ l y • w l = y := by
  classical
  set G : Set W := {w : W | ∃ ν : E, ‖ν‖ = 1 ∧ adjointSymbol A ν w = 0}
  have hspan : Submodule.span ℝ G = ⊤ := span_adjointSymbol_ker_eq_top hA
  let bW := stdOrthonormalBasis ℝ W
  have hmem (r : Fin (Module.finrank ℝ W)) :
      ∃ (n : ℕ) (c : Fin n → ℝ) (g : Fin n → G), ∑ j : Fin n, c j • (g j : W) = bW r :=
    Submodule.mem_span_set'.mp (hspan ▸ Submodule.mem_top)
  choose n c g hg using hmem
  let Idx := Σ r : Fin (Module.finrank ℝ W), Fin (n r)
  let L : ℕ := Fintype.card Idx
  let ev : Idx ≃ Fin L := Fintype.equivFin Idx
  let w : Fin L → W := fun l ↦ (g (ev.symm l).1 (ev.symm l).2 : W)
  let ν : Fin L → E := fun l ↦ Classical.choose (g (ev.symm l).1 (ev.symm l).2).property
  let θ : Fin L → (W →L[ℝ] ℝ) := fun l ↦
    c (ev.symm l).1 (ev.symm l).2 • innerSL ℝ (bW (ev.symm l).1)
  refine ⟨L, ν, w, θ, fun l ↦ (Classical.choose_spec (g (ev.symm l).1 (ev.symm l).2).property).1,
    fun l ↦ (Classical.choose_spec (g (ev.symm l).1 (ev.symm l).2).property).2, fun y ↦ ?_⟩
  have hterm_idx (p : Idx) :
      θ (ev p) y • w (ev p) = (c p.1 p.2 * ⟪bW p.1, y⟫_ℝ) • (g p.1 p.2 : W) := by
    dsimp only [θ, w]
    rw [ev.symm_apply_apply]
    simp [smul_eq_mul]
  rw [← ev.sum_comp (fun l ↦ θ l y • w l)]
  simp_rw [hterm_idx]
  rw [Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (bW.sum_repr' y)
  calc ∑ j : Fin (n r), (c r j * ⟪bW r, y⟫_ℝ) • (g r j : W)
      = ⟪bW r, y⟫_ℝ • ∑ j : Fin (n r), c r j • (g r j : W) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = ⟪bW r, y⟫_ℝ • bW r := by rw [hg r]

end AdjointKernelSpanning

/-! ### Section 2: Orthogonal Hyperplane Splitting Adapted to a Unit Normal -/

section HyperplaneSplitting

/-- Given `dim_ℝ E ≥ 2` and a unit vector `ν ∈ E`, constructs a linear isometry equivalence
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ≃ₗᵢ[ℝ] E` sending `(1, 0)` to
`ν`. -/
theorem exists_hyperplane_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) {ν : E} (hν : ‖ν‖ = 1) :
    ∃ iso : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ≃ₗᵢ[ℝ] E,
      iso (WithLp.toLp 2 (1, 0)) = ν := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν
  let K : Submodule ℝ E := (ℝ ∙ ν)ᗮ
  have hK_dim : Module.finrank ℝ K = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
    rw [finrank_span_singleton hν0] at hsum
    dsimp only [K]
    omega
  set H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
  have hKH : Module.finrank ℝ K = Module.finrank ℝ H := by simp [H, hK_dim]
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr hKH)
  let isoK : H ≃ₗᵢ[ℝ] K := (stdOrthonormalBasis ℝ H).repr.trans bK.repr.symm
  let f_lin : WithLp 2 (ℝ × H) →ₗ[ℝ] E :=
    { toFun := fun p ↦ (WithLp.ofLp p).1 • ν + (isoK (WithLp.ofLp p).2 : E)
      map_add' := fun p q ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, map_add,
          Submodule.coe_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
          LinearIsometryEquiv.map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add] }
  have hnorm (p : WithLp 2 (ℝ × H)) : ‖f_lin p‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    set t : ℝ := (WithLp.ofLp p).1
    set x' : H := (WithLp.ofLp p).2
    have horth : ⟪t • ν, (isoK x' : E)⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_comm,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (isoK x').property, mul_zero]
    have hsq1 : ‖t • ν + (isoK x' : E)‖ ^ 2 = ‖t‖ ^ 2 + ‖x'‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hν, mul_one,
        Submodule.norm_coe, isoK.norm_map]
    change ‖t • ν + (isoK x' : E)‖ ^ 2 = ‖p‖ ^ 2
    rw [hsq1, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  let f_li : WithLp 2 (ℝ × H) →ₗᵢ[ℝ] E := ⟨f_lin, hnorm⟩
  have hdim_eq : Module.finrank ℝ (WithLp 2 (ℝ × H)) = Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × H)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    simp only [H, finrank_euclideanSpace_fin]
    omega
  have hsurj : Function.Surjective f_li.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp f_li.injective
  refine ⟨⟨LinearEquiv.ofBijective f_li.toLinearMap ⟨f_li.injective, hsurj⟩, f_li.norm_map⟩, ?_⟩
  change f_lin (WithLp.toLp 2 (1, 0)) = ν
  simp [f_lin]

end HyperplaneSplitting

/-! ### Section 3: Normal-Symbol Adjugate Differential Identity -/

section NormalAdjugatePDE

private theorem isHomogeneous_prod_deg {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (deg : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (deg i)) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_C σ (1 : R)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isHomogeneous_det_deg {d m q : ℕ}
    {B : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℝ)}
    (hB : ∀ i j, (B i j).IsHomogeneous q) : B.det.IsHomogeneous (m * q) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun τ _ ↦ ?_
  have hprod : (∏ j : Fin m, B (τ j) j).IsHomogeneous (m * q) := by
    simpa using isHomogeneous_prod_deg Finset.univ (fun j ↦ B (τ j) j) (fun _ ↦ q)
      fun j _ ↦ hB (τ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, hprod, hprod.neg]

private theorem isHomogeneous_adjugate_deg {d m q : ℕ}
    {B : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d) ℝ)}
    (hB : ∀ i j, (B i j).IsHomogeneous q) (i j : Fin m) :
    (B.adjugate i j).IsHomogeneous ((m - 1) * q) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun τ _ ↦ ?_
  have hterm :
      (∏ r : Fin m, B.updateRow j (Pi.single i 1) (τ r) r).IsHomogeneous ((m - 1) * q) := by
    by_cases hτ : τ i = j
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [hτ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
      have heq : ∏ r ∈ Finset.univ.erase i, B.updateRow j (Pi.single i 1) (τ r) r =
          ∏ r ∈ Finset.univ.erase i, B (τ r) r := Finset.prod_congr rfl fun r hr ↦ by
        have hne : τ r ≠ j := fun h0 ↦ Finset.ne_of_mem_erase hr (τ.injective (h0.trans hτ.symm))
        simp [Matrix.updateRow_ne hne]
      have hcard : ∑ _r ∈ Finset.univ.erase i, q = (m - 1) * q := by
        simp [Finset.card_erase_of_mem]
      rw [heq, ← hcard]
      exact isHomogeneous_prod_deg _ _ (fun _ ↦ q) fun r _ ↦ hB (τ r) r
    · have h0 : ∏ r : Fin m, B.updateRow j (Pi.single i 1) (τ r) r = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (τ.symm j)) <| by
          have hne : τ.symm j ≠ i := fun h ↦ hτ (by rw [← h, Equiv.apply_symm_apply])
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
      rw [h0]; exact MvPolynomial.isHomogeneous_zero _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, hterm, hterm.neg]

private theorem isHomogeneous_eq_sum_multiIndices {d r : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous r) :
    p = ∑ α ∈ multiIndicesEq d r, MvPolynomial.C (p.coeff (Finsupp.equivFunOnFinite.symm α)) *
        ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (α i) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  have hsub : p.support ⊆ (multiIndicesEq d r).image Finsupp.equivFunOnFinite.symm := fun s hs ↦
    Finset.mem_image.mpr ⟨(s : Fin d → ℕ), mem_multiIndicesEq.mpr (by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
        hp (MvPolynomial.mem_support_iff.mp hs)),
      by ext i; rfl⟩
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]),
    Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

private theorem eval_single_zero_eq_coeff {n r : ℕ} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hq : q.IsHomogeneous r) :
    MvPolynomial.eval (Pi.single 0 (1 : ℝ)) q =
      q.coeff (Finsupp.equivFunOnFinite.symm (Pi.single 0 r)) := by
  classical
  conv_lhs => rw [isHomogeneous_eq_sum_multiIndices hq]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
  have hmem : (Pi.single 0 r : Fin (n + 1) → ℕ) ∈ multiIndicesEq (n + 1) r := by
    rw [mem_multiIndicesEq]; simp [Pi.single_apply]
  rw [Finset.sum_eq_single (Pi.single 0 r) (fun α hα hne ↦ ?_) (fun h ↦ absurd hmem h)]
  · have hprod1 : ∏ i : Fin (n + 1), (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) i ^
        (Pi.single 0 r : Fin (n + 1) → ℕ) i = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
    rw [hprod1, mul_one]
  · have hsum : ∑ i : Fin (n + 1), α i = r := mem_multiIndicesEq.mp hα
    obtain ⟨l, hl⟩ : ∃ l : Fin n, α l.succ ≠ 0 := by
      by_contra! hall
      apply hne
      have h0 : α 0 = r := by
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ ↦ hall l, add_zero] at hsum
        exact hsum
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [h0]
      · simp [hall j]
    have hzero : ∏ i : Fin (n + 1), (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) i ^ (α i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l.succ) (by
        have hne0 : l.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero l
        rw [Pi.single_eq_of_ne hne0, zero_pow hl])
    rw [hzero, mul_zero]

private def smoothSub (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] :
    Submodule ℝ (E₀ → ℝ) where
  carrier := { f : E₀ → ℝ | ContDiff ℝ ∞ f }
  zero_mem' := by change ContDiff ℝ ∞ (0 : E₀ → ℝ); exact contDiff_const
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) := hf.add hg
  smul_mem' c {f} (hf : ContDiff ℝ ∞ f) := hf.const_smul c

private theorem mem_smoothSub_iff {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {f : E₀ → ℝ} : f ∈ smoothSub E₀ ↔ ContDiff ℝ ∞ f := Iff.rfl

private theorem contDiff_lineDeriv_smooth {E₀ F : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₀ → F} (hf : ContDiff ℝ ∞ f) (v : E₀) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) := by
  rw [show (fun x ↦ lineDeriv ℝ f x v) = fun x ↦ fderiv ℝ f x v from
    funext fun x ↦ (hf.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem withLp_prod_ext {α β : Type*} {p q : WithLp 2 (α × β)}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q := by
  cases p; cases q; congr; exact Prod.ext h1 h2

private theorem clm_iteratedDeriv_comp {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (k : ℕ) (t₀ : ℝ) :
    iteratedDeriv k (fun t ↦ L (γ t)) t₀ = L (iteratedDeriv k γ t₀) := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun t ↦ L (γ t)) = fun t ↦ L (deriv γ t) :=
      funext fun t ↦ (L.hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt).deriv
    have hcd_deriv : ContDiff ℝ ∞ (deriv γ) := by
      have heq : deriv γ = fun t ↦ lineDeriv ℝ γ t (1 : ℝ) := funext fun t ↦ by
        simp [lineDeriv, deriv_comp_const_add]
      exact heq ▸ contDiff_lineDeriv_smooth hγ (1 : ℝ)
    rw [congrFun iteratedDeriv_succ' t₀, hderiv, ih hcd_deriv,
      ← congrFun iteratedDeriv_succ' t₀]

private theorem contDiff_iteratedDeriv_normal_slice {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : WithLp 2 (ℝ × H) → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (t₀ : ℝ) :
    ContDiff ℝ ∞ (fun x' : H ↦ iteratedDeriv k (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) := by
  let e₀ : WithLp 2 (ℝ × H) := WithLp.toLp 2 ((1 : ℝ), (0 : H))
  let step : (WithLp 2 (ℝ × H) → F) → (WithLp 2 (ℝ × H) → F) := fun g z ↦ lineDeriv ℝ g z e₀
  have hcd : ∀ (q : ℕ) {g : WithLp 2 (ℝ × H) → F},
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ (step^[q] g) := by
    intro q; induction q with
    | zero => intro g hg; exact hg
    | succ q ih => intro g hg; exact ih (contDiff_lineDeriv_smooth hg e₀)
  have heq : ∀ (q : ℕ) (s : ℝ) (x' : H),
      (step^[q] f) (WithLp.toLp 2 (s, x')) =
        iteratedDeriv q (fun t ↦ f (WithLp.toLp 2 (t, x'))) s := by
    intro q; induction q with
    | zero => intro s x'; simp
    | succ q ih =>
      intro s x'
      rw [Function.iterate_succ_apply']
      change deriv (fun r : ℝ ↦ (step^[q] f) (WithLp.toLp 2 (s, x') + r • e₀)) 0 = _
      have hfun : (fun r : ℝ ↦ (step^[q] f) (WithLp.toLp 2 (s, x') + r • e₀)) =
          fun r : ℝ ↦ iteratedDeriv q (fun t ↦ f (WithLp.toLp 2 (t, x'))) (s + r) := by
        ext r
        have hp : WithLp.toLp 2 (s, x') + r • e₀ = WithLp.toLp 2 (s + r, x') := by
          apply withLp_prod_ext <;> simp [e₀]
        rw [hp, ih (s + r) x']
      rw [hfun, deriv_comp_const_add, add_zero, iteratedDeriv_succ]
  have hslice : (fun x' : H ↦ iteratedDeriv k (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) =
      fun x' : H ↦ (step^[k] f) (WithLp.toLp 2 (t₀, x')) :=
    funext fun x' ↦ (heq k t₀ x').symm
  rw [hslice]
  exact (hcd k hf).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id))

private theorem lineDeriv_comm_smooth {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {f : E₀ → ℝ} (hf : ContDiff ℝ ∞ f) (v w x : E₀) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y v) x w := by
  have h1 : (fun y ↦ lineDeriv ℝ f y w) = fun y ↦ fderiv ℝ f y w :=
    funext fun y ↦ (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  have h2 : (fun y ↦ lineDeriv ℝ f y v) = fun y ↦ fderiv ℝ f y v :=
    funext fun y ↦ (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hw : HasFDerivAt (fun y ↦ fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd_at
  have hv : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_at
  rw [h1, h2, (hw.hasLineDerivAt v).lineDeriv, (hv.hasLineDerivAt w).lineDeriv]
  exact second_derivative_symmetric (fun y ↦ (hf.differentiable (by simp) y).hasFDerivAt) hfd_at v w

private def modelBasisVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : Fin (Module.finrank ℝ H + 1) → WithLp 2 (ℝ × H) :=
  Fin.cases (WithLp.toLp 2 ((1 : ℝ), (0 : H)))
    (fun l ↦ WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ H l))

private def modelBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] :
    OrthonormalBasis (Fin (Module.finrank ℝ H + 1)) ℝ (WithLp 2 (ℝ × H)) :=
  OrthonormalBasis.mk (v := modelBasisVec)
    (by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun l ↦ ?_) i <;> refine Fin.cases ?_ (fun r ↦ ?_) j
      · simp [modelBasisVec]
      · simp [modelBasisVec, (Fin.succ_ne_zero r).symm]
      · simp [modelBasisVec, Fin.succ_ne_zero l]
      · simp only [modelBasisVec, Fin.cases_succ, WithLp.prod_inner_apply, inner_zero_left,
          zero_add, Fin.succ_inj]
        exact orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ H).orthonormal l r)
    (by
      rintro p -
      have hp_eq : p = (WithLp.ofLp p).1 • modelBasisVec 0 +
          ∑ l : Fin (Module.finrank ℝ H),
            ⟪stdOrthonormalBasis ℝ H l, (WithLp.ofLp p).2⟫_ℝ • modelBasisVec l.succ := by
        apply withLp_prod_ext
        · simp [modelBasisVec, Prod.fst_sum]
        · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Prod.snd_add,
            Prod.smul_snd, Prod.snd_sum, modelBasisVec, Fin.cases_zero, Fin.cases_succ,
            smul_zero, zero_add]
          exact ((stdOrthonormalBasis ℝ H).sum_repr' (WithLp.ofLp p).2).symm
      rw [hp_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
        (Submodule.sum_mem _ fun l _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l.succ))))

private theorem modelBasis_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] :
    modelBasis (H := H) 0 = WithLp.toLp 2 ((1 : ℝ), (0 : H)) := by
  simp [modelBasis, modelBasisVec]

private theorem modelBasis_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (l : Fin (Module.finrank ℝ H)) :
    modelBasis (H := H) l.succ = WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ H l) := by
  simp [modelBasis, modelBasisVec]

private theorem iterate_normal_lineDeriv_eq_iteratedDeriv {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D₀ : Module.End ℝ (smoothSub (WithLp 2 (ℝ × H))))
    (hD₀ : ∀ g : smoothSub (WithLp 2 (ℝ × H)),
      (D₀ g).val = fun p ↦ lineDeriv ℝ g.val p (WithLp.toLp 2 ((1 : ℝ), (0 : H))))
    (k : ℕ) (g : smoothSub (WithLp 2 (ℝ × H))) (t : ℝ) (x' : H) :
    ((D₀ ^ k) g).val (WithLp.toLp 2 (t, x')) =
      iteratedDeriv k (fun s ↦ g.val (WithLp.toLp 2 (s, x'))) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hD₀]
    dsimp only [lineDeriv]
    have hfun : (fun r : ℝ ↦ ((D₀ ^ k) g).val
        (WithLp.toLp 2 (t, x') + r • WithLp.toLp 2 ((1 : ℝ), (0 : H)))) =
        fun r : ℝ ↦ iteratedDeriv k (fun s ↦ g.val (WithLp.toLp 2 (s, x'))) (t + r) := by
      ext r
      have hp : WithLp.toLp 2 (t, x') + r • WithLp.toLp 2 ((1 : ℝ), (0 : H)) =
          WithLp.toLp 2 (t + r, x') := by
        apply withLp_prod_ext <;> simp
      rw [hp, ih (t + r)]
    rw [hfun, deriv_comp_const_add, add_zero, iteratedDeriv_succ]

private theorem prod_tangential_act_eq_iteratedCoordDerivFun {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (S : Subalgebra ℝ (Module.End ℝ (smoothSub (WithLp 2 (ℝ × H)))))
    (ev : MvPolynomial (Fin (Module.finrank ℝ H + 1)) ℝ →+* S)
    (hX : ∀ (l : Fin (Module.finrank ℝ H)) (g : smoothSub (WithLp 2 (ℝ × H))),
      (S.val (ev (MvPolynomial.X l.succ)) g).val =
        fun p ↦ lineDeriv ℝ g.val p (WithLp.toLp 2 (0, stdOrthonormalBasis ℝ H l)))
    (β : Fin (Module.finrank ℝ H) → ℕ) (h : smoothSub (WithLp 2 (ℝ × H)))
    (t₀ : ℝ) (x₀ : H) :
    (S.val (ev (∏ l : Fin (Module.finrank ℝ H), (MvPolynomial.X l.succ) ^ (β l))) h).val
      (WithLp.toLp 2 (t₀, x₀)) =
      iteratedCoordDerivFun β (fun x' ↦ h.val (WithLp.toLp 2 (t₀, x'))) x₀ := by
  classical
  let n := Module.finrank ℝ H
  suffices ∀ (m : ℕ) (γ : Fin n → ℕ), (∑ l, γ l = m) → ∀ z : H,
      (S.val (ev (∏ l : Fin n, (MvPolynomial.X l.succ) ^ (γ l))) h).val (WithLp.toLp 2 (t₀, z)) =
        iteratedCoordDerivFun γ (fun x' ↦ h.val (WithLp.toLp 2 (t₀, x'))) z from
    this (∑ l, β l) β rfl x₀
  intro m; induction m with
  | zero =>
    intro γ hγ z
    have hzero : γ = 0 := funext fun l ↦ Nat.eq_zero_of_le_zero
      (hγ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))
    subst hzero
    simp [iteratedCoordDerivFun_zero]
  | succ m ih =>
    intro γ hγ z
    obtain ⟨l₀, hl₀⟩ : ∃ l, γ l ≠ 0 := by
      by_contra! hall; rw [Finset.sum_eq_zero fun l _ ↦ hall l] at hγ; omega
    let γ' : Fin n → ℕ := Function.update γ l₀ (γ l₀ - 1)
    have hγ_eq : γ = γ' + Pi.single l₀ 1 := funext fun l ↦ by
      by_cases hl : l = l₀
      · subst hl; simp only [γ', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
      · simp [γ', hl]
    have hsum' : ∑ l, γ' l = m := by
      have h1 : ∑ l, γ l = ∑ l, γ' l + ∑ l, (Pi.single l₀ 1 : Fin n → ℕ) l := by
        conv_lhs => rw [hγ_eq]; exact Finset.sum_add_distrib
      have h2 : ∑ l, (Pi.single l₀ 1 : Fin n → ℕ) l = 1 := by simp [Pi.single_apply]
      omega
    have heq_erase : ∏ l ∈ Finset.univ.erase l₀,
          (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) ^
            ((γ' + Pi.single l₀ 1 : Fin n → ℕ) l) =
        ∏ l ∈ Finset.univ.erase l₀,
          (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ (γ' l) :=
      Finset.prod_congr rfl fun l hl ↦ by
        have hne : l ≠ l₀ := Finset.ne_of_mem_erase hl; simp [hne]
    have hprod : (∏ l : Fin n, (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ (γ l)) =
        MvPolynomial.X l₀.succ * ∏ l : Fin n, (MvPolynomial.X l.succ) ^ (γ' l) := by
      rw [hγ_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun l : Fin n ↦ (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) ^ (γ' l))
          (Finset.mem_univ l₀),
        Pi.add_apply, Pi.single_eq_same, pow_succ', heq_erase]
      ring
    have hh_slice : ContDiff ℝ ∞ (fun x' : H ↦ h.val (WithLp.toLp 2 (t₀, x'))) := by
      have haff : ContDiff ℝ ∞ (fun x' : H ↦ WithLp.toLp 2 (t₀, x')) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
          (contDiff_const.prodMk contDiff_id)
      exact (mem_smoothSub_iff.mp h.property).comp haff
    rw [hprod, RingHom.map_mul, map_mul S.val, mul_apply_eq_comp, hX l₀, hγ_eq,
      iteratedCoordDerivFun_add_single γ' l₀ hh_slice]
    dsimp only [lineDeriv]
    congr 1
    ext r
    have hp : WithLp.toLp 2 (t₀, z) + r • WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ H l₀) =
        WithLp.toLp 2 (t₀, z + r • stdOrthonormalBasis ℝ H l₀) := by
      apply withLp_prod_ext <;> simp
    rw [hp, ih γ' hsum' (z + r • stdOrthonormalBasis ℝ H l₀)]

/-- **Cancelling normal-tangential adjugate differential identity.**
On `E₀ = WithLp 2 (ℝ × H)` with `m = dim_ℝ V ≥ 1`, if `A₀ : E₀ →L[ℝ] (V →L[ℝ] W)` is `ℝ`-elliptic
and `adjointSymbol A₀ (1, 0) w = 0`, then `∂_t^{2m} ⟪A₀(D)u, w⟫` is a linear combination of mixed
normal-tangential derivatives `∂_{x'}^β ∂_t^k (R_{k, β} (A₀(D)u))` with `0 ≤ k < 2m` and
`|β| = 2m - k ≥ 1`. -/
theorem exists_cancelling_normal_tangential_pde {H V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hV : 1 ≤ Module.finrank ℝ V)
    {A₀ : WithLp 2 (ℝ × H) →L[ℝ] (V →L[ℝ] W)} (hA₀ : IsEllipticSymbol A₀)
    {w : W} (hw : adjointSymbol A₀ (WithLp.toLp 2 (1, 0)) w = 0) :
    ∃ R : Fin (2 * Module.finrank ℝ V) → (Fin (Module.finrank ℝ H) → ℕ) → (W →L[ℝ] ℝ),
      ∀ (u : WithLp 2 (ℝ × H) → V), ContDiff ℝ ∞ u →
        ∀ (t₀ : ℝ) (x₀ : H),
          iteratedDeriv (2 * Module.finrank ℝ V)
              (fun t ↦ ⟪firstOrderApply A₀ u (WithLp.toLp 2 (t, x₀)), w⟫_ℝ) t₀ =
            ∑ k : Fin (2 * Module.finrank ℝ V),
              ∑ β ∈ multiIndicesEq (Module.finrank ℝ H) (2 * Module.finrank ℝ V - k.val),
                iteratedCoordDerivFun β
                  (fun x' ↦ iteratedDeriv k.val
                    (fun t ↦ R k β (firstOrderApply A₀ u (WithLp.toLp 2 (t, x')))) t₀) x₀ := by
  classical
  let n := Module.finrank ℝ H
  let m := Module.finrank ℝ V
  let p := Module.finrank ℝ W
  let E₀ := WithLp 2 (ℝ × H)
  let bE := modelBasis (H := H)
  let bV := stdOrthonormalBasis ℝ V
  let bW := stdOrthonormalBasis ℝ W
  let M_e (r : Fin p) (j : Fin m) : MvPolynomial (Fin (n + 1)) ℝ :=
    ∑ i : Fin (n + 1),
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℝ) *
        MvPolynomial.C ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ
  let M_mv : Matrix (Fin p) (Fin m) (MvPolynomial (Fin (n + 1)) ℝ) := Matrix.of M_e
  have hM_hom (r : Fin p) (j : Fin m) : (M_e r j).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_C _ _)
  let N_mv : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n + 1)) ℝ) := M_mvᵀ * M_mv
  have hN_hom (j₁ j₂ : Fin m) : (N_mv j₁ j₂).IsHomogeneous 2 := by
    simp only [N_mv, M_mv, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun r _ ↦
      (hM_hom r j₁).mul (hM_hom r j₂)
  let P_mv : MvPolynomial (Fin (n + 1)) ℝ := N_mv.det
  have hP_hom : P_mv.IsHomogeneous (2 * m) := by
    simpa [Nat.mul_comm] using isHomogeneous_det_deg hN_hom
  let Q_mv : Matrix (Fin m) (Fin p) (MvPolynomial (Fin (n + 1)) ℝ) := N_mv.adjugate * M_mvᵀ
  let Q_e (j : Fin m) (s : Fin p) : MvPolynomial (Fin (n + 1)) ℝ := Q_mv j s
  have hQ_hom (j : Fin m) (s : Fin p) : (Q_e j s).IsHomogeneous (2 * m - 1) := by
    simp only [Q_e, Q_mv, M_mv, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j' _ ↦ ?_
    have hadj := isHomogeneous_adjugate_deg hN_hom j j'
    have hdeg : (m - 1) * 2 + 1 = 2 * m - 1 := by omega
    rw [← hdeg]
    exact hadj.mul (hM_hom s j')
  have hQM : Q_mv * M_mv = P_mv • (1 : Matrix (Fin m) (Fin m) _) := by
    dsimp only [Q_mv, N_mv, P_mv]
    rw [Matrix.mul_assoc, Matrix.adjugate_mul]
  let T_mv : Fin p → MvPolynomial (Fin (n + 1)) ℝ := fun s ↦
    ∑ l : Fin n, ∑ j : Fin m,
      (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) *
        MvPolynomial.C ⟪adjointSymbol A₀ (bE l.succ) w, bV j⟫_ℝ * Q_e j s
  have hT_hom (s : Fin p) : (T_mv s).IsHomogeneous (2 * m) := by
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ ↦
      MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
    have h1 : ((MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) *
        MvPolynomial.C ⟪adjointSymbol A₀ (bE l.succ) w, bV j⟫_ℝ).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_X ℝ l.succ).mul (MvPolynomial.isHomogeneous_C _ _)
    have hdeg : 1 + (2 * m - 1) = 2 * m := by omega
    rw [← hdeg]
    exact h1.mul (hQ_hom j s)
  have hT_top (s : Fin p) :
      (T_mv s).coeff (Finsupp.equivFunOnFinite.symm (Pi.single 0 (2 * m))) = 0 := by
    rw [← eval_single_zero_eq_coeff (hT_hom s)]
    simp [T_mv]
  set c₀ : ℝ := P_mv.coeff (Finsupp.equivFunOnFinite.symm (Pi.single 0 (2 * m)))
  have hc₀_ne : c₀ ≠ 0 := by
    rw [show c₀ = MvPolynomial.eval (Pi.single 0 (1 : ℝ)) P_mv from
      (eval_single_zero_eq_coeff hP_hom).symm]
    intro hdet0
    let ev0 := MvPolynomial.eval (Pi.single (0 : Fin (n + 1)) (1 : ℝ))
    have hdet_mat : (N_mv.map ev0).det = 0 := by
      simpa [P_mv, RingHom.map_det] using hdet0
    obtain ⟨x, hx_ne, hNx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_mat
    have hsum_sq : ∑ r' : Fin p, ((M_mv.map ev0 *ᵥ x) r') ^ 2 = 0 := by
      have h1 : ∑ r' : Fin p, ((M_mv.map ev0 *ᵥ x) r') ^ 2 =
          dotProduct x ((N_mv.map ev0) *ᵥ x) := by
        simp only [Matrix.mulVec, dotProduct, N_mv, Matrix.map_apply, Matrix.mul_apply,
          Matrix.transpose_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, sq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      rw [h1, hNx, dotProduct_zero]
    have hMx_zero (r : Fin p) : (M_mv.map ev0 *ᵥ x) r = 0 := by
      have hsq0 : ((M_mv.map ev0 *ᵥ x) r) ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans_eq
          hsum_sq) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    let v : V := ∑ j : Fin m, x j • bV j
    have hv_ne : v ≠ 0 := fun hv0 ↦ hx_ne <| funext fun j ↦ by
      have hin := congrArg (⟪bV j, ·⟫_ℝ) hv0
      simp only [v, inner_sum, real_inner_smul_right, inner_zero_right] at hin
      rw [Finset.sum_eq_single j (fun j' _ hne ↦ by rw [bV.inner_eq_zero hne.symm, mul_zero])
        (by simp), bV.inner_eq_one, mul_one] at hin
      exact hin
    have hAv0 : A₀ (bE 0) v = 0 := by
      refine ext_inner_left ℝ fun y ↦ ?_
      rw [← bW.sum_repr' (A₀ (bE 0) v)]
      have hcoord (r : Fin p) : ⟪bW r, A₀ (bE 0) v⟫_ℝ = 0 := by
        have hM0_entry (j : Fin m) : (M_mv.map ev0) r j = ⟪bW r, A₀ (bE 0) (bV j)⟫_ℝ := by
          dsimp only [M_mv, M_e, ev0]
          simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
            MvPolynomial.eval_X, MvPolynomial.eval_C]
          rw [Finset.sum_eq_single 0
            (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_mul]) (by simp)]
          simp
        have h1 := hMx_zero r
        simp only [Matrix.mulVec, dotProduct, hM0_entry] at h1
        simpa [v, inner_sum, real_inner_smul_right, mul_comm] using h1
      simp [hcoord]
    have hbE0_ne : bE 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q ↦ (WithLp.ofLp q).1) (modelBasis_zero (H := H) ▸ h0)
      simp at h1
    exact hv_ne ((injective_iff_map_eq_zero (A₀ (bE 0))).mp
      ((isEllipticSymbol_iff A₀).mp hA₀ (bE 0) hbE0_ne) v hAv0)
  let R : Fin (2 * m) → (Fin n → ℕ) → (W →L[ℝ] ℝ) := fun k β ↦
    let α : Fin (n + 1) → ℕ := Fin.cons k.val β
    c₀⁻¹ • ((∑ s : Fin p,
        ((T_mv s).coeff (Finsupp.equivFunOnFinite.symm α)) • innerSL ℝ (bW s)) -
      (P_mv.coeff (Finsupp.equivFunOnFinite.symm α)) • innerSL ℝ w)
  refine ⟨R, fun u hu t₀ x₀ ↦ ?_⟩
  let D : Fin (n + 1) → Module.End ℝ (smoothSub E₀) := fun i ↦
    { toFun := fun f ↦ ⟨fun y ↦ lineDeriv ℝ f.val y (bE i),
        mem_smoothSub_iff.mpr (contDiff_lineDeriv_smooth (mem_smoothSub_iff.mp f.property) (bE i))⟩
      map_add' := fun f g ↦ Subtype.ext <| funext fun y ↦ by
        have hf' : ContDiff ℝ ∞ f.val := mem_smoothSub_iff.mp f.property
        have hg' : ContDiff ℝ ∞ g.val := mem_smoothSub_iff.mp g.property
        change lineDeriv ℝ (fun z ↦ f.val z + g.val z) y (bE i) =
          lineDeriv ℝ f.val y (bE i) + lineDeriv ℝ g.val y (bE i)
        rw [((hf'.add hg').differentiable (by simp) y).lineDeriv_eq_fderiv,
          fderiv_fun_add (hf'.differentiable (by simp) y) (hg'.differentiable (by simp) y),
          add_apply, (hf'.differentiable (by simp) y).lineDeriv_eq_fderiv,
          (hg'.differentiable (by simp) y).lineDeriv_eq_fderiv]
      map_smul' := fun c f ↦ Subtype.ext <| funext fun y ↦ by
        have hf' : ContDiff ℝ ∞ f.val := mem_smoothSub_iff.mp f.property
        change lineDeriv ℝ (fun z ↦ c • f.val z) y (bE i) = c • lineDeriv ℝ f.val y (bE i)
        rw [((hf'.const_smul c).differentiable (by simp) y).lineDeriv_eq_fderiv,
          fderiv_fun_const_smul (hf'.differentiable (by simp) y), smul_apply,
          (hf'.differentiable (by simp) y).lineDeriv_eq_fderiv] }
  have hcomm : (Set.range D).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; ext f y
    exact lineDeriv_comm_smooth (mem_smoothSub_iff.mp f.property) (bE i) (bE j) y
  let S := Algebra.adjoin ℝ (Set.range D)
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ hcomm
  let _ : CommRing S := { mul_comm := mul_comm }
  let evS : MvPolynomial (Fin (n + 1)) ℝ →+* S :=
    (MvPolynomial.aeval (R := ℝ) (S₁ := S)
      fun i ↦ ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).toRingHom
  let f : E₀ → W := firstOrderApply A₀ u
  have hf_cd : ContDiff ℝ ∞ f := contDiff_firstOrderApply A₀ hu
  let u_vec : Fin m → smoothSub E₀ := fun j ↦
    ⟨fun y ↦ ⟪bV j, u y⟫_ℝ, mem_smoothSub_iff.mpr ((innerSL ℝ (bV j)).contDiff.comp hu)⟩
  let f_vec : Fin p → smoothSub E₀ := fun r ↦
    ⟨fun y ↦ ⟪bW r, f y⟫_ℝ, mem_smoothSub_iff.mpr ((innerSL ℝ (bW r)).contDiff.comp hf_cd)⟩
  let fw_sub : smoothSub E₀ :=
    ⟨fun y ↦ ⟪f y, w⟫_ℝ, mem_smoothSub_iff.mpr ((innerSLFlip ℝ w).contDiff.comp hf_cd)⟩
  have hM_act (r : Fin p) : ∑ j : Fin m, S.val (evS (M_e r j)) (u_vec j) = f_vec r := by
    apply Subtype.ext; funext y
    have hterm (j : Fin m) : (S.val (evS (M_e r j)) (u_vec j)).val y =
        ∑ i : Fin (n + 1), ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ * ⟪bV j, fderiv ℝ u y (bE i)⟫_ℝ := by
      have hM : evS (M_e r j) = ∑ i : Fin (n + 1),
          ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ *
            algebraMap ℝ S ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ := by
        dsimp only [evS, M_e]
        simp only [map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rw [hM, map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul S.val, mul_apply_eq_comp]
      change lineDeriv ℝ (fun z ↦ ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ • ⟪bV j, u z⟫_ℝ) y (bE i) = _
      have hfd : HasFDerivAt (fun z ↦ ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ • ⟪bV j, u z⟫_ℝ)
          (⟪bW r, A₀ (bE i) (bV j)⟫_ℝ • ((innerSL ℝ (bV j)).comp (fderiv ℝ u y))) y :=
        ((innerSL ℝ (bV j)).hasFDerivAt.comp y
          (hu.differentiable (by simp) y).hasFDerivAt).const_smul ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ
      rw [(hfd.hasLineDerivAt (bE i)).lineDeriv]; simp [smul_eq_mul]
    rw [Submodule.coe_sum, Finset.sum_apply]; simp_rw [hterm]; rw [Finset.sum_comm]
    change ∑ i : Fin (n + 1), ∑ j : Fin m,
        ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ * ⟪bV j, fderiv ℝ u y (bE i)⟫_ℝ = ⟪bW r, f y⟫_ℝ
    dsimp only [f]
    rw [firstOrderApply_eq_sum bE, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← bV.sum_repr' (fderiv ℝ u y (bE i))]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hQ_act (j : Fin m) :
      ∑ s : Fin p, S.val (evS (Q_e j s)) (f_vec s) = S.val (evS P_mv) (u_vec j) := by
    simp_rw [← hM_act]
    have hstep (s : Fin p) :
        S.val (evS (Q_e j s)) (∑ j' : Fin m, S.val (evS (M_e s j')) (u_vec j')) =
          ∑ j' : Fin m, S.val (evS (Q_e j s * M_e s j')) (u_vec j') := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by
        rw [← mul_apply_eq_comp, ← map_mul S.val, map_mul evS]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hcol (j' : Fin m) :
        ∑ s : Fin p, S.val (evS (Q_e j s * M_e s j')) (u_vec j') =
          S.val (evS ((Q_mv * M_mv) j j')) (u_vec j') := by
      rw [← LinearMap.sum_apply, ← map_sum S.val, ← map_sum evS]
      rfl
    simp_rw [hcol, hQM]
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [Matrix.smul_apply, hne.symm])
      (by simp)]
    simp
  have hPf_act (r : Fin p) :
      S.val (evS P_mv) (f_vec r) =
        ∑ j : Fin m, ∑ s : Fin p, S.val (evS (M_e r j * Q_e j s)) (f_vec s) := by
    rw [← hM_act r, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_apply_eq_comp, ← map_mul S.val, mul_comm (evS P_mv), map_mul S.val,
      mul_apply_eq_comp, ← hQ_act j, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← mul_apply_eq_comp, ← map_mul S.val, map_mul evS]
  have hw_poly (j : Fin m) :
      ∑ r : Fin p, MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j =
        ∑ l : Fin n, (MvPolynomial.X l.succ : MvPolynomial (Fin (n + 1)) ℝ) *
          MvPolynomial.C ⟪adjointSymbol A₀ (bE l.succ) w, bV j⟫_ℝ := by
    simp only [M_e, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_sum (i : Fin (n + 1)) :
        ∑ r : Fin p, MvPolynomial.C ⟪bW r, w⟫_ℝ *
            (MvPolynomial.X i * MvPolynomial.C ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ) =
          MvPolynomial.X i * MvPolynomial.C ⟪adjointSymbol A₀ (bE i) w, bV j⟫_ℝ := by
      have hreal : ∑ r : Fin p, ⟪bW r, w⟫_ℝ * ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ =
          ⟪adjointSymbol A₀ (bE i) w, bV j⟫_ℝ := by
        rw [inner_adjointSymbol_left]
        simpa [real_inner_comm] using bW.sum_inner_mul_inner w (A₀ (bE i) (bV j))
      calc ∑ r : Fin p, MvPolynomial.C ⟪bW r, w⟫_ℝ *
              (MvPolynomial.X i * MvPolynomial.C ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ)
          = MvPolynomial.X i * ∑ r : Fin p,
              MvPolynomial.C (⟪bW r, w⟫_ℝ * ⟪bW r, A₀ (bE i) (bV j)⟫_ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_left_comm (MvPolynomial.C ⟪bW r, w⟫_ℝ) (MvPolynomial.X i),
              ← MvPolynomial.C_mul]
        _ = MvPolynomial.X i * MvPolynomial.C ⟪adjointSymbol A₀ (bE i) w, bV j⟫_ℝ := by
            rw [← map_sum MvPolynomial.C, hreal]
    simp_rw [hinner_sum]
    rw [Fin.sum_univ_succ]
    have h0 : adjointSymbol A₀ (bE 0) w = 0 := by rwa [modelBasis_zero]
    simp [h0]
  have hfw_eq : fw_sub = ∑ r : Fin p, ⟪bW r, w⟫_ℝ • f_vec r := by
    apply Subtype.ext; funext y
    rw [Submodule.coe_sum, Finset.sum_apply]
    simpa [fw_sub, f_vec, smul_eq_mul, mul_comm, real_inner_comm] using
      (bW.sum_inner_mul_inner (f y) w).symm
  have hPT_act : S.val (evS P_mv) fw_sub = ∑ s : Fin p, S.val (evS (T_mv s)) (f_vec s) := by
    rw [hfw_eq, map_sum]
    simp_rw [LinearMap.map_smul, hPf_act, Finset.smul_sum]
    have hsmul (r : Fin p) (j : Fin m) (s : Fin p) :
        ⟪bW r, w⟫_ℝ • S.val (evS (M_e r j * Q_e j s)) (f_vec s) =
          S.val (evS (MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j * Q_e j s)) (f_vec s) := by
      have hC : S.val (evS (MvPolynomial.C ⟪bW r, w⟫_ℝ)) =
          algebraMap ℝ (Module.End ℝ (smoothSub E₀)) ⟪bW r, w⟫_ℝ := by
        dsimp only [evS]; simp
      conv_rhs =>
        rw [mul_assoc, map_mul evS, map_mul S.val, mul_apply_eq_comp, hC,
          Module.algebraMap_end_apply]
    simp_rw [hsmul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hpoly_s :
        ∑ j : Fin m, ∑ r : Fin p, MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j * Q_e j s = T_mv s := by
      simp_rw [← Finset.sum_mul, hw_poly, Finset.sum_mul]
      exact Finset.sum_comm
    have hend_eq :
        ∑ j : Fin m, ∑ r : Fin p, S.val (evS (MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j * Q_e j s)) =
          S.val (evS (T_mv s)) := by
      rw [← hpoly_s, map_sum evS, map_sum S.val]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sum evS, map_sum S.val]
    calc ∑ j : Fin m, ∑ r : Fin p,
            S.val (evS (MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j * Q_e j s)) (f_vec s)
        = (∑ j : Fin m, ∑ r : Fin p,
            S.val (evS (MvPolynomial.C ⟪bW r, w⟫_ℝ * M_e r j * Q_e j s))) (f_vec s) := by
          simp only [LinearMap.sum_apply]
      _ = S.val (evS (T_mv s)) (f_vec s) := by rw [hend_eq]
  have hmon_eval (α : Fin (n + 1) → ℕ) (g : smoothSub E₀) :
      (S.val (evS (∏ i : Fin (n + 1), (MvPolynomial.X i) ^ (α i))) g).val
        (WithLp.toLp 2 (t₀, x₀)) =
      iteratedCoordDerivFun (fun l : Fin n ↦ α l.succ)
        (fun x' ↦ iteratedDeriv (α 0) (fun t ↦ g.val (WithLp.toLp 2 (t, x'))) t₀) x₀ := by
    rw [Fin.prod_univ_succ, mul_comm, map_mul evS, map_mul S.val, mul_apply_eq_comp]
    have hX_succ (l : Fin n) (h : smoothSub E₀) :
        (S.val (evS (MvPolynomial.X l.succ)) h).val =
          fun q ↦ lineDeriv ℝ h.val q (WithLp.toLp 2 (0, stdOrthonormalBasis ℝ H l)) := by
      have h1 : S.val (evS (MvPolynomial.X l.succ)) = D l.succ := by
        dsimp only [evS]; simp
      rw [h1]; ext q; change lineDeriv ℝ h.val q (bE l.succ) = _
      rw [modelBasis_succ]
    rw [prod_tangential_act_eq_iteratedCoordDerivFun S evS hX_succ (fun l ↦ α l.succ) _ t₀ x₀]
    congr 1; funext x'
    have hX0 : S.val (evS ((MvPolynomial.X 0) ^ (α 0))) = D 0 ^ (α 0) := by
      rw [map_pow evS, map_pow S.val]
      congr 1; dsimp only [evS]; simp
    rw [hX0]
    exact iterate_normal_lineDeriv_eq_iteratedDeriv (D 0)
      (fun h ↦ by ext q; change lineDeriv ℝ h.val q (bE 0) = _; rw [modelBasis_zero])
      (α 0) g t₀ x'
  have hpoly_eval (q : MvPolynomial (Fin (n + 1)) ℝ) (hq : q.IsHomogeneous (2 * m))
      (g : smoothSub E₀) :
      (S.val (evS q) g).val (WithLp.toLp 2 (t₀, x₀)) =
        q.coeff (Finsupp.equivFunOnFinite.symm (Pi.single 0 (2 * m))) *
            iteratedDeriv (2 * m) (fun t ↦ g.val (WithLp.toLp 2 (t, x₀))) t₀ +
          ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
            q.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
              iteratedCoordDerivFun β
                (fun x' ↦ iteratedDeriv k.val (fun t ↦ g.val (WithLp.toLp 2 (t, x'))) t₀) x₀ := by
    conv_lhs => rw [isHomogeneous_eq_sum_multiIndices hq]
    simp only [map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    have hterm (α : Fin (n + 1) → ℕ) :
        (S.val (evS (MvPolynomial.C (q.coeff (Finsupp.equivFunOnFinite.symm α)) *
            ∏ i : Fin (n + 1), (MvPolynomial.X i) ^ (α i))) g).val (WithLp.toLp 2 (t₀, x₀)) =
          q.coeff (Finsupp.equivFunOnFinite.symm α) *
            iteratedCoordDerivFun (fun l : Fin n ↦ α l.succ)
              (fun x' ↦ iteratedDeriv (α 0) (fun t ↦ g.val (WithLp.toLp 2 (t, x'))) t₀) x₀ := by
      rw [map_mul evS, map_mul S.val, mul_apply_eq_comp]
      have hC : S.val (evS (MvPolynomial.C (q.coeff (Finsupp.equivFunOnFinite.symm α)))) =
          algebraMap ℝ (Module.End ℝ (smoothSub E₀))
            (q.coeff (Finsupp.equivFunOnFinite.symm α)) := by dsimp only [evS]; simp
      rw [hC, Module.algebraMap_end_apply]
      exact congrArg (_ * ·) (hmon_eval α g)
    simp_rw [hterm]
    set α₀ : Fin (n + 1) → ℕ := Pi.single 0 (2 * m)
    have hα₀_mem : α₀ ∈ multiIndicesEq (n + 1) (2 * m) := by
      rw [mem_multiIndicesEq]; simp [α₀, Pi.single_apply]
    rw [← Finset.add_sum_erase _ _ hα₀_mem]
    congr 1
    · have htail0 : (fun l : Fin n ↦ α₀ l.succ) = 0 := funext fun l ↦ by simp [α₀]
      rw [htail0, iteratedCoordDerivFun_zero]
      simp [α₀]
    · rw [← Finset.sum_sigma Finset.univ
        (fun k : Fin (2 * m) ↦ multiIndicesEq n (2 * m - k.val))
        (fun p ↦ q.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons p.1.val p.2)) *
          iteratedCoordDerivFun p.2
            (fun x' ↦ iteratedDeriv p.1.val (fun t ↦ g.val (WithLp.toLp 2 (t, x'))) t₀) x₀)]
      refine Finset.sum_bij (fun α hα ↦
          ⟨⟨α 0, by
            have hsum : ∑ i, α i = 2 * m := mem_multiIndicesEq.mp (Finset.mem_of_mem_erase hα)
            have hne : α ≠ α₀ := Finset.ne_of_mem_erase hα
            have hle : α 0 ≤ 2 * m := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ 0)
            refine lt_of_le_of_ne hle fun heq ↦ hne ?_
            have hrest : ∑ l : Fin n, α l.succ = 0 := by
              rw [Fin.sum_univ_succ, heq] at hsum; omega
            ext i; refine Fin.cases ?_ (fun l ↦ ?_) i
            · simp [α₀, heq]
            · simp [α₀, Nat.eq_zero_of_le_zero
                (hrest ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]⟩,
            fun l ↦ α l.succ⟩)
        (fun α hα ↦ ?_) (fun α₁ _ α₂ _ h ↦ ?_) (fun ⟨k, β⟩ hmem ↦ ?_) (fun α _ ↦ ?_)
      · rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, mem_multiIndicesEq.mpr ?_⟩
        dsimp only
        have hsum : ∑ i, α i = 2 * m := mem_multiIndicesEq.mp (Finset.mem_of_mem_erase hα)
        rw [Fin.sum_univ_succ] at hsum; omega
      · have hk : α₁ 0 = α₂ 0 := congrArg (fun x : Σ _ : Fin (2 * m), (Fin n → ℕ) ↦ x.1.val) h
        have hβ : (fun l : Fin n ↦ α₁ l.succ) = (fun l : Fin n ↦ α₂ l.succ) :=
          congrArg Sigma.snd h
        ext i; refine Fin.cases hk (fun l ↦ congrFun hβ l) i
      · rw [Finset.mem_sigma] at hmem
        have hβ : ∑ l : Fin n, β l = 2 * m - k.val := mem_multiIndicesEq.mp hmem.2
        refine ⟨Fin.cons k.val β, Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, mem_multiIndicesEq.mpr ?_⟩, ?_⟩
        · have hk0 : k.val = 2 * m := by simpa [α₀] using congrFun h0 0
          exact absurd hk0 k.isLt.ne
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          have := k.isLt; omega
        · ext <;> simp
      · have hcons : Fin.cons (α 0) (fun l : Fin n ↦ α l.succ) = α := by
          ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        simp [hcons]
  have hval := congrArg (fun h : smoothSub E₀ ↦ h.val (WithLp.toLp 2 (t₀, x₀))) hPT_act
  rw [hpoly_eval P_mv hP_hom fw_sub, Submodule.coe_sum, Finset.sum_apply] at hval
  have hRHS_sum : ∑ s : Fin p, (S.val (evS (T_mv s)) (f_vec s)).val (WithLp.toLp 2 (t₀, x₀)) =
      ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
        ∑ s : Fin p, (T_mv s).coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
          iteratedCoordDerivFun β
            (fun x' ↦ iteratedDeriv k.val (fun t ↦ ⟪bW s, f (WithLp.toLp 2 (t, x'))⟫_ℝ) t₀) x₀ := by
    have hs (s : Fin p) : (S.val (evS (T_mv s)) (f_vec s)).val (WithLp.toLp 2 (t₀, x₀)) =
        ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
          (T_mv s).coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
            iteratedCoordDerivFun β
              (fun x' ↦ iteratedDeriv k.val
                (fun t ↦ ⟪bW s, f (WithLp.toLp 2 (t, x'))⟫_ℝ) t₀) x₀ := by
      rw [hpoly_eval (T_mv s) (hT_hom s) (f_vec s), hT_top s, zero_mul, zero_add]
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  rw [hRHS_sum] at hval
  have hlin_term (k : Fin (2 * m)) (β : Fin n → ℕ) :
      iteratedCoordDerivFun β
          (fun x' ↦ iteratedDeriv k.val (fun t ↦ R k β (f (WithLp.toLp 2 (t, x')))) t₀) x₀ =
        c₀⁻¹ * ((∑ s : Fin p, (T_mv s).coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
            iteratedCoordDerivFun β
              (fun x' ↦ iteratedDeriv k.val
                (fun t ↦ ⟪bW s, f (WithLp.toLp 2 (t, x'))⟫_ℝ) t₀) x₀) -
          P_mv.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
            iteratedCoordDerivFun β
              (fun x' ↦ iteratedDeriv k.val (fun t ↦ ⟪f (WithLp.toLp 2 (t, x')), w⟫_ℝ) t₀) x₀) := by
    let L_op : W →L[ℝ] ℝ := R k β
    have h1 (x' : H) : iteratedDeriv k.val (fun t ↦ L_op (f (WithLp.toLp 2 (t, x')))) t₀ =
        L_op (iteratedDeriv k.val (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) := by
      have hpath : ContDiff ℝ ∞ (fun t : ℝ ↦ f (WithLp.toLp 2 (t, x'))) :=
        hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
      exact clm_iteratedDeriv_comp L_op hpath k.val t₀
    have hslice_cd : ContDiff ℝ ∞
        (fun x' : H ↦ iteratedDeriv k.val (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) :=
      contDiff_iteratedDeriv_normal_slice hf_cd k.val t₀
    rw [show (fun x' : H ↦ iteratedDeriv k.val (fun t ↦ R k β (f (WithLp.toLp 2 (t, x')))) t₀) =
        fun x' : H ↦ L_op (iteratedDeriv k.val (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) from
      funext h1]
    rw [congrFun (iteratedCoordDerivFun_comp_clm L_op β hslice_cd) x₀]
    dsimp only [L_op, R]
    simp only [smul_apply, sub_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
    refine congrArg (c₀⁻¹ * ·) (congrArg₂ Sub.sub ?_ (congrArg (_ * ·) ?_))
    · refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ * ·) ?_
      have h2 := (congrFun (iteratedCoordDerivFun_comp_clm (innerSL ℝ (bW s)) β hslice_cd) x₀).symm
      refine h2.trans (congrFun (congrArg (iteratedCoordDerivFun β) (funext fun x' ↦ ?_)) x₀)
      have hpath : ContDiff ℝ ∞ (fun t : ℝ ↦ f (WithLp.toLp 2 (t, x'))) :=
        hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
      exact (clm_iteratedDeriv_comp (innerSL ℝ (bW s)) hpath k.val t₀).symm
    · have h2 := (congrFun (iteratedCoordDerivFun_comp_clm (innerSLFlip ℝ w) β hslice_cd) x₀).symm
      have hw_symm : ⟪w, iteratedCoordDerivFun β
          (fun x' ↦ iteratedDeriv k.val (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) x₀⟫_ℝ =
          (innerSLFlip ℝ w) (iteratedCoordDerivFun β
            (fun x' ↦ iteratedDeriv k.val (fun t ↦ f (WithLp.toLp 2 (t, x'))) t₀) x₀) :=
        real_inner_comm _ _
      rw [hw_symm]
      refine h2.trans (congrFun (congrArg (iteratedCoordDerivFun β) (funext fun x' ↦ ?_)) x₀)
      have hpath : ContDiff ℝ ∞ (fun t : ℝ ↦ f (WithLp.toLp 2 (t, x'))) :=
        hf_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
      exact (clm_iteratedDeriv_comp (innerSLFlip ℝ w) hpath k.val t₀).symm
  change iteratedDeriv (2 * m) (fun t ↦ ⟪f (WithLp.toLp 2 (t, x₀)), w⟫_ℝ) t₀ =
    ∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
      iteratedCoordDerivFun β
        (fun x' ↦ iteratedDeriv k.val (fun t ↦ R k β (f (WithLp.toLp 2 (t, x')))) t₀) x₀
  simp_rw [hlin_term]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsub_eq : (∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
        ∑ s : Fin p, (T_mv s).coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
          iteratedCoordDerivFun β
            (fun x' ↦ iteratedDeriv k.val (fun t ↦ ⟪bW s, f (WithLp.toLp 2 (t, x'))⟫_ℝ) t₀) x₀) -
      (∑ k : Fin (2 * m), ∑ β ∈ multiIndicesEq n (2 * m - k.val),
        P_mv.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k.val β)) *
          iteratedCoordDerivFun β
            (fun x' ↦ iteratedDeriv k.val (fun t ↦ ⟪f (WithLp.toLp 2 (t, x')), w⟫_ℝ) t₀) x₀) =
      c₀ * iteratedDeriv (2 * m) (fun t ↦ ⟪f (WithLp.toLp 2 (t, x₀)), w⟫_ℝ) t₀ := by
    change _ - _ = c₀ * iteratedDeriv (2 * m) (fun t ↦ fw_sub.val (WithLp.toLp 2 (t, x₀))) t₀
    linarith [hval]
  rw [hsub_eq, inv_mul_cancel_left₀ hc₀_ne]

end NormalAdjugatePDE

end PaperLib.OperatorBV
