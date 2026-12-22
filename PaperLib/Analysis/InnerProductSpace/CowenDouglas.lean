/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.CanonicalInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The Cowen–Douglas Class $B_n(\Omega)$ and Unilateral Shift Witnesses

Definition and foundational theory of the Cowen–Douglas class `IsCowenDouglas n Ω T` of bounded
operators on complex inner product spaces, similarity and unitary invariance, adjoint structure on
open disks around `0`, and unilateral shift witnesses (`forwardShift`, `backwardShift`) on
`ℓ²(ℕ, ℂ)`.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsCowenDouglas`,
  `PaperLib.ContinuousLinearMap.isCowenDouglas_iff`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.subset_spectrum`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.range_sub_smul_eq_top`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.surjective_sub_smul`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.topologicalClosure_iSup_ker_eq_top`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.rank_ker_eq`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.finiteDimensional_ker`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.finrank_ker_eq`,
  `PaperLib.ContinuousLinearMap.isCowenDouglas_conj_iff`,
  `PaperLib.ContinuousLinearMap.isCowenDouglas_unitary_conj_iff`: the Cowen–Douglas class
  $B_n(\Omega)$, accessors, similarity and unitary invariance.
* `PaperLib.ContinuousLinearMap.IsCowenDouglas.range_adjoint_eq_top_of_zero_mem`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.rank_ker_adjoint_eq_one_of_zero_mem`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.exists_unit_span_ker_adjoint_of_zero_mem`,
  `PaperLib.ContinuousLinearMap.IsCowenDouglas.adjoint_ball_structure`: adjoint kernel,
  closed-range, and canonical left-inverse structure when `A† ∈ B_1(O_δ)`.
* `PaperLib.ContinuousLinearMap.forwardShift`,
  `PaperLib.ContinuousLinearMap.backwardShift`,
  `PaperLib.ContinuousLinearMap.forwardShift_apply_zero`,
  `PaperLib.ContinuousLinearMap.forwardShift_apply_succ`,
  `PaperLib.ContinuousLinearMap.backwardShift_apply`,
  `PaperLib.ContinuousLinearMap.norm_forwardShift_apply`,
  `PaperLib.ContinuousLinearMap.opNorm_forwardShift_le`,
  `PaperLib.ContinuousLinearMap.adjoint_forwardShift`,
  `PaperLib.ContinuousLinearMap.adjoint_backwardShift`,
  `PaperLib.ContinuousLinearMap.backwardShift_comp_forwardShift`,
  `PaperLib.ContinuousLinearMap.isCowenDouglas_backwardShift`,
  `PaperLib.ContinuousLinearMap.not_isCowenDouglas_zero_finTwo`: unilateral shifts on
  `ℓ²(ℕ, ℂ)` and positive/negative witnesses for `B_1(O_1)`.

## References

* Kui Ji, Zhenyue Wang, *Riccati Equations and the Third Problem of Halmos*, arXiv:2610.39605
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Cowen–Douglas class `B_n(Ω)` -/

section

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- A bounded operator `T` on a complex inner product space belongs to `B_n(Ω)` if
`Ω ⊆ spectrum ℂ T`, `T - z • 1` is surjective for all `z ∈ Ω`,
`⨆ z ∈ Ω, ker (T - z • 1)` is dense in `H`, and
`Module.rank ℂ (ker (T - z • 1)) = n` for all `z ∈ Ω`.

Note: topological and rank-positivity hypotheses (`IsOpen Ω`, `IsConnected Ω`, `0 < n`) are
intentionally unbundled from this predicate so that algebraic/spectral properties (such as the
empty-rank guard for `n = 0` on nonempty `Ω` and unitary/similarity invariance) apply uniformly,
while holomorphic bundle and curvature theorems assume `IsOpen Ω` and `IsConnected Ω`
explicitly. -/
def IsCowenDouglas (n : ℕ) (Ω : Set ℂ) (T : H →L[ℂ] H) : Prop :=
  Ω ⊆ spectrum ℂ T ∧
  (∀ z ∈ Ω, LinearMap.range ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊤) ∧
  (⨆ z ∈ Ω,
    LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ ∧
  (∀ z ∈ Ω,
    Module.rank ℂ
      (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = (n : Cardinal))

/-- Equational characterization of `IsCowenDouglas`. -/
@[grind =]
theorem isCowenDouglas_iff {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H} :
    IsCowenDouglas n Ω T ↔
      Ω ⊆ spectrum ℂ T ∧
      (∀ z ∈ Ω, LinearMap.range ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊤) ∧
      (⨆ z ∈ Ω, LinearMap.ker
        ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ ∧
      (∀ z ∈ Ω,
        Module.rank ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) =
          (n : Cardinal)) := Iff.rfl

/-- For `T ∈ B_n(Ω)`, `Ω` is contained in the spectrum of `T`. -/
theorem IsCowenDouglas.subset_spectrum {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) : Ω ⊆ spectrum ℂ T := hT.1

/-- For `T ∈ B_n(Ω)` and `z ∈ Ω`, `T - z • 1` has full linear range. -/
theorem IsCowenDouglas.range_sub_smul_eq_top {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) {z : ℂ} (hz : z ∈ Ω) :
    LinearMap.range ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊤ := hT.2.1 z hz

/-- For `T ∈ B_n(Ω)` and `z ∈ Ω`, `T - z • 1` is surjective. -/
theorem IsCowenDouglas.surjective_sub_smul {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) {z : ℂ} (hz : z ∈ Ω) :
    Function.Surjective (T - z • (1 : H →L[ℂ] H)) :=
  LinearMap.range_eq_top.mp (hT.range_sub_smul_eq_top hz)

/-- For `T ∈ B_n(Ω)`, the closed linear span of `ker (T - z • 1)` over `z ∈ Ω` equals `⊤`. -/
theorem IsCowenDouglas.topologicalClosure_iSup_ker_eq_top
    {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H} (hT : IsCowenDouglas n Ω T) :
    (⨆ z ∈ Ω,
      LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ :=
  hT.2.2.1

/-- For `T ∈ B_n(Ω)` and `z ∈ Ω`, `ker (T - z • 1)` has cardinal rank `n`. -/
theorem IsCowenDouglas.rank_ker_eq {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) {z : ℂ} (hz : z ∈ Ω) :
    Module.rank ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) =
      (n : Cardinal) :=
  hT.2.2.2 z hz

/-- For `T ∈ B_n(Ω)` and `z ∈ Ω`, `ker (T - z • 1)` is finite-dimensional. -/
theorem IsCowenDouglas.finiteDimensional_ker {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) {z : ℂ} (hz : z ∈ Ω) :
    FiniteDimensional ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) :=
  Module.rank_lt_aleph0_iff.mp ((hT.rank_ker_eq hz).trans_lt Cardinal.natCast_lt_aleph0)

/-- For `T ∈ B_n(Ω)` and `z ∈ Ω`, `Module.finrank ℂ (ker (T - z • 1)) = n`. -/
theorem IsCowenDouglas.finrank_ker_eq {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (hT : IsCowenDouglas n Ω T) {z : ℂ} (hz : z ∈ Ω) :
    Module.finrank ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = n := by
  rw [Module.finrank, hT.rank_ker_eq hz, Cardinal.toNat_natCast]

private lemma conj_sub_smul_one (U : H ≃L[ℂ] H') (T : H →L[ℂ] H) (z : ℂ) :
    (U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H) - z • (1 : H' →L[ℂ] H') =
      (U : H →L[ℂ] H') ∘L (T - z • (1 : H →L[ℂ] H)) ∘L (U.symm : H' →L[ℂ] H) := by
  ext y; simp

private lemma ker_conj_sub_smul_eq_map (U : H ≃L[ℂ] H') (T : H →L[ℂ] H) (z : ℂ) :
    LinearMap.ker ((((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) -
        z • (1 : H' →L[ℂ] H')) : H' →ₗ[ℂ] H') =
      (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).map
        U.toLinearEquiv.toLinearMap := by
  ext y; rw [LinearMap.mem_ker, Submodule.mem_map]
  change ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H) -
    z • (1 : H' →L[ℂ] H')) y = 0 ↔ _
  rw [conj_sub_smul_one]; change U ((T - z • (1 : H →L[ℂ] H)) (U.symm y)) = 0 ↔ _
  refine ⟨fun hy ↦
    ⟨U.symm y, U.injective (hy.trans (map_zero U).symm), U.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  change U ((T - z • (1 : H →L[ℂ] H)) (U.symm (U x))) = 0; rw [U.symm_apply_apply]
  change U (((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) x) = 0
  rw [LinearMap.mem_ker.mp hx, map_zero]

private lemma isCowenDouglas_conj_of_isCowenDouglas {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H}
    (U : H ≃L[ℂ] H') (hT : IsCowenDouglas n Ω T) :
    IsCowenDouglas n Ω ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) := by
  set S : H' →L[ℂ] H' := (U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz; rw [spectrum.mem_iff]; rintro ⟨v, hv⟩
    have hfactor : Algebra.algebraMap ℂ (H →L[ℂ] H) z - T =
        (U.symm : H' →L[ℂ] H) ∘L (Algebra.algebraMap ℂ (H' →L[ℂ] H') z - S) ∘L
          (U : H →L[ℂ] H') := by ext x; simp [S, Algebra.algebraMap_eq_smul_one]
    refine spectrum.mem_iff.mp (hT.subset_spectrum hz) ?_
    rw [hfactor, ← hv]
    refine isUnit_iff_exists.mpr
      ⟨(U.symm : H' →L[ℂ] H) ∘L (↑v⁻¹ : H' →L[ℂ] H') ∘L (U : H →L[ℂ] H'),
        ?_, ?_⟩
    · ext x; have hvx := DFunLike.congr_fun v.mul_inv (U x)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hvx; simp [mul_def, hvx]
    · ext x; have hvx := DFunLike.congr_fun v.inv_mul (U x)
      simp only [mul_apply_eq_comp, one_apply_eq_self] at hvx; simp [mul_def, hvx]
  · intro z hz; rw [LinearMap.range_eq_top]; intro y
    obtain ⟨x, hx⟩ := hT.surjective_sub_smul hz (U.symm y); refine ⟨U x, ?_⟩
    change (S - z • (1 : H' →L[ℂ] H')) (U x) = y; rw [conj_sub_smul_one]
    change U ((T - z • (1 : H →L[ℂ] H)) (U.symm (U x))) = y
    rw [U.symm_apply_apply, hx, U.apply_symm_apply]
  · let K : Submodule ℂ H :=
      ⨆ z ∈ Ω, LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)
    have hmap :
        (⨆ z ∈ Ω, LinearMap.ker ((S - z • (1 : H' →L[ℂ] H')) : H' →ₗ[ℂ] H')) =
        K.map U.toLinearEquiv.toLinearMap := by
      dsimp only [K, S]; simp_rw [Submodule.map_iSup, ker_conj_sub_smul_eq_map U T]
    rw [hmap]; ext y; simp only [Submodule.mem_top, iff_true]
    have hmem : U.symm y ∈ closure (K : Set H) := by
      change U.symm y ∈ (K.topologicalClosure : Set H)
      rw [hT.topologicalClosure_iSup_ker_eq_top]; trivial
    have hcl : (U.toHomeomorph : H → H') (U.symm y) ∈
        closure ((U.toHomeomorph : H → H') '' (K : Set H)) := by
      rw [← U.toHomeomorph.image_closure]; exact ⟨U.symm y, hmem, rfl⟩
    change y ∈ closure ((K.map U.toLinearEquiv.toLinearMap : Submodule ℂ H') : Set H')
    simpa [U.apply_symm_apply] using hcl
  · intro z hz; rw [ker_conj_sub_smul_eq_map U T z]
    have heq := (U.toLinearEquiv.submoduleMap
      (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H))).lift_rank_eq
    rw [hT.rank_ker_eq hz, Cardinal.lift_natCast] at heq
    exact Cardinal.lift_eq_natCast_iff.mp heq.symm

/-- The Cowen–Douglas class `B_n(Ω)` is invariant under similarity by a
`ContinuousLinearEquiv`. -/
theorem isCowenDouglas_conj_iff {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H} (U : H ≃L[ℂ] H') :
    IsCowenDouglas n Ω ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ↔
      IsCowenDouglas n Ω T := by
  refine ⟨fun h ↦ ?_, isCowenDouglas_conj_of_isCowenDouglas U⟩
  have h' := isCowenDouglas_conj_of_isCowenDouglas U.symm h
  have hEq : (U.symm : H' →L[ℂ] H) ∘L
      ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ∘L
      (U.symm.symm : H →L[ℂ] H') = T := by
    ext x; simp
  rwa [hEq] at h'

/-- The Cowen–Douglas class `B_n(Ω)` is invariant under unitary equivalence. -/
theorem isCowenDouglas_unitary_conj_iff
    {n : ℕ} {Ω : Set ℂ} {T : H →L[ℂ] H} (U : H ≃ₗᵢ[ℂ] H') :
    IsCowenDouglas n Ω ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ↔
      IsCowenDouglas n Ω T :=
  isCowenDouglas_conj_iff U.toContinuousLinearEquiv

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A† ∈ B_1(Ω)` and `0 ∈ Ω`, then `A†` is surjective (`range (A†) = ⊤`). -/
theorem IsCowenDouglas.range_adjoint_eq_top_of_zero_mem {Ω : Set ℂ} {A : H →L[ℂ] H}
    (hA : IsCowenDouglas 1 Ω (A†)) (h0 : (0 : ℂ) ∈ Ω) :
    LinearMap.range ((A†) : H →ₗ[ℂ] H) = ⊤ := by
  simpa only [zero_smul, sub_zero] using hA.range_sub_smul_eq_top h0

/-- If `A† ∈ B_1(Ω)` and `0 ∈ Ω`, then `ker (A†)` has cardinal rank `1`. -/
theorem IsCowenDouglas.rank_ker_adjoint_eq_one_of_zero_mem {Ω : Set ℂ} {A : H →L[ℂ] H}
    (hA : IsCowenDouglas 1 Ω (A†)) (h0 : (0 : ℂ) ∈ Ω) :
    Module.rank ℂ (LinearMap.ker ((A†) : H →ₗ[ℂ] H)) = 1 := by
  have h := hA.rank_ker_eq h0; rw [zero_smul, sub_zero, Nat.cast_one] at h; exact h

/-- If `A† ∈ B_1(Ω)` and `0 ∈ Ω`, then `ker (A†)` is spanned by a unit vector. -/
theorem IsCowenDouglas.exists_unit_span_ker_adjoint_of_zero_mem {Ω : Set ℂ} {A : H →L[ℂ] H}
    (hA : IsCowenDouglas 1 Ω (A†)) (h0 : (0 : ℂ) ∈ Ω) :
    ∃ e : H, ‖e‖ = 1 ∧ LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e :=
  exists_unit_span_of_rank_eq_one (hA.rank_ker_adjoint_eq_one_of_zero_mem h0)

/-- Structure theorem for `A† ∈ B_1(Metric.ball 0 δ)` with `0 < δ`. -/
theorem IsCowenDouglas.adjoint_ball_structure {δ : ℝ} (hδ : 0 < δ) {A : H →L[ℂ] H}
    (hA : IsCowenDouglas 1 (Metric.ball 0 δ) (A†)) :
    Function.Injective A ∧ IsClosed (LinearMap.range (A : H →ₗ[ℂ] H) : Set H) ∧
      IsStrictlyPositive (A† ∘L A) ∧
      ∃ e : H, ‖e‖ = 1 ∧ LinearMap.ker ((A†) : H →ₗ[ℂ] H) = ℂ ∙ e ∧
        LinearMap.range (A : H →ₗ[ℂ] H) = (ℂ ∙ e)ᗮ ∧
        canonicalLeftInverse A ∘L A = 1 ∧
        A ∘L canonicalLeftInverse A = 1 - InnerProductSpace.rankOne ℂ e e := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hsurj := hA.range_adjoint_eq_top_of_zero_mem h0
  obtain ⟨e, he, hker⟩ := hA.exists_unit_span_ker_adjoint_of_zero_mem h0
  exact ⟨injective_of_range_adjoint_eq_top hsurj, isClosed_range_of_range_adjoint_eq_top hsurj,
    isStrictlyPositive_adjoint_comp_self_of_range_adjoint_eq_top hsurj, e, he, hker,
    by rw [range_eq_orthogonal_ker_adjoint_of_range_adjoint_eq_top hsurj, hker],
    canonicalLeftInverse_comp_self hsurj,
    self_comp_canonicalLeftInverse_eq_one_sub_rankOne hsurj he hker⟩

end

/-! ### Unilateral shift witnesses on `ℓ²(ℕ, ℂ)` and `EuclideanSpace ℂ (Fin 2)` -/

section

private abbrev ComplexL2 := lp (fun _ : ℕ ↦ ℂ) 2

/-- The unilateral forward shift `S` on `ℓ²(ℕ, ℂ)`. -/
@[expose]
def forwardShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 → ℕ → ℂ :=
    fun x n ↦ match n with | 0 => 0 | k + 1 => x k
  let hf : ∀ x, Memℓp (f x) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2, ← summable_nat_add_iff 1]
    simpa [f] using (lp.memℓp x).summable h2
  let toFun : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun x ↦ ⟨f x, hf x⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun x y ↦ by
        ext n; rw [FunLike.coe_add, Pi.add_apply]; cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; cases n with
        | zero => exact (mul_zero c).symm
        | succ k => rfl }
    1 fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      change ‖toFun x‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) ?_)
      rw [((lp.memℓp (toFun x)).summable h2).tsum_eq_zero_add]
      simp [toFun, lp.coe_mk, f]

/-- The unilateral backward shift `S†` on `ℓ²(ℕ, ℂ)`. -/
@[expose]
def backwardShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let hf : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, Memℓp (fun n : ℕ ↦ x (n + 1)) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2]
    exact ((lp.memℓp x).summable h2).comp_injective Nat.succ_injective
  let toFun : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun x ↦ ⟨fun n ↦ x (n + 1), hf x⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      change ‖toFun x‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
        (by positivity)
      rw [((lp.memℓp x).summable h2).tsum_eq_zero_add]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

@[simp, grind =]
theorem forwardShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) : forwardShift x 0 = 0 := rfl

@[simp, grind =]
theorem forwardShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    forwardShift x (n + 1) = x n := rfl

@[simp, grind =]
theorem backwardShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    backwardShift x n = x (n + 1) := rfl

/-- The forward shift is an isometry (`‖forwardShift x‖ = ‖x‖`). -/
theorem norm_forwardShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖forwardShift x‖ = ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1; rw [((lp.memℓp (forwardShift x)).summable h2).tsum_eq_zero_add]; simp

/-- The operator norm of `forwardShift` is at most `1`. -/
theorem opNorm_forwardShift_le : ‖forwardShift‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_forwardShift_apply]

@[simp, grind =]
theorem adjoint_forwardShift : forwardShift† = backwardShift := by
  refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  have hsum : Summable (fun n : ℕ ↦ ⟪x n, forwardShift y n⟫_ℂ) :=
    (lp.hasSum_inner x (forwardShift y)).summable
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hsum.tsum_eq_zero_add]
  simp

@[simp, grind =]
theorem adjoint_backwardShift : backwardShift† = forwardShift := by
  rw [← adjoint_forwardShift, adjoint_adjoint]

@[simp, grind =]
theorem backwardShift_comp_forwardShift : backwardShift ∘L forwardShift = 1 := by ext x n; simp

private lemma memℓp_geomSeq {z : ℂ} (hz : ‖z‖ < 1) : Memℓp (fun n : ℕ ↦ z ^ n) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  refine (summable_geometric_of_lt_one (sq_nonneg ‖z‖) hsq).congr fun n ↦ ?_
  rw [norm_pow, ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul, mul_comm, pow_mul]

private def geomSeqLp {z : ℂ} (hz : ‖z‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ z ^ n, memℓp_geomSeq hz⟩

/-- Positive witness for `IsCowenDouglas`: the backward unilateral shift on `ℓ²(ℕ, ℂ)`
belongs to `B_1(O_1)`. -/
theorem isCowenDouglas_backwardShift :
    IsCowenDouglas 1 (Metric.ball 0 1) backwardShift := by
  have hker_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ∃ hz : ‖z‖ < 1,
        LinearMap.ker ((backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
          ComplexL2 →ₗ[ℂ] ComplexL2) = ℂ ∙ geomSeqLp hz := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    refine ⟨hz', le_antisymm ?_ ?_⟩
    · intro x hx; rw [LinearMap.mem_ker] at hx
      have hstep (n : ℕ) : x (n + 1) = z * x n := by
        have h0 := congrArg (fun v : ComplexL2 ↦ v n) hx
        change (backwardShift x - z • x) n = 0 at h0
        simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          backwardShift_apply] at h0
        exact sub_eq_zero.mp h0
      have hrec (n : ℕ) : x n = x 0 * z ^ n := by
        induction n with | zero => simp | succ k ih => rw [hstep k, ih, pow_succ]; ring
      exact Submodule.mem_span_singleton.mpr ⟨x 0, by ext n; simp [geomSeqLp, hrec n]⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext n; change (backwardShift (geomSeqLp hz') - z • geomSeqLp hz') n = 0
      rw [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        backwardShift_apply]
      change z ^ (n + 1) - z * z ^ n = 0; rw [pow_succ', sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz; obtain ⟨hz', hker⟩ := hker_eq z hz; rw [spectrum.mem_iff]; rintro ⟨u, hu'⟩
    have hv_ne : geomSeqLp hz' ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : ComplexL2 ↦ v 0) h0; simp [geomSeqLp] at this
    have hv_ker : (Algebra.algebraMap ℂ (ComplexL2 →L[ℂ] ComplexL2) z - backwardShift)
        (geomSeqLp hz') = 0 := by
      have h0 := LinearMap.mem_ker.mp
        (show geomSeqLp hz' ∈
            LinearMap.ker ((backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
              ComplexL2 →ₗ[ℂ] ComplexL2) from
          hker ▸ Submodule.mem_span_singleton_self _)
      rw [show Algebra.algebraMap ℂ (ComplexL2 →L[ℂ] ComplexL2) z - backwardShift =
        -(backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) by
          rw [Algebra.algebraMap_eq_smul_one, neg_sub],
        neg_apply, show (backwardShift - z • 1) (geomSeqLp hz') = 0 from h0, neg_zero]
    have hinv := DFunLike.congr_fun u.inv_mul (geomSeqLp hz')
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
    rw [hu', hv_ker, map_zero] at hinv; exact hv_ne hinv.symm
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnorm : ‖z • forwardShift‖ < 1 := by
      calc ‖z • forwardShift‖ = ‖z‖ * ‖forwardShift‖ := norm_smul z forwardShift
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left opNorm_forwardShift_le (norm_nonneg z)
        _ < 1 := by simpa using hz'
    let u := Units.oneSub (z • forwardShift) hnorm
    rw [LinearMap.range_eq_top]; intro y
    refine ⟨forwardShift ((↑u⁻¹ : ComplexL2 →L[ℂ] ComplexL2) y), ?_⟩
    have hcomp :
        (backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) ∘L forwardShift =
          (u : _) := by
      rw [sub_comp, backwardShift_comp_forwardShift, smul_comp, one_def, id_comp]; rfl
    change ((backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) ∘L forwardShift)
      ((↑u⁻¹ : ComplexL2 →L[ℂ] ComplexL2) y) = y
    rw [hcomp]
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv y
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro w hw
    have hw_orth : ∀ z : ℂ, ∀ hz : ‖z‖ < 1, ⟪w, geomSeqLp hz⟫_ℂ = 0 := by
      intro z hz
      have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      obtain ⟨_, hker⟩ := hker_eq z hzball
      have hmem : geomSeqLp hz ∈ ⨆ z ∈ Metric.ball (0 : ℂ) 1,
          LinearMap.ker ((backwardShift - z • (1 : ComplexL2 →L[ℂ] ComplexL2)) :
            ComplexL2 →ₗ[ℂ] ComplexL2) :=
        Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hzball
          (hker ▸ Submodule.mem_span_singleton_self _))
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hw _ hmem)
    let c : ℕ → ℂ := fun n ↦ star (w n)
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
    let r : NNReal := (1 / 2 : NNReal)
    have hrad : (r : ℝ≥0∞) ≤ p.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound p ‖w‖ fun n ↦ ?_
      have hpn : ‖p n‖ = ‖w n‖ := by
        simp [p, FormalMultilinearSeries.ofScalars, c, norm_smul]
      have hwn : ‖w n‖ ≤ ‖w‖ := lp.norm_apply_le_norm (by norm_num) w n
      rw [hpn]
      calc ‖w n‖ * (r : ℝ) ^ n ≤ ‖w‖ * 1 :=
            mul_le_mul hwn (pow_le_one₀ (by positivity) (by norm_num [r]))
              (by positivity) (norm_nonneg w)
        _ = ‖w‖ := mul_one _
    have hzero : HasFPowerSeriesAt (0 : ℂ → ℂ) p 0 := by
      refine ⟨(r : ℝ≥0∞),
        { r_le := hrad, r_pos := by positivity, hasSum := fun {z} hz ↦ ?_ }⟩
      have hz1 : ‖z‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hz
        have hhalf : ‖z‖ < (r : ℝ) := hz; norm_num [r] at hhalf; linarith
      have hsum :
          HasSum (fun n : ℕ ↦ ⟪w n, (geomSeqLp hz1) n⟫_ℂ) ⟪w, geomSeqLp hz1⟫_ℂ :=
        lp.hasSum_inner w (geomSeqLp hz1)
      rw [hw_orth z hz1] at hsum
      refine hsum.congr_fun fun n ↦ ?_
      simp [p, FormalMultilinearSeries.ofScalars, c, geomSeqLp, mul_comm]
    ext n
    have hpn0 : p n (fun _ ↦ (1 : ℂ)) = 0 := hzero.apply_eq_zero n 1
    have hc0 : c n = 0 := by simpa [p, FormalMultilinearSeries.ofScalars] using hpn0
    simpa [c] using congrArg star hc0
  · intro z hz; obtain ⟨hz', hker⟩ := hker_eq z hz
    have hv_ne : geomSeqLp hz' ≠ 0 := fun h0 ↦ by
      have := congrArg (fun v : ComplexL2 ↦ v 0) h0; simp [geomSeqLp] at this
    rw [hker]; exact Module.rank_eq_one_iff_finrank_eq_one.mpr (finrank_span_singleton hv_ne)

/-- Negative witness: `0` on `EuclideanSpace ℂ (Fin 2)` does not belong to `B_1(O_1)`. -/
theorem not_isCowenDouglas_zero_finTwo :
    ¬ IsCowenDouglas 1 (Metric.ball 0 1)
      (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  intro h
  obtain ⟨x, hx⟩ :=
    h.surjective_sub_smul (Metric.mem_ball_self zero_lt_one) (EuclideanSpace.single 0 (1 : ℂ))
  have h0 : (0 : EuclideanSpace ℂ (Fin 2)) = EuclideanSpace.single 0 (1 : ℂ) := by
    simpa using hx
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0)

end

end PaperLib.ContinuousLinearMap
