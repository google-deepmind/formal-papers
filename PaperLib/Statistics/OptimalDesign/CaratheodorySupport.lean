module

public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Carathéodory Support Bounds for Information Matrices and Locally $D$-Optimal Designs

This module establishes Carathéodory-type upper bounds on the number of support points needed to
realize the Fisher information matrix of a discrete design under standard Lean axioms:

1. **General information-matrix representation bound**:
   Because the rank-one matrices `f x (f x)ᵀ` lie in the `p(p + 1) / 2`-dimensional real vector
   space of `p × p` real symmetric matrices (`p = |ι|`), every discrete design `ξ` admits a
   sub-design `ξ'` supported in `ξ.support` with the same information matrix and at most
   `p * (p + 1) / 2 + 1` support points.
2. **Supporting-hyperplane bound for locally $D$-optimal designs**:
   By the Kiefer–Wolfowitz equivalence theorem, the support of any locally $D$-optimal design
   `ξ_star` with `p ≥ 1` lies on the supporting hyperplane `trace (M(ξ_star)⁻¹ * A) = p`, which
   has dimension `p * (p + 1) / 2 - 1`. Applying Carathéodory's theorem inside that hyperplane
   reduces any locally $D$-optimal design to an equivalent locally $D$-optimal design supported on
   at most `p * (p + 1) / 2` points (at most `3` points when `p = 2`).

## Main declarations

* `ProbabilityTheory.exists_infoMatrix_eq_card_le`.
* `ProbabilityTheory.exists_isLocallyDOptimal_card_le_fin`.
* `ProbabilityTheory.exists_isLocallyDOptimal_card_le`.
* `ProbabilityTheory.exists_isLocallyDOptimal_card_le_three`.

## References

* Elvis Han Cui, *D-optimal Approximate Design for Binary Regression and Quantal Response in
  Toxicology Studies*, arXiv:2209.13191 (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.ProbabilityTheory
open scoped BigOperators Matrix

namespace ProbabilityTheory

section SupportHelpers

private lemma finsetComb_dirac_support_subset {X κ : Type*} [Fintype κ] {s : Finset X}
    {x : κ → X} (hx : ∀ i : κ, x i ∈ s) {w : κ → ℝ} (hw0 : ∀ i : κ, 0 ≤ w i)
    (hw1 : ∑ i : κ, w i = 1) :
    (DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ hw0 i) hw1).support ⊆ s := by
  intro y hy
  rw [DiscreteDesign.mem_support_iff, DiscreteDesign.finsetComb_apply] at hy
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hdirac : DiscreteDesign.dirac (x i) y ≠ 0 := right_ne_zero_of_mul hi
  have hyx : y = x i := by
    by_contra hne
    exact hdirac (DiscreteDesign.dirac_apply_ne (Ne.symm hne))
  exact hyx ▸ hx i

private lemma finsetComb_dirac_support_card_le {X κ : Type*} [Fintype κ] (x : κ → X)
    {w : κ → ℝ} (hw0 : ∀ i : κ, 0 ≤ w i) (hw1 : ∑ i : κ, w i = 1) :
    (DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ hw0 i) hw1).support.card ≤ Fintype.card κ := by
  classical
  have hsub :
      (DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
        (fun i _ ↦ hw0 i) hw1).support ⊆ Finset.univ.image x := by
    intro y hy
    rw [DiscreteDesign.mem_support_iff, DiscreteDesign.finsetComb_apply] at hy
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hdirac : DiscreteDesign.dirac (x i) y ≠ 0 := right_ne_zero_of_mul hi
    have hyx : y = x i := by
      by_contra hne
      exact hdirac (DiscreteDesign.dirac_apply_ne (Ne.symm hne))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hyx.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma infoMatrix_finsetComb_dirac {X ι κ : Type*} [Fintype κ] (f : X → ι → ℝ)
    (x : κ → X) {w : κ → ℝ} (hw0 : ∀ i : κ, 0 ≤ w i) (hw1 : ∑ i : κ, w i = 1) :
    infoMatrix f
      (DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
        (fun i _ ↦ hw0 i) hw1) =
      ∑ i : κ, w i • elemInfoMatrix (f (x i)) := by
  rw [infoMatrix_finsetComb]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [infoMatrix_dirac]

private lemma infoMatrix_reindex {X ι : Type*} {p : ℕ} (e : ι ≃ Fin p)
    (f : X → ι → ℝ) (η : DiscreteDesign X) :
    infoMatrix (fun x k ↦ f x (e.symm k)) η = Matrix.reindex e e (infoMatrix f η) := by
  ext k l
  simp only [infoMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, elemInfoMatrix_apply]

private lemma infoMatrix_reindex_posDef_iff {X ι : Type*} [Finite ι] {p : ℕ}
    (e : ι ≃ Fin p) (f : X → ι → ℝ) (η : DiscreteDesign X) :
    (infoMatrix (fun x k ↦ f x (e.symm k)) η).PosDef ↔ (infoMatrix f η).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let g : X → Fin p → ℝ := fun x k ↦ f x (e.symm k)
  have hquad : ∀ w : Fin p → ℝ,
      w ⬝ᵥ (infoMatrix g η *ᵥ w) = (w ∘ e) ⬝ᵥ (infoMatrix f η *ᵥ (w ∘ e)) := fun w ↦ by
    rw [dotProduct_infoMatrix_mulVec, dotProduct_infoMatrix_mulVec]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : w ⬝ᵥ g x = (w ∘ e) ⬝ᵥ f x := by
      simp only [dotProduct, g, Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp
    rw [hdot]
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨infoMatrix_isHermitian f η, fun {v} hv ↦ ?_⟩,
    fun ⟨_, hpos⟩ ↦ ⟨infoMatrix_isHermitian g η, fun {w} hw ↦ ?_⟩⟩
  · have hne : v ∘ e.symm ≠ 0 := by
      intro h0
      apply hv
      ext i
      simpa using congrFun h0 (e i)
    have hgt := hpos hne
    simp only [star_trivial] at hgt ⊢
    rw [hquad (v ∘ e.symm)] at hgt
    simpa [Function.comp_def] using hgt
  · have hne : w ∘ e ≠ 0 := by
      intro h0
      apply hw
      ext k
      simpa using congrFun h0 (e.symm k)
    have hgt := hpos hne
    simp only [star_trivial] at hgt ⊢
    rw [← hquad w] at hgt
    exact hgt

end SupportHelpers

section CaratheodoryBounds

variable {X ι : Type*}

/-- **Carathéodory support bound for information matrices**: every discrete design `ξ` for
`f : X → ι → ℝ` admits a discrete design `ξ'` supported in `ξ.support` with the exact same
information matrix `infoMatrix f ξ' = infoMatrix f ξ` and at most
`Fintype.card ι * (Fintype.card ι + 1) / 2 + 1` support points. -/
theorem exists_infoMatrix_eq_card_le [Fintype ι] (f : X → ι → ℝ)
    (ξ : DiscreteDesign X) :
    ∃ ξ' : DiscreteDesign X, ξ'.support ⊆ ξ.support ∧ infoMatrix f ξ' = infoMatrix f ξ ∧
      ξ'.support.card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 + 1 := by
  let p : ℕ := Fintype.card ι
  let e : ι ≃ Fin p := Fintype.equivFin ι
  let g : X → Fin p → ℝ := fun x k ↦ f x (e.symm k)
  let S := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
  have hS_fin : Module.Finite ℝ S := Module.Finite.of_basis (TauCeti.symmetricBasis p)
  let E : X → S := fun x ↦ ⟨elemInfoMatrix (g x), elemInfoMatrix_isHermitian (g x)⟩
  let M : S := ⟨infoMatrix g ξ, infoMatrix_isHermitian g ξ⟩
  have hM_sum : M = ∑ x ∈ ξ.support, ξ x • E x := by
    apply Subtype.ext
    simp only [M, E, Submodule.coe_sum, SetLike.val_smul, infoMatrix_def]
  have hM_mem : M ∈ convexHull ℝ (E '' (ξ.support : Set X)) := by
    rw [hM_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ ↦ ξ.apply_nonneg x) ξ.sum_support_eq_one
      fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  obtain ⟨κ, _, z, w, hz_range, hz_indep, hw_pos, hw_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hM_mem
  choose x hx_supp hx_eq using fun i : κ ↦ hz_range ⟨i, rfl⟩
  let ξ' : DiscreteDesign X :=
    DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ (hw_pos i).le) hw_sum
  refine ⟨ξ', finsetComb_dirac_support_subset hx_supp (fun i ↦ (hw_pos i).le) hw_sum, ?_, ?_⟩
  · have hMg_eq : infoMatrix g ξ' = infoMatrix g ξ := by
      rw [infoMatrix_finsetComb_dirac]
      have hS_eq : ∑ i : κ, w i • E (x i) = M := by
        calc
          ∑ i : κ, w i • E (x i) = ∑ i : κ, w i • z i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hx_eq i]
          _ = M := hz_eq
      have hval := congrArg (Subtype.val : S → Matrix (Fin p) (Fin p) ℝ) hS_eq
      simpa [M, E, Submodule.coe_sum, SetLike.val_smul] using hval
    rw [infoMatrix_reindex e f ξ', infoMatrix_reindex e f ξ] at hMg_eq
    ext a b
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrArg (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A (e a) (e b)) hMg_eq
  · have hκ_le : Fintype.card κ ≤ Module.finrank ℝ S + 1 :=
      hz_indep.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    rw [TauCeti.finrank_symmetricMatrix] at hκ_le
    exact (finsetComb_dirac_support_card_le x (fun i ↦ (hw_pos i).le) hw_sum).trans hκ_le

/-- **Carathéodory support bound for locally $D$-optimal designs on `Fin p`**: if `0 < p` and
`ξ_star` is locally $D$-optimal for `f : X → Fin p → ℝ`, then there exists a locally $D$-optimal
design `ξ'` supported in `ξ_star.support` with `infoMatrix f ξ' = infoMatrix f ξ_star` and at most
`p * (p + 1) / 2` support points. -/
theorem exists_isLocallyDOptimal_card_le_fin {X : Type*} {p : ℕ} (hp : 0 < p)
    (f : X → Fin p → ℝ) {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal f ξ_star) :
    ∃ ξ' : DiscreteDesign X, ξ'.support ⊆ ξ_star.support ∧
      infoMatrix f ξ' = infoMatrix f ξ_star ∧ IsLocallyDOptimal f ξ' ∧
      ξ'.support.card ≤ p * (p + 1) / 2 := by
  classical
  let S := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)
  have hS_fin : Module.Finite ℝ S := Module.Finite.of_basis (TauCeti.symmetricBasis p)
  have hpos : (infoMatrix f ξ_star).PosDef := (isLocallyDOptimal_iff f ξ_star).mp hopt |>.1
  let M_star : Matrix (Fin p) (Fin p) ℝ := infoMatrix f ξ_star
  let M_S : S := ⟨M_star, infoMatrix_isHermitian f ξ_star⟩
  let E : X → S := fun x ↦ ⟨elemInfoMatrix (f x), elemInfoMatrix_isHermitian (f x)⟩
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ Matrix.trace (M_star⁻¹ * (A : Matrix (Fin p) (Fin p) ℝ))
      map_add' := fun A B ↦ by
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        simp only [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hL_M : L M_S = (p : ℝ) := by
    dsimp [L, M_S]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.trace_one,
      Fintype.card_fin]
  have hL_E : ∀ x : X, L (E x) = f x ⬝ᵥ (M_star⁻¹ *ᵥ f x) := fun x ↦
    trace_mul_elemInfoMatrix M_star⁻¹ (f x)
  have hL_le : ∀ x : X, L (E x) ≤ (p : ℝ) := fun x ↦ by
    rw [hL_E]
    simpa [M_star, Fintype.card_fin] using
      (isLocallyDOptimal_iff_quadForm_le_card f hpos).mp hopt x
  have hL_eq_supp : ∀ x ∈ ξ_star.support, L (E x) = (p : ℝ) := by
    have hsum_eq : ∑ x ∈ ξ_star.support, ξ_star x * L (E x) = (p : ℝ) := by
      simpa [M_star, Fintype.card_fin, hL_E] using
        sum_quadForm_inv_infoMatrix_eq_card f ξ_star hpos
    have hsum_zero : ∑ x ∈ ξ_star.support, ξ_star x * ((p : ℝ) - L (E x)) = 0 := by
      have hsum_p : ∑ x ∈ ξ_star.support, ξ_star x * (p : ℝ) = (p : ℝ) := by
        rw [← Finset.sum_mul, ξ_star.sum_support_eq_one, one_mul]
      calc
        ∑ x ∈ ξ_star.support, ξ_star x * ((p : ℝ) - L (E x))
            = (∑ x ∈ ξ_star.support, ξ_star x * (p : ℝ)) -
                ∑ x ∈ ξ_star.support, ξ_star x * L (E x) := by
              simp only [mul_sub, Finset.sum_sub_distrib]
        _ = (p : ℝ) - (p : ℝ) := by rw [hsum_p, hsum_eq]
        _ = 0 := sub_self _
    have hterm_zero : ∀ x ∈ ξ_star.support, ξ_star x * ((p : ℝ) - L (E x)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (ξ_star.apply_nonneg x) (sub_nonneg.mpr (hL_le x))).mp hsum_zero
    intro x hx
    rcases mul_eq_zero.mp (hterm_zero x hx) with hx0 | hdiff0
    · exact absurd hx0 (ξ_star.apply_pos_of_mem_support hx).ne'
    · exact (sub_eq_zero.mp hdiff0).symm
  have hker_mem : ∀ x ∈ ξ_star.support, E x - M_S ∈ LinearMap.ker L := fun x hx ↦ by
    rw [LinearMap.mem_ker, map_sub, hL_eq_supp x hx, hL_M, sub_self]
  let v : X → LinearMap.ker L := fun x ↦
    if hx : x ∈ ξ_star.support then ⟨E x - M_S, hker_mem x hx⟩ else 0
  have hv_coe : ∀ y ∈ ξ_star.support, (v y : S) = E y - M_S := fun y hy ↦ by
    dsimp [v]; rw [dite_eq_left hy]
  have hv_sum : ∑ x ∈ ξ_star.support, ξ_star x • v x = 0 := by
    apply Subtype.ext
    have hcoe : ((∑ x ∈ ξ_star.support, ξ_star x • v x : LinearMap.ker L) : S) =
        ∑ x ∈ ξ_star.support, ξ_star x • (E x - M_S) := by
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun y hy ↦ by rw [hv_coe y hy]
    rw [hcoe, ZeroMemClass.coe_zero]
    have hM_S : ∑ x ∈ ξ_star.support, ξ_star x • E x = M_S := by
      apply Subtype.ext
      simp only [M_S, M_star, E, Submodule.coe_sum, SetLike.val_smul,
        infoMatrix_def]
    calc
      ∑ x ∈ ξ_star.support, ξ_star x • (E x - M_S)
          = (∑ x ∈ ξ_star.support, ξ_star x • E x) -
              ∑ x ∈ ξ_star.support, ξ_star x • M_S := by
            simp only [smul_sub, Finset.sum_sub_distrib]
      _ = M_S - (∑ x ∈ ξ_star.support, ξ_star x) • M_S := by rw [hM_S, Finset.sum_smul]
      _ = M_S - (1 : ℝ) • M_S := by rw [ξ_star.sum_support_eq_one]
      _ = 0 := by rw [one_smul, sub_self]
  have h0_mem : (0 : LinearMap.ker L) ∈ convexHull ℝ (v '' (ξ_star.support : Set X)) := by
    rw [← hv_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ ↦ ξ_star.apply_nonneg x)
      ξ_star.sum_support_eq_one fun x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  obtain ⟨κ, _, z, w, hz_range, hz_indep, hw_pos, hw_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  choose x hx_supp hx_eq using fun i : κ ↦ hz_range ⟨i, rfl⟩
  let ξ' : DiscreteDesign X :=
    DiscreteDesign.finsetComb Finset.univ w (fun i ↦ DiscreteDesign.dirac (x i))
      (fun i _ ↦ (hw_pos i).le) hw_sum
  have hM_eq : infoMatrix f ξ' = infoMatrix f ξ_star := by
    rw [infoMatrix_finsetComb_dirac]
    have hker_sum : ∑ i : κ, w i • v (x i) = 0 := by
      calc
        ∑ i : κ, w i • v (x i) = ∑ i : κ, w i • z i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hx_eq i]
        _ = 0 := hz_eq
    have hS_diff : ∑ i : κ, w i • (E (x i) - M_S) = 0 := by
      have hval := congrArg (Subtype.val : LinearMap.ker L → S) hker_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
      rw [← hval]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_coe (x i) (hx_supp i)]
    have hS_eq : ∑ i : κ, w i • E (x i) = M_S := by
      have h1 : (∑ i : κ, w i • E (x i)) - (∑ i : κ, w i) • M_S = 0 := by
        simpa [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul] using hS_diff
      rw [hw_sum, one_smul, sub_eq_zero] at h1
      exact h1
    have hmat := congrArg (Subtype.val : S → Matrix (Fin p) (Fin p) ℝ) hS_eq
    simpa [M_S, M_star, E, Submodule.coe_sum, SetLike.val_smul] using hmat
  have hopt' : IsLocallyDOptimal f ξ' := by
    rwa [isLocallyDOptimal_iff, hM_eq, ← isLocallyDOptimal_iff]
  have hrange_top : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / (p : ℝ)) • M_S, ?_⟩
    rw [map_smul, hL_M, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  have hrank_ker : Module.finrank ℝ (LinearMap.ker L) + 1 = p * (p + 1) / 2 := by
    have hnull := LinearMap.finrank_range_add_finrank_ker L
    have hrange_fin : Module.finrank ℝ (LinearMap.range L) = 1 := by
      rw [hrange_top, finrank_top, Module.finrank_self]
    rw [hrange_fin, TauCeti.finrank_symmetricMatrix] at hnull
    omega
  have hκ_le : Fintype.card κ ≤ p * (p + 1) / 2 := by
    have hfin_ker : Module.Finite ℝ (LinearMap.ker L) :=
      Module.Finite.of_injective (LinearMap.ker L).subtype Subtype.val_injective
    have h1 : Fintype.card κ ≤ Module.finrank ℝ (LinearMap.ker L) + 1 :=
      hz_indep.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    exact h1.trans_eq hrank_ker
  refine ⟨ξ', finsetComb_dirac_support_subset hx_supp (fun i ↦ (hw_pos i).le) hw_sum,
    hM_eq, hopt', ?_⟩
  exact (finsetComb_dirac_support_card_le x (fun i ↦ (hw_pos i).le) hw_sum).trans hκ_le

/-- **Carathéodory support bound for locally $D$-optimal designs**: for any nonempty finite index
type `ι`, if `ξ_star` is locally $D$-optimal for `f : X → ι → ℝ`, then there exists a locally
$D$-optimal design `ξ'` supported in `ξ_star.support` with `infoMatrix f ξ' = infoMatrix f ξ_star`
and at most `Fintype.card ι * (Fintype.card ι + 1) / 2` support points. -/
theorem exists_isLocallyDOptimal_card_le [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : X → ι → ℝ) {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal f ξ_star) :
    ∃ ξ' : DiscreteDesign X, ξ'.support ⊆ ξ_star.support ∧
      infoMatrix f ξ' = infoMatrix f ξ_star ∧ IsLocallyDOptimal f ξ' ∧
      ξ'.support.card ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  let p : ℕ := Fintype.card ι
  let e : ι ≃ Fin p := Fintype.equivFin ι
  let g : X → Fin p → ℝ := fun x k ↦ f x (e.symm k)
  have hopt_g : IsLocallyDOptimal g ξ_star := by
    rw [isLocallyDOptimal_iff] at hopt ⊢
    refine ⟨(infoMatrix_reindex_posDef_iff e f ξ_star).mpr hopt.1, fun η ↦ ?_⟩
    rw [infoMatrix_reindex e f η, infoMatrix_reindex e f ξ_star,
      Matrix.det_reindex_self, Matrix.det_reindex_self]
    exact hopt.2 η
  obtain ⟨ξ', hsub, hMg_eq, _, hcard⟩ :=
    exists_isLocallyDOptimal_card_le_fin Fintype.card_pos g hopt_g
  have hM_eq : infoMatrix f ξ' = infoMatrix f ξ_star := by
    rw [infoMatrix_reindex e f ξ', infoMatrix_reindex e f ξ_star] at hMg_eq
    ext a b
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrArg (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A (e a) (e b)) hMg_eq
  have hopt' : IsLocallyDOptimal f ξ' := by
    rwa [isLocallyDOptimal_iff, hM_eq, ← isLocallyDOptimal_iff]
  exact ⟨ξ', hsub, hM_eq, hopt', hcard⟩

/-- **Carathéodory support bound in two parameters**: every locally $D$-optimal design `ξ_star`
for `f : X → Fin 2 → ℝ` admits a locally $D$-optimal sub-design `ξ'` with
`ξ'.support ⊆ ξ_star.support`, `infoMatrix f ξ' = infoMatrix f ξ_star`, and at most `3` support
points. -/
theorem exists_isLocallyDOptimal_card_le_three (f : X → Fin 2 → ℝ)
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal f ξ_star) :
    ∃ ξ' : DiscreteDesign X, ξ'.support ⊆ ξ_star.support ∧
      infoMatrix f ξ' = infoMatrix f ξ_star ∧ IsLocallyDOptimal f ξ' ∧
      ξ'.support.card ≤ 3 := by
  simpa using exists_isLocallyDOptimal_card_le_fin (by norm_num : 0 < 2) f hopt

end CaratheodoryBounds

end ProbabilityTheory
