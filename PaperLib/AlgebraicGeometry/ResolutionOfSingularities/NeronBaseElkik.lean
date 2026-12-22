/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronZariski

import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Smooth.Lifting

/-!
# Base-Ring Elkik Lifting for Néron–Popescu Desingularization

This module proves the reduced-base annihilator stabilization lemma and the base-ring Elkik lifting
theorem used in the outer Noetherian induction of Néron–Popescu desingularization.

## Main declarations

- `Algebra.mul_eq_zero_of_sq_mul_eq_zero_of_isReduced`: over a reduced base `A` with flat `A → R`,
  `b² r = 0 → b r = 0` in `R`.
- `Algebra.exists_smooth_factorization_base_elkik`: base-ring Elkik lifting from
  `A ⧸ (b⁴) → R ⧸ (b⁴) R` to `A → R` for a denominator-cleared presentation with
  `ψD (mk h) = algebraMap A R b`.
-/

public section

universe u

open MvPolynomial TensorProduct

namespace Algebra

/-! ### 1. Annihilator Stabilization over a Reduced Base -/

section ReducedAnnihilator

/-- Over a reduced ring `A`, if `A → R` is flat and `b ∈ A`, then `(algebraMap A R b)² * r = 0`
implies `algebraMap A R b * r = 0` in `R`. -/
theorem mul_eq_zero_of_sq_mul_eq_zero_of_isReduced {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] [Module.Flat A R] (b : A) {r : R}
    (hr : (algebraMap A R b) ^ 2 * r = 0) : algebraMap A R b * r = 0 := by
  let I : Ideal A := Ideal.span {b}
  let f : I →ₗ[A] I := LinearMap.lsmul A I b
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hdiff : b * (x.val - y.val) = 0 := by
      have h1 : b * x.val = b * y.val := congrArg Subtype.val hxy
      rw [mul_sub, h1, sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (x - y).property
    have hsq : (x.val - y.val) ^ 2 = 0 := by
      have hxy' : x.val - y.val = b * c := hc
      calc (x.val - y.val) ^ 2 = (x.val - y.val) * (x.val - y.val) := pow_two _
        _ = (b * c) * (x.val - y.val) := by rw [hxy']
        _ = c * (b * (x.val - y.val)) := by ring
        _ = 0 := by rw [hdiff, mul_zero]
    exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨2, hsq⟩)
  have hfR : Function.Injective (f.rTensor R) :=
    Module.Flat.rTensor_preserves_injective_linearMap f hf_inj
  have hsubR : Function.Injective (I.subtype.rTensor R) :=
    Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  let z : I ⊗[A] R := ⟨b, Ideal.subset_span rfl⟩ ⊗ₜ[A] r
  have hz_img : (TensorProduct.lid A R) ((I.subtype.rTensor R) ((f.rTensor R) z)) = 0 := by
    simp only [z, LinearMap.rTensor_tmul, f, LinearMap.lsmul_apply, Submodule.coe_subtype,
      Submodule.coe_smul_of_tower, smul_eq_mul, TensorProduct.lid_tmul, Algebra.smul_def, map_mul]
    simpa only [pow_two] using hr
  have hz0 : z = 0 :=
    hfR (hsubR ((TensorProduct.lid A R).injective (hz_img.trans (map_zero _).symm)))
  have hres : (TensorProduct.lid A R) ((I.subtype.rTensor R) z) = 0 := by
    rw [hz0, map_zero, map_zero]
  simpa only [z, LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.lid_tmul,
    Algebra.smul_def] using hres

end ReducedAnnihilator

/-! ### 2. Base-Ring Elkik Lifting -/

section BaseElkikLift

/-- **Base-Ring Elkik Lifting**:
Given a reduced base ring `A`, flat `A → R`, `b : A`, a denominator-cleared presentation
`D = A[X] ⧸ (f, g) → R` with `ψD (mk h) = algebraMap A R b`, and `HasSmoothFactorization` for
`A ⧸ (b⁴) → R ⧸ (b⁴) R`, then `D → R` factors through a smooth `A`-algebra. -/
theorem exists_smooth_factorization_base_elkik {A R : Type u} [CommRing A] [IsReduced A]
    [CommRing R] [Algebra A R] [Module.Flat A R] (b : A) {n m t : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (g : Fin t → MvPolynomial (Fin n) A)
    (h : MvPolynomial (Fin n) A) (H : Matrix (Fin n) (Fin m) (MvPolynomial (Fin n) A))
    (ψD : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)) →ₐ[A] R)
    (hψD_h : ψD (Ideal.Quotient.mk _ h) = algebraMap A R b)
    (hJH : ∀ i j : Fin m,
      (∑ k : Fin n, MvPolynomial.pderiv k (f i) * H k j) - (if i = j then h else 0) ∈
        Ideal.span (Set.range f))
    (hfg : ∀ l : Fin t, h * g l ∈ Ideal.span (Set.range f))
    (hDh_sm : Algebra.Smooth A (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range f ∪ Set.range g)) h)))
    (hmod : HasSmoothFactorization (A ⧸ Ideal.span {b ^ 4})
      (R ⧸ (Ideal.span {b ^ 4}).map (algebraMap A R))) :
    let D := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f ∪ Set.range g)
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (gC : D →ₐ[A] C) (ψC : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψC.comp gC = ψD := by
  classical
  intro D
  let Ib : Ideal A := Ideal.span {b ^ 4}
  let A₀ := A ⧸ Ib
  let IR : Ideal R := Ib.map (algebraMap A R)
  let R₀ := R ⧸ IR
  have hIR_span : IR = Ideal.span {(algebraMap A R b) ^ 4} := by
    simp only [IR, Ib, Ideal.map_span, Set.image_singleton, map_pow]
  -- Step 1: Quotient `D` by `h - C b` to get `D'` (still FP over `A`), then base-change to `A₀`.
  let ID' : Ideal (MvPolynomial (Fin n) A) :=
    Ideal.span (Set.range f ∪ Set.range g ∪ {h - MvPolynomial.C b})
  let D' := MvPolynomial (Fin n) A ⧸ ID'
  have hID'_fg : ID'.FG := Submodule.fg_span
    (((Set.finite_range f).union (Set.finite_range g)).union (Set.finite_singleton _))
  have hD'_fp : Algebra.FinitePresentation A D' := Algebra.FinitePresentation.quotient hID'_fg
  have hID_le : Ideal.span (Set.range f ∪ Set.range g) ≤ ID' :=
    Ideal.span_mono Set.subset_union_left
  let πD : D →ₐ[A] D' := Ideal.Quotient.factorₐ A hID_le
  have hψD'_ker : ID' ≤ RingHom.ker (ψD.comp (Ideal.Quotient.mkₐ A _)).toRingHom := by
    rw [Ideal.span_le]
    rintro p ((⟨i, rfl⟩ | ⟨l, rfl⟩) | hp)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, rfl⟩)), map_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨l, rfl⟩)), map_zero]
    · rw [Set.mem_singleton_iff] at hp; subst hp
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_sub, hψD_h, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, sub_self]
  let ψD' : D' →ₐ[A] R :=
    Ideal.Quotient.liftₐ ID' (ψD.comp (Ideal.Quotient.mkₐ A _)) fun p hp ↦ hψD'_ker hp
  have hψD'_comp : ψD'.comp πD = ψD := by
    apply Ideal.Quotient.algHom_ext A
    apply MvPolynomial.algHom_ext
    intro k; rfl
  -- Base-change `D'` to `A₀ ⊗[A] D'` and factor over `A₀` via `hmod`.
  let D₀ := A₀ ⊗[A] D'
  let φ₀ : D₀ →ₐ[A₀] R₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId A₀ R₀)
      ((Ideal.Quotient.mkₐ A IR).comp ψD') (fun _ _ ↦ mul_comm _ _)
  obtain ⟨C₀, _, _, g₀, ψ₀, hC₀_sm, hψ₀_comp⟩ := hmod D₀ φ₀
  obtain ⟨C₁, _, _, g₁, ψ₁, hC₁_std, hψ₁_comp⟩ := exists_isStandardSmooth_factorization ψ₀
  -- Step 2: Lift standard smooth `C₁` over `A₀` to standard smooth `C` over `A`.
  let : Algebra A C₁ := ((algebraMap A₀ C₁).comp (algebraMap A A₀)).toAlgebra
  have : IsScalarTower A A₀ C₁ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨C, _, _, hC_std, ⟨eC⟩⟩ :=
    Algebra.IsStandardSmooth.exists_tensorProduct_algEquiv_of_surjective A A₀ C₁
      Ideal.Quotient.mk_surjective
  obtain ⟨n₁, m₁, q, col, u_q, hcol, hu_q, ⟨ePres⟩⟩ :=
    exists_standardSmooth_presentation (A := A) (C := C)
  let Cpres := MvPolynomial (Fin n₁) A ⧸ Ideal.span (Set.range q)
  -- `πC : A[U] →ₐ[A] C₁` is surjective with kernel `(q) ⊔ (b⁴)`.
  let toA₀Cpres : Cpres →ₐ[A] A₀ ⊗[A] C :=
    Algebra.TensorProduct.includeRight.comp ePres.toAlgHom
  let πC : MvPolynomial (Fin n₁) A →ₐ[A] C₁ :=
    (eC.toAlgHom.restrictScalars A).comp (toA₀Cpres.comp (Ideal.Quotient.mkₐ A _))
  have hπC_surj : Function.Surjective πC := by
    intro z
    obtain ⟨t, ht⟩ := eC.surjective z
    let eQ : (C ⧸ Ib.map (algebraMap A C)) ≃ₐ[A₀] A₀ ⊗[A] C :=
      Algebra.TensorProduct.quotIdealMapEquivQuotTensor C Ib
    obtain ⟨c0, hc0⟩ := eQ.surjective t
    obtain ⟨c1, rfl⟩ := Ideal.Quotient.mk_surjective c0
    obtain ⟨c2, rfl⟩ := ePres.surjective c1
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c2
    refine ⟨p, ?_⟩
    have heQ_eq : eQ (Ideal.Quotient.mk (Ib.map (algebraMap A C)) (ePres (Ideal.Quotient.mk _ p))) =
        (1 : A₀) ⊗ₜ[A] ePres (Ideal.Quotient.mk _ p) := rfl
    change eC ((1 : A₀) ⊗ₜ[A] ePres (Ideal.Quotient.mk _ p)) = z
    rw [← heQ_eq, hc0, ht]
  have hπC_ker : ∀ p : MvPolynomial (Fin n₁) A, πC p = 0 →
      ∃ t : MvPolynomial (Fin n₁) A,
        p - MvPolynomial.C (b ^ 4) * t ∈ Ideal.span (Set.range q) := by
    intro p hp
    let eQ : (C ⧸ Ib.map (algebraMap A C)) ≃ₐ[A₀] A₀ ⊗[A] C :=
      Algebra.TensorProduct.quotIdealMapEquivQuotTensor C Ib
    have h1 : (1 : A₀) ⊗ₜ[A] ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) p) = 0 := by
      apply eC.injective
      rw [map_zero]
      exact hp
    have h2 : Ideal.Quotient.mk (Ib.map (algebraMap A C))
        (ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) p)) = 0 := by
      apply eQ.injective
      rw [map_zero]
      exact h1
    have hmemC : ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) p) ∈
        Ib.map (algebraMap A C) := Ideal.Quotient.eq_zero_iff_mem.mp h2
    rw [show Ib.map (algebraMap A C) = Ideal.span {algebraMap A C (b ^ 4)} by
      simp only [Ib, Ideal.map_span, Set.image_singleton]] at hmemC
    obtain ⟨sC, hsC⟩ := Ideal.mem_span_singleton.mp hmemC
    obtain ⟨s0, hs0⟩ := ePres.surjective sC
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective s0
    refine ⟨t, Ideal.Quotient.eq_zero_iff_mem.mp (ePres.injective ?_)⟩
    rw [map_zero, map_sub, map_sub, map_mul, map_mul, hs0, hsC]
    have hC_eq : ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.C (b ^ 4))) =
        algebraMap A C (b ^ 4) := ePres.commutes (b ^ 4)
    rw [hC_eq, sub_self]
  -- Step 3: Lift `C₁ → R₀` to `y : Fin n₁ → R`, `q β (y) = b⁴ ξ β`, and `D' → C₁` to `P₀`.
  let ψC₁ : C₁ →ₐ[A] R₀ := ψ₁.restrictScalars A
  let gD'C₁ : D' →ₐ[A] C₁ :=
    ((g₁.comp g₀).restrictScalars A).comp Algebra.TensorProduct.includeRight
  have hD'C₁_comm : ψC₁.comp gD'C₁ = (Ideal.Quotient.mkₐ A IR).comp ψD' := by
    ext x
    change ψ₁ (g₁ (g₀ (1 ⊗ₜ[A] x))) = Ideal.Quotient.mk IR (ψD' x)
    rw [← AlgHom.comp_apply, hψ₁_comp, ← AlgHom.comp_apply, hψ₀_comp]
    change (Algebra.ofId A₀ R₀) 1 * Ideal.Quotient.mk IR (ψD' x) = Ideal.Quotient.mk IR (ψD' x)
    rw [map_one, one_mul]
  have hy_ex (α : Fin n₁) : ∃ y : R, Ideal.Quotient.mk IR y = ψC₁ (πC (X α)) :=
    Ideal.Quotient.mk_surjective _
  choose y hy using hy_ex
  have hψC₁_eval (p : MvPolynomial (Fin n₁) A) :
      Ideal.Quotient.mk IR (MvPolynomial.aeval y p) = ψC₁ (πC p) := by
    have h1 : (Ideal.Quotient.mkₐ A IR).comp (MvPolynomial.aeval y) = ψC₁.comp πC := by
      ext α
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact hy α
    exact AlgHom.congr_fun h1 p
  have hξ_ex (β : Fin m₁) : ∃ ξ : R, MvPolynomial.aeval y (q β) = (algebraMap A R b) ^ 4 * ξ := by
    have h0 : Ideal.Quotient.mk IR (MvPolynomial.aeval y (q β)) = 0 := by
      rw [hψC₁_eval (q β)]
      have hq0 : πC (q β) = 0 := by
        change eC ((1 : A₀) ⊗ₜ[A] ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) (q β))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self β)),
          map_zero, TensorProduct.tmul_zero, map_zero]
      rw [hq0, map_zero]
    have hmem : MvPolynomial.aeval y (q β) ∈ Ideal.span {(algebraMap A R b) ^ 4} :=
      hIR_span ▸ Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact Ideal.mem_span_singleton.mp hmem
  choose ξ hξ using hξ_ex
  have hP₀_ex (k : Fin n) : ∃ p : MvPolynomial (Fin n₁) A,
      πC p = gD'C₁ (Ideal.Quotient.mk ID' (X k)) := hπC_surj _
  choose P₀ hP₀ using hP₀_ex
  have hgD'_eval (p : MvPolynomial (Fin n) A) :
      πC (MvPolynomial.aeval P₀ p) = gD'C₁ (Ideal.Quotient.mk ID' p) := by
    have h1 : πC.comp (MvPolynomial.aeval P₀) = gD'C₁.comp (Ideal.Quotient.mkₐ A ID') := by
      ext k
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact hP₀ k
    exact AlgHom.congr_fun h1 p
  have hw_ex (k : Fin n) : ∃ w : R,
      MvPolynomial.aeval y (P₀ k) + (algebraMap A R b) ^ 4 * w =
        ψD (Ideal.Quotient.mk _ (X k)) := by
    have hdiff : Ideal.Quotient.mk IR (ψD (Ideal.Quotient.mk _ (X k)) -
        MvPolynomial.aeval y (P₀ k)) = 0 := by
      rw [map_sub, hψC₁_eval (P₀ k), hP₀ k, ← AlgHom.comp_apply, hD'C₁_comm, AlgHom.comp_apply,
        Ideal.Quotient.mkₐ_eq_mk]
      have hψD_eq : ψD' (Ideal.Quotient.mk ID' (X k)) = ψD (Ideal.Quotient.mk _ (X k)) := by
        rw [← hψD'_comp]; rfl
      rw [hψD_eq, sub_self]
    have hmem : ψD (Ideal.Quotient.mk _ (X k)) - MvPolynomial.aeval y (P₀ k) ∈
        Ideal.span {(algebraMap A R b) ^ 4} := hIR_span ▸ Ideal.Quotient.eq_zero_iff_mem.mp hdiff
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨w, by linear_combination -hw⟩
  choose w hw using hw_ex
  -- Step 4: Build `D₁ = A[U, Ξ] ⧸ (q_β(U) - b⁴ Ξ_β)` with `c = algebraMap A D₁ b`.
  let Var₁ := Fin n₁ ⊕ Fin m₁
  let Poly₁ := MvPolynomial Var₁ A
  let renU : MvPolynomial (Fin n₁) A →ₐ[A] Poly₁ := MvPolynomial.rename Sum.inl
  let Q : Fin m₁ → Poly₁ := fun β ↦ renU (q β) - MvPolynomial.C (b ^ 4) * X (Sum.inr β)
  let col₁ : Fin m₁ → Var₁ := Sum.inl ∘ col
  have hcol₁ : Function.Injective col₁ := Sum.inl_injective.comp hcol
  let I₁ : Ideal Poly₁ := Ideal.span (Set.range Q)
  let D₁ := Poly₁ ⧸ I₁
  let val₁ : Var₁ → R := Sum.elim y ξ
  have hval₁_renU (p : MvPolynomial (Fin n₁) A) :
      MvPolynomial.aeval val₁ (renU p) = MvPolynomial.aeval y p := by
    have hcomp1 : (MvPolynomial.aeval val₁).comp renU = MvPolynomial.aeval y := by
      ext α; simp [renU, val₁]
    exact AlgHom.congr_fun hcomp1 p
  have hψ₁_ker : I₁ ≤ RingHom.ker (MvPolynomial.aeval val₁).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨β, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only [Q]
    rw [map_sub, map_mul, hval₁_renU, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X]
    dsimp only [val₁, Sum.elim_inr]
    rw [hξ β, sub_self]
  let ψ₁D : D₁ →ₐ[A] R :=
    Ideal.Quotient.liftₐ I₁ (MvPolynomial.aeval val₁) fun p hp ↦ hψ₁_ker hp
  let c : D₁ := algebraMap A D₁ b
  have hψ₁_c : ψ₁D c = ψD (Ideal.Quotient.mk _ h) := by
    rw [hψD_h, AlgHom.commutes]
  -- Step 5: Smoothness of `(D₁)_{Δ₁}` and `(D₁)_c`, and `⟨ψ₁D Δ₁, ψ₁D c⟩ = (1)`.
  let J₁ : Matrix (Fin m₁) (Fin m₁) Poly₁ :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (col₁ j) (Q i)
  let Δ₁_poly : Poly₁ := J₁.det
  let Δ₁ : D₁ := Ideal.Quotient.mk I₁ Δ₁_poly
  have hD₁_Δ : Algebra.Smooth A (Localization.Away Δ₁) :=
    smooth_localizationAway_det_fintype Q col₁ hcol₁
  let Δ_q : MvPolynomial (Fin n₁) A :=
    Matrix.det (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i))
  have hΔ₁_eq : Δ₁_poly = renU Δ_q := by
    have hmat : J₁ = renU.toRingHom.mapMatrix
        (Matrix.of fun i j : Fin m₁ ↦ MvPolynomial.pderiv (col j) (q i)) := by
      ext i j
      simp only [J₁, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q, col₁, Function.comp_apply]
      dsimp only [renU]
      rw [map_sub, MvPolynomial.pderiv_rename Sum.inl_injective (col j) (q i),
        Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
        Pi.single_eq_of_ne (by simp), smul_zero, smul_zero, add_zero, sub_zero]
    change J₁.det = renU.toRingHom Δ_q
    rw [hmat, RingHom.map_det]
  have hD₁_c : Algebra.Smooth A (Localization.Away c) := by
    let PolyU := MvPolynomial (Fin n₁) A
    let cb : PolyU := MvPolynomial.C b
    let LU := Localization.Away cb
    have hLU_sm : Algebra.Smooth A LU :=
      Algebra.Smooth.comp A PolyU LU
    have hcb_u : IsUnit (algebraMap PolyU LU cb) := IsLocalization.Away.algebraMap_isUnit cb
    obtain ⟨cbInv, hcb_mul⟩ := hcb_u.exists_right_inv
    let valFwd : Var₁ → LU := Sum.elim
      (fun α ↦ algebraMap PolyU LU (X α))
      (fun β ↦ cbInv ^ 4 * algebraMap PolyU LU (q β))
    have hfwd_renU (p : PolyU) : MvPolynomial.aeval valFwd (renU p) = algebraMap PolyU LU p := by
      have h1 : (MvPolynomial.aeval valFwd).comp renU = IsScalarTower.toAlgHom A PolyU LU := by
        ext α
        change MvPolynomial.aeval valFwd (MvPolynomial.rename Sum.inl (X α)) =
          algebraMap PolyU LU (X α)
        rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]; rfl
      exact AlgHom.congr_fun h1 p
    have hfwd_ker : I₁ ≤ RingHom.ker (MvPolynomial.aeval valFwd).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h4 : algebraMap PolyU LU cb ^ 4 * cbInv ^ 4 = 1 := by
        rw [← mul_pow, hcb_mul, one_pow]
      dsimp only [Q]
      rw [map_sub, map_mul, hfwd_renU, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      dsimp only [valFwd, Sum.elim_inr]
      have hC_eq : algebraMap A LU (b ^ 4) = algebraMap PolyU LU cb ^ 4 := by
        rw [map_pow, IsScalarTower.algebraMap_apply A PolyU LU, MvPolynomial.algebraMap_eq]
      rw [hC_eq, ← mul_assoc, h4, one_mul, sub_self]
    let fwd₀ : D₁ →ₐ[A] LU :=
      Ideal.Quotient.liftₐ I₁ (MvPolynomial.aeval valFwd) fun p hp ↦ hfwd_ker hp
    have hfwd₀_u : IsUnit (fwd₀ c) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A PolyU LU, MvPolynomial.algebraMap_eq]
      exact hcb_u
    let fwd : Localization.Away c →ₐ[A] LU := IsLocalization.Away.liftAlgHom c hfwd₀_u
    let bwdPoly : PolyU →ₐ[A] Localization.Away c :=
      MvPolynomial.aeval (fun α : Fin n₁ ↦
        algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X (Sum.inl α))))
    have hbwd_u : IsUnit (bwdPoly cb) := by
      dsimp only [bwdPoly, cb]
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply A D₁ (Localization.Away c)]
      exact IsLocalization.Away.algebraMap_isUnit c
    let bwd : LU →ₐ[A] Localization.Away c := IsLocalization.Away.liftAlgHom cb hbwd_u
    have hfb : fwd.comp bwd = AlgHom.id A LU := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers cb)
      apply MvPolynomial.ringHom_ext
      · intro a
        change fwd (bwd (algebraMap PolyU LU (MvPolynomial.C a))) =
          algebraMap PolyU LU (MvPolynomial.C a)
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply A PolyU LU,
          AlgHom.commutes, AlgHom.commutes]
      · intro α
        change fwd (bwd (algebraMap PolyU LU (X α))) = algebraMap PolyU LU (X α)
        have h1 : bwd (algebraMap PolyU LU (X α)) = bwdPoly (X α) := IsLocalization.lift_eq _ _
        rw [h1]; dsimp only [bwdPoly]; rw [MvPolynomial.aeval_X]
        have h2 : fwd (algebraMap D₁ (Localization.Away c)
            (Ideal.Quotient.mk I₁ (X (Sum.inl α)))) =
            fwd₀ (Ideal.Quotient.mk I₁ (X (Sum.inl α))) := IsLocalization.lift_eq _ _
        rw [h2]
        change MvPolynomial.aeval valFwd (X (Sum.inl α)) = _
        simp [valFwd]
    have hbf : bwd.comp fwd = AlgHom.id A (Localization.Away c) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers c)
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change bwd (fwd (algebraMap D₁ (Localization.Away c) (algebraMap A D₁ a))) =
          algebraMap D₁ (Localization.Away c) (algebraMap A D₁ a)
        rw [← IsScalarTower.algebraMap_apply A D₁ (Localization.Away c),
          AlgHom.commutes, AlgHom.commutes]
      · intro v
        have hlift : fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))) =
            valFwd v := by
          have h1 : fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))) =
              fwd₀ (Ideal.Quotient.mk I₁ (X v)) := IsLocalization.lift_eq _ _
          rw [h1]
          change MvPolynomial.aeval valFwd (X v) = valFwd v
          exact MvPolynomial.aeval_X valFwd v
        change bwd (fwd (algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v)))) =
          algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (X v))
        rw [hlift]
        have hbwd_ren (p : PolyU) :
            bwd (algebraMap PolyU LU p) =
              algebraMap D₁ (Localization.Away c) (Ideal.Quotient.mk I₁ (renU p)) := by
          have h1 : bwd (algebraMap PolyU LU p) = bwdPoly p := IsLocalization.lift_eq _ _
          rw [h1]
          have hcomp2 : bwdPoly =
              (IsScalarTower.toAlgHom A D₁ (Localization.Away c)).comp
                ((Ideal.Quotient.mkₐ A I₁).comp renU) := by
            ext α
            change bwdPoly (X α) = algebraMap D₁ (Localization.Away c)
              (Ideal.Quotient.mk I₁ (MvPolynomial.rename Sum.inl (X α)))
            rw [MvPolynomial.rename_X]; exact MvPolynomial.aeval_X _ _
          exact AlgHom.congr_fun hcomp2 p
        have hbwd_cb : bwd (algebraMap PolyU LU cb) = algebraMap D₁ (Localization.Away c) c := by
          have h1 : bwd (algebraMap PolyU LU cb) = bwdPoly cb := IsLocalization.lift_eq _ _
          rw [h1]; dsimp only [bwdPoly, cb]
          rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply A D₁ (Localization.Away c)]
        have hbwd_inv : bwd cbInv * algebraMap D₁ (Localization.Away c) c = 1 := by
          rw [← hbwd_cb, ← map_mul, mul_comm cbInv, hcb_mul, map_one]
        cases v with
        | inl α =>
          dsimp only [valFwd, Sum.elim_inl]
          have h1 : bwd (algebraMap PolyU LU (X α)) = bwdPoly (X α) := IsLocalization.lift_eq _ _
          rw [h1]; dsimp only [bwdPoly]; rw [MvPolynomial.aeval_X]
        | inr β =>
          have hcu4 : IsUnit (algebraMap D₁ (Localization.Away c) c ^ 4) :=
            (IsLocalization.Away.algebraMap_isUnit c).pow 4
          apply hcu4.mul_left_cancel
          dsimp only [valFwd, Sum.elim_inr]
          rw [map_mul, map_pow, hbwd_ren, ← mul_assoc, ← mul_pow,
            mul_comm (algebraMap D₁ _ c) (bwd cbInv), hbwd_inv, one_pow, one_mul,
            ← map_pow, ← map_mul]
          congr 1
          have hQ0 : Ideal.Quotient.mk I₁ (Q β) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self β))
          have hQsub : Ideal.Quotient.mk I₁ (renU (q β)) -
              c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr β)) = 0 := by
            have hcb4 : Ideal.Quotient.mk I₁ (MvPolynomial.C (b ^ 4)) = c ^ 4 := by
              rw [← map_pow]; rfl
            simpa only [Q, map_sub, map_mul, hcb4] using hQ0
          exact sub_eq_zero.mp hQsub
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom bwd fwd hbf hfb)
  -- Helper: any `p ∈ A[U]` with `πC p = 0` gives `mk (renU p) ∈ Ideal.span {c ^ 4}` in `D₁`.
  have hker_mem_c4 (p : MvPolynomial (Fin n₁) A) (hp : πC p = 0) :
      ∃ v : D₁, Ideal.Quotient.mk I₁ (renU p) = c ^ 4 * v := by
    obtain ⟨t, ht⟩ := hπC_ker p hp
    have hq_mem : Ideal.Quotient.mk I₁ (renU (p - MvPolynomial.C (b ^ 4) * t)) ∈
        Ideal.span {c ^ 4} := by
      have hspan : Ideal.span (Set.range q) ≤
          (Ideal.span {c ^ 4}).comap ((Ideal.Quotient.mkₐ A I₁).comp renU).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨β, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        have hQ0 : Ideal.Quotient.mk I₁ (Q β) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self β))
        have heq : Ideal.Quotient.mk I₁ (renU (q β)) =
            c ^ 4 * Ideal.Quotient.mk I₁ (X (Sum.inr β)) := by
          apply sub_eq_zero.mp
          have hcb4 : Ideal.Quotient.mk I₁ (MvPolynomial.C (b ^ 4)) = c ^ 4 := by
            rw [← map_pow]; rfl
          simpa only [Q, map_sub, map_mul, hcb4] using hQ0
        rw [heq]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      exact hspan ht
    obtain ⟨v₁, hv₁⟩ := Ideal.mem_span_singleton.mp hq_mem
    refine ⟨v₁ + Ideal.Quotient.mk I₁ (renU t), ?_⟩
    have hC_eq : Ideal.Quotient.mk I₁ (renU (MvPolynomial.C (b ^ 4))) = c ^ 4 := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← map_pow]; rfl
    have hsub : Ideal.Quotient.mk I₁ (renU p) - c ^ 4 * Ideal.Quotient.mk I₁ (renU t) =
        c ^ 4 * v₁ := by
      simpa only [map_sub, map_mul, hC_eq] using hv₁
    linear_combination hsub
  have hΔ₁_unit : ∃ u v : R, u * ψ₁D Δ₁ + v * ψ₁D c = 1 := by
    have h1 : πC (u_q * Δ_q - 1) = 0 := by
      have hle : Ideal.span (Set.range q) ≤ RingHom.ker πC.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨β, rfl⟩
        change eC ((1 : A₀) ⊗ₜ[A] ePres (Ideal.Quotient.mk (Ideal.span (Set.range q)) (q β))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self β)),
          map_zero, TensorProduct.tmul_zero, map_zero]
      exact hle hu_q
    obtain ⟨v0, hv0⟩ := hker_mem_c4 _ h1
    refine ⟨ψ₁D (Ideal.Quotient.mk I₁ (renU u_q)), -(ψ₁D c ^ 3 * ψ₁D v0), ?_⟩
    have hv1 : ψ₁D (Ideal.Quotient.mk I₁ (renU u_q)) * ψ₁D Δ₁ - 1 = ψ₁D c ^ 4 * ψ₁D v0 := by
      have h2 := congrArg ψ₁D hv0
      simp only [map_sub, map_mul, map_one, map_pow] at h2
      simpa only [Δ₁, hΔ₁_eq] using h2
    linear_combination hv1
  -- Step 6: Verify `P`, `v_f`, `v_g`, `v_h`, `hann` and apply Elkik lifting from `D₁`.
  let P : Fin n → D₁ := fun k ↦ Ideal.Quotient.mk I₁ (renU (P₀ k))
  have hP_eval (p : MvPolynomial (Fin n) A) :
      MvPolynomial.aeval P p = Ideal.Quotient.mk I₁ (renU (MvPolynomial.aeval P₀ p)) := by
    have h1 : MvPolynomial.aeval P =
        ((Ideal.Quotient.mkₐ A I₁).comp renU).comp (MvPolynomial.aeval P₀) := by
      ext k; simp [P]
    exact AlgHom.congr_fun h1 p
  have hx_P (k : Fin n) : ψ₁D (P k) + (ψ₁D c) ^ 4 * w k = ψD (Ideal.Quotient.mk _ (X k)) := by
    have h1 : ψ₁D (P k) = MvPolynomial.aeval y (P₀ k) := hval₁_renU (P₀ k)
    rw [h1, hψ₁_c, hψD_h]
    exact hw k
  have hf_ex (j : Fin m) : ∃ v : D₁, MvPolynomial.aeval P (f j) = c ^ 4 * v := by
    rw [hP_eval (f j)]
    refine hker_mem_c4 _ ?_
    rw [hgD'_eval (f j), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl (Or.inl ⟨j, rfl⟩))), map_zero]
  choose v_f hf_P using hf_ex
  have hg_ex (l : Fin t) : ∃ v : D₁, MvPolynomial.aeval P (g l) = c ^ 4 * v := by
    rw [hP_eval (g l)]
    refine hker_mem_c4 _ ?_
    rw [hgD'_eval (g l), Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl (Or.inr ⟨l, rfl⟩))), map_zero]
  choose v_g hg_P using hg_ex
  have hh_ex : ∃ v : D₁, MvPolynomial.aeval P h = c + c ^ 4 * v := by
    have hker_h : πC (MvPolynomial.aeval P₀ h - MvPolynomial.C b) = 0 := by
      have hsub : MvPolynomial.aeval P₀ h - MvPolynomial.C b =
          MvPolynomial.aeval P₀ (h - MvPolynomial.C b) := by
        rw [map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hsub, hgD'_eval, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Or.inr rfl)), map_zero]
    obtain ⟨v_h, hv_h⟩ := hker_mem_c4 _ hker_h
    refine ⟨v_h, ?_⟩
    rw [hP_eval h]
    have hC_eq : Ideal.Quotient.mk I₁ (renU (MvPolynomial.C b)) = c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    have hsub : Ideal.Quotient.mk I₁ (renU (MvPolynomial.aeval P₀ h)) - c = c ^ 4 * v_h := by
      simpa only [map_sub, hC_eq] using hv_h
    linear_combination hsub
  obtain ⟨v_h, hh_P⟩ := hh_ex
  have hann : ∀ a : R, (ψ₁D c) ^ 2 * a = 0 → ψ₁D c * a = 0 := by
    intro a ha
    rw [hψ₁_c, hψD_h] at ha ⊢
    exact mul_eq_zero_of_sq_mul_eq_zero_of_isReduced b ha
  exact exists_smooth_factorization_of_elkik_D1 ψ₁D c Δ₁ hD₁_Δ hD₁_c hΔ₁_unit f g h H ψD
    hψ₁_c hJH hfg hDh_sm P w v_f v_g v_h hx_P hf_P hg_P hh_P hann

end BaseElkikLift

end Algebra
