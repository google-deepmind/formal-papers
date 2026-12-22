/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.Nonsingular

import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Smooth

/-!
# Nonsingularity of Affine Spaces, Spheres, Products, Components, and Plane Singularities

Nonsingularity and local Krull dimension of affine spaces, singletons, and real unit spheres,
products of Zariski-irreducible and nonsingular sets via the tensor-product decomposition of
coordinate rings, pairwise disjointness of Zariski-irreducible components of nonsingular algebraic
sets, and plane singularity witnesses (cuspidal cubic and coordinate cross), all proved under
standard Lean axioms.

## Main declarations

- `MvPolynomial.isNonsingularAt_univ`, `MvPolynomial.isNonsingular_univ`,
  `MvPolynomial.localKrullDim_univ`, `MvPolynomial.isNonsingularAt_singleton`,
  `MvPolynomial.isNonsingular_singleton`, `MvPolynomial.localKrullDim_singleton`
- `MvPolynomial.isNonsingular_unitSphereLocus`, `MvPolynomial.localKrullDim_unitSphereLocus`
- `MvPolynomial.IsZariskiIrreducible.zariskiProd`,
  `MvPolynomial.coordinateRingZariskiProdEquiv`,
  `MvPolynomial.coordinateRingZariskiProdEquiv_mk_rename_inl`,
  `MvPolynomial.coordinateRingZariskiProdEquiv_mk_rename_inr`,
  `MvPolynomial.IsNonsingularAt.zariskiProd`, `MvPolynomial.IsNonsingular.zariskiProd`
- `MvPolynomial.not_mem_inter_of_isNonsingularAt_of_isZariskiIrreducible_component`,
  `MvPolynomial.disjoint_of_isNonsingular_of_isZariskiIrreducible_component`
- `MvPolynomial.not_isNonsingularAt_cusp_zero`, `MvPolynomial.not_isNonsingular_cusp`,
  `MvPolynomial.isAlgebraicSet_coordCross`,
  `MvPolynomial.not_isNonsingularAt_coordCross_zero`,
  `MvPolynomial.not_isNonsingular_coordCross`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open Set

namespace MvPolynomial

/-! ### 1. Standard nonsingular spaces and unit spheres -/

section StandardSpacesAndSpheres

private lemma vanishingIdeal_univ_eq_bot {K σ : Type*} [Field K] [Infinite K] :
    vanishingIdeal K (univ : Set (σ → K)) = ⊥ := by
  have hpi : (univ : Set (σ → K)) = univ.pi fun _ : σ ↦ (univ : Set K) := by ext x; simp
  rw [hpi, vanishingIdeal_pi_eq_bot (k := K) (K := K) fun _ ↦ infinite_univ]

/-- Every point of affine space `univ : Set (σ → K)` (`[Infinite K]`, `[Finite σ]`) is nonsingular.
-/
theorem isNonsingularAt_univ {K σ : Type*} [Field K] [Infinite K] [Finite σ]
    (x : (univ : Set (σ → K))) : IsNonsingularAt K (univ : Set (σ → K)) x := by
  rw [isNonsingularAt_iff_isRegularLocalRing_quotient_localization]
  have hbot : (vanishingIdeal K (univ : Set (σ → K))).map
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) = ⊥ := by
    rw [vanishingIdeal_univ_eq_bot, Ideal.map_bot]
  have : IsRegularLocalRing (Localization.AtPrime (pointVanishingIdeal x.val)) :=
    IsRegularRing.isRegularLocalRing_localization (pointVanishingIdeal x.val)
  exact .of_ringEquiv ((RingEquiv.quotientBot _).symm.trans (Ideal.quotEquivOfEq hbot.symm))

/-- Affine space `univ : Set (σ → K)` is nonsingular over any infinite field `K` (`[Finite σ]`). -/
theorem isNonsingular_univ {K σ : Type*} [Field K] [Infinite K] [Finite σ] :
    IsNonsingular K (univ : Set (σ → K)) := fun x ↦ isNonsingularAt_univ x

/-- Affine space `univ : Set (σ → K)` has local Krull dimension `Fintype.card σ`. -/
theorem localKrullDim_univ {K σ : Type*} [Field K] [Infinite K] [Fintype σ]
    (x : (univ : Set (σ → K))) : localKrullDim K (univ : Set (σ → K)) x = Fintype.card σ := by
  have hbot : (vanishingIdeal K (univ : Set (σ → K))).map
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime (pointVanishingIdeal x.val))) = ⊥ := by
    rw [vanishingIdeal_univ_eq_bot, Ideal.map_bot]
  let e := coordStalkRingEquivQuotientLocalization (univ : Set (σ → K)) x
  have hdim :
      ringKrullDim (coordStalk K (univ : Set (σ → K)) x) = (Fintype.card σ : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e,
      ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hbot),
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      IsLocalization.AtPrime.ringKrullDim_eq_height (pointVanishingIdeal x.val)
        (Localization.AtPrime (pointVanishingIdeal x.val)),
      MvPolynomial.height_eq_natCard_of_isMaximal (k := K) (pointVanishingIdeal x.val),
      Nat.card_eq_fintype_card]; rfl
  rw [ringKrullDim_coordStalk_eq_localKrullDim] at hdim; exact_mod_cast hdim

private noncomputable def coordStalkEquivFieldOfSingleton {K σ : Type*} [Field K] (a : σ → K)
    (x : ({a} : Set (σ → K))) : K ≃+* coordStalk K ({a} : Set (σ → K)) x := by
  have hvan : vanishingIdeal K ({a} : Set (σ → K)) = pointVanishingIdeal x.val := by
    ext p; simp [mem_vanishingIdeal_iff, mem_pointVanishingIdeal_iff, aeval_eq_eval,
      mem_singleton_iff.mp x.property]
  have hker : coordMaximalIdeal K ({a} : Set (σ → K)) x = ⊥ := by
    ext q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [mk_mem_coordMaximalIdeal_iff, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hvan,
      mem_pointVanishingIdeal_iff]
  have hinj : Function.Injective (coordEval K ({a} : Set (σ → K)) x) := fun u v huv ↦
    sub_eq_zero.mp <| by
      rw [← Ideal.mem_bot, ← hker, mem_coordMaximalIdeal_iff, map_sub, huv, sub_self]
  let e₁ : CoordinateRing K ({a} : Set (σ → K)) ≃+* K :=
    (AlgEquiv.ofBijective (coordEval K ({a} : Set (σ → K)) x)
      ⟨hinj, coordEval_surjective K _ x⟩).toRingEquiv
  let e₂ : CoordinateRing K ({a} : Set (σ → K)) ≃+* coordStalk K ({a} : Set (σ → K)) x :=
    RingEquiv.ofBijective (algebraMap _ _) ⟨fun a₁ a₂ h ↦ by
      obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.eq_iff_exists
        (coordMaximalIdeal K ({a} : Set (σ → K)) x).primeCompl _).mp h
      have hsne : e₁ s ≠ 0 := fun h0 ↦ hs (by
        rw [e₁.injective (h0.trans (map_zero e₁).symm)]; exact Ideal.zero_mem _)
      exact e₁.injective (mul_left_cancel₀ hsne (by rw [← map_mul, ← map_mul, hs0])), fun z ↦ by
      obtain ⟨⟨r, ⟨s, hs⟩⟩, hz⟩ :=
        IsLocalization.mk'_surjective (coordMaximalIdeal K ({a} : Set (σ → K)) x).primeCompl z
      dsimp only at hz; subst hz
      have hsne : e₁ s ≠ 0 := fun h0 ↦ hs (by
        rw [e₁.injective (h0.trans (map_zero e₁).symm)]; exact Ideal.zero_mem _)
      refine ⟨r * e₁.symm (e₁ s)⁻¹, ?_⟩
      rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc]
      have hinv : e₁.symm (e₁ s)⁻¹ * s = 1 :=
        e₁.injective (by rw [map_mul, e₁.apply_symm_apply, inv_mul_cancel₀ hsne, map_one])
      change algebraMap _ _ (r * (e₁.symm (e₁ s)⁻¹ * s)) = _; rw [hinv, mul_one]⟩
  exact e₁.symm.trans e₂

/-- Every singleton `{a} : Set (σ → K)` is nonsingular at its unique point over any field `K`. -/
theorem isNonsingularAt_singleton {K σ : Type*} [Field K] (a : σ → K) (x : ({a} : Set (σ → K))) :
    IsNonsingularAt K ({a} : Set (σ → K)) x :=
  isNonsingularAt_iff_isRegularLocalRing_coordStalk.mpr
    (.of_ringEquiv (coordStalkEquivFieldOfSingleton a x))

/-- Every singleton `{a} : Set (σ → K)` is nonsingular over any field `K`. -/
theorem isNonsingular_singleton {K σ : Type*} [Field K] (a : σ → K) :
    IsNonsingular K ({a} : Set (σ → K)) := fun x ↦ isNonsingularAt_singleton a x

/-- Every singleton `{a} : Set (σ → K)` has local Krull dimension `0` over any field `K`. -/
theorem localKrullDim_singleton {K σ : Type*} [Field K] (a : σ → K) (x : ({a} : Set (σ → K))) :
    localKrullDim K ({a} : Set (σ → K)) x = 0 := by
  rw [localKrullDim_def, ← ringKrullDim_eq_of_ringEquiv (coordStalkEquivFieldOfSingleton a x),
    ringKrullDim_eq_zero_of_field]; simp

private lemma exists_stereo_biregular_chart (n : ℕ) (x : TauCeti.unitSphereLocus n) :
    ∃ (U : Set (Fin (n + 1) → ℝ)), IsZariskiOpenIn U (TauCeti.unitSphereLocus n) ∧ x.val ∈ U ∧
      ∃ (r : U → ↥(univ : Set (Fin n → ℝ))) (i : ↥(univ : Set (Fin n → ℝ)) → U),
        IsRegularMap r ∧ IsRegularMap i ∧ i ∘ r = id ∧ r ∘ i = id := by
  have hQ_ne : ∀ w : (univ : Set (Fin n → ℝ)),
      eval w.val ((∑ k : Fin n, X k ^ 2) + C (4 : ℝ)) ≠ 0 := fun w ↦ by
    have hnn : 0 ≤ ∑ k : Fin n, w.val k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [map_add, map_sum, map_pow, eval_X, eval_C]; linarith
  by_cases hN : x.val = TauCeti.northPoleVec n
  · let U := TauCeti.unitSphereLocus n \ {-TauCeti.northPoleVec n}
    have hxU : x.val ∈ U := ⟨x.property, fun h ↦ by
      have h0 := congrFun (hN.symm.trans (mem_singleton_iff.mp h)) 0
      simp only [Pi.neg_apply, TauCeti.northPoleVec_zero] at h0; norm_num at h0⟩
    let i : ↥(univ : Set (Fin n → ℝ)) → U := fun w ↦
      ⟨TauCeti.stereoSouthInv n w.val, ⟨TauCeti.stereoSouthInv_mem_unitSphereLocus n w.val,
        fun h ↦ TauCeti.stereoSouthInv_ne_neg_northPoleVec n w.val (mem_singleton_iff.mp h)⟩⟩
    let r : U → ↥(univ : Set (Fin n → ℝ)) := fun u ↦ ⟨TauCeti.stereoSouthFwd n u.val, mem_univ _⟩
    have hden : ∀ u : U, eval u.val (C (1 : ℝ) + X 0) ≠ 0 := fun u h0 ↦ u.property.2 <|
      mem_singleton_iff.mpr <|
          (TauCeti.eq_neg_northPoleVec_iff_of_mem_unitSphereLocus u.property.1).mpr
        (by simp only [map_add, eval_C, eval_X] at h0; linarith)
    refine ⟨U, ⟨{-TauCeti.northPoleVec n}, isAlgebraicSet_singleton _, rfl⟩, hxU, r, i, fun j ↦
      (IsRegularFunction.div_mvPolynomial (P := C (2 : ℝ) * X j.succ) hden).congr fun u ↦ by
        simp [r, TauCeti.stereoSouthFwd_apply], fun j ↦ Fin.cases
      ((IsRegularFunction.div_mvPolynomial (P := C (4 : ℝ) - ∑ k : Fin n, X k ^ 2) hQ_ne).congr
        fun w ↦ by simp [i, TauCeti.stereoSouthInv_zero, map_sub, map_add, map_sum, map_pow])
      (fun k ↦ (IsRegularFunction.div_mvPolynomial (P := C (4 : ℝ) * X k) hQ_ne).congr fun w ↦ by
        simp [i, TauCeti.stereoSouthInv_succ, map_add, map_sum, map_pow]) j,
      funext fun u ↦ Subtype.ext (TauCeti.stereoSouthInv_stereoSouthFwd u.property.1 fun h ↦
        u.property.2 (mem_singleton_iff.mpr h)),
      funext fun w ↦ Subtype.ext (TauCeti.stereoSouthFwd_stereoSouthInv n w.val)⟩
  · let U := TauCeti.unitSphereLocus n \ {TauCeti.northPoleVec n}
    let i : ↥(univ : Set (Fin n → ℝ)) → U := fun w ↦
      ⟨TauCeti.stereoNorthInv n w.val, ⟨TauCeti.stereoNorthInv_mem_unitSphereLocus n w.val,
        fun h ↦ TauCeti.stereoNorthInv_ne_northPoleVec n w.val (mem_singleton_iff.mp h)⟩⟩
    let r : U → ↥(univ : Set (Fin n → ℝ)) := fun u ↦ ⟨TauCeti.stereoNorthFwd n u.val, mem_univ _⟩
    have hden : ∀ u : U, eval u.val (C (1 : ℝ) - X 0) ≠ 0 := fun u h0 ↦ u.property.2 <|
      mem_singleton_iff.mpr <| (TauCeti.eq_northPoleVec_iff_of_mem_unitSphereLocus u.property.1).mpr
        (by simp only [map_sub, eval_C, eval_X, sub_eq_zero] at h0; exact h0.symm)
    refine ⟨U, ⟨{TauCeti.northPoleVec n}, isAlgebraicSet_singleton _, rfl⟩,
      ⟨x.property, fun h ↦ hN (mem_singleton_iff.mp h)⟩, r, i, fun j ↦
      (IsRegularFunction.div_mvPolynomial (P := C (2 : ℝ) * X j.succ) hden).congr fun u ↦ by
        simp [r, TauCeti.stereoNorthFwd_apply], fun j ↦ Fin.cases
      ((IsRegularFunction.div_mvPolynomial (P := (∑ k : Fin n, X k ^ 2) - C (4 : ℝ)) hQ_ne).congr
        fun w ↦ by simp [i, TauCeti.stereoNorthInv_zero, map_sub, map_add, map_sum, map_pow])
      (fun k ↦ (IsRegularFunction.div_mvPolynomial (P := C (4 : ℝ) * X k) hQ_ne).congr fun w ↦ by
        simp [i, TauCeti.stereoNorthInv_succ, map_add, map_sum, map_pow]) j,
      funext fun u ↦ Subtype.ext (TauCeti.stereoNorthInv_stereoNorthFwd u.property.1 fun h ↦
        u.property.2 (mem_singleton_iff.mpr h)),
      funext fun w ↦ Subtype.ext (TauCeti.stereoNorthFwd_stereoNorthInv n w.val)⟩

/-- Every real unit sphere `S^n = TauCeti.unitSphereLocus n` (`n : ℕ`) is nonsingular. -/
theorem isNonsingular_unitSphereLocus (n : ℕ) :
    IsNonsingular ℝ (TauCeti.unitSphereLocus n) := fun x ↦ by
  obtain ⟨_, hU, hxU, _, _, hr, hi, hir, hri⟩ := exists_stereo_biregular_chart n x
  exact (isNonsingularAt_iff_of_biregular_open hU (isZariskiOpenIn_self _) hr hi hir hri
    ⟨x.val, hxU⟩).mpr (isNonsingularAt_univ _)

/-- Every point on `S^n = TauCeti.unitSphereLocus n` (`n : ℕ`) has local Krull dimension `n`. -/
theorem localKrullDim_unitSphereLocus (n : ℕ) (x : TauCeti.unitSphereLocus n) :
    localKrullDim ℝ (TauCeti.unitSphereLocus n) x = n := by
  obtain ⟨_, hU, hxU, _, _, hr, hi, hir, hri⟩ := exists_stereo_biregular_chart n x
  simpa [localKrullDim_univ] using
    localKrullDim_eq_of_biregular_open hU (isZariskiOpenIn_self _) hr hi hir hri ⟨x.val, hxU⟩

end StandardSpacesAndSpheres

/-! ### 2. Products and disjointness of irreducible components -/

section ProductsAndComponents

/-- The product `zariskiProd X Y` of two Zariski-irreducible subsets is Zariski-irreducible. -/
theorem IsZariskiIrreducible.zariskiProd {K σ τ : Type*} [Field K]
    {X : Set (σ → K)} {Y : Set (τ → K)}
    (hX : IsZariskiIrreducible X) (hY : IsZariskiIrreducible Y) :
    IsZariskiIrreducible (MvPolynomial.zariskiProd X Y) := by
  refine ⟨zariskiProd_nonempty_iff.mpr ⟨hX.nonempty, hY.nonempty⟩, fun W₁ W₂ hW₁ hW₂ hsub ↦ ?_⟩
  have hsliceX (W : Set (σ ⊕ τ → K)) (hW : IsAlgebraicSet K W) (y : τ → K) :
      IsAlgebraicSet K ((fun x : σ → K ↦ Sum.elim x y) ⁻¹' W) := by
    rw [show (fun x : σ → K ↦ Sum.elim x y) =
        fun x j ↦ eval x (Sum.elim MvPolynomial.X (fun b ↦ C (y b)) j) by
      funext x j; cases j <;> simp]; exact hW.preimage_eval _
  have hsliceY (W : Set (σ ⊕ τ → K)) (hW : IsAlgebraicSet K W) (x : σ → K) :
      IsAlgebraicSet K ((fun y : τ → K ↦ Sum.elim x y) ⁻¹' W) := by
    rw [show (fun y : τ → K ↦ Sum.elim x y) =
        fun y j ↦ eval y (Sum.elim (fun a ↦ C (x a)) MvPolynomial.X j) by
      funext y j; cases j <;> simp]; exact hW.preimage_eval _
  let A₁ := ⋂ y ∈ Y, (fun x : σ → K ↦ Sum.elim x y) ⁻¹' W₁
  let A₂ := ⋂ y ∈ Y, (fun x : σ → K ↦ Sum.elim x y) ⁻¹' W₂
  have hXcov : X ⊆ A₁ ∪ A₂ := fun x hx ↦
    (hY.2 _ _ (hsliceY W₁ hW₁ x) (hsliceY W₂ hW₂ x)
      fun y hy ↦ hsub (sumElim_mem_zariskiProd_iff.mpr ⟨hx, hy⟩)).elim
      (fun h1 ↦ Or.inl (mem_biInter fun y hy ↦ h1 hy))
      (fun h2 ↦ Or.inr (mem_biInter fun y hy ↦ h2 hy))
  rcases hX.2 A₁ A₂ (IsAlgebraicSet.biInter fun y _ ↦ hsliceX W₁ hW₁ y)
      (IsAlgebraicSet.biInter fun y _ ↦ hsliceX W₂ hW₂ y) hXcov with h1 | h2
  · left; intro z hz
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from funext fun i ↦ by cases i <;> rfl]
    exact Set.mem_iInter₂.mp (h1 (mem_zariskiProd_iff.mp hz).1) _ (mem_zariskiProd_iff.mp hz).2
  · right; intro z hz
    rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from funext fun i ↦ by cases i <;> rfl]
    exact Set.mem_iInter₂.mp (h2 (mem_zariskiProd_iff.mp hz).1) _ (mem_zariskiProd_iff.mp hz).2

/-- Canonical `K`-algebra isomorphism
`CoordinateRing K (zariskiProd X Y) ≃ₐ[K] CoordinateRing K X ⊗[K] CoordinateRing K Y`. -/
noncomputable def coordinateRingZariskiProdEquiv {K σ τ : Type*} [Field K]
    (X : Set (σ → K)) (Y : Set (τ → K)) :
    CoordinateRing K (zariskiProd X Y) ≃ₐ[K] CoordinateRing K X ⊗[K] CoordinateRing K Y := by
  classical
  let RX := CoordinateRing K X; let RY := CoordinateRing K Y
  let mTensor := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (vanishingIdeal K X))
    (Ideal.Quotient.mkₐ K (vanishingIdeal K Y))
  let ψ : MvPolynomial (σ ⊕ τ) K →ₐ[K] RX ⊗[K] RY :=
    mTensor.comp (MvPolynomial.tensorEquivSum K σ τ K).symm.toAlgHom
  have hm_surj : Function.Surjective mTensor := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨p ⊗ₜ[K] q, rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂; exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]⟩
  have hψ_surj : Function.Surjective ψ :=
    hm_surj.comp (MvPolynomial.tensorEquivSum K σ τ K).symm.surjective
  let evL : RX →ₐ[K] (zariskiProd X Y → K) :=
    AlgHom.pi fun z ↦ coordEval K X ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩
  let evR : RY →ₐ[K] (zariskiProd X Y → K) :=
    AlgHom.pi fun z ↦ coordEval K Y ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩
  let ev : RX ⊗[K] RY →ₐ[K] (zariskiProd X Y → K) :=
    Algebra.TensorProduct.lift evL evR fun _ _ ↦ Commute.all _ _
  have hev_ψ (p : MvPolynomial (σ ⊕ τ) K) (z : zariskiProd X Y) : ev (ψ p) z = eval z.val p := by
    have hcomp : ev.comp ψ =
        AlgHom.pi fun z : zariskiProd X Y ↦ (aeval z.val : MvPolynomial (σ ⊕ τ) K →ₐ[K] K) := by
      apply MvPolynomial.algHom_ext; rintro (a | b) <;> ext z
      · have hs : (MvPolynomial.tensorEquivSum K σ τ K).symm (MvPolynomial.X (Sum.inl a)) =
            MvPolynomial.X a ⊗ₜ[K] 1 := by
          rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_X_tmul_one]
        simp only [AlgHom.comp_apply, ψ, AlgEquiv.coe_toAlgHom, hs, mTensor,
          Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, map_one, ev,
          Algebra.TensorProduct.lift_tmul, Pi.mul_apply, Pi.one_apply, mul_one, evL,
          AlgHom.pi_apply, aeval_X]
        exact (coordEval_mk K X _ _).trans (eval_X a)
      · have hs : (MvPolynomial.tensorEquivSum K σ τ K).symm (MvPolynomial.X (Sum.inr b)) =
            1 ⊗ₜ[K] MvPolynomial.X b := by
          rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_one_tmul_X]
        simp only [AlgHom.comp_apply, ψ, AlgEquiv.coe_toAlgHom, hs, mTensor,
          Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, map_one, ev,
          Algebra.TensorProduct.lift_tmul, Pi.mul_apply, Pi.one_apply, one_mul, evR,
          AlgHom.pi_apply, aeval_X]
        exact (coordEval_mk K Y _ _).trans (eval_X b)
    simpa [aeval_eq_eval] using congrFun (DFunLike.congr_fun hcomp p) z
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun t ht ↦ by
    let bY := Module.Basis.ofVectorSpace K RY
    let sliceY (x : X) : RX ⊗[K] RY →ₗ[K] RY :=
      (TensorProduct.lid K RY).toLinearMap ∘ₗ LinearMap.rTensor RY (coordEval K X x).toLinearMap
    have hsliceY_eval (x : X) (y : Y) (u : RX ⊗[K] RY) :
        coordEval K Y y (sliceY x u) =
          ev u ⟨Sum.elim x.val y.val, sumElim_mem_zariskiProd_iff.mpr ⟨x.property, y.property⟩⟩ :=
              by
      induction u using TensorProduct.inductionOn with
      | tmul a r => simp [sliceY, ev, evL, evR, Function.comp_def]
      | add _ _ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
    have hsliceY_zero (x : X) : sliceY x t = 0 := by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (sliceY x t)
      rw [← hq, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]; intro y hy
      rw [aeval_eq_eval, ← coordEval_mk K Y ⟨y, hy⟩ q, hq, hsliceY_eval x ⟨y, hy⟩ t, ht]; rfl
    let sliceX (i : Module.Basis.ofVectorSpaceIndex K RY) : RX ⊗[K] RY →ₗ[K] RX :=
      (TensorProduct.rid K RX).toLinearMap ∘ₗ LinearMap.lTensor RX (bY.coord i)
    have hsliceX_eval (i) (x : X) (u : RX ⊗[K] RY) :
        coordEval K X x (sliceX i u) = bY.coord i (sliceY x u) := by
      induction u using TensorProduct.inductionOn with
      | tmul a r => simp [sliceX, sliceY, mul_comm]
      | add _ _ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
    have hsliceX_zero (i) : sliceX i t = 0 := by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (sliceX i t)
      rw [← hp, Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]; intro x hx
      rw [aeval_eq_eval, ← coordEval_mk K X ⟨x, hx⟩ p, hp, hsliceX_eval i ⟨x, hx⟩ t,
        hsliceY_zero ⟨x, hx⟩, map_zero]
    have hrecon : ∀ u : RX ⊗[K] RY, ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K RY),
        (∀ i ∉ s, sliceX i u = 0) ∧ u = ∑ i ∈ s, sliceX i u ⊗ₜ[K] bY i := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul a r =>
        refine ⟨(bY.repr r).support, fun i hi ↦ ?_, ?_⟩
        · simp [sliceX, bY.coord_apply, Finsupp.notMem_support_iff.mp hi]
        · conv_lhs => rw [← bY.linearCombination_repr r]
          rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [sliceX, bY.coord_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add u₁ u₂ hu₁ hu₂ =>
        obtain ⟨s₁, hs₁, heq₁⟩ := hu₁; obtain ⟨s₂, hs₂, heq₂⟩ := hu₂
        refine ⟨s₁ ∪ s₂, fun i hi ↦ by
          rw [map_add, hs₁ i (fun h ↦ hi (Finset.mem_union_left _ h)),
            hs₂ i (fun h ↦ hi (Finset.mem_union_right _ h)), add_zero], ?_⟩
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [← Finset.sum_subset Finset.subset_union_left
              (fun i _ hi ↦ by rw [hs₁ i hi, TensorProduct.zero_tmul]),
          ← Finset.sum_subset Finset.subset_union_right
              (fun i _ hi ↦ by rw [hs₂ i hi, TensorProduct.zero_tmul]),
          ← heq₁, ← heq₂]
    obtain ⟨s, _, hts⟩ := hrecon t
    rw [hts]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hsliceX_zero i, TensorProduct.zero_tmul]
  have hle : vanishingIdeal K (zariskiProd X Y) ≤ RingHom.ker ψ.toRingHom := fun p hp ↦ by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    apply hev_inj; rw [map_zero]; funext z; rw [hev_ψ p z, ← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hp z.val z.property
  refine AlgEquiv.ofBijective (Ideal.Quotient.liftₐ (vanishingIdeal K (zariskiProd X Y)) ψ hle)
    ⟨fun a b hab ↦ ?_, fun t ↦ let ⟨p, hp⟩ := hψ_surj t; ⟨Ideal.Quotient.mk _ p, hp⟩⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.eq, mem_vanishingIdeal_iff]; intro z hz
  have h0 : ψ (p - q) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
  rw [aeval_eq_eval, ← hev_ψ (p - q) ⟨z, hz⟩, h0, map_zero]; rfl

/-- Action of `MvPolynomial.coordinateRingZariskiProdEquiv` on left-variable polynomial classes. -/
@[simp, grind =]
theorem coordinateRingZariskiProdEquiv_mk_rename_inl {K σ τ : Type*} [Field K]
    (X : Set (σ → K)) (Y : Set (τ → K)) (p : MvPolynomial σ K) :
    coordinateRingZariskiProdEquiv X Y
      (Ideal.Quotient.mk (vanishingIdeal K (zariskiProd X Y)) (rename Sum.inl p)) =
      Ideal.Quotient.mk (vanishingIdeal K X) p ⊗ₜ[K] 1 := by
  have hext : (MvPolynomial.tensorEquivSum K σ τ K).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft :
        MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⊗[K] MvPolynomial τ K) =
      rename Sum.inl :=
    MvPolynomial.algHom_ext fun i ↦ by simp [MvPolynomial.tensorEquivSum_X_tmul_one]
  have hren : (MvPolynomial.tensorEquivSum K σ τ K).symm (rename Sum.inl p) = p ⊗ₜ[K] 1 := by
    rw [AlgEquiv.symm_apply_eq]; exact (DFunLike.congr_fun hext p).symm
  change (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (vanishingIdeal K X))
    (Ideal.Quotient.mkₐ K (vanishingIdeal K Y)))
    ((MvPolynomial.tensorEquivSum K σ τ K).symm (rename Sum.inl p)) = _
  rw [hren]; rfl

/-- Action of `MvPolynomial.coordinateRingZariskiProdEquiv` on right-variable polynomial classes. -/
@[simp, grind =]
theorem coordinateRingZariskiProdEquiv_mk_rename_inr {K σ τ : Type*} [Field K]
    (X : Set (σ → K)) (Y : Set (τ → K)) (q : MvPolynomial τ K) :
    coordinateRingZariskiProdEquiv X Y
      (Ideal.Quotient.mk (vanishingIdeal K (zariskiProd X Y)) (rename Sum.inr q)) =
      1 ⊗ₜ[K] Ideal.Quotient.mk (vanishingIdeal K Y) q := by
  have hext : (MvPolynomial.tensorEquivSum K σ τ K).toAlgHom.comp
      (Algebra.TensorProduct.includeRight :
        MvPolynomial τ K →ₐ[K] MvPolynomial σ K ⊗[K] MvPolynomial τ K) =
      rename Sum.inr :=
    MvPolynomial.algHom_ext fun j ↦ by simp [MvPolynomial.tensorEquivSum_one_tmul_X]
  have hren : (MvPolynomial.tensorEquivSum K σ τ K).symm (rename Sum.inr q) = 1 ⊗ₜ[K] q := by
    rw [AlgEquiv.symm_apply_eq]; exact (DFunLike.congr_fun hext q).symm
  change (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (vanishingIdeal K X))
    (Ideal.Quotient.mkₐ K (vanishingIdeal K Y)))
    ((MvPolynomial.tensorEquivSum K σ τ K).symm (rename Sum.inr q)) = _
  rw [hren]; rfl

private lemma formallySmooth_of_tensor_localization
    {K R₁ R₂ S₁ S₂ C : Type*} [Field K] [CommRing R₁] [CommRing R₂] [CommRing S₁] [CommRing S₂]
    [CommRing C] [Algebra K R₁] [Algebra K R₂] [Algebra K S₁] [Algebra K S₂] [Algebra K C]
    [Algebra R₁ S₁] [Algebra R₂ S₂] [IsScalarTower K R₁ S₁] [IsScalarTower K R₂ S₂] [IsLocalRing C]
    (M₁ : Submonoid R₁) (M₂ : Submonoid R₂) (M₃ : Submonoid (R₁ ⊗[K] R₂))
    [IsLocalization M₁ S₁] [IsLocalization M₂ S₂]
    [Algebra.FormallySmooth K S₁] [Algebra.FormallySmooth K S₂]
    (φ : R₁ ⊗[K] R₂ →ₐ[K] C)
    (hφ_surj : ∀ c : C, ∃ r : R₁ ⊗[K] R₂, ∃ s : M₃, c * φ s.val = φ r)
    (hφ_eq0 : ∀ r : R₁ ⊗[K] R₂, φ r = 0 → ∃ t : M₃, t.val * r = 0)
    (hM₃ : ∀ s : M₃, IsUnit (φ s.val))
    (hM₁ : ∀ s : M₁, IsUnit ((φ.comp Algebra.TensorProduct.includeLeft).toRingHom s.val))
    (hM₂ : ∀ t : M₂, IsUnit ((φ.comp Algebra.TensorProduct.includeRight).toRingHom t.val)) :
    Algebra.FormallySmooth K C := by
  have : Algebra.FormallySmooth K (S₁ ⊗[K] S₂) := Algebra.FormallySmooth.comp K S₁ (S₁ ⊗[K] S₂)
  let ψ₁ : S₁ →ₐ[K] C :=
    { IsLocalization.lift (M := M₁) hM₁ with
      commutes' := fun c ↦ by
        change IsLocalization.lift hM₁ (algebraMap K S₁ c) = algebraMap K C c
        rw [IsScalarTower.algebraMap_apply K R₁ S₁, IsLocalization.lift_eq]
        exact (φ.comp Algebra.TensorProduct.includeLeft).commutes c }
  let ψ₂ : S₂ →ₐ[K] C :=
    { IsLocalization.lift (M := M₂) hM₂ with
      commutes' := fun c ↦ by
        change IsLocalization.lift hM₂ (algebraMap K S₂ c) = algebraMap K C c
        rw [IsScalarTower.algebraMap_apply K R₂ S₂, IsLocalization.lift_eq]
        exact (φ.comp Algebra.TensorProduct.includeRight).commutes c }
  let ψ : S₁ ⊗[K] S₂ →ₐ[K] C := Algebra.TensorProduct.lift ψ₁ ψ₂ fun _ _ ↦ Commute.all _ _
  let ι : R₁ ⊗[K] R₂ →ₐ[K] S₁ ⊗[K] S₂ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K R₁ S₁) (IsScalarTower.toAlgHom K R₂ S₂)
  have hψι : ψ.comp ι = φ := Algebra.TensorProduct.ext' fun a b ↦ by
    have h1 : ψ₁ (algebraMap R₁ S₁ a) = φ (a ⊗ₜ[K] 1) := IsLocalization.lift_eq hM₁ a
    have h2 : ψ₂ (algebraMap R₂ S₂ b) = φ (1 ⊗ₜ[K] b) := IsLocalization.lift_eq hM₂ b
    simp only [AlgHom.comp_apply, ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
      ψ, Algebra.TensorProduct.lift_tmul, h1, h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  let Q : Ideal (S₁ ⊗[K] S₂) := (IsLocalRing.maximalIdeal C).comap ψ.toRingHom
  have : Q.IsPrime := Ideal.IsPrime.comap ψ.toRingHom
  let _ : Algebra (S₁ ⊗[K] S₂) C := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (S₁ ⊗[K] S₂) C :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have hloc : IsLocalization Q.primeCompl C :=
      ⟨fun u ↦ IsLocalRing.notMem_maximalIdeal.mp u.property,
    fun c ↦ by
      obtain ⟨r, s, hc⟩ := hφ_surj c
      have hu : IsUnit (ψ (ι s.val)) := by rw [← AlgHom.comp_apply, hψι]; exact hM₃ s
      refine ⟨(ι r, ⟨ι s.val, fun hm ↦ (IsLocalRing.maximalIdeal.isMaximal C).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hm hu)⟩), ?_⟩
      change c * ψ (ι s.val) =
          ψ (ι r); rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hψι]; exact hc,
    fun {w₁ w₂} hw ↦ by
      have hsub0 : ψ (w₁ - w₂) = 0 := by rw [map_sub, show ψ w₁ = ψ w₂ from hw, sub_self]
      have hclear (w : S₁ ⊗[K] S₂) : ∃ (s₁ : M₁) (s₂ : M₂) (r : R₁ ⊗[K] R₂),
          ι (s₁.val ⊗ₜ[K] s₂.val) * w = ι r := by
        induction w using TensorProduct.inductionOn with
        | tmul a b =>
          obtain ⟨⟨a₀, s₁⟩, ha⟩ := IsLocalization.mk'_surjective M₁ a
          obtain ⟨⟨b₀, s₂⟩, hb⟩ := IsLocalization.mk'_surjective M₂ b
          dsimp only at ha hb; refine ⟨s₁, s₂, a₀ ⊗ₜ[K] b₀, ?_⟩
          simp only [ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
            Algebra.TensorProduct.tmul_mul_tmul]
          rw [← ha, ← hb, IsLocalization.mk'_spec', IsLocalization.mk'_spec']
        | add _ _ hu₁ hu₂ =>
          obtain ⟨s₁, s₂, r₁, hr₁⟩ := hu₁; obtain ⟨t₁, t₂, r₂, hr₂⟩ := hu₂
          refine ⟨s₁ * t₁, s₂ * t₂, (t₁.val ⊗ₜ[K] t₂.val) * r₁ + (s₁.val ⊗ₜ[K] s₂.val) * r₂, ?_⟩
          have hfac : ((s₁ * t₁).val ⊗ₜ[K] (s₂ * t₂).val : R₁ ⊗[K] R₂) =
              (t₁.val ⊗ₜ[K] t₂.val) * (s₁.val ⊗ₜ[K] s₂.val) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
          rw [mul_add, map_add, map_mul, map_mul, ← hr₁, ← hr₂, hfac, map_mul]; ring
      obtain ⟨s₁, s₂, r, hr⟩ := hclear (w₁ - w₂)
      obtain ⟨t, htr0⟩ :=
        hφ_eq0 r (by rw [← hψι, AlgHom.comp_apply, ← hr, map_mul, hsub0, mul_zero])
      let u : S₁ ⊗[K] S₂ := ι (t.val * (s₁.val ⊗ₜ[K] s₂.val))
      have hu : IsUnit (ψ u) := by
        rw [show ψ u = φ (t.val * (s₁.val ⊗ₜ[K] s₂.val)) from by rw [← hψι]; rfl, map_mul,
          show (s₁.val ⊗ₜ[K] s₂.val : R₁ ⊗[K] R₂) = (s₁.val ⊗ₜ[K] 1) * (1 ⊗ₜ[K] s₂.val) by
            simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul]
        exact (hM₃ t).mul ((hM₁ s₁).mul (hM₂ s₂))
      refine ⟨⟨u, fun hm ↦ (IsLocalRing.maximalIdeal.isMaximal C).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hm hu)⟩, sub_eq_zero.mp ?_⟩
      rw [← mul_sub]; dsimp only [u]; rw [map_mul, mul_assoc, hr, ← map_mul, htr0, map_zero]⟩
  have : Algebra.FormallySmooth (S₁ ⊗[K] S₂) C :=
    Algebra.FormallySmooth.of_isLocalization Q.primeCompl
  exact Algebra.FormallySmooth.comp K (S₁ ⊗[K] S₂) C

/-- Pointwise nonsingularity of products (finite coordinate types). -/
theorem IsNonsingularAt.zariskiProd {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    {X : Set (σ → K)} {Y : Set (τ → K)} {x : X} {y : Y}
    (hx : IsNonsingularAt K X x) (hy : IsNonsingularAt K Y y) :
    IsNonsingularAt K (MvPolynomial.zariskiProd X Y)
      ⟨Sum.elim x.val y.val, sumElim_mem_zariskiProd_iff.mpr ⟨x.property, y.property⟩⟩ := by
  let z : MvPolynomial.zariskiProd X Y :=
    ⟨Sum.elim x.val y.val, sumElim_mem_zariskiProd_iff.mpr ⟨x.property, y.property⟩⟩
  have : IsRegularLocalRing (coordStalk K X x) :=
    isNonsingularAt_iff_isRegularLocalRing_coordStalk.mp hx
  have : IsRegularLocalRing (coordStalk K Y y) :=
    isNonsingularAt_iff_isRegularLocalRing_coordStalk.mp hy
  have : Algebra.FormallySmooth K (IsLocalRing.ResidueField (coordStalk K X x)) :=
    formallySmooth_residueField_coordStalk X x
  have : Algebra.FormallySmooth K (IsLocalRing.ResidueField (coordStalk K Y y)) :=
    formallySmooth_residueField_coordStalk Y y
  have : Algebra.FormallySmooth K (coordStalk K X x) := TauCeti.formallySmooth_of_isRegularLocalRing
  have : Algebra.FormallySmooth K (coordStalk K Y y) := TauCeti.formallySmooth_of_isRegularLocalRing
  let eProd := coordinateRingZariskiProdEquiv X Y
  let φ : CoordinateRing K X ⊗[K] CoordinateRing K Y →ₐ[K]
      coordStalk K (MvPolynomial.zariskiProd X Y) z :=
    (IsScalarTower.toAlgHom K (CoordinateRing K (MvPolynomial.zariskiProd X Y)) _).comp
      eProd.symm.toAlgHom
  have hcomp_eval : (coordEval K (MvPolynomial.zariskiProd X Y) z).comp eProd.symm.toAlgHom =
      Algebra.TensorProduct.lift (coordEval K X x) (coordEval K Y y) fun _ _ ↦ Commute.all _ _ := by
    apply Algebra.TensorProduct.ext'; intro a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmul : eProd (Ideal.Quotient.mk (vanishingIdeal K (MvPolynomial.zariskiProd X Y))
        (rename Sum.inl p * rename Sum.inr q)) =
        Ideal.Quotient.mk (vanishingIdeal K X) p ⊗ₜ[K]
          Ideal.Quotient.mk (vanishingIdeal K Y) q := by
      rw [map_mul, map_mul, coordinateRingZariskiProdEquiv_mk_rename_inl,
        coordinateRingZariskiProdEquiv_mk_rename_inr, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lift_tmul,
      ← hmul, AlgEquiv.symm_apply_apply]
    simp [z, eval_rename, Function.comp_def]
  let M₃ := (coordMaximalIdeal K (MvPolynomial.zariskiProd X Y) z).primeCompl.map eProd.toRingHom
  have hM₃_mem (s : M₃) : eProd.symm s.val ∈
      (coordMaximalIdeal K (MvPolynomial.zariskiProd X Y) z).primeCompl := by
    obtain ⟨t, ht, hts⟩ := s.property; rw [← hts]; simpa using ht
  have : Algebra.FormallySmooth K (coordStalk K (MvPolynomial.zariskiProd X Y) z) :=
    formallySmooth_of_tensor_localization
      (S₁ := coordStalk K X x) (S₂ := coordStalk K Y y)
      (coordMaximalIdeal K X x).primeCompl (coordMaximalIdeal K Y y).primeCompl M₃ φ
      (fun c ↦ by
        obtain ⟨⟨r, s⟩, hc⟩ := IsLocalization.mk'_surjective
          (coordMaximalIdeal K (MvPolynomial.zariskiProd X Y) z).primeCompl c
        dsimp only at hc; refine ⟨eProd r, ⟨eProd s.val, s.val, s.property, rfl⟩, ?_⟩
        change c * algebraMap _ _ (eProd.symm (eProd s.val)) = algebraMap _ _ (eProd.symm (eProd r))
        rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hc, mul_comm,
          IsLocalization.mk'_spec'])
      (fun r hr ↦ by
        obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff
          (coordMaximalIdeal K (MvPolynomial.zariskiProd X Y) z).primeCompl
          (coordStalk K (MvPolynomial.zariskiProd X Y) z) (eProd.symm r)).mp hr
        exact ⟨⟨eProd t.val, t.val, t.property, rfl⟩,
          eProd.symm.injective (by rw [map_mul, AlgEquiv.symm_apply_apply, map_zero]; exact ht)⟩)
      (fun s ↦ IsLocalization.map_units (M := (coordMaximalIdeal K _ z).primeCompl)
        (coordStalk K (MvPolynomial.zariskiProd X Y) z) ⟨eProd.symm s.val, hM₃_mem s⟩)
      (fun s ↦ IsLocalization.map_units (M := (coordMaximalIdeal K _ z).primeCompl)
        (coordStalk K (MvPolynomial.zariskiProd X Y) z) ⟨eProd.symm (s.val ⊗ₜ[K] 1), by
          have hev := DFunLike.congr_fun hcomp_eval (s.val ⊗ₜ[K] 1)
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lift_tmul,
            map_one, mul_one] at hev
          simpa [Ideal.primeCompl, hev] using s.property⟩)
      (fun t ↦ IsLocalization.map_units (M := (coordMaximalIdeal K _ z).primeCompl)
        (coordStalk K (MvPolynomial.zariskiProd X Y) z) ⟨eProd.symm (1 ⊗ₜ[K] t.val), by
          have hev := DFunLike.congr_fun hcomp_eval (1 ⊗ₜ[K] t.val)
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lift_tmul,
            map_one, one_mul] at hev
          simpa [Ideal.primeCompl, hev] using t.property⟩)
  have : IsRegularLocalRing (coordStalk K (MvPolynomial.zariskiProd X Y) z) :=
    TauCeti.IsRegularLocalRing.of_formallySmooth (R := K)
  exact isNonsingularAt_iff_isRegularLocalRing_coordStalk.mpr inferInstance

/-- The product `zariskiProd X Y` of two nonsingular subsets (`[Finite σ]`, `[Finite τ]`) is
nonsingular. -/
theorem IsNonsingular.zariskiProd {K σ τ : Type*} [Field K] [Finite σ] [Finite τ]
    {X : Set (σ → K)} {Y : Set (τ → K)} (hX : IsNonsingular K X) (hY : IsNonsingular K Y) :
    IsNonsingular K (MvPolynomial.zariskiProd X Y) := fun z ↦ by
  have hz := (hX ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩).zariskiProd
    (hY ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩)
  have heq : (⟨Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr),
      sumElim_mem_zariskiProd_iff.mpr (mem_zariskiProd_iff.mp z.property)⟩ :
      MvPolynomial.zariskiProd X Y) = z := Subtype.ext (funext fun i ↦ by cases i <;> rfl)
  rwa [heq] at hz

private lemma exists_finset_zariskiIrreducible_biUnion {K σ : Type*} [Field K] [Finite σ]
    {X : Set (σ → K)} (hX : IsAlgebraicSet K X) :
    ∃ S : Finset (Set (σ → K)),
      (∀ Z ∈ S, IsAlgebraicSet K Z ∧ IsZariskiIrreducible Z ∧ Z ⊆ X) ∧ X = ⋃ Z ∈ S, Z := by
  classical
  have hwf : WellFounded (fun I J : Ideal (MvPolynomial σ K) ↦ J < I) :=
    isNoetherian_iff.mp (inferInstance : IsNoetherianRing (MvPolynomial σ K))
  suffices h : ∀ (I : Ideal (MvPolynomial σ K)) (X : Set (σ → K)),
      IsAlgebraicSet K X → vanishingIdeal K X = I →
      ∃ S : Finset (Set (σ → K)),
        (∀ Z ∈ S, IsAlgebraicSet K Z ∧ IsZariskiIrreducible Z ∧ Z ⊆ X) ∧ X = ⋃ Z ∈ S, Z from
    h (vanishingIdeal K X) X hX rfl
  intro I
  induction I using hwf.induction with
  | h I ih =>
    intro X hX hI
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
    by_cases hirr : IsZariskiIrreducible X
    · exact ⟨{X}, fun Z hZ ↦ by rw [Finset.mem_singleton.mp hZ]; exact ⟨hX, hirr, Subset.rfl⟩,
        by simp⟩
    · rw [isZariskiIrreducible_def] at hirr; push Not at hirr
      obtain ⟨W₁, W₂, hW₁, hW₂, hcov, hnot₁, hnot₂⟩ := hirr hXne
      have hlt : ∀ {W : Set (σ → K)}, IsAlgebraicSet K W → ¬ X ⊆ W →
          I < vanishingIdeal K (X ∩ W) :=
        fun {W} hW hnot ↦ hI ▸ lt_of_le_of_ne (vanishingIdeal_anti_mono inter_subset_left)
          fun heq ↦ by
            have hXW : X = X ∩ W := calc
              X = zariskiClosure K X := hX.zariskiClosure_eq.symm
              _ = zariskiClosure K (X ∩ W) := by rw [zariskiClosure_def, heq, ← zariskiClosure_def]
              _ = X ∩ W := (hX.inter hW).zariskiClosure_eq
            rw [hXW] at hnot
            exact hnot inter_subset_right
      obtain ⟨S₁, hS₁, hU₁⟩ := ih _ (hlt hW₁ hnot₁) (X ∩ W₁) (hX.inter hW₁) rfl
      obtain ⟨S₂, hS₂, hU₂⟩ := ih _ (hlt hW₂ hnot₂) (X ∩ W₂) (hX.inter hW₂) rfl
      refine ⟨S₁ ∪ S₂, fun Z hZ ↦ (Finset.mem_union.mp hZ).elim
        (fun h ↦ ⟨(hS₁ Z h).1, (hS₁ Z h).2.1, (hS₁ Z h).2.2.trans inter_subset_left⟩)
        (fun h ↦ ⟨(hS₂ Z h).1, (hS₂ Z h).2.1, (hS₂ Z h).2.2.trans inter_subset_left⟩), ?_⟩
      have hXeq : X = X ∩ W₁ ∪ X ∩ W₂ := by
        ext x; exact ⟨fun hx ↦ (hcov hx).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
          fun hx ↦ hx.elim And.left And.left⟩
      rw [hXeq, hU₁, hU₂]; ext x; simp [or_and_right, exists_or]

private lemma exists_mem_subset_of_isZariskiIrreducible_subset_biUnion {K σ : Type*} [Field K]
    {Z : Set (σ → K)} (hZ : IsZariskiIrreducible Z) (S : Finset (Set (σ → K)))
    (hSalg : ∀ W ∈ S, IsAlgebraicSet K W) (hsub : Z ⊆ ⋃ W ∈ S, W) : ∃ W ∈ S, Z ⊆ W := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨z, hz⟩ := hZ.nonempty; simpa using hsub hz
  | insert A S _ ih =>
    have hSalg' : ∀ W ∈ S, IsAlgebraicSet K W := fun W hW ↦ hSalg W (Finset.mem_insert_of_mem hW)
    rcases hZ.2 A (⋃ W ∈ S, W) (hSalg A (Finset.mem_insert_self A S))
      (IsAlgebraicSet.biUnion (Finset.finite_toSet S) hSalg')
      (by simpa [Set.biUnion_insert] using hsub) with hZA | hZS
    · exact ⟨A, Finset.mem_insert_self A S, hZA⟩
    · obtain ⟨W, hWS, hZW⟩ := ih hSalg' hZS; exact ⟨W, Finset.mem_insert_of_mem hWS, hZW⟩

/-- No nonsingular point of an algebraic set `X ⊆ σ → K` (`[Finite σ]`) lies in two distinct
Zariski-irreducible components of `X`. -/
theorem not_mem_inter_of_isNonsingularAt_of_isZariskiIrreducible_component {K σ : Type*} [Field K]
    [Finite σ] {X Z₁ Z₂ : Set (σ → K)} (hX : IsAlgebraicSet K X)
    (hZ₁ : Maximal (fun Z : Set (σ → K) ↦ Z ⊆ X ∧ IsZariskiIrreducible Z) Z₁)
    (hZ₂ : Maximal (fun Z : Set (σ → K) ↦ Z ⊆ X ∧ IsZariskiIrreducible Z) Z₂)
    (hne : Z₁ ≠ Z₂) {x : σ → K} (hx₁ : x ∈ Z₁) (hx₂ : x ∈ Z₂) :
    ¬ IsNonsingularAt K X ⟨x, hZ₁.prop.1 hx₁⟩ := by
  classical
  intro hns
  have hxX : x ∈ X := hZ₁.prop.1 hx₁
  have hZ₁_alg : IsAlgebraicSet K Z₁ := isAlgebraicSet_iff_zariskiClosure_eq_self.mpr <|
    Subset.antisymm (hZ₁.le_of_ge
      ⟨(zariskiClosure_mono hZ₁.prop.1).trans hX.zariskiClosure_eq.subset,
        isZariskiIrreducible_zariskiClosure_iff.mpr hZ₁.prop.2⟩
      (subset_zariskiClosure Z₁)) (subset_zariskiClosure Z₁)
  obtain ⟨S, hS, hXeq⟩ := exists_finset_zariskiIrreducible_biUnion hX
  let S' := S.filter fun W ↦ ¬ W ⊆ Z₁; let Y₁ : Set (σ → K) := ⋃ W ∈ S', W
  have hY₁_alg : IsAlgebraicSet K Y₁ :=
    IsAlgebraicSet.biUnion (Finset.finite_toSet S') fun W hW ↦ (hS W (Finset.mem_filter.mp hW).1).1
  have hX_split : X = Z₁ ∪ Y₁ := Subset.antisymm (fun w hw ↦ by
    obtain ⟨W, hWS, hwW⟩ := mem_iUnion₂.mp (hXeq ▸ hw)
    by_cases hWZ₁ : W ⊆ Z₁
    · exact Or.inl (hWZ₁ hwW)
    · exact Or.inr (mem_iUnion₂.mpr ⟨W, Finset.mem_filter.mpr ⟨hWS, hWZ₁⟩, hwW⟩))
    (union_subset hZ₁.prop.1 (iUnion₂_subset fun W hW ↦ (hS W (Finset.mem_filter.mp hW).1).2.2))
  have hnot_Z₁_Y₁ : ¬ Z₁ ⊆ Y₁ := fun hsub ↦ by
    obtain ⟨W, hWS', hZ₁W⟩ := exists_mem_subset_of_isZariskiIrreducible_subset_biUnion
      hZ₁.prop.2 S' (fun W hW ↦ (hS W (Finset.mem_filter.mp hW).1).1) hsub
    have hW := hS W (Finset.mem_filter.mp hWS').1
    exact (Finset.mem_filter.mp hWS').2 (hZ₁.le_of_ge ⟨hW.2.2, hW.2.1⟩ hZ₁W)
  have hnot_Z₂_Z₁ : ¬ Z₂ ⊆ Z₁ := fun hsub ↦ hne (Subset.antisymm (hZ₂.le_of_ge hZ₁.prop hsub) hsub)
  obtain ⟨p₁, hp₁Y₁, hp₁Z₁⟩ : ∃ p₁ ∈ vanishingIdeal K Y₁, p₁ ∉ vanishingIdeal K Z₁ := by
    by_contra hall; push Not at hall
    exact hnot_Z₁_Y₁ <| (subset_zariskiClosure (k := K) Z₁).trans <| by
      rw [zariskiClosure_def K, ← hY₁_alg.zariskiClosure_eq, zariskiClosure_def K]
      exact zeroLocus_anti_mono (k := K) (K := K) hall
  obtain ⟨p₂, hp₂Z₁, hp₂Z₂⟩ : ∃ p₂ ∈ vanishingIdeal K Z₁, p₂ ∉ vanishingIdeal K Z₂ := by
    by_contra hall; push Not at hall
    exact hnot_Z₂_Z₁ <| (subset_zariskiClosure (k := K) Z₂).trans <| by
      rw [zariskiClosure_def K, ← hZ₁_alg.zariskiClosure_eq, zariskiClosure_def K]
      exact zeroLocus_anti_mono (k := K) (K := K) hall
  have hmul_van : p₁ * p₂ ∈ vanishingIdeal K X := mem_vanishingIdeal_iff.mpr fun w hw ↦ by
    rw [aeval_eq_eval, map_mul]
    rcases (hX_split ▸ hw : w ∈ Z₁ ∪ Y₁) with hwZ₁ | hwY₁
    · rw [show eval w p₂ = 0 by simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hp₂Z₁ w hwZ₁,
        mul_zero]
    · rw [show eval w p₁ = 0 by simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hp₁Y₁ w hwY₁,
        zero_mul]
  let xX : X := ⟨x, hxX⟩
  have : IsDomain (coordStalk K X xX) := hns.isDomain_coordStalk
  have hprod0 : algebraMap (CoordinateRing K X) (coordStalk K X xX)
        (Ideal.Quotient.mk (vanishingIdeal K X) p₁) *
      algebraMap (CoordinateRing K X) (coordStalk K X xX)
        (Ideal.Quotient.mk (vanishingIdeal K X) p₂) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmul_van, map_zero]
  have hcontra : ∀ {Z : Set (σ → K)} {p : MvPolynomial σ K}, Z ⊆ X → IsZariskiIrreducible Z →
      x ∈ Z → p ∉ vanishingIdeal K Z →
      algebraMap (CoordinateRing K X) (coordStalk K X xX)
        (Ideal.Quotient.mk (vanishingIdeal K X) p) = 0 → False :=
    fun {Z p} hZX hZirr hxZ hpZ h0 ↦ by
      obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff
        (coordMaximalIdeal K X xX).primeCompl _ _).mp h0
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hqpX : q * p ∈ vanishingIdeal K X := Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [map_mul]; exact hs0)
      have hqZ : q ∈ vanishingIdeal K Z :=
        ((isZariskiIrreducible_iff_vanishingIdeal_isPrime.mp hZirr).mem_or_mem
          (vanishingIdeal_anti_mono hZX hqpX)).resolve_right hpZ
      exact (by simpa [Ideal.primeCompl] using hs : eval x q ≠ 0)
        (by simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hqZ x hxZ)
  exact (mul_eq_zero.mp hprod0).elim
    (hcontra hZ₁.prop.1 hZ₁.prop.2 hx₁ hp₁Z₁) (hcontra hZ₂.prop.1 hZ₂.prop.2 hx₂ hp₂Z₂)

/-- **Disjointness of irreducible components**: distinct Zariski-irreducible components of a
nonsingular algebraic set `X ⊆ σ → K` (`[Finite σ]`) are pairwise disjoint. -/
theorem disjoint_of_isNonsingular_of_isZariskiIrreducible_component {K σ : Type*} [Field K]
    [Finite σ] {X Z₁ Z₂ : Set (σ → K)} (hX : IsAlgebraicSet K X) (hns : IsNonsingular K X)
    (hZ₁ : Maximal (fun Z : Set (σ → K) ↦ Z ⊆ X ∧ IsZariskiIrreducible Z) Z₁)
    (hZ₂ : Maximal (fun Z : Set (σ → K) ↦ Z ⊆ X ∧ IsZariskiIrreducible Z) Z₂)
    (hne : Z₁ ≠ Z₂) : Disjoint Z₁ Z₂ :=
  Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    not_mem_inter_of_isNonsingularAt_of_isZariskiIrreducible_component hX hZ₁ hZ₂ hne hx₁ hx₂
      (hns ⟨x, hZ₁.prop.1 hx₁⟩)

end ProductsAndComponents

/-! ### 3. Plane singularity witnesses -/

section SingularityWitnesses

/-- **Singularity witness (plane cuspidal cubic)**: the origin lies on
`{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` and is singular there. -/
theorem not_isNonsingularAt_cusp_zero :
    ¬ IsNonsingularAt ℝ {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} ⟨0, by simp⟩ := by
  rw [isNonsingularAt_iff_isRegularLocalRing_quotient_localization]
  let C : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}
  let m0 := pointVanishingIdeal (0 : Fin 2 → ℝ); let A := Localization.AtPrime m0
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization m0
  have hvan_le_sq : vanishingIdeal ℝ C ≤ m0 ^ 2 := fun p hp ↦ by
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
      aeval ![Polynomial.X ^ 2, Polynomial.X ^ 3]
    have hφp_zero : φ p = 0 := Polynomial.eq_zero_of_infinite_isRoot (φ p) <|
      Set.infinite_univ.mono fun t _ ↦ by
        change Polynomial.eval t (φ p) = 0
        have hcomp : (Polynomial.evalRingHom t).comp φ.toRingHom =
            (eval ![t ^ 2, t ^ 3] : MvPolynomial (Fin 2) ℝ →+* ℝ) :=
          MvPolynomial.ringHom_ext (fun _ ↦ by simp [φ]) (fun i ↦ by fin_cases i <;> simp [φ])
        rw [show Polynomial.eval t (φ p) = eval ![t ^ 2, t ^ 3] p from RingHom.congr_fun hcomp p,
          ← aeval_eq_eval]
        exact mem_vanishingIdeal_iff.mp hp ![t ^ 2, t ^ 3] (by simp [C]; ring)
    have hdiv_m0 : ∀ q ∈ m0, (Polynomial.X : Polynomial ℝ) ^ 2 ∣ φ q := fun q hq ↦ by
      have hsp : q ∈ Ideal.span
          (Set.range fun i : Fin 2 ↦ X i - MvPolynomial.C ((0 : Fin 2 → ℝ) i)) := by
        rwa [← pointVanishingIdeal_eq_span_X_sub_C]
      refine Submodule.span_induction (p := fun q _ ↦ (Polynomial.X : Polynomial ℝ) ^ 2 ∣ φ q)
        (fun q hq ↦ ?_) (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact dvd_add h₁ h₂)
        (fun _ _ _ hq ↦ by rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right hq _) hsp
      rcases hq with ⟨i, rfl⟩; fin_cases i
      · simp [φ]
      · exact ⟨Polynomial.X, by simp [φ]; ring⟩
    have hdiv_sq : ∀ r ∈ m0 ^ 2, (Polynomial.X : Polynomial ℝ) ^ 4 ∣ φ r := fun r hr ↦ by
      rw [sq] at hr
      refine Submodule.mul_induction_on hr
        (fun a ha b hb ↦ by
          rw [map_mul, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
          exact mul_dvd_mul (hdiv_m0 a ha) (hdiv_m0 b hb))
        (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact dvd_add h₁ h₂)
    have hrem := sub_firstOrderTaylor_mem_pointVanishingIdeal_sq (0 : Fin 2 → ℝ) p
    have h0p : constantCoeff p = 0 := by
      simpa using mem_vanishingIdeal_iff.mp hp 0 (by simp [C])
    have htaylor : firstOrderTaylor (0 : Fin 2 → ℝ) p =
        MvPolynomial.C (eval 0 (pderiv 0 p)) * X 0 +
          MvPolynomial.C (eval 0 (pderiv 1 p)) * X 1 := by
      simp [firstOrderTaylor_def, Fin.sum_univ_two, h0p]
    have hdiv4 := hdiv_sq _ hrem
    rw [map_sub, hφp_zero, zero_sub, dvd_neg, htaylor] at hdiv4
    obtain ⟨w, hw⟩ := hdiv4
    have hlin : φ (MvPolynomial.C (eval 0 (pderiv 0 p)) * X 0 +
          MvPolynomial.C (eval 0 (pderiv 1 p)) * X 1) =
        Polynomial.C (eval 0 (pderiv 0 p)) * Polynomial.X ^ 2 +
          Polynomial.C (eval 0 (pderiv 1 p)) * Polynomial.X ^ 3 := by simp [φ]
    rw [hlin] at hw
    have ha0 : eval 0 (pderiv 0 p) = 0 := by
      have hc := congrArg (fun f : Polynomial ℝ ↦ f.coeff 2) hw
      simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', eval_zero] using hc
    have hb0 : eval 0 (pderiv 1 p) = 0 := by
      have hc := congrArg (fun f : Polynomial ℝ ↦ f.coeff 3) hw
      simpa [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', eval_zero] using hc
    have ht0 : firstOrderTaylor (0 : Fin 2 → ℝ) p = 0 := by rw [htaylor, ha0, hb0]; simp
    simpa [ht0] using hrem
  have hcusp_mem : (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) ∈ vanishingIdeal ℝ C :=
    mem_vanishingIdeal_iff.mpr fun z hz ↦ by simpa [C, aeval_eq_eval, sub_eq_zero] using hz
  have hcusp_ne0 : (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (eval ![0, 1]) h0
  have hbot : ⊥ < (vanishingIdeal ℝ C).map (algebraMap (MvPolynomial (Fin 2) ℝ) A) :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ hcusp_ne0 <| IsLocalization.injective A
      m0.primeCompl_le_nonZeroDivisors <|
      (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_map_of_mem _ hcusp_mem)).trans (map_zero _).symm
  have hsq : (vanishingIdeal ℝ C).map (algebraMap (MvPolynomial (Fin 2) ℝ) A) ≤
      IsLocalRing.maximalIdeal A ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.map_mono hvan_le_sq
  exact IsRegularLocalRing.not_isRegularLocalRing_quotient_of_le_sq hbot hsq

/-- The real plane cuspidal cubic `{z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3}` is not nonsingular. -/
theorem not_isNonsingular_cusp :
    ¬ IsNonsingular ℝ {z : Fin 2 → ℝ | z 1 ^ 2 = z 0 ^ 3} := fun h ↦
  not_isNonsingularAt_cusp_zero (h ⟨0, by simp⟩)

/-- The real plane coordinate cross `{z : Fin 2 → ℝ | z 0 * z 1 = 0}` is an algebraic set. -/
theorem isAlgebraicSet_coordCross : IsAlgebraicSet ℝ {z : Fin 2 → ℝ | z 0 * z 1 = 0} :=
  isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨X 0 * X 1, by ext z; simp⟩

/-- **Singularity witness (coordinate cross)**: the origin lies on
`{z : Fin 2 → ℝ | z 0 * z 1 = 0}` and is singular there. -/
theorem not_isNonsingularAt_coordCross_zero :
    ¬ IsNonsingularAt ℝ {z : Fin 2 → ℝ | z 0 * z 1 = 0} ⟨0, by simp⟩ := by
  let Kset : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z 0 * z 1 = 0}
  let x0 : Kset := ⟨0, by simp [Kset]⟩
  intro hns
  have : IsDomain (coordStalk ℝ Kset x0) := hns.isDomain_coordStalk
  have hmul_van : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ∈ vanishingIdeal ℝ Kset :=
    mem_vanishingIdeal_iff.mpr fun z hz ↦ by simpa [Kset, aeval_eq_eval] using hz
  have hprod0 : algebraMap (CoordinateRing ℝ Kset) (coordStalk ℝ Kset x0)
        (Ideal.Quotient.mk (vanishingIdeal ℝ Kset) (X 0)) *
      algebraMap (CoordinateRing ℝ Kset) (coordStalk ℝ Kset x0)
        (Ideal.Quotient.mk (vanishingIdeal ℝ Kset) (X 1)) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmul_van, map_zero]
  have haxis : ∀ (i : Fin 2),
      algebraMap (CoordinateRing ℝ Kset) (coordStalk ℝ Kset x0)
        (Ideal.Quotient.mk (vanishingIdeal ℝ Kset) (X i)) = 0 → False := fun i hi ↦ by
    obtain ⟨⟨s, hs⟩, hs0⟩ :=
      (IsLocalization.map_eq_zero_iff (coordMaximalIdeal ℝ Kset x0).primeCompl _ _).mp hi
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hqX : q * X i ∈ vanishingIdeal ℝ Kset :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hs0)
    let pt : ℝ → Fin 2 → ℝ := fun t j ↦ if j = i then t else 0
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
      aeval fun j : Fin 2 ↦ if j = i then Polynomial.X else 0
    have heval (t : ℝ) : Polynomial.eval t (φ q) = eval (pt t) q := by
      have hcomp : (Polynomial.evalRingHom t).comp φ.toRingHom =
          (eval (pt t) : MvPolynomial (Fin 2) ℝ →+* ℝ) :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp [φ])
          (fun j ↦ by by_cases hj : j = i <;> simp [φ, pt, hj])
      exact RingHom.congr_fun hcomp q
    have hφ0 : φ q = 0 := Polynomial.eq_zero_of_infinite_isRoot (φ q) <|
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℝ))).mono fun t ht ↦ by
        change Polynomial.eval t (φ q) = 0; rw [heval t]
        have hmem : pt t ∈ Kset := by fin_cases i <;> simp [Kset, pt]
        have hmul0 : eval (pt t) q * t = 0 := by
          simpa [aeval_eq_eval, map_mul, pt] using mem_vanishingIdeal_iff.mp hqX (pt t) hmem
        exact (mul_eq_zero.mp hmul0).resolve_right (fun h ↦ ht.2 (mem_singleton_iff.mpr h))
    have hq0 : eval 0 q = 0 := by
      rw [← (funext fun j ↦ by simp [pt] : pt 0 = 0), ← heval 0, hφ0, Polynomial.eval_zero]
    exact (by simpa [Ideal.primeCompl, x0] using hs : eval 0 q ≠ 0) hq0
  exact (mul_eq_zero.mp hprod0).elim (haxis 0) (haxis 1)

/-- The real plane coordinate cross `{z : Fin 2 → ℝ | z 0 * z 1 = 0}` is not nonsingular. -/
theorem not_isNonsingular_coordCross :
    ¬ IsNonsingular ℝ {z : Fin 2 → ℝ | z 0 * z 1 = 0} := fun h ↦
  not_isNonsingularAt_coordCross_zero (h ⟨0, by simp⟩)

end SingularityWitnesses

end MvPolynomial
