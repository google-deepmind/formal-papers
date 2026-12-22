/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronElkik

/-!
# Square-Zero and Nilpotent Lifting of Smooth Factorization

Proves that for a flat algebra `A → R` and a finitely generated nilpotent ideal `I ⊆ A`, smooth
factorization modulo `I` (`Algebra.HasSmoothFactorization (A ⧸ I) (R ⧸ I R)`) lifts to `A → R`
(Stacks Tag 07G2).

## Main declarations

* `Algebra.hasSmoothFactorization_of_squareZero`: lifts `Algebra.HasSmoothFactorization` across a
  finitely generated square-zero ideal `I ⊆ A` for a flat `A`-algebra `R`.
* `Algebra.hasSmoothFactorization_of_isNilpotent`: lifts `Algebra.HasSmoothFactorization` across
  any finitely generated nilpotent ideal `I ⊆ A` (`I ^ k = ⊥`) for a flat `A`-algebra `R`.
-/

public section

open MvPolynomial TensorProduct KaehlerDifferential
open scoped KaehlerDifferential

universe u

namespace Algebra

/-! ### 1. Square-Zero and Nilpotent Lifting (Stacks Tag 07G2) -/

section SquareZeroLifting

/-- Helper for Square-Zero Lifting: given a smooth `A`-algebra `E₂`, a smooth `A`-algebra `E₃`
equipped with `k₂ : E₂ →ₐ[A] R`, `k₃ : E₃ →ₐ[A] R`, and `ψ : E₂ →ₐ[A] E₃` such that
`k₃ ∘ ψ ≡ k₂ (mod I R)` where `I` is finitely generated with `I ^ 2 = ⊥`, there is a polynomial
extension `E₄ = E₃[W]` with `k₄ : E₄ →ₐ[A] R` and `ψ' : E₂ →ₐ[A] E₄` such that `k₄ ∘ ψ' = k₂`
and `ψ' e - algebraMap E₃ E₄ (ψ e) ∈ I E₄` for all `e : E₂`. -/
private lemma exists_derivation_adjusted_lift {A R E₂ E₃ : Type u} [CommRing A] [CommRing R]
    [CommRing E₂] [CommRing E₃] [Algebra A R] [Algebra A E₂] [Algebra A E₃]
    [Algebra.Smooth A E₂] [Algebra.Smooth A E₃]
    {I : Ideal A} (hI_fg : I.FG) (hI_sq : I ^ 2 = ⊥)
    (k₂ : E₂ →ₐ[A] R) (k₃ : E₃ →ₐ[A] R) (ψ : E₂ →ₐ[A] E₃)
    (hagree : ∀ e : E₂, k₂ e - k₃ (ψ e) ∈ I.map (algebraMap A R)) :
    ∃ (E₄ : Type u) (_ : CommRing E₄) (_ : Algebra A E₄) (_ : Algebra E₃ E₄)
      (_ : IsScalarTower A E₃ E₄) (_ : Algebra.Smooth A E₄)
      (k₄ : E₄ →ₐ[A] R) (ψ' : E₂ →ₐ[A] E₄),
      k₄.comp ψ' = k₂ ∧
      ∀ e : E₂, ψ' e - algebraMap E₃ E₄ (ψ e) ∈ I.map (algebraMap A E₄) := by
  classical
  obtain ⟨aFin, haFin⟩ := hI_fg
  let t := Fintype.card aFin
  let ea : Fin t ≃ aFin := (Fintype.equivFin aFin).symm
  let a : Fin t → A := fun l ↦ (ea l : A)
  have ha_mem (l : Fin t) : a l ∈ I := by
    rw [← haFin]; exact Ideal.subset_span (ea l).property
  have ha_span : Ideal.span (Set.range a) = I := by
    rw [← haFin]
    congr 1; ext x
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (ea l).property, fun hx ↦ ⟨ea.symm ⟨x, hx⟩, by simp [a]⟩⟩
  -- View `I R` as an `E₂`-module via `k₂`. Since `(I R)^2 = 0`, `k₂ - k₃ ∘ ψ` is an `A`-derivation.
  let IR : Ideal R := I.map (algebraMap A R)
  have hIR_sq : IR ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hI_sq, Ideal.map_bot]
  have hIR_mul (x y : R) (hx : x ∈ IR) (hy : y ∈ IR) : x * y = 0 := by
    have hmem : x * y ∈ IR ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hx hy
    rw [hIR_sq, Ideal.mem_bot] at hmem
    exact hmem
  let : Algebra E₂ R := k₂.toRingHom.toAlgebra
  have : IsScalarTower A E₂ R := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap A R x = k₂ (algebraMap A E₂ x)
    exact (AlgHom.commutes k₂ x).symm
  let δ : Derivation A E₂ R :=
    { toFun := fun e ↦ k₂ e - k₃ (ψ e)
      map_add' := fun e₁ e₂ ↦ by simp only [map_add]; ring
      map_smul' := fun x e ↦ by
        simp only [Algebra.smul_def, map_mul, AlgHom.commutes, RingHom.id_apply]
        ring
      map_one_eq_zero' := by simp
      leibniz' := fun e₁ e₂ ↦ by
        have h0 : (k₂ e₁ - k₃ (ψ e₁)) * (k₂ e₂ - k₃ (ψ e₂)) = 0 :=
          hIR_mul _ _ (hagree e₁) (hagree e₂)
        change k₂ (e₁ * e₂) - k₃ (ψ (e₁ * e₂)) =
          k₂ e₁ * (k₂ e₂ - k₃ (ψ e₂)) + k₂ e₂ * (k₂ e₁ - k₃ (ψ e₁))
        rw [map_mul, map_mul, map_mul]
        linear_combination -h0 }
  -- Since `E₂` is smooth over `A`, `Ω[E₂⁄A]` is finitely generated projective: choose a split
  -- surjection `π : (Fin N → E₂) →ₗ[E₂] Ω[E₂⁄A]` with section `s`.
  obtain ⟨N, φE₂, hφE₂⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A E₂)
  let π : (Fin N → E₂) →ₗ[E₂] Ω[E₂⁄A] :=
    LinearMap.lsum E₂ (fun _ : Fin N ↦ E₂) E₂ fun u ↦
      LinearMap.toSpanSingleton E₂ Ω[E₂⁄A] (D A E₂ (φE₂ (X u)))
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, _root_.eq_top_iff]
    have hspan : Submodule.span E₂ (Set.range (fun u ↦ D A E₂ (φE₂ (X u)))) = ⊤ := by
      rw [_root_.eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨e, rfl⟩
      obtain ⟨p, rfl⟩ := hφE₂ e
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [show φE₂ (MvPolynomial.C c) = algebraMap A E₂ c from AlgHom.commutes φE₂ c,
          Derivation.map_algebraMap]
        exact Submodule.zero_mem _
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
      | mul_X p u hp =>
        rw [map_mul, Derivation.leibniz]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))
          (Submodule.smul_mem _ _ hp)
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact ⟨Pi.single u 1, by simp [π]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  -- For each `u : Fin N`, `δ (φE₂ (X u)) ∈ I R = Ideal.span (Set.range (algebraMap A R ∘ a))`.
  have hδ_rep (u : Fin N) : ∃ r : Fin t → R,
      δ (φE₂ (X u)) = ∑ l : Fin t, algebraMap A R (a l) * r l := by
    have hmem : δ (φE₂ (X u)) ∈ Ideal.span (Set.range (fun l : Fin t ↦ algebraMap A R (a l))) := by
      have : Ideal.span (Set.range (fun l : Fin t ↦ algebraMap A R (a l))) = IR := by
        dsimp [IR]
        rw [← ha_span, Ideal.map_span, ← Set.range_comp]; rfl
      rw [this]
      exact hagree (φE₂ (X u))
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact ⟨r, by simpa [mul_comm] using hr.symm⟩
  choose rVal hrVal using hδ_rep
  -- Adjoin variables `W : Fin N × Fin t` to `E₃`!
  let E₄ := MvPolynomial (Fin N × Fin t) E₃
  have : Algebra.Smooth E₃ E₄ := inferInstance
  have : Algebra.Smooth A E₄ := Algebra.Smooth.comp A E₃ E₄
  let k₄ : E₄ →ₐ[A] R :=
    { MvPolynomial.eval₂Hom k₃.toRingHom (fun p : Fin N × Fin t ↦ rVal p.1 p.2) with
      commutes' := fun x ↦ by
        change MvPolynomial.eval₂ k₃.toRingHom _ (MvPolynomial.C (algebraMap A E₃ x)) = _
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes k₃ x }
  -- View `E₄` as an `E₂`-module via `algebraMap E₃ E₄ ∘ ψ`.
  let ψ₀ : E₂ →ₐ[A] E₄ := (IsScalarTower.toAlgHom A E₃ E₄).comp ψ
  let : Algebra E₂ E₄ := ψ₀.toRingHom.toAlgebra
  have : IsScalarTower A E₂ E₄ := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap A E₄ x = ψ₀ (algebraMap A E₂ x)
    exact (AlgHom.commutes ψ₀ x).symm
  -- Build the `E₂`-linear map `ΔCoord` sending `u`-th coord to `∑ l, a l • X (u, l)`.
  let ΔCoord : (Fin N → E₂) →ₗ[E₂] E₄ :=
    LinearMap.lsum E₂ (fun _ : Fin N ↦ E₂) E₂ fun u ↦
      LinearMap.toSpanSingleton E₂ E₄
        (∑ l : Fin t, algebraMap A E₄ (a l) * MvPolynomial.X (u, l))
  have hΔCoord_single (u : Fin N) :
      ΔCoord (Pi.single u (1 : E₂)) =
        ∑ l : Fin t, algebraMap A E₄ (a l) * MvPolynomial.X (u, l) := by
    simp [ΔCoord, Pi.single_apply]
  let Dmap : Derivation A E₂ E₄ :=
    (ΔCoord.comp s).compDer (D A E₂)
  -- Check `Dmap e ∈ I E₄` for all `e : E₂`.
  let IE₄ : Ideal E₄ := I.map (algebraMap A E₄)
  have hIE₄_sq : IE₄ ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, hI_sq, Ideal.map_bot]
  have hDmap_mem (e : E₂) : Dmap e ∈ IE₄ := by
    have hcoord (v : Fin N → E₂) : ΔCoord v ∈ IE₄ := by
      have hv : v = ∑ u : Fin N, v u • Pi.single u (1 : E₂) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      refine Ideal.sum_mem _ fun u _ ↦ ?_
      rw [map_smul]
      change ψ₀ (v u) * (ΔCoord (Pi.single u 1)) ∈ IE₄
      refine Ideal.mul_mem_left _ _ ?_
      rw [hΔCoord_single u]
      exact Ideal.sum_mem _ fun l _ ↦
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha_mem l))
    exact hcoord (s (D A E₂ e))
  -- Check `k₄ (Dmap e) = δ e` for all `e : E₂`!
  have hk₄D : ∀ e : E₂, k₄ (Dmap e) = δ e := by
    have hlin : ∀ ω : Ω[E₂⁄A], k₄ (ΔCoord (s ω)) = δ.liftKaehlerDifferential ω := by
      intro ω
      have hkey : ∀ v : Fin N → E₂, k₄ (ΔCoord v) = δ.liftKaehlerDifferential (π v) := by
        intro v
        have hv : v = ∑ u : Fin N, v u • Pi.single u (1 : E₂) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ΔCoord.map_smul, π.map_smul, δ.liftKaehlerDifferential.map_smul]
        have hLHS : k₄ (ΔCoord (Pi.single u (1 : E₂))) = δ (φE₂ (X u)) := by
          rw [hΔCoord_single u, map_sum, hrVal u]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, AlgHom.commutes]
          congr 1
          exact MvPolynomial.eval₂_X _ _ _
        have hRHS : δ.liftKaehlerDifferential (π (Pi.single u (1 : E₂))) = δ (φE₂ (X u)) := by
          simp [π]
        rw [Algebra.smul_def, Algebra.smul_def]
        change k₄ (ψ₀ (v u) * ΔCoord (Pi.single u 1)) =
          k₂ (v u) * δ.liftKaehlerDifferential (π (Pi.single u 1))
        rw [map_mul, hLHS, hRHS]
        have hk₄ψ₀ : k₄ (ψ₀ (v u)) = k₃ (ψ (v u)) := by
          change MvPolynomial.eval₂ k₃.toRingHom _ (MvPolynomial.C (ψ (v u))) = _
          rw [MvPolynomial.eval₂_C]; rfl
        rw [hk₄ψ₀]
        have hdiff : (k₂ (v u) - k₃ (ψ (v u))) * δ (φE₂ (X u)) = 0 :=
          hIR_mul _ _ (hagree (v u)) (hagree (φE₂ (X u)))
        linear_combination -hdiff
      rw [hkey (s ω), show π (s ω) = ω from LinearMap.congr_fun hs ω]
    intro e
    simpa [Dmap] using hlin (D A E₂ e)
  -- Define `ψ' := ψ₀ + Dmap : E₂ →ₐ[A] E₄`!
  let ψ' : E₂ →ₐ[A] E₄ :=
    { toFun := fun e ↦ ψ₀ e + Dmap e
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by
        have h0 : Dmap e₁ * Dmap e₂ = 0 := by
          have hmem : Dmap e₁ * Dmap e₂ ∈ IE₄ ^ 2 := by
            rw [sq]; exact Ideal.mul_mem_mul (hDmap_mem e₁) (hDmap_mem e₂)
          rw [hIE₄_sq, Ideal.mem_bot] at hmem
          exact hmem
        simp only [map_mul, Derivation.leibniz]
        change ψ₀ e₁ * ψ₀ e₂ + (ψ₀ e₁ * Dmap e₂ + ψ₀ e₂ * Dmap e₁) =
          (ψ₀ e₁ + Dmap e₁) * (ψ₀ e₂ + Dmap e₂)
        linear_combination -h0
      map_zero' := by simp
      map_add' := fun e₁ e₂ ↦ by simp only [map_add]; ring
      commutes' := fun x ↦ by
        simp only [AlgHom.commutes, Derivation.map_algebraMap, add_zero] }
  refine ⟨E₄, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    k₄, ψ', ?_, ?_⟩
  · ext e
    change k₄ (ψ₀ e + Dmap e) = k₂ e
    rw [map_add, hk₄D]
    have hk₄ψ₀ : k₄ (ψ₀ e) = k₃ (ψ e) := by
      change MvPolynomial.eval₂ k₃.toRingHom _ (MvPolynomial.C (ψ e)) = _
      rw [MvPolynomial.eval₂_C]; rfl
    rw [hk₄ψ₀]
    change k₃ (ψ e) + (k₂ e - k₃ (ψ e)) = k₂ e
    ring
  · intro e
    change (ψ₀ e + Dmap e) - ψ₀ e ∈ IE₄
    rw [add_sub_cancel_left]
    exact hDmap_mem e

/-- Helper for Square-Zero Lifting: given `f₀ : B₀ →ₐ[A ⧸ I] R ⧸ I R` with `I ^ 2 = ⊥` and
`HasSmoothFactorization (A ⧸ I) (R ⧸ I R)`, produces a smooth `A`-algebra `E` with `kE : E →ₐ[A] R`
and a map `g₀ : B₀ →ₐ[A ⧸ I] E ⧸ I E` lifting the factorization modulo `I`. -/
private lemma exists_smooth_lift_mod_sqZero {A R B₀ : Type u} [CommRing A] [CommRing R]
    [CommRing B₀] [Algebra A R] {I : Ideal A} (hI_sq : I ^ 2 = ⊥)
    [Algebra (A ⧸ I) B₀] [Algebra.FinitePresentation (A ⧸ I) B₀]
    (hmod : HasSmoothFactorization (A ⧸ I) (R ⧸ I.map (algebraMap A R)))
    (f₀ : B₀ →ₐ[A ⧸ I] R ⧸ I.map (algebraMap A R)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (_ : Algebra.Smooth A E)
      (kE : E →ₐ[A] R) (g₀ : B₀ →ₐ[A ⧸ I] E ⧸ I.map (algebraMap A E)),
      ∀ b : B₀,
        Ideal.Quotient.liftₐ (I.map (algebraMap A E))
          ((Ideal.Quotient.mkₐ A (I.map (algebraMap A R))).comp kE)
          (fun x hx ↦ by
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
              Ideal.Quotient.eq_zero_iff_mem]
            have hle : Ideal.map kE.toRingHom (I.map (algebraMap A E)) ≤
                I.map (algebraMap A R) := by
              rw [Ideal.map_map, show kE.toRingHom.comp (algebraMap A E) = algebraMap A R from
                kE.comp_algebraMap]
            exact hle (Ideal.mem_map_of_mem _ hx)) (g₀ b) = f₀ b := by
  classical
  let A₀ := A ⧸ I
  let R₀ := R ⧸ I.map (algebraMap A R)
  obtain ⟨C₁, _, _, g₁, k₁, hC₁_sm, hkg₁⟩ := hmod B₀ f₀
  obtain ⟨C₀, _, _, g₂, k₀, hC₀_std, hk₀g₂⟩ := exists_isStandardSmooth_factorization k₁
  obtain ⟨E, _, _, hE_std, ⟨eE⟩⟩ :=
    Algebra.IsStandardSmooth.exists_tensorProduct_algEquiv_of_surjective A A₀ C₀
      Ideal.Quotient.mk_surjective
  have : Algebra.IsStandardSmooth A E := hE_std
  have hE_sm : Algebra.Smooth A E := inferInstance
  -- Lift `E → A₀ ⊗[A] E → C₀ → R₀` to `kE : E →ₐ[A] R` using `FormallySmooth.lift`.
  let φER₀ : E →ₐ[A] R₀ :=
    ((k₀.comp eE.toAlgHom).restrictScalars A).comp
      (Algebra.TensorProduct.includeRight (R := A) (A := A₀) (B := E))
  have hIR_nilp : IsNilpotent (I.map (algebraMap A R)) :=
    ⟨2, by rw [← Ideal.map_pow, hI_sq, Ideal.map_bot, Ideal.zero_eq_bot]⟩
  let kE : E →ₐ[A] R := Algebra.FormallySmooth.lift (I.map (algebraMap A R)) hIR_nilp φER₀
  -- Identify `A₀ ⊗[A] E ≃ₐ[A₀] E ⧸ I E` via `AlgHom`s.
  let E₀ := E ⧸ I.map (algebraMap A E)
  let qE : (A₀ ⊗[A] E) →ₐ[A₀] E₀ :=
    Algebra.TensorProduct.lift (Algebra.ofId A₀ E₀)
      { (Ideal.Quotient.mk (I.map (algebraMap A E))).toMonoidHom,
        (Ideal.Quotient.mk (I.map (algebraMap A E))).toAddMonoidHom with
        commutes' := fun a ↦ rfl }
      fun _ _ ↦ Commute.all _ _
  let g₀ : B₀ →ₐ[A₀] E₀ := qE.comp (eE.symm.toAlgHom.comp (g₂.comp g₁))
  refine ⟨E, inferInstance, inferInstance, hE_sm, kE, g₀, fun b ↦ ?_⟩
  -- Check that `E₀ → R₀` induced by `kE` agrees with `k₀ ∘ eE` on `A₀ ⊗[A] E`.
  let kE₀ : E₀ →ₐ[A] R₀ := Ideal.Quotient.liftₐ (I.map (algebraMap A E))
    ((Ideal.Quotient.mkₐ A (I.map (algebraMap A R))).comp kE) (fun x hx ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      have hle : Ideal.map kE.toRingHom (I.map (algebraMap A E)) ≤ I.map (algebraMap A R) := by
        rw [Ideal.map_map, show kE.toRingHom.comp (algebraMap A E) = algebraMap A R from
          kE.comp_algebraMap]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ hx)))
  have hkE₀qE : ∀ z : A₀ ⊗[A] E, kE₀ (qE z) = k₀ (eE z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a₀ e =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
      have ha : (Ideal.Quotient.mk I a : A₀) ⊗ₜ[A] e =
          algebraMap A A₀ a ⊗ₜ[A] e := rfl
      rw [ha]
      have hLHS : kE₀ (qE (algebraMap A A₀ a ⊗ₜ[A] e)) =
          algebraMap A R₀ a * Ideal.Quotient.mk (I.map (algebraMap A R)) (kE e) := by
        change kE₀ (algebraMap A₀ E₀ (algebraMap A A₀ a) * Ideal.Quotient.mk _ e) = _
        rw [map_mul, ← IsScalarTower.algebraMap_apply A A₀ E₀, AlgHom.commutes]
        rfl
      have hRHS : k₀ (eE (algebraMap A A₀ a ⊗ₜ[A] e)) =
          algebraMap A R₀ a * φER₀ e := by
        have h1 : (algebraMap A A₀ a) ⊗ₜ[A] e =
            algebraMap A₀ (A₀ ⊗[A] E) (algebraMap A A₀ a) * ((1 : A₀) ⊗ₜ[A] e) := by
          simp [Algebra.TensorProduct.algebraMap_apply]
        rw [h1, map_mul, map_mul, eE.commutes, k₀.commutes,
          ← IsScalarTower.algebraMap_apply A A₀ R₀]
        rfl
      rw [hLHS, hRHS, Algebra.FormallySmooth.mk_lift]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hb := hkE₀qE (eE.symm (g₂ (g₁ b)))
  rw [AlgEquiv.apply_symm_apply] at hb
  change kE₀ (g₀ b) = f₀ b
  rw [show g₀ b = qE (eE.symm (g₂ (g₁ b))) from rfl, hb]
  exact AlgHom.congr_fun
    (by rw [hk₀g₂, hkg₁] : (k₀.comp g₂).comp g₁ = f₀) b

/-- **Square-Zero Lifting of Smooth Factorization (Stacks Tag 07G2)**:
if `A → R` is flat and `I ⊆ A` is a finitely generated square-zero ideal, then smooth factorization
modulo `I` lifts to smooth factorization over `A`. -/
theorem hasSmoothFactorization_of_squareZero {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [Module.Flat A R] {I : Ideal A} (hI_fg : I.FG) (hI_sq : I ^ 2 = ⊥)
    (hmod : HasSmoothFactorization (A ⧸ I) (R ⧸ I.map (algebraMap A R))) :
    HasSmoothFactorization A R := by
  classical
  let A₀ := A ⧸ I
  let R₀ := R ⧸ I.map (algebraMap A R)
  obtain ⟨aFin, haFin⟩ := hI_fg
  have hI_fg' : I.FG := ⟨aFin, haFin⟩
  let t := Fintype.card aFin
  let ea : Fin t ≃ aFin := (Fintype.equivFin aFin).symm
  let a : Fin t → A := fun l ↦ (ea l : A)
  have ha_mem (l : Fin t) : a l ∈ I := by rw [← haFin]; exact Ideal.subset_span (ea l).property
  have ha_span : Ideal.span (Set.range a) = I := by
    rw [← haFin]; congr 1; ext x
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (ea l).property, fun hx ↦ ⟨ea.symm ⟨x, hx⟩, by simp [a]⟩⟩
  intro B _ _ _ f
  obtain ⟨n, m, h, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  let Bpres := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range h)
  let fP : Bpres →ₐ[A] R := f.comp eB.toAlgHom
  -- Step 1: Base-change `Bpres` to `A₀` and lift a smooth factorization modulo `I`.
  let h₀ : Fin m → MvPolynomial (Fin n) A₀ :=
    fun j ↦ MvPolynomial.map (Ideal.Quotient.mk I) (h j)
  let B₀ := MvPolynomial (Fin n) A₀ ⧸ Ideal.span (Set.range h₀)
  have : Algebra.FinitePresentation A₀ B₀ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range h₀))
  let f₀Poly : MvPolynomial (Fin n) A₀ →ₐ[A₀] R₀ :=
    MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk (I.map (algebraMap A R))
      (fP (Ideal.Quotient.mk _ (X i)))
  have hf₀_ker : Ideal.span (Set.range h₀) ≤ RingHom.ker f₀Poly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change MvPolynomial.aeval (R := A₀)
      (fun i ↦ Ideal.Quotient.mk _ (fP (Ideal.Quotient.mk _ (X i))))
      (MvPolynomial.map (algebraMap A A₀) (h j)) = 0
    rw [MvPolynomial.aeval_map_algebraMap]
    have h1 : MvPolynomial.aeval (R := A)
        (fun i ↦ Ideal.Quotient.mk (I.map (algebraMap A R)) (fP (Ideal.Quotient.mk _ (X i)))) =
        (Ideal.Quotient.mkₐ A (I.map (algebraMap A R))).comp
          (fP.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range h)))) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    rw [h1]
    change Ideal.Quotient.mk _ (fP (Ideal.Quotient.mk (Ideal.span (Set.range h)) (h j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range.mpr ⟨j, rfl⟩)),
      map_zero, map_zero]
  let f₀ : B₀ →ₐ[A₀] R₀ := Ideal.Quotient.liftₐ _ f₀Poly fun p hp ↦ hf₀_ker hp
  obtain ⟨E, _, _, _, kE, g₀, hg₀⟩ := exists_smooth_lift_mod_sqZero (B₀ := B₀) hI_sq hmod f₀
  -- Step 2: Lift images of `X i` from `E ⧸ I E` to `E`, then adjoin variables to match `fP`.
  have hz_ex (i : Fin n) : ∃ z : E,
      Ideal.Quotient.mk (I.map (algebraMap A E)) z = g₀ (Ideal.Quotient.mk _ (X i)) :=
    Ideal.Quotient.mk_surjective _
  choose z hz using hz_ex
  have hdiff_ex (i : Fin n) : ∃ u : Fin t → R,
      fP (Ideal.Quotient.mk _ (X i)) - kE (z i) = ∑ l : Fin t, algebraMap A R (a l) * u l := by
    have hmem : fP (Ideal.Quotient.mk _ (X i)) - kE (z i) ∈ I.map (algebraMap A R) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have h := hg₀ (Ideal.Quotient.mk _ (X i))
      rw [← hz i] at h
      change Ideal.Quotient.mk (I.map (algebraMap A R)) (kE (z i)) = f₀Poly (X i) at h
      simpa [f₀Poly] using h.symm
    have hspan : Ideal.span (Set.range (fun l : Fin t ↦ algebraMap A R (a l))) =
        I.map (algebraMap A R) := by
      rw [← ha_span, Ideal.map_span, ← Set.range_comp]; rfl
    rw [← hspan, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, by simpa [mul_comm] using hu.symm⟩
  choose uVal huVal using hdiff_ex
  let E₁ := MvPolynomial (Fin n × Fin t) E
  have : Algebra.Smooth E E₁ := inferInstance
  have : Algebra.Smooth A E₁ := Algebra.Smooth.comp A E E₁
  let kE₁ : E₁ →ₐ[A] R :=
    { MvPolynomial.eval₂Hom kE.toRingHom (fun p : Fin n × Fin t ↦ uVal p.1 p.2) with
      commutes' := fun x ↦ by
        change MvPolynomial.eval₂ kE.toRingHom _ (MvPolynomial.C (algebraMap A E x)) = _
        rw [MvPolynomial.eval₂_C]; exact AlgHom.commutes kE x }
  let z' : Fin n → E₁ := fun i ↦
    MvPolynomial.C (z i) + ∑ l : Fin t, algebraMap A E₁ (a l) * MvPolynomial.X (i, l)
  have hkE₁_z' (i : Fin n) : kE₁ (z' i) = fP (Ideal.Quotient.mk _ (X i)) := by
    simp only [z', map_add, map_sum, map_mul, AlgHom.commutes]
    have h1 : kE₁ (MvPolynomial.C (z i)) = kE (z i) := by
      change MvPolynomial.eval₂ kE.toRingHom _ (MvPolynomial.C (z i)) = kE (z i)
      rw [MvPolynomial.eval₂_C]; rfl
    have h2 (l : Fin t) : kE₁ (MvPolynomial.X (i, l)) = uVal i l := MvPolynomial.eval₂_X _ _ _
    simp_rw [h1, h2, ← huVal i]
    ring
  -- For each relation `h j`, `w j := aeval z' (h j) ∈ I E₁ ∩ ker kE₁`.
  let w : Fin m → E₁ := fun j ↦ MvPolynomial.aeval z' (h j)
  have hw_ker (j : Fin m) : kE₁ (w j) = 0 := by
    change kE₁ (MvPolynomial.aeval z' (h j)) = 0
    have hcomp : kE₁.comp (MvPolynomial.aeval z') =
        fP.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range h))) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hkE₁_z']
      rfl
    have := AlgHom.congr_fun hcomp (h j)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range.mpr ⟨j, rfl⟩)),
      map_zero] at this
    exact this
  have hw_mem (j : Fin m) : w j ∈ I.map (algebraMap A E₁) := by
    -- Modulo `I E₁`, `z' i ≡ C (z i)`, and `aeval z (h j) ∈ I E` since `g₀ (mk (h₀ j)) = 0`.
    have hmod_z (i : Fin n) : Ideal.Quotient.mk (I.map (algebraMap A E₁)) (z' i) =
        Ideal.Quotient.mk (I.map (algebraMap A E₁)) (MvPolynomial.C (z i)) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      simp only [z', add_sub_cancel_left]
      exact Ideal.sum_mem _ fun l _ ↦
        Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha_mem l))
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hq₁ : (Ideal.Quotient.mkₐ A (I.map (algebraMap A E₁))).comp (MvPolynomial.aeval z') =
        (Ideal.Quotient.mkₐ A (I.map (algebraMap A E₁))).comp
          ((IsScalarTower.toAlgHom A E E₁).comp (MvPolynomial.aeval z)) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      exact hmod_z i
    have := AlgHom.congr_fun hq₁ (h j)
    change Ideal.Quotient.mk _ (w j) = _ at this
    rw [this]
    change Ideal.Quotient.mk (I.map (algebraMap A E₁))
      (MvPolynomial.C (MvPolynomial.aeval z (h j))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hE_mem : MvPolynomial.aeval z (h j) ∈ I.map (algebraMap A E) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hqE : ∀ p : MvPolynomial (Fin n) A,
          Ideal.Quotient.mk (I.map (algebraMap A E)) (MvPolynomial.aeval z p) =
            g₀ (Ideal.Quotient.mk (Ideal.span (Set.range h₀))
              (MvPolynomial.map (Ideal.Quotient.mk I) p)) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C, MvPolynomial.map_C]
          change algebraMap A₀ (E ⧸ I.map (algebraMap A E)) (Ideal.Quotient.mk I c) =
            g₀ (algebraMap A₀ B₀ (Ideal.Quotient.mk I c))
          exact (AlgHom.commutes g₀ _).symm
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hp, hz]
      rw [hqE (h j)]
      change g₀ (Ideal.Quotient.mk (Ideal.span (Set.range h₀)) (h₀ j)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range.mpr ⟨j, rfl⟩)),
        map_zero]
    have hle : Ideal.map (MvPolynomial.C : E →+* E₁) (I.map (algebraMap A E)) ≤
        I.map (algebraMap A E₁) := by
      rw [Ideal.map_map]; rfl
    exact hle (Ideal.mem_map_of_mem _ hE_mem)
  -- Step 3: Write `w j = ∑ l, a l • eVal j l` and apply the equational criterion for flatness!
  have heVal_ex (j : Fin m) : ∃ e : Fin t → E₁,
      w j = ∑ l : Fin t, algebraMap A E₁ (a l) * e l := by
    have hspan : Ideal.span (Set.range (fun l : Fin t ↦ algebraMap A E₁ (a l))) =
        I.map (algebraMap A E₁) := by
      rw [← ha_span, Ideal.map_span, ← Set.range_comp]; rfl
    have hmem := hw_mem j
    rw [← hspan, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨e, he⟩ := hmem
    exact ⟨e, by simpa [mul_comm] using he.symm⟩
  choose eVal heVal using heVal_ex
  have htriv (j : Fin m) : Module.IsTrivialRelation a (fun l : Fin t ↦ kE₁ (eVal j l)) := by
    apply Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    have h0 := hw_ker j
    rw [heVal j, map_sum] at h0
    simpa [Algebra.smul_def, map_mul, AlgHom.commutes] using h0
  choose sCard cMat rMat hrMat hcMat using htriv
  -- Adjoin variables `V : Σ j : Fin m, Fin (sCard j)` to `E₁` to get smooth `E₂`!
  let E₂ := MvPolynomial (Σ j : Fin m, Fin (sCard j)) E₁
  have : Algebra.Smooth E₁ E₂ := inferInstance
  have : Algebra.Smooth A E₂ := Algebra.Smooth.comp A E₁ E₂
  let kE₂ : E₂ →ₐ[A] R :=
    { MvPolynomial.eval₂Hom kE₁.toRingHom
        (fun p : Σ j : Fin m, Fin (sCard j) ↦ rMat p.1 p.2) with
      commutes' := fun x ↦ by
        change MvPolynomial.eval₂ kE₁.toRingHom _ (MvPolynomial.C (algebraMap A E₁ x)) = _
        rw [MvPolynomial.eval₂_C]; exact AlgHom.commutes kE₁ x }
  let dVal (j : Fin m) (l : Fin t) : E₂ :=
    MvPolynomial.C (eVal j l) -
      ∑ ν : Fin (sCard j), algebraMap A E₂ (cMat j l ν) * MvPolynomial.X ⟨j, ν⟩
  have hd_ker (j : Fin m) (l : Fin t) : kE₂ (dVal j l) = 0 := by
    simp only [dVal, map_sub, map_sum, map_mul, AlgHom.commutes]
    have h1 : kE₂ (MvPolynomial.C (eVal j l)) = kE₁ (eVal j l) := by
      change MvPolynomial.eval₂ kE₁.toRingHom _ (MvPolynomial.C (eVal j l)) = _
      rw [MvPolynomial.eval₂_C]; rfl
    have h2 (ν : Fin (sCard j)) : kE₂ (MvPolynomial.X ⟨j, ν⟩) = rMat j ν :=
      MvPolynomial.eval₂_X _ _ _
    simp_rw [h1, h2, hrMat j l, Algebra.smul_def]
    exact sub_self _
  have hw_dVal (j : Fin m) : MvPolynomial.C (w j) =
      ∑ l : Fin t, algebraMap A E₂ (a l) * dVal j l := by
    simp only [dVal, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : ∑ l : Fin t, algebraMap A E₂ (a l) * MvPolynomial.C (eVal j l) =
        MvPolynomial.C (w j) := by
      rw [heVal j, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]; rfl
    have h2 : ∑ l : Fin t, ∑ ν : Fin (sCard j),
        algebraMap A E₂ (a l) * (algebraMap A E₂ (cMat j l ν) * MvPolynomial.X ⟨j, ν⟩) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have : ∑ l : Fin t, algebraMap A E₂ (a l) *
          (algebraMap A E₂ (cMat j l ν) * MvPolynomial.X ⟨j, ν⟩) =
          algebraMap A E₂ (∑ l : Fin t, a l * cMat j l ν) * MvPolynomial.X ⟨j, ν⟩ := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_assoc]
      rw [this, hcMat j ν, map_zero, zero_mul]
    rw [h1, h2, sub_zero]
  -- Step 4: Form the finitely presented `A₀`-algebra `D̄ := E₂ ⧸ (I E₂ + (dVal j l))` mapping to
  -- `R₀`, apply `hmod` a SECOND time, lift to smooth `E₃`, and lift `E₂ → E₃ ⧸ I E₃` to `E₂ → E₃`.
  let K₂ : Ideal E₂ :=
    I.map (algebraMap A E₂) ⊔ Ideal.span (Set.range fun p : Fin m × Fin t ↦ dVal p.1 p.2)
  let D₀ := E₂ ⧸ K₂
  have hK₂_le : I.map (algebraMap A E₂) ≤ K₂ := le_sup_left
  let : Algebra A₀ D₀ :=
    (Ideal.Quotient.lift I ((Ideal.Quotient.mk K₂).comp (algebraMap A E₂)) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hK₂_le (Ideal.mem_map_of_mem _ hx))).toAlgebra
  have : IsScalarTower A A₀ D₀ := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  have hD₀_fp : Algebra.FinitePresentation A₀ D₀ := by
    -- `D₀` is a quotient of `A₀ ⊗[A] E₂` (f.p. over `A₀`) by the finitely many `dVal j l`.
    have : Algebra.FinitePresentation A E₂ := inferInstance
    have : Algebra.FinitePresentation A₀ (A₀ ⊗[A] E₂) := inferInstance
    let qD : (A₀ ⊗[A] E₂) →ₐ[A₀] D₀ :=
      Algebra.TensorProduct.lift (Algebra.ofId A₀ D₀)
        { (Ideal.Quotient.mk K₂).toMonoidHom, (Ideal.Quotient.mk K₂).toAddMonoidHom with
          commutes' := fun x ↦ rfl }
        fun _ _ ↦ Commute.all _ _
    have hqD_surj : Function.Surjective qD := fun y ↦ by
      obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨1 ⊗ₜ[A] e, by simp [qD]⟩
    have hqD_ker : RingHom.ker qD.toRingHom =
        Ideal.span (Set.range fun p : Fin m × Fin t ↦ (1 : A₀) ⊗ₜ[A] dVal p.1 p.2) := by
      apply le_antisymm
      · intro z hz
        -- Write `z` in the form `1 ⊗ₜ e` since `A → A₀` is surjective!
        have hz_pure : ∀ w : A₀ ⊗[A] E₂, ∃ e : E₂, w = (1 : A₀) ⊗ₜ[A] e := by
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul a₀ e =>
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a₀
            refine ⟨algebraMap A E₂ x * e, ?_⟩
            have h1 : Ideal.Quotient.mk I x = x • (1 : A₀) := by
              rw [Algebra.smul_def, mul_one]; rfl
            rw [h1, TensorProduct.smul_tmul, Algebra.smul_def]
          | add z₁ z₂ h₁ h₂ =>
            obtain ⟨e₁, rfl⟩ := h₁
            obtain ⟨e₂, rfl⟩ := h₂
            exact ⟨e₁ + e₂, (TensorProduct.tmul_add _ _ _).symm⟩
        obtain ⟨e, rfl⟩ := hz_pure z
        have heK : e ∈ K₂ := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [qD] using hz)
        rw [Submodule.mem_sup] at heK
        obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := heK
        have h1 : (1 : A₀) ⊗ₜ[A] e₁ = 0 := by
          refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
            (fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add, hu, hv, add_zero])
            (fun r u _ hu ↦ by
              have : (1 : A₀) ⊗ₜ[A] (r • u) = ((1 : A₀) ⊗ₜ[A] r) * ((1 : A₀) ⊗ₜ[A] u) := by
                simp [Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul]
              rw [this, hu, mul_zero]) he₁
          obtain ⟨x, hx, rfl⟩ := hy
          have : (1 : A₀) ⊗ₜ[A] algebraMap A E₂ x = (Ideal.Quotient.mk I x) ⊗ₜ[A] (1 : E₂) := by
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            rfl
          rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
        rw [TensorProduct.tmul_add, h1, zero_add]
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [TensorProduct.tmul_add]; exact Ideal.add_mem _ hu hv)
          (fun r u _ hu ↦ by
            have : (1 : A₀) ⊗ₜ[A] (r • u) = ((1 : A₀) ⊗ₜ[A] r) * ((1 : A₀) ⊗ₜ[A] u) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul]
            rw [this]
            exact Ideal.mul_mem_left _ _ hu) he₂
        obtain ⟨p, rfl⟩ := hy
        exact Ideal.subset_span ⟨p, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨p, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          qD, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          ((le_sup_right : Ideal.span _ ≤ K₂) (Ideal.subset_span ⟨p, rfl⟩))
    have heq := Ideal.quotientKerAlgEquivOfSurjective hqD_surj
    have hker_fg : (RingHom.ker (qD : (A₀ ⊗[A] E₂) →+* D₀)).FG := by
      rw [← AlgHom.toRingHom_eq_coe, hqD_ker]
      exact Submodule.fg_span (Set.finite_range _)
    have : Algebra.FinitePresentation A₀
        ((A₀ ⊗[A] E₂) ⧸ RingHom.ker (qD : (A₀ ⊗[A] E₂) →+* D₀)) :=
      Algebra.FinitePresentation.quotient hker_fg
    exact Algebra.FinitePresentation.equiv heq
  let fD₀ : D₀ →ₐ[A₀] R₀ :=
    { Ideal.Quotient.lift K₂ ((Ideal.Quotient.mk (I.map (algebraMap A R))).comp kE₂.toRingHom)
        fun e he ↦ by
          rw [Submodule.mem_sup] at he
          obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
          simp only [RingHom.coe_comp, Function.comp_apply, map_add]
          have h1 : kE₂ e₁ ∈ I.map (algebraMap A R) := by
            have hle : Ideal.map kE₂.toRingHom (I.map (algebraMap A E₂)) ≤
                I.map (algebraMap A R) := by
              rw [Ideal.map_map, show kE₂.toRingHom.comp (algebraMap A E₂) = algebraMap A R from
                kE₂.comp_algebraMap]
            exact hle (Ideal.mem_map_of_mem _ he₁)
          have h2 : kE₂ e₂ = 0 := by
            refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
              (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
              (fun r u _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) he₂
            obtain ⟨p, rfl⟩ := hy
            exact hd_ker p.1 p.2
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h2, map_zero, add_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr h1 with
      commutes' := fun a₀ ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a₀
        change Ideal.Quotient.mk _ (kE₂ (algebraMap A E₂ x)) =
          algebraMap A₀ R₀ (Ideal.Quotient.mk I x)
        rw [AlgHom.commutes]; rfl }
  obtain ⟨E₃, _, _, _, kE₃, gD₀, hgD₀⟩ := exists_smooth_lift_mod_sqZero hI_sq hmod fD₀
  -- Lift `E₂ → D₀ → E₃ ⧸ I E₃` to `ψ : E₂ →ₐ[A] E₃` by formal smoothness of `E₂`!
  let φE₂E₃₀ : E₂ →ₐ[A] (E₃ ⧸ I.map (algebraMap A E₃)) :=
    (gD₀.restrictScalars A).comp (Ideal.Quotient.mkₐ A K₂)
  have hIE₃_nilp : IsNilpotent (I.map (algebraMap A E₃)) :=
    ⟨2, by rw [← Ideal.map_pow, hI_sq, Ideal.map_bot, Ideal.zero_eq_bot]⟩
  let ψ : E₂ →ₐ[A] E₃ := Algebra.FormallySmooth.lift (I.map (algebraMap A E₃)) hIE₃_nilp φE₂E₃₀
  have hagree (e : E₂) : kE₂ e - kE₃ (ψ e) ∈ I.map (algebraMap A R) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have h1 := hgD₀ (Ideal.Quotient.mk K₂ e)
    have h2 : Ideal.Quotient.mk (I.map (algebraMap A E₃)) (ψ e) = gD₀ (Ideal.Quotient.mk K₂ e) :=
      Algebra.FormallySmooth.mk_lift (I.map (algebraMap A E₃)) hIE₃_nilp φE₂E₃₀ e
    rw [← h2] at h1
    exact h1.symm
  -- Step 5: Adjust `ψ` by a derivation into `I E₄` so `k₄ ∘ ψ' = kE₂` EXACTLY!
  obtain ⟨E₄, _, _, _, _, _, k₄, ψ', hk₄ψ', hψ'_mod⟩ :=
    exists_derivation_adjusted_lift hI_fg' hI_sq kE₂ kE₃ ψ hagree
  -- Check that `ψ' (MvPolynomial.C (w j)) = 0` in `E₄`!
  have hψ'_w (j : Fin m) : ψ' (MvPolynomial.C (w j)) = 0 := by
    rw [hw_dVal j, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_mul, AlgHom.commutes]
    have hd_IE₃ : ψ (dVal j l) ∈ I.map (algebraMap A E₃) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,
        Algebra.FormallySmooth.mk_lift (I.map (algebraMap A E₃)) hIE₃_nilp φE₂E₃₀]
      have hd0 : Ideal.Quotient.mk K₂ (dVal j l) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
          ((le_sup_right : Ideal.span _ ≤ K₂) (Ideal.subset_span ⟨(j, l), rfl⟩))
      change gD₀ (Ideal.Quotient.mk K₂ (dVal j l)) = 0
      rw [hd0, map_zero]
    have hd_IE₄ : ψ' (dVal j l) ∈ I.map (algebraMap A E₄) := by
      have hsub := hψ'_mod (dVal j l)
      have hbase : algebraMap E₃ E₄ (ψ (dVal j l)) ∈ I.map (algebraMap A E₄) := by
        have hle : Ideal.map (algebraMap E₃ E₄) (I.map (algebraMap A E₃)) ≤
            I.map (algebraMap A E₄) := by
          rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A E₃ E₄]
        exact hle (Ideal.mem_map_of_mem _ hd_IE₃)
      simpa using Ideal.add_mem _ hsub hbase
    have hprod : algebraMap A E₄ (a l) * ψ' (dVal j l) ∈ (I.map (algebraMap A E₄)) ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha_mem l)) hd_IE₄
    rw [← Ideal.map_pow, hI_sq, Ideal.map_bot, Ideal.mem_bot] at hprod
    exact hprod
  -- Finally induce `g₄ : B →ₐ[A] E₄` sending `X i ↦ ψ' (C (z' i))`!
  let g₄Poly : MvPolynomial (Fin n) A →ₐ[A] E₄ :=
    MvPolynomial.aeval fun i ↦ ψ' (MvPolynomial.C (z' i))
  have hg₄_ker : Ideal.span (Set.range h) ≤ RingHom.ker g₄Poly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hcomp : g₄Poly =
        (ψ'.comp (IsScalarTower.toAlgHom A E₁ E₂)).comp (MvPolynomial.aeval z') := by
      ext i
      simp [g₄Poly]
      rfl
    rw [hcomp]
    exact hψ'_w j
  let g₄ : B →ₐ[A] E₄ :=
    (Ideal.Quotient.liftₐ _ g₄Poly fun p hp ↦ hg₄_ker hp).comp eB.symm.toAlgHom
  refine ⟨E₄, inferInstance, inferInstance, g₄, k₄, inferInstance, ?_⟩
  ext b
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eB.symm b)
  have hb : b = eB (Ideal.Quotient.mk _ p) := by rw [hp, AlgEquiv.apply_symm_apply]
  rw [hb]
  change k₄ ((Ideal.Quotient.liftₐ _ g₄Poly fun p hp ↦ hg₄_ker hp)
    (eB.symm (eB (Ideal.Quotient.mk _ p)))) = fP (Ideal.Quotient.mk _ p)
  rw [AlgEquiv.symm_apply_apply]
  change k₄ (g₄Poly p) = fP (Ideal.Quotient.mk _ p)
  have hcomp : k₄.comp g₄Poly = fP.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range h))) := by
    ext i
    simp only [AlgHom.comp_apply, g₄Poly, MvPolynomial.aeval_X]
    have hkE₂C : kE₂ (MvPolynomial.C (z' i)) = kE₁ (z' i) := by
      change MvPolynomial.eval₂ kE₁.toRingHom _ (MvPolynomial.C (z' i)) = _
      rw [MvPolynomial.eval₂_C]; rfl
    rw [show k₄ (ψ' (MvPolynomial.C (z' i))) = kE₂ (MvPolynomial.C (z' i)) from
      AlgHom.congr_fun hk₄ψ' _, hkE₂C, hkE₁_z']
    rfl
  exact AlgHom.congr_fun hcomp p

/-- **Nilpotent Lifting of Smooth Factorization**: if `A → R` is flat and `I ⊆ A` is finitely
generated with `I ^ k = ⊥`, then smooth factorization modulo `I` lifts to `A → R`. -/
theorem hasSmoothFactorization_of_isNilpotent {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] [Module.Flat A R] {I : Ideal A} (hI_fg : I.FG) {k : ℕ} (hI_nilp : I ^ k = ⊥)
    (hmod : HasSmoothFactorization (A ⧸ I) (R ⧸ I.map (algebraMap A R))) :
    HasSmoothFactorization A R := by
  induction k generalizing A R with
  | zero =>
    rw [pow_zero] at hI_nilp
    have hsubA : Subsingleton A := subsingleton_of_zero_eq_one <| by
      symm
      rw [← Ideal.mem_bot, ← hI_nilp, Ideal.one_eq_top]
      trivial
    have hsubR : Subsingleton R := (algebraMap A R).codomain_trivial
    have : Algebra.Smooth A R := inferInstance
    exact HasSmoothFactorization.of_smooth
  | succ k ih =>
    rcases k with _ | k
    · rw [pow_one] at hI_nilp
      subst hI_nilp
      let eA : A ≃ₐ[A] A ⧸ (⊥ : Ideal A) :=
        AlgEquiv.ofBijective (Ideal.Quotient.mkₐ A ⊥)
          ⟨fun a b hab ↦ by
              have h0 : Ideal.Quotient.mk (⊥ : Ideal A) (a - b) = 0 := by
                rw [map_sub, sub_eq_zero]; exact hab
              exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0),
            Ideal.Quotient.mk_surjective⟩
      let eR : R ≃ₐ[A] R ⧸ (⊥ : Ideal A).map (algebraMap A R) :=
        AlgEquiv.ofBijective (Ideal.Quotient.mkₐ A _)
          ⟨fun r₁ r₂ hr ↦ by
              have h0 :
                  Ideal.Quotient.mk ((⊥ : Ideal A).map (algebraMap A R)) (r₁ - r₂) = 0 := by
                rw [map_sub, sub_eq_zero]; exact hr
              have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
              rw [Ideal.map_bot, Ideal.mem_bot] at hmem
              exact sub_eq_zero.mp hmem,
            Ideal.Quotient.mk_surjective⟩
      -- Transfer `HasSmoothFactorization` across `A ≃ A⧸⊥` and `R ≃ R⧸⊥`.
      intro B _ _ _ f
      let : Algebra (A ⧸ (⊥ : Ideal A)) B :=
        (algebraMap A B |>.comp eA.symm.toRingHom).toAlgebra
      have hB_fp : Algebra.FinitePresentation (A ⧸ (⊥ : Ideal A)) B := by
        obtain ⟨n, m, h, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
        let ePoly : MvPolynomial (Fin n) A ≃+* MvPolynomial (Fin n) (A ⧸ (⊥ : Ideal A)) :=
          MvPolynomial.mapEquiv (Fin n) eA.toRingEquiv
        let h' : Fin m → MvPolynomial (Fin n) (A ⧸ (⊥ : Ideal A)) := fun j ↦ ePoly (h j)
        let B' := MvPolynomial (Fin n) (A ⧸ (⊥ : Ideal A)) ⧸ Ideal.span (Set.range h')
        have : Algebra.FinitePresentation (A ⧸ (⊥ : Ideal A)) B' :=
          Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range h'))
        let eqv : B' ≃ₐ[A ⧸ (⊥ : Ideal A)] B :=
          AlgEquiv.ofCommutes
            ((Ideal.quotientEquiv (Ideal.span (Set.range h)) (Ideal.span (Set.range h')) ePoly
              (by rw [Ideal.map_span, ← Set.range_comp]; rfl)).symm.trans eB.toRingEquiv)
            fun a₀ ↦ by
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
              have hC : ePoly.symm (MvPolynomial.C (Ideal.Quotient.mk ⊥ a)) =
                  MvPolynomial.C (eA.symm (Ideal.Quotient.mk ⊥ a)) := by
                simp [ePoly]
              change eB (Ideal.Quotient.mk _
                (ePoly.symm (MvPolynomial.C (Ideal.Quotient.mk ⊥ a)))) =
                algebraMap A B (eA.symm (Ideal.Quotient.mk ⊥ a))
              rw [hC]
              exact eB.commutes _
        exact Algebra.FinitePresentation.equiv (A := B') eqv
      let f' : B →ₐ[A ⧸ (⊥ : Ideal A)] (R ⧸ (⊥ : Ideal A).map (algebraMap A R)) :=
        { (eR.toRingHom.comp f.toRingHom) with
          commutes' := fun a₀ ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
            change Ideal.Quotient.mk _
              (f (algebraMap A B (eA.symm (Ideal.Quotient.mk ⊥ a)))) =
              algebraMap (A ⧸ (⊥ : Ideal A)) _ (Ideal.Quotient.mk ⊥ a)
            rw [AlgHom.commutes]
            have : eA.symm (Ideal.Quotient.mk ⊥ a) = a := eA.symm_apply_apply a
            rw [this]; rfl }
      obtain ⟨C, _, _, g, kC, hC_sm, hkg⟩ := hmod B f'
      let : Algebra A C :=
        ((algebraMap (A ⧸ (⊥ : Ideal A)) C).comp eA.toRingHom).toAlgebra
      have : Algebra.Smooth A C := by
        rw [← RingHom.smooth_algebraMap]
        exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective eA.bijective)
          (RingHom.smooth_algebraMap.mpr hC_sm)
      let gA : B →ₐ[A] C :=
        { g.toRingHom with
          commutes' := fun a ↦ by
            have h1 := AlgHom.commutes g (eA a)
            change g (algebraMap A B (eA.symm (eA a))) =
              algebraMap (A ⧸ (⊥ : Ideal A)) C (eA a) at h1
            rw [eA.symm_apply_apply] at h1
            exact h1 }
      let kA : C →ₐ[A] R :=
        { (eR.symm.toRingHom.comp kC.toRingHom) with
          commutes' := fun a ↦ by
            change eR.symm (kC (algebraMap (A ⧸ (⊥ : Ideal A)) C (eA a))) =
              algebraMap A R a
            rw [AlgHom.commutes]
            exact eR.symm_apply_apply (algebraMap A R a) }
      refine ⟨C, inferInstance, inferInstance, gA, kA, inferInstance, ?_⟩
      ext b
      change eR.symm (kC (g b)) = f b
      rw [show kC (g b) = f' b from AlgHom.congr_fun hkg b]
      exact eR.symm_apply_apply (f b)
    · -- Inductive step: `I ^ (k + 2) = ⊥`. Let `J := I ^ (k + 1)`; then `J ^ 2 = ⊥` and `J.FG`.
      let J : Ideal A := I ^ (k + 1)
      have hJ_fg : J.FG := Ideal.FG.pow hI_fg
      have hJ_sq : J ^ 2 = ⊥ := by
        rw [← pow_mul, eq_bot_iff, ← hI_nilp]
        exact Ideal.pow_le_pow_right (by omega)
      refine hasSmoothFactorization_of_squareZero hJ_fg hJ_sq ?_
      -- Now apply `ih` to `A' := A ⧸ J`, `R' := R ⧸ J R`, `I' := I.map (mk J)`!
      let A' := A ⧸ J
      let R' := R ⧸ J.map (algebraMap A R)
      let I' : Ideal A' := I.map (Ideal.Quotient.mk J)
      have hI'_fg : I'.FG := hI_fg.map _
      have hI'_nilp : I' ^ (k + 1) = ⊥ := by
        rw [← Ideal.map_pow]
        change J.map (Ideal.Quotient.mk J) = ⊥
        rw [Ideal.map_quotient_self]
      have hR'_flat : Module.Flat A' R' := by
        -- `R' ≃ₐ[A'] A' ⊗[A] R`, which is flat over `A'` as base change of flat `R` over `A`.
        let toLin : (A' ⊗[A] R) →ₗ[A'] R' := TensorProduct.AlgebraTensorModule.lift
          { toFun := fun a' ↦
              a' • (Ideal.Quotient.mkₐ A (J.map (algebraMap A R))).toLinearMap
            map_add' := fun x y ↦ by ext r; simp [add_smul]
            map_smul' := fun x y ↦ by ext r; simp [mul_smul] }
        let invRing : R' →+* (A' ⊗[A] R) := Ideal.Quotient.lift (J.map (algebraMap A R))
          ((Algebra.TensorProduct.includeRight (R := A) (A := A') (B := R)).toRingHom)
          fun r hr ↦ by
            refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
              (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
              (fun s u _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hr
            obtain ⟨x, hx, rfl⟩ := hy
            change (1 : A') ⊗ₜ[A] algebraMap A R x = 0
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            change (Ideal.Quotient.mk J x) ⊗ₜ[A] (1 : R) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
        have hleft : ∀ z : A' ⊗[A] R, invRing (toLin z) = z := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a' r =>
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a'
            have h1 : toLin (Ideal.Quotient.mk J x ⊗ₜ[A] r) =
                Ideal.Quotient.mk (J.map (algebraMap A R)) (algebraMap A R x * r) := by
              simp only [toLin, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
                AddHom.coe_mk, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
                Ideal.Quotient.mkₐ_eq_mk]
              rw [Algebra.smul_def]
              rfl
            rw [h1]
            change (1 : A') ⊗ₜ[A] (algebraMap A R x * r) = Ideal.Quotient.mk J x ⊗ₜ[A] r
            rw [← Algebra.smul_def, ← TensorProduct.smul_tmul,
              ← Algebra.algebraMap_eq_smul_one]
            rfl
          | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        have hright : ∀ r' : R', toLin (invRing r') = r' := by
          intro r'
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
          have h1 : invRing (Ideal.Quotient.mk (J.map (algebraMap A R)) r) =
              (1 : A') ⊗ₜ[A] r := rfl
          rw [h1]
          simp [toLin]
        let e : (A' ⊗[A] R) ≃ₗ[A'] R' :=
          { toLinearMap := toLin
            invFun := invRing
            left_inv := hleft
            right_inv := hright }
        exact Module.Flat.of_linearEquiv e.symm
      -- Identify `A' ⧸ I' ≃ A ⧸ I` and `R' ⧸ I' R' ≃ R ⧸ I R` via `DoubleQuot`.
      have hJI : J ≤ I := Ideal.pow_le_self (by omega)
      have hJIR : J.map (algebraMap A R) ≤ I.map (algebraMap A R) := Ideal.map_mono hJI
      have hI'R' : I'.map (algebraMap A' R') =
          (I.map (algebraMap A R)).map (Ideal.Quotient.mk (J.map (algebraMap A R))) := by
        rw [Ideal.map_map, Ideal.map_map]
        congr 1
      let eA' : (A' ⧸ I') ≃+* (A ⧸ I) :=
        (DoubleQuot.quotQuotEquivQuotSup J I).trans (Ideal.quotEquivOfEq (sup_eq_right.mpr hJI))
      let eR' : (R' ⧸ I'.map (algebraMap A' R')) ≃+* (R ⧸ I.map (algebraMap A R)) :=
        (Ideal.quotEquivOfEq hI'R').trans
          ((DoubleQuot.quotQuotEquivQuotSup (J.map (algebraMap A R))
            (I.map (algebraMap A R))).trans (Ideal.quotEquivOfEq (sup_eq_right.mpr hJIR)))
      refine ih hI'_fg hI'_nilp ?_
      -- Transport `hmod : HasSmoothFactorization (A ⧸ I) (R ⧸ I R)` along `(eA', eR')`.
      intro B' _ _ _ f'
      let : Algebra (A ⧸ I) B' :=
        ((algebraMap (A' ⧸ I') B').comp eA'.symm.toRingHom).toAlgebra
      have hB'_fp : Algebra.FinitePresentation (A ⧸ I) B' := by
        obtain ⟨n, m, h, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A' ⧸ I') (B := B')
        let ePoly : MvPolynomial (Fin n) (A' ⧸ I') ≃+* MvPolynomial (Fin n) (A ⧸ I) :=
          MvPolynomial.mapEquiv (Fin n) eA'
        let h' : Fin m → MvPolynomial (Fin n) (A ⧸ I) := fun j ↦ ePoly (h j)
        let B'' := MvPolynomial (Fin n) (A ⧸ I) ⧸ Ideal.span (Set.range h')
        have : Algebra.FinitePresentation (A ⧸ I) B'' :=
          Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range h'))
        let eqv : B'' ≃ₐ[A ⧸ I] B' :=
          AlgEquiv.ofCommutes
            ((Ideal.quotientEquiv (Ideal.span (Set.range h)) (Ideal.span (Set.range h')) ePoly
              (by rw [Ideal.map_span, ← Set.range_comp]; rfl)).symm.trans eB.toRingEquiv)
            fun a₀ ↦ by
              have hC : ePoly.symm (MvPolynomial.C a₀) = MvPolynomial.C (eA'.symm a₀) := by
                simp [ePoly]
              change eB (Ideal.Quotient.mk _ (ePoly.symm (MvPolynomial.C a₀))) =
                algebraMap (A' ⧸ I') B' (eA'.symm a₀)
              rw [hC]
              exact eB.commutes _
        exact Algebra.FinitePresentation.equiv (A := B'') eqv
      have hcomm (x : A' ⧸ I') :
          eR' (algebraMap (A' ⧸ I') (R' ⧸ I'.map (algebraMap A' R')) x) =
            algebraMap (A ⧸ I) (R ⧸ I.map (algebraMap A R)) (eA' x) := by
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
        rfl
      let f'' : B' →ₐ[A ⧸ I] (R ⧸ I.map (algebraMap A R)) :=
        { (eR'.toRingHom.comp f'.toRingHom) with
          commutes' := fun a₀ ↦ by
            change eR' (f' (algebraMap (A' ⧸ I') B' (eA'.symm a₀))) = _
            rw [AlgHom.commutes, hcomm, eA'.apply_symm_apply] }
      obtain ⟨C, _, _, g, kC, hC_sm, hkg⟩ := hmod B' f''
      let : Algebra (A' ⧸ I') C :=
        ((algebraMap (A ⧸ I) C).comp eA'.toRingHom).toAlgebra
      have : Algebra.Smooth (A' ⧸ I') C := by
        rw [← RingHom.smooth_algebraMap]
        exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective eA'.bijective)
          (RingHom.smooth_algebraMap.mpr hC_sm)
      let g' : B' →ₐ[A' ⧸ I'] C :=
        { g.toRingHom with
          commutes' := fun x ↦ by
            have h1 := AlgHom.commutes g (eA' x)
            change g (algebraMap (A' ⧸ I') B' (eA'.symm (eA' x))) =
              algebraMap (A ⧸ I) C (eA' x) at h1
            rw [eA'.symm_apply_apply] at h1
            exact h1 }
      let k' : C →ₐ[A' ⧸ I'] (R' ⧸ I'.map (algebraMap A' R')) :=
        { (eR'.symm.toRingHom.comp kC.toRingHom) with
          commutes' := fun x ↦ by
            change eR'.symm (kC (algebraMap (A ⧸ I) C (eA' x))) = _
            rw [AlgHom.commutes, ← hcomm, eR'.symm_apply_apply] }
      refine ⟨C, inferInstance, inferInstance, g', k', inferInstance, ?_⟩
      ext b
      change eR'.symm (kC (g b)) = f' b
      rw [show kC (g b) = f'' b from AlgHom.congr_fun hkg b]
      exact eR'.symm_apply_apply (f' b)

end SquareZeroLifting

end Algebra
