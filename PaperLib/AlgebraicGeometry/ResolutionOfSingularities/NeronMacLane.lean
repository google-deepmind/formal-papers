/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronReduction

import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Jacobson.Polynomial

/-!
# Mac Lane Base Case (`d = 0`), Polynomial Parameter Maps, and Characteristic Zero Step

This module proves the Mac Lane base case (`d = 0`) of smooth factorization for geometrically
regular algebras over arbitrary fields, flatness and prime-fiber regularity/dimension bounds for
polynomial parameter maps `k[X] → R` (`X ↦ x ∈ 𝔪 \ 𝔪²`) over regular local `k`-algebras, and the
`d → d + 1` characteristic-zero inductive step for Néron–Popescu desingularization.

## Main declarations

* `Algebra.hasSmoothFactorization_of_field_field`: Mac Lane's theorem — every geometrically regular
  field extension `k → K` has smooth factorization.
* `Algebra.hasSmoothFactorization_of_field_dim_zero`: `d = 0` base case — every Noetherian
  algebra `S` over a field `k` with regular structure homomorphism and `FiberDimLE k S (some 0)`
  has smooth factorization.
* `Algebra.ringKrullDim_localization_atPrime_le_of_ne_maximalIdeal`,
  `Algebra.ringKrullDim_localization_away_le_of_mem_maximalIdeal`: Krull dimension drop under
  localization at a non-maximal prime or away from an element of the maximal ideal.
* `Algebra.flat_polynomial_of_mem_maximalIdeal`,
  `Algebra.fiber_regular_and_dim_polynomial`: flatness and prime-fiber regularity and dimension
  bounds for `Polynomial.aeval x : k[X] → R` (`x ∈ 𝔪 \ 𝔪²`).
* `Algebra.geometricallyRegular_of_charZero_isRegularRing`: over a characteristic-zero field, every
  regular algebra is geometrically regular.
* `Algebra.hasSmoothFactorization_charZero_step`: `d → d + 1` characteristic-zero inductive step
  for smooth factorization.
-/

public section

universe u

open IsLocalRing
open scoped TensorProduct Polynomial

namespace Algebra

/-! ### 1. Base Case `d = 0`: Mac Lane's Criterion and Zero-Dimensional Regular Algebras -/

section MacLaneBaseCase

open scoped IntermediateField.algebraAdjoinAdjoin

/-- In a geometrically regular algebra over a field `k` of prime characteristic `p`, the `p`-th
powers of `k`-linearly independent elements are `k`-linearly independent. -/
private theorem linearIndepOn_pow_of_geometricallyRegular {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [TauCeti.Excellence.GeometricallyRegular k A] (p : ℕ) [Fact p.Prime]
    [CharP k p] {s : Set A} (hs : LinearIndepOn k _root_.id s) :
    LinearIndepOn k (· ^ p) s := by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar k p := .prime hp
  let K := AlgebraicClosure k
  have hroot (c : k) : ∃ d : K, d ^ p = algebraMap k K c :=
    IsAlgClosed.exists_pow_nat_eq _ hp.pos
  let g : k → K := fun c ↦ (hroot c).choose
  have hg (c : k) : g c ^ p = algebraMap k K c := (hroot c).choose_spec
  rw [linearIndepOn_iff] at hs ⊢
  intro l hl hl0
  -- Adjoin the finitely many `p`-th roots `g (l a)` to obtain a finite purely inseparable `L / k`.
  let S_roots : Finset K := l.support.image (fun a ↦ g (l a))
  let L : IntermediateField k K := IntermediateField.adjoin k (S_roots : Set K)
  have hL_pi : IsPurelyInseparable k L :=
    (IntermediateField.isPurelyInseparable_adjoin_iff_pow_mem k K p).mpr fun y hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, _, rfl⟩
      exact ⟨1, by rw [pow_one, hg]; exact ⟨l a, rfl⟩⟩
  have hL_fin : Module.Finite k L := by
    refine IntermediateField.finiteDimensional_adjoin fun y hy ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, _, rfl⟩
    refine ⟨Polynomial.X ^ p - Polynomial.C (l a),
      Polynomial.monic_X_pow_sub_C (l a) hp.ne_zero, ?_⟩
    simp [hg]
  have hReg : IsRegularRing (L ⊗[k] A) :=
    TauCeti.Excellence.GeometricallyRegular.isRegularRing_tensorProduct' L
  have hRed : IsReduced (L ⊗[k] A) := TauCeti.IsRegularRing.isReduced
  -- Work inside `L ⊗[k] A`.
  let gL (a : A) : L :=
    if ha : a ∈ l.support then
      ⟨g (l a), IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ ha))⟩
    else 0
  have hgL_pow (a : A) : (gL a) ^ p = algebraMap k L (l a) := by
    apply Subtype.ext
    by_cases ha : a ∈ l.support
    · simp only [gL, ha, dite_true, SubmonoidClass.coe_pow, hg]
      rfl
    · have hla : l a = 0 := Finsupp.notMem_support_iff.mp ha
      simp [gL, hla, zero_pow hp.ne_zero]
  have hzero : ∑ a ∈ l.support, gL a ⊗ₜ[k] a = (0 : L ⊗[k] A) := by
    rcases subsingleton_or_nontrivial (L ⊗[k] A) with _ | _
    · exact Subsingleton.elim _ _
    have : ExpChar (L ⊗[k] A) p :=
      expChar_of_injective_algebraMap (algebraMap k (L ⊗[k] A)).injective p
    refine IsReduced.eq_zero _ ⟨p, ?_⟩
    rw [sum_pow_char]
    simp_rw [Algebra.TensorProduct.tmul_pow, hgL_pow, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl0
    rw [← TensorProduct.tmul_sum, hl0, TensorProduct.tmul_zero]
  have hs' : LinearIndepOn L (fun a : A ↦ (1 : L) ⊗ₜ[k] a) s :=
    Module.Flat.linearIndependent_one_tmul (linearIndepOn_iff.mpr hs)
  let l' : A →₀ L := Finsupp.onFinset l.support gL (fun a ha ↦ by
    by_contra hnot
    have hla : l a = 0 := Finsupp.notMem_support_iff.mp hnot
    exact ha (by simp [gL, hla]))
  have hsum : Finsupp.linearCombination L (fun a : A ↦ (1 : L) ⊗ₜ[k] a) l' =
      ∑ a ∈ l.support, gL a ⊗ₜ[k] a := by
    rw [Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset l' Finsupp.support_onFinset_subset
      (fun a c ↦ c • ((1 : L) ⊗ₜ[k] a)) (fun _ _ ↦ zero_smul _ _)]
    simp [l', TensorProduct.smul_tmul']
  have hl'0 : l' = 0 := by
    refine (linearIndepOn_iff.mp hs') l' ?_ (hsum.trans hzero)
    rw [Finsupp.mem_supported] at hl ⊢
    exact (Finset.coe_subset.2 Finsupp.support_onFinset_subset).trans hl
  ext a
  have ha : gL a = 0 := by simpa [l'] using congrArg (fun f : A →₀ L ↦ f a) hl'0
  have h1 := hgL_pow a
  rw [ha, zero_pow hp.ne_zero, eq_comm, map_eq_zero] at h1
  simpa using h1

/-- A finitely generated intermediate field of a geometrically regular field extension admits a
finite separating transcendence basis (Mac Lane's theorem). -/
private theorem exists_separating_transcendenceBasis_of_geometricallyRegular {k K : Type u}
    [Field k] [Field K] [Algebra k K] [TauCeti.Excellence.GeometricallyRegular k K]
    (E : IntermediateField k K) [Algebra.EssFiniteType k E] :
    ∃ s : Finset E, IsTranscendenceBasis k ((↑) : s → E) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set E)) E := by
  classical
  obtain _ | ⟨p, ⟨hp⟩, _⟩ := CharP.exists' k
  · exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k E
  · have : Fact p.Prime := ⟨hp⟩
    have : ExpChar k p := .prime hp
    refine exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      p hp fun t ht ↦ ?_
    have hK_lin : LinearIndepOn k _root_.id (Subtype.val '' (t : Set E)) := by
      rw [linearIndepOn_iff] at ht ⊢
      intro l hl hl0
      let lE : E →₀ k := l.comapDomain Subtype.val Subtype.val_injective.injOn
      have hlE_supp : lE ∈ Finsupp.supported k k (t : Set E) := by
        rw [Finsupp.mem_supported]
        intro x hx
        have hmem : x.val ∈ l.support := by
          rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
          rw [Finsupp.mem_support_iff]
          simpa [lE] using hx
        rcases ((Finsupp.mem_supported k l).mp hl) hmem with ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
      have hlE_zero : Finsupp.linearCombination k _root_.id lE = 0 := by
        apply Subtype.ext
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        have hval : (∑ x ∈ lE.support, lE x • _root_.id x : E).val =
            ∑ x ∈ lE.support, lE x • x.val := by
          change E.val (∑ x ∈ lE.support, lE x • x) = _
          rw [map_sum]
          rfl
        rw [hval, ZeroMemClass.coe_zero, ← hl0, Finsupp.linearCombination_apply, Finsupp.sum]
        symm
        refine Finset.sum_nbij' (fun y ↦ if hy : ∃ x ∈ t, x.val = y then hy.choose else 0)
          (fun x ↦ x.val) ?_ ?_ ?_ ?_ ?_
        · intro y hy
          have hy_img : y ∈ Subtype.val '' (t : Set E) := (Finsupp.mem_supported k l).mp hl hy
          have hex : ∃ x ∈ t, x.val = y := by
            rcases hy_img with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
          simp only [hex, dite_true, Finsupp.mem_support_iff, lE, Finsupp.comapDomain_apply]
          rw [hex.choose_spec.2]
          exact Finsupp.mem_support_iff.mp hy
        · intro x hx
          rw [Finsupp.mem_support_iff] at hx ⊢
          simpa [lE] using hx
        · intro y hy
          have hy_img : y ∈ Subtype.val '' (t : Set E) := (Finsupp.mem_supported k l).mp hl hy
          have hex : ∃ x ∈ t, x.val = y := by
            rcases hy_img with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
          simp only [hex, dite_true, hex.choose_spec.2]
        · intro x hx
          have hxt : x ∈ t := (Finsupp.mem_supported k lE).mp hlE_supp hx
          have hex : ∃ x' ∈ t, x'.val = x.val := ⟨x, hxt, rfl⟩
          simp only [hex, dite_true]
          exact Subtype.ext hex.choose_spec.2
        · intro y hy
          have hy_img : y ∈ Subtype.val '' (t : Set E) := (Finsupp.mem_supported k l).mp hl hy
          have hex : ∃ x ∈ t, x.val = y := by
            rcases hy_img with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
          simp only [hex, dite_true, lE, Finsupp.comapDomain_apply, hex.choose_spec.2, id_eq]
      have hlE0 := ht lE hlE_supp hlE_zero
      ext y
      by_cases hy : y ∈ l.support
      · rcases (Finsupp.mem_supported k l).mp hl hy with ⟨x, _, rfl⟩
        have : lE x = 0 := congrArg (fun g : E →₀ k ↦ g x) hlE0
        simpa [lE] using this
      · exact Finsupp.notMem_support_iff.mp hy
    have hK_pow := linearIndepOn_pow_of_geometricallyRegular p hK_lin
    rw [linearIndepOn_iff] at hK_pow ⊢
    intro l hl hl0
    let lK : K →₀ k := l.mapDomain Subtype.val
    have hlK_supp : lK ∈ Finsupp.supported k k (Subtype.val '' (t : Set E)) := by
      rw [Finsupp.mem_supported]
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
      exact ⟨x, (Finsupp.mem_supported k l).mp hl hx, rfl⟩
    have hlK_zero : Finsupp.linearCombination k (· ^ p) lK = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapDomain_index (by simp)
        (fun _ _ _ ↦ add_smul _ _ _)]
      have h0 := congrArg (E.val) hl0
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at h0
      simpa [Finsupp.sum] using h0
    have hlK0 := hK_pow lK hlK_supp hlK_zero
    ext x
    have h0 : lK x.val = 0 := congrArg (fun g : K →₀ k ↦ g x.val) hlK0
    simpa [lK, Finsupp.mapDomain_apply_of_injective Subtype.val_injective l x] using h0

/-- Given a smooth `k`-algebra `R_D` mapping into a field `K` via `ιK`, a monic polynomial `PD`
over `R_D` with a simple root `α ∈ K`, and polynomials `QD i` over `R_D` evaluating to the images
of the generators of `B = k[X_1, ..., X_n] / (f)` at `α` with `PD ∣ MvPolynomial.aeval QD (f j)`,
factor `φ : B →ₐ[k] K` through the standard étale `R_D`-algebra associated to `PD`. -/
private theorem exists_smooth_factor_of_poly_lift {k R_D K B : Type u} [Field k] [CommRing R_D]
    [Algebra k R_D] (hRD_sm : Algebra.Smooth k R_D) [Field K] [Algebra k K] [CommRing B]
    [Algebra k B] {n m : ℕ} {f : Fin m → MvPolynomial (Fin n) k}
    (eB : (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] B) (φ : B →ₐ[k] K)
    (ιK : R_D →ₐ[k] K) (PD : Polynomial R_D) (hPD_monic : PD.Monic)
    (QD : Fin n → Polynomial R_D) (WD : Fin m → Polynomial R_D)
    (hRel : ∀ j : Fin m, MvPolynomial.aeval QD (f j) = PD * WD j)
    (α : K)
    (hP_root : Polynomial.eval₂ ιK.toRingHom α PD = 0)
    (hP_deriv : Polynomial.eval₂ ιK.toRingHom α PD.derivative ≠ 0)
    (hQ_val : ∀ i : Fin n, Polynomial.eval₂ ιK.toRingHom α (QD i) =
      φ (eB (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i)))) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (g : B →ₐ[k] C) (ψ : C →ₐ[k] K),
      Algebra.Smooth k C ∧ ψ.comp g = φ := by
  let pair : StandardEtalePair R_D :=
    { f := PD
      monic_f := hPD_monic
      g := PD.derivative
      cond := ⟨1, 0, 1, by simp⟩ }
  let C := pair.Ring
  let : Algebra k C := ((algebraMap R_D C).comp (algebraMap k R_D)).toAlgebra
  have : IsScalarTower k R_D C := .of_algebraMap_eq' rfl
  have : Algebra.Etale R_D C := inferInstance
  have : Algebra.Smooth R_D C := inferInstance
  have hC_sm : Algebra.Smooth k C := Algebra.Smooth.comp k R_D C
  let gPoly : MvPolynomial (Fin n) k →ₐ[k] C :=
    MvPolynomial.aeval (fun i : Fin n ↦ Polynomial.aeval pair.X (QD i))
  have hgPoly_ker : Ideal.span (Set.range f) ≤ RingHom.ker gPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hcomm : ((Polynomial.aeval (R := R_D) pair.X).restrictScalars k).comp
        (MvPolynomial.aeval QD) = gPoly := by
      apply MvPolynomial.algHom_ext; intro i; simp [gPoly]
    change gPoly (f j) = 0
    rw [← hcomm, AlgHom.comp_apply, hRel j, AlgHom.coe_restrictScalars', map_mul,
      pair.hasMap_X.1, zero_mul]
  let gC : B →ₐ[k] C :=
    (Ideal.Quotient.liftₐ _ gPoly hgPoly_ker).comp eB.symm.toAlgHom
  let : Algebra R_D K := ιK.toRingHom.toAlgebra
  have : IsScalarTower k R_D K := .of_algebraMap_eq fun c ↦ (ιK.commutes c).symm
  have hHasMap : pair.HasMap α :=
    ⟨by rw [Polynomial.aeval_def]; exact hP_root,
      isUnit_iff_ne_zero.mpr (by rw [Polynomial.aeval_def]; exact hP_deriv)⟩
  let ψC : C →ₐ[k] K := (pair.lift α hHasMap).restrictScalars k
  refine ⟨C, inferInstance, inferInstance, gC, ψC, hC_sm, ?_⟩
  apply AlgHom.ext; intro b
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eB.symm b)
  have hb : b = eB (Ideal.Quotient.mk _ p) := by rw [hp, eB.apply_symm_apply]
  rw [hb]
  have h1 : (ψC.comp gC) (eB (Ideal.Quotient.mk _ p)) = (ψC.comp gPoly) p := by
    change ψC (Ideal.Quotient.liftₐ _ gPoly hgPoly_ker
      (eB.symm (eB (Ideal.Quotient.mk _ p)))) = ψC (gPoly p)
    rw [eB.symm_apply_apply]
    rfl
  rw [h1]
  have hcomp_poly : ψC.comp gPoly =
      φ.comp (eB.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f)))) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, gPoly, MvPolynomial.aeval_X, ψC, AlgHom.coe_restrictScalars',
      Ideal.Quotient.mkₐ_eq_mk]
    rw [← Polynomial.aeval_algHom_apply, StandardEtalePair.lift_X, Polynomial.aeval_def]
    exact hQ_val i
  rw [hcomp_poly]
  rfl

/-- Given a smooth `k`-algebra `A₀` embedding into its fraction field `F`, a field extension
`E / F` inside `K` with a simple root `α ∈ E` of a monic polynomial `P ∈ F[X]`, and polynomials
`Q i, W j ∈ F[X]` encoding the generators and relations of `B = k[X_1, ..., X_n]/(f)`, localize
`A₀` away from a single common denominator `D` and factor `φ : B →ₐ[k] K` through a smooth
`k`-algebra. -/
private theorem exists_smooth_factor_of_frac_poly {k A₀ F E K B : Type u} [Field k] [CommRing A₀]
    [IsDomain A₀] [Algebra k A₀] (hA₀_sm : Algebra.Smooth k A₀) [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] [Field K] [Algebra k K] [CommRing B]
    [Algebra k B] {n m : ℕ} {f : Fin m → MvPolynomial (Fin n) k}
    (eB : (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] B) (φ : B →ₐ[k] K)
    (ιF : A₀ →ₐ[k] F) (hιF_inj : Function.Injective ιF)
    (hF_frac : ∀ z : F, ∃ a b : A₀, b ≠ 0 ∧ ιF b * z = ιF a)
    (iE : E →ₐ[k] K) (α : E) (P : Polynomial F) (hP_monic : P.Monic)
    (hP_aeval : Polynomial.aeval α P = 0) (hP_deriv_ne : Polynomial.aeval α P.derivative ≠ 0)
    (Q : Fin n → Polynomial F)
    (hQ : ∀ i : Fin n, iE (Polynomial.aeval α (Q i)) =
      φ (eB (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i))))
    (W : Fin m → Polynomial F)
    (hW : ∀ j : Fin m, MvPolynomial.aeval Q (f j) = P * W j) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (g : B →ₐ[k] C) (ψ : C →ₐ[k] K),
      Algebra.Smooth k C ∧ ψ.comp g = φ := by
  classical
  -- Collect all finitely many coefficients of `P`, `Q i`, and `W j` in `F`.
  let coeffs : Finset F :=
    (Finset.range (P.natDegree + 1)).image P.coeff ∪
    (Finset.univ.biUnion fun i : Fin n ↦ (Finset.range ((Q i).natDegree + 1)).image (Q i).coeff) ∪
    (Finset.univ.biUnion fun j : Fin m ↦ (Finset.range ((W j).natDegree + 1)).image (W j).coeff)
  choose num den hden_ne hden_eq using hF_frac
  let D : A₀ := ∏ z ∈ coeffs, den z
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z _ ↦ hden_ne z
  -- Form `R_D := Localization.Away D`, which is smooth over `k` and embeds into `F`.
  let R_D := Localization.Away D
  have hRD_sm : Algebra.Smooth k R_D :=
    have : Algebra.Smooth k A₀ := hA₀_sm
    have : Algebra.Smooth A₀ R_D := Algebra.Smooth.of_isLocalization_Away D
    Algebra.Smooth.comp k A₀ R_D
  have hD_unit : IsUnit (ιF D) := isUnit_iff_ne_zero.mpr (fun h0 ↦
    hD_ne (hιF_inj (h0.trans (map_zero ιF).symm)))
  let jF : R_D →ₐ[k] F := IsLocalization.Away.liftAlgHom D hD_unit
  have hjF_inj : Function.Injective jF := by
    intro u₁ u₂ hu
    obtain ⟨⟨a₁, _, ⟨k₁, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) u₁
    obtain ⟨⟨a₂, _, ⟨k₂, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers D) u₂
    rw [IsLocalization.mk'_eq_iff_eq]
    have hm (a : A₀) (r : ℕ) : jF (IsLocalization.mk' R_D a
        (⟨D ^ r, r, rfl⟩ : Submonoid.powers D)) * ιF (D ^ r) = ιF a := by
      have h1 := IsLocalization.mk'_spec' R_D a (⟨D ^ r, r, rfl⟩ : Submonoid.powers D)
      have h2 := congrArg jF h1
      rw [map_mul] at h2
      have h3 (c : A₀) : jF (algebraMap A₀ R_D c) = ιF c := IsLocalization.lift_eq _ c
      rwa [h3, h3, mul_comm] at h2
    have hmul : ιF (D ^ k₂ * a₁) = ιF (D ^ k₁ * a₂) := by
      rw [map_mul, map_mul, ← hm a₁ k₁, ← hm a₂ k₂, hu]
      ring
    exact congrArg (algebraMap A₀ R_D) (hιF_inj hmul)
  -- Lift any element `z ∈ coeffs` to `R_D`.
  have hlift (z : F) (hz : z ∈ coeffs) : ∃ u : R_D, jF u = z := by
    let D' : A₀ := ∏ w ∈ coeffs.erase z, den w
    have hD_eq : den z * D' = D := Finset.mul_prod_erase coeffs den hz
    refine ⟨IsLocalization.mk' R_D (num z * D') (⟨D, 1, pow_one D⟩ : Submonoid.powers D), ?_⟩
    have h1 := IsLocalization.mk'_spec' R_D (num z * D') (⟨D, 1, pow_one D⟩ : Submonoid.powers D)
    have h2 := congrArg jF h1
    rw [map_mul] at h2
    have h3 (c : A₀) : jF (algebraMap A₀ R_D c) = ιF c := IsLocalization.lift_eq _ c
    rw [h3, h3] at h2
    apply mul_left_cancel₀ (isUnit_iff_ne_zero.mp hD_unit)
    rw [h2, ← hD_eq, map_mul, map_mul, mul_comm (ιF (den z)), mul_assoc, hden_eq z, mul_comm]
  -- Helper to lift a polynomial whose coefficients lie in `coeffs` to `Polynomial R_D`.
  have hliftPoly (p : Polynomial F)
      (hp : ∀ r ∈ Finset.range (p.natDegree + 1), p.coeff r ∈ coeffs) :
      ∃ q : Polynomial R_D, q.map jF.toRingHom = p ∧ q.natDegree ≤ p.natDegree := by
    let c (r : ℕ) : R_D :=
      if hr : r ∈ Finset.range (p.natDegree + 1) then (hlift (p.coeff r) (hp r hr)).choose else 0
    let q : Polynomial R_D := ∑ r ∈ Finset.range (p.natDegree + 1), Polynomial.monomial r (c r)
    refine ⟨q, ?_, ?_⟩
    · ext r
      rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq]
      by_cases hr : r ∈ Finset.range (p.natDegree + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
        change jF (c r) = p.coeff r
        simp only [c, hr, ↓reduceDIte]
        exact (hlift (p.coeff r) (hp r hr)).choose_spec
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := r) (by
          simp only [Finset.mem_range, not_lt] at hr; omega)).symm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr ↦ ?_
      exact (Polynomial.natDegree_monomial_le (c r)).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  -- Lift `P`, `Q i`, and `W j` to `Polynomial R_D`.
  obtain ⟨PD, hPD_map, hPD_deg⟩ := hliftPoly P fun r hr ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have hPD_monic : PD.Monic := by
    have hdeg_eq : PD.natDegree = P.natDegree := by
      refine le_antisymm hPD_deg ?_
      rw [← hPD_map]
      exact Polynomial.natDegree_map_le
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq]
    apply hjF_inj
    have := congrArg (fun p : Polynomial F ↦ p.coeff P.natDegree) hPD_map
    rw [Polynomial.coeff_map] at this
    simpa [Polynomial.Monic, Polynomial.leadingCoeff] using this.trans hP_monic
  have hQ_ex (i : Fin n) : ∃ q : Polynomial R_D, q.map jF.toRingHom = Q i := by
    obtain ⟨q, hq, _⟩ := hliftPoly (Q i) fun r hr ↦
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hr⟩))
    exact ⟨q, hq⟩
  choose QD hQD using hQ_ex
  have hW_ex (j : Fin m) : ∃ w : Polynomial R_D, w.map jF.toRingHom = W j := by
    obtain ⟨w, hw, _⟩ := hliftPoly (W j) fun r hr ↦
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hr⟩)
    exact ⟨w, hw⟩
  choose WD hWD using hW_ex
  -- Relations lift to `MvPolynomial.aeval QD (f j) = PD * WD j` in `Polynomial R_D`.
  have hRel (j : Fin m) : MvPolynomial.aeval QD (f j) = PD * WD j := by
    apply Polynomial.map_injective jF.toRingHom hjF_inj
    rw [Polynomial.map_mul, hPD_map, hWD]
    have hcomm : (Polynomial.mapRingHom jF.toRingHom).comp (MvPolynomial.aeval QD).toRingHom =
        (MvPolynomial.aeval (R := k) Q).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_C, Polynomial.coe_mapRingHom, Polynomial.algebraMap_apply,
          Polynomial.map_C, jF.commutes]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, Polynomial.coe_mapRingHom]
        exact hQD i
    have h1 := RingHom.congr_fun hcomm (f j)
    simpa [hW j] using h1
  -- Factor `φ` through the standard étale `R_D`-algebra for `PD`.
  let ιK : R_D →ₐ[k] K := (iE.comp (IsScalarTower.toAlgHom k F E)).comp jF
  have heval₂ (q : Polynomial R_D) :
      Polynomial.eval₂ ιK.toRingHom (iE α) q = iE (Polynomial.aeval α (q.map jF.toRingHom)) := by
    have h1 : Polynomial.eval₂ (iE.comp (IsScalarTower.toAlgHom k F E)).toRingHom (iE α)
        (q.map jF.toRingHom) = Polynomial.eval₂ ιK.toRingHom (iE α) q :=
      Polynomial.eval₂_map _ _ _
    rw [← h1, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ (q.map jF.toRingHom) (algebraMap F E) iE.toRingHom α).symm
  have hPD_root : Polynomial.eval₂ ιK.toRingHom (iE α) PD = 0 := by
    rw [heval₂, hPD_map, hP_aeval, map_zero]
  have hPD_deriv : Polynomial.eval₂ ιK.toRingHom (iE α) PD.derivative ≠ 0 := by
    rw [heval₂, ← Polynomial.derivative_map, hPD_map]
    exact fun h0 ↦ hP_deriv_ne (iE.injective (h0.trans (map_zero iE).symm))
  have hQD_val (i : Fin n) : Polynomial.eval₂ ιK.toRingHom (iE α) (QD i) =
      φ (eB (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i))) := by
    rw [heval₂, hQD i]
    exact hQ i
  exact exists_smooth_factor_of_poly_lift hRD_sm eB φ ιK PD hPD_monic QD WD hRel (iE α)
    hPD_root hPD_deriv hQD_val

/-- **Mac Lane's Theorem (Smooth Factorization for Geometrically Regular Field Extensions)**:
Every geometrically regular field extension `k → K` has smooth factorization. -/
theorem hasSmoothFactorization_of_field_field {k K : Type u} [Field k] [Field K] [Algebra k K]
    [TauCeti.Excellence.GeometricallyRegular k K] : HasSmoothFactorization k K := by
  classical
  intro B _ _ _ φ
  obtain ⟨n, m, f, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := k) (B := B)
  let ψB : MvPolynomial (Fin n) k →ₐ[k] K :=
    φ.comp (eB.toAlgHom.comp (Ideal.Quotient.mkₐ k _))
  -- Adjoin the finitely many images `ψB (X i)` to form a finitely generated subfield `E ⊆ K`.
  let imgs : Finset K := Finset.univ.image (fun i : Fin n ↦ ψB (MvPolynomial.X i))
  let E : IntermediateField k K := IntermediateField.adjoin k (imgs : Set K)
  have hE_ess : Algebra.EssFiniteType k E := inferInstance
  -- Obtain a finite separating transcendence basis `s` of `E / k`.
  obtain ⟨s, hs_tb, hs_sep⟩ := exists_separating_transcendenceBasis_of_geometricallyRegular E
  let F : IntermediateField k E := IntermediateField.adjoin k (s : Set E)
  have hs_range : Set.range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have hFE_alg : Algebra.IsAlgebraic F E := by
    have h1 := hs_tb.isAlgebraic_field
    rw [hs_range] at h1
    exact h1
  have hFE_ess : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp k F E
  have hFE_fin : Module.Finite F E := by
    obtain ⟨t, ht⟩ := IntermediateField.fg_top F E
    have hfd : FiniteDimensional F (IntermediateField.adjoin F (t : Set E)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    rw [ht] at hfd
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  let P : Polynomial F := minpoly F α
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable F α
  have hP_aeval : Polynomial.aeval α P = 0 := minpoly.aeval F α
  have hP_deriv_ne : Polynomial.aeval α P.derivative ≠ 0 := by
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd F α h0
    obtain ⟨u, v, huv⟩ := hP_sep
    have hu : P ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_left P u) (dvd_mul_of_dvd_right hdvd v)
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral α)).not_isUnit (isUnit_of_dvd_one hu)
  -- Express `F` as the fraction field of `A₀ := MvPolynomial s k`.
  let A₀ := MvPolynomial s k
  let ePoly : A₀ ≃ₐ[k] Algebra.adjoin k (s : Set E) :=
    hs_tb.1.aevalEquiv.trans (Subalgebra.equivOfEq _ _ (by rw [hs_range]))
  have hle_F : Algebra.adjoin k (s : Set E) ≤ F.toSubalgebra :=
    Algebra.adjoin_le_iff.mpr fun x hx ↦ IntermediateField.subset_adjoin k _ hx
  let ιF : A₀ →ₐ[k] F := (Subalgebra.inclusion hle_F).comp ePoly.toAlgHom
  have hιF_inj : Function.Injective ιF :=
    (Subalgebra.inclusion_injective hle_F).comp ePoly.injective
  have hF_frac : ∀ z : F, ∃ a b : A₀, b ≠ 0 ∧ ιF b * z = ιF a := by
    intro z
    have hloc : IsFractionRing (Algebra.adjoin k (s : Set E)) F := inferInstance
    obtain ⟨⟨a', b', hb'⟩, hab⟩ :=
      IsLocalization.surj (nonZeroDivisors (Algebra.adjoin k (s : Set E))) z
    refine ⟨ePoly.symm a', ePoly.symm b', fun h0 ↦ ?_, ?_⟩
    · have : b' = 0 := by
        have := congrArg ePoly h0
        simpa using this
      exact nonZeroDivisors.ne_zero hb' this
    · have ha' : ιF (ePoly.symm a') = Subalgebra.inclusion hle_F a' := by simp [ιF]
      have hb'' : ιF (ePoly.symm b') = Subalgebra.inclusion hle_F b' := by simp [ιF]
      rw [ha', hb'', mul_comm]
      exact hab
  -- Write each generator `ψB (X i) ∈ E = F(α)` as `Q i (α)` for `Q i : Polynomial F`.
  have hE_gen (i : Fin n) : ∃ Q : Polynomial F,
      (Polynomial.aeval α Q : E).val = ψB (MvPolynomial.X i) := by
    let xE : E := ⟨ψB (MvPolynomial.X i),
      IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))⟩
    have hxE_mem : xE ∈ (IntermediateField.adjoin F ({α} : Set E)).toSubalgebra := by
      rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α)] at hxE_mem
    obtain ⟨Q, hQ⟩ := Algebra.adjoin_singleton_eq_range_aeval F α ▸ hxE_mem
    exact ⟨Q, congrArg Subtype.val hQ⟩
  choose Q hQ using hE_gen
  -- For each relation `f j`, `H j := MvPolynomial.aeval Q (f j)` vanishes at `α`, so `P ∣ H j`.
  let H (j : Fin m) : Polynomial F := MvPolynomial.aeval Q (f j)
  have hP_dvd (j : Fin m) : ∃ W : Polynomial F, H j = P * W := by
    have hH0 : Polynomial.aeval α (H j) = 0 := by
      apply Subtype.ext
      have hcomm : ((Polynomial.aeval (α : E)).restrictScalars k).comp (MvPolynomial.aeval Q) =
          MvPolynomial.aeval (fun i : Fin n ↦ Polynomial.aeval α (Q i)) := by
        apply MvPolynomial.algHom_ext; intro i; simp
      have h1 : Polynomial.aeval α (H j) =
          MvPolynomial.aeval (fun i : Fin n ↦ Polynomial.aeval α (Q i)) (f j) :=
        AlgHom.congr_fun hcomm (f j)
      rw [h1, ZeroMemClass.coe_zero]
      have h2 : (E.val.comp (MvPolynomial.aeval (fun i : Fin n ↦ Polynomial.aeval α (Q i)))) =
          ψB := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, IntermediateField.coe_val, hQ]
      change (E.val.comp (MvPolynomial.aeval (fun i : Fin n ↦ Polynomial.aeval α (Q i))))
        (f j) = 0
      rw [h2]
      change φ (eB (Ideal.Quotient.mk (Ideal.span (Set.range f)) (f j))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)),
        map_zero, map_zero]
    exact minpoly.dvd F α hH0
  choose W hW using hP_dvd
  exact exists_smooth_factor_of_frac_poly (inferInstance : Algebra.Smooth k A₀) eB φ ιF hιF_inj
    hF_frac E.val α P hP_monic hP_aeval hP_deriv_ne Q (fun i ↦ (hQ i).trans rfl) W hW

/-- **Base Case `d = 0` of Field Reduction**: Every Noetherian algebra `S` over a field `k` with
regular structure homomorphism `k → S` and `FiberDimLE k S (some 0)` has smooth factorization. -/
theorem hasSmoothFactorization_of_field_dim_zero {k S : Type u} [Field k] [CommRing S]
    [Algebra k S] [IsNoetherianRing S] [TauCeti.Excellence.RegularAlgebraMap k S]
    (hdim : FiberDimLE k S (some 0)) : HasSmoothFactorization k S := by
  have : TauCeti.Excellence.GeometricallyRegular k S :=
    (TauCeti.Excellence.regularAlgebraMap_iff_geometricallyRegular k S).mp inferInstance
  have hRegRing_S : IsRegularRing S :=
    TauCeti.Excellence.GeometricallyRegular.isRegularRing k
  refine hasSmoothFactorization_of_atPrime fun q hq ↦ ?_
  have hReg_q : TauCeti.Excellence.RegularAlgebraMap k (Localization.AtPrime q) :=
    regularAlgebraMap_localization_target q.primeCompl
  have hGR_q : TauCeti.Excellence.GeometricallyRegular k (Localization.AtPrime q) :=
    (TauCeti.Excellence.regularAlgebraMap_iff_geometricallyRegular k _).mp hReg_q
  have hRegLoc_q : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  -- Show `ringKrullDim (Localization.AtPrime q) ≤ 0`, hence `Localization.AtPrime q` is a field.
  have hdimS : ringKrullDim S ≤ (0 : ℕ) := by
    have h0 := hdim (⊥ : Ideal k)
    have hbi : Function.Bijective (algebraMap k (⊥ : Ideal k).ResidueField) :=
      ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
    let ek : k ≃ₐ[k] (⊥ : Ideal k).ResidueField := AlgEquiv.ofBijective (Algebra.ofId k _) hbi
    let eS : (⊥ : Ideal k).Fiber S ≃ₐ[k] S :=
      (Algebra.TensorProduct.congr ek.symm (AlgEquiv.refl : S ≃ₐ[k] S)).trans
        (Algebra.TensorProduct.lid k S)
    rw [ringKrullDim_eq_of_ringEquiv eS.symm.toRingEquiv]
    exact h0
  have hdim_q : ringKrullDim (Localization.AtPrime q) ≤ (0 : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
    exact (ringKrullDim_le_iff_height_le _).mp hdimS hq
  have hm_bot : maximalIdeal (Localization.AtPrime q) = ⊥ := by
    refine (Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal (Localization.AtPrime q)).fg_of_isNoetherianRing).mp ?_
    have hsf : ((maximalIdeal (Localization.AtPrime q)).spanFinrank : WithBot ℕ∞) ≤ (0 : ℕ) := by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
      exact hdim_q
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hsf)
  let : Field (Localization.AtPrime q) :=
    (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm_bot).toField
  exact hasSmoothFactorization_of_field_field

end MacLaneBaseCase

/-! ### 2. Polynomial Parameter Maps and Characteristic Zero Inductive Step -/

section PolynomialAndCharZero

/-- In a local ring `(R, 𝔪)` of Krull dimension `≤ d + 1`, every non-maximal prime `q ≠ 𝔪` has
`ringKrullDim (Localization.AtPrime q) ≤ d`. -/
theorem ringKrullDim_localization_atPrime_le_of_ne_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] {d : ℕ} (hdim : ringKrullDim R ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    (q : Ideal R) [hq : q.IsPrime] (hne : q ≠ maximalIdeal R) :
    ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
  have hlt : q < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal hq.ne_top) hne
  have hle_m : (maximalIdeal R).height ≤ (d + 1 : ℕ) := by
    have : ((maximalIdeal R).height : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim]
      exact hdim
    exact WithBot.coe_le_coe.mp this
  have hht_lt : q.height < (d + 1 : ℕ) := (Ideal.height_le_iff.mp hle_m) q hq hlt
  have hht_le : q.height ≤ (d : ℕ∞) := by
    cases h : q.height with
    | top => simp [h] at hht_lt
    | coe n =>
      rw [h] at hht_lt
      exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hht_lt)
  exact WithBot.coe_le_coe.mpr hht_le

/-- In a local ring `(R, 𝔪)` of Krull dimension `≤ d + 1`, localizing away from any `x ∈ 𝔪`
yields a ring of Krull dimension `≤ d`. -/
theorem ringKrullDim_localization_away_le_of_mem_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] {d : ℕ} (hdim : ringKrullDim R ≤ ((d + 1 : ℕ) : WithBot ℕ∞))
    {x : R} (hx : x ∈ maximalIdeal R) :
    ringKrullDim (Localization.Away x) ≤ (d : WithBot ℕ∞) := by
  rw [ringKrullDim_le_iff_height_le]
  intro Q hQ
  let q := Q.comap (algebraMap R (Localization.Away x))
  have hq : q.IsPrime := hQ.comap _
  have hx_not : x ∉ q := fun hmem ↦
    hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem (IsLocalization.Away.algebraMap_isUnit x))
  have hne : q ≠ maximalIdeal R := fun heq ↦ hx_not (heq ▸ hx)
  have hht_eq : Q.height = q.height := (IsLocalization.height_under (Submonoid.powers x) Q).symm
  rw [hht_eq, ← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
  exact ringKrullDim_localization_atPrime_le_of_ne_maximalIdeal hdim q hne

/-- Factor out the highest power of `X` dividing a nonzero polynomial `f ∈ k[X]`. -/
private theorem exists_pow_X_mul_coeff_zero_ne_zero {k : Type u} [Field k] {f : k[X]}
    (hf : f ≠ 0) : ∃ r : ℕ, ∃ g : k[X], f = Polynomial.X ^ r * g ∧ g.coeff 0 ≠ 0 := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h0 : f.coeff 0 = 0
    · have hfX : f = Polynomial.X * f.divX := by
        have := Polynomial.X_mul_divX_add f
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have hdiv0 : f.divX ≠ 0 := fun hd ↦ hf (by rw [hfX, hd, mul_zero])
      have hdeg : f.divX.natDegree < n := by
        conv_rhs => rw [← hn, hfX, Polynomial.natDegree_X_mul hdiv0]
        exact Nat.lt_succ_self _
      obtain ⟨r, g, hrg, hg0⟩ := ih f.divX.natDegree hdeg hdiv0 rfl
      exact ⟨r + 1, g, by rw [hfX, hrg, pow_succ', mul_assoc], hg0⟩
    · exact ⟨0, f, by simp, h0⟩

/-- If `(R, 𝔪)` is a local `k`-algebra domain over a field `k` and `0 ≠ x ∈ 𝔪`, then
`Polynomial.aeval x : k[X] → R` is injective, and hence makes `R` a flat `k[X]`-module. -/
theorem flat_polynomial_of_mem_maximalIdeal {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsDomain R] {x : R} (hx : x ∈ maximalIdeal R) (hx0 : x ≠ 0) :
    (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom.Flat := by
  have hxJ : x ∈ Ring.jacobson R := IsLocalRing.ringJacobson_eq_maximalIdeal R ▸ hx
  have hinj : Function.Injective (Polynomial.aeval x : k[X] →ₐ[k] R) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨r, g, rfl, hg0⟩ := exists_pow_X_mul_coeff_zero_ne_zero hf0
    rw [map_mul, map_pow, Polynomial.aeval_X, mul_eq_zero] at hf
    rcases hf with hxr | hgx
    · exact pow_ne_zero r hx0 hxr
    · exact ((Polynomial.isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson g hxJ).mpr
        (isUnit_iff_ne_zero.mpr hg0)).ne_zero hgx
  rw [RingHom.Flat]
  let : Algebra k[X] R := (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom.toAlgebra
  have htf : Module.IsTorsionFree k[X] R := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun {f r} hfr ↦ ?_
    change Polynomial.aeval x f * r = 0 at hfr
    rcases mul_eq_zero.mp hfr with hf0 | hr0
    · exact Or.inl (hinj (hf0.trans (map_zero _).symm))
    · exact Or.inr hr0
  exact inferInstance

/-- For a regular local `k`-algebra `(R, 𝔪)` over a field `k` of Krull dimension `d + 1` and
`x ∈ 𝔪 \ 𝔪²`, every prime fiber of `Polynomial.aeval x : k[X] → R` is a regular ring of Krull
dimension `≤ d`. -/
theorem fiber_regular_and_dim_polynomial {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsRegularLocalRing R] {d : ℕ} (hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞))
    {x : R} (hxm : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    let : Algebra k[X] R := (Polynomial.aeval x : k[X] →ₐ[k] R).toRingHom.toAlgebra
    ∀ (p : Ideal k[X]) [p.IsPrime],
      IsRegularRing (p.Fiber R) ∧ ringKrullDim (p.Fiber R) ≤ (d : WithBot ℕ∞) := by
  intro _ p hp
  have : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
  have hxJ : x ∈ Ring.jacobson R := IsLocalRing.ringJacobson_eq_maximalIdeal R ▸ hxm
  have hx_reg : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx0
  have : IsScalarTower k k[X] R := .of_algebraMap_eq fun c ↦ by
    change algebraMap k R c = Polynomial.aeval x (Polynomial.C c)
    simp
  -- Split into three cases: `p = ⊥`, `p = (X)`, or `p` contains a polynomial with `f(0) ≠ 0`.
  by_cases hp_bot : p = ⊥
  · -- Case 1: `p = ⊥`; fiber is isomorphic to `Localization.Away x`.
    subst hp_bot
    have heq : Nonempty (((⊥ : Ideal k[X]).Fiber R) ≃+* Localization.Away x) := by
      have hunit_f (f : k[X]) (hf : f ≠ 0) :
          IsUnit (algebraMap R (Localization.Away x) (Polynomial.aeval x f)) := by
        obtain ⟨r, g, rfl, hg0⟩ := exists_pow_X_mul_coeff_zero_ne_zero hf
        rw [map_mul, map_pow, Polynomial.aeval_X, map_mul, map_pow]
        exact ((IsLocalization.Away.algebraMap_isUnit x).pow r).mul
          (((Polynomial.isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson g hxJ).mpr
            (isUnit_iff_ne_zero.mpr hg0)).map _)
      let φK : (⊥ : Ideal k[X]).ResidueField →+* Localization.Away x :=
        Ideal.ResidueField.lift (⊥ : Ideal k[X])
          (algebraMap k[X] (Localization.Away x))
          (fun f hf ↦ by simp [Ideal.mem_bot.mp hf])
          (fun f hf ↦ by
            have hf0 : f ≠ 0 := fun h0 ↦ hf (h0 ▸ Submodule.zero_mem _)
            change IsUnit (algebraMap k[X] (Localization.Away x) f)
            rw [IsScalarTower.algebraMap_apply k[X] R (Localization.Away x)]
            exact hunit_f f hf0)
      let φKAlg : (⊥ : Ideal k[X]).ResidueField →ₐ[k[X]] Localization.Away x :=
        { toRingHom := φK
          commutes' := fun f ↦ Ideal.ResidueField.lift_algebraMap _ _ _ _ f }
      let fwdAlg : ((⊥ : Ideal k[X]).Fiber R) →ₐ[k[X]] Localization.Away x :=
        Algebra.TensorProduct.lift φKAlg
          (IsScalarTower.toAlgHom k[X] R (Localization.Away x))
          (fun _ _ ↦ mul_comm _ _)
      let fwd : ((⊥ : Ideal k[X]).Fiber R) →+* Localization.Away x := fwdAlg.toRingHom
      have hfwd_tmul (c : (⊥ : Ideal k[X]).ResidueField) (r : R) :
          fwd (c ⊗ₜ[k[X]] r) = φK c * algebraMap R (Localization.Away x) r := by
        change fwdAlg (c ⊗ₜ[k[X]] r) = _
        rw [show fwdAlg (c ⊗ₜ[k[X]] r) = φKAlg c *
            (IsScalarTower.toAlgHom k[X] R (Localization.Away x)) r from
          Algebra.TensorProduct.lift_tmul φKAlg _ _ c r]
        rfl
      let ιR : R →+* (⊥ : Ideal k[X]).Fiber R :=
        (Algebra.TensorProduct.includeRight (R := k[X]) (A := (⊥ : Ideal k[X]).ResidueField)
          (B := R)).toRingHom
      have hx_unit_fib : IsUnit (ιR x) := by
        have hX_ne : (Polynomial.X : k[X]) ∉ (⊥ : Ideal k[X]) := by
          simp [Polynomial.X_ne_zero]
        have hX_u : IsUnit (algebraMap k[X] (⊥ : Ideal k[X]).ResidueField Polynomial.X) :=
          isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hX_ne)
        have heq_x : ιR x =
            (algebraMap k[X] (⊥ : Ideal k[X]).ResidueField Polynomial.X) ⊗ₜ[k[X]] (1 : R) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          change (1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] x =
            (1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] (Polynomial.aeval x Polynomial.X * 1)
          simp
        rw [heq_x]
        exact hX_u.map (Algebra.TensorProduct.includeLeftRingHom (R := k[X]) (B := R))
      let bwd : Localization.Away x →+* (⊥ : Ideal k[X]).Fiber R :=
        IsLocalization.Away.lift x hx_unit_fib
      have hbf : ∀ u : Localization.Away x, fwd (bwd u) = u := by
        have hcomp : fwd.comp bwd = RingHom.id _ := by
          apply IsLocalization.ringHom_ext (Submonoid.powers x)
          ext r
          change fwd (bwd (algebraMap R (Localization.Away x) r)) = _
          rw [IsLocalization.Away.lift_eq]
          change fwd ((1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] r) = _
          rw [hfwd_tmul, map_one, one_mul]
          rfl
        exact RingHom.congr_fun hcomp
      have hfb : ∀ z : (⊥ : Ideal k[X]).Fiber R, bwd (fwd z) = z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c r =>
          obtain ⟨a, b, hb, rfl⟩ : ∃ a b : k[X], b ≠ 0 ∧
              c = algebraMap k[X] (⊥ : Ideal k[X]).ResidueField a *
                (algebraMap k[X] (⊥ : Ideal k[X]).ResidueField b)⁻¹ := by
            obtain ⟨⟨a', b', hb'⟩, hab⟩ :=
              IsLocalization.surj (nonZeroDivisors (k[X] ⧸ (⊥ : Ideal k[X]))) c
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
            have hb0 : b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb' (by simp [h0])
            have hb_ne : algebraMap k[X] (⊥ : Ideal k[X]).ResidueField b ≠ 0 := by
              intro h0
              exact hb0 (Ideal.mem_bot.mp (Ideal.algebraMap_residueField_eq_zero.mp h0))
            refine ⟨a, b, hb0, ?_⟩
            exact (eq_mul_inv_iff_mul_eq₀ hb_ne).mpr hab
          have hb_ne : algebraMap k[X] (⊥ : Ideal k[X]).ResidueField b ≠ 0 :=
            fun h0 ↦ hb (Ideal.mem_bot.mp (Ideal.algebraMap_residueField_eq_zero.mp h0))
          have hb_fib : IsUnit ((algebraMap k[X] (⊥ : Ideal k[X]).ResidueField b) ⊗ₜ[k[X]]
              (1 : R)) :=
            (isUnit_iff_ne_zero.mpr hb_ne).map
              (Algebra.TensorProduct.includeLeftRingHom (R := k[X]) (B := R))
          apply hb_fib.mul_right_cancel
          have hstep : ∀ d : k[X],
              bwd (fwd ((algebraMap k[X] (⊥ : Ideal k[X]).ResidueField d) ⊗ₜ[k[X]] (1 : R))) =
              (algebraMap k[X] (⊥ : Ideal k[X]).ResidueField d) ⊗ₜ[k[X]] (1 : R) := by
            intro d
            have hfwd_d : fwd ((algebraMap k[X] (⊥ : Ideal k[X]).ResidueField d) ⊗ₜ[k[X]]
                (1 : R)) = algebraMap R (Localization.Away x) (algebraMap k[X] R d) := by
              rw [hfwd_tmul, map_one, mul_one, Ideal.ResidueField.lift_algebraMap,
                IsScalarTower.algebraMap_apply k[X] R (Localization.Away x)]
            rw [hfwd_d]
            change bwd (algebraMap R (Localization.Away x) (algebraMap k[X] R d)) = _
            rw [IsLocalization.Away.lift_eq]
            change (1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] (algebraMap k[X] R d) = _
            rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              ← Algebra.algebraMap_eq_smul_one]
          have hfwd_r : bwd (fwd ((1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] r)) =
              (1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] r := by
            rw [hfwd_tmul, map_one, one_mul]
            exact IsLocalization.Away.lift_eq x hx_unit_fib r
          conv_lhs => rw [← hstep b, ← map_mul, ← map_mul]
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc,
            inv_mul_cancel₀ hb_ne, mul_one]
          have hsplit : (algebraMap k[X] (⊥ : Ideal k[X]).ResidueField a) ⊗ₜ[k[X]] r =
              ((algebraMap k[X] (⊥ : Ideal k[X]).ResidueField a) ⊗ₜ[k[X]] (1 : R)) *
              ((1 : (⊥ : Ideal k[X]).ResidueField) ⊗ₜ[k[X]] r) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hsplit, map_mul, map_mul, hstep a, hfwd_r, ← hsplit]
        | add z₁ z₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      exact ⟨{
        toFun := fwd
        invFun := bwd
        left_inv := hfb
        right_inv := hbf
        map_mul' := map_mul fwd
        map_add' := map_add fwd }⟩
    obtain ⟨e⟩ := heq
    have : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
    have : IsRegularRing (Localization.Away x) := inferInstance
    exact ⟨IsRegularRing.of_ringEquiv e.symm, by
      rw [ringKrullDim_eq_of_ringEquiv e]
      exact ringKrullDim_localization_away_le_of_mem_maximalIdeal (le_of_eq hdim) hxm⟩
  · -- `p ≠ ⊥` in the PID `k[X]`, so `p` is maximal.
    have hp_max : p.IsMaximal := hp.isMaximal hp_bot
    let pX : Ideal k[X] := Ideal.span {Polynomial.X}
    by_cases hpX : p = pX
    · -- Case 2: `p = (X)`; fiber is isomorphic to `R ⧸ (x)`.
      subst hpX
      have hpX_max : pX.IsMaximal := hp_max
      have hres_bij : Function.Bijective (algebraMap (k[X] ⧸ pX) pX.ResidueField) :=
        ⟨IsFractionRing.injective _ _,
          fun y ↦ by
            let : Field (k[X] ⧸ pX) := Ideal.Quotient.field pX
            obtain ⟨⟨a, b, hb⟩, hab⟩ :=
              IsLocalization.surj (nonZeroDivisors (k[X] ⧸ pX)) y
            have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
            refine ⟨a * b⁻¹, ?_⟩
            have hb_u : IsUnit (algebraMap (k[X] ⧸ pX) pX.ResidueField b) :=
              (isUnit_iff_ne_zero.mpr hb_ne).map _
            apply hb_u.mul_right_cancel
            rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb_ne, mul_one]
            exact hab.symm⟩
      let eRes : pX.ResidueField ≃+* (k[X] ⧸ pX) := (RingEquiv.ofBijective _ hres_bij).symm
      let eResAlg : pX.ResidueField ≃ₐ[k[X]] (k[X] ⧸ pX) :=
        AlgEquiv.ofCommutes eRes fun f ↦ by
          apply eRes.symm.injective
          rw [RingEquiv.symm_apply_apply]
          exact (IsScalarTower.algebraMap_apply k[X] (k[X] ⧸ pX) pX.ResidueField f).symm
      have hmap_X : pX.map (algebraMap k[X] R) = Ideal.span {x} := by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {Polynomial.aeval x Polynomial.X} = Ideal.span {x}
        simp
      let eFib : (pX.Fiber R) ≃+* R ⧸ Ideal.span {x} :=
        ((Algebra.TensorProduct.congr eResAlg (AlgEquiv.refl : R ≃ₐ[k[X]] R)).trans
          (Algebra.TensorProduct.comm k[X] (k[X] ⧸ pX) R)).toRingEquiv.trans
            ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R pX).symm.toRingEquiv.trans
              (Ideal.quotEquivOfEq hmap_X))
      have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
        TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
      have : IsRegularRing (R ⧸ Ideal.span {x}) := TauCeti.isRegularRing_of_isRegularLocalRing
      have hdim_q : ringKrullDim (R ⧸ Ideal.span {x}) = (d : WithBot ℕ∞) := by
        have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
          hx_reg hxm
        rwa [hdim, Nat.cast_succ, ENat.WithBot.add_one_cancel] at h1
      exact ⟨IsRegularRing.of_ringEquiv eFib.symm, by
        rw [ringKrullDim_eq_of_ringEquiv eFib, hdim_q]⟩
    · -- Case 3: `p ≠ (X)` and `p` is maximal, so `∃ f ∈ p` with `f(0) ≠ 0`, making `p.Fiber R = 0`.
      have hex_f : ∃ f ∈ p, f.coeff 0 ≠ 0 := by
        by_contra h
        push Not at h
        have hle : p ≤ pX := fun f hf ↦ by
          rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
          exact h f hf
        have hX_ne : pX ≠ ⊤ := by
          intro htop
          have h1 : (1 : k[X]) ∈ pX := htop ▸ Submodule.mem_top
          rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, (AddMonoidAlgebra.coeff_one_zero (M :=
            ℕ))] at h1
          exact one_ne_zero h1
        exact hpX (hp_max.eq_of_le hX_ne hle)
      obtain ⟨f, hfp, hf0⟩ := hex_f
      have hsub : Subsingleton (p.Fiber R) := by
        refine subsingleton_of_zero_eq_one ?_
        obtain ⟨u, hu_eq⟩ :=
          (Polynomial.isUnit_aeval_iff_isUnit_coeff_zero_of_mem_jacobson f hxJ).mpr
            (isUnit_iff_ne_zero.mpr hf0)
        have h0 : (1 : p.ResidueField) ⊗ₜ[k[X]] (algebraMap k[X] R f) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one,
            Ideal.algebraMap_residueField_eq_zero.mpr hfp, TensorProduct.zero_tmul]
        have h1 : ((1 : p.ResidueField) ⊗ₜ[k[X]] ((u⁻¹ : Rˣ) : R)) *
            ((1 : p.ResidueField) ⊗ₜ[k[X]] (algebraMap k[X] R f)) = 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            show algebraMap k[X] R f = (u : R) from hu_eq.symm, Units.inv_mul]
          rfl
        rw [h0, mul_zero] at h1
        exact h1
      exact ⟨isRegularRing_iff.mpr fun q hq ↦ absurd (Subsingleton.elim q ⊤) hq.ne_top, by
        rw [ringKrullDim_eq_bot_of_subsingleton]
        exact bot_le⟩

/-- Over a field of characteristic zero, every regular algebra is geometrically regular. -/
theorem geometricallyRegular_of_charZero_isRegularRing {k B : Type u} [Field k] [CharZero k]
    [CommRing B] [Algebra k B] [IsRegularRing B] :
    TauCeti.Excellence.GeometricallyRegular k B where
  isNoetherianRing := inferInstance
  isRegularRing_tensorProduct L _ _ _ _ := by
    have hbij : Function.Bijective (algebraMap k L) :=
      IsPurelyInseparable.bijective_algebraMap_of_isSeparable k L
    let eL : k ≃ₐ[k] L := AlgEquiv.ofBijective (Algebra.ofId k L) hbij
    let e : B ≃ₐ[k] L ⊗[k] B :=
      (Algebra.TensorProduct.lid k B).symm.trans
        (Algebra.TensorProduct.congr eL (AlgEquiv.refl : B ≃ₐ[k] B))
    exact IsRegularRing.of_ringEquiv e.toRingEquiv

/-- **Characteristic Zero Inductive Step**: Assuming smooth factorization holds for all regular
homomorphisms of Noetherian rings with fiber dimension `≤ d`, it holds for every Noetherian
algebra `S` over a field `k` of characteristic zero with regular structure homomorphism `k → S`
and `FiberDimLE k S (some (d + 1))`. -/
theorem hasSmoothFactorization_charZero_step (d : ℕ)
    (hIH : ∀ (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]
      [IsNoetherianRing A] [IsNoetherianRing R] [TauCeti.Excellence.RegularAlgebraMap A R],
      FiberDimLE A R (some d) → HasSmoothFactorization A R)
    (k S : Type u) [Field k] [CharZero k] [CommRing S] [Algebra k S] [IsNoetherianRing S]
    [TauCeti.Excellence.RegularAlgebraMap k S]
    (hdim : FiberDimLE k S (some (d + 1))) : HasSmoothFactorization k S := by
  have : TauCeti.Excellence.GeometricallyRegular k S :=
    (TauCeti.Excellence.regularAlgebraMap_iff_geometricallyRegular k S).mp inferInstance
  have hRegRing_S : IsRegularRing S :=
    TauCeti.Excellence.GeometricallyRegular.isRegularRing k
  -- Reduce to localizations `S_q` at primes `q` of `S`.
  refine hasSmoothFactorization_of_atPrime fun q hq ↦ ?_
  have hReg_q : TauCeti.Excellence.RegularAlgebraMap k (Localization.AtPrime q) :=
    regularAlgebraMap_localization_target q.primeCompl
  have hRegLoc_q : IsRegularLocalRing (Localization.AtPrime q) :=
    IsRegularRing.isRegularLocalRing_localization q
  have hdimS : ringKrullDim S ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    have h0 := hdim (⊥ : Ideal k)
    have hbi : Function.Bijective (algebraMap k (⊥ : Ideal k).ResidueField) :=
      ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
    let ek : k ≃ₐ[k] (⊥ : Ideal k).ResidueField := AlgEquiv.ofBijective (Algebra.ofId k _) hbi
    let eS : (⊥ : Ideal k).Fiber S ≃ₐ[k] S :=
      (Algebra.TensorProduct.congr ek.symm (AlgEquiv.refl : S ≃ₐ[k] S)).trans
        (Algebra.TensorProduct.lid k S)
    rw [ringKrullDim_eq_of_ringEquiv eS.symm.toRingEquiv]
    exact h0
  have hdim_q : ringKrullDim (Localization.AtPrime q) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)]
    exact (ringKrullDim_le_iff_height_le _).mp hdimS hq
  -- Helper: any `k`-algebra `T` with `ringKrullDim T ≤ d` satisfies `FiberDimLE k T (some d)`.
  have hFiberDim_k : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ringKrullDim T ≤ (d : WithBot ℕ∞) → FiberDimLE k T (some d) := by
    intro T _ _ hT p hp
    have hbi : Function.Bijective (algebraMap k p.ResidueField) := by
      obtain rfl := Ideal.eq_bot_of_prime p
      exact ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
    let ek : k ≃ₐ[k] p.ResidueField := AlgEquiv.ofBijective (Algebra.ofId k _) hbi
    let eT : p.Fiber T ≃ₐ[k] T :=
      (Algebra.TensorProduct.congr ek.symm (AlgEquiv.refl : T ≃ₐ[k] T)).trans
        (Algebra.TensorProduct.lid k T)
    rw [ringKrullDim_eq_of_ringEquiv eT.toRingEquiv]
    exact hT
  -- Reduce from `R := Localization.AtPrime q` to its `𝔪`-adic completion `R̂`.
  let R := Localization.AtPrime q
  refine hasSmoothFactorization_of_adicCompletion (A := k) (R := R) ?_ ?_
  · -- Complete regular local `R̂` of dimension `≤ d + 1`.
    let Rhat := AdicCompletion (maximalIdeal R) R
    have : IsRegularLocalRing Rhat := inferInstance
    have : IsRegularRing Rhat := TauCeti.isRegularRing_of_isRegularLocalRing
    have : TauCeti.Excellence.GeometricallyRegular k Rhat :=
      geometricallyRegular_of_charZero_isRegularRing
    have : TauCeti.Excellence.RegularAlgebraMap k Rhat :=
      (TauCeti.Excellence.regularAlgebraMap_iff_geometricallyRegular k Rhat).mpr inferInstance
    have hdim_hat : ringKrullDim Rhat ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [TauCeti.AdicCompletion.ringKrullDim_eq le_rfl]
      exact hdim_q
    -- If `dim R̂ ≤ d`, apply IH directly; otherwise `dim R̂ = d + 1` and factor via `k[X] → R̂`.
    by_cases hle_d : ringKrullDim Rhat ≤ (d : WithBot ℕ∞)
    · exact hIH k Rhat (hFiberDim_k Rhat hle_d)
    · have hdim_eq : ringKrullDim Rhat = ((d + 1 : ℕ) : WithBot ℕ∞) := by
        have hsf : ringKrullDim Rhat = ((maximalIdeal Rhat).spanFinrank : WithBot ℕ∞) :=
          (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Rhat)).symm
        rw [hsf] at hdim_hat hle_d ⊢
        have h1 : (maximalIdeal Rhat).spanFinrank ≤ d + 1 := by exact_mod_cast hdim_hat
        have h2 : ¬ (maximalIdeal Rhat).spanFinrank ≤ d := fun h ↦ hle_d (by exact_mod_cast h)
        have h3 : (maximalIdeal Rhat).spanFinrank = d + 1 := by omega
        exact_mod_cast h3
      obtain ⟨x, hxm, hx2, -⟩ :=
        TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := Rhat)
          (by rw [hdim_eq]; exact_mod_cast Nat.succ_pos d)
      have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
      have : IsDomain Rhat := TauCeti.IsRegularLocalRing.isDomain
      let : Algebra k[X] Rhat := (Polynomial.aeval x : k[X] →ₐ[k] Rhat).toRingHom.toAlgebra
      have : IsScalarTower k k[X] Rhat := .of_algebraMap_eq fun c ↦ by
        change algebraMap k Rhat c = Polynomial.aeval x (Polynomial.C c)
        simp
      have hflat : Module.Flat k[X] Rhat := flat_polynomial_of_mem_maximalIdeal hxm hx0
      have hfib := fiber_regular_and_dim_polynomial (k := k) hdim_eq hxm hx2
      have hReg_poly : TauCeti.Excellence.RegularAlgebraMap k[X] Rhat := by
        refine ⟨hflat, fun p hp ↦ ?_⟩
        have hCharP_res : CharZero p.ResidueField := by
          have : Algebra k p.ResidueField :=
            ((algebraMap k[X] p.ResidueField).comp (algebraMap k k[X])).toAlgebra
          exact charZero_of_injective_algebraMap (algebraMap k p.ResidueField).injective
        have := (hfib p).1
        exact geometricallyRegular_of_charZero_isRegularRing
      have hdim_poly : FiberDimLE k[X] Rhat (some d) := fun p hp ↦ (hfib p).2
      have : Algebra.Smooth k k[X] :=
        Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv.{_, 0} k PUnit)
      have hHSF_kX : HasSmoothFactorization k k[X] := HasSmoothFactorization.of_smooth
      have hHSF_Rhat : HasSmoothFactorization k[X] Rhat := hIH k[X] Rhat hdim_poly
      exact HasSmoothFactorization.trans hHSF_kX hHSF_Rhat
  · -- Non-maximal primes `q' ≠ maximalIdeal R` have dimension `≤ d`, handled by IH.
    intro q' hq' hne
    have hReg_q' : TauCeti.Excellence.RegularAlgebraMap k (Localization.AtPrime q') :=
      regularAlgebraMap_localization_target q'.primeCompl
    have hdim_q' : ringKrullDim (Localization.AtPrime q') ≤ (d : WithBot ℕ∞) :=
      ringKrullDim_localization_atPrime_le_of_ne_maximalIdeal hdim_q q' hne
    exact hIH k (Localization.AtPrime q') (hFiberDim_k _ hdim_q')

end PolynomialAndCharZero

end Algebra
