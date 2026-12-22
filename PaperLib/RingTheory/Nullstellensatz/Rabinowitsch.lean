module

public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.Nullstellensatz

import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Affine Zero Loci, Zariski's Lemma, and Rabinowitsch's Trick

This module develops the lattice and coordinate-transport calculus of affine polynomial zero loci
and vanishing ideals, records the maximal-contraction, integral, module-finite, and algebraic
residue-field forms of Zariski's lemma for maximal ideals of multivariate polynomial rings, and
formalizes Rabinowitsch's localization trick over arbitrary commutative rings and extension fields
together with the maximal-ideal and radical-variety bijections over algebraically closed fields.

Given an ideal `I` of `MvPolynomial σ R` and a polynomial `f : MvPolynomial σ R`, adjoining `X none`
and imposing `1 - X none * rename Option.some f = 0` defines `MvPolynomial.rabinowitschIdeal I f` in
`MvPolynomial (Option σ) R`, which equals `⊤` iff `f ∈ I.radical`. Over a field extension `K / k`,
its `K`-zero locus is in explicit bijection with `{x : σ → K // x ∈ zeroLocus K I ∧ aeval x f ≠ 0}`,
yielding the equivalence between weak and strong Nullstellensatz across all `Fin n` and, over
algebraically closed `K` and finite `σ`, `MvPolynomial.pointEquivMaximalIdeal` and
`MvPolynomial.radicalIdealOrderIsoAlgebraicSet`.

## Main declarations

* `MvPolynomial.zeroLocus_radical`, `MvPolynomial.zeroLocus_pow`: radical and power invariance of
  affine zero loci (complementing the lattice and union identities `MvPolynomial.zeroLocus_sup`,
  `MvPolynomial.zeroLocus_iSup`, `MvPolynomial.zeroLocus_sSup`, `MvPolynomial.zeroLocus_mul`,
  `MvPolynomial.zeroLocus_inf`, and `MvPolynomial.vanishingIdeal_union` from
  `PaperLib.Geometry.RealAlgebraic.AlgebraicSet`).
* `MvPolynomial.algHomQuotientEquivZeroLocus`: bijection `((MvPolynomial σ k ⧸ I) →ₐ[k] K) ≃
  zeroLocus K I`.
* `MvPolynomial.affineCoordAlgEquiv`, `MvPolynomial.aeval_affineCoordAlgEquiv`,
  `MvPolynomial.mem_zeroLocus_map_algEquiv_iff`, `MvPolynomial.zeroLocus_map_algEquiv_eq_preimage`,
  `MvPolynomial.zeroLocus_map_algEquiv_eq_image`, `MvPolynomial.zeroLocusMapAlgEquiv`,
  `MvPolynomial.zeroLocus_map_algEquiv_nonempty_iff`: coordinate pullback and zero-locus transport.
* `MvPolynomial.quotient_isIntegral_of_isMaximal`, `MvPolynomial.quotient_finite_of_isMaximal`,
  `MvPolynomial.isMaximal_comap_C_of_isMaximal`, `MvPolynomial.quotient_isAlgebraic_of_isMaximal`:
  Zariski's lemma, maximal contraction, and Artin--Tate finiteness.
* `MvPolynomial.rabinowitschPoly`, `MvPolynomial.rabinowitschIdeal`,
  `MvPolynomial.one_mem_rabinowitschIdeal_iff_mem_radical`,
  `MvPolynomial.rabinowitschIdeal_eq_top_iff_mem_radical`: Rabinowitsch ideal and radical criterion.
* `MvPolynomial.zeroLocusRabinowitschEquiv`,
  `MvPolynomial.zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal`: punctured zero-locus
  fiber equivalence.
* `MvPolynomial.one_mem_iff_zeroLocus_eq_empty`, `MvPolynomial.zeroLocus_nonempty_iff_ne_top`,
  `MvPolynomial.zeroLocus_nonempty_iff_one_notMem`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical_of_option_weak`,
  `MvPolynomial.forall_fin_zeroLocus_eq_empty_iff_eq_top_iff_vanishingIdeal_eq_radical`: weak
  Nullstellensatz corollaries and weak-strong equivalence.
* `MvPolynomial.vanishingIdeal_singleton_eq_span_X_sub_C`, `MvPolynomial.zeroLocus_span_X_sub_C`,
  `MvPolynomial.zeroLocus_vanishingIdeal_singleton`, `MvPolynomial.pointEquivMaximalIdeal`,
  `MvPolynomial.vanishingIdeal_isRadical`, `MvPolynomial.zeroLocus_vanishingIdeal_zeroLocus`,
  `MvPolynomial.radicalIdealOrderIsoAlgebraicSet`: maximal-ideal and radical-variety bijections.
* `MvPolynomial.rabinowitschIdeal_span_X_zero_sq_X_zero_eq_top`,
  `MvPolynomial.rabinowitschIdeal_span_X_zero_sq_one_ne_top`,
  `MvPolynomial.span_X_zero_sq_add_one_ne_top_and_zeroLocus_rat_eq_empty`,
  `MvPolynomial.vanishingIdeal_zeroLocus_span_X_zero_sq_add_one_eq_top_rat`,
  `MvPolynomial.radical_lt_vanishingIdeal_zeroLocus_span_X_zero_sq_add_one_rat`: sharpness
  witnesses over `ℚ`.
-/

@[expose] public section

namespace MvPolynomial

/-! ### Zero-Locus and Vanishing-Ideal Calculus -/

section ZeroLocusLattice

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Passing from an ideal `I` to its radical `I.radical` leaves `zeroLocus K` unchanged. -/
@[simp]
theorem zeroLocus_radical (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K I.radical = zeroLocus K I :=
  le_antisymm (zeroLocus_anti_mono I.le_radical)
    (le_zeroLocus_iff_le_vanishingIdeal.mpr (radical_le_vanishingIdeal_zeroLocus I))

/-- Raising an ideal `I` to any nonzero power `n ≠ 0` leaves `zeroLocus K` unchanged. -/
theorem zeroLocus_pow (I : Ideal (MvPolynomial σ k)) {n : ℕ} (hn : n ≠ 0) :
    zeroLocus K (I ^ n) = zeroLocus K I := by
  rw [← zeroLocus_radical (I ^ n), Ideal.radical_pow I hn, zeroLocus_radical]

end ZeroLocusLattice

section QuotientPoints

variable {k σ : Type*} [Field k]

private lemma aeval_quotient_mk_X_eq_comp {K : Type*} [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (φ : (MvPolynomial σ k ⧸ I) →ₐ[k] K) :
    aeval (fun s ↦ φ (Ideal.Quotient.mk I (X s))) = φ.comp (Ideal.Quotient.mkₐ k I) := by
  ext s
  simp

/-- Canonical bijection between `k`-algebra homomorphisms `(MvPolynomial σ k ⧸ I) →ₐ[k] K` and
affine `K`-valued points in `zeroLocus K I`, evaluating a morphism on the residue classes of the
variables `X s` and conversely lifting coordinate evaluation through `Ideal.Quotient.liftₐ`. -/
noncomputable def algHomQuotientEquivZeroLocus (K : Type*) [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) :
    ((MvPolynomial σ k ⧸ I) →ₐ[k] K) ≃ zeroLocus K I where
  toFun φ := ⟨fun s ↦ φ (Ideal.Quotient.mk I (X s)), fun p hp ↦ by
    rw [aeval_quotient_mk_X_eq_comp I φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ I (aeval x.val) fun p hp ↦ x.property p hp
  left_inv φ := AlgHom.ext <| by
    rintro ⟨p⟩
    exact DFunLike.congr_fun (aeval_quotient_mk_X_eq_comp I φ) p
  right_inv x := Subtype.ext <| funext fun s ↦ by
    change Ideal.Quotient.lift I (aeval x.val).toRingHom _ (Ideal.Quotient.mk I (X s)) = x.val s
    simp

section QuotientPointsAPI

variable {K : Type*} [Field K] [Algebra k K] {I : Ideal (MvPolynomial σ k)}

@[simp, grind =]
theorem algHomQuotientEquivZeroLocus_apply (φ : (MvPolynomial σ k ⧸ I) →ₐ[k] K) (s : σ) :
    (algHomQuotientEquivZeroLocus K I φ : σ → K) s = φ (Ideal.Quotient.mk I (X s)) :=
  rfl

/-- Definitional formula for `(algHomQuotientEquivZeroLocus K I).symm` as an `Ideal.Quotient.liftₐ`
evaluation morphism. -/
theorem algHomQuotientEquivZeroLocus_symm_def (x : zeroLocus K I) :
    (algHomQuotientEquivZeroLocus K I).symm x =
      Ideal.Quotient.liftₐ I (aeval (x : σ → K)) fun p hp ↦ x.property p hp :=
  rfl

@[simp, grind =]
theorem algHomQuotientEquivZeroLocus_symm_apply (x : zeroLocus K I) (p : MvPolynomial σ k) :
    (algHomQuotientEquivZeroLocus K I).symm x (Ideal.Quotient.mk I p) = aeval (x : σ → K) p :=
  rfl

end QuotientPointsAPI

end QuotientPoints

section CoordinateTransport

variable {k σ τ : Type*} [Field k]

section FixedExtension

variable {K : Type*} [Field K] [Algebra k K]

private lemma mem_zeroLocus_map_rename_iff {g : σ → τ} {I : Ideal (MvPolynomial σ k)}
    {y : τ → K} :
    y ∈ zeroLocus K (I.map (rename (R := k) g : MvPolynomial σ k →+* MvPolynomial τ k)) ↔
      (y ∘ g) ∈ zeroLocus K I := by
  refine ⟨fun hy p hp ↦ ?_, fun hy q hq ↦ ?_⟩
  · simpa only [aeval_rename] using hy (rename g p) (Ideal.mem_map_of_mem _ hp)
  · change q ∈ RingHom.ker (aeval y).toRingHom
    refine ((Ideal.map_le_iff_le_comap (I := I)).mpr fun p hp ↦ ?_) hq
    change aeval y (rename g p) = 0
    rw [aeval_rename]
    exact hy p hp

private lemma aeval_pullback_algEquiv {μ ν : Type*} (Ψ : MvPolynomial μ k ≃ₐ[k] MvPolynomial ν k)
    (x : ν → K) : aeval (fun s ↦ aeval x (Ψ (X s))) = (aeval x).comp Ψ.toAlgHom := by
  ext s
  simp

private lemma aeval_symm_comp_algEquiv {μ ν : Type*} (Ψ : MvPolynomial μ k ≃ₐ[k] MvPolynomial ν k)
    (y : μ → K) : (aeval fun t ↦ aeval y (Ψ.symm (X t))).comp Ψ.toAlgHom = aeval y := by
  rw [aeval_pullback_algEquiv Ψ.symm y]
  ext s
  simp

/-- Transport of affine zero-locus membership along an arbitrary `k`-algebra equivalence
`Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k`: a tuple `x : τ → K` annihilates `I.map Φ.toRingHom`
if and only if `(fun s ↦ aeval x (Φ (X s)))` annihilates `I`. -/
theorem mem_zeroLocus_map_algEquiv_iff (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    {I : Ideal (MvPolynomial σ k)} {x : τ → K} :
    x ∈ zeroLocus K (I.map Φ.toRingHom) ↔ (fun s ↦ aeval x (Φ (X s))) ∈ zeroLocus K I := by
  refine ⟨fun hx p hp ↦ ?_, fun hx q hq ↦ ?_⟩
  · rw [aeval_pullback_algEquiv Φ x, AlgHom.comp_apply]
    exact hx (Φ p) (Ideal.mem_map_of_mem Φ.toRingHom hp)
  · obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective).mp hq
    have hp0 := hx p hp
    rw [aeval_pullback_algEquiv Φ x, AlgHom.comp_apply] at hp0
    exact hp0

end FixedExtension

/-- Ambient coordinate-pullback bijection `(τ → K) ≃ (σ → K)` induced by a `k`-algebra equivalence
`Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k`, sending `x` to `fun s ↦ aeval x (Φ (X s))`. -/
noncomputable def affineCoordAlgEquiv (K : Type*) [Field K] [Algebra k K]
    (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) : (τ → K) ≃ (σ → K) where
  toFun x s := aeval x (Φ (X s))
  invFun y t := aeval y (Φ.symm (X t))
  left_inv x := funext fun t ↦ by
    simpa using DFunLike.congr_fun (aeval_symm_comp_algEquiv Φ.symm x) (X t)
  right_inv y := funext fun s ↦ by
    simpa using DFunLike.congr_fun (aeval_symm_comp_algEquiv Φ y) (X s)

/-- Explicit coordinate-change bijection `zeroLocus K (I.map Φ) ≃ zeroLocus K I` induced by a
`k`-algebra equivalence `Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k`. -/
noncomputable def zeroLocusMapAlgEquiv (K : Type*) [Field K] [Algebra k K]
    (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I.map (Φ : MvPolynomial σ k →+* MvPolynomial τ k)) ≃ zeroLocus K I where
  toFun x := ⟨fun s ↦ aeval x.val (Φ (X s)), (mem_zeroLocus_map_algEquiv_iff Φ).mp x.property⟩
  invFun y := ⟨fun t ↦ aeval y.val (Φ.symm (X t)), by
    refine (mem_zeroLocus_map_algEquiv_iff Φ).mpr ?_
    have heq : (fun s ↦ aeval (fun t ↦ aeval y.val (Φ.symm (X t))) (Φ (X s))) = y.val :=
      funext fun s ↦ by simpa using DFunLike.congr_fun (aeval_symm_comp_algEquiv Φ y.val) (X s)
    rw [heq]
    exact y.property⟩
  left_inv x := Subtype.ext <| funext fun t ↦ by
    simpa using DFunLike.congr_fun (aeval_symm_comp_algEquiv Φ.symm x.val) (X t)
  right_inv y := Subtype.ext <| funext fun s ↦ by
    simpa using DFunLike.congr_fun (aeval_symm_comp_algEquiv Φ y.val) (X s)

section AlgEquivAPI

variable {K : Type*} [Field K] [Algebra k K]

/-- Definitional coordinate formula for `MvPolynomial.affineCoordAlgEquiv`. -/
theorem affineCoordAlgEquiv_def (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) (x : τ → K) :
    affineCoordAlgEquiv K Φ x = fun s ↦ aeval x (Φ (X s)) := rfl

@[simp, grind =]
theorem affineCoordAlgEquiv_apply (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (x : τ → K) (s : σ) : affineCoordAlgEquiv K Φ x s = aeval x (Φ (X s)) := rfl

@[simp, grind =]
theorem affineCoordAlgEquiv_symm_apply (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (y : σ → K) (t : τ) : (affineCoordAlgEquiv K Φ).symm y t = aeval y (Φ.symm (X t)) := rfl

@[simp]
theorem affineCoordAlgEquiv_symm (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k) :
    (affineCoordAlgEquiv K Φ).symm = affineCoordAlgEquiv K Φ.symm := rfl

@[simp]
theorem affineCoordAlgEquiv_refl :
    affineCoordAlgEquiv K (AlgEquiv.refl : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) =
      Equiv.refl (σ → K) := by
  ext x s; simp

/-- Contravariant functoriality of `MvPolynomial.affineCoordAlgEquiv` under composition. -/
theorem affineCoordAlgEquiv_trans {υ : Type*} (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (Ψ : MvPolynomial τ k ≃ₐ[k] MvPolynomial υ k) :
    affineCoordAlgEquiv K (Φ.trans Ψ) =
      (affineCoordAlgEquiv K Ψ).trans (affineCoordAlgEquiv K Φ) := by
  ext x s
  simp only [affineCoordAlgEquiv_apply, AlgEquiv.trans_apply, Equiv.trans_apply]
  exact (DFunLike.congr_fun (aeval_pullback_algEquiv Ψ x) (Φ (X s))).symm

/-- Evaluation pullback identity along `MvPolynomial.affineCoordAlgEquiv`: evaluating `f` at
`affineCoordAlgEquiv K Φ x` agrees with evaluating `Φ f` at `x`. -/
@[simp, grind =]
theorem aeval_affineCoordAlgEquiv (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (x : τ → K) (f : MvPolynomial σ k) :
    aeval (affineCoordAlgEquiv K Φ x) f = aeval x (Φ f) :=
  DFunLike.congr_fun (aeval_pullback_algEquiv Φ x) f

/-- Pushing `I` forward along `Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k` pulls its `K`-zero locus
back as the preimage under `affineCoordAlgEquiv K Φ`. -/
theorem zeroLocus_map_algEquiv_eq_preimage (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I.map Φ.toRingHom) = affineCoordAlgEquiv K Φ ⁻¹' zeroLocus K I :=
  Set.ext fun _ ↦ mem_zeroLocus_map_algEquiv_iff Φ

/-- Pushing `I` forward along `Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k` transports its `K`-zero
locus to the image under `affineCoordAlgEquiv K Φ.symm`. -/
theorem zeroLocus_map_algEquiv_eq_image (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I.map Φ.toRingHom) = affineCoordAlgEquiv K Φ.symm '' zeroLocus K I := by
  rw [zeroLocus_map_algEquiv_eq_preimage, ← affineCoordAlgEquiv_symm, Equiv.image_symm_eq_preimage]

@[simp, grind =]
theorem zeroLocusMapAlgEquiv_apply (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (I : Ideal (MvPolynomial σ k))
    (x : zeroLocus K (I.map (Φ : MvPolynomial σ k →+* MvPolynomial τ k))) (s : σ) :
    (zeroLocusMapAlgEquiv K Φ I x : σ → K) s = aeval (x : τ → K) (Φ (X s)) :=
  rfl

@[simp, grind =]
theorem zeroLocusMapAlgEquiv_symm_apply (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    (I : Ideal (MvPolynomial σ k)) (y : zeroLocus K I) (t : τ) :
    ((zeroLocusMapAlgEquiv K Φ I).symm y : τ → K) t = aeval (y : σ → K) (Φ.symm (X t)) :=
  rfl

/-- Pushing an ideal forward along any `k`-algebra equivalence `Φ : MvPolynomial σ k ≃ₐ[k]
MvPolynomial τ k` preserves and reflects nonemptiness of `K`-valued zero loci. -/
theorem zeroLocus_map_algEquiv_nonempty_iff (Φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial τ k)
    {I : Ideal (MvPolynomial σ k)} :
    (zeroLocus K (I.map Φ.toRingHom)).Nonempty ↔ (zeroLocus K I).Nonempty := by
  simp only [Set.nonempty_coe_sort.symm]
  exact (zeroLocusMapAlgEquiv K Φ I).nonempty_congr

end AlgEquivAPI

end CoordinateTransport

/-! ### Zariski's Lemma and Artin--Tate Finiteness -/

section ZariskiJacobson

variable {R σ : Type*} [CommRing R] [IsJacobsonRing R] [Finite σ]

/-- **Zariski's lemma (integral form)**: over a Jacobson ring `R` and a finite variable index type
`σ`, the quotient `MvPolynomial σ R ⧸ m` by any maximal ideal `m` is integral over `R`. -/
theorem quotient_isIntegral_of_isMaximal (m : Ideal (MvPolynomial σ R)) [m.IsMaximal] :
    Algebra.IsIntegral R (MvPolynomial σ R ⧸ m) := by
  let instField : Field (MvPolynomial σ R ⧸ m) := Ideal.Quotient.field m
  rw [← algebraMap_isIntegral_iff]
  exact comp_C_integral_of_surjective_of_isJacobsonRing
    (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective

/-- **Zariski's lemma (module-finite form)**: over a Jacobson ring `R` and a finite variable index
type `σ`, the residue field `MvPolynomial σ R ⧸ m` at any maximal ideal `m` is finitely generated
as an `R`-module. -/
theorem quotient_finite_of_isMaximal (m : Ideal (MvPolynomial σ R)) [m.IsMaximal] :
    Module.Finite R (MvPolynomial σ R ⧸ m) := by
  have : Algebra.IsIntegral R (MvPolynomial σ R ⧸ m) := quotient_isIntegral_of_isMaximal m
  exact Algebra.IsIntegral.finite

/-- **Zariski's lemma (maximal-contraction form)**: over a Jacobson commutative ring `R` and finite
`σ`, contracting any maximal ideal `m` of `MvPolynomial σ R` along `C` yields a maximal ideal. -/
theorem isMaximal_comap_C_of_isMaximal (m : Ideal (MvPolynomial σ R)) [m.IsMaximal] :
    (m.comap (C : R →+* MvPolynomial σ R)).IsMaximal := by
  let _ : Field (MvPolynomial σ R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsIntegral R (MvPolynomial σ R ⧸ m) := quotient_isIntegral_of_isMaximal m
  have : (⊥ : Ideal (MvPolynomial σ R ⧸ m)).IsMaximal := Ideal.bot_isMaximal
  have hcomap : (⊥ : Ideal (MvPolynomial σ R ⧸ m)).under R = m.comap C := by
    ext r
    simp [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (MvPolynomial σ R ⧸ m),
      Ideal.Quotient.eq_zero_iff_mem]
  exact hcomap ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R)
    (⊥ : Ideal (MvPolynomial σ R ⧸ m))

end ZariskiJacobson

section ZariskiField

variable {k σ : Type*} [Field k] [Finite σ]

/-- **Zariski's lemma over a field**: for a field `k` and a finite variable index type `σ`, the
residue field `MvPolynomial σ k ⧸ m` at any maximal ideal `m` is algebraic over `k`. -/
theorem quotient_isAlgebraic_of_isMaximal (m : Ideal (MvPolynomial σ k)) [m.IsMaximal] :
    Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ m) :=
  Algebra.isAlgebraic_iff_isIntegral.mpr (quotient_isIntegral_of_isMaximal m)

end ZariskiField

/-! ### Rabinowitsch Polynomial, Rabinowitsch Ideal, and Radical Criterion -/

section RabinowitschCommRing

variable {R σ : Type*} [CommRing R]

/-- The **Rabinowitsch polynomial** `1 - X none * rename Option.some f` in `MvPolynomial (Option σ)
R`, adjoining an auxiliary variable `X none` as a formal inverse to `f`. -/
noncomputable def rabinowitschPoly (f : MvPolynomial σ R) : MvPolynomial (Option σ) R :=
  1 - X none * rename Option.some f

/-- Definitional expansion of `MvPolynomial.rabinowitschPoly`. -/
theorem rabinowitschPoly_def (f : MvPolynomial σ R) :
    rabinowitschPoly f = 1 - X none * rename Option.some f :=
  rfl

@[simp, grind =]
theorem rabinowitschPoly_zero : rabinowitschPoly (0 : MvPolynomial σ R) = 1 := by
  simp [rabinowitschPoly_def]

@[simp, grind =]
theorem aeval_rabinowitschPoly {A : Type*} [CommRing A] [Algebra R A]
    (y : Option σ → A) (f : MvPolynomial σ R) :
    aeval y (rabinowitschPoly f) = 1 - y none * aeval (y ∘ Option.some) f := by
  simp [rabinowitschPoly_def, aeval_rename]

@[simp, grind =]
theorem eval_rabinowitschPoly (y : Option σ → R) (f : MvPolynomial σ R) :
    eval y (rabinowitschPoly f) = 1 - y none * eval (y ∘ Option.some) f := by
  rw [rabinowitschPoly_def, map_sub, map_one, map_mul, eval_X, eval_rename]

@[simp]
theorem map_rabinowitschPoly {S : Type*} [CommRing S] (φ : R →+* S) (f : MvPolynomial σ R) :
    map φ (rabinowitschPoly f) = rabinowitschPoly (map φ f) := by
  simp [rabinowitschPoly_def, map_rename]

/-- The **Rabinowitsch ideal** `I.map (rename Option.some) ⊔ Ideal.span {rabinowitschPoly f}` in
`MvPolynomial (Option σ) R`, extending `I` to `Option σ` and adjoining `1 - X none * f`. -/
noncomputable def rabinowitschIdeal (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    Ideal (MvPolynomial (Option σ) R) :=
  I.map (rename (R := R) (σ := σ) Option.some) ⊔ Ideal.span {rabinowitschPoly f}

/-- Definitional expansion of `MvPolynomial.rabinowitschIdeal`. -/
theorem rabinowitschIdeal_def (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    rabinowitschIdeal I f =
      I.map (rename (R := R) (σ := σ) Option.some) ⊔ Ideal.span {rabinowitschPoly f} :=
  rfl

/-- Every generator `p ∈ I` embeds into `rabinowitschIdeal I f` along `rename Option.some`. -/
theorem rename_some_mem_rabinowitschIdeal {I : Ideal (MvPolynomial σ R)} {f p : MvPolynomial σ R}
    (hp : p ∈ I) : rename Option.some p ∈ rabinowitschIdeal I f :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp)

/-- The Rabinowitsch polynomial `rabinowitschPoly f` belongs to `rabinowitschIdeal I f`. -/
theorem rabinowitschPoly_mem_rabinowitschIdeal (I : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) : rabinowitschPoly f ∈ rabinowitschIdeal I f :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

private lemma rabinowitschIdeal_eq_sup_span_sub_one (I : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) :
    rabinowitschIdeal I f =
      I.map (rename (R := R) (σ := σ) Option.some) ⊔
        Ideal.span {rename Option.some f * X none - 1} := by
  have hneg : rabinowitschPoly f = -(rename Option.some f * X none - 1) := by
    rw [rabinowitschPoly_def]
    ring
  rw [rabinowitschIdeal_def, hneg, Ideal.span_singleton_neg]

/-- **Saturation contraction of the Rabinowitsch ideal**: over any commutative ring `R` and any
variable index type `σ`, a polynomial `g : MvPolynomial σ R` belongs to the contraction of
`rabinowitschIdeal I f` along `rename Option.some` if and only if `f ^ n * g ∈ I` for some `n`. -/
theorem mem_comap_rename_some_rabinowitschIdeal_iff {I : Ideal (MvPolynomial σ R)}
    {f g : MvPolynomial σ R} :
    g ∈ (rabinowitschIdeal I f).comap (rename (R := R) (σ := σ) Option.some) ↔
      ∃ n : ℕ, f ^ n * g ∈ I := by
  rw [rabinowitschIdeal_eq_sup_span_sub_one]
  exact Ideal.mem_comap_rename_some_map_rename_some_sup_span_iff

/-- Contracting `rabinowitschIdeal I f` along `rename Option.some` agrees with contracting the
extended ideal `I.map (algebraMap _ S)` back from any localization `S` away from `f`. -/
theorem comap_rename_some_rabinowitschIdeal (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R)
    (S : Type*) [CommRing S] [Algebra (MvPolynomial σ R) S] [IsLocalization.Away f S] :
    (rabinowitschIdeal I f).comap
        (rename (R := R) (σ := σ) Option.some : MvPolynomial σ R →+* MvPolynomial (Option σ) R) =
      (I.map (algebraMap _ S)).comap (algebraMap _ S) := by
  rw [rabinowitschIdeal_eq_sup_span_sub_one]
  exact Ideal.comap_rename_some_map_rename_some_sup_span I f S

/-- **Algebraic Rabinowitsch criterion (`1`-membership form)**: over any commutative ring `R` and
any variable index type `σ`, `(1 : MvPolynomial (Option σ) R) ∈ rabinowitschIdeal I f` holds if and
only if `f ∈ I.radical`. -/
theorem one_mem_rabinowitschIdeal_iff_mem_radical {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} :
    (1 : MvPolynomial (Option σ) R) ∈ rabinowitschIdeal I f ↔ f ∈ I.radical := by
  have h1 : (1 : MvPolynomial (Option σ) R) ∈ rabinowitschIdeal I f ↔
      (1 : MvPolynomial σ R) ∈
        (rabinowitschIdeal I f).comap (rename (R := R) (σ := σ) Option.some) := by
    simp
  rw [h1, mem_comap_rename_some_rabinowitschIdeal_iff, Ideal.mem_radical_iff]
  simp

/-- **Algebraic Rabinowitsch theorem**: over any commutative ring `R` and any variable index type
`σ`, `rabinowitschIdeal I f = ⊤` holds if and only if `f ∈ I.radical`. -/
theorem rabinowitschIdeal_eq_top_iff_mem_radical {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} :
    rabinowitschIdeal I f = ⊤ ↔ f ∈ I.radical :=
  (Ideal.eq_top_iff_one _).trans one_mem_rabinowitschIdeal_iff_mem_radical

@[simp]
theorem rabinowitschIdeal_zero (I : Ideal (MvPolynomial σ R)) :
    rabinowitschIdeal I 0 = ⊤ :=
  rabinowitschIdeal_eq_top_iff_mem_radical.mpr (zero_mem I.radical)

@[simp]
theorem rabinowitschIdeal_top (f : MvPolynomial σ R) :
    rabinowitschIdeal (⊤ : Ideal (MvPolynomial σ R)) f = ⊤ :=
  rabinowitschIdeal_eq_top_iff_mem_radical.mpr (Ideal.le_radical Submodule.mem_top)

end RabinowitschCommRing

/-! ### Rabinowitsch Zero-Locus Fiber Equivalence -/

section RabinowitschField

variable {k σ : Type*} [Field k]

section FixedExtension

variable {K : Type*} [Field K] [Algebra k K]

/-- A point `y : Option σ → K` lies in `zeroLocus K (rabinowitschIdeal I f)` if and only if its base
projection `y ∘ Option.some` lies in `zeroLocus K I` and `y none` is a multiplicative inverse to
`aeval (y ∘ Option.some) f`. -/
theorem mem_zeroLocus_rabinowitschIdeal_iff {I : Ideal (MvPolynomial σ k)}
    {f : MvPolynomial σ k} {y : Option σ → K} :
    y ∈ zeroLocus K (rabinowitschIdeal I f) ↔
      (y ∘ Option.some) ∈ zeroLocus K I ∧ y none * aeval (y ∘ Option.some) f = 1 := by
  have hspan : y ∈ zeroLocus K (Ideal.span {rabinowitschPoly f}) ↔
      y none * aeval (y ∘ Option.some) f = 1 := by
    rw [zeroLocus_span]
    change (∀ p ∈ ({rabinowitschPoly f} : Set _), aeval y p = 0) ↔ _
    rw [Set.forall_mem_singleton, aeval_rabinowitschPoly, sub_eq_zero, eq_comm]
  rw [rabinowitschIdeal_def, zeroLocus_sup]
  exact (Set.mem_inter_iff _ _ _).trans (and_congr mem_zeroLocus_map_rename_iff hspan)

end FixedExtension

/-- Explicit choice-free bijection between `zeroLocus K (rabinowitschIdeal I f)` and the principal
open subset `{x : σ → K // x ∈ zeroLocus K I ∧ aeval x f ≠ 0}`, projecting `y ↦ y ∘ Option.some`
and reconstructing the auxiliary coordinate as `(aeval x f)⁻¹`. -/
noncomputable def zeroLocusRabinowitschEquiv (K : Type*) [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    zeroLocus K (rabinowitschIdeal I f) ≃
      {x : σ → K // x ∈ zeroLocus K I ∧ aeval x f ≠ 0} where
  toFun y :=
    ⟨y.val ∘ Option.some,
      (mem_zeroLocus_rabinowitschIdeal_iff.mp y.property).1,
      right_ne_zero_of_mul_eq_one (mem_zeroLocus_rabinowitschIdeal_iff.mp y.property).2⟩
  invFun x :=
    ⟨fun o ↦ o.elim (aeval x.val f)⁻¹ x.val,
      mem_zeroLocus_rabinowitschIdeal_iff.mpr ⟨x.property.1, inv_mul_cancel₀ x.property.2⟩⟩
  left_inv y := by
    ext o
    cases o with
    | none =>
      exact (eq_inv_of_mul_eq_one_left (mem_zeroLocus_rabinowitschIdeal_iff.mp y.property).2).symm
    | some s => rfl
  right_inv x := Subtype.ext rfl

section EquivAPI

variable {K : Type*} [Field K] [Algebra k K] {I : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k}

@[simp, grind =]
theorem zeroLocusRabinowitschEquiv_apply (y : zeroLocus K (rabinowitschIdeal I f)) (s : σ) :
    (zeroLocusRabinowitschEquiv K I f y : σ → K) s = (y : Option σ → K) (Option.some s) :=
  rfl

@[simp, grind =]
theorem zeroLocusRabinowitschEquiv_symm_apply
    (x : {x : σ → K // x ∈ zeroLocus K I ∧ aeval x f ≠ 0}) (o : Option σ) :
    ((zeroLocusRabinowitschEquiv K I f).symm x : Option σ → K) o =
      o.elim (aeval (x : σ → K) f)⁻¹ (x : σ → K) :=
  rfl

/-- Over any extension of fields `K / k`, `zeroLocus K (rabinowitschIdeal I f)` is empty if and only
if `f` vanishes at every `K`-point of `zeroLocus K I`. -/
theorem zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal :
    zeroLocus K (rabinowitschIdeal I f) = ∅ ↔ f ∈ vanishingIdeal k (zeroLocus K I) := by
  rw [← Set.isEmpty_coe_sort, (zeroLocusRabinowitschEquiv K I f).isEmpty_congr,
    isEmpty_subtype, mem_vanishingIdeal_iff]
  simp only [not_and, Classical.not_not]

/-- Over any extension of fields `K / k`, `zeroLocus K (rabinowitschIdeal I f)` is nonempty if and
only if `f` does not belong to `vanishingIdeal k (zeroLocus K I)`. -/
theorem zeroLocus_rabinowitschIdeal_nonempty_iff_notMem_vanishingIdeal :
    (zeroLocus K (rabinowitschIdeal I f)).Nonempty ↔ f ∉ vanishingIdeal k (zeroLocus K I) := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq,
    zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal]

end EquivAPI

end RabinowitschField

/-! ### Weak and Strong Nullstellensatz via Rabinowitsch -/

section WeakNullstellensatzCorollaries

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- **Weak Nullstellensatz (`1`-membership form)**: over an algebraically closed extension field `K`
of `k` and a finite variable index type `σ`, `(1 : MvPolynomial σ k) ∈ I` holds if and only if
`zeroLocus K I = ∅`. -/
theorem one_mem_iff_zeroLocus_eq_empty {I : Ideal (MvPolynomial σ k)} :
    (1 : MvPolynomial σ k) ∈ I ↔ zeroLocus K I = ∅ := by
  rw [← Ideal.eq_top_iff_one, ← zeroLocus_eq_empty_iff (K := K)]

/-- **Weak Nullstellensatz (nonemptiness form)**: over an algebraically closed extension field `K`
of `k` and a finite variable index type `σ`, `zeroLocus K I` is nonempty if and only if `I ≠ ⊤`. -/
theorem zeroLocus_nonempty_iff_ne_top {I : Ideal (MvPolynomial σ k)} :
    (zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, zeroLocus_eq_empty_iff]

/-- **Weak Nullstellensatz (`1`-avoidance form)**: over an algebraically closed extension field `K`
of `k` and a finite variable index type `σ`, `zeroLocus K I` is nonempty if and only if
`(1 : MvPolynomial σ k) ∉ I`. -/
theorem zeroLocus_nonempty_iff_one_notMem {I : Ideal (MvPolynomial σ k)} :
    (zeroLocus K I).Nonempty ↔ (1 : MvPolynomial σ k) ∉ I := by
  rw [zeroLocus_nonempty_iff_ne_top, ne_eq, Ideal.eq_top_iff_one]

end WeakNullstellensatzCorollaries

section WeakStrongEquivalence

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

section ArbitraryIndex

variable {σ : Type*}

/-- For any ideal `I` satisfying the strong Nullstellensatz identity `vanishingIdeal k (zeroLocus K
I) = I.radical`, its `K`-zero locus is empty if and only if `I = ⊤`. -/
theorem zeroLocus_eq_empty_iff_eq_top_of_vanishingIdeal_eq_radical {I : Ideal (MvPolynomial σ k)}
    (h : vanishingIdeal k (zeroLocus K I) = I.radical) :
    zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun hemp ↦ ?_, fun htop ↦ by simp [htop]⟩
  rw [← I.radical_eq_top, ← h, hemp, vanishingIdeal_empty]

/-- **Rabinowitsch deduction of the strong Nullstellensatz**: for any extension of fields `K / k`
and any ideal `I : Ideal (MvPolynomial σ k)`, if every Rabinowitsch ideal `rabinowitschIdeal I f`
with empty `K`-zero locus is the unit ideal, then `vanishingIdeal k (zeroLocus K I) = I.radical`. -/
theorem vanishingIdeal_zeroLocus_eq_radical_of_option_weak {I : Ideal (MvPolynomial σ k)}
    (hweak : ∀ f : MvPolynomial σ k,
      zeroLocus K (rabinowitschIdeal I f) = ∅ → rabinowitschIdeal I f = ⊤) :
    vanishingIdeal k (zeroLocus K I) = I.radical := by
  refine le_antisymm (fun f hf ↦ ?_) (radical_le_vanishingIdeal_zeroLocus I)
  exact rabinowitschIdeal_eq_top_iff_mem_radical.mp
    (hweak f (zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal.mpr hf))

end ArbitraryIndex

/-- **Equivalence of the weak and strong Nullstellensatz**: for an arbitrary extension of fields
`K / k` (without assuming `K` is algebraically closed), the weak Nullstellensatz holds for all
ideals of `MvPolynomial (Fin n) k` across all `n : ℕ` if and only if the strong Nullstellensatz
holds for all ideals of `MvPolynomial (Fin n) k` across all `n : ℕ`. -/
theorem forall_fin_zeroLocus_eq_empty_iff_eq_top_iff_vanishingIdeal_eq_radical :
    (∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)), zeroLocus K I = ∅ ↔ I = ⊤) ↔
      (∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
        vanishingIdeal k (zeroLocus K I) = I.radical) := by
  refine ⟨fun hweak n I ↦ ?_, fun hstrong n I ↦
    zeroLocus_eq_empty_iff_eq_top_of_vanishingIdeal_eq_radical (hstrong n I)⟩
  refine vanishingIdeal_zeroLocus_eq_radical_of_option_weak fun f hf ↦ ?_
  let Φ : MvPolynomial (Option (Fin n)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    renameEquiv k (_root_.finSuccEquiv n).symm
  have hmap_empty : zeroLocus K ((rabinowitschIdeal I f).map Φ.toRingHom) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, zeroLocus_map_algEquiv_nonempty_iff Φ,
      Set.not_nonempty_iff_eq_empty]
    exact hf
  have hmap_top : (rabinowitschIdeal I f).map Φ.toRingHom = ⊤ :=
    (hweak (n + 1) _).mp hmap_empty
  rw [← Ideal.comap_map_of_bijective (I := rabinowitschIdeal I f) Φ.toRingHom Φ.bijective,
    hmap_top, Ideal.comap_top]

end WeakStrongEquivalence

/-! ### Maximal Ideals and Radical-Variety Bijection -/

section PointIdealField

variable {K σ : Type*} [Field K]

/-- Over any field `K` and variable index type `σ`, the vanishing ideal of `{a}` in
`MvPolynomial σ K` is generated by the linear coordinate shifts `X s - C (a s)`. -/
theorem vanishingIdeal_singleton_eq_span_X_sub_C (a : σ → K) :
    vanishingIdeal K ({a} : Set (σ → K)) = Ideal.span (Set.range fun s : σ ↦ X s - C (a s)) := by
  rw [← ker_eval]
  ext f
  simp [RingHom.mem_ker]

/-- Over any field `K` and variable index type `σ`, the `K`-zero locus of
`Ideal.span (Set.range fun s ↦ X s - C (a s))` is `{a}`. -/
@[simp]
theorem zeroLocus_span_X_sub_C (a : σ → K) :
    zeroLocus K (Ideal.span (Set.range fun s : σ ↦ X s - C (a s))) = {a} := by
  ext b
  simp only [zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_eq_eval, map_sub,
    eval_X, eval_C, sub_eq_zero, Set.mem_singleton_iff, funext_iff]

/-- Over any field `K` and variable index type `σ`, `zeroLocus K (vanishingIdeal K {a}) = {a}`. -/
@[simp]
theorem zeroLocus_vanishingIdeal_singleton (a : σ → K) :
    zeroLocus K (vanishingIdeal K ({a} : Set (σ → K))) = {a} := by
  rw [vanishingIdeal_singleton_eq_span_X_sub_C, zeroLocus_span_X_sub_C]

/-- Over any field `K` and variable index type `σ`, the coordinate-shift ideal
`Ideal.span (Set.range fun s ↦ X s - C (a s))` is maximal in `MvPolynomial σ K`. -/
theorem isMaximal_span_X_sub_C (a : σ → K) :
    (Ideal.span (Set.range fun s : σ ↦ X s - C (a s))).IsMaximal :=
  vanishingIdeal_singleton_eq_span_X_sub_C a ▸ inferInstance

end PointIdealField

section MaximalIdealBijection

/-- Canonical bijection between affine space `σ → K` and maximal ideals of `MvPolynomial σ K` over
an algebraically closed field `K` and finite `σ`, sending `a` to `⟨X s - C (a s) : s : σ⟩`. -/
noncomputable def pointEquivMaximalIdeal (K σ : Type*) [Field K] [IsAlgClosed K] [Finite σ] :
    (σ → K) ≃ {m : Ideal (MvPolynomial σ K) // m.IsMaximal} where
  toFun a := ⟨Ideal.span (Set.range fun s : σ ↦ X s - C (a s)), isMaximal_span_X_sub_C a⟩
  invFun m := (eq_vanishingIdeal_singleton_of_isMaximal K m.property).choose
  left_inv a := by
    have hm := (eq_vanishingIdeal_singleton_of_isMaximal K (isMaximal_span_X_sub_C a)).choose_spec
    have hloc := congrArg (zeroLocus K) hm
    rw [zeroLocus_span_X_sub_C, zeroLocus_vanishingIdeal_singleton,
      Set.singleton_eq_singleton_iff] at hloc
    exact hloc.symm
  right_inv m := Subtype.ext <| by
    dsimp only
    rw [← vanishingIdeal_singleton_eq_span_X_sub_C]
    exact (eq_vanishingIdeal_singleton_of_isMaximal K m.property).choose_spec.symm

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Definitional subtype formula for `MvPolynomial.pointEquivMaximalIdeal`. -/
theorem pointEquivMaximalIdeal_def (a : σ → K) :
    pointEquivMaximalIdeal K σ a =
      ⟨Ideal.span (Set.range fun s : σ ↦ X s - C (a s)), isMaximal_span_X_sub_C a⟩ := rfl

@[simp, grind =]
theorem pointEquivMaximalIdeal_apply_coe (a : σ → K) :
    (pointEquivMaximalIdeal K σ a : Ideal (MvPolynomial σ K)) =
      Ideal.span (Set.range fun s : σ ↦ X s - C (a s)) := rfl

/-- For every `a : σ → K`, `pointEquivMaximalIdeal K σ a` coincides with `vanishingIdeal K {a}`. -/
theorem pointEquivMaximalIdeal_apply_eq_vanishingIdeal (a : σ → K) :
    (pointEquivMaximalIdeal K σ a : Ideal (MvPolynomial σ K)) =
      vanishingIdeal K ({a} : Set (σ → K)) :=
  (vanishingIdeal_singleton_eq_span_X_sub_C a).symm

/-- The `K`-zero locus of `pointEquivMaximalIdeal K σ a` is `{a}`. -/
@[grind =]
theorem zeroLocus_pointEquivMaximalIdeal (a : σ → K) :
    zeroLocus K (pointEquivMaximalIdeal K σ a : Ideal (MvPolynomial σ K)) = {a} := by
  rw [pointEquivMaximalIdeal_apply_coe, zeroLocus_span_X_sub_C]

/-- Every maximal ideal `m` of `MvPolynomial σ K` equals the vanishing ideal of
`(pointEquivMaximalIdeal K σ).symm m`. -/
@[simp, grind =]
theorem vanishingIdeal_singleton_pointEquivMaximalIdeal_symm
    (m : {m : Ideal (MvPolynomial σ K) // m.IsMaximal}) :
    vanishingIdeal K ({(pointEquivMaximalIdeal K σ).symm m} : Set (σ → K)) = m.val := by
  rw [vanishingIdeal_singleton_eq_span_X_sub_C, ← pointEquivMaximalIdeal_apply_coe,
    Equiv.apply_symm_apply]

/-- Over an algebraically closed field `K` and finite `σ`, the zero locus of any maximal ideal `m`
of `MvPolynomial σ K` is `{(pointEquivMaximalIdeal K σ).symm m}`. -/
theorem zeroLocus_maximalIdeal_eq_singleton_symm
    (m : {m : Ideal (MvPolynomial σ K) // m.IsMaximal}) :
    zeroLocus K m.val = {(pointEquivMaximalIdeal K σ).symm m} := by
  rw [← vanishingIdeal_singleton_pointEquivMaximalIdeal_symm m, zeroLocus_vanishingIdeal_singleton]

end MaximalIdealBijection

section RadicalVarietyCorrespondence

section ArbitraryExtension

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Over any field extension `K / k` and variable index type `σ`, `vanishingIdeal k U` is a radical
ideal for every subset `U : Set (σ → K)`. -/
theorem vanishingIdeal_isRadical (U : Set (σ → K)) : (vanishingIdeal k U).IsRadical := by
  intro f ⟨n, hn⟩
  rw [mem_vanishingIdeal_iff] at hn ⊢
  exact fun x hx ↦ eq_zero_of_pow_eq_zero (by rw [← map_pow, hn x hx])

/-- Galois-closure identity: `zeroLocus K (vanishingIdeal k (zeroLocus K I)) = zeroLocus K I`. -/
@[simp]
theorem zeroLocus_vanishingIdeal_zeroLocus (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K (vanishingIdeal k (zeroLocus K I)) = zeroLocus K I :=
  le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I))
    (zeroLocus_vanishingIdeal_le (zeroLocus K I))

end ArbitraryExtension

/-- Inclusion-reversing order isomorphism between radical ideals of `MvPolynomial σ K` and affine
algebraic subsets `Z = zeroLocus K (Ideal.span S)` of `σ → K` over algebraically closed `K` and
finite `σ`. -/
noncomputable def radicalIdealOrderIsoAlgebraicSet (K σ : Type*) [Field K] [IsAlgClosed K]
    [Finite σ] :
    {I : Ideal (MvPolynomial σ K) // I.IsRadical} ≃o
      {Z : Set (σ → K) // ∃ S : Set (MvPolynomial σ K), Z = zeroLocus K (Ideal.span S)}ᵒᵈ where
  toFun I := OrderDual.toDual ⟨zeroLocus K I.val, ⟨(I.val : Set (MvPolynomial σ K)),
    by rw [Ideal.span_eq]⟩⟩
  invFun Z := ⟨vanishingIdeal K (OrderDual.ofDual Z).val, vanishingIdeal_isRadical _⟩
  left_inv I := Subtype.ext <| by
    simp only [OrderDual.ofDual_toDual, vanishingIdeal_zeroLocus_eq_radical, I.property.radical]
  right_inv Z := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    obtain ⟨S, hS⟩ := (OrderDual.ofDual Z).property
    dsimp only [OrderDual.ofDual_toDual]
    rw [hS, zeroLocus_vanishingIdeal_zeroLocus]
  map_rel_iff' {I J} := by
    change zeroLocus K J.val ≤ zeroLocus K I.val ↔ I.val ≤ J.val
    refine ⟨fun h ↦ ?_, fun h ↦ zeroLocus_anti_mono h⟩
    rw [← I.property.radical, ← J.property.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K),
      ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    exact vanishingIdeal_anti_mono h

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

/-- Definitional formula for `MvPolynomial.radicalIdealOrderIsoAlgebraicSet`. -/
theorem radicalIdealOrderIsoAlgebraicSet_def
    (I : {I : Ideal (MvPolynomial σ K) // I.IsRadical}) :
    radicalIdealOrderIsoAlgebraicSet K σ I =
      OrderDual.toDual ⟨zeroLocus K I.val, ⟨(I.val : Set (MvPolynomial σ K)),
        by rw [Ideal.span_eq]⟩⟩ := rfl

@[simp, grind =]
theorem radicalIdealOrderIsoAlgebraicSet_apply_coe
    (I : {I : Ideal (MvPolynomial σ K) // I.IsRadical}) :
    ↑(OrderDual.ofDual (radicalIdealOrderIsoAlgebraicSet K σ I)) = zeroLocus K I.val := rfl

@[simp, grind =]
theorem radicalIdealOrderIsoAlgebraicSet_symm_apply_coe
    (Z : {Z : Set (σ → K) // ∃ S : Set (MvPolynomial σ K), Z = zeroLocus K (Ideal.span S)}ᵒᵈ) :
    ((radicalIdealOrderIsoAlgebraicSet K σ).symm Z : Ideal (MvPolynomial σ K)) =
      vanishingIdeal K (OrderDual.ofDual Z).val := rfl

end RadicalVarietyCorrespondence

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- In `MvPolynomial (Fin 1) ℚ`, the coordinate generator `X 0` does not lie in the non-radical
principal ideal `Ideal.span {X 0 ^ 2}`. -/
theorem X_zero_notMem_span_X_zero_sq_rat :
    (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∉ Ideal.span {X (0 : Fin 1) ^ 2} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ := aeval fun _ ↦ Polynomial.X
  have hφ := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (congrArg φ hq)
  simp only [φ, map_mul, map_pow, aeval_X, Polynomial.coeff_X_one,
    Polynomial.coeff_X_pow_mul'] at hφ
  norm_num at hφ

/-- Positive Rabinowitsch witness on `MvPolynomial (Fin 1) ℚ`: although `X 0 ∉ Ideal.span {X 0 ^
2}`, `X 0` belongs to `(Ideal.span {X 0 ^ 2}).radical` and hence `rabinowitschIdeal (Ideal.span
{X 0 ^ 2}) (X 0) = ⊤`. -/
theorem rabinowitschIdeal_span_X_zero_sq_X_zero_eq_top :
    rabinowitschIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2})
      (X (0 : Fin 1)) = ⊤ :=
  rabinowitschIdeal_eq_top_iff_mem_radical.mpr ⟨2, Ideal.mem_span_singleton_self _⟩

/-- Negative Rabinowitsch witness on `MvPolynomial (Fin 1) ℚ`: `1` does not belong to
`(Ideal.span {X 0 ^ 2}).radical`, so `rabinowitschIdeal (Ideal.span {X 0 ^ 2}) 1 ≠ ⊤`. -/
theorem rabinowitschIdeal_span_X_zero_sq_one_ne_top :
    rabinowitschIdeal (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) 1 ≠ ⊤ := by
  rw [ne_eq, rabinowitschIdeal_eq_top_iff_mem_radical]
  rintro ⟨n, hn⟩
  rw [one_pow, Ideal.mem_span_singleton] at hn
  obtain ⟨q, hq⟩ := hn
  have h0 := congrArg (eval (0 : Fin 1 → ℚ)) hq
  simp at h0

/-- Sharpness witness showing that `[IsAlgClosed K]` is indispensable in the weak Nullstellensatz:
over `ℚ`, the principal ideal `Ideal.span {X 0 ^ 2 + 1}` in `MvPolynomial (Fin 1) ℚ` is proper
(`≠ ⊤`) yet its `ℚ`-valued zero locus `zeroLocus ℚ (Ideal.span {X 0 ^ 2 + 1})` is empty. -/
theorem span_X_zero_sq_add_one_ne_top_and_zeroLocus_rat_eq_empty :
    Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1} ≠ ⊤ ∧
      zeroLocus ℚ (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1}) = ∅ := by
  refine ⟨?_, ?_⟩
  · rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ := aeval fun _ ↦ Polynomial.X
    have hφ : (1 : Polynomial ℚ) = (Polynomial.X ^ 2 + 1) * φ q := by
      simpa only [φ, map_one, map_mul, map_add, map_pow, aeval_X] using congrArg φ hq
    have hq0 : φ q ≠ 0 := fun h0 ↦ one_ne_zero (by rwa [h0, mul_zero] at hφ)
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).coeff 2 ≠ 0 := by simp [Polynomial.coeff_one]
    have hX0 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) ≠ 0 :=
      fun h0 ↦ h2 (by simp [h0])
    have hle : 2 ≤ (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree :=
      Polynomial.le_natDegree_of_ne_zero h2
    have hdeg := congrArg Polynomial.natDegree hφ
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hX0 hq0] at hdeg
    omega
  · rw [zeroLocus_span, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hx0 : aeval x ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1) = 0 :=
      hx _ (Set.mem_singleton _)
    simp only [map_add, map_pow, aeval_X, map_one] at hx0
    have h1 : (1 : ℚ) ≤ x 0 ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg (x 0))
    rw [hx0] at h1
    exact absurd h1 (by norm_num)

/-- Over `ℚ`, the vanishing ideal of the empty rational zero locus of `Ideal.span {X 0 ^ 2 + 1}` in
`MvPolynomial (Fin 1) ℚ` is `⊤`. -/
theorem vanishingIdeal_zeroLocus_span_X_zero_sq_add_one_eq_top_rat :
    vanishingIdeal ℚ
      (zeroLocus ℚ (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1})) = ⊤ := by
  rw [span_X_zero_sq_add_one_ne_top_and_zeroLocus_rat_eq_empty.2, vanishingIdeal_empty]

/-- Sharpness witness showing that `[IsAlgClosed K]` is indispensable in the strong Nullstellensatz:
over `ℚ`, `(Ideal.span {X 0 ^ 2 + 1}).radical` is strictly contained in
`vanishingIdeal ℚ (zeroLocus ℚ (Ideal.span {X 0 ^ 2 + 1}))`. -/
theorem radical_lt_vanishingIdeal_zeroLocus_span_X_zero_sq_add_one_rat :
    (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1}).radical <
      vanishingIdeal ℚ
        (zeroLocus ℚ (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2 + 1})) := by
  rw [vanishingIdeal_zeroLocus_span_X_zero_sq_add_one_eq_top_rat, lt_top_iff_ne_top, ne_eq,
    Ideal.radical_eq_top]
  exact span_X_zero_sq_add_one_ne_top_and_zeroLocus_rat_eq_empty.1

end Witnesses

end MvPolynomial
