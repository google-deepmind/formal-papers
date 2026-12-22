module

public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic
public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Homotopy
public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.LongExact
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.RingTheory.KoszulComplex.Cohomology

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Poincaré self-duality and top Koszul homology

For a commutative ring `R`, a natural number `r`, an `R`-module `M` equipped with a finite basis
`b : Module.Basis (Fin r) R M`, an `R`-linear functional `φ : Module.Dual R M`, and an `R`-module
`N`, the exterior powers `⋀[R]^q M` vanish for `r < q`, and the top exterior power `⋀[R]^r M`
is identified with `R` via the volume orientation `b.exteriorPowerTopEquiv`. Pairing complementary
exterior powers `⋀[R]^p M` and `⋀[R]^q M` (`p + q = r`) into `R` and twisting by the reflection
sign `(-1 : R) ^ Nat.choose p 2` yields an `R`-linear isomorphism
`(⋀[R]^p M ⊗[R] N) ≃ₗ[R] (⋀[R]^q M →ₗ[R] N)` that intertwines the homological Koszul differential
with the cohomological coboundary, inducing Poincaré duality between Koszul homology `H_p(φ; N)`
and Koszul cohomology `H^q(Hom_R(K(φ), N))`.

As an application, `H^0(Hom_R(K(φ), N))` is canonically identified for arbitrary `(M, φ)` with the
ideal-torsion submodule `Submodule.torsionBySet R N (LinearMap.range φ)`, whence in finite rank `r`
one obtains `H_r(φ; N) ≃ₗ[R] Submodule.torsionBySet R N (LinearMap.range φ)` and
`H^r(Hom_R(K(φ), N)) ≃ₗ[R] N ⧸ (LinearMap.range φ • ⊤)` together with sequence specializations for
`x : Fin r → R` and `[Nontrivial]` witnesses in rank `r = 2` over `ℤ` and `ZMod 6`.

## Main declarations

* `TauCeti.subsingleton_exteriorPower_of_lt`, `TauCeti.subsingleton_koszulModuleComplex_X_of_lt`,
  `TauCeti.subsingleton_koszulModuleComplex_homology_of_lt`, and
  `TauCeti.koszulModuleComplex.subsingleton_homology_fin_of_lt`: vanishing of exterior powers,
  coefficient Koszul chain modules, and Koszul homology in degrees strictly above `r`.
* `TauCeti.koszulWedgeToTop` and `TauCeti.koszulDifferential_wedge_add_eq_zero`: degree-transported
  wedge product `⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] ⋀[R]^r M` and the complementary graded Leibniz rule
  for `koszulDifferential`.
* `TauCeti.koszulWedgePairing` and `TauCeti.koszulWedgePairing_exteriorPower_apply`: the
  `b`-oriented complementary wedge pairing `⋀[R]^p M →ₗ[R] ⋀[R]^q M →ₗ[R] R` and its evaluation on
  exterior-power basis elements.
* `TauCeti.koszulPoincareMap`, `TauCeti.koszulPoincareEquiv`,
  `TauCeti.koszulPoincareMap_comp_koszulModuleDifferential`, and
  `TauCeti.koszulPoincareHomologyEquiv`: the `(-1) ^ Nat.choose p 2`-signed Poincaré isomorphism,
  its explicit inverse on exterior-power bases, differential-coboundary intertwining, and
  homology–cohomology duality `H_p(φ; N) ≃ₗ[R] H^q(Hom_R(K(φ), N))`.
* `TauCeti.koszulCohomologyZeroTorsionEquiv`, `TauCeti.koszulTopHomologyTorsionEquiv`,
  `TauCeti.koszulTopHomologySpanTorsionEquiv`, `TauCeti.koszulTopCohomologyQuotEquiv`, and
  `TauCeti.koszulTopCohomologySpanQuotEquiv`: identifications of degree-zero Koszul cohomology and
  top-degree Koszul homology with ideal torsion, and of top-degree Koszul cohomology with
  `N ⧸ (I • ⊤)`.
* `TauCeti.koszulModuleComplex.subsingleton_homology_two_int_two_three`,
  `TauCeti.koszulModuleComplex.nontrivial_homology_two_zmod_six_two_four`, and
  `TauCeti.koszulComplex.nontrivial_cohomology_two_zmod_six_two_four`: concrete rank-`2` separation
  witnesses over `ℤ` and `ZMod 6`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory CliffordAlgebra Limits
open scoped TensorProduct

namespace TauCeti

open PaperLib

section TopVanishingAndLeibniz

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}

/-- If `M` admits a basis indexed by `Fin r`, then every exterior power `⋀[R]^q M` with `r < q` is
a subsingleton (over any commutative ring `R`, including the zero ring and `r = 0`). -/
theorem subsingleton_exteriorPower_of_lt (b : Module.Basis (Fin r) R M) {q : ℕ} (hq : r < q) :
    Subsingleton (⋀[R]^q M) := by
  have : IsEmpty (Set.powersetCard (Fin r) q) := by
    rw [Set.powersetCard.eq_empty_iff.mpr (by simpa using hq)]
    exact Set.isEmpty_coe_sort.mpr rfl
  exact (b.exteriorPower q).repr.toEquiv.subsingleton_congr.mpr inferInstance

/-- If `M` admits a basis indexed by `Fin r`, then the `q`-th chain module `K_q(φ; N)` of the
coefficient Koszul complex vanishes whenever `r < q`. -/
theorem subsingleton_koszulModuleComplex_X_of_lt (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N] {q : ℕ} (hq : r < q) :
    Subsingleton ((koszulModuleComplex φ N).X q) := by
  have : Subsingleton (⋀[R]^q M) := subsingleton_exteriorPower_of_lt b hq
  change Subsingleton (⋀[R]^q M ⊗[R] N)
  infer_instance

/-- If `M` admits a basis indexed by `Fin r`, then the `q`-th Koszul homology module `H_q(φ; N)`
vanishes whenever `r < q`. -/
theorem subsingleton_koszulModuleComplex_homology_of_lt (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N] {q : ℕ} (hq : r < q) :
    Subsingleton ((koszulModuleComplex φ N).homology q) := by
  let K := koszulModuleComplex φ N
  have : Subsingleton (K.X q) := subsingleton_koszulModuleComplex_X_of_lt b φ N hq
  have : Subsingleton (K.cycles q) :=
    (HomologicalComplex.moduleCat_iCycles_injective K q).subsingleton
  exact Function.Surjective.subsingleton (HomologicalComplex.moduleCat_homologyπ_surjective K q)

/-- For a tuple `x : Fin r → R` and any `R`-module `N`, the sequence Koszul homology `H_q(x; N)`
vanishes in every degree `q` strictly above `r`. -/
theorem koszulModuleComplex.subsingleton_homology_fin_of_lt (x : Fin r → R) (N : Type w)
    [AddCommGroup N] [Module R N] {q : ℕ} (hq : r < q) :
    Subsingleton ((koszulModuleComplex (Fintype.linearCombination R x) N).homology q) :=
  subsingleton_koszulModuleComplex_homology_of_lt (Pi.basisFun R (Fin r))
    (Fintype.linearCombination R x) N hq

/-- The `R`-bilinear wedge product `⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] ⋀[R]^r M` obtained by
transporting `exteriorPower.wedge R M k l` along an arithmetic equality `h : k + l = r`. -/
def koszulWedgeToTop (r k l : ℕ) (h : k + l = r) :
    ⋀[R]^k M →ₗ[R] ⋀[R]^l M →ₗ[R] ⋀[R]^r M :=
  (exteriorPower.wedge R M k l).compr₂ (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) h)).toLinearMap

/-- Definitional expansion of `koszulWedgeToTop` as `exteriorPower.wedge` composed with
`LinearEquiv.ofEq`. -/
theorem koszulWedgeToTop_def (r k l : ℕ) (h : k + l = r) :
    koszulWedgeToTop (R := R) (M := M) r k l h =
      (exteriorPower.wedge R M k l).compr₂
        (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· M) h)).toLinearMap :=
  (rfl)

/-- Inside `ExteriorAlgebra R M`, `koszulWedgeToTop r k l h ω η` is the algebra product `ω * η`. -/
@[simp, grind =]
theorem coe_koszulWedgeToTop_apply (r k l : ℕ) (h : k + l = r) (ω : ⋀[R]^k M) (η : ⋀[R]^l M) :
    (koszulWedgeToTop r k l h ω η : ExteriorAlgebra R M) = (ω : ExteriorAlgebra R M) * η := by
  subst h
  rfl

/-- **Complementary graded Leibniz rule for the Koszul differential**: when `M` has a basis indexed
by `Fin r` and `p + q + 1 = r`, for all `ω ∈ ⋀[R]^(p + 1) M` and `η ∈ ⋀[R]^(q + 1) M` one has
`d_p^φ(ω) ∧ η + (-1)^(p + 1) • (ω ∧ d_q^φ(η)) = 0` in `⋀[R]^r M`. -/
theorem koszulDifferential_wedge_add_eq_zero (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) {p q : ℕ} (hpq : p + q + 1 = r)
    (ω : ⋀[R]^(p + 1) M) (η : ⋀[R]^(q + 1) M) :
    koszulWedgeToTop r p (q + 1) (by omega) (koszulDifferential φ p ω) η +
      (-1 : R) ^ (p + 1) •
        koszulWedgeToTop r (p + 1) q (by omega) ω (koszulDifferential φ q η) = 0 := by
  have hsub : Subsingleton (⋀[R]^(r + 1) M) :=
    subsingleton_exteriorPower_of_lt b (Nat.lt_succ_self r)
  have htop : koszulWedgeToTop (r + 1) (p + 1) (q + 1) (by omega) ω η = 0 :=
    hsub.elim _ 0
  have hmul : (ω : ExteriorAlgebra R M) * η = 0 := by
    simpa [coe_koszulWedgeToTop_apply] using congrArg Subtype.val htop
  have hd : contractLeft (Q := (0 : QuadraticForm R M)) φ ((ω : ExteriorAlgebra R M) * η) = 0 := by
    rw [hmul, map_zero]
  rw [CliffordAlgebra.contractLeft_mul,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower ω.property, smul_mul_assoc] at hd
  apply Subtype.ext
  simpa [coe_koszulWedgeToTop_apply, coe_koszulDifferential_apply] using hd

end TopVanishingAndLeibniz

section PoincareMapAndEquiv

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}

/-- The **complementary wedge pairing** `⟨·, ·⟩_{b, p, q} : ⋀[R]^p M →ₗ[R] ⋀[R]^q M →ₗ[R] R`
associated to an ordered basis `b : Module.Basis (Fin r) R M` and `hpq : p + q = r`, sending
`(ω, η)` to `b.exteriorPowerTopEquiv (ω ∧ η)`. -/
def koszulWedgePairing (b : Module.Basis (Fin r) R M) {p q : ℕ} (hpq : p + q = r) :
    ⋀[R]^p M →ₗ[R] ⋀[R]^q M →ₗ[R] R :=
  (koszulWedgeToTop r p q hpq).compr₂ b.exteriorPowerTopEquiv.toLinearMap

/-- Definitional expansion of `koszulWedgePairing` via `koszulWedgeToTop` and
`b.exteriorPowerTopEquiv`. -/
theorem koszulWedgePairing_def (b : Module.Basis (Fin r) R M) {p q : ℕ} (hpq : p + q = r) :
    koszulWedgePairing b hpq =
      (koszulWedgeToTop r p q hpq).compr₂ b.exteriorPowerTopEquiv.toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `koszulWedgePairing` via `b.exteriorPowerTopEquiv`. -/
@[simp, grind =]
theorem koszulWedgePairing_apply (b : Module.Basis (Fin r) R M) {p q : ℕ} (hpq : p + q = r)
    (ω : ⋀[R]^p M) (η : ⋀[R]^q M) :
    koszulWedgePairing b hpq ω η =
      b.exteriorPowerTopEquiv (koszulWedgeToTop r p q hpq ω η) :=
  (rfl)

/-- On induced exterior-power basis elements `b_s` and `b_t` (`p + q = r`), `koszulWedgePairing`
evaluates to the shuffle sign `Set.powersetCard.sign s` when `s` and `t` are disjoint (i.e.
`t = sᶜ`) and to `0` otherwise, without requiring `[Nontrivial R]`. -/
theorem koszulWedgePairing_exteriorPower_apply (b : Module.Basis (Fin r) R M) {p q : ℕ}
    (hpq : p + q = r) (s : Set.powersetCard (Fin r) p) (t : Set.powersetCard (Fin r) q) :
    koszulWedgePairing b hpq (b.exteriorPower p s) (b.exteriorPower q t) =
      if Disjoint s.val t.val then ((Set.powersetCard.sign s : ℤ) : R) else 0 := by
  by_cases hst : Disjoint s.val t.val
  · have hcard : p + q = Fintype.card (Fin r) := by simpa using hpq
    have huniv : s.val ∪ t.val = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hst, hpq])
    have hunivCard : (Finset.univ : Finset (Fin r)).card = r := by simp
    have hEmb :
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hunivCard)) = id := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact (Finset.orderEmbOfFin_unique hunivCard (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
    have hbUniv : b.ExteriorAlgebra Finset.univ =
        (exteriorPower.ιMulti R r ⇑b : ExteriorAlgebra R M) := by
      have h1 : (b.ExteriorAlgebra (Set.powersetCard.ofCard hunivCard) : ExteriorAlgebra R M) =
          (b.exteriorPower r (Set.powersetCard.ofCard hunivCard) : ExteriorAlgebra R M) :=
        ExteriorAlgebra.basis_eq_coe_basis b (Set.powersetCard.ofCard hunivCard)
      simpa [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hEmb] using h1
    have hcoe : (koszulWedgeToTop r p q hpq (b.exteriorPower p s) (b.exteriorPower q t) :
        ExteriorAlgebra R M) =
        (Set.powersetCard.sign s • exteriorPower.ιMulti R r ⇑b : ⋀[R]^r M) := by
      rw [coe_koszulWedgeToTop_apply, ← exteriorPower.coe_wedge,
        exteriorPower.wedge_apply_of_disjoint b hcard hst, huniv, hbUniv,
        SetLike.val_smul_of_tower]
    have heq : koszulWedgeToTop r p q hpq (b.exteriorPower p s) (b.exteriorPower q t) =
        Set.powersetCard.sign s • exteriorPower.ιMulti R r ⇑b := Subtype.ext hcoe
    rw [koszulWedgePairing_apply, heq, map_zsmul_unit, b.exteriorPowerTopEquiv_apply_ιMulti,
      b.det_self, ite_eq_left hst, Units.smul_def, zsmul_one]
  · have h0 : koszulWedgeToTop r p q hpq (b.exteriorPower p s) (b.exteriorPower q t) = 0 := by
      apply Subtype.ext
      rw [coe_koszulWedgeToTop_apply, ← exteriorPower.coe_wedge,
        exteriorPower.wedge_apply_of_not_disjoint b hst]
      rfl
    rw [koszulWedgePairing_apply, h0, map_zero, ite_eq_right hst]

/-- Auxiliary bilinear curried map `⋀[R]^p M →ₗ[R] N →ₗ[R] (⋀[R]^q M →ₗ[R] N)` underlying
`koszulPoincareMap`. -/
private def koszulPoincareBilin (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    ⋀[R]^p M →ₗ[R] N →ₗ[R] (⋀[R]^q M →ₗ[R] N) where
  toFun ω :=
    { toFun y := ((-1 : R) ^ Nat.choose p 2) •
        (LinearMap.toSpanSingleton R N y).comp (koszulWedgePairing b hpq ω)
      map_add' y₁ y₂ := LinearMap.ext fun η ↦ by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, smul_add]
      map_smul' c y := LinearMap.ext fun η ↦ by
        simp only [LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, RingHom.id_apply]
        rw [smul_comm _ c y, smul_comm _ c] }
  map_add' ω₁ ω₂ := LinearMap.ext fun y ↦ LinearMap.ext fun η ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_add, smul_add]
  map_smul' c ω := LinearMap.ext fun y ↦ LinearMap.ext fun η ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, RingHom.id_apply, map_smul, smul_eq_mul]
    rw [mul_smul, smul_comm ((-1 : R) ^ Nat.choose p 2) c]

/-- The **Koszul-signed Poincaré homomorphism**
`Θ_{b, N, p, q} : (⋀[R]^p M ⊗[R] N) →ₗ[R] (⋀[R]^q M →ₗ[R] N)` for `hpq : p + q = r`, sending a
pure tensor `ω ⊗ₜ y` to `η ↦ ((-1 : R) ^ Nat.choose p 2 * koszulWedgePairing b hpq ω η) • y`. -/
def koszulPoincareMap (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    (⋀[R]^p M ⊗[R] N) →ₗ[R] (⋀[R]^q M →ₗ[R] N) :=
  TensorProduct.lift (koszulPoincareBilin b N hpq)

/-- Characterization of `koszulPoincareMap` on elementary tensors as a linear map into `N`. -/
theorem koszulPoincareMap_def (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) (ω : ⋀[R]^p M) (y : N) :
    koszulPoincareMap b N hpq (ω ⊗ₜ[R] y) =
      ((-1 : R) ^ Nat.choose p 2) •
        (LinearMap.toSpanSingleton R N y).comp (koszulWedgePairing b hpq ω) :=
  (rfl)

/-- Pointwise evaluation of `koszulPoincareMap` on an elementary tensor `ω ⊗ₜ[R] y` at `η`. -/
@[simp, grind =]
theorem koszulPoincareMap_tmul_apply (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r)
    (ω : ⋀[R]^p M) (y : N) (η : ⋀[R]^q M) :
    koszulPoincareMap b N hpq (ω ⊗ₜ[R] y) η =
      ((-1 : R) ^ Nat.choose p 2 * koszulWedgePairing b hpq ω η) • y := by
  simp only [koszulPoincareMap, koszulPoincareBilin, TensorProduct.lift.tmul, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    mul_smul]

/-- Explicit inverse `R`-linear map `(⋀[R]^q M →ₗ[R] N) →ₗ[R] (⋀[R]^p M ⊗[R] N)` of
`koszulPoincareMap`, expanding along the `p`-element subsets of `Fin r` and their complements. -/
private def koszulPoincareInvMap (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    (⋀[R]^q M →ₗ[R] N) →ₗ[R] (⋀[R]^p M ⊗[R] N) where
  toFun f :=
    let hpq' : p + q = Fintype.card (Fin r) := by simpa using hpq
    ∑ s : Set.powersetCard (Fin r) p,
      b.exteriorPower p s ⊗ₜ[R]
        (((-1 : R) ^ Nat.choose p 2 * ((Set.powersetCard.sign s : ℤ) : R)) •
          f (b.exteriorPower q ((Set.powersetCard.compl hpq').symm s)))
  map_add' f₁ f₂ := by
    simp only [LinearMap.add_apply, smul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [LinearMap.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_comm _ c, ← TensorProduct.tmul_smul]

private theorem sign_cast_mul_self (u : ℤˣ) : ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- **Degreewise Poincaré isomorphism for exterior powers with module coefficients**: for any
basis `b : Module.Basis (Fin r) R M`, any `R`-module `N`, and `hpq : p + q = r`, the signed
Poincaré map `koszulPoincareMap b N hpq` is an `R`-linear equivalence
`(⋀[R]^p M ⊗[R] N) ≃ₗ[R] (⋀[R]^q M →ₗ[R] N)`. -/
def koszulPoincareEquiv (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) :
    (⋀[R]^p M ⊗[R] N) ≃ₗ[R] (⋀[R]^q M →ₗ[R] N) :=
  LinearEquiv.ofLinearMap (koszulPoincareMap b N hpq) (koszulPoincareInvMap b N hpq)
    (LinearMap.ext fun f ↦ (b.exteriorPower q).ext fun t ↦ by
      let hpq' : p + q = Fintype.card (Fin r) := by simpa using hpq
      change koszulPoincareMap b N hpq (koszulPoincareInvMap b N hpq f) (b.exteriorPower q t) =
        f (b.exteriorPower q t)
      simp only [koszulPoincareInvMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        LinearMap.sum_apply, koszulPoincareMap_tmul_apply, koszulWedgePairing_exteriorPower_apply]
      rw [Finset.sum_eq_single (Set.powersetCard.compl hpq' t)]
      · have hdisj : Disjoint (Set.powersetCard.compl hpq' t).val t.val :=
          (Set.powersetCard.disjoint_iff_eq_compl hpq').mpr rfl
        rw [ite_eq_left hdisj, Equiv.symm_apply_apply, smul_smul]
        have hsign : ((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R) *
            ((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R) = 1 :=
          sign_cast_mul_self _
        have hpow : (-1 : R) ^ Nat.choose p 2 * (-1 : R) ^ Nat.choose p 2 = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hunit : ((-1 : R) ^ Nat.choose p 2 *
            ((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R)) *
            ((-1 : R) ^ Nat.choose p 2 *
            ((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R)) = 1 := by
          calc _ = ((-1 : R) ^ Nat.choose p 2 * (-1 : R) ^ Nat.choose p 2) *
              (((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R) *
                ((Set.powersetCard.sign (Set.powersetCard.compl hpq' t) : ℤ) : R)) := by ring
            _ = 1 := by rw [hpow, hsign, mul_one]
        rw [hunit, one_smul]
      · intro s _ hs
        have hnot : ¬ Disjoint s.val t.val := by
          rwa [Set.powersetCard.disjoint_iff_eq_compl hpq']
        rw [ite_eq_right hnot, mul_zero, zero_smul]
      · intro ht
        exact (ht (Finset.mem_univ _)).elim)
    (TensorProduct.ext' fun ω y ↦ by
      let hpq' : p + q = Fintype.card (Fin r) := by simpa using hpq
      change koszulPoincareInvMap b N hpq (koszulPoincareMap b N hpq (ω ⊗ₜ[R] y)) = ω ⊗ₜ[R] y
      have hrepr : ω = ∑ s : Set.powersetCard (Fin r) p,
          (b.exteriorPower p).repr ω s • b.exteriorPower p s := by
        simpa [Finsupp.sum_fintype] using ((b.exteriorPower p).sum_repr ω).symm
      conv_rhs => rw [hrepr]
      rw [TensorProduct.sum_tmul]
      simp only [koszulPoincareInvMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [koszulPoincareMap_tmul_apply]
      conv_lhs => rw [hrepr]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        koszulWedgePairing_exteriorPower_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · have hdisj : Disjoint s.val ((Set.powersetCard.compl hpq').symm s).val := by
          rw [Set.powersetCard.disjoint_iff_eq_compl hpq', Equiv.apply_symm_apply]
        rw [ite_eq_left hdisj]
        have hsign : ((Set.powersetCard.sign s : ℤ) : R) *
            ((Set.powersetCard.sign s : ℤ) : R) = 1 := sign_cast_mul_self _
        have hpow : (-1 : R) ^ Nat.choose p 2 * (-1 : R) ^ Nat.choose p 2 = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hcoeff : ((-1 : R) ^ Nat.choose p 2 * ((Set.powersetCard.sign s : ℤ) : R)) *
            ((-1 : R) ^ Nat.choose p 2 *
              (((b.exteriorPower p).repr ω s) * ((Set.powersetCard.sign s : ℤ) : R))) =
            (b.exteriorPower p).repr ω s := by
          calc _ = ((b.exteriorPower p).repr ω s) *
              ((-1 : R) ^ Nat.choose p 2 * (-1 : R) ^ Nat.choose p 2) *
              (((Set.powersetCard.sign s : ℤ) : R) * ((Set.powersetCard.sign s : ℤ) : R)) := by ring
            _ = (b.exteriorPower p).repr ω s := by rw [hpow, hsign, mul_one, mul_one]
        rw [smul_smul, hcoeff, TensorProduct.smul_tmul]
      · intro s' _ hs'
        have hnot : ¬ Disjoint s'.val ((Set.powersetCard.compl hpq').symm s).val := by
          rw [Set.powersetCard.disjoint_iff_eq_compl hpq', Equiv.apply_symm_apply]
          exact hs'
        rw [ite_eq_right hnot, mul_zero]
      · intro hs
        exact (hs (Finset.mem_univ _)).elim)

/-- Forward evaluation of `koszulPoincareEquiv` agrees with `koszulPoincareMap`. -/
@[simp]
theorem koszulPoincareEquiv_apply (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) (z : ⋀[R]^p M ⊗[R] N) :
    koszulPoincareEquiv b N hpq z = koszulPoincareMap b N hpq z :=
  (rfl)

/-- Explicit basis expansion of `(koszulPoincareEquiv b N hpq).symm` on `f : ⋀[R]^q M →ₗ[R] N`:
`f` maps to `∑_s b_s ⊗ₜ ((-1)^choose(p, 2) * sign(s)) • f(b_{sᶜ})`. -/
theorem koszulPoincareEquiv_symm_apply (b : Module.Basis (Fin r) R M) (N : Type w)
    [AddCommGroup N] [Module R N] {p q : ℕ} (hpq : p + q = r) (f : ⋀[R]^q M →ₗ[R] N) :
    (koszulPoincareEquiv b N hpq).symm f =
      ∑ s : Set.powersetCard (Fin r) p,
        b.exteriorPower p s ⊗ₜ[R]
          (((-1 : R) ^ Nat.choose p 2 * ((Set.powersetCard.sign s : ℤ) : R)) •
            f (b.exteriorPower q
              ((Set.powersetCard.compl (by simpa using hpq : p + q = Fintype.card (Fin r))).symm
                s))) :=
  (rfl)

private theorem choose_succ_two (p : ℕ) : Nat.choose (p + 1) 2 = Nat.choose p 2 + p := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- **Differential-coboundary intertwining for the signed Poincaré map**: when `p + q + 1 = r`,
`Θ_{b, N, p, q + 1} ∘ d_p^{φ, N} = (- ∘ d_q^φ) ∘ Θ_{b, N, p + 1, q}`. -/
theorem koszulPoincareMap_comp_koszulModuleDifferential (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N] {p q : ℕ}
    (hpq : p + q + 1 = r) :
    koszulPoincareMap b N (by omega : p + (q + 1) = r) ∘ₗ koszulModuleDifferential φ N p =
      LinearMap.lcomp R N (koszulDifferential φ q) ∘ₗ
        koszulPoincareMap b N (by omega : (p + 1) + q = r) := by
  refine TensorProduct.ext' fun ω y ↦ LinearMap.ext fun η ↦ ?_
  simp only [LinearMap.comp_apply, koszulModuleDifferential_tmul, LinearMap.lcomp_apply,
    koszulPoincareMap_tmul_apply]
  have hleib := congrArg b.exteriorPowerTopEquiv
    (koszulDifferential_wedge_add_eq_zero b φ hpq ω η)
  rw [map_add, map_smul, map_zero, ← koszulWedgePairing_apply, ← koszulWedgePairing_apply,
    smul_eq_mul, add_eq_zero_iff_eq_neg] at hleib
  have hpair : koszulWedgePairing b (by omega : p + (q + 1) = r) (koszulDifferential φ p ω) η =
      (-1 : R) ^ p * koszulWedgePairing b (by omega : (p + 1) + q = r) ω
        (koszulDifferential φ q η) := by
    rw [hleib, pow_succ, mul_neg_one, neg_mul, neg_neg]
  rw [hpair, ← mul_assoc, ← pow_add, ← choose_succ_two]

end PoincareMapAndEquiv

section HomologyCohomologyDuality

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {r : ℕ}

private def shortComplexHomologyEquiv
    (S₁ S₂ : ShortComplex (ModuleCat.{max u v} R))
    (e₂ : S₁.X₂ ≃ₗ[R] S₂.X₂)
    (hker : ∀ x : S₁.X₂, x ∈ LinearMap.ker S₁.g.hom ↔ e₂ x ∈ LinearMap.ker S₂.g.hom)
    (hrange : ∀ z : LinearMap.ker S₁.g.hom,
      z ∈ LinearMap.range S₁.moduleCatToCycles ↔
        (⟨e₂ z.val, (hker z.val).mp z.property⟩ : LinearMap.ker S₂.g.hom) ∈
          LinearMap.range S₂.moduleCatToCycles) :
    S₁.homology ≃ₗ[R] S₂.homology := by
  let eKer : LinearMap.ker S₁.g.hom ≃ₗ[R] LinearMap.ker S₂.g.hom :=
    { toFun z := ⟨e₂ z.val, (hker z.val).mp z.property⟩
      invFun w := ⟨e₂.symm w.val, (hker (e₂.symm w.val)).mpr (by simp)⟩
      left_inv z := Subtype.ext (e₂.symm_apply_apply z.val)
      right_inv w := Subtype.ext (e₂.apply_symm_apply w.val)
      map_add' z₁ z₂ := Subtype.ext (map_add e₂ z₁.val z₂.val)
      map_smul' c z := Subtype.ext (map_smul e₂ c z.val) }
  have hmap : (LinearMap.range S₁.moduleCatToCycles).map eKer.toLinearMap =
      LinearMap.range S₂.moduleCatToCycles := by
    ext w
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hrange z).mp hz
    · intro hw
      refine ⟨eKer.symm w, ?_, eKer.apply_symm_apply w⟩
      have hsymm : (⟨e₂ (eKer.symm w).val, (hker (eKer.symm w).val).mp (eKer.symm w).property⟩ :
          LinearMap.ker S₂.g.hom) = w := eKer.apply_symm_apply w
      rw [hrange, hsymm]
      exact hw
  exact S₁.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ eKer hmap ≪≫ₗ
    S₂.moduleCatHomologyIso.symm.toLinearEquiv

private def koszulHomLinearEquiv (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N] (q : ℕ) :
    (⋀[R]^q M →ₗ[R] N) ≃ₗ[R]
      (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).X q) where
  toFun f := ModuleCat.ofHom (X := ⋀[R]^q M) (Y := N) f
  invFun g :=
    have g' : ModuleCat.of R (⋀[R]^q M) ⟶ ModuleCat.of R N := g
    g'.hom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def koszulPoincareXEquiv (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    {p q : ℕ} (hpq : p + q = r) :
    (koszulModuleComplex φ N).X p ≃ₗ[R]
      (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).X q) :=
  (koszulPoincareEquiv b N hpq).trans (koszulHomLinearEquiv φ N q)

private theorem koszulPoincareXEquiv_d_apply (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    {p q : ℕ} (hpq : p + q + 1 = r) (z : ⋀[R]^(p + 1) M ⊗[R] N) :
    koszulPoincareXEquiv b φ N (by omega : p + (q + 1) = r)
        (((koszulModuleComplex φ N).d (p + 1) p).hom z) =
      (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).d q (q + 1)).hom
        (koszulPoincareXEquiv b φ N (by omega : (p + 1) + q = r) z) := by
  apply (koszulHomLinearEquiv φ N (q + 1)).symm.injective
  apply LinearMap.ext
  intro (η : ⋀[R]^(q + 1) M)
  have hcomm := LinearMap.congr_fun
    (LinearMap.congr_fun (koszulPoincareMap_comp_koszulModuleDifferential b φ N hpq) z) η
  have hcomm' : koszulPoincareMap b N (by omega : p + (q + 1) = r)
        (koszulModuleDifferential φ N p z) η =
      (koszulPoincareMap b N (by omega : (p + 1) + q = r) z) (koszulDifferential φ q η) := hcomm
  have hdK : ((koszulModuleComplex φ N).d (p + 1) p).hom z =
      koszulModuleDifferential φ N p z := koszulModuleComplex_d_apply φ N p z
  have hlhs : (koszulHomLinearEquiv φ N (q + 1)).symm
      (koszulPoincareXEquiv b φ N (by omega : p + (q + 1) = r)
        (((koszulModuleComplex φ N).d (p + 1) p).hom z)) η =
      koszulPoincareMap b N (by omega : p + (q + 1) = r)
        (koszulModuleDifferential φ N p z) η := by
    rw [hdK]
    rfl
  let g : ModuleCat.of R (⋀[R]^q M) ⟶ ModuleCat.of R N :=
    ModuleCat.ofHom (koszulPoincareMap b N (by omega : (p + 1) + q = r) z)
  have hrhs : (koszulHomLinearEquiv φ N (q + 1)).symm
      ((((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).d q (q + 1)).hom
        (koszulPoincareXEquiv b φ N (by omega : (p + 1) + q = r) z)) η =
      (koszulPoincareMap b N (by omega : (p + 1) + q = r) z) (koszulDifferential φ q η) := by
    change ((koszulComplex φ).d (q + 1) q ≫ g).hom η = _
    rw [koszulComplex_d]
    rfl
  exact hlhs.trans (hcomm'.trans hrhs.symm)

private theorem range_iff_of_poincare (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    {p q : ℕ} (hpq : p + q = r) (z : (koszulModuleComplex φ N).X p) :
    (∃ w : (koszulModuleComplex φ N).X (p + 1),
        ((koszulModuleComplex φ N).d (p + 1) p).hom w = z) ↔
      (∃ u : ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).X
          ((ComplexShape.up ℕ).prev q),
        (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).d
          ((ComplexShape.up ℕ).prev q) q).hom u = koszulPoincareXEquiv b φ N hpq z) := by
  let K := koszulModuleComplex φ N
  let C := (koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)
  let e₂ := koszulPoincareXEquiv b φ N hpq
  rcases q with _ | q'
  · have hsubK : Subsingleton (K.X (p + 1)) :=
      subsingleton_koszulModuleComplex_X_of_lt b φ N (by omega)
    rw [CochainComplex.prev_nat_zero]
    have hdC00 : C.d 0 0 = 0 := HomologicalComplex.shape C 0 0 (by simp)
    rw [hdC00]
    constructor
    · rintro ⟨w, hw⟩
      rw [hsubK.elim w 0, map_zero] at hw
      exact ⟨0, by simp [← hw]⟩
    · rintro ⟨u, hu⟩
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hu
      exact ⟨0, by rw [map_zero]; exact e₂.injective (by simpa using hu)⟩
  · rw [CochainComplex.prev_nat_succ]
    let e₁ := koszulPoincareXEquiv b φ N (by omega : (p + 1) + q' = r)
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨e₁ w, ?_⟩
      have hd := koszulPoincareXEquiv_d_apply b φ N (p := p) (q := q') (by omega) w
      exact hd.symm.trans (congrArg e₂ hw)
    · rintro ⟨u, hu⟩
      refine ⟨e₁.symm u, ?_⟩
      apply e₂.injective
      have hd := koszulPoincareXEquiv_d_apply b φ N (p := p) (q := q') (by omega) (e₁.symm u)
      change e₂ ((K.d (p + 1) p).hom (e₁.symm u)) = (C.d q' (q' + 1)).hom (e₁ (e₁.symm u)) at hd
      rw [hd, e₁.apply_symm_apply, hu]

private def koszulPoincareHomologyEquivZero (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    {q : ℕ} (hq : q = r) :
    (koszulModuleComplex φ N).homology 0 ≃ₗ[R]
      ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homology q := by
  subst hq
  let K := koszulModuleComplex φ N
  let C := (koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)
  let e₂ := koszulPoincareXEquiv b φ N (Nat.zero_add q)
  let S₁ := K.sc' 1 0 0
  let S₂ := C.sc' ((ComplexShape.up ℕ).prev q) q (q + 1)
  have hker : ∀ x : S₁.X₂, x ∈ LinearMap.ker S₁.g.hom ↔ e₂ x ∈ LinearMap.ker S₂.g.hom := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hg₁ : S₁.g = 0 := HomologicalComplex.shape K 0 0 (by simp)
    have : Subsingleton (⋀[R]^(q + 1) M) :=
      subsingleton_exteriorPower_of_lt b (Nat.lt_succ_self q)
    have hsubC : Subsingleton (C.X (q + 1)) :=
      (koszulHomLinearEquiv φ N (q + 1)).symm.toEquiv.subsingleton_congr.mpr inferInstance
    exact ⟨fun _ ↦ hsubC.elim _ 0, fun _ ↦ by simp [hg₁]⟩
  have hrange : ∀ z : LinearMap.ker S₁.g.hom,
      z ∈ LinearMap.range S₁.moduleCatToCycles ↔
        (⟨e₂ z.val, (hker z.val).mp z.property⟩ : LinearMap.ker S₂.g.hom) ∈
          LinearMap.range S₂.moduleCatToCycles := fun z ↦ by
    rw [LinearMap.mem_range, LinearMap.mem_range]
    simp only [Subtype.ext_iff]
    exact range_iff_of_poincare b φ N (Nat.zero_add q) z.val
  exact (K.homologyIsoSc' 1 0 0 (by simp) (by simp)).toLinearEquiv ≪≫ₗ
    shortComplexHomologyEquiv S₁ S₂ e₂ hker hrange ≪≫ₗ
    (C.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl (by simp)).symm.toLinearEquiv

private def koszulPoincareHomologyEquivSucc (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    (p' q : ℕ) (hpq : (p' + 1) + q = r) :
    (koszulModuleComplex φ N).homology (p' + 1) ≃ₗ[R]
      ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homology q := by
  let K := koszulModuleComplex φ N
  let C := (koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)
  let e₂ := koszulPoincareXEquiv b φ N hpq
  let S₁ := K.sc' (p' + 2) (p' + 1) p'
  let S₂ := C.sc' ((ComplexShape.up ℕ).prev q) q (q + 1)
  have hker : ∀ x : S₁.X₂, x ∈ LinearMap.ker S₁.g.hom ↔ e₂ x ∈ LinearMap.ker S₂.g.hom := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hd := koszulPoincareXEquiv_d_apply b φ N (p := p') (q := q) (by omega) x
    change koszulPoincareXEquiv b φ N (by omega : p' + (q + 1) = r) (S₁.g.hom x) =
      S₂.g.hom (e₂ x) at hd
    rw [← (koszulPoincareXEquiv b φ N (by omega : p' + (q + 1) = r)).map_eq_zero_iff, hd]
  have hrange : ∀ z : LinearMap.ker S₁.g.hom,
      z ∈ LinearMap.range S₁.moduleCatToCycles ↔
        (⟨e₂ z.val, (hker z.val).mp z.property⟩ : LinearMap.ker S₂.g.hom) ∈
          LinearMap.range S₂.moduleCatToCycles := fun z ↦ by
    rw [LinearMap.mem_range, LinearMap.mem_range]
    simp only [Subtype.ext_iff]
    exact range_iff_of_poincare b φ N hpq z.val
  exact (K.homologyIsoSc' (p' + 2) (p' + 1) p' (by simp) (by simp)).toLinearEquiv ≪≫ₗ
    shortComplexHomologyEquiv S₁ S₂ e₂ hker hrange ≪≫ₗ
    (C.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl (by simp)).symm.toLinearEquiv

/-- **Poincaré self-duality of Koszul homology and Koszul cohomology**: for an ordered basis
`b : Module.Basis (Fin r) R M`, a functional `φ : Module.Dual R M`, a coefficient module `N`, and
complementary degrees `hpq : p + q = r`, the signed Poincaré map induces a canonical `R`-linear
isomorphism `H_p(φ; N) ≃ₗ[R] H^q(Hom_R(K(φ), N))`. -/
def koszulPoincareHomologyEquiv (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N]
    {p q : ℕ} (hpq : p + q = r) :
    (koszulModuleComplex φ N).homology p ≃ₗ[R]
      ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homology q :=
  match p, hpq with
  | 0, hpq => koszulPoincareHomologyEquivZero b φ N (by omega)
  | p' + 1, hpq => koszulPoincareHomologyEquivSucc b φ N p' q hpq

end HomologyCohomologyDuality

section TopTorsionAndCohomology

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def koszulCohomologyZeroEvalEquiv (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).X 0) ≃ₗ[R] N :=
  (koszulHomLinearEquiv φ N 0).symm ≪≫ₗ
    (exteriorPower.zeroEquiv R M).congrLeft N R ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R N

private theorem mem_torsionBySet_iff_d_eq_zero (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N] (y : N) :
    y ∈ Submodule.torsionBySet R N (LinearMap.range φ) ↔
      (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).d 0 1).hom
        ((koszulCohomologyZeroEvalEquiv φ N).symm y) = 0 := by
  let f : ModuleCat.of R (⋀[R]^0 M) ⟶ ModuleCat.of R N :=
    (koszulCohomologyZeroEvalEquiv φ N).symm y
  have hy : f.hom ((exteriorPower.zeroEquiv R M).symm 1) = y :=
    (koszulCohomologyZeroEvalEquiv φ N).apply_symm_apply y
  have hdf : (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).d 0 1).hom
      ((koszulCohomologyZeroEvalEquiv φ N).symm y) =
      (koszulComplex φ).d 1 0 ≫ f := rfl
  rw [Submodule.mem_torsionBySet_iff, hdf, koszulComplex_d]
  constructor
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : ⋀[R]^1 M)
    change f.hom (koszulDifferential φ 0 x) = 0
    have hx : koszulDifferential φ 0 x =
        φ (exteriorPower.oneEquiv R M x) • (exteriorPower.zeroEquiv R M).symm 1 := by
      apply (exteriorPower.zeroEquiv R M).injective
      simp
    rw [hx, map_smul, hy]
    exact h ⟨φ (exteriorPower.oneEquiv R M x), LinearMap.mem_range_self _ _⟩
  · intro hf ⟨a, ha⟩
    obtain ⟨m, rfl⟩ := ha
    have hm := congr(($hf).hom ((exteriorPower.oneEquiv R M).symm m))
    change f.hom (koszulDifferential φ 0 ((exteriorPower.oneEquiv R M).symm m)) = 0 at hm
    rwa [koszulDifferential_zero_oneEquiv_symm, map_smul, hy] at hm

private def koszulCohomologyZeroCyclesEquiv (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).cycles 0 ≃ₗ[R]
      Submodule.torsionBySet R N (LinearMap.range φ) where
  toFun c :=
    ⟨koszulCohomologyZeroEvalEquiv φ N
        (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).iCycles 0 c),
      (mem_torsionBySet_iff_d_eq_zero φ N _).mpr <| by
        rw [LinearEquiv.symm_apply_apply]
        exact (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).moduleCat_d_iCycles_apply
          0 1 c)⟩
  invFun y :=
    ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).moduleCatCyclesMk
      ((koszulCohomologyZeroEvalEquiv φ N).symm y.val) 1 (by simp)
      ((mem_torsionBySet_iff_d_eq_zero φ N y.val).mp y.property)
  left_inv c := by
    apply ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).moduleCat_iCycles_injective 0
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
  map_add' c₁ c₂ := Subtype.ext <| by simp only [map_add]; rfl
  map_smul' r c := Subtype.ext <| by simp only [map_smul, RingHom.id_apply]; rfl

/-- **Degree-zero Koszul cohomology as ideal torsion**: for arbitrary `φ : Module.Dual R M` and
`N` (without any freeness or finite-basis assumption on `M`), evaluation at `1 ∈ R ≃ ⋀[R]^0 M`
induces a canonical `R`-linear isomorphism
`H^0(Hom_R(K(φ), N)) ≃ₗ[R] Submodule.torsionBySet R N (LinearMap.range φ)`. -/
def koszulCohomologyZeroTorsionEquiv (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homology 0 ≃ₗ[R]
      Submodule.torsionBySet R N (LinearMap.range φ) :=
  (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).isoHomologyπ₀).symm.toLinearEquiv ≪≫ₗ
    koszulCohomologyZeroCyclesEquiv φ N

/-- Evaluation of `koszulCohomologyZeroTorsionEquiv` on the cohomology class of a `0`-cocycle `c`
recovers the underlying `R`-linear map evaluated at `(exteriorPower.zeroEquiv R M).symm 1`. -/
@[simp]
theorem koszulCohomologyZeroTorsionEquiv_homologyπ_apply (φ : Module.Dual R M)
    (N : Type (max u v)) [AddCommGroup N] [Module R N]
    (c : ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).cycles 0) :
    (koszulCohomologyZeroTorsionEquiv φ N
        ((((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homologyπ 0).hom c) : N) =
      (((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).iCycles 0 c :
        ModuleCat.of R (⋀[R]^0 M) ⟶ ModuleCat.of R N).hom
        ((exteriorPower.zeroEquiv R M).symm 1) := by
  let C : CochainComplex (ModuleCat.{max u v} R) ℕ :=
    (koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)
  have hπ : C.isoHomologyπ₀.inv.hom ((C.homologyπ 0).hom c) = c :=
    congr(($(HomologicalComplex.isoHomologyπ_hom_inv_id C 0 0 CochainComplex.prev_nat_zero
      (by simp))).hom c)
  rw [koszulCohomologyZeroTorsionEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    Iso.symm_hom, hπ]
  rfl

/-- **Top Koszul homology as ideal torsion**: when `M` admits an ordered basis
`b : Module.Basis (Fin r) R M`, Poincaré self-duality composed with degree-zero cohomology
evaluation yields a canonical `R`-linear isomorphism
`H_r(φ; N) ≃ₗ[R] Submodule.torsionBySet R N (LinearMap.range φ)`. -/
def koszulTopHomologyTorsionEquiv {r : ℕ} (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    (koszulModuleComplex φ N).homology r ≃ₗ[R]
      Submodule.torsionBySet R N (LinearMap.range φ) :=
  koszulPoincareHomologyEquiv b φ N (Nat.add_zero r) ≪≫ₗ koszulCohomologyZeroTorsionEquiv φ N

/-- **Top Koszul homology of a finite sequence as ideal torsion**: for any `x : Fin r → R` and any
`R`-module `N`, `H_r(x; N)` is canonically `R`-linearly isomorphic to the ideal-torsion submodule
`Submodule.torsionBySet R N (Ideal.span (Set.range x))`. -/
def koszulTopHomologySpanTorsionEquiv {r : ℕ}
    (x : Fin r → R) (N : Type u) [AddCommGroup N] [Module R N] :
    (koszulModuleComplex (Fintype.linearCombination R x) N).homology r ≃ₗ[R]
      Submodule.torsionBySet R N (Ideal.span (Set.range x)) :=
  koszulTopHomologyTorsionEquiv (Pi.basisFun R (Fin r)) (Fintype.linearCombination R x) N ≪≫ₗ
    LinearEquiv.ofEq _ _
      (congrArg (fun I : Ideal R ↦ Submodule.torsionBySet R N (I : Set R))
        (Fintype.range_linearCombination R x))

/-- **Top Koszul cohomology as a quotient module**: when `M` admits an ordered basis
`b : Module.Basis (Fin r) R M`, Poincaré self-duality in degrees `(0, r)` identifies
`H^r(Hom_R(K(φ), N))` with `N ⧸ (LinearMap.range φ • ⊤)`. -/
def koszulTopCohomologyQuotEquiv {r : ℕ} (b : Module.Basis (Fin r) R M)
    (φ : Module.Dual R M) (N : Type (max u v)) [AddCommGroup N] [Module R N] :
    ((koszulComplex φ).linearYonedaObj R (ModuleCat.of R N)).homology r ≃ₗ[R]
      N ⧸ (LinearMap.range φ • (⊤ : Submodule R N)) :=
  (koszulPoincareHomologyEquiv b φ N (Nat.zero_add r)).symm ≪≫ₗ
    PaperLib.koszulModuleComplex.homologyZeroEquiv φ N

/-- **Top Koszul cohomology of a finite sequence as a quotient module**: for any `x : Fin r → R`
and any `R`-module `N`, `H^r(Hom_R(K(x), N)) ≃ₗ[R] N ⧸ (Ideal.span (Set.range x) • ⊤)`. -/
def koszulTopCohomologySpanQuotEquiv {r : ℕ}
    (x : Fin r → R) (N : Type u) [AddCommGroup N] [Module R N] :
    ((koszulComplex (Fintype.linearCombination R x)).linearYonedaObj R
      (ModuleCat.of R N)).homology r ≃ₗ[R]
      N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule R N)) :=
  (koszulPoincareHomologyEquiv (Pi.basisFun R (Fin r)) (Fintype.linearCombination R x) N
    (Nat.zero_add r)).symm ≪≫ₗ
    PaperLib.koszulModuleComplex.homologyZeroEquivSpan N x

end TopTorsionAndCohomology

section Witnesses

/-- Over `ℤ`, the length-`2` sequence `(2, 3)` has vanishing top Koszul homology `H₂((2, 3); ℤ)`
because `(0 :_ℤ (2, 3)) = 0`. -/
theorem koszulModuleComplex.subsingleton_homology_two_int_two_three :
    Subsingleton
      ((koszulModuleComplex (Fintype.linearCombination ℤ ![2, 3]) ℤ).homology 2) := by
  rw [(koszulTopHomologySpanTorsionEquiv (![2, 3] : Fin 2 → ℤ) ℤ).toEquiv.subsingleton_congr]
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have hmem : (2 : ℤ) ∈ Ideal.span (Set.range (![2, 3] : Fin 2 → ℤ)) :=
    Ideal.subset_span ⟨0, rfl⟩
  have ha : (2 : ℤ) • a.val = 0 := (Submodule.mem_torsionBySet_iff _ _).mp a.property ⟨2, hmem⟩
  have hb : (2 : ℤ) • b.val = 0 := (Submodule.mem_torsionBySet_iff _ _).mp b.property ⟨2, hmem⟩
  rw [smul_eq_mul] at ha hb
  omega

/-- Over `ZMod 6`, the length-`2` sequence `(2, 4)` has `[Nontrivial]` top Koszul homology
`H₂((2, 4); ZMod 6)` witnessed by the torsion element `3 ∈ (0 :_{ZMod 6} (2, 4))`. -/
theorem koszulModuleComplex.nontrivial_homology_two_zmod_six_two_four :
    Nontrivial
      ((koszulModuleComplex
        (Fintype.linearCombination (ZMod 6) (![2, 4] : Fin 2 → ZMod 6))
        (ZMod 6)).homology 2) := by
  rw [(koszulTopHomologySpanTorsionEquiv (![2, 4] : Fin 2 → ZMod 6)
    (ZMod 6)).toEquiv.nontrivial_congr]
  have h3 : (3 : ZMod 6) ∈
      Submodule.torsionBySet (ZMod 6) (ZMod 6)
        (Ideal.span (Set.range (![2, 4] : Fin 2 → ZMod 6))) := by
    rw [ ← Submodule.torsionBySet_eq_torsionBySet_span, Submodule.mem_torsionBySet_iff]
    rintro ⟨a, i, rfl⟩
    fin_cases i <;> decide
  refine ⟨⟨⟨3, h3⟩, 0, fun h ↦ ?_⟩⟩
  have hval : (3 : ZMod 6) = 0 := congrArg Subtype.val h
  revert hval
  decide

/-- Over `ZMod 6`, the length-`2` sequence `(2, 4)` has `[Nontrivial]` top Koszul cohomology
`H²(Hom_{ZMod 6}(K(2, 4), ZMod 6)) ≅ ZMod 6 ⧸ (2, 4) • ZMod 6`. -/
theorem koszulComplex.nontrivial_cohomology_two_zmod_six_two_four :
    Nontrivial
      (((koszulComplex
        (Fintype.linearCombination (ZMod 6) (![2, 4] : Fin 2 → ZMod 6))).linearYonedaObj (ZMod 6)
        (ModuleCat.of (ZMod 6) (ZMod 6))).homology 2) := by
  rw [(koszulTopCohomologySpanQuotEquiv (![2, 4] : Fin 2 → ZMod 6)
    (ZMod 6)).toEquiv.nontrivial_congr]
  refine ⟨⟨Submodule.Quotient.mk (1 : ZMod 6), 0, fun h1 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h1
  have h3 : ∀ w ∈ Ideal.span (Set.range (![2, 4] : Fin 2 → ZMod 6)) •
      (⊤ : Submodule (ZMod 6) (ZMod 6)), (3 : ZMod 6) * w = 0 := fun w hw ↦ by
    refine Submodule.smul_induction_on hw (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hle : Ideal.span (Set.range (![2, 4] : Fin 2 → ZMod 6)) ≤
          LinearMap.ker (LinearMap.mulLeft (ZMod 6) (3 : ZMod 6)) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulLeft_apply]
        fin_cases i <;> decide
      have hkill : (3 : ZMod 6) * r = 0 := LinearMap.mem_ker.mp (hle hr)
      rw [smul_eq_mul, ← mul_assoc, hkill, zero_mul]
    · rw [mul_add, ha, hb, add_zero]
  have hc : (3 : ZMod 6) * (1 : ZMod 6) = 0 := h3 1 h1
  revert hc
  decide

end Witnesses

end TauCeti
