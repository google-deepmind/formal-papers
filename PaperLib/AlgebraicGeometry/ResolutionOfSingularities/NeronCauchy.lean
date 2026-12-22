/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPBasis
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronSmooth
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.RegularLocalRing.Polynomial
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronTower
import PaperLib.RingTheory.RegularLocalRing.EtaleLocalization
import PaperLib.RingTheory.Subring.PowerClosure
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Etale

/-!
# Smooth and Étale Approximation Tower Stages in Prime Characteristic

This module constructs the base stage `A₀` and inductive transition step `Aₑ → Aₑ₊₁` of regular
local `k`-algebras of Krull dimension `D` with smooth factorizations over `k`, equipped with stage
homomorphisms `φₑ : Aₑ →ₐ[k] R` into a complete regular local `k`-algebra `R` of dimension `D`
(corresponding to the full-rank `r = D` `p`-basis decomposition) satisfying the base Cauchy
congruence `φₑ₊₁(ψₑ(a)) - φₑ(a) ∈ 𝔪_R^p`.

All definitions and theorems are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.RegularLocalPBasisDecomp`: bundles the
  full-rank (`r = D`) `p`-basis power-series decomposition data for `(k, R)`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageRLoc`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageRhoR`: the stage polynomial
  localization `R_loc = (k[W ⊔ V])_Q` and its residue evaluation `R_loc →ₐ[k] κ`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.EtaleApproxStage`: a single smooth/étale
  approximation stage `(K, W, V, E, ρ_E)` together with its derived stage local algebra `stageA`,
  residue homomorphism `stageRhoA`, `W`-coordinate lifts `stageXW`, and Henselian lift `stagePhiA`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.EtaleApproxStep`: bundled transition step
  `st → st'` between approximation stages.

## Main results

* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageKer_rhoR`:
  `ker (stageRhoR W V) = maximalIdeal (stageRLoc W V)`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageKer_rhoA`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageRange_rhoA`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageRhoA_XW`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageRingKrullDim`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stageHasSmoothFactorization`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stagePhiA_residue`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.stagePhiA_XW`: algebraic, regularity,
  dimension, smooth-factorization, and lifting invariants of `stageA`.
* `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_etaleApproxStage_zero`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.exists_etaleApproxStage_step`: existence of
  the base approximation stage (with parameters `g_j` mapping close to `u_j`) and inductive
  transition steps `e → e + 1`.

## References

* Dorin Popescu, *General Néron desingularization*, Nagoya Math. J. **100** (1985), 97–126,
  `doi:10.1017/s0027763000000246`.
* Dorin Popescu, *General Néron desingularization and approximation*, Nagoya Math. J. **104**
  (1986), 85–115, `doi:10.1017/s0027763000022698`.
* Mark Spivakovsky, *A new proof of D. Popescu's theorem on smoothing of ring homomorphisms*,
  J. Amer. Math. Soc. **12** (1999), no. 2, 381–444, `doi:10.1090/s0894-0347-99-00294-5`.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987, §§15, 23, 26,
  `doi:10.1017/cbo9781139171762`.
* Siegfried Bosch, Werner Lütkebohmert, and Michel Raynaud, *Néron Models*, Springer, 1990,
  `doi:10.1007/978-3-642-51438-8`.
-/

public section

universe u

open Algebra IsLocalRing
open scoped TensorProduct

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

section ApproximationStages

/-- Complete regular local `p`-basis decomposition data (full rank `r = D`) for an
`𝔪_R`-adically complete regular local `k`-algebra `R` of Krull dimension `D` in prime
characteristic `p`. -/
@[ext]
structure RegularLocalPBasisDecomp (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p D : ℕ) [Fact p.Prime] [CharP k p] [CharP (ResidueField R) p] where
  hdim : ringKrullDim R = (D : WithBot ℕ∞)
  /-- Maximal subset of `k` whose image in `ResidueField R` is `p`-independent. -/
  Λ₀ : Set k
  /-- Remaining `D` elements completing `Λ₀` to a `p`-basis of `k`. -/
  t : Fin D → k
  /-- Coefficient-field section `ResidueField R →+* R` fixing `Λ₀`. -/
  s : ResidueField R →+* R
  /-- Regular system of parameters of `R` witnessing `t j = s(t j) + u j`. -/
  u : Fin D → R
  hΛ₀_pi_κ : PIndep p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀)
  hΛ₀_cover : ∀ c : k, algebraMap k (ResidueField R) c ∈
    adjoinPow p (ResidueField R) (algebraMap k (ResidueField R) '' Λ₀)
  ht_inj : Function.Injective t
  hdisj : Disjoint Λ₀ (Set.range t)
  hΛ_pi_k : PIndep p k (Λ₀ ∪ Set.range t)
  hΛ_top_k : adjoinPow p k (Λ₀ ∪ Set.range t) = ⊤
  hs : ∀ a : ResidueField R, residue R (s a) = a
  hs_Λ₀ : ∀ a ∈ Λ₀, s (algebraMap k (ResidueField R) a) = algebraMap k R a
  hu_span : Ideal.span (Set.range u) = maximalIdeal R
  ht_eq : ∀ j : Fin D, algebraMap k R (t j) = s (algebraMap k (ResidueField R) (t j)) + u j

/-- Stage polynomial ring `k[W ⊔ V]`. -/
private abbrev stageS (k : Type u) [CommRing k] {κ : Type u} (W V : Finset κ) : Type u :=
  MvPolynomial (↥W ⊕ ↥V) k

/-- Canonical evaluation `k[W ⊔ V] →ₐ[k] κ`. -/
private noncomputable abbrev stageEv {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) : stageS k W V →ₐ[k] κ :=
  MvPolynomial.aeval (Sum.elim (fun w : W ↦ (w : κ)) (fun v : V ↦ (v : κ)))

/-- Kernel prime ideal `Q = ker(k[W ⊔ V] → κ)`. -/
noncomputable def stageQ {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) : Ideal (MvPolynomial (↥W ⊕ ↥V) k) :=
  RingHom.ker (stageEv (k := k) W V).toRingHom

/-- The kernel ideal `stageQ W V` of the field-valued evaluation `stageEv W V` is prime. -/
instance stageQ_isPrime {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) : (stageQ (k := k) W V).IsPrime :=
  RingHom.ker_isPrime (stageEv (k := k) W V).toRingHom

/-- Stage polynomial localization `R_loc = (k[W ⊔ V])_Q` at `Q = ker(k[W ⊔ V] → κ)`. -/
noncomputable abbrev stageRLoc (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ]
    (W V : Finset κ) : Type u :=
  Localization.AtPrime (stageQ (k := k) W V)

/-- Regular local ring structure on `stageRLoc`. -/
noncomputable instance instIsRegularLocalRingStageRLoc {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (W V : Finset κ) : IsRegularLocalRing (stageRLoc (k := k) W V) :=
  (isRegularRing_iff.mp (inferInstance : IsRegularRing (stageS k W V))) (stageQ (k := k) W V)

/-- Residue evaluation `R_loc →ₐ[k] κ`. -/
noncomputable def stageRhoR {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) : stageRLoc (k := k) W V →ₐ[k] κ :=
  (Ideal.ResidueField.liftₐ (stageQ (k := k) W V) (stageEv (k := k) W V) le_rfl
    (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)).comp
    (IsScalarTower.toAlgHom k (stageRLoc (k := k) W V) (stageQ (k := k) W V).ResidueField)

/-- The localized residue map `stageRhoR` agrees with `stageEv` on polynomial elements. -/
private lemma stageRhoR_algebraMap {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) (f : stageS k W V) :
    stageRhoR (k := k) W V (algebraMap (stageS k W V) (stageRLoc (k := k) W V) f) =
      stageEv (k := k) W V f := by
  dsimp only [stageRhoR, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  exact Ideal.ResidueField.liftₐ_algebraMap
    (stageQ (k := k) W V) (stageEv (k := k) W V) le_rfl _ f

/-- The kernel of `stageRhoR W V` is the maximal ideal of the local ring `stageRLoc W V`. -/
lemma stageKer_rhoR {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (W V : Finset κ) :
    RingHom.ker (stageRhoR (k := k) W V).toRingHom =
      maximalIdeal (stageRLoc (k := k) W V) := by
  let Q := stageQ (k := k) W V
  let ρQ : Q.ResidueField →ₐ[k] κ :=
    Ideal.ResidueField.liftₐ Q (stageEv (k := k) W V) le_rfl
      (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)
  ext x
  rw [RingHom.mem_ker]
  change ρQ (residue (Localization.AtPrime Q) x) = 0 ↔
    x ∈ maximalIdeal (Localization.AtPrime Q)
  rw [map_eq_zero_iff ρQ ρQ.toRingHom.injective, residue_eq_zero_iff]

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {p D : ℕ} [Fact p.Prime] [CharP k p] [CharP (ResidueField R) p]

/-- A single stage of the characteristic-`p` smooth/étale approximation tower. -/
structure EtaleApproxStage (ctx : RegularLocalPBasisDecomp k R p D) where
  /-- Finitely generated intermediate field `K` between `k` and `ResidueField R`. -/
  K : IntermediateField k (ResidueField R)
  hK_fg : K.FG
  /-- Finite set `W ⊆ K` extending `Λ̄₀` `p`-independently in `ResidueField R`. -/
  W : Finset (ResidueField R)
  /-- Complementary finite set `V ⊆ K` such that `Λ̄₀ ∪ W ∪ V` `p`-generates `K`. -/
  V : Finset (ResidueField R)
  hW_sub : (W : Set (ResidueField R)) ⊆ K
  hV_sub : (V : Set (ResidueField R)) ⊆ K
  hW_disj : Disjoint (algebraMap k (ResidueField R) '' ctx.Λ₀) (W : Set (ResidueField R))
  hV_disj : Disjoint (algebraMap k (ResidueField R) '' ctx.Λ₀) (V : Set (ResidueField R))
  hWV_disj : Disjoint W V
  hcard : W.card + V.card = D + (Algebra.trdeg k K).toNat
  hW_pi : PIndep p (ResidueField R)
    (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪ (W : Set (ResidueField R)))
  hV_in : ∀ v ∈ V, v ∈ adjoinPow p (ResidueField R)
    (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪ (W : Set (ResidueField R)))
  hdim_R : ringKrullDim (stageRLoc (k := k) W V) = (D : WithBot ℕ∞)
  /-- Finite étale algebra over `stageRLoc W V` realizing the residue field `K`. -/
  E : Type u
  instCommRingE : CommRing E
  instAlgkE : Algebra k E
  instAlgRE : Algebra (stageRLoc (k := k) W V) E
  instTowerE : IsScalarTower k (stageRLoc (k := k) W V) E
  hFin_E : Module.Finite (stageRLoc (k := k) W V) E
  hEt_E : Algebra.Etale (stageRLoc (k := k) W V) E
  /-- Residue `k`-algebra map `E →ₐ[k] ResidueField R` with image `K`. -/
  rhoE : E →ₐ[k] ResidueField R
  hrange_ρE : Set.range rhoE = (K : Set (ResidueField R))
  hcompat_ρE : ∀ x : stageRLoc (k := k) W V,
    rhoE (algebraMap (stageRLoc (k := k) W V) E x) = stageRhoR (k := k) W V x
  hFrob_E : Subring.closure
    (Set.range (algebraMap (stageRLoc (k := k) W V) E) ∪ Set.range (fun x : E ↦ x ^ p)) = ⊤

attribute [instance] EtaleApproxStage.instCommRingE EtaleApproxStage.instAlgkE
  EtaleApproxStage.instAlgRE EtaleApproxStage.instTowerE EtaleApproxStage.hFin_E
  EtaleApproxStage.hEt_E

/-- Maximal kernel ideal `M = ker ρ_E` of `E`. -/
noncomputable def stageM {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : Ideal st.E :=
  RingHom.ker st.rhoE.toRingHom

/-- The kernel `stageM st = ker st.rhoE` is maximal since `st.rhoE` surjects onto `st.K`. -/
private instance stageM_isMaximal {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : (stageM st).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  let f : st.E →+* st.K :=
    st.rhoE.toRingHom.codRestrict st.K.toSubfield.toSubring fun x ↦ by
      have hx : st.rhoE x ∈ (st.K : Set (ResidueField R)) :=
        st.hrange_ρE ▸ Set.mem_range_self x
      exact hx
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    have hy' : y ∈ Set.range st.rhoE := st.hrange_ρE.symm ▸ hy
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, Subtype.ext hx⟩
  have hf_ker : RingHom.ker f = stageM st := by
    ext x
    simp [f, stageM, Subtype.ext_iff]
  let e : st.E ⧸ stageM st ≃+* st.K :=
    (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
  exact e.toMulEquiv.isField (Field.toIsField st.K)

/-- The maximal ideal `stageM st` of `st.E` is prime. -/
instance stageM_isPrime {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : (stageM st).IsPrime :=
  (stageM_isMaximal st).isPrime

/-- Stage local algebra `A = E_M` at `M = ker ρ_E`. -/
noncomputable abbrev stageA {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : Type u :=
  Localization.AtPrime (stageM st)

/-- Regular local ring structure on `stageA st`. -/
noncomputable instance instIsRegularLocalRingStageA {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : IsRegularLocalRing (stageA st) :=
  PaperLib.RingTheory.RegularLocalRing.isRegularLocalRing_localization_atPrime_of_etale
    (R := stageRLoc (k := k) st.W st.V) (stageM st)

/-- Residue map `ρ_A : A →ₐ[k] κ` induced by `ρ_E`. -/
noncomputable def stageRhoA {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : stageA st →ₐ[k] ResidueField R :=
  IsLocalization.liftAlgHom (M := (stageM st).primeCompl) (f := st.rhoE) fun t ↦
    isUnit_iff_ne_zero.mpr t.property

/-- The localized residue map `stageRhoA st` extends `st.rhoE` along `st.E → stageA st`. -/
private lemma stageRhoA_algebraMap {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) (x : st.E) :
    stageRhoA st (algebraMap st.E (stageA st) x) = st.rhoE x :=
  IsLocalization.lift_eq _ x

/-- The kernel of `stageRhoA st` is the maximal ideal of the local ring `stageA st`. -/
lemma stageKer_rhoA {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx) :
    RingHom.ker (stageRhoA st).toRingHom = maximalIdeal (stageA st) := by
  ext a
  obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.surj (stageM st).primeCompl a
  have hρt : st.rhoE t.val ≠ 0 := t.property
  have hmul : stageRhoA st a * st.rhoE t.val = st.rhoE x := by
    have h1 := congrArg (stageRhoA st) hxt
    rw [map_mul, stageRhoA_algebraMap, stageRhoA_algebraMap] at h1
    exact h1
  rw [RingHom.mem_ker]
  constructor
  · intro ha0
    change stageRhoA st a = 0 at ha0
    have hx0 : st.rhoE x = 0 := by rw [← hmul, ha0, zero_mul]
    have hxM : x ∈ stageM st := hx0
    obtain ⟨u, hu⟩ := IsLocalization.map_units (stageA st) t
    have ha_eq : a = algebraMap st.E (stageA st) x * (↑u⁻¹ : stageA st) := by
      calc a = a * ((u : stageA st) * (↑u⁻¹ : stageA st)) := by rw [u.mul_inv, mul_one]
        _ = (a * algebraMap st.E (stageA st) t.val) * (↑u⁻¹ : stageA st) := by rw [hu]; ring
        _ = algebraMap st.E (stageA st) x * (↑u⁻¹ : stageA st) := by rw [hxt]
    rw [ha_eq]
    exact Ideal.mul_mem_right _ _
      (IsLocalization.AtPrime.map_eq_maximalIdeal (stageM st) (stageA st) ▸
        Ideal.mem_map_of_mem _ hxM)
  · intro ha_max
    by_contra hne
    have ha_unit : IsUnit a := by
      have hx_not : x ∉ stageM st := fun hxM ↦
        hne ((mul_eq_zero.mp (hmul.trans hxM)).resolve_right hρt)
      have hx_unit : IsUnit (algebraMap st.E (stageA st) x) :=
        IsLocalization.map_units (stageA st) (⟨x, hx_not⟩ : (stageM st).primeCompl)
      exact isUnit_of_mul_isUnit_left (hxt.symm ▸ hx_unit)
    exact ((mem_maximalIdeal a).mp ha_max) ha_unit

/-- The range of `stageRhoA st` equals the stage intermediate residue field `st.K`. -/
lemma stageRange_rhoA {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx) :
    Set.range (stageRhoA st) = (st.K : Set (ResidueField R)) := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.surj (stageM st).primeCompl a
    have hρt : st.rhoE t.val ≠ 0 := t.property
    have hmul : stageRhoA st a * st.rhoE t.val = st.rhoE x := by
      have h1 := congrArg (stageRhoA st) hxt
      rw [map_mul, stageRhoA_algebraMap, stageRhoA_algebraMap] at h1
      exact h1
    have ha_eq : stageRhoA st a = st.rhoE x * (st.rhoE t.val)⁻¹ := by
      rw [← hmul, mul_assoc, mul_inv_cancel₀ hρt, mul_one]
    have hxK : st.rhoE x ∈ (st.K : Set (ResidueField R)) := st.hrange_ρE ▸ ⟨x, rfl⟩
    have htK : st.rhoE t.val ∈ (st.K : Set (ResidueField R)) := st.hrange_ρE ▸ ⟨t.val, rfl⟩
    rw [ha_eq]
    exact st.K.mul_mem hxK (st.K.inv_mem htK)
  · intro hy
    obtain ⟨x, hx⟩ := st.hrange_ρE.symm ▸ hy
    exact ⟨algebraMap st.E (stageA st) x, (stageRhoA_algebraMap st x).trans hx⟩

/-- Distinguished `W`-coordinate elements `x_w ∈ A`. -/
noncomputable def stageXW {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) (w : st.W) : stageA st :=
  algebraMap st.E (stageA st)
    (algebraMap (stageRLoc (k := k) st.W st.V) st.E
      (algebraMap (stageS k st.W st.V) (stageRLoc (k := k) st.W st.V)
        (MvPolynomial.X (Sum.inl w))))

/-- Evaluating `stageRhoA st` on the `W`-coordinate `stageXW st w` recovers `w`. -/
@[simp]
lemma stageRhoA_XW {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx)
    (w : st.W) :
    stageRhoA st (stageXW st w) = (w : ResidueField R) := by
  dsimp only [stageXW]
  rw [stageRhoA_algebraMap, st.hcompat_ρE, stageRhoR_algebraMap]
  simp [stageEv]

/-- Pulling `stageM st` back along `stageRLoc → st.E` gives the maximal ideal of `stageRLoc`. -/
private lemma stageM_comap {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx) :
    (stageM st).comap (algebraMap (stageRLoc (k := k) st.W st.V) st.E) =
      maximalIdeal (stageRLoc (k := k) st.W st.V) := by
  ext x
  rw [Ideal.mem_comap, stageM, RingHom.mem_ker, ← stageKer_rhoR (k := k) st.W st.V,
    RingHom.mem_ker]
  change st.rhoE (algebraMap _ st.E x) = 0 ↔ stageRhoR (k := k) st.W st.V x = 0
  rw [st.hcompat_ρE]

/-- The localized polynomial stage ring `stageRLoc st.W st.V` has smooth factorization over `k`. -/
private lemma stageHasSmoothFactorization_RLoc {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) :
    HasSmoothFactorization k (stageRLoc (k := k) st.W st.V) := by
  have : Algebra.Smooth k (stageS k st.W st.V) :=
    { formallySmooth := inferInstance
      finitePresentation := inferInstance }
  exact HasSmoothFactorization.trans HasSmoothFactorization.of_smooth
    (HasSmoothFactorization.of_isLocalization (stageQ (k := k) st.W st.V).primeCompl)

/-- The stage local ring `stageA st` has Krull dimension `D`. -/
lemma stageRingKrullDim {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx) :
    ringKrullDim (stageA st) = (D : WithBot ℕ∞) := by
  rw [PaperLib.RingTheory.RegularLocalRing.ringKrullDim_localization_atPrime_of_etale
    (R := stageRLoc (k := k) st.W st.V) (stageM st) (stageM_comap st), st.hdim_R]

/-- The stage local ring `stageA st` admits smooth factorization over `k`. -/
lemma stageHasSmoothFactorization {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) :
    HasSmoothFactorization k (stageA st) := by
  have hHSF_E : HasSmoothFactorization k st.E :=
    HasSmoothFactorization.trans (stageHasSmoothFactorization_RLoc st)
      (HasSmoothFactorization.of_smooth (A := stageRLoc (k := k) st.W st.V) (R := st.E))
  exact HasSmoothFactorization.trans hHSF_E
    (HasSmoothFactorization.of_isLocalization (stageM st).primeCompl)

/-- Polynomial-level stage map `φ_S : k[W ⊔ V] →ₐ[k] R` sending `X w ↦ s w` and `X v ↦ s v`. -/
private noncomputable def stagePhiS (ctx : RegularLocalPBasisDecomp k R p D)
    (W V : Finset (ResidueField R)) : stageS k W V →ₐ[k] R :=
  MvPolynomial.aeval (Sum.elim (fun w : W ↦ ctx.s w.val) (fun v : V ↦ ctx.s v.val))

/-- Composing `stagePhiS` with `residue R` recovers the stage polynomial evaluation `stageEv`. -/
private lemma stagePhiS_residue (ctx : RegularLocalPBasisDecomp k R p D)
    (W V : Finset (ResidueField R)) (f : stageS k W V) :
    residue R (stagePhiS ctx W V f) = stageEv (k := k) W V f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [stagePhiS, stageEv, MvPolynomial.aeval_C]
    rfl
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    congr 1
    rcases i with w | v
    · simp [stagePhiS, stageEv, ctx.hs]
    · simp [stagePhiS, stageEv, ctx.hs]

/-- Localized polynomial stage map `φ_R : R_loc →ₐ[k] R`. -/
private noncomputable def stagePhiR (ctx : RegularLocalPBasisDecomp k R p D)
    (W V : Finset (ResidueField R)) : stageRLoc (k := k) W V →ₐ[k] R :=
  IsLocalization.liftAlgHom (M := (stageQ (k := k) W V).primeCompl)
    (f := stagePhiS ctx W V) fun t ↦ by
      have ht_ne : residue R (stagePhiS ctx W V t.val) ≠ 0 := by
        rw [stagePhiS_residue]
        exact t.property
      exact of_not_not fun hnu ↦
        ht_ne ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu))

/-- The localized stage map `stagePhiR` agrees with `stagePhiS` on polynomial elements. -/
private lemma stagePhiR_algebraMap (ctx : RegularLocalPBasisDecomp k R p D)
    (W V : Finset (ResidueField R)) (f : stageS k W V) :
    stagePhiR ctx W V (algebraMap (stageS k W V) (stageRLoc (k := k) W V) f) =
      stagePhiS ctx W V f :=
  IsLocalization.lift_eq _ f

/-- Composing `stagePhiR` with `residue R` recovers the localized residue map `stageRhoR`. -/
private lemma stagePhiR_residue (ctx : RegularLocalPBasisDecomp k R p D)
    (W V : Finset (ResidueField R)) (r : stageRLoc (k := k) W V) :
    residue R (stagePhiR ctx W V r) = stageRhoR (k := k) W V r := by
  obtain ⟨⟨f, t⟩, hft⟩ := IsLocalization.surj (stageQ (k := k) W V).primeCompl r
  have ht_ne : stageEv (k := k) W V t.val ≠ 0 := t.property
  have h1 := congrArg (fun z ↦ residue R (stagePhiR ctx W V z)) hft
  have h2 := congrArg (stageRhoR (k := k) W V) hft
  simp only [map_mul, stagePhiR_algebraMap, stagePhiS_residue, stageRhoR_algebraMap] at h1 h2
  exact mul_right_cancel₀ ht_ne (h1.trans h2.symm)

/-- Henselian étale lift `φ_E : E →ₐ[k] R` over `φ_R` with residue map `ρ_E`. -/
private lemma exists_stagePhiE {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) :
    ∃ φ_E : st.E →ₐ[k] R,
      (∀ r : stageRLoc (k := k) st.W st.V,
        φ_E (algebraMap (stageRLoc (k := k) st.W st.V) st.E r) =
          stagePhiR ctx st.W st.V r) ∧
      (∀ x : st.E, residue R (φ_E x) = st.rhoE x) := by
  let : Algebra (stageRLoc (k := k) st.W st.V) R := (stagePhiR ctx st.W st.V).toRingHom.toAlgebra
  let : Algebra (stageRLoc (k := k) st.W st.V) (ResidueField R) :=
    ((residue R).comp (stagePhiR ctx st.W st.V).toRingHom).toAlgebra
  have : IsScalarTower (stageRLoc (k := k) st.W st.V) R (ResidueField R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let ρ_R_alg : st.E →ₐ[stageRLoc (k := k) st.W st.V] ResidueField R :=
    { toRingHom := st.rhoE.toRingHom
      commutes' := fun r ↦ by
        change st.rhoE (algebraMap _ st.E r) = residue R (stagePhiR ctx st.W st.V r)
        rw [st.hcompat_ρE, stagePhiR_residue] }
  have : HenselianLocalRing R := TauCeti.IsAdicComplete.henselianLocalRing R
  obtain ⟨φ_R_alg, hφ_res⟩ :=
    (TauCeti.HenselianLocalRing.comp_bijective_of_algebra
      (R := stageRLoc (k := k) st.W st.V) (S := R) (A := st.E)).2 ρ_R_alg
  let φ_k : st.E →ₐ[k] R :=
    { toRingHom := φ_R_alg.toRingHom
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) st.E]
        have h1 := φ_R_alg.commutes (algebraMap k (stageRLoc (k := k) st.W st.V) c)
        exact h1.trans ((stagePhiR ctx st.W st.V).commutes c) }
  refine ⟨φ_k, fun r ↦ φ_R_alg.commutes r, fun x ↦ ?_⟩
  exact AlgHom.congr_fun hφ_res x

/-- Canonical Henselian étale lift `φ_E : E →ₐ[k] R`. -/
private noncomputable def stagePhiE {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : st.E →ₐ[k] R :=
  (exists_stagePhiE st).choose

/-- The étale lift `stagePhiE st` extends `stagePhiR` along `stageRLoc → st.E`. -/
private lemma stagePhiE_algebraMap {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) (r : stageRLoc (k := k) st.W st.V) :
    stagePhiE st (algebraMap (stageRLoc (k := k) st.W st.V) st.E r) =
      stagePhiR ctx st.W st.V r :=
  (exists_stagePhiE st).choose_spec.1 r

/-- Composing `stagePhiE st` with `residue R` recovers `st.rhoE`. -/
private lemma stagePhiE_residue {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) (x : st.E) :
    residue R (stagePhiE st x) = st.rhoE x :=
  (exists_stagePhiE st).choose_spec.2 x

/-- Localized stage homomorphism `φ_A : A →ₐ[k] R`. -/
noncomputable def stagePhiA {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : stageA st →ₐ[k] R :=
  IsLocalization.liftAlgHom (M := (stageM st).primeCompl) (f := stagePhiE st) fun t ↦ by
    have ht_ne : residue R (stagePhiE st t.val) ≠ 0 := by
      rw [stagePhiE_residue]
      exact t.property
    exact of_not_not fun hnu ↦ ht_ne ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hnu))

/-- The localized stage lift `stagePhiA st` extends `stagePhiE st` along `st.E → stageA st`. -/
private lemma stagePhiA_algebraMap {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) (x : st.E) :
    stagePhiA st (algebraMap st.E (stageA st) x) = stagePhiE st x :=
  IsLocalization.lift_eq _ x

/-- Composing `stagePhiA st` with `residue R` recovers `stageRhoA st`. -/
lemma stagePhiA_residue {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx)
    (a : stageA st) :
    residue R (stagePhiA st a) = stageRhoA st a := by
  obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.surj (stageM st).primeCompl a
  have ht_ne : st.rhoE t.val ≠ 0 := t.property
  have h1 := congrArg (fun z ↦ residue R (stagePhiA st z)) hxt
  have h2 := congrArg (stageRhoA st) hxt
  simp only [map_mul, stagePhiA_algebraMap, stagePhiE_residue, stageRhoA_algebraMap] at h1 h2
  exact mul_right_cancel₀ ht_ne (h1.trans h2.symm)

/-- The stage lift `stagePhiA st` sends the `W`-coordinate `stageXW st w` to `ctx.s w`. -/
@[simp]
lemma stagePhiA_XW {ctx : RegularLocalPBasisDecomp k R p D} (st : EtaleApproxStage ctx)
    (w : st.W) :
    stagePhiA st (stageXW st w) = ctx.s w.val := by
  dsimp only [stageXW]
  rw [stagePhiA_algebraMap st, stagePhiE_algebraMap st, stagePhiR_algebraMap]
  simp [stagePhiS]

end ApproximationStages

/-- Finite `p`-monomial expansion in `κ^p(Λ̄₀ ∪ W)` deduced from
`PaperLib.RingTheory.Subring.exists_pMonomial_repr_of_mem_subfield_closure_pow_image_union`. -/
private lemma exists_pMonomial_repr_of_mem_adjoinPow_union {k κ : Type u} [Field k] [Field κ]
    [DecidableEq k] [DecidableEq κ] [Algebra k κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (Λ₀ : Set k) (W : Finset κ) {x : κ}
    (hx : x ∈ adjoinPow p κ (algebraMap k κ '' Λ₀ ∪ (W : Set κ))) :
    ∃ (U : Finset k), (U : Set k) ⊆ Λ₀ ∧
      ∃ c : (U → Fin p) → (W → Fin p) → κ,
        x = ∑ α : U → Fin p, ∑ β : W → Fin p,
          (c α β) ^ p * (∏ u : U, algebraMap k κ u.val ^ (α u).val) *
            (∏ w : W, (w : κ) ^ (β w).val) := by
  have hx' : x ∈ Subfield.closure
      (Set.range (fun z : κ ↦ z ^ p) ∪ (algebraMap k κ '' Λ₀ ∪ (W : Set κ))) := by
    have hfr : Set.range (fun z : κ ↦ z ^ p) = ((frobenius κ p).fieldRange : Set κ) := by
      ext z
      simp [frobenius_def]
    rw [adjoinPow_def] at hx
    simpa only [← hfr] using hx
  exact PaperLib.RingTheory.Subring.exists_pMonomial_repr_of_mem_subfield_closure_pow_image_union
    p (algebraMap k κ) Λ₀ W hx'

section ApproximationSteps

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {p D : ℕ} [Fact p.Prime] [CharP k p] [CharP (ResidueField R) p]

/-- Base stage `e = 0` of the approximation tower, together with elements `g : Fin D → stageA st₀`
in `maximalIdeal (stageA st₀)` whose images under `φ₀` match `u_j` modulo `𝔪_R^p`. -/
theorem exists_etaleApproxStage_zero (ctx : RegularLocalPBasisDecomp k R p D) :
    ∃ (st₀ : EtaleApproxStage ctx) (g : Fin D → stageA st₀),
      (∀ j : Fin D, g j ∈ maximalIdeal (stageA st₀)) ∧
      (∀ j : Fin D, stagePhiA st₀ (g j) - ctx.u j ∈ maximalIdeal R ^ p) := by
  classical
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hrepr : ∀ j : Fin D, ∃ (U : Finset k), (U : Set k) ⊆ ctx.Λ₀ ∧
      ∃ c : (U → Fin p) → ResidueField R,
        algebraMap k (ResidueField R) (ctx.t j) =
          ∑ α : U → Fin p,
            (c α) ^ p * ∏ u : U, algebraMap k (ResidueField R) u.val ^ (α u).val := by
    intro j
    have hj : algebraMap k (ResidueField R) (ctx.t j) ∈
        adjoinPow p (ResidueField R)
          (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪
            ((∅ : Finset (ResidueField R)) : Set (ResidueField R))) := by
      simpa using ctx.hΛ₀_cover (ctx.t j)
    obtain ⟨U, hU, c, hc⟩ :=
      exists_pMonomial_repr_of_mem_adjoinPow_union p ctx.Λ₀ ∅ hj
    refine ⟨U, hU, fun α ↦ c α (fun w ↦ absurd w.property (Finset.notMem_empty _)), ?_⟩
    rw [hc]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.prod_eq_one (fun (w : (∅ : Finset (ResidueField R))) _ ↦
      absurd w.property (Finset.notMem_empty _)), mul_one]
    congr 3
  choose U_j hU_j c_j hc_j using hrepr
  let C₀ : Finset (ResidueField R) :=
    Finset.univ.biUnion fun j : Fin D ↦ Finset.univ.image (c_j j)
  let K₀ : IntermediateField k (ResidueField R) := IntermediateField.adjoin k (C₀ : Set _)
  have hK₀_fg : K₀.FG := ⟨C₀, rfl⟩
  obtain ⟨W₀, V₀, -, hW₀_sub, hV₀_sub, hW₀_disj, hV₀_disj, hWV₀_disj, hcard₀, hW₀_pi,
      hV₀_in, hWV₀_top⟩ :=
    exists_stage_pBasis p ctx.ht_inj ctx.hdisj ctx.hΛ_pi_k ctx.hΛ_top_k ctx.hΛ₀_pi_κ
      K₀ hK₀_fg ∅ (by simp) (by simp) (by simpa using ctx.hΛ₀_pi_κ)
  obtain ⟨_, hdim_R₀, -, _, B₀, instCR_B₀, _, instAlgk_B₀, instAlgR_B₀, instTower_B₀, _,
      ρ_B₀, hFin_B₀, hEt_B₀, -, hrange_B₀, hcompat_B₀, hFrob_B₀⟩ :=
    exists_stage_local_etale p K₀ hK₀_fg W₀ V₀ hW₀_sub hV₀_sub hcard₀ hWV₀_top
  let st₀ : EtaleApproxStage ctx :=
    { K := K₀, hK_fg := hK₀_fg, W := W₀, V := V₀
      hW_sub := hW₀_sub, hV_sub := hV₀_sub, hW_disj := hW₀_disj, hV_disj := hV₀_disj
      hWV_disj := hWV₀_disj, hcard := hcard₀, hW_pi := hW₀_pi, hV_in := hV₀_in
      hdim_R := hdim_R₀
      E := B₀, instCommRingE := instCR_B₀, instAlgkE := instAlgk_B₀
      instAlgRE := instAlgR_B₀, instTowerE := instTower_B₀
      hFin_E := hFin_B₀, hEt_E := hEt_B₀, rhoE := ρ_B₀, hrange_ρE := hrange_B₀
      hcompat_ρE := hcompat_B₀, hFrob_E := hFrob_B₀ }
  have hlift_c : ∀ (j : Fin D) (α : U_j j → Fin p),
      ∃ b : st₀.E, st₀.rhoE b = c_j j α := by
    intro j α
    have hc_mem : c_j j α ∈ (K₀ : Set (ResidueField R)) :=
      IntermediateField.subset_adjoin k _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨α, Finset.mem_univ _, rfl⟩⟩))
    have hc_rng : c_j j α ∈ Set.range st₀.rhoE := st₀.hrange_ρE.symm ▸ hc_mem
    exact hc_rng
  choose ctilde hc_tilde using hlift_c
  let g : Fin D → stageA st₀ := fun j ↦
    algebraMap k (stageA st₀) (ctx.t j) -
      ∑ α : U_j j → Fin p,
        (algebraMap st₀.E (stageA st₀) (ctilde j α)) ^ p *
          ∏ u : U_j j, algebraMap k (stageA st₀) u.val ^ (α u).val
  refine ⟨st₀, g, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [← stageKer_rhoA st₀, RingHom.mem_ker]
    change stageRhoA st₀ (g j) = 0
    simp only [g, map_sub, AlgHom.commutes, map_sum, map_mul, map_pow, map_prod,
      stageRhoA_algebraMap, hc_tilde]
    rw [← hc_j j, sub_self]
  · have hφg : stagePhiA st₀ (g j) = algebraMap k R (ctx.t j) -
        ∑ α : U_j j → Fin p,
          (stagePhiE st₀ (ctilde j α)) ^ p * ∏ u : U_j j, algebraMap k R u.val ^ (α u).val := by
      simp only [g, map_sub, AlgHom.commutes, map_sum, map_mul, map_pow, map_prod,
        stagePhiA_algebraMap]
    have hs_t : ctx.s (algebraMap k (ResidueField R) (ctx.t j)) =
        ∑ α : U_j j → Fin p,
          (ctx.s (c_j j α)) ^ p * ∏ u : U_j j, algebraMap k R u.val ^ (α u).val := by
      rw [hc_j j, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, map_pow, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [map_pow, ctx.hs_Λ₀ u.val (hU_j j (Finset.mem_coe.mpr u.property))]
    have hdiff : stagePhiA st₀ (g j) - ctx.u j =
        ∑ α : U_j j → Fin p,
          (ctx.s (c_j j α) - stagePhiE st₀ (ctilde j α)) ^ p *
            ∏ u : U_j j, algebraMap k R u.val ^ (α u).val := by
      rw [hφg, ctx.ht_eq j, hs_t]
      have h1 : (∑ α : U_j j → Fin p,
            (ctx.s (c_j j α)) ^ p * ∏ u : U_j j, algebraMap k R u.val ^ (α u).val) + ctx.u j -
          (∑ α : U_j j → Fin p,
            (stagePhiE st₀ (ctilde j α)) ^ p * ∏ u : U_j j, algebraMap k R u.val ^ (α u).val) -
          ctx.u j =
          ∑ α : U_j j → Fin p,
            ((ctx.s (c_j j α)) ^ p - (stagePhiE st₀ (ctilde j α)) ^ p) *
              ∏ u : U_j j, algebraMap k R u.val ^ (α u).val := by
        rw [add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      rw [h1]
      refine Finset.sum_congr rfl fun α _ ↦ by rw [sub_pow_char]
    rw [hdiff]
    refine Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ p)
    rw [← residue_eq_zero_iff, map_sub, ctx.hs, stagePhiE_residue, hc_tilde, sub_self]

/-- Bundled transition step `st → st'` in the smooth/étale approximation tower. -/
structure EtaleApproxStep {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) where
  /-- Next stage `e + 1` of the approximation tower. -/
  st' : EtaleApproxStage ctx
  /-- Transition `k`-algebra homomorphism `stageA st →ₐ[k] stageA st'`. -/
  ψ : stageA st →ₐ[k] stageA st'
  hK_le : st.K ≤ st'.K
  hW_le : st.W ⊆ st'.W
  hψ_rho : ∀ a : stageA st, stageRhoA st' (ψ a) = stageRhoA st a
  hψ_XW : ∀ w : st.W, ψ (stageXW st w) = stageXW st' ⟨w.val, hW_le w.property⟩
  hψ_mem : ∀ a : stageA st, ψ a ∈ Subring.closure
    (Set.range (algebraMap k (stageA st')) ∪
      Set.range (fun x : stageA st' ↦ x ^ p) ∪
      Set.range (fun w : st.W ↦ stageXW st' ⟨w.val, hW_le w.property⟩))
  hψ_diff : ∀ a : stageA st, stagePhiA st' (ψ a) - stagePhiA st a ∈ maximalIdeal R ^ p

/-- Base congruence on `E` lifted from `R_loc` via formal unramifiedness
(`Algebra.FormallyUnramified.ext`). -/
private lemma stage_etale_congruence {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx)
    {B' : Type u} [CommRing B'] [Algebra k B'] [Algebra (stageRLoc (k := k) st.W st.V) B']
    [IsScalarTower k (stageRLoc (k := k) st.W st.V) B']
    (φ_E' : (B' ⊗[stageRLoc (k := k) st.W st.V] st.E) →ₐ[k] R)
    (hφ_B' : ∀ r : stageRLoc (k := k) st.W st.V,
      φ_E' ((algebraMap (stageRLoc (k := k) st.W st.V) B' r) ⊗ₜ[stageRLoc (k := k) st.W st.V]
        (1 : st.E)) - stagePhiR ctx st.W st.V r ∈ maximalIdeal R ^ p)
    (hφ_res : ∀ x : st.E,
      residue R (φ_E' ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] x)) = st.rhoE x) :
    ∀ x : st.E,
      φ_E' ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] x) - stagePhiE st x ∈
        maximalIdeal R ^ p := by
  let I : Ideal R := maximalIdeal R ^ p
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let : Algebra (stageRLoc (k := k) st.W st.V) (R ⧸ I) :=
    (q.comp (stagePhiR ctx st.W st.V).toRingHom).toAlgebra
  let f₁ : st.E →ₐ[stageRLoc (k := k) st.W st.V] (R ⧸ I) :=
    { toRingHom :=
        q.comp (φ_E'.toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := stageRLoc (k := k) st.W st.V)
            (A := B') (B := st.E)).toRingHom)
      commutes' := fun r ↦ by
        change q (φ_E' ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] algebraMap _ st.E r)) =
          q (stagePhiR ctx st.W st.V r)
        have htmul : ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] algebraMap _ st.E r) =
            (algebraMap (stageRLoc (k := k) st.W st.V) B' r) ⊗ₜ[stageRLoc (k := k) st.W st.V]
              (1 : st.E) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul]
        rw [htmul]
        exact Ideal.Quotient.eq.mpr (hφ_B' r) }
  let f₂ : st.E →ₐ[stageRLoc (k := k) st.W st.V] (R ⧸ I) :=
    { toRingHom := q.comp (stagePhiE st).toRingHom
      commutes' := fun r ↦ by
        change q (stagePhiE st (algebraMap _ st.E r)) = q (stagePhiR ctx st.W st.V r)
        rw [stagePhiE_algebraMap] }
  let J : Ideal (R ⧸ I) := (maximalIdeal R).map q
  have hJ_nil : IsNilpotent J := ⟨p, by
    rw [Ideal.zero_eq_bot, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]⟩
  have hf_eq : f₁ = f₂ := Algebra.FormallyUnramified.ext J hJ_nil fun x ↦ by
    change Ideal.Quotient.mk J (q (φ_E' ((1 : B') ⊗ₜ x))) =
      Ideal.Quotient.mk J (q (stagePhiE st x))
    rw [Ideal.Quotient.eq, ← map_sub]
    refine Ideal.mem_map_of_mem q ?_
    rw [← residue_eq_zero_iff, map_sub, hφ_res x, stagePhiE_residue, sub_self]
  intro x
  exact Ideal.Quotient.eq.mp (AlgHom.congr_fun hf_eq x)

/-- Inductive stage construction `e → e + 1` of the smooth/étale approximation tower. -/
theorem exists_etaleApproxStage_step {ctx : RegularLocalPBasisDecomp k R p D}
    (st : EtaleApproxStage ctx) : Nonempty (EtaleApproxStep st) := by
  classical
  have hp : p.Prime := Fact.out
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  -- Step 1: Express every `v ∈ V` as a `p`-monomial sum over `Λ₀` and `W`, enlarge `K`, build
  -- stage `p`-basis `(W', V')` and local étale `R'_loc → B'`.
  choose U_v hU_v c_v hc_v using fun v : st.V ↦
    exists_pMonomial_repr_of_mem_adjoinPow_union p ctx.Λ₀ st.W (st.hV_in v.val v.property)
  obtain ⟨S_K, hS_K⟩ := st.hK_fg
  let C_new : Finset (ResidueField R) :=
    Finset.univ.biUnion fun v : st.V ↦
      Finset.univ.biUnion fun α : U_v v → Fin p ↦ Finset.univ.image (c_v v α)
  let K' : IntermediateField k (ResidueField R) :=
    IntermediateField.adjoin k ((S_K ∪ C_new : Finset _) : Set _)
  have hK'_fg : K'.FG := ⟨S_K ∪ C_new, rfl⟩
  have hK_le : st.K ≤ K' := by
    rw [← hS_K]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      IntermediateField.subset_adjoin k _
        (Finset.mem_coe.mpr (Finset.mem_union_left C_new (Finset.mem_coe.mp hx)))
  obtain ⟨W', V', hW_le, hW'_sub, hV'_sub, hW'_disj, hV'_disj, hWV'_disj, hcard', hW'_pi,
      hV'_in, hWV'_top⟩ :=
    exists_stage_pBasis p ctx.ht_inj ctx.hdisj ctx.hΛ_pi_k ctx.hΛ_top_k ctx.hΛ₀_pi_κ
      K' hK'_fg st.W (st.hW_sub.trans hK_le) st.hW_disj st.hW_pi
  obtain ⟨_, hdim_R', -, _, B', _, _, _, instAlgR_B', instTower_B', _, ρ_B', hFin_B', hEt_B',
      hker_B', hrange_B', hcompat_B', hFrob_B'⟩ :=
    exists_stage_local_etale p K' hK'_fg W' V' hW'_sub hV'_sub hcard' hWV'_top
  let : Algebra (stageRLoc (k := k) W' V') B' := instAlgR_B'
  have : IsScalarTower k (stageRLoc (k := k) W' V') B' := instTower_B'
  have : Module.Finite (stageRLoc (k := k) W' V') B' := hFin_B'
  have : Algebra.Etale (stageRLoc (k := k) W' V') B' := hEt_B'
  have hcompat_B'' : ∀ x : stageRLoc (k := k) W' V',
      ρ_B' (algebraMap (stageRLoc (k := k) W' V') B' x) = stageRhoR (k := k) W' V' x :=
    fun x ↦ hcompat_B' x
  have hFrob_B'' : Subring.closure
      (Set.range (algebraMap (stageRLoc (k := k) W' V') B') ∪
        Set.range (fun b : B' ↦ b ^ p)) = ⊤ :=
    hFrob_B'
  -- Step 2: Lift `c_v α β` to `B'`, define `τ_S : S → B'` and `τ_R : R_loc → B'`.
  have hlift_c : ∀ (v : st.V) (α : U_v v → Fin p) (β : st.W → Fin p),
      ∃ b : B', ρ_B' b = c_v v α β := by
    intro v α β
    have hmem : c_v v α β ∈ (K' : Set (ResidueField R)) :=
      IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr (Finset.mem_union_right S_K
        (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨β, Finset.mem_univ _, rfl⟩⟩⟩)))
    have hrng : c_v v α β ∈ Set.range ρ_B' := hrange_B'.symm ▸ hmem
    exact hrng
  choose ctilde hc_tilde using hlift_c
  let xB' : st.W → B' := fun w ↦
    algebraMap (stageRLoc (k := k) W' V') B'
      (algebraMap (stageS k W' V') (stageRLoc (k := k) W' V')
        (MvPolynomial.X (Sum.inl ⟨w.val, hW_le w.property⟩)))
  have hρ_xB' : ∀ w : st.W, ρ_B' (xB' w) = (w : ResidueField R) := fun w ↦ by
    dsimp only [xB']
    rw [hcompat_B'', stageRhoR_algebraMap]
    simp [stageEv]
  let τ_S : stageS k st.W st.V →ₐ[k] B' :=
    MvPolynomial.aeval (Sum.elim xB' fun v : st.V ↦
      ∑ α : U_v v → Fin p, ∑ β : st.W → Fin p,
        (ctilde v α β) ^ p *
          (∏ u : U_v v, algebraMap k B' u.val ^ (α u).val) *
          (∏ w : st.W, (xB' w) ^ (β w).val))
  have hρ_τS : ∀ f : stageS k st.W st.V, ρ_B' (τ_S f) = stageEv (k := k) st.W st.V f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [τ_S, stageEv]
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul, hf]
      congr 1
      rcases i with w | v
      · simp [τ_S, stageEv, hρ_xB']
      · simp only [τ_S, stageEv, MvPolynomial.aeval_X, Sum.elim_inr, map_sum, map_mul, map_pow,
          map_prod, AlgHom.commutes, hc_tilde, hρ_xB']
        exact (hc_v v).symm
  let τ_R : stageRLoc (k := k) st.W st.V →ₐ[k] B' :=
    IsLocalization.liftAlgHom (M := (stageQ (k := k) st.W st.V).primeCompl) (f := τ_S) fun t ↦ by
      have ht_ne : ρ_B' (τ_S t.val) ≠ 0 := by rw [hρ_τS]; exact t.property
      exact of_not_not fun hnu ↦ ht_ne (by
        have hmem : τ_S t.val ∈ RingHom.ker ρ_B'.toRingHom :=
          hker_B'.symm ▸ (mem_maximalIdeal _).mpr hnu
        exact hmem)
  have hτ_R_alg : ∀ f : stageS k st.W st.V,
      τ_R (algebraMap (stageS k st.W st.V) (stageRLoc (k := k) st.W st.V) f) = τ_S f :=
    fun f ↦ IsLocalization.lift_eq _ f
  have hρ_τR : ∀ r : stageRLoc (k := k) st.W st.V,
      ρ_B' (τ_R r) = stageRhoR (k := k) st.W st.V r := by
    intro r
    obtain ⟨⟨f, t⟩, hft⟩ := IsLocalization.surj (stageQ (k := k) st.W st.V).primeCompl r
    have ht_ne : stageEv (k := k) st.W st.V t.val ≠ 0 := t.property
    have h1 := congrArg (fun z ↦ ρ_B' (τ_R z)) hft
    have h2 := congrArg (stageRhoR (k := k) st.W st.V) hft
    simp only [map_mul, hτ_R_alg, hρ_τS, stageRhoR_algebraMap] at h1 h2
    exact mul_right_cancel₀ ht_ne (h1.trans h2.symm)
  -- Step 3: Base change `E' := B' ⊗[R_loc] E` and build stage `st'`.
  let : Algebra (stageRLoc (k := k) st.W st.V) B' := τ_R.toRingHom.toAlgebra
  have : IsScalarTower k (stageRLoc (k := k) st.W st.V) B' :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (τ_R.commutes c).symm
  let E' : Type u := B' ⊗[stageRLoc (k := k) st.W st.V] st.E
  let incL : B' →ₐ[stageRLoc (k := k) st.W st.V] E' := Algebra.TensorProduct.includeLeft
  let incR : st.E →ₐ[stageRLoc (k := k) st.W st.V] E' := Algebra.TensorProduct.includeRight
  let : Algebra (stageRLoc (k := k) W' V') E' :=
    { algebraMap := incL.toRingHom.comp (algebraMap (stageRLoc (k := k) W' V') B')
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun r z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul b e =>
          change (r • b) ⊗ₜ[stageRLoc (k := k) st.W st.V] e =
            ((algebraMap (stageRLoc (k := k) W' V') B' r) ⊗ₜ[stageRLoc (k := k) st.W st.V]
              (1 : st.E)) * (b ⊗ₜ e)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
        | add z₁ z₂ h₁ h₂ => rw [smul_add, mul_add, h₁, h₂] }
  have : IsScalarTower (stageRLoc (k := k) W' V') B' E' :=
    ⟨fun r b z ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        map_mul, mul_assoc]
      rfl⟩
  have : IsScalarTower k (stageRLoc (k := k) W' V') E' :=
    ⟨fun c r z ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        map_mul, mul_assoc]
      congr 1
      change incL (algebraMap (stageRLoc (k := k) W' V') B' (algebraMap k _ c)) =
        algebraMap k E' c
      rw [← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) W' V') B',
        IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) B',
        incL.commutes, ← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) E']⟩
  have hFin_B'E' : Module.Finite B' E' := inferInstance
  have hFin_E' : Module.Finite (stageRLoc (k := k) W' V') E' := Module.Finite.trans B' E'
  have hEt_B'E' : Algebra.Etale B' E' := inferInstance
  have hEt_E' : Algebra.Etale (stageRLoc (k := k) W' V') E' :=
    Algebra.Etale.comp (stageRLoc (k := k) W' V') B' E'
  let : Algebra (stageRLoc (k := k) st.W st.V) (ResidueField R) :=
    (stageRhoR (k := k) st.W st.V).toRingHom.toAlgebra
  let ρ_B'_R : B' →ₐ[stageRLoc (k := k) st.W st.V] ResidueField R :=
    { toRingHom := ρ_B'.toRingHom, commutes' := hρ_τR }
  let ρ_E_R : st.E →ₐ[stageRLoc (k := k) st.W st.V] ResidueField R :=
    { toRingHom := st.rhoE.toRingHom, commutes' := st.hcompat_ρE }
  let ρ_E'_R : E' →ₐ[stageRLoc (k := k) st.W st.V] ResidueField R :=
    Algebra.TensorProduct.lift ρ_B'_R ρ_E_R (fun _ _ ↦ mul_comm _ _)
  let ρ_E' : E' →ₐ[k] ResidueField R :=
    { toRingHom := ρ_E'_R.toRingHom
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) E']
        exact (ρ_E'_R.commutes _).trans ((stageRhoR (k := k) st.W st.V).commutes c) }
  have hρ_E'_tmul : ∀ (b : B') (x : st.E),
      ρ_E' (b ⊗ₜ x) = ρ_B' b * st.rhoE x := fun b x ↦
    Algebra.TensorProduct.lift_tmul ρ_B'_R ρ_E_R (fun _ _ ↦ mul_comm _ _) b x
  have hrange_E' : Set.range ρ_E' = (K' : Set (ResidueField R)) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul b x =>
        rw [hρ_E'_tmul]
        have hb : ρ_B' b ∈ K' := by
          rw [← SetLike.mem_coe, ← hrange_B']; exact ⟨b, rfl⟩
        have hx : st.rhoE x ∈ st.K := by
          rw [← SetLike.mem_coe, ← st.hrange_ρE]; exact ⟨x, rfl⟩
        exact K'.mul_mem hb (hK_le hx)
      | add z₁ z₂ h₁ h₂ => rw [map_add]; exact K'.add_mem h₁ h₂
    · intro hy
      obtain ⟨b, hb⟩ := hrange_B'.symm ▸ hy
      exact ⟨b ⊗ₜ 1, by rw [hρ_E'_tmul, hb, map_one, mul_one]⟩
  have hcompat_E' : ∀ r : stageRLoc (k := k) W' V',
      ρ_E' (algebraMap (stageRLoc (k := k) W' V') E' r) =
        stageRhoR (k := k) W' V' r := fun r ↦ by
    change ρ_E' (algebraMap (stageRLoc (k := k) W' V') B' r ⊗ₜ 1) = _
    rw [hρ_E'_tmul, hcompat_B'', map_one, mul_one]
  have hFrob_E' : Subring.closure
      (Set.range (algebraMap (stageRLoc (k := k) W' V') E') ∪
        Set.range (fun z : E' ↦ z ^ p)) = ⊤ := by
    let T : Subring E' := Subring.closure
      (Set.range (algebraMap (stageRLoc (k := k) W' V') E') ∪ Set.range (fun z : E' ↦ z ^ p))
    have hB'_le : ∀ b : B', incL b ∈ T := by
      let S_pre : Subring B' := T.comap incL.toRingHom
      have hle : Subring.closure
          (Set.range (algebraMap (stageRLoc (k := k) W' V') B') ∪
            Set.range (fun b : B' ↦ b ^ p)) ≤ S_pre :=
        Subring.closure_le.mpr (Set.union_subset
          (by
            rintro _ ⟨r, rfl⟩
            exact Subring.subset_closure (Or.inl ⟨r, rfl⟩))
          (by
            rintro _ ⟨b, rfl⟩
            change incL (b ^ p) ∈ T
            rw [map_pow]
            exact Subring.subset_closure (Or.inr ⟨incL b, rfl⟩)))
      rw [hFrob_B''] at hle
      intro b; exact hle trivial
    have hgen := PaperLib.RingTheory.Subring.subring_closure_tensorProduct_pow
      (R₀ := stageRLoc (k := k) st.W st.V) (B := B') (E := st.E) p st.hFrob_E
    have hle : Subring.closure (Set.range incL ∪ Set.range (fun z : E' ↦ z ^ p)) ≤ T :=
      Subring.closure_le.mpr (Set.union_subset
        (by rintro _ ⟨b, rfl⟩; exact hB'_le b)
        (by rintro _ ⟨z, rfl⟩; exact Subring.subset_closure (Or.inr ⟨z, rfl⟩)))
    rw [hgen] at hle
    exact le_antisymm le_top hle
  let st' : EtaleApproxStage ctx :=
    { K := K', hK_fg := hK'_fg, W := W', V := V'
      hW_sub := hW'_sub, hV_sub := hV'_sub, hW_disj := hW'_disj, hV_disj := hV'_disj
      hWV_disj := hWV'_disj, hcard := hcard', hW_pi := hW'_pi, hV_in := hV'_in
      hdim_R := hdim_R'
      E := E', instCommRingE := inferInstance, instAlgkE := inferInstance
      instAlgRE := inferInstance, instTowerE := inferInstance
      hFin_E := hFin_E', hEt_E := hEt_E', rhoE := ρ_E', hrange_ρE := hrange_E'
      hcompat_ρE := hcompat_E', hFrob_E := hFrob_E' }
  have hM'_prime : (stageM st').IsPrime := stageM_isPrime st'
  -- Step 4: Transition map `ψ : A → A'` and its 4 invariants.
  let ψ_E : st.E →ₐ[k] st'.E :=
    { toRingHom := incR.toRingHom
      commutes' := fun c ↦ by
        change incR (algebraMap k st.E c) = algebraMap k E' c
        rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) st.E,
          incR.commutes,
          ← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) E'] }
  have hψE_rho : ∀ x : st.E, st'.rhoE (ψ_E x) = st.rhoE x := fun x ↦ by
    change ρ_E' ((1 : B') ⊗ₜ x) = st.rhoE x
    rw [hρ_E'_tmul, map_one, one_mul]
  let ψ : stageA st →ₐ[k] stageA st' :=
    IsLocalization.liftAlgHom (M := (stageM st).primeCompl)
      (f := (IsScalarTower.toAlgHom k st'.E (stageA st')).comp ψ_E) fun t ↦ by
        have ht_not : ψ_E t.val ∉ stageM st' := by
          change st'.rhoE (ψ_E t.val) ≠ 0
          rw [hψE_rho]
          exact t.property
        exact IsLocalization.map_units (stageA st')
          (⟨ψ_E t.val, ht_not⟩ : (stageM st').primeCompl)
  have hψ_alg : ∀ x : st.E, ψ (algebraMap st.E (stageA st) x) =
      algebraMap st'.E (stageA st') (ψ_E x) := fun x ↦ IsLocalization.lift_eq _ x
  have hψ_rho : ∀ a : stageA st, stageRhoA st' (ψ a) = stageRhoA st a := by
    intro a
    obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.surj (stageM st).primeCompl a
    have ht_ne : st.rhoE t.val ≠ 0 := t.property
    have h1 := congrArg (fun z ↦ stageRhoA st' (ψ z)) hxt
    have h2 := congrArg (stageRhoA st) hxt
    simp only [map_mul, hψ_alg, stageRhoA_algebraMap, hψE_rho] at h1 h2
    exact mul_right_cancel₀ ht_ne (h1.trans h2.symm)
  have hψ_XW : ∀ w : st.W, ψ (stageXW st w) = stageXW st' ⟨w.val, hW_le w.property⟩ := fun w ↦ by
    dsimp only [stageXW]
    rw [hψ_alg]
    congr 1
    let r₀ : stageRLoc (k := k) st.W st.V :=
      algebraMap (stageS k st.W st.V) (stageRLoc (k := k) st.W st.V)
        (MvPolynomial.X (Sum.inl w))
    change ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] algebraMap _ st.E r₀) =
      (xB' w) ⊗ₜ[stageRLoc (k := k) st.W st.V] (1 : st.E)
    have h1 : ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V]
        algebraMap (stageRLoc (k := k) st.W st.V) st.E r₀) =
        (τ_R r₀) ⊗ₜ[stageRLoc (k := k) st.W st.V] (1 : st.E) := by
      change (1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V]
          algebraMap (stageRLoc (k := k) st.W st.V) st.E r₀ =
        (algebraMap (stageRLoc (k := k) st.W st.V) B' r₀) ⊗ₜ[stageRLoc (k := k) st.W st.V]
          (1 : st.E)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [h1, hτ_R_alg]
    simp [τ_S]
  -- Image containment `hψ_mem`:
  let T_sub : Subring (stageA st') := Subring.closure
    (Set.range (algebraMap k (stageA st')) ∪
      Set.range (fun x : stageA st' ↦ x ^ p) ∪
      Set.range (fun w : st.W ↦ stageXW st' ⟨w.val, hW_le w.property⟩))
  have hT_pow : ∀ x : stageA st', x ^ p ∈ T_sub := fun x ↦
    Subring.subset_closure (Or.inl (Or.inr ⟨x, rfl⟩))
  have hψ_S_mem : ∀ f : stageS k st.W st.V,
      algebraMap st'.E (stageA st') (incL (τ_S f)) ∈ T_sub := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      have heq : algebraMap st'.E (stageA st') (incL (τ_S (MvPolynomial.C c))) =
          algebraMap k (stageA st') c := by
        simp only [τ_S, MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) B',
          incL.commutes, ← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) st'.E,
          ← IsScalarTower.algebraMap_apply k st'.E (stageA st')]
      rw [heq]
      exact Subring.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, map_add, map_add]; exact T_sub.add_mem h₁ h₂
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul]
      refine T_sub.mul_mem hf ?_
      rcases i with w | v
      · have heq : algebraMap st'.E (stageA st') (incL (τ_S (MvPolynomial.X (Sum.inl w)))) =
            stageXW st' ⟨w.val, hW_le w.property⟩ := by simp [τ_S, stageXW, xB', incL]; rfl
        rw [heq]
        exact Subring.subset_closure (Or.inr ⟨w, rfl⟩)
      · simp only [τ_S, MvPolynomial.aeval_X, Sum.elim_inr, map_sum, map_mul, map_pow, map_prod]
        refine T_sub.sum_mem fun α _ ↦ T_sub.sum_mem fun β _ ↦
          T_sub.mul_mem (T_sub.mul_mem ?_ ?_) ?_
        · exact hT_pow _
        · refine T_sub.prod_mem fun u _ ↦ T_sub.pow_mem ?_ _
          have heq : algebraMap st'.E (stageA st') (incL (algebraMap k B' u.val)) =
              algebraMap k (stageA st') u.val := by
            rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) B',
              incL.commutes,
              ← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) st'.E,
              ← IsScalarTower.algebraMap_apply k st'.E (stageA st')]
          rw [heq]
          exact Subring.subset_closure (Or.inl (Or.inl ⟨u.val, rfl⟩))
        · refine T_sub.prod_mem fun w _ ↦ T_sub.pow_mem ?_ _
          have heq : algebraMap st'.E (stageA st') (incL (xB' w)) =
              stageXW st' ⟨w.val, hW_le w.property⟩ := rfl
          rw [heq]
          exact Subring.subset_closure (Or.inr ⟨w, rfl⟩)
  have hψ_R_mem : ∀ r : stageRLoc (k := k) st.W st.V,
      algebraMap st'.E (stageA st') (incL (τ_R r)) ∈ T_sub := by
    intro r
    obtain ⟨⟨f, t⟩, hft⟩ := IsLocalization.surj (stageQ (k := k) st.W st.V).primeCompl r
    have ht_unit : IsUnit (algebraMap st'.E (stageA st') (incL (τ_S t.val))) := by
      have hnt : incL (τ_S t.val) ∉ stageM st' := by
        change ρ_E' (τ_S t.val ⊗ₜ 1) ≠ 0
        rw [hρ_E'_tmul, hρ_τS, map_one, mul_one]
        exact t.property
      exact IsLocalization.map_units (stageA st')
        (⟨incL (τ_S t.val), hnt⟩ : (stageM st').primeCompl)
    obtain ⟨u, hu⟩ := ht_unit
    have hmul : algebraMap st'.E (stageA st') (incL (τ_R r)) * (u : stageA st') =
        algebraMap st'.E (stageA st') (incL (τ_S f)) := by
      rw [hu]
      have h1 := congrArg (fun z ↦ algebraMap st'.E (stageA st') (incL (τ_R z))) hft
      simp only [map_mul, hτ_R_alg] at h1
      exact h1
    have heq : algebraMap st'.E (stageA st') (incL (τ_R r)) =
        algebraMap st'.E (stageA st') (incL (τ_S f)) * (↑u⁻¹ : stageA st') := by
      rw [← hmul, mul_assoc, u.mul_inv, mul_one]
    rw [heq]
    exact T_sub.mul_mem (hψ_S_mem f)
      (PaperLib.RingTheory.Subring.mem_of_mul_eq_one_of_pow_mem
        p hp.ne_zero (hu ▸ hψ_S_mem t.val) (hT_pow _) u.mul_inv)
  have hψ_E_mem : ∀ x : st.E, algebraMap st'.E (stageA st') (ψ_E x) ∈ T_sub := by
    let S_pre : Subring st.E :=
      T_sub.comap ((algebraMap st'.E (stageA st')).comp ψ_E.toRingHom)
    have hle : Subring.closure
        (Set.range (algebraMap (stageRLoc (k := k) st.W st.V) st.E) ∪
          Set.range (fun x : st.E ↦ x ^ p)) ≤ S_pre :=
      Subring.closure_le.mpr (Set.union_subset
        (by
          rintro _ ⟨r, rfl⟩
          simp only [S_pre, Subring.mem_comap, SetLike.mem_coe]
          change algebraMap st'.E (stageA st') ((1 : B') ⊗ₜ algebraMap _ st.E r) ∈ T_sub
          have htmul : ((1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] algebraMap _ st.E r) =
              incL (τ_R r) := by
            change (1 : B') ⊗ₜ[stageRLoc (k := k) st.W st.V] algebraMap _ st.E r =
              (algebraMap (stageRLoc (k := k) st.W st.V) B' r) ⊗ₜ[stageRLoc (k := k) st.W st.V]
                (1 : st.E)
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul]
          rw [htmul]
          exact hψ_R_mem r)
        (by
          rintro _ ⟨x, rfl⟩
          simp only [S_pre, Subring.mem_comap, SetLike.mem_coe]
          change algebraMap st'.E (stageA st') (ψ_E (x ^ p)) ∈ T_sub
          rw [map_pow, map_pow]
          exact hT_pow _))
    rw [st.hFrob_E] at hle
    intro x; exact hle trivial
  have hψ_mem : ∀ a : stageA st, ψ a ∈ T_sub := by
    intro a
    obtain ⟨⟨x, t⟩, hxt⟩ := IsLocalization.surj (stageM st).primeCompl a
    have ht_unit : IsUnit (algebraMap st'.E (stageA st') (ψ_E t.val)) := by
      have hnt : ψ_E t.val ∉ stageM st' := by
        change st'.rhoE (ψ_E t.val) ≠ 0
        rw [hψE_rho]; exact t.property
      exact IsLocalization.map_units (stageA st')
        (⟨ψ_E t.val, hnt⟩ : (stageM st').primeCompl)
    obtain ⟨u, hu⟩ := ht_unit
    have hmul : ψ a * (u : stageA st') = algebraMap st'.E (stageA st') (ψ_E x) := by
      rw [hu]
      have h1 := congrArg ψ hxt
      simp only [map_mul, hψ_alg] at h1
      exact h1
    have heq : ψ a = algebraMap st'.E (stageA st') (ψ_E x) * (↑u⁻¹ : stageA st') := by
      rw [← hmul, mul_assoc, u.mul_inv, mul_one]
    rw [heq]
    exact T_sub.mul_mem (hψ_E_mem x)
      (PaperLib.RingTheory.Subring.mem_of_mul_eq_one_of_pow_mem
        p hp.ne_zero (hu ▸ hψ_E_mem t.val) (hT_pow _) u.mul_inv)
  -- Step 5: Base Cauchy congruence `stagePhiA st' (ψ a) - stagePhiA st a ∈ maximalIdeal R ^ p`.
  let hB : B' →ₐ[k] R :=
    { toRingHom := (stagePhiE st').toRingHom.comp incL.toRingHom
      commutes' := fun c ↦ by
        change stagePhiE st' (incL (algebraMap k B' c)) = algebraMap k R c
        rw [IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) B',
          incL.commutes, ← IsScalarTower.algebraMap_apply k (stageRLoc (k := k) st.W st.V) st'.E]
        exact (stagePhiE st').commutes c }
  have hhB_res : ∀ b : B', residue R (hB b) = ρ_B' b := fun b ↦ by
    change residue R (stagePhiE st' (b ⊗ₜ 1)) = ρ_B' b
    rw [stagePhiE_residue]
    change ρ_E' (b ⊗ₜ 1) = ρ_B' b
    rw [hρ_E'_tmul, map_one, mul_one]
  have hhB_xB' : ∀ w : st.W, hB (xB' w) = ctx.s w.val := fun w ↦ by
    change stagePhiE st' (algebraMap (stageRLoc (k := k) W' V') st'.E
      (algebraMap (stageS k W' V') (stageRLoc (k := k) W' V')
        (MvPolynomial.X (Sum.inl ⟨w.val, hW_le w.property⟩)))) = ctx.s w.val
    rw [stagePhiE_algebraMap, stagePhiR_algebraMap]
    simp [stagePhiS]
  have hS_diff : ∀ f : stageS k st.W st.V,
      hB (τ_S f) - stagePhiS ctx st.W st.V f ∈ maximalIdeal R ^ p := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [τ_S, stagePhiS]
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, map_add, map_add,
        show hB (τ_S f₁) + hB (τ_S f₂) -
            (stagePhiS ctx st.W st.V f₁ + stagePhiS ctx st.W st.V f₂) =
          (hB (τ_S f₁) - stagePhiS ctx st.W st.V f₁) +
            (hB (τ_S f₂) - stagePhiS ctx st.W st.V f₂) by ring]
      exact Ideal.add_mem _ h₁ h₂
    | mul_X f i hf =>
      have hgen : hB (τ_S (MvPolynomial.X i)) - stagePhiS ctx st.W st.V (MvPolynomial.X i) ∈
          maximalIdeal R ^ p := by
        rcases i with w | v
        · simp [τ_S, stagePhiS, hhB_xB']
        · have h1 : hB (τ_S (MvPolynomial.X (Sum.inr v))) =
              ∑ α : U_v v → Fin p, ∑ β : st.W → Fin p,
                (hB (ctilde v α β)) ^ p *
                  (∏ u : U_v v, algebraMap k R u.val ^ (α u).val) *
                  (∏ w : st.W, ctx.s w.val ^ (β w).val) := by
            simp only [τ_S, MvPolynomial.aeval_X, Sum.elim_inr, map_sum, map_mul, map_pow,
              map_prod, AlgHom.commutes, hhB_xB']
          have h2 : stagePhiS ctx st.W st.V (MvPolynomial.X (Sum.inr v)) =
              ∑ α : U_v v → Fin p, ∑ β : st.W → Fin p,
                (ctx.s (c_v v α β)) ^ p *
                  (∏ u : U_v v, algebraMap k R u.val ^ (α u).val) *
                  (∏ w : st.W, ctx.s w.val ^ (β w).val) := by
            simp only [stagePhiS, MvPolynomial.aeval_X, Sum.elim_inr]
            rw [hc_v v, map_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [map_mul, map_mul, map_pow, map_prod, map_prod]
            congr 1
            · congr 1
              refine Finset.prod_congr rfl fun u _ ↦ ?_
              rw [map_pow, ctx.hs_Λ₀ u.val (hU_v v u.property)]
            · refine Finset.prod_congr rfl fun w _ ↦ map_pow ctx.s w.val (β w).val
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Ideal.sum_mem _ fun α _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Ideal.sum_mem _ fun β _ ↦ ?_
          have hterm : (hB (ctilde v α β)) ^ p *
                (∏ u : U_v v, algebraMap k R u.val ^ (α u).val) *
                (∏ w : st.W, ctx.s w.val ^ (β w).val) -
              (ctx.s (c_v v α β)) ^ p *
                (∏ u : U_v v, algebraMap k R u.val ^ (α u).val) *
                (∏ w : st.W, ctx.s w.val ^ (β w).val) =
              (hB (ctilde v α β) - ctx.s (c_v v α β)) ^ p *
                ((∏ u : U_v v, algebraMap k R u.val ^ (α u).val) *
                  (∏ w : st.W, ctx.s w.val ^ (β w).val)) := by
            rw [sub_pow_char]; ring
          rw [hterm]
          refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ p)
          rw [← residue_eq_zero_iff, map_sub, hhB_res, hc_tilde, ctx.hs, sub_self]
      rw [map_mul, map_mul, map_mul,
        show hB (τ_S f) * hB (τ_S (MvPolynomial.X i)) -
            stagePhiS ctx st.W st.V f * stagePhiS ctx st.W st.V (MvPolynomial.X i) =
          (hB (τ_S f) - stagePhiS ctx st.W st.V f) * hB (τ_S (MvPolynomial.X i)) +
          stagePhiS ctx st.W st.V f *
            (hB (τ_S (MvPolynomial.X i)) - stagePhiS ctx st.W st.V (MvPolynomial.X i)) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ hgen)
  let qI : R →+* R ⧸ (maximalIdeal R ^ p) := Ideal.Quotient.mk (maximalIdeal R ^ p)
  have hR_diff : ∀ r : stageRLoc (k := k) st.W st.V,
      hB (τ_R r) - stagePhiR ctx st.W st.V r ∈ maximalIdeal R ^ p := by
    have hq_eq :
        qI.comp (hB.comp τ_R).toRingHom = qI.comp (stagePhiR ctx st.W st.V).toRingHom := by
      refine IsLocalization.ringHom_ext (stageQ (k := k) st.W st.V).primeCompl ?_
      apply RingHom.ext; intro f
      change qI (hB (τ_R (algebraMap _ _ f))) = qI (stagePhiR ctx st.W st.V (algebraMap _ _ f))
      rw [hτ_R_alg, stagePhiR_algebraMap]
      exact Ideal.Quotient.eq.mpr (hS_diff f)
    intro r
    exact Ideal.Quotient.eq.mp (RingHom.congr_fun hq_eq r)
  have hE_diff : ∀ x : st.E, stagePhiE st' (ψ_E x) - stagePhiE st x ∈ maximalIdeal R ^ p :=
    stage_etale_congruence st (B' := B') (stagePhiE st') hR_diff fun x ↦ by
      rw [stagePhiE_residue]; exact hψE_rho x
  have hA_diff : ∀ a : stageA st,
      stagePhiA st' (ψ a) - stagePhiA st a ∈ maximalIdeal R ^ p := by
    have hq_eq :
        qI.comp ((stagePhiA st').comp ψ).toRingHom = qI.comp (stagePhiA st).toRingHom := by
      refine IsLocalization.ringHom_ext (stageM st).primeCompl ?_
      apply RingHom.ext; intro x
      change qI (stagePhiA st' (ψ (algebraMap _ _ x))) = qI (stagePhiA st (algebraMap _ _ x))
      rw [hψ_alg, stagePhiA_algebraMap, stagePhiA_algebraMap]
      exact Ideal.Quotient.eq.mpr (hE_diff x)
    intro a
    exact Ideal.Quotient.eq.mp (RingHom.congr_fun hq_eq a)
  exact ⟨⟨st', ψ, hK_le, hW_le, hψ_rho, hψ_XW, hψ_mem, hA_diff⟩⟩

end ApproximationSteps

section Witnesses

private lemma witness_isAdicComplete_zmod2 :
    IsAdicComplete (maximalIdeal (ZMod 2)) (ZMod 2) := by
  have hmax : maximalIdeal (ZMod 2) = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have hbot : (⊥ : Ideal (ZMod 2)) • (⊤ : Submodule (ZMod 2) (ZMod 2)) = ⊥ := by
    rw [← Ideal.zero_eq_bot, zero_smul]
  have : IsHausdorff (maximalIdeal (ZMod 2)) (ZMod 2) := ⟨fun x hx ↦ by
    have h1 := hx 1
    rwa [hmax, pow_one, hbot, SModEq.bot] at h1⟩
  have : IsPrecomplete (maximalIdeal (ZMod 2)) (ZMod 2) := ⟨fun f hf ↦ by
    refine ⟨f 1, fun n ↦ ?_⟩
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top, SModEq.sub_mem]
      simp
    · have h1 := hf (Nat.succ_le_succ (Nat.zero_le n))
      rw [hmax, pow_one, hbot, SModEq.bot] at h1
      rw [hmax, pow_succ, ← Ideal.zero_eq_bot, mul_zero, Ideal.zero_eq_bot, hbot, SModEq.bot, h1]⟩
  exact IsAdicComplete.mk

private lemma witness_charP_residue_zmod2 :
    CharP (ResidueField (ZMod 2)) 2 :=
  charP_of_injective_ringHom (RingHom.injective (residue (ZMod 2))) 2

-- Non-vacuity witness for `RegularLocalPBasisDecomp`, `exists_etaleApproxStage_zero`,
-- and `exists_etaleApproxStage_step` on `k = R = ZMod 2` (`p = 2, D = 0`).
example :
    ∃ (h2 : Fact (Nat.Prime 2))
      (hC : IsAdicComplete (maximalIdeal (ZMod 2)) (ZMod 2))
      (hR : CharP (ResidueField (ZMod 2)) 2),
      ∃ ctx : @RegularLocalPBasisDecomp (ZMod 2) (ZMod 2) _ _ _ _ hC 2 0 h2 _ hR,
        (∃ (st₀ : EtaleApproxStage ctx) (g : Fin 0 → stageA st₀),
          (∀ j : Fin 0, g j ∈ maximalIdeal (stageA st₀)) ∧
          (∀ j : Fin 0, stagePhiA st₀ (g j) - ctx.u j ∈ maximalIdeal (ZMod 2) ^ 2)) ∧
        (∀ st : EtaleApproxStage ctx, Nonempty (EtaleApproxStep st)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsAdicComplete (maximalIdeal (ZMod 2)) (ZMod 2) := witness_isAdicComplete_zmod2
  have : CharP (ResidueField (ZMod 2)) 2 := witness_charP_residue_zmod2
  have hmax : maximalIdeal (ZMod 2) = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  have hres_bij : Function.Bijective (residue (ZMod 2)) := by
    refine ⟨?_, residue_surjective⟩
    intro x y hxy
    have hsub : x - y ∈ maximalIdeal (ZMod 2) := (residue_eq_zero_iff (x - y)).mp (by simp [hxy])
    rw [hmax, Ideal.mem_bot, sub_eq_zero] at hsub
    exact hsub
  let s0 : ResidueField (ZMod 2) →+* ZMod 2 := (RingEquiv.ofBijective _ hres_bij).symm.toRingHom
  have hs0 : ∀ a : ResidueField (ZMod 2), residue (ZMod 2) (s0 a) = a := fun a ↦
    (RingEquiv.ofBijective _ hres_bij).apply_symm_apply a
  let ctx : RegularLocalPBasisDecomp (ZMod 2) (ZMod 2) 2 0 :=
    { hdim := ringKrullDim_eq_zero_of_isField (Field.toIsField (ZMod 2))
      Λ₀ := ∅
      t := Fin.elim0
      s := s0
      u := Fin.elim0
      hΛ₀_pi_κ := by simp
      hΛ₀_cover := fun c ↦ by
        have hc0 : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc0 with rfl | rfl
        · simp
        · simp
      ht_inj := fun i ↦ Fin.elim0 i
      hdisj := by simp
      hΛ_pi_k := by simp
      hΛ_top_k := by
        refine le_antisymm le_top fun c _ ↦ ?_
        have hc0 : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc0 with rfl | rfl
        · exact (adjoinPow 2 (ZMod 2) _).zero_mem
        · exact (adjoinPow 2 (ZMod 2) _).one_mem
      hs := hs0
      hs_Λ₀ := fun _ h ↦ False.elim h
      hu_span := by
        rw [Set.range_eq_empty, Ideal.span_empty, hmax]
      ht_eq := fun j ↦ Fin.elim0 j }
  exact ⟨inferInstance, inferInstance, inferInstance, ctx,
    exists_etaleApproxStage_zero ctx, exists_etaleApproxStage_step⟩

end Witnesses

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
