/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.End.Projective
public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.Determinant.ConstantRank
public import TauCeti.RingTheory.Norm.Projective
public import TauCeti.RingTheory.Norm.Units

import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.NormTrace.Prod

/-!
# Projective Algebra Norms: Units, Products, Stalk Ranks, Tower Transitivity, and Congruences

For a commutative ring $R$ and an associative unital finite projective $R$-algebra $S$,
`TauCeti.RingTheory.Norm.Projective` defines `Algebra.projectiveNorm R : S →* R` via Goldman's
`LinearMap.projectiveDet`. Extending `TauCeti` and `PaperLib.LinearAlgebra.End.Projective`, this
module establishes unit-group norms (`PaperLib.Algebra.projectiveNormUnits`), binary and finite
indexed product decompositions (`PaperLib.LinearMap.projectiveDet_piMap`,
`PaperLib.Algebra.projectiveNorm_pi_apply`), stalkwise
scalar power formulas and constant-rank scaling (`PaperLib.Algebra.algEquivOfRankAtStalkEqOne`),
the clopen rank-zero idempotent characterization of $\mathrm{Nm}_{S/R}(0)$, unconditional tower
transitivity along $R \to S \to M$ and $R \to S \to C$, ideal congruences and quotient reduction,
and non-free separation on $K \times K \to K$.

## Main definitions

- `PaperLib.Algebra.projectiveNormUnits`, `PaperLib.Algebra.algEquivOfRankAtStalkEqOne`.

## Main results

- `PaperLib.Algebra.projectiveNorm_self`, `PaperLib.Algebra.projectiveNorm_prod_apply`,
  `PaperLib.LinearMap.projectiveDet_piMap`, `PaperLib.LinearMap.projectiveDet_pi`,
  `PaperLib.Algebra.projectiveNorm_pi_apply`, `PaperLib.Algebra.projectiveNormUnits_pi_apply`,
  `PaperLib.Algebra.projectiveNormUnits_eq_normUnits`,
  `PaperLib.Algebra.projectiveNormUnits_eq_of_algEquiv`.
- `PaperLib.Algebra.algebraMap_projectiveNorm_algebraMap`, `PaperLib.Algebra.projectiveNorm_smul`,
  `PaperLib.Algebra.projectiveNorm_algebraMap_of_rankAtStalk_eq`,
  `PaperLib.Algebra.isIdempotentElem_projectiveNorm_zero`,
  `PaperLib.Algebra.projectiveNorm_zero_mem_iff_rankAtStalk_pos`,
  `PaperLib.Algebra.projectiveNorm_zero_eq_zero_iff`,
  `PaperLib.Algebra.projectiveNorm_zero_eq_one_iff`.
- `PaperLib.LinearMap.projectiveDet_restrictScalars_eq_projectiveNorm`,
  `PaperLib.LinearMap.projectiveDet_restrictScalars_of_tower`,
  `PaperLib.Algebra.projectiveNorm_projectiveNorm`,
  `PaperLib.Algebra.projectiveNorm_projectiveNorm_of_tower`,
  `PaperLib.Algebra.projectiveNormUnits_projectiveNormUnits`,
  `PaperLib.Algebra.projectiveNormUnits_projectiveNormUnits_of_tower`.
- `PaperLib.Algebra.projectiveNorm_sub_mem_of_sub_mem_smul_top`,
  `PaperLib.Algebra.projectiveNorm_sub_mem_of_sub_mem_map`,
  `PaperLib.Module.Finite.instQuotientIdealMap`,
  `PaperLib.Module.Projective.instQuotientIdealMap`,
  `PaperLib.Algebra.projectiveNorm_quotient_mk`,
  `PaperLib.Ideal.map_algebraMap_eq_top_iff_of_rankAtStalk_pos`.
- `PaperLib.Algebra.finite_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.projective_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.not_free_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.projectiveNorm_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.rankAtStalk_ker_fst_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.rankAtStalk_ker_snd_of_algebraMap_eq_fst`,
  `PaperLib.Algebra.exists_nonfree_projectiveNorm_separation`.
-/

public section

open Module TensorProduct

namespace PaperLib

namespace Algebra

open _root_.Algebra

/-! ### Unit-group projective norm -/
section UnitsDef
variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- The **unit-group projective norm homomorphism** $\mathrm{Nm}_{S/R}^\times : S^\times \to
R^\times$ for a finite projective $R$-algebra $S$, restricting `Algebra.projectiveNorm R`. -/
noncomputable def projectiveNormUnits : Sˣ →* Rˣ :=
  Units.map (projectiveNorm R)

/-- Explicit definition of `Algebra.projectiveNormUnits` as `Units.map (Algebra.projectiveNorm R)`.
-/
theorem projectiveNormUnits_def :
    projectiveNormUnits R (S := S) = Units.map (projectiveNorm R) := (rfl)

variable {R} in
/-- The underlying element in $R$ of `Algebra.projectiveNormUnits R u` is
`Algebra.projectiveNorm R (u : S)`. -/
@[simp, grind =]
theorem coe_projectiveNormUnits (u : Sˣ) :
    (projectiveNormUnits R u : R) = projectiveNorm R (u : S) := (rfl)
end UnitsDef

/-! ### Identity, binary products, finite indexed products, and unit norms -/
section Self
variable {R : Type*} [CommRing R]

/-- Viewing $R$ as an $R$-algebra via $\mathrm{id}_R$, $\mathrm{Nm}_{R/R} = \mathrm{id}_R$. -/
theorem projectiveNorm_self : projectiveNorm R (S := R) = MonoidHom.id R := by
  ext r; rw [projectiveNorm_eq_norm, norm_self, MonoidHom.id_apply]

/-- Evaluating $\mathrm{Nm}_{R/R}$ at $r \in R$ returns $r$. -/
@[simp, grind =]
theorem projectiveNorm_self_apply (r : R) : projectiveNorm R r = r :=
  DFunLike.congr_fun projectiveNorm_self r

/-- Viewing $R$ as an $R$-algebra via $\mathrm{id}_R$,
$\mathrm{Nm}_{R/R}^\times = \mathrm{id}_{R^\times}$. -/
theorem projectiveNormUnits_self : projectiveNormUnits R (S := R) = MonoidHom.id Rˣ := by
  ext u; simp

/-- Evaluating $\mathrm{Nm}_{R/R}^\times$ at $u \in R^\times$ returns $u$. -/
@[simp, grind =]
theorem projectiveNormUnits_self_apply (u : Rˣ) : projectiveNormUnits R u = u :=
  DFunLike.congr_fun projectiveNormUnits_self u
end Self
section Prod
variable {R S T : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [Ring T] [Algebra R T] [Module.Finite R T] [Module.Projective R T]

/-- On $S \times T$ for finite projective $R$-algebras $S$ and $T$,
$\mathrm{Nm}_{(S \times T)/R}(s, t) = \mathrm{Nm}_{S/R}(s) \cdot \mathrm{Nm}_{T/R}(t)$. -/
@[simp, grind =]
theorem projectiveNorm_prod_apply (s : S) (t : T) :
    projectiveNorm R (s, t) = projectiveNorm R s * projectiveNorm R t := by
  rw [projectiveNorm_apply, TauCeti.Algebra.lmul_prod, LinearMap.projectiveDet_prodMap,
    ← projectiveNorm_apply, ← projectiveNorm_apply]

/-- Projection form of `Algebra.projectiveNorm_prod_apply` on $S \times T$. -/
theorem projectiveNorm_prod (x : S × T) :
    projectiveNorm R x = projectiveNorm R x.1 * projectiveNorm R x.2 :=
  projectiveNorm_prod_apply x.1 x.2

/-- On $S \times T$, `Algebra.projectiveNormUnits` maps `MulEquiv.prodUnits.symm (u, v)` to the
product of the factor unit norms. -/
@[simp, grind =]
theorem projectiveNormUnits_prod_apply (u : Sˣ) (v : Tˣ) :
    projectiveNormUnits R (MulEquiv.prodUnits.symm (u, v)) =
      projectiveNormUnits R u * projectiveNormUnits R v := by
  ext; exact projectiveNorm_prod_apply (u : S) (v : T)

/-- Factor decomposition of `Algebra.projectiveNormUnits` on $(S \times T)^\times$. -/
theorem projectiveNormUnits_prod (w : (S × T)ˣ) :
    projectiveNormUnits R w =
      projectiveNormUnits R (MulEquiv.prodUnits w).1 *
        projectiveNormUnits R (MulEquiv.prodUnits w).2 := by
  simpa using projectiveNormUnits_prod_apply (R := R) (MulEquiv.prodUnits w).1
    (MulEquiv.prodUnits w).2
end Prod
end Algebra

namespace LinearMap
open _root_.LinearMap
section Pi
variable {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]

/-- For a finite family $(M_i)_{i \in \iota}$ of finite projective $R$-modules,
$\det^{\mathrm{proj}}(\mathrm{piMap}\, f) = \prod_{i \in \iota} \det^{\mathrm{proj}}(f_i)$. -/
@[simp, grind =]
theorem projectiveDet_piMap (f : ∀ i, Module.End R (M i)) :
    projectiveDet (piMap f) = ∏ i, projectiveDet (f i) := by
  choose n π σ _ _ h using fun i ↦ Module.Finite.exists_comp_eq_id_of_projective R (M i)
  have hpi : piMap π ∘ₗ piMap σ = LinearMap.id := by ext x i; exact congr($(h i) (x i))
  have hsplit : piMap σ ∘ₗ piMap f ∘ₗ piMap π + (1 - piMap σ ∘ₗ piMap π) =
      piMap (fun i ↦ σ i ∘ₗ f i ∘ₗ π i + (1 - σ i ∘ₗ π i)) := by ext x i; simp
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hpi, hsplit, det_piMap]
  exact Finset.prod_congr rfl fun i _ ↦
    (projectiveDet_eq_det_of_comp_eq_id (π i) (σ i) (h i) (f i)).symm

/-- `LinearMap.pi` formulation of `PaperLib.LinearMap.projectiveDet_piMap`. -/
@[simp]
theorem projectiveDet_pi (f : ∀ i, Module.End R (M i)) :
    projectiveDet (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) = ∏ i, projectiveDet (f i) :=
  projectiveDet_piMap f
end Pi
end LinearMap

namespace Algebra
open _root_.Algebra
section Pi
variable {R ι : Type*} [CommRing R] [Fintype ι] {S : ι → Type*} [∀ i, Ring (S i)]
  [∀ i, Algebra R (S i)] [∀ i, Module.Finite R (S i)] [∀ i, Module.Projective R (S i)]

/-- On a finite product $\prod_{i \in \iota} S_i$ of finite projective $R$-algebras,
$\mathrm{Nm}_{(\prod_i S_i)/R}(x) = \prod_{i \in \iota} \mathrm{Nm}_{S_i/R}(x_i)$. -/
@[simp, grind =]
theorem projectiveNorm_pi_apply (x : ∀ i, S i) :
    projectiveNorm R x = ∏ i, projectiveNorm R (x i) := by
  have hlmul : lmul R (∀ i, S i) x = LinearMap.piMap fun i ↦ lmul R (S i) (x i) := by
    ext y i; simp [lmul]
  simp_rw [projectiveNorm_apply, hlmul, LinearMap.projectiveDet_piMap]

/-- On a finite product $\prod_{i \in \iota} S_i$ of finite projective $R$-algebras,
`Algebra.projectiveNormUnits R` maps `MulEquiv.piUnits.symm u` to $\prod_i \mathrm{Nm}^\times(u_i)$.
-/
@[simp, grind =]
theorem projectiveNormUnits_pi_apply (u : ∀ i, (S i)ˣ) :
    projectiveNormUnits R (MulEquiv.piUnits.symm u) = ∏ i, projectiveNormUnits R (u i) := by
  ext; simp [Units.coe_prod]
end Pi
section FreeAndEquivUnits
variable {R S T : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]

/-- When $S$ is finite free over $R$, `Algebra.projectiveNormUnits R` agrees with
`TauCeti.Algebra.normUnits R`. -/
theorem projectiveNormUnits_eq_normUnits [Module.Free R S] :
    projectiveNormUnits R (S := S) = TauCeti.Algebra.normUnits R := by
  ext u; simp [projectiveNorm_eq_norm]

/-- Pointwise evaluation form of `Algebra.projectiveNormUnits_eq_normUnits`. -/
theorem projectiveNormUnits_eq_normUnits_apply [Module.Free R S] (u : Sˣ) :
    projectiveNormUnits R u = TauCeti.Algebra.normUnits R u :=
  DFunLike.congr_fun projectiveNormUnits_eq_normUnits u

/-- `Algebra.projectiveNormUnits` is invariant under $R$-algebra isomorphisms $e : S \simeq_R T$. -/
theorem projectiveNormUnits_eq_of_algEquiv [Module.Projective R S] [Ring T] [Algebra R T]
    [Module.Finite R T] [Module.Projective R T] (e : S ≃ₐ[R] T) (u : Sˣ) :
    projectiveNormUnits R (Units.map e.toRingHom.toMonoidHom u) = projectiveNormUnits R u := by
  ext; exact projectiveNorm_eq_of_algEquiv e u
end FreeAndEquivUnits

/-! ### Stalkwise scalar action, constant-rank scaling, and rank-zero idempotent -/
section StalkRank
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- **Stalkwise scalar formula for projective norms**: for $\mathfrak{p} \in \mathrm{Spec}(R)$ and
$r \in R$, $\iota_{\mathfrak{p}}(\mathrm{Nm}_{S/R}(\iota_{R, S}(r))) =
\iota_{\mathfrak{p}}(r)^{\mathrm{rk}_{\mathfrak{p}}(S)}$ in $R_{\mathfrak{p}}$. -/
theorem algebraMap_projectiveNorm_algebraMap (p : PrimeSpectrum R) (r : R) :
    algebraMap R (Localization.AtPrime p.asIdeal) (projectiveNorm R (algebraMap R S r)) =
      (algebraMap R (Localization.AtPrime p.asIdeal) r) ^ Module.rankAtStalk (R := R) S p := by
  let A := Localization.AtPrime p.asIdeal
  have : Module.Free A (A ⊗[R] S) := Module.free_of_flat_of_isLocalRing
  have htmul : (1 : A) ⊗ₜ[R] algebraMap R S r =
      algebraMap A (A ⊗[R] S) (algebraMap R A r) := by
    rw [Algebra.algebraMap_eq_smul_one (A := S), ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_one, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← projectiveNorm_baseChange_tmul A, htmul, projectiveNorm_eq_norm, Algebra.norm_algebraMap,
    Module.rankAtStalk_eq_finrank_tensorProduct (M := S) p]

/-- On a finite projective $R$-algebra $S$ of constant stalk rank $d$,
$\mathrm{Nm}_{S/R}(r \cdot x) = r^d \, \mathrm{Nm}_{S/R}(x)$. -/
theorem projectiveNorm_smul {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (r : R) (x : S) :
    projectiveNorm R (r • x) = r ^ d * projectiveNorm R x := by
  rw [projectiveNorm_apply, projectiveNorm_apply, map_smul, LinearMap.projectiveDet_smul hd]

/-- On a finite projective $R$-algebra $S$ of constant stalk rank $d$,
$\mathrm{Nm}_{S/R}(\iota_{R, S}(r)) = r^d$. -/
theorem projectiveNorm_algebraMap_of_rankAtStalk_eq {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (r : R) :
    projectiveNorm R (algebraMap R S r) = r ^ d := by
  rw [Algebra.algebraMap_eq_smul_one, projectiveNorm_smul hd, map_one, mul_one]

/-- On a finite projective $R$-algebra $S$ of constant stalk rank $d$,
$\mathrm{Nm}_{S/R}(-x) = (-1)^d \, \mathrm{Nm}_{S/R}(x)$. -/
theorem projectiveNorm_neg_of_rankAtStalk_eq {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (x : S) :
    projectiveNorm R (-x) = (-1) ^ d * projectiveNorm R x := by
  simpa using projectiveNorm_smul hd (-1 : R) x

/-- On a finite projective $R$-algebra $S$ of constant stalk rank $d$,
$\mathrm{Nm}_{S/R}^\times(\iota_{R, S}(a)) = a^d$ for every $a \in R^\times$. -/
theorem projectiveNormUnits_unitsMap_algebraMap {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (a : Rˣ) :
    projectiveNormUnits R (Units.map (algebraMap R S : R →* S) a) = a ^ d := by
  ext; simp [projectiveNorm_algebraMap_of_rankAtStalk_eq hd]

/-- On a finite projective $R$-algebra $S$ of constant stalk rank $d$, every $d$-th power $a^d$
($a \in R^\times$) lies in the range of $\mathrm{Nm}_{S/R}^\times$. -/
theorem pow_mem_range_projectiveNormUnits {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = d) (a : Rˣ) :
    a ^ d ∈ (projectiveNormUnits R (S := S)).range :=
  ⟨Units.map (algebraMap R S : R →* S) a, projectiveNormUnits_unitsMap_algebraMap hd a⟩

/-- When $S$ has constant stalk rank $1$ across $\mathrm{Spec}(R)$, every $x \in S$ satisfies
$\iota_{R, S}(\mathrm{Nm}_{S/R}(x)) = x$. -/
theorem algebraMap_projectiveNorm_of_rankAtStalk_eq_one
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = 1) (x : S) :
    algebraMap R S (projectiveNorm R x) = x := by
  have hlmul : x * 1 = LinearMap.projectiveDet (lmul R S x) • (1 : S) :=
    congr($(LinearMap.eq_projectiveDet_smul_id h1 (lmul R S x)) (1 : S))
  rw [mul_one, ← projectiveNorm_apply, ← Algebra.algebraMap_eq_smul_one] at hlmul
  exact hlmul.symm

/-- When $S$ is a finite projective $R$-algebra of constant stalk rank $1$, $\iota_{R, S} : R \to S$
is an $R$-algebra isomorphism with explicit inverse `Algebra.projectiveNorm R`. -/
noncomputable def algEquivOfRankAtStalkEqOne
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = 1) : R ≃ₐ[R] S :=
  { Algebra.ofId R S with
    invFun := projectiveNorm R
    left_inv := fun r ↦ by simpa using projectiveNorm_algebraMap_of_rankAtStalk_eq h1 r
    right_inv := algebraMap_projectiveNorm_of_rankAtStalk_eq_one h1 }

/-- Explicit definition of `Algebra.algEquivOfRankAtStalkEqOne`. -/
theorem algEquivOfRankAtStalkEqOne_def
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = 1) :
    algEquivOfRankAtStalkEqOne h1 =
      { Algebra.ofId R S with
        invFun := projectiveNorm R
        left_inv := fun r ↦ by simpa using projectiveNorm_algebraMap_of_rankAtStalk_eq h1 r
        right_inv := algebraMap_projectiveNorm_of_rankAtStalk_eq_one h1 } := (rfl)

/-- `Algebra.algEquivOfRankAtStalkEqOne` acts on $r \in R$ as `algebraMap R S r`. -/
@[simp, grind =]
theorem algEquivOfRankAtStalkEqOne_apply
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = 1) (r : R) :
    algEquivOfRankAtStalkEqOne h1 r = algebraMap R S r := (rfl)

/-- The inverse of `Algebra.algEquivOfRankAtStalkEqOne` is `Algebra.projectiveNorm R`. -/
@[simp, grind =]
theorem algEquivOfRankAtStalkEqOne_symm_apply
    (h1 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) S p = 1) (x : S) :
    (algEquivOfRankAtStalkEqOne h1).symm x = projectiveNorm R x := (rfl)

/-- The element $\mathrm{Nm}_{S/R}(0) \in R$ is idempotent in $R$. -/
theorem isIdempotentElem_projectiveNorm_zero :
    IsIdempotentElem (projectiveNorm R (0 : S)) := by
  rw [IsIdempotentElem, ← map_mul, zero_mul]

/-- For every $\mathfrak{p} \in \mathrm{Spec}(R)$,
$\mathrm{Nm}_{S/R}(0) \in \mathfrak{p} \iff \mathrm{rk}_{\mathfrak{p}}(S) > 0$. -/
theorem projectiveNorm_zero_mem_iff_rankAtStalk_pos (p : PrimeSpectrum R) :
    projectiveNorm R (0 : S) ∈ p.asIdeal ↔ 0 < Module.rankAtStalk (R := R) S p := by
  let A := Localization.AtPrime p.asIdeal
  have hloc : projectiveNorm R (0 : S) ∈ p.asIdeal ↔
      algebraMap R A (projectiveNorm R (0 : S)) ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.asIdeal _).symm
  have h0 : algebraMap R A (projectiveNorm R (0 : S)) =
      (0 : A) ^ Module.rankAtStalk (R := R) S p := by
    simpa using algebraMap_projectiveNorm_algebraMap (S := S) p 0
  rw [hloc, h0]
  rcases Nat.eq_zero_or_pos (Module.rankAtStalk (R := R) S p) with hd | hd
  · have h1not : (1 : A) ∉ IsLocalRing.maximalIdeal A := fun h1 ↦
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    simp [hd, h1not]
  · simp [hd, zero_pow hd.ne']

/-- $\mathrm{Nm}_{S/R}(0) = 0$ if and only if $\mathrm{rk}_{\mathfrak{p}}(S) > 0$ for every
$\mathfrak{p} \in \mathrm{Spec}(R)$. -/
theorem projectiveNorm_zero_eq_zero_iff :
    projectiveNorm R (0 : S) = 0 ↔
      ∀ p : PrimeSpectrum R, 0 < Module.rankAtStalk (R := R) S p := by
  refine ⟨fun h0 p ↦ ?_, fun hpos ↦ ?_⟩
  · rw [← projectiveNorm_zero_mem_iff_rankAtStalk_pos, h0]; exact p.asIdeal.zero_mem
  · refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
      (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P hP ↦ ?_
    let p : PrimeSpectrum R := ⟨P, hP.isPrime⟩
    simpa [p, zero_pow (hpos p).ne'] using algebraMap_projectiveNorm_algebraMap (S := S) p 0

/-- $\mathrm{Nm}_{S/R}(0) = 1$ if and only if $S$ is the zero ring (`Subsingleton S`). -/
@[simp, grind =]
theorem projectiveNorm_zero_eq_one_iff :
    projectiveNorm R (0 : S) = 1 ↔ Subsingleton S := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ by rw [Subsingleton.elim (0 : S) 1, map_one]⟩
  obtain ⟨u, hu⟩ := isUnit_projectiveNorm_iff.mp (h1 ▸ isUnit_one)
  refine subsingleton_of_zero_eq_one ?_
  calc (0 : S) = 0 * ↑u⁻¹ := (zero_mul _).symm
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := u.mul_inv
end StalkRank
end Algebra

/-! ### Tower transitivity of projective determinants and norms -/

namespace LinearMap
open _root_.LinearMap
section TowerTransitivity
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

private theorem projectiveDet_restrictScalars_pi {n : ℕ} (g : Module.End S (Fin n → S)) :
    projectiveDet (g.restrictScalars R) = Algebra.projectiveNorm R g.det := by
  refine Module.eq_of_localization_maximal (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P _ ↦ ?_
  let A := Localization.AtPrime P
  let B := A ⊗[R] S
  have : Module.Free A B := Module.free_of_flat_of_isLocalRing
  let φ : S →+* B := (Algebra.TensorProduct.includeRight : S →ₐ[R] B).toRingHom
  let Mmat : Matrix (Fin n) (Fin n) S := LinearMap.toMatrix' g
  let gB : Module.End B (Fin n → B) := (φ.mapMatrix Mmat).mulVecLin
  let e : A ⊗[R] (Fin n → S) ≃ₗ[A] (Fin n → B) :=
    TensorProduct.piRight R A A (fun _ : Fin n ↦ S)
  have hconj0 : (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) ∘ₗ
      (g.restrictScalars R).baseChange A =
      gB.restrictScalars A ∘ₗ (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) := by
    ext j s i
    let v : Fin n → S := Pi.single j s
    have hgj : g v i = ∑ k, Mmat i k * v k :=
      congr_fun
        (show g v = Mmat.mulVec v from congr($((LinearMap.mulVecLin_toMatrix' g).symm) v)) i
    change (1 : A) ⊗ₜ[R] g v i = ∑ k, ((1 : A) ⊗ₜ[R] Mmat i k) * ((1 : A) ⊗ₜ[R] v k)
    rw [hgj, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hconj : (e : A ⊗[R] (Fin n → S) →ₗ[A] (Fin n → B)) ∘ₗ
      (g.restrictScalars R).baseChange A ∘ₗ (e.symm : (Fin n → B) →ₗ[A] A ⊗[R] (Fin n → S)) =
      gB.restrictScalars A := by
    rw [← LinearMap.comp_assoc, hconj0, LinearMap.comp_assoc]; ext v i; simp
  have hdetB : gB.det = (1 : A) ⊗ₜ[R] g.det := by
    rw [Matrix.det_mulVecLin, ← RingHom.map_det, LinearMap.det_toMatrix']; rfl
  simp only [Algebra.linearMap_apply]
  rw [← projectiveDet_baseChange A, ← projectiveDet_conj _ e, hconj, projectiveDet_eq_det,
    det_restrictScalars, hdetB, ← Algebra.projectiveNorm_eq_norm,
    Algebra.projectiveNorm_baseChange_tmul]

/-- **Tower transitivity of projective determinants**: if $S$ is a commutative finite projective
$R$-algebra and $M$ is a finite projective $S$-module, then
$\det^{\mathrm{proj}}_{M/R}(f|_R) = \mathrm{Nm}_{S/R}(\det^{\mathrm{proj}}_{M/S}(f))$. -/
theorem projectiveDet_restrictScalars_eq_projectiveNorm {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] [Module.Projective S M]
    [Module.Finite R M] [Module.Projective R M] (f : Module.End S M) :
    projectiveDet (f.restrictScalars R) = Algebra.projectiveNorm R (projectiveDet f) := by
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective S M
  have hR : π.restrictScalars R ∘ₗ σ.restrictScalars R = LinearMap.id := by
    rw [← restrictScalars_comp, h, restrictScalars_id]
  have hsplit : (splitEnd π σ h f).restrictScalars R =
      splitEnd (π.restrictScalars R) (σ.restrictScalars R) hR (f.restrictScalars R) := by
    ext x; simp [splitEnd_apply]
  rw [← projectiveDet_splitEnd h f, projectiveDet_eq_det (splitEnd π σ h f),
    ← projectiveDet_restrictScalars_pi, hsplit, projectiveDet_splitEnd]

/-- Minimal-hypothesis tower transitivity of `LinearMap.projectiveDet` via `Module.Finite.trans`
and `Module.Projective.trans`. -/
theorem projectiveDet_restrictScalars_of_tower {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] [Module.Projective S M]
    (f : Module.End S M) :
    let _ : Module.Finite R M := Module.Finite.trans S M
    let _ : Module.Projective R M := Module.Projective.trans R S M
    projectiveDet (f.restrictScalars R) = Algebra.projectiveNorm R (projectiveDet f) := by
  let _ : Module.Finite R M := Module.Finite.trans S M
  let _ : Module.Projective R M := Module.Projective.trans R S M
  exact projectiveDet_restrictScalars_eq_projectiveNorm f
end TowerTransitivity
end LinearMap

namespace Algebra
open _root_.Algebra
section TowerTransitivity
variable {R S C : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S] [Ring C] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
  [Module.Finite S C] [Module.Projective S C]

/-- **Tower transitivity of projective algebra norms**: along $R \to S \to C$ with $S$ commutative
finite projective over $R$ and $C$ finite projective over $S$,
$\mathrm{Nm}_{S/R}(\mathrm{Nm}_{C/S}(c)) = \mathrm{Nm}_{C/R}(c)$. -/
theorem projectiveNorm_projectiveNorm [Module.Finite R C] [Module.Projective R C] (c : C) :
    projectiveNorm R (projectiveNorm S c) = projectiveNorm R c := by
  have hlmul : (lmul S C c).restrictScalars R = lmul R C c := rfl
  rw [projectiveNorm_apply (R := S) c, ← LinearMap.projectiveDet_restrictScalars_eq_projectiveNorm,
    hlmul, ← projectiveNorm_apply]

/-- Minimal-hypothesis tower transitivity of `Algebra.projectiveNorm` via `Module.Finite.trans` and
`Module.Projective.trans`. -/
theorem projectiveNorm_projectiveNorm_of_tower (c : C) :
    let _ : Module.Finite R C := Module.Finite.trans S C
    let _ : Module.Projective R C := Module.Projective.trans R S C
    projectiveNorm R (projectiveNorm S c) = projectiveNorm R c := by
  let _ : Module.Finite R C := Module.Finite.trans S C
  let _ : Module.Projective R C := Module.Projective.trans R S C
  exact projectiveNorm_projectiveNorm c

/-- **Tower transitivity of unit-group projective norms**: along $R \to S \to C$ with $S$
commutative, $\mathrm{Nm}_{S/R}^\times(\mathrm{Nm}_{C/S}^\times(u)) = \mathrm{Nm}_{C/R}^\times(u)$.
-/
theorem projectiveNormUnits_projectiveNormUnits [Module.Finite R C] [Module.Projective R C]
    (u : Cˣ) :
    projectiveNormUnits R (projectiveNormUnits S u) = projectiveNormUnits R u := by
  ext; exact projectiveNorm_projectiveNorm (u : C)

/-- Minimal-hypothesis tower transitivity of `Algebra.projectiveNormUnits` via
`Module.Finite.trans` and `Module.Projective.trans`. -/
theorem projectiveNormUnits_projectiveNormUnits_of_tower (u : Cˣ) :
    let _ : Module.Finite R C := Module.Finite.trans S C
    let _ : Module.Projective R C := Module.Projective.trans R S C
    projectiveNormUnits R (projectiveNormUnits S u) = projectiveNormUnits R u := by
  let _ : Module.Finite R C := Module.Finite.trans S C
  let _ : Module.Projective R C := Module.Projective.trans R S C
  exact projectiveNormUnits_projectiveNormUnits u
end TowerTransitivity

/-! ### Ideal congruences, quotient reduction, and unit-ideal descent -/
section Congruence
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Finite R S]
  [Module.Projective R S]

/-- **Congruence of projective norms modulo $I \cdot S$**: if $a - b \in I \bullet \top$, then
$\mathrm{Nm}_{S/R}(a) - \mathrm{Nm}_{S/R}(b) \in I$ (without commutativity of $S$). -/
theorem projectiveNorm_sub_mem_of_sub_mem_smul_top {I : Ideal R} {a b : S}
    (h : a - b ∈ I • (⊤ : Submodule R S)) :
    projectiveNorm R a - projectiveNorm R b ∈ I := by
  let ψ : S →ₗ[R] (R ⧸ I) ⊗[R] S := TensorProduct.mk R (R ⧸ I) S 1
  have hle : I • (⊤ : Submodule R S) ≤ LinearMap.ker ψ := by
    refine Submodule.smul_le.mpr fun r hr s _ ↦ ?_
    rw [LinearMap.mem_ker]
    change (1 : R ⧸ I) ⊗ₜ[R] (r • s) = 0
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, TensorProduct.zero_tmul]
  have hab : (1 : R ⧸ I) ⊗ₜ[R] a = (1 : R ⧸ I) ⊗ₜ[R] b :=
    sub_eq_zero.mp (by rw [← TensorProduct.tmul_sub]; exact hle h)
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.algebraMap_eq,
    ← projectiveNorm_baseChange_tmul (R ⧸ I), ← projectiveNorm_baseChange_tmul (R ⧸ I), hab]

/-- **Congruence of projective norms modulo the extended ideal $I S$**: if
$a - b \in I.\mathrm{map}(\iota_{R, S})$, then $\mathrm{Nm}_{S/R}(a) - \mathrm{Nm}_{S/R}(b) \in I$
(without commutativity of $S$). -/
theorem projectiveNorm_sub_mem_of_sub_mem_map {I : Ideal R} {a b : S}
    (h : a - b ∈ I.map (algebraMap R S)) :
    projectiveNorm R a - projectiveNorm R b ∈ I := by
  let φ : S →+* (R ⧸ I) ⊗[R] S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] (R ⧸ I) ⊗[R] S).toRingHom
  have hle : I.map (algebraMap R S) ≤ RingHom.ker φ :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change (1 : R ⧸ I) ⊗ₜ[R] algebraMap R S r = 0
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr,
        TensorProduct.zero_tmul]
  have hab : (1 : R ⧸ I) ⊗ₜ[R] a = (1 : R ⧸ I) ⊗ₜ[R] b :=
    sub_eq_zero.mp (show φ a - φ b = 0 by rw [← map_sub]; exact hle h)
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.algebraMap_eq,
    ← projectiveNorm_baseChange_tmul (R ⧸ I), ← projectiveNorm_baseChange_tmul (R ⧸ I), hab]
end Congruence
end Algebra

namespace Module.Finite

/-- For a commutative module-finite $R$-algebra $S$ and $I \subseteq R$, $S / I S$ is finitely
generated over $R / I$. -/
scoped instance instQuotientIdealMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] (I : Ideal R) :
    Module.Finite (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  .equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

end Module.Finite

namespace Module.Projective

/-- For a commutative $R$-projective algebra $S$ and $I \subseteq R$, $S / I S$ is projective over
$R / I$. -/
scoped instance instQuotientIdealMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Projective R S] (I : Ideal R) :
    Module.Projective (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

end Module.Projective

open scoped PaperLib.Module.Finite PaperLib.Module.Projective

namespace Algebra
open _root_.Algebra

/-- **Quotient reduction of projective norms**: for commutative finite projective $S$ over $R$ and
$I \subseteq R$, $\mathrm{Nm}_{(S/IS)/(R/I)}(x \bmod I S) = \mathrm{Nm}_{S/R}(x) \bmod I$. -/
@[simp, grind =]
theorem projectiveNorm_quotient_mk {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Projective R S] (I : Ideal R) (x : S) :
    projectiveNorm (R ⧸ I) (Ideal.Quotient.mk (I.map (algebraMap R S)) x) =
      Ideal.Quotient.mk I (projectiveNorm R x) := by
  rw [← projectiveNorm_eq_of_algEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I),
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, projectiveNorm_baseChange_tmul,
    Ideal.Quotient.algebraMap_eq]
end Algebra

/-- **Unit-ideal descent under everywhere positive stalk rank**: if
$\mathrm{rk}_{\mathfrak{p}}(S) > 0$ for every $\mathfrak{p} \in \mathrm{Spec}(R)$, then
$I S = S \iff I = R$ (without commutativity of $S$). -/
theorem Ideal.map_algebraMap_eq_top_iff_of_rankAtStalk_pos {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Module.Finite R S] [Module.Projective R S]
    (hpos : ∀ p : PrimeSpectrum R, 0 < Module.rankAtStalk (R := R) S p) {I : Ideal R} :
    I.map (algebraMap R S) = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.map_top _⟩
  have hmem := Algebra.projectiveNorm_sub_mem_of_sub_mem_map (I := I) (a := (1 : S)) (b := 0)
    (h ▸ Submodule.mem_top)
  rw [map_one, Algebra.projectiveNorm_zero_eq_zero_iff.mpr hpos, sub_zero] at hmem
  exact Ideal.eq_top_of_isUnit_mem I hmem isUnit_one

/-! ### Non-free projective norm separation on product rings -/

namespace Algebra
open _root_.Algebra
section NonFreeProd
section CommRing
variable {K : Type*} [CommRing K] [Algebra (K × K) K]

private def prodFstProj : (K × K) →ₗ[K × K] K :=
  (Algebra.ofId (K × K) K).toLinearMap

private def prodFstSec (halg : algebraMap (K × K) K = RingHom.fst K K) :
    K →ₗ[K × K] (K × K) where
  toFun q := (q, 0)
  map_add' q₁ q₂ := by ext <;> simp
  map_smul' r q := by ext <;> simp [Algebra.smul_def, halg]

private theorem prodFstProj_comp_sec (halg : algebraMap (K × K) K = RingHom.fst K K) :
    prodFstProj ∘ₗ prodFstSec halg = LinearMap.id := by
  ext q; simp [prodFstProj, prodFstSec, halg]

/-- Endowing $K$ with the $(K \times K)$-algebra structure $\pi_1(a, b) = a$ makes $K$ finitely
generated over $K \times K$. -/
theorem finite_of_algebraMap_eq_fst (halg : algebraMap (K × K) K = RingHom.fst K K) :
    Module.Finite (K × K) K :=
  Module.Finite.of_surjective prodFstProj fun q ↦ ⟨(q, 0), by simp [prodFstProj, halg]⟩

/-- Endowing $K$ with the $(K \times K)$-algebra structure $\pi_1(a, b) = a$ makes $K$ projective
over $K \times K$ via $\sigma_1(q) = (q, 0)$. -/
theorem projective_of_algebraMap_eq_fst (halg : algebraMap (K × K) K = RingHom.fst K K) :
    Module.Projective (K × K) K :=
  Module.Projective.of_split (prodFstSec halg) prodFstProj (prodFstProj_comp_sec halg)

/-- Endowing nontrivial $K$ with $\pi_1(a, b) = a$ yields a non-free $(K \times K)$-module. -/
theorem not_free_of_algebraMap_eq_fst [Nontrivial K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    ¬ Module.Free (K × K) K := by
  intro hfree
  have hann := eq_of_smul_eq_smul (α := K) (m₁ := ((0 : K), (1 : K))) (m₂ := 0) fun q ↦ by
    simp [Algebra.smul_def, halg]
  exact absurd (congrArg Prod.snd hann) one_ne_zero
section WithInstances
variable [Module.Finite (K × K) K] [Module.Projective (K × K) K]

/-- Over $R = K \times K$ with $S = K$ via $\pi_1(a, b) = a$, $\mathrm{Nm}_{S/R}(q) = (q, 1)$. -/
theorem projectiveNorm_of_algebraMap_eq_fst
    (halg : algebraMap (K × K) K = RingHom.fst K K) (q : K) :
    projectiveNorm (K × K) q = (q, 1) := by
  rw [projectiveNorm_apply,
    LinearMap.projectiveDet_eq_det_of_comp_eq_id prodFstProj (prodFstSec halg)
      (prodFstProj_comp_sec halg)]
  have hsplit : prodFstSec halg ∘ₗ lmul (K × K) K q ∘ₗ prodFstProj +
      (1 - prodFstSec halg ∘ₗ prodFstProj) = lmul (K × K) (K × K) (q, 1) := by
    refine LinearMap.ext fun x ↦ ?_; ext <;> simp [prodFstProj, prodFstSec, halg]
  rw [hsplit, ← norm_apply]
  exact DFunLike.congr_fun (norm_self (R := K × K)) (q, 1)

/-- Over $R = K \times K$ with $S = K$ via $\pi_1$, $\mathrm{Nm}_{S/R}(0) = (0, 1)$. -/
theorem projectiveNorm_zero_of_algebraMap_eq_fst
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    projectiveNorm (K × K) (0 : K) = (0, 1) :=
  projectiveNorm_of_algebraMap_eq_fst halg 0

/-- Over $R = K \times K$ with nontrivial $S = K$ via $\pi_1$,
$\mathrm{Nm}_{S/R}(0) = (0, 1) \notin \{0, 1\}$. -/
theorem projectiveNorm_zero_ne_zero_and_ne_one_of_algebraMap_eq_fst [Nontrivial K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    projectiveNorm (K × K) (0 : K) ≠ 0 ∧ projectiveNorm (K × K) (0 : K) ≠ 1 := by
  rw [projectiveNorm_zero_of_algebraMap_eq_fst halg]
  exact ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩

/-- Over $R = K \times K$ with nontrivial $S = K$ via $\pi_1$, $\mathrm{Nm}_{S/R}(2) = (2, 1)$
separates `Algebra.projectiveNorm` from Mathlib's basis-default `Algebra.norm`. -/
theorem projectiveNorm_two_ne_norm_of_algebraMap_eq_fst [Nontrivial K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    projectiveNorm (K × K) (2 : K) ≠ norm (K × K) (2 : K) := by
  have hno : ¬ ∃ s : Finset K, Nonempty (Module.Basis s (K × K) K) := by
    rintro ⟨s, ⟨b⟩⟩; exact not_free_of_algebraMap_eq_fst halg (Module.Free.of_basis b)
  rw [projectiveNorm_of_algebraMap_eq_fst halg, norm_eq_one_of_not_exists_basis _ hno]
  intro h
  have h21 : (1 : K) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using congrArg Prod.fst h
  exact one_ne_zero (add_left_cancel h21)

private theorem rankAtStalk_add_ker_eq_one_of_algebraMap_eq_fst [Nontrivial K]
    (halg : algebraMap (K × K) K = RingHom.fst K K) (p : PrimeSpectrum (K × K)) :
    Module.rankAtStalk (R := K × K) K p +
      Module.rankAtStalk (R := K × K) (LinearMap.ker (prodFstProj (K := K))) p = 1 := by
  let _ : Module.Finite (K × K) (LinearMap.ker (prodFstProj (K := K))) :=
    LinearMap.finite_ker_of_comp_eq_id (prodFstProj_comp_sec halg)
  let _ : Module.Projective (K × K) (LinearMap.ker (prodFstProj (K := K))) :=
    LinearMap.projective_ker_of_comp_eq_id (prodFstProj_comp_sec halg)
  have heq := congr_fun (Module.rankAtStalk_eq_of_equiv
    (LinearMap.splitProdKerEquiv prodFstProj (prodFstSec halg) (prodFstProj_comp_sec halg))) p
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_self] at heq
  exact heq
end WithInstances
end CommRing
section IsDomain
variable {K : Type*} [CommRing K] [IsDomain K] [Algebra (K × K) K]
  [Module.Finite (K × K) K] [Module.Projective (K × K) K]

/-- Over $K \times K$ for an integral domain $K$, the stalk rank of $S = K$ (under $\pi_1$) at
$\ker(\pi_1) = \{0\} \times K$ equals $1$. -/
theorem rankAtStalk_ker_fst_of_algebraMap_eq_fst
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    Module.rankAtStalk (R := K × K) K
      ⟨RingHom.ker (RingHom.fst K K), RingHom.ker_isPrime _⟩ = 1 := by
  set p : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.fst K K), RingHom.ker_isPrime _⟩
  have hpos : 0 < Module.rankAtStalk (R := K × K) K p := by
    rw [← projectiveNorm_zero_mem_iff_rankAtStalk_pos,
      projectiveNorm_zero_of_algebraMap_eq_fst halg]
    simp [p, RingHom.mem_ker]
  have hle : Module.rankAtStalk (R := K × K) K p ≤ 1 := by
    rw [← rankAtStalk_add_ker_eq_one_of_algebraMap_eq_fst halg p]
    exact Nat.le_add_right _ _
  exact Nat.le_antisymm hle hpos

/-- Over $K \times K$ for an integral domain $K$, the stalk rank of $S = K$ (under $\pi_1$) at
$\ker(\pi_2) = K \times \{0\}$ equals $0$. -/
theorem rankAtStalk_ker_snd_of_algebraMap_eq_fst
    (halg : algebraMap (K × K) K = RingHom.fst K K) :
    Module.rankAtStalk (R := K × K) K
      ⟨RingHom.ker (RingHom.snd K K), RingHom.ker_isPrime _⟩ = 0 := by
  let p : PrimeSpectrum (K × K) := ⟨RingHom.ker (RingHom.snd K K), RingHom.ker_isPrime _⟩
  have hnotmem : projectiveNorm (K × K) (0 : K) ∉ p.asIdeal := by
    rw [projectiveNorm_zero_of_algebraMap_eq_fst halg]; simp [p, RingHom.mem_ker]
  exact Nat.eq_zero_of_not_pos
    (mt (projectiveNorm_zero_mem_iff_rankAtStalk_pos (S := K) p).mpr hnotmem)
end IsDomain

/-- Concrete non-free separation witness on $R = \mathbb{Q} \times \mathbb{Q}$ and $S = \mathbb{Q}$
equipped with `(RingHom.fst ℚ ℚ).toAlgebra`: $S$ is finite projective and non-free over $R$ with
stalk ranks $1$ at $\ker(\pi_1)$ and $0$ at $\ker(\pi_2)$, $\mathrm{Nm}_{S/R}(q) = (q, 1)$ for all
$q \in \mathbb{Q}$, $\mathrm{Nm}_{S/R}(0) = (0, 1)$, and
$\mathrm{Nm}_{S/R}(2) \ne \mathrm{Nm}^{\mathrm{free}}_{S/R}(2)$. -/
theorem nonfree_projectiveNorm_rat_fst :
    let _ : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
    let _ : Module.Finite (ℚ × ℚ) ℚ := finite_of_algebraMap_eq_fst rfl
    let _ : Module.Projective (ℚ × ℚ) ℚ := projective_of_algebraMap_eq_fst rfl
    ¬ Module.Free (ℚ × ℚ) ℚ ∧
      (∀ q : ℚ, projectiveNorm (ℚ × ℚ) q = (q, 1)) ∧
      projectiveNorm (ℚ × ℚ) (0 : ℚ) = (0, 1) ∧
      projectiveNorm (ℚ × ℚ) (2 : ℚ) ≠ norm (ℚ × ℚ) (2 : ℚ) ∧
      Module.rankAtStalk (R := ℚ × ℚ) ℚ
        ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩ = 1 ∧
      Module.rankAtStalk (R := ℚ × ℚ) ℚ
        ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩ = 0 := by
  let _ : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
  let _ : Module.Finite (ℚ × ℚ) ℚ := finite_of_algebraMap_eq_fst rfl
  let _ : Module.Projective (ℚ × ℚ) ℚ := projective_of_algebraMap_eq_fst rfl
  exact ⟨not_free_of_algebraMap_eq_fst rfl, projectiveNorm_of_algebraMap_eq_fst rfl,
    projectiveNorm_zero_of_algebraMap_eq_fst rfl,
    projectiveNorm_two_ne_norm_of_algebraMap_eq_fst rfl,
    rankAtStalk_ker_fst_of_algebraMap_eq_fst rfl,
    rankAtStalk_ker_snd_of_algebraMap_eq_fst rfl⟩

/-- **Closed non-free separation witness for projective algebra norms**: instantiated on
$R = \mathbb{Q} \times \mathbb{Q}$ and $S = \mathbb{Q}$ via `(RingHom.fst ℚ ℚ).toAlgebra`, $S$ is
finitely generated and projective—but not free—over $R$, $\mathrm{Nm}_{S/R}(0) \notin \{0, 1\}$ is
a nontrivial idempotent, and $\mathrm{Nm}_{S/R}(2) \ne \mathrm{Nm}^{\mathrm{free}}_{S/R}(2)$. -/
theorem exists_nonfree_projectiveNorm_separation :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : Algebra R S)
      (_ : Module.Finite R S) (_ : Module.Projective R S),
      Nontrivial R ∧ Nontrivial S ∧ ¬ Module.Free R S ∧
        projectiveNorm R (0 : S) ≠ 0 ∧
        projectiveNorm R (0 : S) ≠ 1 ∧
        ∃ x : S, projectiveNorm R x ≠ norm R x := by
  let _ : Algebra (ℚ × ℚ) ℚ := (RingHom.fst ℚ ℚ).toAlgebra
  have halg : algebraMap (ℚ × ℚ) ℚ = RingHom.fst ℚ ℚ := rfl
  let _ : Module.Finite (ℚ × ℚ) ℚ := finite_of_algebraMap_eq_fst halg
  let _ : Module.Projective (ℚ × ℚ) ℚ := projective_of_algebraMap_eq_fst halg
  obtain ⟨h0, h1⟩ := projectiveNorm_zero_ne_zero_and_ne_one_of_algebraMap_eq_fst halg
  exact ⟨ℚ × ℚ, ℚ, inferInstance, inferInstance, ‹_›, ‹_›, ‹_›, inferInstance, inferInstance,
    not_free_of_algebraMap_eq_fst halg, h0, h1, 2,
    projectiveNorm_two_ne_norm_of_algebraMap_eq_fst halg⟩
end NonFreeProd
end Algebra

end PaperLib
