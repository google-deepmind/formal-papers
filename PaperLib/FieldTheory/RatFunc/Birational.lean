/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm

/-!
# Birational Automorphisms and Regular Point Evaluation on Multivariate Rational Function Fields

This module develops general infrastructure for $K$-algebra automorphisms and regular-locus
specialization on the multivariate rational function field
$K(X_s \mid s \in \sigma) = \mathrm{Frac}(K[X_s \mid s \in \sigma])$ over an arbitrary field $K$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Coordinate generators and extensionality**: `RatFunc.mvX` defines the canonical coordinate
   $X_i \in \mathrm{Frac}(K[X_s \mid s \in \sigma])$, together with nonvanishing, injectivity,
   and generator-wise extensionality `RatFunc.mvRatFunc_algHom_ext` and
   `RatFunc.mvRatFunc_algEquiv_ext`.
2. **Coordinate relabeling and mutually inverse rational substitutions**:
   `RatFunc.mvRenameAlgEquiv` lifts index equivalences $\sigma \simeq \tau$ to $K$-algebra
   isomorphisms; `RatFunc.mvRatFuncAlgEquiv` lifts any pair of mutually inverse rational
   substitutions $X_i \mapsto N_i / D_i$ and $X_i \mapsto M_i / E_i$ whose denominators remain
   nonzero under the opposite substitution to a genuine $K$-algebra automorphism
   $\mathrm{Frac}(K[X_s \mid s \in \sigma]) \simeq_K \mathrm{Frac}(K[X_s \mid s \in \sigma])$.
3. **Single-variable fractional-linear automorphisms**: `RatFunc.mvSingleVarAlgEquiv` conjugates
   any $F_i$-automorphism of $F_i(X_i)$ (where $F_i = \mathrm{Frac}(K[X_k \mid k \neq i])$) across
   `RatFunc.mvRatFuncEquivRatFunc` to an automorphism of $\mathrm{Frac}(K[X_s \mid s \in \sigma])$
   fixing all coordinates $X_k$ ($k \neq i$).
4. **Regular-point localization and evaluation**: for any $K$-algebra field $L$ and point
   $p : \sigma \to L$, `RatFunc.nonvanishingSubmonoid K p` is the multiplicative submonoid of
   polynomials $P \in K[X_s \mid s \in \sigma]$ with $P(p) \neq 0$, whose localization
   embeds injectively into $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ via
   `RatFunc.nonvanishingToFractionRing`, admits the evaluation homomorphism
   `RatFunc.evalAtPoint K p : Localization (nonvanishingSubmonoid K p) →ₐ[K] L`, and certifies
   nonvanishing of rational expressions in $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ via
   `RatFunc.nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero`.
5. **Witnesses over $\mathbb{Q}$**: explicit cluster-exchange involution on
   $\mathbb{Q}(X_0, X_1)$ together with a non-invertible squaring endomorphism counterexample.

## Main definitions

- `RatFunc.mvX`: canonical coordinate generator $X_i \in \mathrm{Frac}(K[X_s \mid s \in \sigma])$.
- `RatFunc.mvRenameAlgEquiv`: coordinate relabeling $K$-algebra isomorphism induced by
  $\sigma \simeq \tau$.
- `RatFunc.mvSingleVarAlgEquiv`: single-variable $K$-algebra automorphism obtained by conjugating
  an $F_i$-automorphism of $F_i(X_i)$ across `RatFunc.mvRatFuncEquivRatFunc`.
- `RatFunc.mvEvalHom`, `RatFunc.mvRatFuncRingEquiv`, `RatFunc.mvRatFuncAlgEquiv`: polynomial
  evaluation into $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ and lifting of mutually inverse
  rational substitutions to ring and $K$-algebra automorphisms.
- `RatFunc.nonvanishingSubmonoid`, `RatFunc.nonvanishingToFractionRing`, `RatFunc.evalAtPoint`:
  regular-point multiplicative submonoid, its embedding into the fraction field, and the
  evaluation homomorphism at a point $p : \sigma \to L$.
- `RatFunc.birationalExchangeEquivRat`: concrete cluster-exchange involution on
  $\mathbb{Q}(X_0, X_1)$.

## Main results

- `RatFunc.mvX_ne_zero`, `RatFunc.mvX_injective`, `RatFunc.mvRatFunc_algHom_ext`,
  `RatFunc.mvRatFunc_algEquiv_ext`: nonvanishing, injectivity, and generator-wise extensionality
  for multivariate rational function fields.
- `RatFunc.mvRenameAlgEquiv_apply_X`, `RatFunc.mvSingleVarAlgEquiv_apply_self`,
  `RatFunc.mvSingleVarAlgEquiv_apply_ne`: coordinate action formulas for relabeling and
  single-variable automorphisms.
- `RatFunc.mvEvalHom_injective_of_inv`, `RatFunc.mvRatFuncAlgEquiv_apply_X`,
  `RatFunc.mvRatFuncAlgEquiv_symm_apply_X`: injectivity of left-invertible rational substitutions
  and forward/inverse coordinate evaluations.
- `RatFunc.nonvanishingToFractionRing_injective`, `RatFunc.isUnit_of_evalAtPoint_ne_zero`,
  `RatFunc.nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero`: injectivity of the
  regular-locus embedding and specialization criteria for units and nonvanishing.
- `RatFunc.birationalExchangeEquiv_involutive_rat`, `RatFunc.not_exists_algEquiv_sq_eq_X_rat`:
  positive involution witness and negative non-invertibility sharpness witness over $\mathbb{Q}$.

## References

- I. R. Shafarevich, *Basic Algebraic Geometry 1*, Springer, Berlin, 1994,
  `doi:10.1007/978-3-642-57908-0`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York–Heidelberg, 1977, ISBN 0-387-90244-9, `doi:10.1007/978-1-4757-3849-0`.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, Cambridge, 1987,
  ISBN 978-1-139-17176-2, `doi:10.1017/cbo9781139171762`.
* Nobutaka Nakazono, *A higher-order generalization of an $A_4^{(1)}$-surface type
  $q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times
  A_1^{(1)}\right)$ symmetry*, arXiv:2312.16431 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors

namespace RatFunc

section Coordinates

variable (K : Type*) [Field K] {σ : Type*}

/-- Canonical coordinate generator $X_i$ in the multivariate rational function field
$\mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
@[expose] noncomputable def mvX (i : σ) : FractionRing (MvPolynomial σ K) :=
  algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i)

/-- Definitional unfolding of `RatFunc.mvX`. -/
theorem mvX_def (i : σ) :
    mvX K i = algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i) :=
  rfl

variable {K}

/-- Every coordinate generator $X_i$ in $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ is nonzero. -/
@[simp]
theorem mvX_ne_zero (i : σ) : mvX K i ≠ 0 := by
  rw [mvX_def, Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial σ K) _)]
  exact MvPolynomial.X_ne_zero i

/-- Distinct coordinate indices give distinct generators in
$\mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
theorem mvX_injective : Function.Injective (mvX K : σ → FractionRing (MvPolynomial σ K)) := by
  intro i j hij
  rw [mvX_def, mvX_def] at hij
  exact MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial σ K) _ hij)

/-- Two $K$-algebra homomorphisms out of $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ coincide
whenever they agree on every coordinate generator $X_i$. -/
theorem mvRatFunc_algHom_ext {L : Type*} [Semiring L] [Algebra K L]
    {φ ψ : FractionRing (MvPolynomial σ K) →ₐ[K] L}
    (h : ∀ i, φ (mvX K i) = ψ (mvX K i)) : φ = ψ :=
  IsLocalization.algHom_ext (MvPolynomial σ K)⁰ (MvPolynomial.algHom_ext h)

/-- Two $K$-algebra automorphisms of $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ coincide
whenever they agree on every coordinate generator $X_i$. -/
theorem mvRatFunc_algEquiv_ext
    {φ ψ : FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial σ K)}
    (h : ∀ i, φ (mvX K i) = ψ (mvX K i)) : φ = ψ :=
  AlgEquiv.coe_toAlgHom_injective (mvRatFunc_algHom_ext h)

end Coordinates

section RenameAndSingleVar

variable (K : Type*) [Field K]

private noncomputable def mvRenamePolyAlgHom {σ τ : Type*} (e : σ ≃ τ) :
    MvPolynomial σ K →ₐ[K] FractionRing (MvPolynomial τ K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial τ K) (FractionRing (MvPolynomial τ K))).comp
    (MvPolynomial.renameEquiv K e).toAlgHom

private theorem mvRenamePoly_injective {σ τ : Type*} (e : σ ≃ τ) :
    Function.Injective (mvRenamePolyAlgHom K e) :=
  (IsFractionRing.injective (MvPolynomial τ K) _).comp (MvPolynomial.renameEquiv K e).injective

private noncomputable def mvRenameAlgHom {σ τ : Type*} (e : σ ≃ τ) :
    FractionRing (MvPolynomial σ K) →ₐ[K] FractionRing (MvPolynomial τ K) :=
  IsFractionRing.liftAlgHom (mvRenamePoly_injective K e)

private theorem mvRenameAlgHom_apply_X {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    mvRenameAlgHom K e (mvX K i) = mvX K (e i) := by
  rw [mvRenameAlgHom, mvX_def, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  simp [mvRenamePolyAlgHom, mvX_def]

/-- Coordinate relabeling equivalence $\sigma \simeq \tau$ lifted to a $K$-algebra isomorphism
$\mathrm{Frac}(K[X_s \mid s \in \sigma]) \simeq_K \mathrm{Frac}(K[X_t \mid t \in \tau])$. -/
noncomputable def mvRenameAlgEquiv {σ τ : Type*} (e : σ ≃ τ) :
    FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial τ K) :=
  AlgEquiv.ofAlgHom (mvRenameAlgHom K e) (mvRenameAlgHom K e.symm)
    (mvRatFunc_algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, mvRenameAlgHom_apply_X,
        mvRenameAlgHom_apply_X, e.apply_symm_apply])
    (mvRatFunc_algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, mvRenameAlgHom_apply_X,
        mvRenameAlgHom_apply_X, e.symm_apply_apply])

/-- Evaluation of `RatFunc.mvRenameAlgEquiv` at a coordinate generator $X_i$. -/
@[simp, grind =]
theorem mvRenameAlgEquiv_apply_X {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    mvRenameAlgEquiv K e (mvX K i) = mvX K (e i) :=
  mvRenameAlgHom_apply_X K e i

/-- Conjugating a $F_i$-algebra automorphism of $F_i(X_i)$ (where
$F_i = \mathrm{Frac}(K[X_k \mid k \neq i])$) across `RatFunc.mvRatFuncEquivRatFunc` yields a
$K$-algebra automorphism of $\mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
noncomputable def mvSingleVarAlgEquiv {σ : Type*} (i : σ)
    (τ : RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) ≃ₐ[FractionRing
      (MvPolynomial {k : σ // k ≠ i} K)]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) :
    FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial σ K) :=
  (mvRatFuncEquivRatFunc K i).trans ((τ.restrictScalars K).trans (mvRatFuncEquivRatFunc K i).symm)

/-- Action of `RatFunc.mvSingleVarAlgEquiv` on the distinguished coordinate $X_i$. -/
@[simp, grind =]
theorem mvSingleVarAlgEquiv_apply_self {σ : Type*} (i : σ)
    (τ : RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K)) ≃ₐ[FractionRing
      (MvPolynomial {k : σ // k ≠ i} K)]
      RatFunc (FractionRing (MvPolynomial {k : σ // k ≠ i} K))) :
    mvSingleVarAlgEquiv K i τ (mvX K i) =
      (mvRatFuncEquivRatFunc K i).symm (τ RatFunc.X) := by
  simp [mvSingleVarAlgEquiv, mvX_def]

/-- `RatFunc.mvSingleVarAlgEquiv` fixes every coordinate $X_k$ with $k \neq i$. -/
@[simp, grind =]
theorem mvSingleVarAlgEquiv_apply_ne {σ : Type*} (i k : σ) (hk : k ≠ i)
    (τ : RatFunc (FractionRing (MvPolynomial {s : σ // s ≠ i} K)) ≃ₐ[FractionRing
      (MvPolynomial {s : σ // s ≠ i} K)]
      RatFunc (FractionRing (MvPolynomial {s : σ // s ≠ i} K))) :
    mvSingleVarAlgEquiv K i τ (mvX K k) = mvX K k := by
  rw [mvSingleVarAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.restrictScalars_apply, mvX_def, mvRatFuncEquivRatFunc_algebraMap_X_ne K i hk,
    ← RatFunc.algebraMap_eq_C, τ.commutes, RatFunc.algebraMap_eq_C,
    mvRatFuncEquivRatFunc_symm_C_algebraMap_X K i ⟨k, hk⟩]

end RenameAndSingleVar

section LocalizationHelpers

private theorem lift_mk'_eq_div {R F : Type*} [CommRing R] [Field F] {T : Submonoid R}
    {f : R →+* F} (hf : ∀ t : T, IsUnit (f t.val)) (a : R) (b : T) :
    IsLocalization.lift hf (IsLocalization.mk' (Localization T) a b) = f a / f b.val :=
  eq_div_of_mul_eq (hf b).ne_zero <| by
    rw [← IsLocalization.lift_eq (S := Localization T) hf b.val, ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.lift_eq]

private theorem lift_algebraMap_fractionRing_injective {R : Type*} [CommRing R] [IsDomain R]
    {T : Submonoid R} (hf : ∀ t : T, IsUnit (algebraMap R (FractionRing R) t.val)) :
    Function.Injective (IsLocalization.lift (S := Localization T) hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨P, Q⟩, rfl⟩ := IsLocalization.mk'_surjective T x
  rw [IsLocalization.lift_mk'] at hx
  simp only [mul_eq_zero, Units.ne_zero, or_false] at hx
  rw [map_eq_zero_iff _ (IsFractionRing.injective R _)] at hx
  simp [hx]

end LocalizationHelpers

section BirationalLift

variable {K : Type*} [Field K] {σ : Type*}

/-- Canonical evaluation `RingHom` of $K[X_s \mid s \in \sigma]$ into
$\mathrm{Frac}(K[X_s \mid s \in \sigma])$ sending $X_i \mapsto \mathrm{vals}(i)$, constructed
without depending on an ambient `Algebra K` typeclass instance on the fraction field. -/
noncomputable def mvEvalHom (vals : σ → FractionRing (MvPolynomial σ K)) :
    MvPolynomial σ K →+* FractionRing (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp MvPolynomial.C) vals

/-- Evaluation of `RatFunc.mvEvalHom` at a scalar constant $c \in K$. -/
@[simp, grind =]
theorem mvEvalHom_C (vals : σ → FractionRing (MvPolynomial σ K)) (c : K) :
    mvEvalHom vals (MvPolynomial.C c) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.C c) :=
  MvPolynomial.eval₂Hom_C _ _ c

/-- Evaluation of `RatFunc.mvEvalHom` at a polynomial variable $X_i$. -/
@[simp, grind =]
theorem mvEvalHom_X (vals : σ → FractionRing (MvPolynomial σ K)) (i : σ) :
    mvEvalHom vals (MvPolynomial.X i) = vals i :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- Agreement between `RatFunc.mvEvalHom` and `MvPolynomial.aeval`. -/
theorem mvEvalHom_eq_aeval (vals : σ → FractionRing (MvPolynomial σ K))
    (P : MvPolynomial σ K) :
    mvEvalHom vals P = MvPolynomial.aeval vals P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [mvEvalHom_C, MvPolynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply K (MvPolynomial σ K) _ c).symm
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, mvEvalHom_X, MvPolynomial.aeval_X]

/-- Injectivity criterion for `RatFunc.mvEvalHom`: if a rational substitution admits a formal
left-inverse rational substitution with nonvanishing denominators, then the polynomial evaluation
homomorphism is injective. -/
theorem mvEvalHom_injective_of_inv
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i) :
    Function.Injective (mvEvalHom vals) := by
  let R := MvPolynomial σ K
  let F := FractionRing R
  -- Step 1: Localize R at the submonoid T generated by the denominators `den i`.
  let T : Submonoid R := Submonoid.closure (Set.range den)
  have hψ_unit : ∀ t : T, IsUnit (mvEvalHom invVals t.val) := by
    rintro ⟨t, ht⟩
    rw [isUnit_iff_ne_zero]
    induction ht using Submonoid.closure_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact hden i
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_ne_zero hx hy
  have hT_nzd : T ≤ R⁰ := fun t ht ↦ by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hzero : mvEvalHom invVals t = 0 := by rw [h0, map_zero]
    exact (hψ_unit ⟨t, ht⟩).ne_zero hzero
  have hι_unit : ∀ t : T, IsUnit ((algebraMap R F : R →+* F) t.val) := fun t ↦
    IsFractionRing.isUnit_map_of_injective (IsFractionRing.injective R F)
      ⟨t.val, hT_nzd t.property⟩
  -- Step 2: Lift the inclusion `R → F` and the left-inverse evaluation to `T⁻¹R`.
  let ψLoc : Localization T →+* F := IsLocalization.lift hψ_unit
  let ιT : Localization T →+* F := IsLocalization.lift hι_unit
  have hιT_inj : Function.Injective ιT := lift_algebraMap_fractionRing_injective hι_unit
  let u : σ → Localization T := fun i ↦
    Localization.mk (num i) ⟨den i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  have hιT_u : ∀ i, ιT (u i) = vals i := fun i ↦ by
    rw [hvals i]
    simpa [ιT, u, Localization.mk_eq_mk'] using lift_mk'_eq_div hι_unit (num i)
      ⟨den i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  have hψ_u : ∀ i, ψLoc (u i) = mvX K i := fun i ↦ by
    rw [← hleft i]
    simpa [ψLoc, u, Localization.mk_eq_mk'] using lift_mk'_eq_div hψ_unit (num i)
      ⟨den i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  -- Step 3: Factor both `mvEvalHom vals` and `algebraMap R F` through evaluation at `u` in `T⁻¹R`.
  let evalLoc : R →+* Localization T :=
    MvPolynomial.eval₂Hom ((algebraMap R (Localization T)).comp MvPolynomial.C) u
  have hιT_comp : ιT.comp evalLoc = mvEvalHom vals := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · dsimp only [ιT, evalLoc]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, IsLocalization.lift_eq,
        mvEvalHom_C]
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hιT_u i, mvEvalHom_X]
  have hψ_comp : ψLoc.comp evalLoc = algebraMap R F := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · dsimp only [ψLoc, evalLoc]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, IsLocalization.lift_eq,
        mvEvalHom_C]
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hψ_u i, mvX_def]
  -- Step 4: Deduce injectivity of `mvEvalHom vals` from injectivity of `ιT` and `algebraMap R F`.
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : ιT (evalLoc P) = 0 := by
    rw [← RingHom.comp_apply, hιT_comp, hP]
  have h2 : evalLoc P = 0 := hιT_inj (by rw [h1, map_zero])
  have h3 : algebraMap R F P = 0 := by
    have h0 := congrArg ψLoc h2
    rwa [map_zero, ← RingHom.comp_apply, hψ_comp] at h0
  exact IsFractionRing.injective R F (by rw [h3, map_zero])

private theorem lift_mvEvalHom_comp_eq_id
    {vals invVals : σ → FractionRing (MvPolynomial σ K)}
    {num den : σ → MvPolynomial σ K}
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hfwd : Function.Injective (mvEvalHom vals))
    (hbwd : Function.Injective (mvEvalHom invVals)) :
    (IsFractionRing.lift hbwd).comp (IsFractionRing.lift hfwd) =
      RingHom.id (FractionRing (MvPolynomial σ K)) := by
  refine IsLocalization.ringHom_ext (MvPolynomial σ K)⁰
    (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_))
  · simp [IsFractionRing.lift_algebraMap]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsFractionRing.lift_algebraMap, mvEvalHom_X, hvals i, map_div₀,
      IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    exact hleft i

/-- Lift a pair of mutually inverse rational substitutions $X_i \mapsto N_i / D_i$ and
$X_i \mapsto M_i / E_i$ on $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ (with nonzero denominators
under the opposite substitution) to a ring automorphism
$\mathrm{Frac}(K[X_s \mid s \in \sigma]) \simeq+* \mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
noncomputable def mvRatFuncRingEquiv
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i) :
    FractionRing (MvPolynomial σ K) ≃+* FractionRing (MvPolynomial σ K) :=
  let F := FractionRing (MvPolynomial σ K)
  let hfwd := mvEvalHom_injective_of_inv vals invVals num den hvals hden hleft
  let hbwd := mvEvalHom_injective_of_inv invVals vals invNum invDen hinvVals hinvDen hright
  let fwd : F →+* F := IsFractionRing.lift hfwd
  let bwd : F →+* F := IsFractionRing.lift hbwd
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ DFunLike.congr_fun (lift_mvEvalHom_comp_eq_id hvals hleft hfwd hbwd) x
    right_inv := fun x ↦ DFunLike.congr_fun (lift_mvEvalHom_comp_eq_id hinvVals hright hbwd hfwd) x
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- Evaluation of `RatFunc.mvRatFuncRingEquiv` at a coordinate generator $X_i$. -/
@[simp, grind =]
theorem mvRatFuncRingEquiv_apply_X
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i)
    (i : σ) :
    mvRatFuncRingEquiv vals invVals num den invNum invDen hvals hinvVals hden hinvDen hleft hright
      (mvX K i) = vals i := by
  change IsFractionRing.lift
    (mvEvalHom_injective_of_inv vals invVals num den hvals hden hleft)
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i)) =
    vals i
  rw [IsFractionRing.lift_algebraMap, mvEvalHom_X]

/-- Evaluation of the inverse of `RatFunc.mvRatFuncRingEquiv` at a coordinate generator $X_i$. -/
@[simp, grind =]
theorem mvRatFuncRingEquiv_symm_apply_X
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i)
    (i : σ) :
    (mvRatFuncRingEquiv vals invVals num den invNum invDen
      hvals hinvVals hden hinvDen hleft hright).symm (mvX K i) = invVals i := by
  change IsFractionRing.lift
    (mvEvalHom_injective_of_inv invVals vals invNum invDen hinvVals hinvDen hright)
    (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.X i)) =
    invVals i
  rw [IsFractionRing.lift_algebraMap, mvEvalHom_X]

/-- Lift a pair of mutually inverse rational substitutions $X_i \mapsto N_i / D_i$ and
$X_i \mapsto M_i / E_i$ on $\mathrm{Frac}(K[X_s \mid s \in \sigma])$ (with nonzero denominators
under the opposite substitution) to a $K$-algebra automorphism
$\mathrm{Frac}(K[X_s \mid s \in \sigma]) \simeq_K \mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
noncomputable def mvRatFuncAlgEquiv
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i) :
    FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial σ K) :=
  let e := mvRatFuncRingEquiv vals invVals num den invNum invDen
    hvals hinvVals hden hinvDen hleft hright
  { e with
    map_smul' := fun c x ↦ by
      change e (c • x) = c • e x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      rw [IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)),
        MvPolynomial.algebraMap_eq]
      change IsFractionRing.lift
        (mvEvalHom_injective_of_inv vals invVals num den hvals hden hleft)
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (MvPolynomial.C c)) = _
      rw [IsFractionRing.lift_algebraMap, mvEvalHom_C] }

/-- Evaluation of `RatFunc.mvRatFuncAlgEquiv` at a coordinate generator $X_i$. -/
@[simp, grind =]
theorem mvRatFuncAlgEquiv_apply_X
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i)
    (i : σ) :
    mvRatFuncAlgEquiv vals invVals num den invNum invDen hvals hinvVals hden hinvDen hleft hright
      (mvX K i) = vals i :=
  mvRatFuncRingEquiv_apply_X vals invVals num den invNum invDen
    hvals hinvVals hden hinvDen hleft hright i

/-- Evaluation of the inverse of `RatFunc.mvRatFuncAlgEquiv` at a coordinate generator $X_i$. -/
@[simp, grind =]
theorem mvRatFuncAlgEquiv_symm_apply_X
    (vals invVals : σ → FractionRing (MvPolynomial σ K))
    (num den invNum invDen : σ → MvPolynomial σ K)
    (hvals : ∀ i, vals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (num i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (den i))
    (hinvVals : ∀ i, invVals i =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invNum i) /
        algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) (invDen i))
    (hden : ∀ i, mvEvalHom invVals (den i) ≠ 0)
    (hinvDen : ∀ i, mvEvalHom vals (invDen i) ≠ 0)
    (hleft : ∀ i, mvEvalHom invVals (num i) / mvEvalHom invVals (den i) = mvX K i)
    (hright : ∀ i, mvEvalHom vals (invNum i) / mvEvalHom vals (invDen i) = mvX K i)
    (i : σ) :
    (mvRatFuncAlgEquiv vals invVals num den invNum invDen
      hvals hinvVals hden hinvDen hleft hright).symm (mvX K i) = invVals i :=
  mvRatFuncRingEquiv_symm_apply_X vals invVals num den invNum invDen
    hvals hinvVals hden hinvDen hleft hright i

end BirationalLift

section RegularPointEval

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] {σ : Type*}

/-- The multiplicative submonoid of $K[X_s \mid s \in \sigma]$ consisting of polynomials that do not
vanish at a given point $p : \sigma \to L$. -/
def nonvanishingSubmonoid (p : σ → L) : Submonoid (MvPolynomial σ K) where
  carrier := {P : MvPolynomial σ K | MvPolynomial.eval₂ (algebraMap K L) p P ≠ 0}
  one_mem' := by simp
  mul_mem' {P Q} hP hQ := by
    change MvPolynomial.eval₂ (algebraMap K L) p (P * Q) ≠ 0
    rw [MvPolynomial.eval₂_mul]
    exact mul_ne_zero hP hQ

/-- Membership characterization for `RatFunc.nonvanishingSubmonoid`. -/
@[simp, grind =]
theorem mem_nonvanishingSubmonoid_iff (p : σ → L) (P : MvPolynomial σ K) :
    P ∈ nonvanishingSubmonoid K p ↔ MvPolynomial.eval₂ (algebraMap K L) p P ≠ 0 :=
  Iff.rfl

/-- Every polynomial nonvanishing at $p$ is a nonzero divisor in $K[X_s \mid s \in \sigma]$. -/
theorem nonvanishingSubmonoid_le_nonZeroDivisors (p : σ → L) :
    nonvanishingSubmonoid K p ≤ (MvPolynomial σ K)⁰ := by
  intro P hP
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  rw [mem_nonvanishingSubmonoid_iff, h0, MvPolynomial.eval₂_zero] at hP
  exact hP rfl

/-- Canonical $K$-algebra embedding of the regular-point localization
$\mathrm{Localization}(S_p)$ into $\mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
noncomputable def nonvanishingToFractionRing (p : σ → L) :
    Localization (nonvanishingSubmonoid K p) →ₐ[K] FractionRing (MvPolynomial σ K) :=
  IsLocalization.liftAlgHom
    (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
    fun P : nonvanishingSubmonoid K p ↦ by
      simpa using IsFractionRing.isUnit_map_of_injective
        (IsFractionRing.injective (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
        ⟨P.val, nonvanishingSubmonoid_le_nonZeroDivisors K p P.property⟩

/-- `RatFunc.nonvanishingToFractionRing` is injective. -/
theorem nonvanishingToFractionRing_injective (p : σ → L) :
    Function.Injective (nonvanishingToFractionRing K p) :=
  lift_algebraMap_fractionRing_injective _

/-- Evaluation of `RatFunc.nonvanishingToFractionRing` on polynomial elements. -/
@[simp, grind =]
theorem nonvanishingToFractionRing_algebraMap (p : σ → L) (P : MvPolynomial σ K) :
    nonvanishingToFractionRing K p
        (algebraMap (MvPolynomial σ K) (Localization (nonvanishingSubmonoid K p)) P) =
      algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) P := by
  change (IsLocalization.lift _)
    (algebraMap (MvPolynomial σ K) (Localization (nonvanishingSubmonoid K p)) P) = _
  rw [IsLocalization.lift_eq]
  rfl

/-- Evaluation homomorphism $\mathrm{Localization}(S_p) \to_K L$ at a point $p : \sigma \to L$. -/
noncomputable def evalAtPoint (p : σ → L) :
    Localization (nonvanishingSubmonoid K p) →ₐ[K] L :=
  IsLocalization.liftAlgHom (R := MvPolynomial σ K) (A := K)
    (M := nonvanishingSubmonoid K p) (f := MvPolynomial.aeval p)
    fun P ↦ isUnit_iff_ne_zero.mpr P.property

/-- Evaluation of `RatFunc.evalAtPoint` on polynomial elements. -/
@[simp, grind =]
theorem evalAtPoint_algebraMap (p : σ → L) (P : MvPolynomial σ K) :
    evalAtPoint K p
        (algebraMap (MvPolynomial σ K) (Localization (nonvanishingSubmonoid K p)) P) =
      MvPolynomial.eval₂ (algebraMap K L) p P := by
  change (IsLocalization.lift _)
    (algebraMap (MvPolynomial σ K) (Localization (nonvanishingSubmonoid K p)) P) = _
  rw [IsLocalization.lift_eq]
  rfl

/-- Any element of $\mathrm{Localization}(S_p)$ whose evaluation at $p$ is nonzero is a unit in
$\mathrm{Localization}(S_p)$. -/
theorem isUnit_of_evalAtPoint_ne_zero (p : σ → L)
    {x : Localization (nonvanishingSubmonoid K p)} (hx : evalAtPoint K p x ≠ 0) :
    IsUnit x := by
  obtain ⟨⟨P, Q⟩, rfl⟩ := IsLocalization.mk'_surjective (nonvanishingSubmonoid K p) x
  have hmk : evalAtPoint K p (IsLocalization.mk' (Localization (nonvanishingSubmonoid K p)) P Q) =
      MvPolynomial.eval₂ (algebraMap K L) p P / MvPolynomial.eval₂ (algebraMap K L) p Q.val :=
    lift_mk'_eq_div (f := (MvPolynomial.aeval p : MvPolynomial σ K →ₐ[K] L).toRingHom)
      (fun R ↦ isUnit_iff_ne_zero.mpr R.property) P Q
  rw [hmk, div_ne_zero_iff] at hx
  have hP_mem : P ∈ nonvanishingSubmonoid K p := hx.1
  refine ⟨⟨IsLocalization.mk' (Localization (nonvanishingSubmonoid K p)) P Q,
    IsLocalization.mk' (Localization (nonvanishingSubmonoid K p)) Q.val ⟨P, hP_mem⟩, ?_, ?_⟩, rfl⟩
  · rw [← IsLocalization.mk'_mul, mul_comm P Q.val]
    exact IsLocalization.mk'_self (Localization (nonvanishingSubmonoid K p))
      (Q * ⟨P, hP_mem⟩).property
  · rw [← IsLocalization.mk'_mul, mul_comm Q.val P]
    exact IsLocalization.mk'_self (Localization (nonvanishingSubmonoid K p))
      (⟨P, hP_mem⟩ * Q).property

/-- An element of $\mathrm{Localization}(S_p)$ with nonzero evaluation at $p$ maps to a nonzero
element of $\mathrm{Frac}(K[X_s \mid s \in \sigma])$. -/
theorem nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero (p : σ → L)
    {x : Localization (nonvanishingSubmonoid K p)} (hx : evalAtPoint K p x ≠ 0) :
    nonvanishingToFractionRing K p x ≠ 0 := by
  intro h0
  apply hx
  have hx0 : x = 0 := (nonvanishingToFractionRing_injective K p) (by rw [h0, map_zero])
  rw [hx0, map_zero]

end RegularPointEval

section Witnesses

private theorem one_add_mvX0_ne_zero_rat :
    (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) + mvX ℚ 0 ≠ 0 := by
  let p : Fin 2 → ℚ := fun _ ↦ 1
  let y : Localization (nonvanishingSubmonoid ℚ p) :=
    1 + algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)
  have hy : evalAtPoint ℚ p y ≠ 0 := by
    simp [y, p]
  simpa [y, mvX_def] using nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero ℚ p hy

private noncomputable def birationalNum_rat : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![MvPolynomial.X 0, 1 + MvPolynomial.X 0]

private noncomputable def birationalDen_rat : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![1, MvPolynomial.X 1]

private noncomputable def birationalVals_rat : Fin 2 → FractionRing (MvPolynomial (Fin 2) ℚ) :=
  fun i ↦ algebraMap (MvPolynomial (Fin 2) ℚ) _ (birationalNum_rat i) /
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (birationalDen_rat i)

private theorem birationalVals_eq_rat (i : Fin 2) :
    birationalVals_rat i =
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (birationalNum_rat i) /
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (birationalDen_rat i) :=
  rfl

private theorem birationalDen_ne_zero_rat (i : Fin 2) :
    mvEvalHom birationalVals_rat (birationalDen_rat i) ≠ 0 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp [birationalDen_rat]
  · simpa [birationalVals_rat, birationalNum_rat, birationalDen_rat, mvX_def] using
      one_add_mvX0_ne_zero_rat

private theorem birationalInv_rat (i : Fin 2) :
    mvEvalHom birationalVals_rat (birationalNum_rat i) /
      mvEvalHom birationalVals_rat (birationalDen_rat i) = mvX ℚ i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp [birationalVals_rat, birationalNum_rat, birationalDen_rat, mvX_def]
  · simp only [birationalVals_rat, birationalNum_rat, birationalDen_rat,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_one, mvEvalHom_X]
    rw [← mvX_def ℚ 0, ← mvX_def ℚ 1]
    field_simp [one_add_mvX0_ne_zero_rat, mvX_ne_zero 1]

private theorem ringHom_fix_mvPoly_C_rat
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* FractionRing (MvPolynomial (Fin 2) ℚ)) (q : ℚ) :
    f (algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.C q)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ))
        (MvPolynomial.C q) :=
  DFunLike.congr_fun
    (RingHom.ext_rat
      ((f.comp (algebraMap (MvPolynomial (Fin 2) ℚ) _)).comp MvPolynomial.C)
      ((algebraMap (MvPolynomial (Fin 2) ℚ) _).comp MvPolynomial.C)) q

/-- Witness over $\mathbb{Q}$: the cluster-type birational exchange involution
$(X_0, X_1) \mapsto (X_0, (1 + X_0) / X_1)$ on $\mathbb{Q}(X_0, X_1)$ is a $\mathbb{Q}$-algebra
automorphism of order $2$. -/
noncomputable def birationalExchangeEquivRat :
    FractionRing (MvPolynomial (Fin 2) ℚ) ≃ₐ[ℚ] FractionRing (MvPolynomial (Fin 2) ℚ) :=
  mvRatFuncAlgEquiv birationalVals_rat birationalVals_rat
    birationalNum_rat birationalDen_rat birationalNum_rat birationalDen_rat
    birationalVals_eq_rat birationalVals_eq_rat
    birationalDen_ne_zero_rat birationalDen_ne_zero_rat
    birationalInv_rat birationalInv_rat

/-- Witness over $\mathbb{Q}$: `RatFunc.birationalExchangeEquivRat` has order $2$ and sends
$X_1 \mapsto (1 + X_0) / X_1$. -/
theorem birationalExchangeEquiv_involutive_rat :
    birationalExchangeEquivRat.trans birationalExchangeEquivRat = AlgEquiv.refl ∧
      birationalExchangeEquivRat (mvX ℚ 1) = (1 + mvX ℚ 0) / mvX ℚ 1 := by
  have hX : ∀ i : Fin 2, birationalExchangeEquivRat (mvX ℚ i) = birationalVals_rat i := fun i ↦ by
    rw [birationalExchangeEquivRat, mvRatFuncAlgEquiv_apply_X]
  have hX0 : birationalExchangeEquivRat (mvX ℚ 0) = mvX ℚ 0 := by
    rw [hX 0]
    simp [birationalVals_rat, birationalNum_rat, birationalDen_rat, mvX_def]
  have hX1 : birationalExchangeEquivRat (mvX ℚ 1) = (1 + mvX ℚ 0) / mvX ℚ 1 := by
    rw [hX 1]
    simp [birationalVals_rat, birationalNum_rat, birationalDen_rat, mvX_def]
  refine ⟨AlgEquiv.toRingEquiv_injective (RingEquiv.toRingHom_injective
    (IsLocalization.ringHom_ext (MvPolynomial (Fin 2) ℚ)⁰
      (MvPolynomial.ringHom_ext (fun q ↦ ?_) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)))), hX1⟩
  · change birationalExchangeEquivRat
      (birationalExchangeEquivRat (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.C q))) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.C q)
    have hfix : ∀ c : ℚ,
        birationalExchangeEquivRat
            (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.C c)) =
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.C c) :=
      ringHom_fix_mvPoly_C_rat (birationalExchangeEquivRat : _ →+* _)
    rw [hfix, hfix]
  · change birationalExchangeEquivRat (birationalExchangeEquivRat (mvX ℚ 0)) = mvX ℚ 0
    rw [hX0, hX0]
  · change birationalExchangeEquivRat (birationalExchangeEquivRat (mvX ℚ 1)) = mvX ℚ 1
    rw [hX1, map_div₀, map_add, map_one, hX0, hX1]
    field_simp [one_add_mvX0_ne_zero_rat, mvX_ne_zero 1]

private def HasEvenDeg0 (p : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, p.coeff m ≠ 0 → Even (m 0)

private theorem hasEvenDeg0_C (c : ℚ) : HasEvenDeg0 (MvPolynomial.C c) := by
  intro m hm
  rw [MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · subst h0; exact ⟨0, rfl⟩
  · exact absurd rfl hm

private theorem hasEvenDeg0_add {p q : MvPolynomial (Fin 2) ℚ}
    (hp : HasEvenDeg0 p) (hq : HasEvenDeg0 q) : HasEvenDeg0 (p + q) := by
  intro m hm
  change p.coeff m + q.coeff m ≠ 0 at hm
  by_cases hpm : p.coeff m = 0
  · rw [hpm, zero_add] at hm
    exact hq m hm
  · exact hp m hpm

private theorem hasEvenDeg0_mul_X0_sq {p : MvPolynomial (Fin 2) ℚ}
    (hp : HasEvenDeg0 p) : HasEvenDeg0 (p * MvPolynomial.X 0 ^ 2) := by
  intro m hm
  rw [sq, ← mul_assoc, MvPolynomial.coeff_mul_X'] at hm
  split_ifs at hm with h0
  · rw [MvPolynomial.coeff_mul_X'] at hm
    split_ifs at hm with h1
    · have hmem0 : m 0 ≠ 0 := Finsupp.mem_support_iff.mp h0
      have hmem1 : (m - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 ≠ 0 :=
        Finsupp.mem_support_iff.mp h1
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at hmem1
      rcases hp _ hm with ⟨k, hk⟩
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at hk
      exact ⟨k + 1, by omega⟩
    · exact absurd rfl hm
  · exact absurd rfl hm

private theorem hasEvenDeg0_mul_X1 {p : MvPolynomial (Fin 2) ℚ}
    (hp : HasEvenDeg0 p) : HasEvenDeg0 (p * MvPolynomial.X 1) := by
  intro m hm
  rw [MvPolynomial.coeff_mul_X'] at hm
  split_ifs at hm with h1
  · have hsub : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    rw [← hsub]
    exact hp _ hm
  · exact absurd rfl hm

private theorem hasEvenDeg0_eval₂_sq_X0 (T : MvPolynomial (Fin 2) ℚ) :
    HasEvenDeg0 (MvPolynomial.eval₂Hom MvPolynomial.C
      (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) T) := by
  induction T using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C]
    exact hasEvenDeg0_C c
  | add p q hp hq =>
    rw [map_add]
    exact hasEvenDeg0_add hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa using hasEvenDeg0_mul_X0_sq hp
    · simpa using hasEvenDeg0_mul_X1 hp

/-- Negative sharpness witness over $\mathbb{Q}$: no $\mathbb{Q}$-algebra automorphism of
$\mathbb{Q}(X_0, X_1)$ maps $(X_0, X_1) \mapsto (X_0^2, X_1)$, since $X_0$ has no square root in
$\mathbb{Q}(X_0, X_1)$. -/
theorem not_exists_algEquiv_sq_eq_X_rat :
    ¬ ∃ φ : FractionRing (MvPolynomial (Fin 2) ℚ) ≃ₐ[ℚ] FractionRing (MvPolynomial (Fin 2) ℚ),
      φ (mvX ℚ 0) = mvX ℚ 0 ^ 2 ∧ φ (mvX ℚ 1) = mvX ℚ 1 := by
  rintro ⟨φ, h0, h1⟩
  let R := MvPolynomial (Fin 2) ℚ
  let F := FractionRing R
  -- Step 1: Show `φ` acts on polynomials via the squaring endomorphism `X_0 ↦ X_0^2, X_1 ↦ X_1`.
  let endPoly : R →+* R :=
    MvPolynomial.eval₂Hom MvPolynomial.C (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] : Fin 2 → R)
  have hφ_poly : ∀ T : R, φ (algebraMap R F T) = algebraMap R F (endPoly T) := by
    have hcomp : (φ : F →+* F).comp (algebraMap R F) = (algebraMap R F).comp endPoly := by
      refine MvPolynomial.ringHom_ext (fun q ↦ ?_) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [RingHom.comp_apply, endPoly, MvPolynomial.eval₂Hom_C]
        exact ringHom_fix_mvPoly_C_rat (φ : F →+* F) q
      · simp only [RingHom.comp_apply, endPoly, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
          map_pow]
        change φ (mvX ℚ 0) = mvX ℚ 0 ^ 2
        exact h0
      · simp only [RingHom.comp_apply, endPoly, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one]
        change φ (mvX ℚ 1) = mvX ℚ 1
        exact h1
    exact fun T ↦ DFunLike.congr_fun hcomp T
  -- Step 2: Pull back `X_0` across `φ` and clear denominators in `R = ℚ[X_0, X_1]`.
  obtain ⟨P, Q, hQ, hz⟩ := IsFractionRing.div_surjective (A := R) (φ.symm (mvX ℚ 0))
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hQd : algebraMap R F (endPoly Q) ≠ 0 := by
    rw [← hφ_poly Q]
    exact fun hzero ↦ hQ0 (IsFractionRing.injective R F (φ.injective (by simpa using hzero)))
  have hdiv : algebraMap R F (endPoly P) / algebraMap R F (endPoly Q) = mvX ℚ 0 := by
    have hφz : φ (algebraMap R F P / algebraMap R F Q) = mvX ℚ 0 := by
      rw [hz, φ.apply_symm_apply]
    simpa [map_div₀, hφ_poly] using hφz
  have hpoly : endPoly P = MvPolynomial.X 0 * endPoly Q := by
    apply IsFractionRing.injective R F
    simpa [map_mul, mvX_def] using (div_eq_iff hQd).mp hdiv
  -- Step 3: Derive a parity contradiction on the `X_0`-degree of a nonzero monomial of `endPoly Q`.
  have hQ_ne : endPoly Q ≠ 0 := fun hzero ↦ hQd (by simp [hzero])
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
  rw [MvPolynomial.mem_support_iff] at hm
  have hm_even : Even (m 0) := hasEvenDeg0_eval₂_sq_X0 Q m hm
  have hX0Q : (MvPolynomial.X 0 * endPoly Q).coeff (Finsupp.single (0 : Fin 2) 1 + m) ≠ 0 := by
    have hX0_mono : (MvPolynomial.X (0 : Fin 2) : R) =
        MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      simpa using (MvPolynomial.X_pow_eq_monomial : (MvPolynomial.X (0 : Fin 2) : R) ^ 1 = _)
    rw [hX0_mono, MvPolynomial.coeff_monomial_mul]
    simpa using hm
  rw [← hpoly] at hX0Q
  have hm1_even : Even ((Finsupp.single (0 : Fin 2) 1 + m : Fin 2 →₀ ℕ) (0 : Fin 2)) :=
    hasEvenDeg0_eval₂_sq_X0 P (Finsupp.single (0 : Fin 2) 1 + m) hX0Q
  rw [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hm1_even
  rcases hm1_even with ⟨r, hr⟩
  rcases hm_even with ⟨k, hk⟩
  omega

end Witnesses

end RatFunc
