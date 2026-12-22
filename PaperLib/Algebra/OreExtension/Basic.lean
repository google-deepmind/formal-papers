module

public import Mathlib.Data.Finset.NatAntidiagonal
public import TauCeti.Algebra.OreExtension.RightCoeff

import Mathlib.Data.Nat.Choose.Basic

/-!
# Foundational Universal Property Equivalences, Functoriality, and Specializations of Ore Extensions

This module completes the foundational API for an Ore extension `R[X; σ, δ]`
(`TauCeti.OreExtension σ δ`) on top of `TauCeti.Algebra.OreExtension`:

1. **Injectivity of constants and universal-property equivalences
   (`C_injective`, `liftRingHomEquiv`, `liftAlgHomEquiv`)**:
   explicit bijections between Ore-compatible pairs `(f, x)` and unital semiring (respectively,
   `k`-algebra) homomorphisms out of `OreExtension σ δ`.
2. **Semiring and `k`-algebra functoriality in intertwining coefficient maps
   (`mapRingHom`, `mapRingEquiv`, `coeff_mapRingHom`, `coeff_mapAlgHom`, `mapRingHom_id`,
   `mapRingHom_comp`, `mapAlgHom_id`, `mapAlgHom_comp`)**:
   functorial pushforwards along arbitrary semiring homomorphisms and isomorphisms intertwining
   `(σ, δ)` with `(σ', δ')`, together with coefficientwise evaluation, uniqueness, identity, and
   composition laws for both `mapRingHom` and `TauCeti.OreExtension.mapAlgHom`.
3. **Skew polynomial (`δ = 0`) and differential operator (`σ = id`) specializations
   (`coeff_mul_zero_derivation`, `X_pow_mul_C_id`, `X_mul_C_sub_C_mul_X_id`)**:
   twisted Cauchy multiplication `(p * q)_n = ∑_{i + j = n} p_i * σ^[i](q_j)` when `δ = 0`, the
   higher Leibniz binomial identity
   `X ^ m * C a = ∑_{j = 0}^m m.choose j • (C (δ^[m - j] a) * X ^ j)` when `σ = AlgHom.id k R`,
   and the commutator identity `X * C a - C a * X = C (δ a)` over arbitrary `k`-algebra rings.
4. **Degree-bound vanishing and nonvanishing helpers
   (`coeff_mul_eq_zero_of_natDegree_le`, `mul_ne_zero_of_injective`)**:
   explicit vanishing of product coefficients above `m + n` when `p.natDegree ≤ m` and
   `q.natDegree ≤ n`, and nonvanishing of products under `[NoZeroDivisors R]` and injective `σ`.

## Main declarations

- `TauCeti.OreExtension.C_injective`: injectivity of the constant map
  `C : R →ₗ[k] OreExtension σ δ`.
- `TauCeti.OreExtension.oreRelation_of_ringHom`, `TauCeti.OreExtension.lift_comp_CRingHom`,
  `TauCeti.OreExtension.liftRingHomEquiv`, `TauCeti.OreExtension.liftAlgHom_comp_CAlgHom`,
  `TauCeti.OreExtension.liftAlgHomEquiv`: two-sided universal property equivalences for semiring and
  `k`-algebra homomorphisms out of `OreExtension σ δ`.
- `TauCeti.OreExtension.mapRingHom`, `TauCeti.OreExtension.coeff_mapRingHom`,
  `TauCeti.OreExtension.ringHom_eq_mapRingHom`, `TauCeti.OreExtension.mapRingHom_id`,
  `TauCeti.OreExtension.mapRingHom_comp`, `TauCeti.OreExtension.mapRingEquiv`: functoriality of
  `OreExtension` in intertwining semiring homomorphisms and equivalences.
- `TauCeti.OreExtension.coeff_mapAlgHom`, `TauCeti.OreExtension.algHom_eq_mapAlgHom`,
  `TauCeti.OreExtension.mapAlgHom_id`, `TauCeti.OreExtension.mapAlgHom_comp`,
  `TauCeti.OreExtension.coeff_mapAlgEquiv`: coefficientwise action, uniqueness, and functoriality
  laws for `TauCeti.OreExtension.mapAlgHom` and `TauCeti.OreExtension.mapAlgEquiv`.
- `TauCeti.OreExtension.X_mul_C_zero`, `TauCeti.OreExtension.X_pow_mul_C_zero`,
  `TauCeti.OreExtension.monomial_mul_monomial_zero`,
  `TauCeti.OreExtension.coeff_mul_zero_derivation`: skew polynomial (`δ = 0`) commutation and
  twisted Cauchy multiplication formula.
- `TauCeti.OreExtension.X_mul_C_id`, `TauCeti.OreExtension.X_pow_mul_C_id`,
  `TauCeti.OreExtension.X_mul_C_sub_C_mul_X_id`: differential operator (`σ = AlgHom.id k R`) higher
  Leibniz rule and ring commutator relation.
- `TauCeti.OreExtension.coeff_mul_eq_zero_of_natDegree_le`,
  `TauCeti.OreExtension.mul_ne_zero_of_injective`: explicit product degree-bound vanishing and
  nonvanishing lemmas.
-/

@[expose] public section

noncomputable section

namespace TauCeti.OreExtension

/-! ### 1. Injectivity of constants and universal-property equivalences -/

section UniversalEquiv

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- The constant map `C : R →ₗ[k] OreExtension σ δ` is injective. -/
theorem C_injective : Function.Injective (C (σ := σ) (δ := δ)) := fun _ _ h ↦
  monomial_injective 0 (by simpa only [monomial_zero_left] using h)

section SemiringTarget

variable {S : Type*} [Semiring S]

/-- For any ring homomorphism `g : OreExtension σ δ →+* S`, the pair `(g.comp CRingHom, g X)`
satisfies the Ore commutation relation in `S`. -/
theorem oreRelation_of_ringHom (g : OreExtension σ δ →+* S) (a : R) :
    g X * g (C a) = g (C (σ a)) * g X + g (C (δ a)) := by
  rw [← map_mul, X_mul_C, map_add, map_mul]

/-- Every ring homomorphism `g : OreExtension σ δ →+* S` is recovered from `g.comp CRingHom` and
`g X` via `OreExtension.lift`. -/
@[simp, grind =]
theorem lift_comp_CRingHom (g : OreExtension σ δ →+* S) :
    lift (g.comp CRingHom) (g X)
      (fun a ↦ by simpa only [RingHom.comp_apply, CRingHom_eq_C] using oreRelation_of_ringHom g a) =
      g :=
  ringHom_ext (fun a ↦ by simp) (by simp)

/-- Universal mapping property equivalence for unital semiring homomorphisms out of
`OreExtension σ δ`. -/
def liftRingHomEquiv :
    { fx : (R →+* S) × S // ∀ a, fx.2 * fx.1 a = fx.1 (σ a) * fx.2 + fx.1 (δ a) } ≃
      (OreExtension σ δ →+* S) where
  toFun fx := lift fx.val.1 fx.val.2 fx.property
  invFun g := ⟨(g.comp CRingHom, g X),
    fun a ↦ by simpa only [RingHom.comp_apply, CRingHom_eq_C] using oreRelation_of_ringHom g a⟩
  left_inv fx := Subtype.ext <| Prod.ext (RingHom.ext fun a ↦ by simp) (by simp)
  right_inv g := lift_comp_CRingHom g

/-- The forward map of `liftRingHomEquiv` evaluates `OreExtension.lift` on the given Ore-compatible
pair. -/
@[simp, grind =]
theorem liftRingHomEquiv_apply
    (fx : { fx : (R →+* S) × S // ∀ a, fx.2 * fx.1 a = fx.1 (σ a) * fx.2 + fx.1 (δ a) }) :
    liftRingHomEquiv fx = lift fx.val.1 fx.val.2 fx.property :=
  rfl

/-- The inverse map of `liftRingHomEquiv` extracts `(g.comp CRingHom, g X)` from a semiring
homomorphism `g`. -/
@[simp, grind =]
theorem liftRingHomEquiv_symm_apply (g : OreExtension σ δ →+* S) :
    (liftRingHomEquiv.symm g).val = (g.comp CRingHom, g X) :=
  rfl

variable [Algebra k S]

/-- Every `k`-algebra homomorphism `g : OreExtension σ δ →ₐ[k] S` is recovered from
`g.comp CAlgHom` and `g X` via `OreExtension.liftAlgHom`. -/
@[simp, grind =]
theorem liftAlgHom_comp_CAlgHom (g : OreExtension σ δ →ₐ[k] S) :
    liftAlgHom (g.comp CAlgHom) (g X)
      (fun a ↦ by
        simpa only [AlgHom.comp_apply, CAlgHom_eq_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          using oreRelation_of_ringHom g.toRingHom a) = g :=
  algHom_ext (fun a ↦ by simp) (by simp)

/-- Universal mapping property equivalence for `k`-algebra homomorphisms out of
`OreExtension σ δ`. -/
def liftAlgHomEquiv :
    { fx : (R →ₐ[k] S) × S // ∀ a, fx.2 * fx.1 a = fx.1 (σ a) * fx.2 + fx.1 (δ a) } ≃
      (OreExtension σ δ →ₐ[k] S) where
  toFun fx := liftAlgHom fx.val.1 fx.val.2 fx.property
  invFun g := ⟨(g.comp CAlgHom, g X),
    fun a ↦ by
      simpa only [AlgHom.comp_apply, CAlgHom_eq_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        using oreRelation_of_ringHom g.toRingHom a⟩
  left_inv fx := Subtype.ext <| Prod.ext (AlgHom.ext fun a ↦ by simp) (by simp)
  right_inv g := liftAlgHom_comp_CAlgHom g

/-- The forward map of `liftAlgHomEquiv` evaluates `OreExtension.liftAlgHom` on the given
Ore-compatible pair. -/
@[simp, grind =]
theorem liftAlgHomEquiv_apply
    (fx : { fx : (R →ₐ[k] S) × S // ∀ a, fx.2 * fx.1 a = fx.1 (σ a) * fx.2 + fx.1 (δ a) }) :
    liftAlgHomEquiv fx = liftAlgHom fx.val.1 fx.val.2 fx.property :=
  rfl

/-- The inverse map of `liftAlgHomEquiv` extracts `(g.comp CAlgHom, g X)` from a `k`-algebra
homomorphism `g`. -/
@[simp, grind =]
theorem liftAlgHomEquiv_symm_apply (g : OreExtension σ δ →ₐ[k] S) :
    (liftAlgHomEquiv.symm g).val = (g.comp CAlgHom, g X) :=
  rfl

end SemiringTarget

end UniversalEquiv

/-! ### 2. Functoriality in intertwining semiring and `k`-algebra homomorphisms -/

section MapRingHom

variable {k R k' R' k'' R'' : Type*}
  [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
  [CommSemiring k'] [Semiring R'] [Algebra k' R'] {σ' : R' →ₐ[k'] R'} {δ' : SigmaDerivation σ'}
  [CommSemiring k''] [Semiring R''] [Algebra k'' R'']
  {σ'' : R'' →ₐ[k''] R''} {δ'' : SigmaDerivation σ''}

/-- A semiring homomorphism `f : R →+* R'` intertwining `(σ, δ)` with `(σ', δ')` induces a
semiring homomorphism `OreExtension σ δ →+* OreExtension σ' δ'` acting by `f` on constants and
sending `X` to `X`. -/
def mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a)) (hδ : ∀ a, f (δ a) = δ' (f a)) :
    OreExtension σ δ →+* OreExtension σ' δ' :=
  lift (CRingHom.comp f) X fun a ↦ by simp [X_mul_C, hσ, hδ]

/-- Explicit evaluation formula for `mapRingHom`. -/
theorem mapRingHom_def (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (p : OreExtension σ δ) :
    mapRingHom (δ := δ) (δ' := δ') f hσ hδ p = eval₂ (CRingHom.comp f) X p :=
  lift_apply (CRingHom.comp f) X _ p

/-- `mapRingHom f hσ hδ` acts by `f` on constant Ore polynomials `C a`. -/
@[simp, grind =]
theorem mapRingHom_C (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (a : R) :
    mapRingHom (δ := δ) (δ' := δ') f hσ hδ (C a) = C (f a) :=
  (lift_C (CRingHom.comp f) X _ a).trans (by simp)

/-- `mapRingHom f hσ hδ` maps the Ore indeterminate `X` to `X`. -/
@[simp, grind =]
theorem mapRingHom_X (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) :
    mapRingHom (δ := δ) (δ' := δ') f hσ hδ X = X :=
  lift_X _ _ _

/-- `mapRingHom f hσ hδ` maps `monomial n a` to `monomial n (f a)`. -/
@[simp, grind =]
theorem mapRingHom_monomial (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (n : ℕ) (a : R) :
    mapRingHom (δ := δ) (δ' := δ') f hσ hδ (monomial n a) = monomial n (f a) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mapRingHom_C, mapRingHom_X,
    C_mul_X_pow_eq_monomial]

/-- `mapRingHom f hσ hδ` acts coefficientwise via `coeff (mapRingHom f hσ hδ p) n = f (coeff p n)`.
-/
@[simp, grind =]
theorem coeff_mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapRingHom (δ := δ) (δ' := δ') f hσ hδ p) n = f (coeff p n) := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, coeff_add, coeff_add, map_add, ih, mapRingHom_monomial, coeff_monomial,
      coeff_monomial]
    split_ifs <;> simp

/-- Uniqueness of `mapRingHom`: any semiring homomorphism sending `C a` to `C (f a)` and `X` to `X`
equals `mapRingHom f hσ hδ`. -/
theorem ringHom_eq_mapRingHom (f : R →+* R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) {g : OreExtension σ δ →+* OreExtension σ' δ'}
    (hC : ∀ a, g (C a) = C (f a)) (hX : g X = X) :
    g = mapRingHom (δ := δ) (δ' := δ') f hσ hδ :=
  ringHom_ext
    (fun a ↦ (hC a).trans (mapRingHom_C f hσ hδ a).symm)
    (hX.trans (mapRingHom_X f hσ hδ).symm)

/-- Functoriality of `mapRingHom` on the identity semiring homomorphism. -/
@[simp, grind =]
theorem mapRingHom_id :
    mapRingHom (σ := σ) (δ := δ) (σ' := σ) (δ' := δ)
      (RingHom.id R) (fun _ ↦ rfl) (fun _ ↦ rfl) = RingHom.id (OreExtension σ δ) :=
  ringHom_ext (fun a ↦ mapRingHom_C _ _ _ a) (mapRingHom_X _ _ _)

/-- Functoriality of `mapRingHom` under composition of intertwining semiring homomorphisms. -/
theorem mapRingHom_comp (g : R' →+* R'') (hgσ : ∀ b, g (σ' b) = σ'' (g b))
    (hgδ : ∀ b, g (δ' b) = δ'' (g b)) (f : R →+* R') (hfσ : ∀ a, f (σ a) = σ' (f a))
    (hfδ : ∀ a, f (δ a) = δ' (f a)) :
    (mapRingHom (δ := δ') (δ' := δ'') g hgσ hgδ).comp
      (mapRingHom (δ := δ) (δ' := δ') f hfσ hfδ) =
      mapRingHom (δ := δ) (δ' := δ'') (g.comp f)
        (fun a ↦ by simp [hfσ a, hgσ (f a)])
        (fun a ↦ by simp [hfδ a, hgδ (f a)]) :=
  ringHom_ext (fun a ↦ by simp) (by simp)

/-- A semiring equivalence `e : R ≃+* R'` intertwining `(σ, δ)` with `(σ', δ')` induces a semiring
equivalence `OreExtension σ δ ≃+* OreExtension σ' δ'` with inverse induced by `e.symm`. -/
def mapRingEquiv (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) :
    OreExtension σ δ ≃+* OreExtension σ' δ' :=
  have hσ' : ∀ b, e.symm (σ' b) = σ (e.symm b) :=
    Function.Semiconj.inverse_left hσ e.symm_apply_apply e.apply_symm_apply
  have hδ' : ∀ b, e.symm (δ' b) = δ (e.symm b) :=
    Function.Semiconj.inverse_left hδ e.symm_apply_apply e.apply_symm_apply
  RingEquiv.ofRingHom
    (mapRingHom (e : R →+* R') hσ hδ)
    (mapRingHom (e.symm : R' →+* R) hσ' hδ')
    (ringHom_ext
      (fun b ↦ (congrArg (mapRingHom (e : R →+* R') hσ hδ) (mapRingHom_C _ hσ' hδ' b)).trans
        ((mapRingHom_C _ hσ hδ _).trans (by simp)))
      ((congrArg (mapRingHom (e : R →+* R') hσ hδ) (mapRingHom_X _ hσ' hδ')).trans
        (mapRingHom_X _ hσ hδ)))
    (ringHom_ext
      (fun a ↦ (congrArg (mapRingHom (e.symm : R' →+* R) hσ' hδ') (mapRingHom_C _ hσ hδ a)).trans
        ((mapRingHom_C _ hσ' hδ' _).trans (by simp)))
      ((congrArg (mapRingHom (e.symm : R' →+* R) hσ' hδ') (mapRingHom_X _ hσ hδ)).trans
        (mapRingHom_X _ hσ' hδ')))

/-- Explicit description of `mapRingEquiv` via `mapRingHom`. -/
theorem mapRingEquiv_def (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (p : OreExtension σ δ) :
    mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ p = mapRingHom (e : R →+* R') hσ hδ p :=
  rfl

/-- `mapRingEquiv e hσ hδ` sends constant Ore polynomials `C a` to `C (e a)`. -/
@[simp, grind =]
theorem mapRingEquiv_C (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (a : R) :
    mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ (C a) = C (e a) :=
  mapRingHom_C _ hσ hδ a

/-- `mapRingEquiv e hσ hδ` maps the Ore indeterminate `X` to `X`. -/
@[simp, grind =]
theorem mapRingEquiv_X (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) :
    mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ X = X :=
  mapRingHom_X _ hσ hδ

/-- The inverse of `mapRingEquiv e hσ hδ` sends constant Ore polynomials `C b` to `C (e.symm b)`. -/
@[simp, grind =]
theorem mapRingEquiv_symm_C (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (b : R') :
    (mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ).symm (C b) = C (e.symm b) :=
  mapRingHom_C (e.symm : R' →+* R)
    (Function.Semiconj.inverse_left hσ e.symm_apply_apply e.apply_symm_apply)
    (Function.Semiconj.inverse_left hδ e.symm_apply_apply e.apply_symm_apply) b

/-- The inverse of `mapRingEquiv e hσ hδ` maps the Ore indeterminate `X` to `X`. -/
@[simp, grind =]
theorem mapRingEquiv_symm_X (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) :
    (mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ).symm X = X :=
  mapRingHom_X (e.symm : R' →+* R)
    (Function.Semiconj.inverse_left hσ e.symm_apply_apply e.apply_symm_apply)
    (Function.Semiconj.inverse_left hδ e.symm_apply_apply e.apply_symm_apply)

/-- `mapRingEquiv e hσ hδ` acts coefficientwise by `e`. -/
@[simp, grind =]
theorem coeff_mapRingEquiv (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ p) n = e (coeff p n) :=
  coeff_mapRingHom (e : R →+* R') hσ hδ p n

/-- The inverse of `mapRingEquiv e hσ hδ` acts coefficientwise by `e.symm`. -/
@[simp, grind =]
theorem coeff_mapRingEquiv_symm (e : R ≃+* R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (q : OreExtension σ' δ') (n : ℕ) :
    coeff ((mapRingEquiv (δ := δ) (δ' := δ') e hσ hδ).symm q) n = e.symm (coeff q n) :=
  coeff_mapRingHom (e.symm : R' →+* R)
    (Function.Semiconj.inverse_left hσ e.symm_apply_apply e.apply_symm_apply)
    (Function.Semiconj.inverse_left hδ e.symm_apply_apply e.apply_symm_apply) q n

end MapRingHom

section MapAlgHom

variable {k R R' R'' : Type*} [CommSemiring k]
  [Semiring R] [Algebra k R] {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}
  [Semiring R'] [Algebra k R'] {σ' : R' →ₐ[k] R'} {δ' : SigmaDerivation σ'}
  [Semiring R''] [Algebra k R''] {σ'' : R'' →ₐ[k] R''} {δ'' : SigmaDerivation σ''}

/-- `mapAlgHom f hσ hδ` acts coefficientwise via `coeff (mapAlgHom f hσ hδ p) n = f (coeff p n)`. -/
@[simp, grind =]
theorem coeff_mapAlgHom (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapAlgHom (δ := δ) (δ' := δ') f hσ hδ p) n = f (coeff p n) := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, coeff_add, coeff_add, map_add, ih, mapAlgHom_monomial, coeff_monomial,
      coeff_monomial]
    split_ifs <;> simp

/-- Uniqueness of `mapAlgHom`: any `k`-algebra homomorphism sending `C a` to `C (f a)` and `X` to
`X` equals `mapAlgHom f hσ hδ`. -/
theorem algHom_eq_mapAlgHom (f : R →ₐ[k] R') (hσ : ∀ a, f (σ a) = σ' (f a))
    (hδ : ∀ a, f (δ a) = δ' (f a)) {g : OreExtension σ δ →ₐ[k] OreExtension σ' δ'}
    (hC : ∀ a, g (C a) = C (f a)) (hX : g X = X) :
    g = mapAlgHom (δ := δ) (δ' := δ') f hσ hδ :=
  algHom_ext
    (fun a ↦ (hC a).trans (mapAlgHom_C f hσ hδ a).symm)
    (hX.trans (mapAlgHom_X f hσ hδ).symm)

/-- Functoriality of `mapAlgHom` on the identity `k`-algebra homomorphism. -/
@[simp, grind =]
theorem mapAlgHom_id :
    mapAlgHom (σ := σ) (δ := δ) (σ' := σ) (δ' := δ)
      (AlgHom.id k R) (fun _ ↦ rfl) (fun _ ↦ rfl) = AlgHom.id k (OreExtension σ δ) :=
  algHom_ext (fun a ↦ mapAlgHom_C _ _ _ a) (mapAlgHom_X _ _ _)

/-- Functoriality of `mapAlgHom` under composition of intertwining `k`-algebra homomorphisms. -/
theorem mapAlgHom_comp (g : R' →ₐ[k] R'') (hgσ : ∀ b, g (σ' b) = σ'' (g b))
    (hgδ : ∀ b, g (δ' b) = δ'' (g b)) (f : R →ₐ[k] R') (hfσ : ∀ a, f (σ a) = σ' (f a))
    (hfδ : ∀ a, f (δ a) = δ' (f a)) :
    (mapAlgHom (δ := δ') (δ' := δ'') g hgσ hgδ).comp
      (mapAlgHom (δ := δ) (δ' := δ') f hfσ hfδ) =
      mapAlgHom (δ := δ) (δ' := δ'') (g.comp f)
        (fun a ↦ by simp [hfσ a, hgσ (f a)])
        (fun a ↦ by simp [hfδ a, hgδ (f a)]) :=
  algHom_ext (fun a ↦ by simp) (by simp)

/-- `mapAlgEquiv e hσ hδ` acts coefficientwise by `e`. -/
@[simp, grind =]
theorem coeff_mapAlgEquiv (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (p : OreExtension σ δ) (n : ℕ) :
    coeff (mapAlgEquiv (δ := δ) (δ' := δ') e hσ hδ p) n = e (coeff p n) := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    have hmon : mapAlgEquiv (δ := δ) (δ' := δ') e hσ hδ (monomial m a) = monomial m (e a) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mapAlgEquiv_C, mapAlgEquiv_X,
        C_mul_X_pow_eq_monomial]
    rw [map_add, coeff_add, coeff_add, map_add, ih, hmon, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

/-- The inverse of `mapAlgEquiv e hσ hδ` acts coefficientwise by `e.symm`. -/
@[simp, grind =]
theorem coeff_mapAlgEquiv_symm (e : R ≃ₐ[k] R') (hσ : ∀ a, e (σ a) = σ' (e a))
    (hδ : ∀ a, e (δ a) = δ' (e a)) (q : OreExtension σ' δ') (n : ℕ) :
    coeff ((mapAlgEquiv (δ := δ) (δ' := δ') e hσ hδ).symm q) n = e.symm (coeff q n) := by
  induction q using induction_on with
  | zero => simp
  | add m b q _ _ ih =>
    have hmon : (mapAlgEquiv (δ := δ) (δ' := δ') e hσ hδ).symm (monomial m b) =
        monomial m (e.symm b) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mapAlgEquiv_symm_C, mapAlgEquiv_symm_X,
        C_mul_X_pow_eq_monomial]
    rw [map_add, coeff_add, coeff_add, map_add, ih, hmon, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

end MapAlgHom

/-! ### 3. Skew polynomial (`δ = 0`) and differential operator (`σ = id`) specializations -/

section SkewPolynomialSpecialization

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- In a pure skew polynomial extension `OreExtension σ 0`, the variable satisfies
`X * C a = C (σ a) * X`. -/
theorem X_mul_C_zero (a : R) :
    (X : OreExtension σ 0) * C a = C (σ a) * X := by
  simpa using X_mul_C (σ := σ) (δ := 0) a

/-- Iterated skew commutation `X ^ n * C a = C (σ^[n] a) * X ^ n` when `δ = 0`. -/
theorem X_pow_mul_C_zero (n : ℕ) (a : R) :
    (X : OreExtension σ 0) ^ n * C a = C ((σ : R → R)^[n] a) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_mul_C_zero, mul_assoc, ← pow_succ',
      Function.iterate_succ_apply']

/-- Product of left monomials in `OreExtension σ 0`:
`monomial i a * monomial j b = monomial (i + j) (a * σ^[i] b)`. -/
@[grind =]
theorem monomial_mul_monomial_zero (i j : ℕ) (a b : R) :
    monomial (σ := σ) (δ := 0) i a * monomial j b =
      monomial (i + j) (a * (σ : R → R)^[i] b) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_assoc, ← mul_assoc (X ^ i),
    X_pow_mul_C_zero, mul_assoc (C _), ← pow_add, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]

private theorem coeff_monomial_mul_zero (i : ℕ) (a : R) (q : OreExtension σ 0) (n : ℕ) :
    coeff (monomial i a * q) n =
      if i ≤ n then a * (σ : R → R)^[i] (coeff q (n - i)) else 0 := by
  induction q using induction_on with
  | zero => simp
  | add j b q _ _ ih =>
    rw [mul_add, coeff_add, monomial_mul_monomial_zero, coeff_monomial, ih, coeff_add,
      coeff_monomial]
    by_cases hij : i + j = n
    · subst hij
      simp [mul_add]
    · by_cases hle : i ≤ n
      · have hjn : j ≠ n - i := by omega
        simp [hij, hle, hjn]
      · simp [hij, hle]

/-- **Twisted Cauchy multiplication formula** in `OreExtension σ 0`:
`coeff (p * q) n = ∑ ij ∈ Finset.antidiagonal n, coeff p ij.1 * σ^[ij.1] (coeff q ij.2)`. -/
theorem coeff_mul_zero_derivation (p q : OreExtension σ 0) (n : ℕ) :
    coeff (p * q) n =
      ∑ ij ∈ Finset.antidiagonal n, coeff p ij.1 * (σ : R → R)^[ij.1] (coeff q ij.2) := by
  induction p using induction_on with
  | zero => simp
  | add i a p _ _ ih =>
    rw [add_mul, coeff_add, coeff_monomial_mul_zero, ih]
    simp only [coeff_add, add_mul, Finset.sum_add_distrib]
    congr 1
    by_cases hle : i ≤ n
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (i, n - i)]
      · simp
      · rintro ⟨u, v⟩ huv hne
        rw [Finset.mem_antidiagonal] at huv
        have hui : i ≠ u := fun h ↦ by
          subst h
          exact hne (Prod.ext rfl (by omega))
        simp [hui]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hle))
    · simp only [hle, ↓reduceIte]
      refine (Finset.sum_eq_zero fun uv huv ↦ ?_).symm
      rw [Finset.mem_antidiagonal] at huv
      have hui : i ≠ uv.1 := by omega
      simp [hui]

end SkewPolynomialSpecialization

section DifferentialOperatorSpecialization

variable {k R : Type*} [CommSemiring k]

section Semiring

variable [Semiring R] [Algebra k R]

/-- In a differential operator extension `OreExtension (AlgHom.id k R) δ`, the variable satisfies
`X * C a = C a * X + C (δ a)`. -/
theorem X_mul_C_id (δ : SigmaDerivation (AlgHom.id k R)) (a : R) :
    (X : OreExtension (AlgHom.id k R) δ) * C a = C a * X + C (δ a) := by
  simpa using X_mul_C (σ := AlgHom.id k R) (δ := δ) a

/-- **Higher Leibniz binomial formula** in a differential operator extension
`OreExtension (AlgHom.id k R) δ`:
`X ^ m * C a = ∑ j ∈ Finset.range (m + 1), m.choose j • (C (δ^[m - j] a) * X ^ j)`. -/
theorem X_pow_mul_C_id (δ : SigmaDerivation (AlgHom.id k R)) (m : ℕ) (a : R) :
    (X : OreExtension (AlgHom.id k R) δ) ^ m * C a =
      ∑ j ∈ Finset.range (m + 1),
        m.choose j • (C ((δ : R → R)^[m - j] a) * X ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let term : ℕ → ℕ → OreExtension (AlgHom.id k R) δ :=
      fun n j ↦ C ((δ : R → R)^[n - j] a) * X ^ j
    have hstep : ∀ j ∈ Finset.range (m + 1),
        (X : OreExtension (AlgHom.id k R) δ) * term m j =
          term (m + 1) (j + 1) + term (m + 1) j := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = m - j + 1 := Nat.succ_sub hjm
      dsimp only [term]
      rw [← mul_assoc, X_mul_C_id, add_mul, mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub,
        hsub, Function.iterate_succ_apply']
    calc
      (X : OreExtension (AlgHom.id k R) δ) ^ (m + 1) * C a = X * (X ^ m * C a) := by
        rw [pow_succ', mul_assoc]
      _ = ∑ j ∈ Finset.range (m + 1), m.choose j • (X * term m j) := by
        rw [ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact mul_smul_comm (m.choose j) X (term m j)
      _ = (∑ j ∈ Finset.range (m + 1), m.choose j • term (m + 1) (j + 1)) +
            ∑ j ∈ Finset.range (m + 1), m.choose j • term (m + 1) j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hstep j hj, nsmul_add]
      _ = (∑ j ∈ Finset.range (m + 1), m.choose j • term (m + 1) (j + 1)) +
            ((∑ j ∈ Finset.range m, m.choose (j + 1) • term (m + 1) (j + 1)) +
              term (m + 1) 0) := by
        congr 1
        rw [Finset.sum_range_succ' _ m, Nat.choose_zero_right, one_nsmul]
      _ = (∑ j ∈ Finset.range (m + 1),
            (m + 1).choose (j + 1) • term (m + 1) (j + 1)) + term (m + 1) 0 := by
        have hpad : ∑ j ∈ Finset.range m, m.choose (j + 1) • term (m + 1) (j + 1) =
            ∑ j ∈ Finset.range (m + 1), m.choose (j + 1) • term (m + 1) (j + 1) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_nsmul, add_zero]
        rw [hpad, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_nsmul, Nat.choose_succ_succ]
      _ = ∑ j ∈ Finset.range (m + 2), (m + 1).choose j • term (m + 1) j := by
        rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, one_nsmul]

end Semiring

section Ring

variable [Ring R] [Algebra k R]

/-- Over any `k`-algebra ring `R`, the commutator of `X` with `C a` in the differential operator
ring `OreExtension (AlgHom.id k R) δ` equals `C (δ a)`. -/
theorem X_mul_C_sub_C_mul_X_id (δ : SigmaDerivation (AlgHom.id k R)) (a : R) :
    (X : OreExtension (AlgHom.id k R) δ) * C a - C a * X = C (δ a) := by
  rw [X_mul_C_id, add_sub_cancel_left]

end Ring

end DifferentialOperatorSpecialization

/-! ### 4. Degree-bound vanishing and product nonvanishing -/

section DegreeBounds

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Whenever `p.natDegree ≤ m` and `q.natDegree ≤ n`, every coefficient of `p * q` strictly above
`m + n` vanishes. -/
theorem coeff_mul_eq_zero_of_natDegree_le {p q : OreExtension σ δ} {m n j : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (hj : m + n < j) :
    coeff (p * q) j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le p q).trans_lt (lt_of_le_of_lt
    (Nat.add_le_add hp hq) hj))

/-- Over a semiring without zero divisors with an injective twist `σ`, the product of two nonzero
Ore polynomials is nonzero. -/
theorem mul_ne_zero_of_injective [NoZeroDivisors R] (hσ : Function.Injective σ)
    {p q : OreExtension σ δ} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  let _ : NoZeroDivisors (OreExtension σ δ) := noZeroDivisors hσ
  exact mul_ne_zero hp hq

end DegreeBounds

end TauCeti.OreExtension
