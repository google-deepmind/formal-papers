module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
import PaperLib.LinearAlgebra.QuadraticForm.WittCharTwo
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Standard `ZMod 2` Quadratic Forms, Isotropic-Count Type Classification, and Transvection Laws

Over `ZMod 2`, nondegenerate finite-dimensional quadratic spaces `(V, Q)` fall into three explicit
isometry families:

1. **Even dimension `2 * k`, `+` (split) type**: `QuadraticForm.stdPlusZMod2 k`,
   `Q^+(x) = ∑ i : Fin k, x (2i) * x (2i + 1)`, with `2 ^ (2 * k - 1) + 2 ^ (k - 1)` isotropic
   vectors for `1 ≤ k` (and `1` for `k = 0`).
2. **Even dimension `2 * k + 2`, `-` (non-split) type**: `QuadraticForm.stdMinusZMod2 k`,
   `Q^-(x) = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + ∑ i : Fin k, x (2i + 2) * x (2i + 3)`, with
   `2 ^ (2 * k + 1) - 2 ^ k` isotropic vectors.
3. **Odd dimension `2 * m + 1`**: `QuadraticForm.stdOddZMod2 m`,
   `Q^{\mathrm{odd}}(x) = x 0 ^ 2 + ∑ i : Fin m, x (2i + 1) * x (2i + 2)`, with `2 ^ (2 * m)`
   isotropic vectors and `1`-dimensional polar radical `ker Q.polarBilin`.

We also establish the group-theoretic laws of `ZMod 2` orthogonal transvections
`TauCeti.QuadraticMap.reflectionOrthogonal Q v` along anisotropic vectors (`Q v = 1`): exact order
`2`, injectivity in `v` under polar nondegeneracy, `Commute r_v r_u ↔ Q.polarBilin v u = 0`, and
product order `1`, `2`, or `3` (`orderOf (r_v * r_u) ∈ {1, 2, 3}`).

## Main declarations

- Standard forms & nondegeneracy: `QuadraticForm.stdPlusZMod2`, `QuadraticForm.stdMinusZMod2`,
  `QuadraticForm.stdOddZMod2`, `QuadraticForm.polarBilin_stdPlusZMod2_nondegenerate`,
  `QuadraticForm.polarBilin_stdMinusZMod2_nondegenerate`, `QuadraticForm.nondegenerate_stdOddZMod2`.
- Exact isotropic counts & `+`/`-`/odd classification:
  `QuadraticForm.card_isotropic_stdPlusZMod2_zero`, `QuadraticForm.card_isotropic_stdPlusZMod2`,
  `QuadraticForm.card_isotropic_stdMinusZMod2`, `QuadraticForm.card_isotropic_stdOddZMod2`,
  `QuadraticForm.isEmpty_isometryEquiv_stdPlusZMod2_stdMinusZMod2`,
  `QuadraticForm.exists_equivalent_stdPlusZMod2_or_stdMinusZMod2_of_polarBilin_nondegenerate`,
  `QuadraticForm.equivalent_stdPlusZMod2_iff_natCard_isotropic_eq`,
  `QuadraticForm.equivalent_stdMinusZMod2_iff_natCard_isotropic_eq`,
  `QuadraticForm.classification_of_nondegenerate_zmod2`.
- `ZMod 2` reflection / orthogonal-transvection group laws:
  `QuadraticForm.orderOf_reflectionOrthogonal_of_zmod2`,
  `QuadraticForm.reflectionOrthogonal_eq_iff_of_zmod2`,
  `QuadraticForm.commute_reflectionOrthogonal_iff_of_zmod2`,
  `QuadraticForm.orderOf_reflectionOrthogonal_mul_eq_two_of_zmod2`,
  `QuadraticForm.orderOf_reflectionOrthogonal_mul_eq_three_of_zmod2`,
  `QuadraticForm.orderOf_reflectionOrthogonal_mul_pos_and_le_three_of_zmod2`.

## References

* Albert Gevorgyan, *Towards the standard Majorana representations of 3-transposition groups*,
  arXiv:2203.10801 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

section ZMod2StandardForms

private lemma fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

private lemma add_self_vec_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_smul (ZMod 2) v, h2, zero_smul]

private lemma sub_vec_eq_add_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u v : V) :
    u - v = u + v := by
  have hn1 : (-1 : ZMod 2) = 1 := rfl
  rw [sub_eq_add_neg, ← neg_one_smul (ZMod 2) v, hn1, one_smul]

private lemma polarBilin_prod {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (Q₁.prod Q₂).polarBilin = LinearMap.BilinForm.prod Q₁.polarBilin Q₂.polarBilin :=
  LinearMap.BilinForm.ext fun x y ↦ by simp [QuadraticMap.polar]

private lemma polarBilin_prod_nondegenerate {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] {Q₁ : QuadraticForm R M₁}
    {Q₂ : QuadraticForm R M₂} (h₁ : Q₁.polarBilin.Nondegenerate)
    (h₂ : Q₂.polarBilin.Nondegenerate) : (Q₁.prod Q₂).polarBilin.Nondegenerate := by
  rw [polarBilin_prod]; exact LinearMap.BilinForm.nondegenerate_prod_iff.mpr ⟨h₁, h₂⟩

private lemma polarBilin_nondegenerate_of_isometryEquiv {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂} (e : Q₁.IsometryEquiv Q₂)
    (h₁ : Q₁.polarBilin.Nondegenerate) : Q₂.polarBilin.Nondegenerate := by
  refine ⟨fun x hx ↦ e.symm.map_eq_zero_iff.mp (h₁.1 (e.symm x) fun z ↦ ?_),
    fun y hy ↦ e.symm.map_eq_zero_iff.mp (h₁.2 (e.symm y) fun z ↦ ?_)⟩
  · have hp := e.polar_apply (e.symm x) z
    rw [e.apply_symm_apply] at hp; exact hp.symm.trans (hx (e z))
  · have hp := e.polar_apply z (e.symm y)
    rw [e.apply_symm_apply] at hp; exact hp.symm.trans (hy (e z))

/-- Standard split (`+` type) quadratic form on `Fin (2 * k) → ZMod 2`:
`Q^+(x) = ∑ i : Fin k, x (2i) * x (2i + 1)`. -/
def stdPlusZMod2 (k : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * k) → ZMod 2) :=
  ∑ i : Fin k, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
    (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ⟨2 * i.val + 1, by omega⟩

/-- Definitional formula for `QuadraticForm.stdPlusZMod2`. -/
theorem stdPlusZMod2_def (k : ℕ) :
    stdPlusZMod2 k = ∑ i : Fin k, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
      (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ⟨2 * i.val + 1, by omega⟩ := rfl

/-- Evaluating `stdPlusZMod2 k` on `x` yields `∑ i : Fin k, x ⟨2 * i.1, _⟩ * x ⟨2 * i.1 + 1, _⟩`. -/
@[simp, grind =]
theorem stdPlusZMod2_apply {k : ℕ} (x : Fin (2 * k) → ZMod 2) :
    stdPlusZMod2 k x = ∑ i : Fin k, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
  simp [stdPlusZMod2]

/-- Standard non-split (`-` type) quadratic form on `Fin (2 * k + 2) → ZMod 2`:
`Q^-(x) = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + ∑ i : Fin k, x (2i + 2) * x (2i + 3)`. -/
def stdMinusZMod2 (k : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * k + 2) → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨0, by omega⟩ +
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨1, by omega⟩ +
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨1, by omega⟩ ⟨1, by omega⟩ +
  ∑ i : Fin k, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
    (⟨2 * i.val + 2, by omega⟩ : Fin (2 * k + 2)) ⟨2 * i.val + 3, by omega⟩

/-- Definitional formula for `QuadraticForm.stdMinusZMod2`. -/
theorem stdMinusZMod2_def (k : ℕ) :
    stdMinusZMod2 k =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨0, by omega⟩ +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨1, by omega⟩ +
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨1, by omega⟩ ⟨1, by omega⟩ +
      ∑ i : Fin k, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
        (⟨2 * i.val + 2, by omega⟩ : Fin (2 * k + 2)) ⟨2 * i.val + 3, by omega⟩ := rfl

/-- Evaluating `stdMinusZMod2 k` on `x` yields
`x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 + ∑ i : Fin k, x (2i + 2) * x (2i + 3)`. -/
@[simp, grind =]
theorem stdMinusZMod2_apply {k : ℕ} (x : Fin (2 * k + 2) → ZMod 2) :
    stdMinusZMod2 k x =
      x ⟨0, by omega⟩ ^ 2 + x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨1, by omega⟩ ^ 2 +
        ∑ i : Fin k, x ⟨2 * i.val + 2, by omega⟩ * x ⟨2 * i.val + 3, by omega⟩ := by
  simp [stdMinusZMod2, _root_.pow_two]

/-- Standard nondegenerate odd-dimensional quadratic form on `Fin (2 * m + 1) → ZMod 2`:
`Q^{\mathrm{odd}}(x) = x 0 ^ 2 + ∑ i : Fin m, x (2i + 1) * x (2i + 2)`. -/
def stdOddZMod2 (m : ℕ) : QuadraticForm (ZMod 2) (Fin (2 * m + 1) → ZMod 2) :=
  QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨0, by omega⟩ +
  ∑ i : Fin m, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
    (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 1)) ⟨2 * i.val + 2, by omega⟩

/-- Definitional formula for `QuadraticForm.stdOddZMod2`. -/
theorem stdOddZMod2_def (m : ℕ) :
    stdOddZMod2 m =
      QuadraticMap.proj (R := ZMod 2) (A := ZMod 2) ⟨0, by omega⟩ ⟨0, by omega⟩ +
      ∑ i : Fin m, QuadraticMap.proj (R := ZMod 2) (A := ZMod 2)
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m + 1)) ⟨2 * i.val + 2, by omega⟩ := rfl

/-- Evaluating `stdOddZMod2 m` on `x` yields `x 0 ^ 2 + ∑ i : Fin m, x (2i + 1) * x (2i + 2)`. -/
@[simp, grind =]
theorem stdOddZMod2_apply {m : ℕ} (x : Fin (2 * m + 1) → ZMod 2) :
    stdOddZMod2 m x = x ⟨0, by omega⟩ ^ 2 +
      ∑ i : Fin m, x ⟨2 * i.val + 1, by omega⟩ * x ⟨2 * i.val + 2, by omega⟩ := by
  simp [stdOddZMod2, _root_.pow_two]

private def splitTwoHead (n : ℕ) : Fin (n + 2) ≃ Fin 2 ⊕ Fin n where
  toFun j := if hj : j.val < 2 then Sum.inl ⟨j.val, hj⟩ else Sum.inr ⟨j.val - 2, by omega⟩
  invFun s := match s with | Sum.inl a => ⟨a.val, by omega⟩ | Sum.inr b => ⟨b.val + 2, by omega⟩
  left_inv j := by
    dsimp
    split_ifs with hj
    · rfl
    · ext; dsimp; omega
  right_inv s := by
    rcases s with a | b
    · simp [a.isLt]
    · have : ¬ b.val + 2 < 2 := by omega
      simp [this]

private def splitOddHead (m : ℕ) : Fin (2 * m + 1) ≃ Unit ⊕ Fin (2 * m) where
  toFun j := if hj : j.val = 0 then Sum.inl () else Sum.inr ⟨j.val - 1, by omega⟩
  invFun s := match s with | Sum.inl () => ⟨0, by omega⟩ | Sum.inr b => ⟨b.val + 1, by omega⟩
  left_inv j := by
    dsimp
    split_ifs with hj
    · ext; exact hj.symm
    · ext; dsimp; omega
  right_inv s := by rcases s with ⟨⟩ | b <;> simp

private def piEquivProdOfSum {ι₁ ι₂ : Type*} (e : ι₁ ≃ Unit ⊕ ι₂) :
    (ι₁ → ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × (ι₂ → ZMod 2)) where
  toFun x := (x (e.symm (Sum.inl ())), fun j ↦ x (e.symm (Sum.inr j)))
  invFun p i := match e i with | Sum.inl () => p.1 | Sum.inr j => p.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by
    dsimp
    cases h : e i with
    | inl u => rcases u with ⟨⟩; exact congrArg x (e.symm_apply_eq.mpr h.symm)
    | inr j => exact congrArg x (e.symm_apply_eq.mpr h.symm)
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by simp)

private def piEquivProdOfSumFin2 {ι₁ ι₂ : Type*} (e : ι₁ ≃ Fin 2 ⊕ ι₂) :
    (ι₁ → ZMod 2) ≃ₗ[ZMod 2] ((Fin 2 → ZMod 2) × (ι₂ → ZMod 2)) where
  toFun x := (fun a ↦ x (e.symm (Sum.inl a)), fun j ↦ x (e.symm (Sum.inr j)))
  invFun p i := match e i with | Sum.inl a => p.1 a | Sum.inr j => p.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := funext fun i ↦ by
    dsimp
    cases h : e i with
    | inl a => exact congrArg x (e.symm_apply_eq.mpr h.symm)
    | inr j => exact congrArg x (e.symm_apply_eq.mpr h.symm)
  right_inv p := Prod.ext (funext fun a ↦ by simp) (funext fun j ↦ by simp)

private def isometryEquivStdPlusSucc (k : ℕ) :
    (stdPlusZMod2 (k + 1)).IsometryEquiv ((stdPlusZMod2 1).prod (stdPlusZMod2 k)) where
  toLinearEquiv := piEquivProdOfSumFin2 (splitTwoHead (2 * k))
  map_app' x := by
    change stdPlusZMod2 1 _ + stdPlusZMod2 k _ = stdPlusZMod2 (k + 1) x
    rw [stdPlusZMod2_apply, stdPlusZMod2_apply, stdPlusZMod2_apply, Fin.sum_univ_one,
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) (by simp [piEquivProdOfSumFin2, splitTwoHead])
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [piEquivProdOfSumFin2, splitTwoHead, Fin.val_succ]
    exact congrArg₂ (· * ·) (congrArg x (Fin.ext (by dsimp; omega)))
      (congrArg x (Fin.ext (by dsimp; omega)))

private def isometryEquivStdMinusProd (k : ℕ) :
    (stdMinusZMod2 k).IsometryEquiv ((stdMinusZMod2 0).prod (stdPlusZMod2 k)) where
  toLinearEquiv := piEquivProdOfSumFin2 (splitTwoHead (2 * k))
  map_app' x := by
    change stdMinusZMod2 0 _ + stdPlusZMod2 k _ = stdMinusZMod2 k x
    rw [stdMinusZMod2_apply, stdPlusZMod2_apply, stdMinusZMod2_apply, Fin.sum_univ_zero, add_zero]
    refine congrArg₂ (· + ·) (by simp [piEquivProdOfSumFin2, splitTwoHead])
      (Finset.sum_congr rfl fun i _ ↦ by simp [piEquivProdOfSumFin2, splitTwoHead])

private def isometryEquivStdOddProd (m : ℕ) :
    (stdOddZMod2 m).IsometryEquiv
      ((QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).prod (stdPlusZMod2 m)) where
  toLinearEquiv := piEquivProdOfSum (splitOddHead m)
  map_app' x := by
    change QuadraticMap.sq _ + stdPlusZMod2 m _ = stdOddZMod2 m x
    rw [QuadraticMap.sq_apply, stdPlusZMod2_apply, stdOddZMod2_apply, _root_.pow_two]
    refine congrArg₂ (· + ·) (by simp [piEquivProdOfSum, splitOddHead])
      (Finset.sum_congr rfl fun i _ ↦ by simp [piEquivProdOfSum, splitOddHead])

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a; exacts [Or.inl rfl, Or.inr rfl]

/-- Two minus planes over `ZMod 2` sum to two hyperbolic planes:
`(stdMinusZMod2 0).prod (stdMinusZMod2 0) ≅ stdPlusZMod2 2`. -/
theorem equivalent_stdMinusZero_prod_self :
    ((stdMinusZMod2 0).prod (stdMinusZMod2 0)).Equivalent (stdPlusZMod2 2) := by
  let f₀ : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) → (Fin 4 → ZMod 2) := fun p ↦
    ![p.1 0 + p.2 0 + p.2 1, p.1 1 + p.2 0 + p.2 1,
      p.1 0 + p.1 1 + p.2 0, p.1 0 + p.1 1 + p.2 1]
  let g₀ : (Fin 4 → ZMod 2) → (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := fun v ↦
    (![v 0 + v 2 + v 3, v 1 + v 2 + v 3], ![v 0 + v 1 + v 2, v 0 + v 1 + v 3])
  let f : ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := f₀, map_add' := by decide, map_smul' := by decide }
  let g : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
    { toFun := g₀, map_add' := by decide, map_smul' := by decide }
  have hfg : ∀ v, f₀ (g₀ v) = v := by decide
  have hgf : ∀ p, g₀ (f₀ p) = p := by decide
  have hQ : ∀ p, stdPlusZMod2 2 (f₀ p) = stdMinusZMod2 0 p.1 + stdMinusZMod2 0 p.2 := by decide
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
           map_app' := hQ }⟩

/-- Adjoining `QuadraticMap.sq` turns `stdMinusZMod2 0` into `stdOddZMod2 1`. -/
theorem equivalent_sq_prod_stdMinusZero :
    ((QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).prod (stdMinusZMod2 0)).Equivalent
      (stdOddZMod2 1) := by
  let f₀ : (ZMod 2 × (Fin 2 → ZMod 2)) → (Fin 3 → ZMod 2) :=
    fun p ↦ ![p.1 + p.2 0 + p.2 1, p.2 0, p.2 1]
  let g₀ : (Fin 3 → ZMod 2) → (ZMod 2 × (Fin 2 → ZMod 2)) :=
    fun v ↦ (v 0 + v 1 + v 2, ![v 1, v 2])
  let f : (ZMod 2 × (Fin 2 → ZMod 2)) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := f₀, map_add' := by decide, map_smul' := by decide }
  let g : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × (Fin 2 → ZMod 2)) :=
    { toFun := g₀, map_add' := by decide, map_smul' := by decide }
  have hfg : ∀ v, f₀ (g₀ v) = v := by decide
  have hgf : ∀ p, g₀ (f₀ p) = p := by decide
  have hQ : ∀ p, stdOddZMod2 1 (f₀ p) =
      QuadraticMap.sq (R := ZMod 2) p.1 + stdMinusZMod2 0 p.2 := by decide
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
           map_app' := hQ }⟩

private lemma polarBilin_stdPlusZMod2_one_nondegenerate :
    (stdPlusZMod2 1).polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isAlt_polarBilin (stdPlusZMod2 1)).isRefl).mpr
    (by decide : ∀ x : Fin 2 → ZMod 2, (∀ y, polar (stdPlusZMod2 1) x y = 0) → x = 0)

private lemma polarBilin_stdMinusZMod2_zero_nondegenerate :
    (stdMinusZMod2 0).polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (isAlt_polarBilin (stdMinusZMod2 0)).isRefl).mpr
    (by decide : ∀ x : Fin 2 → ZMod 2, (∀ y, polar (stdMinusZMod2 0) x y = 0) → x = 0)

/-- `stdPlusZMod2 k` has nondegenerate polar bilinear form for every `k : ℕ`. -/
theorem polarBilin_stdPlusZMod2_nondegenerate (k : ℕ) :
    (stdPlusZMod2 k).polarBilin.Nondegenerate := by
  induction k with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    exact ⟨fun x _ ↦ Subsingleton.elim x 0, fun y _ ↦ Subsingleton.elim y 0⟩
  | succ k ih =>
    exact polarBilin_nondegenerate_of_isometryEquiv (isometryEquivStdPlusSucc k).symm
      (polarBilin_prod_nondegenerate polarBilin_stdPlusZMod2_one_nondegenerate ih)

/-- `stdMinusZMod2 k` has nondegenerate polar bilinear form for every `k : ℕ`. -/
theorem polarBilin_stdMinusZMod2_nondegenerate (k : ℕ) :
    (stdMinusZMod2 k).polarBilin.Nondegenerate :=
  polarBilin_nondegenerate_of_isometryEquiv (isometryEquivStdMinusProd k).symm
    (polarBilin_prod_nondegenerate polarBilin_stdMinusZMod2_zero_nondegenerate
      (polarBilin_stdPlusZMod2_nondegenerate k))

/-- `stdOddZMod2 m` is nondegenerate (in the sense of `QuadraticMap.Nondegenerate`) for every
`m : ℕ`. -/
theorem nondegenerate_stdOddZMod2 (m : ℕ) : (stdOddZMod2 m).Nondegenerate := by
  let sq0 : QuadraticForm (ZMod 2) (ZMod 2) := QuadraticMap.sq
  let Qp := sq0.prod (stdPlusZMod2 m)
  suffices h : Qp.Nondegenerate from (isometryEquivStdOddProd m).symm.nondegenerate_iff.mp h
  have hker : Qp.polarBilin.ker =
      (LinearMap.ker sq0.polarBilin).prod (LinearMap.ker (stdPlusZMod2 m).polarBilin) := by
    ext ⟨a, x⟩
    simp only [Qp, polarBilin_prod, LinearMap.mem_ker, LinearMap.ext_iff,
      LinearMap.BilinForm.prod_apply, LinearMap.zero_apply, Submodule.mem_prod]
    exact ⟨fun h ↦ ⟨fun b ↦ by simpa using h (b, 0), fun y ↦ by simpa using h (0, y)⟩,
      fun ⟨ha, hx⟩ ⟨b, y⟩ ↦ by rw [ha b, hx y, add_zero]⟩
  have hsq_ker : sq0.polarBilin.ker = ⊤ := by
    ext a; simp only [Submodule.mem_top, iff_true, LinearMap.mem_ker, LinearMap.ext_iff,
      polarBilin_apply_apply, QuadraticMap.polar, sq0, QuadraticMap.sq_apply, LinearMap.zero_apply]
    intro x; ring_nf; simp [CharTwo.two_eq_zero]
  have hplus_ker : (stdPlusZMod2 m).polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot (polarBilin_stdPlusZMod2_nondegenerate m)
  refine ⟨Submodule.eq_bot_iff _ |>.mpr fun ⟨a, x⟩ hrad ↦ ?_, ?_⟩
  · have hmem := Qp.radical_le_ker_polarBilin hrad
    rw [hker, Submodule.mem_prod, hplus_ker, Submodule.mem_bot] at hmem
    have h0 := hrad.1; change sq0 a + stdPlusZMod2 m x = 0 at h0
    rw [show x = 0 from hmem.2, map_zero, add_zero] at h0
    exact Prod.ext (mul_self_eq_zero.mp h0) hmem.2
  · rw [hker, hsq_ker, hplus_ker]
    let heq : ((⊤ : Submodule (ZMod 2) (ZMod 2)).prod
        (⊥ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2))) ≃ₗ[ZMod 2] (ZMod 2) :=
      { toFun := fun p ↦ p.val.1, invFun := fun a ↦ ⟨(a, 0), by simp⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨a, x⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl (by simpa using hx.2.symm))
        right_inv := fun _ ↦ rfl }
    simp [heq.rank_eq]

end ZMod2StandardForms

section ZMod2IsotropicCountAndClassification

private lemma fact_prime_two' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two'

private lemma card_isotropic_prod_stdPlusOne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (Q : QuadraticForm (ZMod 2) V) :
    Fintype.card {p : (Fin 2 → ZMod 2) × V | (stdPlusZMod2 1).prod Q p = 0} =
      2 * Fintype.card {v : V | Q v = 0} + Fintype.card V := by
  classical
  let e : {p : (Fin 2 → ZMod 2) × V | (stdPlusZMod2 1).prod Q p = 0} ≃
      ({u : Fin 2 → ZMod 2 | stdPlusZMod2 1 u = 0} × {v : V | Q v = 0}) ⊕
      ({u : Fin 2 → ZMod 2 | stdPlusZMod2 1 u = 1} × {v : V | Q v = 1}) :=
    { toFun := fun ⟨⟨u, v⟩, h⟩ ↦
        if hu : stdPlusZMod2 1 u = 0 then
          Sum.inl (⟨u, hu⟩, ⟨v, by simpa [QuadraticMap.prod_apply, hu] using h⟩)
        else Sum.inr (⟨u, (zmod2_cases _).resolve_left hu⟩, ⟨v, by
          have hu1 : stdPlusZMod2 1 u = 1 := (zmod2_cases _).resolve_left hu
          rcases zmod2_cases (Q v) with hv | hv
          · exfalso; simp [QuadraticMap.prod_apply, hu1, hv] at h
          · exact hv⟩)
      invFun := fun s ↦ match s with
        | Sum.inl (u, v) => ⟨(u.val, v.val), (by
            dsimp; rw [QuadraticMap.prod_apply, u.property, v.property, add_zero])⟩
        | Sum.inr (u, v) => ⟨(u.val, v.val), (by
            dsimp; rw [QuadraticMap.prod_apply, u.property, v.property]; decide)⟩
      left_inv := fun ⟨⟨u, v⟩, _⟩ ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ <;> dsimp
        · split_ifs with h' <;> [rfl; exact absurd hu h']
        · split_ifs with h' <;> [exact absurd (hu.symm.trans h') (by decide); rfl] }
  have hp0 : Fintype.card {u : Fin 2 → ZMod 2 | stdPlusZMod2 1 u = 0} = 3 := by decide
  have hp1 : Fintype.card {u : Fin 2 → ZMod 2 | stdPlusZMod2 1 u = 1} = 1 := by decide
  have hsum : Fintype.card {v : V | Q v = 0} + Fintype.card {v : V | Q v = 1} = Fintype.card V := by
    have heqv : V ≃ {v : V | Q v = 0} ⊕ {v : V | Q v = 1} :=
      { toFun := fun v ↦ if hv : Q v = 0 then Sum.inl ⟨v, hv⟩
          else Sum.inr ⟨v, (zmod2_cases _).resolve_left hv⟩
        invFun := fun s ↦ match s with | Sum.inl v => v.val | Sum.inr v => v.val
        left_inv := fun v ↦ by dsimp; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨v, hv⟩ | ⟨v, hv⟩ <;> dsimp
          · split_ifs with h' <;> [rfl; exact absurd hv h']
          · split_ifs with h' <;> [exact absurd (hv.symm.trans h') (by decide); rfl] }
    rw [Fintype.card_congr heqv, Fintype.card_sum]
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hp0, hp1]
  omega

/-- For `k = 0`, `stdPlusZMod2 0` has `1` isotropic vector (the zero vector). -/
theorem card_isotropic_stdPlusZMod2_zero :
    Fintype.card {v : Fin 0 → ZMod 2 | stdPlusZMod2 0 v = 0} = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨0, map_zero _⟩, fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩

/-- Doubled isotropic-vector count for `stdPlusZMod2 k`, valid for every `k : ℕ`:
`2 * |{v | stdPlusZMod2 k v = 0}| = 2 ^ (2 * k) + 2 ^ k`. -/
theorem two_mul_card_isotropic_stdPlusZMod2 (k : ℕ) :
    2 * Fintype.card {v : Fin (2 * k) → ZMod 2 | stdPlusZMod2 k v = 0} =
      2 ^ (2 * k) + 2 ^ k := by
  induction k with
  | zero => rw [card_isotropic_stdPlusZMod2_zero]; norm_num
  | succ k ih =>
    have heqv := isometryEquivStdPlusSucc k
    have hcard : Fintype.card {v : Fin (2 * (k + 1)) → ZMod 2 | stdPlusZMod2 (k + 1) v = 0} =
        Fintype.card {p : (Fin 2 → ZMod 2) × (Fin (2 * k) → ZMod 2) |
          (stdPlusZMod2 1).prod (stdPlusZMod2 k) p = 0} :=
      Fintype.card_congr (heqv.toEquiv.subtypeEquiv fun x ↦
        Iff.of_eq (congrArg (· = 0) (heqv.map_app x).symm))
    rw [hcard, card_isotropic_prod_stdPlusOne]
    have hV : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by simp
    have h1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by rw [mul_add, mul_one, pow_add]; ring
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

/-- Exact isotropic-vector count of `stdPlusZMod2 k` for `1 ≤ k`:
`Fintype.card {v | stdPlusZMod2 k v = 0} = 2 ^ (2 * k - 1) + 2 ^ (k - 1)`. -/
theorem card_isotropic_stdPlusZMod2 (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card {v : Fin (2 * k) → ZMod 2 | stdPlusZMod2 k v = 0} =
      2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  have h2 := two_mul_card_isotropic_stdPlusZMod2 k
  have hp1 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  omega

/-- Exact isotropic-vector count of `stdMinusZMod2 k` for every `k : ℕ`:
`Fintype.card {v | stdMinusZMod2 k v = 0} = 2 ^ (2 * k + 1) - 2 ^ k`. -/
theorem card_isotropic_stdMinusZMod2 (k : ℕ) :
    Fintype.card {v : Fin (2 * k + 2) → ZMod 2 | stdMinusZMod2 k v = 0} =
      2 ^ (2 * k + 1) - 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    let e := (isometryEquivStdMinusProd (k + 1)).trans
      (((IsometryEquiv.refl (stdMinusZMod2 0)).prod (isometryEquivStdPlusSucc k)).trans
      ((IsometryEquiv.prodLeftComm (stdMinusZMod2 0) (stdPlusZMod2 1) (stdPlusZMod2 k)).trans
      ((IsometryEquiv.refl (stdPlusZMod2 1)).prod (isometryEquivStdMinusProd k).symm)))
    have hcard : Fintype.card {v : Fin (2 * (k + 1) + 2) → ZMod 2 | stdMinusZMod2 (k + 1) v = 0} =
        Fintype.card {p : (Fin 2 → ZMod 2) × (Fin (2 * k + 2) → ZMod 2) |
          (stdPlusZMod2 1).prod (stdMinusZMod2 k) p = 0} :=
      Fintype.card_congr (e.toEquiv.subtypeEquiv fun x ↦
        Iff.of_eq (congrArg (· = 0) (e.map_app x).symm))
    rw [hcard, card_isotropic_prod_stdPlusOne, ih]
    have hV : Fintype.card (Fin (2 * k + 2) → ZMod 2) = 2 ^ (2 * k + 2) := by simp
    have hle : 2 ^ k ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 2) + 2 ^ (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ, mul_two]
    have hp2 : 2 ^ (2 * k + 2) = 2 * 2 ^ (2 * k + 1) := by rw [pow_succ']
    have hp3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    omega

/-- Exact isotropic-vector count of `stdOddZMod2 m` for every `m : ℕ`:
`Fintype.card {v | stdOddZMod2 m v = 0} = 2 ^ (2 * m)`. -/
theorem card_isotropic_stdOddZMod2 (m : ℕ) :
    Fintype.card {v : Fin (2 * m + 1) → ZMod 2 | stdOddZMod2 m v = 0} = 2 ^ (2 * m) := by
  let e := isometryEquivStdOddProd m
  have hcard : Fintype.card {v : Fin (2 * m + 1) → ZMod 2 | stdOddZMod2 m v = 0} =
      Fintype.card {p : ZMod 2 × (Fin (2 * m) → ZMod 2) |
        ((QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).prod (stdPlusZMod2 m)) p = 0} :=
    Fintype.card_congr (e.toEquiv.subtypeEquiv fun x ↦
      Iff.of_eq (congrArg (· = 0) (e.map_app x).symm))
  have h00 : (0 : ZMod 2) * 0 + 0 = 0 := rfl; have h11 : (1 : ZMod 2) * 1 + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) * 0 + 1 ≠ 0 := by decide
  have h10 : (1 : ZMod 2) * 1 + 0 ≠ 0 := by decide
  let heqv : {p : ZMod 2 × (Fin (2 * m) → ZMod 2) |
      ((QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)).prod (stdPlusZMod2 m)) p = 0} ≃
      (Fin (2 * m) → ZMod 2) :=
    { toFun := fun p ↦ p.val.2
      invFun := fun y ↦ ⟨(stdPlusZMod2 m y, y), by
        dsimp; rw [QuadraticMap.prod_apply, QuadraticMap.sq_apply]
        rcases zmod2_cases (stdPlusZMod2 m y) with h | h <;> rw [h] <;> [exact h00; exact h11]⟩
      left_inv := fun ⟨⟨z, y⟩, hz⟩ ↦ Subtype.ext <| Prod.ext (by
        dsimp at hz; rw [QuadraticMap.prod_apply, QuadraticMap.sq_apply] at hz
        rcases zmod2_cases z with h | h <;> rcases zmod2_cases (stdPlusZMod2 m y) with h' | h'
        · exact h'.trans h.symm
        · rw [h, h'] at hz; exact absurd hz h01
        · rw [h, h'] at hz; exact absurd hz h10
        · exact h'.trans h.symm) rfl
      right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_congr heqv]; simp

private lemma not_plus_card_eq_minus_card (m : ℕ) :
    2 ^ (2 * m + 1) + 2 ^ m ≠ 2 ^ (2 * m + 1) - 2 ^ m := by
  have hpow : 0 < 2 ^ m := by positivity
  have hle : 2 ^ m ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Plus-type and minus-type standard quadratic forms of the same positive even dimension `2k + 2`
over `ZMod 2` admit no isometric equivalence between them. -/
theorem isEmpty_isometryEquiv_stdPlusZMod2_stdMinusZMod2 (k : ℕ) :
    IsEmpty ((stdPlusZMod2 (k + 1)).IsometryEquiv (stdMinusZMod2 k)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : Fintype.card {v : Fin (2 * (k + 1)) → ZMod 2 | stdPlusZMod2 (k + 1) v = 0} =
      Fintype.card {v : Fin (2 * k + 2) → ZMod 2 | stdMinusZMod2 k v = 0} :=
    Fintype.card_congr (e.toEquiv.subtypeEquiv fun x ↦
      Iff.of_eq (congrArg (· = 0) (e.map_app x).symm))
  rw [card_isotropic_stdPlusZMod2 (k + 1) (by omega), card_isotropic_stdMinusZMod2 k] at hcard
  simp only [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel] at hcard
  exact not_plus_card_eq_minus_card k hcard

/-- Plus-type and minus-type standard forms of dimension `2k + 2` over `ZMod 2` are not
equivalent. -/
theorem not_equivalent_stdPlusZMod2_stdMinusZMod2 (k : ℕ) :
    ¬ (stdPlusZMod2 (k + 1)).Equivalent (stdMinusZMod2 k) :=
  fun ⟨e⟩ ↦ (isEmpty_isometryEquiv_stdPlusZMod2_stdMinusZMod2 k).false e

private lemma equivalent_finTwo_of_polarBilin_nondegenerate {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) (hdim : Module.finrank (ZMod 2) V = 2) :
    Q.Equivalent (stdPlusZMod2 1) ∨ Q.Equivalent (stdMinusZMod2 0) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.zero_lt_two)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ : ∃ y : V, Q.polarBilin x y ≠ 0 := by
    by_contra h; push Not at h; exact hx (hQ.1 x h)
  have hBxy : Q.polarBilin x y = 1 := (zmod2_cases (Q.polarBilin x y)).elim (absurd · hy) id
  have buildPlane : ∀ (e f : V), Q.polarBilin e f = 1 →
      ((Q e = 0 ∧ Q f = 0) → Q.Equivalent (stdPlusZMod2 1)) ∧
      ((Q e = 1 ∧ Q f = 1) → Q.Equivalent (stdMinusZMod2 0)) := by
    intro e f hef
    have hli : LinearIndependent (ZMod 2) ![e, f] :=
      LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one (isAlt_polarBilin Q)
        (by rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]; exact hef)
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hb0 : b 0 = e := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hb1 : b 1 = f := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    let eqv : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] V :=
      { toFun := fun v ↦ v 0 • e + v 1 • f, invFun := fun v ↦ ![b.repr v 0, b.repr v 1]
        map_add' := fun u v ↦ by simp [add_smul]; abel
        map_smul' := fun r v ↦ by simp [smul_add, smul_smul]
        left_inv := fun v ↦ by
          have hv : v 0 • e + v 1 • f = v 0 • b 0 + v 1 • b 1 := by rw [hb0, hb1]
          ext i; fin_cases i <;> simp [hv, b.repr_self]
        right_inv := fun v ↦ by
          have hv := b.sum_repr v; rw [Fin.sum_univ_two, hb0, hb1] at hv; simpa using hv }
    have eval_eq (x₀ x₁ : ZMod 2) :
        Q (x₀ • e + x₁ • f) = Q e * x₀ ^ 2 + x₀ * x₁ + Q f * x₁ ^ 2 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
        polar_smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← polarBilin_apply_apply, hef, mul_one, ← _root_.pow_two, ← _root_.pow_two]; ring
    refine ⟨fun ⟨hQe, hQf⟩ ↦ ⟨⟨eqv.symm, fun v ↦ ?_⟩⟩,
        fun ⟨hQe, hQf⟩ ↦ ⟨⟨eqv.symm, fun v ↦ ?_⟩⟩⟩
    · rw [← congrArg Q (eqv.apply_symm_apply v)]
      have h3 := eval_eq (eqv.symm v 0) (eqv.symm v 1)
      rw [hQe, hQf, zero_mul, zero_mul, zero_add, add_zero] at h3
      change stdPlusZMod2 1 (eqv.symm v) = Q (eqv (eqv.symm v))
      rw [stdPlusZMod2_apply, Fin.sum_univ_one]; simpa [eqv] using h3.symm
    · rw [← congrArg Q (eqv.apply_symm_apply v)]
      have h3 := eval_eq (eqv.symm v 0) (eqv.symm v 1)
      rw [hQe, hQf, one_mul, one_mul] at h3
      change stdMinusZMod2 0 (eqv.symm v) = Q (eqv (eqv.symm v))
      rw [stdMinusZMod2_apply, Fin.sum_univ_zero, add_zero]; simpa [eqv] using h3.symm
  rcases zmod2_cases (Q x) with hQx | hQx <;> rcases zmod2_cases (Q y) with hQy | hQy
  · exact Or.inl ((buildPlane x y hBxy).1 ⟨hQx, hQy⟩)
  · have hQxy : Q (x + y) = 0 := by
      rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hQx, hQy, hBxy]; decide
    exact Or.inl ((buildPlane x (x + y) (by rw [map_add, isAlt_polarBilin Q x, hBxy, zero_add])).1
      ⟨hQx, hQxy⟩)
  · have hQxy : Q (x + y) = 0 := by
      rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hQx, hQy, hBxy]; decide
    exact Or.inl ((buildPlane (x + y) y
      (by rw [map_add, LinearMap.add_apply, hBxy, isAlt_polarBilin Q y, add_zero])).1 ⟨hQxy, hQy⟩)
  · exact Or.inr ((buildPlane x y hBxy).2 ⟨hQx, hQy⟩)

private lemma exists_equivalent_stdPlus_or_stdMinus_aux (k : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
      {Q : QuadraticForm (ZMod 2) V},
      Q.polarBilin.Nondegenerate → Module.finrank (ZMod 2) V = 2 * k →
      Q.Equivalent (stdPlusZMod2 k) ∨ (1 ≤ k ∧ Q.Equivalent (stdMinusZMod2 (k - 1))) := by
  induction k with
  | zero =>
    intro V _ _ _ Q _ hdim; left
    have : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    let e : V ≃ₗ[ZMod 2] (Fin (2 * 0) → ZMod 2) := LinearEquiv.ofSubsingleton V _
    refine ⟨{ toLinearEquiv := e, map_app' := fun x ↦ ?_ }⟩
    change stdPlusZMod2 0 (e x) = Q x
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  | succ k ih =>
    intro V _ _ _ Q hQ hdim
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
    obtain ⟨x₀, y₀, _, hPU_compl, hP_nd, hU_nd, hU_dim⟩ :=
      exists_symplectic_plane_splitting_of_charTwo hQ
    let P := Submodule.span (ZMod 2) {x₀, y₀}
    let U := LinearMap.BilinForm.orthogonal Q.polarBilin P
    have hU_dim' : Module.finrank (ZMod 2) U = 2 * k := by
      change Module.finrank (ZMod 2) U + 2 = Module.finrank (ZMod 2) V at hU_dim
      rw [hdim] at hU_dim; omega
    have hP_dim : Module.finrank (ZMod 2) P = 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P U
      rw [hPU_compl.sup_eq_top, hPU_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
      rw [hdim, hU_dim'] at h1; omega
    have hsplit : Q.Equivalent ((Q.restrict P).prod (Q.restrict U)) :=
      ⟨(IsometryEquiv.prodRestrictOrthogonal Q P hPU_compl).symm⟩
    rcases equivalent_finTwo_of_polarBilin_nondegenerate hP_nd hP_dim with hP | hP
    · rcases ih hU_nd hU_dim' with hU | ⟨_, hU⟩
      · exact Or.inl (hsplit.trans ((hP.prod hU).trans ⟨(isometryEquivStdPlusSucc k).symm⟩))
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hU ⊢
        refine Or.inr ⟨by omega, ?_⟩
        exact (hsplit.trans (hP.prod (hU.trans ⟨isometryEquivStdMinusProd m⟩))).trans
          (Equivalent.trans ⟨IsometryEquiv.prodLeftComm _ _ _⟩
          (((Equivalent.refl _).prod ⟨(isometryEquivStdPlusSucc m).symm⟩).trans
          ⟨(isometryEquivStdMinusProd (m + 1)).symm⟩))
    · rcases ih hU_nd hU_dim' with hU | ⟨_, hU⟩
      · exact Or.inr
          ⟨by omega, hsplit.trans ((hP.prod hU).trans ⟨(isometryEquivStdMinusProd k).symm⟩)⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hU
        have h2a := (isometryEquivStdPlusSucc 1).prod (IsometryEquiv.refl (stdPlusZMod2 m))
        have h2b := IsometryEquiv.prodAssoc (stdPlusZMod2 1) (stdPlusZMod2 1) (stdPlusZMod2 m)
        have h2c := (IsometryEquiv.refl (stdPlusZMod2 1)).prod (isometryEquivStdPlusSucc m).symm
        exact Or.inl <| (hsplit.trans (hP.prod (hU.trans ⟨isometryEquivStdMinusProd m⟩))).trans
          (Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
          ((equivalent_stdMinusZero_prod_self.prod (Equivalent.refl _)).trans
          ⟨h2a.trans (h2b.trans (h2c.trans (isometryEquivStdPlusSucc (m + 1)).symm))⟩))

/-- **Classification of polar-nondegenerate `ZMod 2` quadratic forms**: every finite-dimensional
quadratic space `(V, Q)` over `ZMod 2` with `Q.polarBilin.Nondegenerate` has even dimension `2 * k`
and is equivalent to `stdPlusZMod2 k` or (when `1 ≤ k`) `stdMinusZMod2 (k - 1)`. -/
theorem exists_equivalent_stdPlusZMod2_or_stdMinusZMod2_of_polarBilin_nondegenerate {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate) :
    ∃ k : ℕ, Module.finrank (ZMod 2) V = 2 * k ∧
      (Q.Equivalent (stdPlusZMod2 k) ∨ (1 ≤ k ∧ Q.Equivalent (stdMinusZMod2 (k - 1)))) := by
  obtain ⟨k, hk⟩ := even_finrank_of_polarBilin_nondegenerate hQ
  have h2k : Module.finrank (ZMod 2) V = 2 * k := by omega
  exact ⟨k, h2k, exists_equivalent_stdPlus_or_stdMinus_aux k hQ h2k⟩

private lemma natCard_isotropic_eq_of_equivalent {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂] {Q₁ : QuadraticForm (ZMod 2) V₁}
    {Q₂ : QuadraticForm (ZMod 2) V₂} (h : Q₁.Equivalent Q₂) :
    Nat.card {v : V₁ | Q₁ v = 0} = Nat.card {v : V₂ | Q₂ v = 0} := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x ↦
    Iff.of_eq (congrArg (· = 0) (e.map_app x).symm))

/-- A `ZMod 2` quadratic space `(V, Q)` of dimension `2 * k` (`1 ≤ k`) with nondegenerate polar
form is equivalent to `stdPlusZMod2 k` if and only if it has `2 ^ (2 * k - 1) + 2 ^ (k - 1)`
isotropic vectors. -/
theorem equivalent_stdPlusZMod2_iff_natCard_isotropic_eq {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank (ZMod 2) V = 2 * k) :
    Q.Equivalent (stdPlusZMod2 k) ↔
      Nat.card {v : V | Q v = 0} = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  refine ⟨fun h ↦ by rw [natCard_isotropic_eq_of_equivalent h, Nat.card_eq_fintype_card,
    card_isotropic_stdPlusZMod2 k hk], fun hcard ↦ ?_⟩
  rcases exists_equivalent_stdPlus_or_stdMinus_aux k hQ hdim with h | ⟨_, h⟩
  · exact h
  · exfalso; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h
    rw [natCard_isotropic_eq_of_equivalent h, Nat.card_eq_fintype_card,
      card_isotropic_stdMinusZMod2 m] at hcard
    simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel] at hcard
    exact not_plus_card_eq_minus_card m hcard.symm

/-- A `ZMod 2` quadratic space `(V, Q)` of dimension `2 * k` (`1 ≤ k`) with nondegenerate polar
form is equivalent to `stdMinusZMod2 (k - 1)` if and only if it has
`2 ^ (2 * k - 1) - 2 ^ (k - 1)` isotropic vectors. -/
theorem equivalent_stdMinusZMod2_iff_natCard_isotropic_eq {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.polarBilin.Nondegenerate) {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank (ZMod 2) V = 2 * k) :
    Q.Equivalent (stdMinusZMod2 (k - 1)) ↔
      Nat.card {v : V | Q v = 0} = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]; simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  refine ⟨fun h ↦ by rw [natCard_isotropic_eq_of_equivalent h, Nat.card_eq_fintype_card,
    card_isotropic_stdMinusZMod2 m], fun hcard ↦ ?_⟩
  rcases exists_equivalent_stdPlus_or_stdMinus_aux (m + 1) hQ hdim with h | ⟨_, h⟩
  · exfalso
    rw [natCard_isotropic_eq_of_equivalent h, Nat.card_eq_fintype_card,
      card_isotropic_stdPlusZMod2 (m + 1) hk] at hcard
    simp only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel] at hcard
    exact not_plus_card_eq_minus_card m hcard
  · rwa [Nat.add_sub_cancel] at h

/-- For a nondegenerate finite-dimensional `ZMod 2` quadratic form `Q`, `Q.polarBilin` is
nondegenerate if and only if `Module.finrank (ZMod 2) V` is even. -/
theorem polarBilin_nondegenerate_iff_even_finrank_of_nondegenerate {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    (hQ : Q.Nondegenerate) :
    Q.polarBilin.Nondegenerate ↔ Even (Module.finrank (ZMod 2) V) := by
  refine ⟨even_finrank_of_polarBilin_nondegenerate, fun heven ↦ ?_⟩
  have hB_alt := isAlt_polarBilin Q
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB_alt.isRefl).mpr fun x hx ↦ ?_
  have hker_le : Module.finrank (ZMod 2) Q.polarBilin.ker ≤ 1 := by
    have hr := hQ.rank_rad_polar_le
    rwa [← Module.finrank_eq_rank, ← Nat.cast_one, Nat.cast_le] at hr
  by_contra hx0
  have hker_dim : Module.finrank (ZMod 2) Q.polarBilin.ker = 1 := by
    have hpos : 0 < Module.finrank (ZMod 2) Q.polarBilin.ker :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x, LinearMap.mem_ker.mpr (LinearMap.ext hx)⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩
    omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Q.polarBilin.ker
  have hW_nd : (Q.restrict W).polarBilin.Nondegenerate := by
    rw [show (Q.restrict W).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin W from
      LinearMap.BilinForm.ext fun _ _ ↦ rfl]
    exact LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker hB_alt.isRefl hW.symm
  have hW_even := even_finrank_of_polarBilin_nondegenerate hW_nd
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q.polarBilin.ker W
  rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hker_dim] at hsum
  obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hW_even; omega

/-- **Complete classification of finite-dimensional nondegenerate `ZMod 2` quadratic forms**:
every finite-dimensional quadratic space `(V, Q)` over `ZMod 2` with `Q.Nondegenerate` is
equivalent either (in even dimension `2 * k`) to `stdPlusZMod2 k` or `stdMinusZMod2 (k - 1)`
(exclusively, determined by the isotropic-vector count), or (in odd dimension `2 * m + 1`) to
`stdOddZMod2 m`. -/
theorem classification_of_nondegenerate_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (hQ : Q.Nondegenerate) :
    (∃ k : ℕ, Module.finrank (ZMod 2) V = 2 * k ∧
      ((Q.Equivalent (stdPlusZMod2 k) ∧
        Nat.card {v : V | Q v = 0} = if k = 0 then 1 else 2 ^ (2 * k - 1) + 2 ^ (k - 1)) ∨
       (1 ≤ k ∧ Q.Equivalent (stdMinusZMod2 (k - 1)) ∧
        Nat.card {v : V | Q v = 0} = 2 ^ (2 * k - 1) - 2 ^ (k - 1)))) ∨
    (∃ m : ℕ, Module.finrank (ZMod 2) V = 2 * m + 1 ∧ Q.Equivalent (stdOddZMod2 m) ∧
      Nat.card {v : V | Q v = 0} = 2 ^ (2 * m)) := by
  by_cases heven : Even (Module.finrank (ZMod 2) V)
  · left
    have hQp := (polarBilin_nondegenerate_iff_even_finrank_of_nondegenerate hQ).mpr heven
    obtain ⟨k, hk, h_or⟩ :=
      exists_equivalent_stdPlusZMod2_or_stdMinusZMod2_of_polarBilin_nondegenerate hQp
    refine ⟨k, hk, ?_⟩
    rcases h_or with hplus | ⟨hk1, hminus⟩
    · refine Or.inl ⟨hplus, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]
        rw [natCard_isotropic_eq_of_equivalent hplus, Nat.card_eq_fintype_card,
          card_isotropic_stdPlusZMod2_zero]
      · simp only [hk0, ↓reduceIte]
        exact (equivalent_stdPlusZMod2_iff_natCard_isotropic_eq hQp (by omega) hk).mp hplus
    · exact Or.inr ⟨hk1, hminus,
        (equivalent_stdMinusZMod2_iff_natCard_isotropic_eq hQp hk1 hk).mp hminus⟩
  · right; obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
    have hker_le : Module.finrank (ZMod 2) Q.polarBilin.ker ≤ 1 := by
      have hr := hQ.rank_rad_polar_le
      rwa [← Module.finrank_eq_rank, ← Nat.cast_one, Nat.cast_le] at hr
    have hker_ne_bot : Q.polarBilin.ker ≠ ⊥ := fun hbot ↦ heven <|
      even_finrank_of_polarBilin_nondegenerate
        ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft (isAlt_polarBilin Q).isRefl).mpr
          (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hbot))
    obtain ⟨z, hz_ker, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hQz : Q z = 1 := (zmod2_cases (Q z)).elim (fun h0 ↦ absurd (by
      have hmem : z ∈ Q.radical := ⟨h0, LinearMap.mem_ker.mp hz_ker⟩
      rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hmem) hz0) id
    have hker_dim : Module.finrank (ZMod 2) Q.polarBilin.ker = 1 := by
      have hpos : 0 < Module.finrank (ZMod 2) Q.polarBilin.ker :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨z, hz_ker⟩, fun h ↦ hz0 (congrArg Subtype.val h)⟩
      omega
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl Q.polarBilin.ker
    have hW_nd : (Q.restrict W).polarBilin.Nondegenerate := by
      rw [show (Q.restrict W).polarBilin = LinearMap.BilinForm.restrict Q.polarBilin W from
        LinearMap.BilinForm.ext fun _ _ ↦ rfl]
      exact LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker
        (isAlt_polarBilin Q).isRefl hW.symm
    have hW_dim : Module.finrank (ZMod 2) W = 2 * m := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Q.polarBilin.ker W
      rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hker_dim] at hsum; omega
    have hsplit : Q.Equivalent ((Q.restrict Q.polarBilin.ker).prod (Q.restrict W)) := by
      let eqv := Q.polarBilin.ker.prodEquivOfIsCompl W hW
      refine ⟨{ toLinearEquiv := eqv.symm, map_app' := fun x ↦ ?_ }⟩
      obtain ⟨p, rfl⟩ := eqv.surjective x
      change ((Q.restrict Q.polarBilin.ker).prod (Q.restrict W)) (eqv.symm (eqv p)) = Q (eqv p)
      rw [eqv.symm_apply_apply]; change Q p.1.val + Q p.2.val = Q (p.1.val + p.2.val)
      have hkp : Q.polarBilin p.1.val p.2.val = 0 := by rw [LinearMap.mem_ker.mp p.1.property]; rfl
      rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, hkp, add_zero]
    have hker_eq_sq : (Q.restrict Q.polarBilin.ker).Equivalent
        (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) := by
      have hspan : ZMod 2 ∙ (⟨z, hz_ker⟩ : Q.polarBilin.ker) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton (fun h ↦ hz0 (congrArg Subtype.val h)), hker_dim]
      let f := LinearMap.toSpanSingleton (ZMod 2) Q.polarBilin.ker ⟨z, hz_ker⟩
      have hf_bij : Function.Bijective f :=
        ⟨fun a b hab ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
            simpa [f, sub_smul, sub_eq_zero] using congrArg Subtype.val hab)).resolve_right hz0),
          fun y ↦ Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)⟩
      let eqv := LinearEquiv.ofBijective f hf_bij
      refine ⟨{ toLinearEquiv := eqv.symm, map_app' := fun y ↦ ?_ }⟩
      obtain ⟨a, rfl⟩ := eqv.surjective y
      change QuadraticMap.sq (eqv.symm (eqv a)) = (Q.restrict Q.polarBilin.ker) (eqv a)
      rw [eqv.symm_apply_apply]; change a * a = Q (a • z)
      rw [QuadraticMap.map_smul, hQz, smul_eq_mul, mul_one]
    have hQ_odd : Q.Equivalent (stdOddZMod2 m) := by
      rcases exists_equivalent_stdPlus_or_stdMinus_aux m hW_nd hW_dim with hW_plus | ⟨_, hW_minus⟩
      · exact hsplit.trans ((hker_eq_sq.prod hW_plus).trans ⟨(isometryEquivStdOddProd m).symm⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hW_minus
        let sq0 : QuadraticForm (ZMod 2) (ZMod 2) := QuadraticMap.sq
        have ha := IsometryEquiv.prodAssoc sq0 (stdPlusZMod2 1) (stdPlusZMod2 j)
        have hb := (IsometryEquiv.refl sq0).prod (isometryEquivStdPlusSucc j).symm
        exact (hsplit.trans (hker_eq_sq.prod (hW_minus.trans ⟨isometryEquivStdMinusProd j⟩))).trans
          (Equivalent.trans ⟨(IsometryEquiv.prodAssoc _ _ _).symm⟩
          ((equivalent_sq_prod_stdMinusZero.prod (Equivalent.refl _)).trans
          (Equivalent.trans ⟨(isometryEquivStdOddProd 1).prod (IsometryEquiv.refl (stdPlusZMod2 j))⟩
          (Equivalent.trans ⟨ha.trans hb⟩ ⟨(isometryEquivStdOddProd (j + 1)).symm⟩))))
    exact ⟨m, hm, hQ_odd, by
      rw [natCard_isotropic_eq_of_equivalent hQ_odd, Nat.card_eq_fintype_card,
        card_isotropic_stdOddZMod2 m]⟩

end ZMod2IsotropicCountAndClassification

section ZMod2ReflectionLaws

private lemma fact_prime_two'' : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two''

private lemma eq_one_of_invertible_zmod2 (a : ZMod 2) [Invertible a] : a = 1 := by
  have hne : a ≠ 0 := (isUnit_of_invertible a).ne_zero
  fin_cases a; exacts [absurd rfl hne, rfl]

private lemma eq_one_of_ne_zero_zmod2 {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a; exacts [absurd rfl h, rfl]

private lemma reflectionOrthogonal_zmod2_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (v : V) [Invertible (Q v)] (y : V) :
    (reflectionOrthogonal Q v : V ≃ₗ[ZMod 2] V) y = y + Q.polarBilin v y • v := by
  have hinv : ⅟(Q v) = 1 := invOf_eq_right_inv (by rw [eq_one_of_invertible_zmod2 (Q v), mul_one])
  rw [coe_reflectionOrthogonal, reflection_apply, sub_vec_eq_add_zmod2,
    polarBilin_apply_apply, hinv, one_mul]

/-- Over `ZMod 2`, every orthogonal transvection `reflectionOrthogonal Q v` along a vector `v`
with `Q v = 1` (i.e. `[Invertible (Q v)]`) has exact order `2` whenever `Q.polarBilin` is
nondegenerate. -/
theorem orderOf_reflectionOrthogonal_of_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    (v : V) [Invertible (Q v)] : orderOf (reflectionOrthogonal Q v) = 2 := by
  have hne : reflectionOrthogonal Q v ≠ 1 := by
    intro h1
    have hv0 : v ≠ 0 := fun hv ↦ (isUnit_of_invertible (Q v)).ne_zero (by rw [hv, map_zero])
    obtain ⟨w, hw⟩ : ∃ w : V, Q.polarBilin v w ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (hQ.1 v h)
    have happ := congrArg (fun g : orthogonalGroup Q ↦ (g : V ≃ₗ[ZMod 2] V) w) h1
    rw [reflectionOrthogonal_zmod2_apply, eq_one_of_ne_zero_zmod2 hw, one_smul] at happ
    exact hv0 (by
      have := congrArg (w + ·) (show w + v = w from happ)
      simpa [← add_assoc, add_self_vec_zmod2 w] using this)
  exact orderOf_eq_prime (by rw [_root_.sq, reflectionOrthogonal_mul_self]) hne

/-- Over `ZMod 2`, when `Q.polarBilin` is nondegenerate, orthogonal transvections are uniquely
determined by their center vectors: `reflectionOrthogonal Q v = reflectionOrthogonal Q u ↔ v = u`.
-/
theorem reflectionOrthogonal_eq_iff_of_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    (v u : V) [Invertible (Q v)] [Invertible (Q u)] :
    reflectionOrthogonal Q v = reflectionOrthogonal Q u ↔ v = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; congr 1; exact Subsingleton.elim _ _⟩
  have hv0 : v ≠ 0 := fun hv ↦ (isUnit_of_invertible (Q v)).ne_zero (by rw [hv, map_zero])
  obtain ⟨w, hw⟩ : ∃ w : V, Q.polarBilin v w ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (hQ.1 v hc)
  have happ := congrArg (fun g : orthogonalGroup Q ↦ (g : V ≃ₗ[ZMod 2] V) w) h
  rw [reflectionOrthogonal_zmod2_apply, reflectionOrthogonal_zmod2_apply,
    eq_one_of_ne_zero_zmod2 hw, one_smul] at happ
  have hveq : v = Q.polarBilin u w • u := add_left_cancel happ
  have hc0 : Q.polarBilin u w ≠ 0 := fun hc ↦ hv0 (by rw [hveq, hc, zero_smul])
  rw [hveq, eq_one_of_ne_zero_zmod2 hc0, one_smul]

/-- Over `ZMod 2`, two orthogonal transvections `reflectionOrthogonal Q v` and
`reflectionOrthogonal Q u` commute if and only if `Q.polarBilin v u = 0`. -/
theorem commute_reflectionOrthogonal_iff_of_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (v u : V) [Invertible (Q v)] [Invertible (Q u)] :
    Commute (reflectionOrthogonal Q v) (reflectionOrthogonal Q u) ↔ Q.polarBilin v u = 0 := by
  constructor
  · intro hcomm; by_contra hB
    have hB1 : Q.polarBilin v u = 1 := eq_one_of_ne_zero_zmod2 hB
    have hB1' : Q.polarBilin u v = 1 := by
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]; exact hB1
    have happ := congrArg (fun g : orthogonalGroup Q ↦ (g : V ≃ₗ[ZMod 2] V) v) hcomm.eq
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, reflectionOrthogonal_zmod2_apply] at happ
    rw [isAlt_polarBilin Q v, zero_smul, add_zero, hB1', one_smul, map_add,
      isAlt_polarBilin Q v, hB1, zero_add, one_smul,
      add_right_comm v u v, add_self_vec_zmod2 v, zero_add] at happ
    have hv0 : v = 0 := by
      simpa [add_assoc, add_self_vec_zmod2 u] using congrArg (· + u) happ.symm
    exact (isUnit_of_invertible (Q v)).ne_zero (by rw [hv0, map_zero])
  · intro hB
    have hB' : Q.polarBilin u v = 0 := by
      rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply]; exact hB
    refine Subtype.ext <| LinearEquiv.ext fun y ↦ ?_
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, reflectionOrthogonal_zmod2_apply,
      map_add, map_smul, hB, hB', zero_smul, add_zero]
    rw [add_assoc, add_assoc, add_comm (Q.polarBilin u y • u)]

/-- Over `ZMod 2`, the product of two distinct commuting orthogonal transvections (`v ≠ u` and
`Q.polarBilin v u = 0`) has exact order `2`. -/
theorem orderOf_reflectionOrthogonal_mul_eq_two_of_zmod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (hQ : Q.polarBilin.Nondegenerate)
    {v u : V} [Invertible (Q v)] [Invertible (Q u)] (hne : v ≠ u)
    (hB : Q.polarBilin v u = 0) :
    orderOf (reflectionOrthogonal Q v * reflectionOrthogonal Q u) = 2 := by
  have hcomm := (commute_reflectionOrthogonal_iff_of_zmod2 Q v u).mpr hB
  have hsq : (reflectionOrthogonal Q v * reflectionOrthogonal Q u) ^ 2 = 1 := by
    rw [_root_.sq, mul_assoc, ← mul_assoc (reflectionOrthogonal Q u), ← hcomm.eq, mul_assoc,
      reflectionOrthogonal_mul_self, mul_one, reflectionOrthogonal_mul_self]
  have hne1 : reflectionOrthogonal Q v * reflectionOrthogonal Q u ≠ 1 := fun h1 ↦
    hne ((reflectionOrthogonal_eq_iff_of_zmod2 hQ v u).mp <| by
      calc reflectionOrthogonal Q v
          = reflectionOrthogonal Q v * (reflectionOrthogonal Q u * reflectionOrthogonal Q u) := by
            rw [reflectionOrthogonal_mul_self, mul_one]
        _ = (reflectionOrthogonal Q v * reflectionOrthogonal Q u) * reflectionOrthogonal Q u := by
            rw [mul_assoc]
        _ = reflectionOrthogonal Q u := by rw [h1, one_mul])
  exact orderOf_eq_prime hsq hne1

/-- Over `ZMod 2`, two non-commuting orthogonal transvections (`Q.polarBilin v u = 1`) satisfy the
braid relation `r_v * r_u * r_v = r_u * r_v * r_u = r_{v + u}`, and their product `r_v * r_u` has
exact order `3`. -/
theorem orderOf_reflectionOrthogonal_mul_eq_three_of_zmod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}
    {v u : V} [Invertible (Q v)] [Invertible (Q u)] (hB : Q.polarBilin v u = 1) :
    orderOf (reflectionOrthogonal Q v * reflectionOrthogonal Q u) = 3 := by
  let r₁ := reflectionOrthogonal Q v; let r₂ := reflectionOrthogonal Q u
  have hQvu : Q (v + u) = 1 := by
    rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, eq_one_of_invertible_zmod2 (Q v),
      eq_one_of_invertible_zmod2 (Q u), hB]; decide
  let _ : Invertible (Q (v + u)) := invertibleOne.copy _ hQvu
  let r₃ := reflectionOrthogonal Q (v + u)
  have hr₁u : (r₁ : V ≃ₗ[ZMod 2] V) u = v + u := by
    rw [reflectionOrthogonal_zmod2_apply, hB, one_smul, add_comm]
  have hr₂v : (r₂ : V ≃ₗ[ZMod 2] V) v = v + u := by
    rw [reflectionOrthogonal_zmod2_apply, polarBilin_apply_apply, polar_comm,
      ← polarBilin_apply_apply, hB, one_smul]
  have refl_eq {a b : V} (hab : a = b) [Invertible (Q a)] [Invertible (Q b)] :
      reflectionOrthogonal Q a = reflectionOrthogonal Q b := by
    subst hab; congr 1; exact Subsingleton.elim _ _
  have hconj1 : r₁ * r₂ * r₁ = r₃ := by
    let _ : Invertible (Q ((r₁ : V ≃ₗ[ZMod 2] V) u)) :=
      invertibleOne.copy _ (by rw [hr₁u]; exact hQvu)
    have h := mul_reflectionOrthogonal_mul_inv Q r₁ u
    rw [reflectionOrthogonal_inv] at h; exact h.trans (refl_eq hr₁u)
  have hconj2 : r₂ * r₁ * r₂ = r₃ := by
    let _ : Invertible (Q ((r₂ : V ≃ₗ[ZMod 2] V) v)) :=
      invertibleOne.copy _ (by rw [hr₂v]; exact hQvu)
    have h := mul_reflectionOrthogonal_mul_inv Q r₂ v
    rw [reflectionOrthogonal_inv] at h; exact h.trans (refl_eq hr₂v)
  have hcube : (r₁ * r₂) ^ 3 = 1 := by
    calc (r₁ * r₂) ^ 3 = (r₁ * r₂ * r₁) * (r₂ * r₁ * r₂) := by simp only [pow_three, mul_assoc]
      _ = r₃ * r₃ := by rw [hconj1, hconj2]
      _ = 1 := reflectionOrthogonal_mul_self Q (v + u)
  have hne1 : r₁ * r₂ ≠ 1 := by
    intro h1
    have heq : r₁ = r₂ := by
      simpa [r₁, r₂, mul_assoc, reflectionOrthogonal_mul_self] using congrArg (· * r₂) h1
    have hv : (r₁ : V ≃ₗ[ZMod 2] V) v = v := by
      rw [reflectionOrthogonal_zmod2_apply, isAlt_polarBilin Q v, zero_smul, add_zero]
    rw [heq] at hv
    have hu0 : u = 0 := by
      simpa using add_left_cancel ((hr₂v.symm.trans hv).trans (add_zero v).symm)
    exact (isUnit_of_invertible (Q u)).ne_zero (by rw [hu0, map_zero])
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime hcube hne1

/-- Over `ZMod 2`, the product of any two orthogonal transvections
`r₁ = reflectionOrthogonal Q v` and `r₂ = reflectionOrthogonal Q u` has order `1`, `2`, or `3`
(in particular, `0 < orderOf (r₁ * r₂)` and `orderOf (r₁ * r₂) ≤ 3`). -/
theorem orderOf_reflectionOrthogonal_mul_pos_and_le_three_of_zmod2 {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V} (v u : V) [Invertible (Q v)]
    [Invertible (Q u)] :
    let r₁ := reflectionOrthogonal Q v
    let r₂ := reflectionOrthogonal Q u
    0 < orderOf (r₁ * r₂) ∧ orderOf (r₁ * r₂) ≤ 3 := by
  dsimp only
  rcases zmod2_cases (Q.polarBilin v u) with h0 | h1
  · have hcomm := (commute_reflectionOrthogonal_iff_of_zmod2 Q v u).mpr h0
    have hsq : (reflectionOrthogonal Q v * reflectionOrthogonal Q u) ^ 2 = 1 := by
      rw [_root_.sq, mul_assoc, ← mul_assoc (reflectionOrthogonal Q u), ← hcomm.eq, mul_assoc,
        reflectionOrthogonal_mul_self, mul_one, reflectionOrthogonal_mul_self]
    exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hsq⟩),
      (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hsq)).trans (by norm_num)⟩
  · rw [orderOf_reflectionOrthogonal_mul_eq_three_of_zmod2 h1]; exact ⟨by norm_num, le_rfl⟩

end ZMod2ReflectionLaws

end QuadraticForm
