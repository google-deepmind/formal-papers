module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.Four

/-!
# Multivariate Permutation Polynomials and Local Permutation Polynomials

This module develops the foundational theory of multivariate permutation polynomials
(`MvPolynomial.IsPermutation`) and local permutation polynomials (`MvPolynomial.IsLocalPermutation`)
over commutative semirings, commutative rings, and finite fields, building on the univariate theory
in `PaperLib.FieldTheory.Finite.PermutationPolynomial`:

1. **Definitions and basic equivalences**:
   - `MvPolynomial.IsPermutation`: every $\alpha \in R$ has fiber cardinality $|R|^{|\sigma|-1}$,
     with `isPermutation_def`, `isPermutation_iff`, `isPermutation_iff_card_filter`, invariance
     under variable equivalences `isPermutation_rename_iff`, and $k = 1$ equivalence
     `isPermutation_fin_one_iff`.
   - `MvPolynomial.slicePoly`: coordinate slice univariate polynomial substituting $X$ at coordinate
     $i$ and constants $a_j$ for $j \neq i$, with `slicePoly_def`, `@[simp] eval_slicePoly`, and
     `slicePoly_congr_ne`.
   - `MvPolynomial.IsLocalPermutation`: every coordinate slice `slicePoly f i a` is a univariate
     permutation polynomial, with `isLocalPermutation_def`, `isLocalPermutation_iff`,
     `isLocalPermutation_iff_bijective_update`, `isLocalPermutation_rename_iff`,
     `isLocalPermutation_fin_one_iff`, and `IsLocalPermutation.isPermutation` (every LPP in
     $k \ge 1$ variables over a finite commutative semiring is a PP).

2. **Composition and direct-sum theorems**:
   - Outer composition $h(g(x_1, \dots, x_k))$ (`Polynomial.eval₂ MvPolynomial.C g h`) when $h$ is a
     univariate PP (`isPermutation_eval₂_C_iff`, `isLocalPermutation_eval₂_C_iff`) and when $g$ is
     an LPP (`isPermutation_eval₂_C_of_isLocalPermutation`,
     `isLocalPermutation_eval₂_C_of_isLocalPermutation`).
   - Inner coordinate composition $g(h_1(x_1), \dots, h_k(x_k))$ (`MvPolynomial.aeval ... g`) when
     each $h_i$ is a univariate PP (`isPermutation_bind₁_aeval_iff`,
     `isLocalPermutation_bind₁_aeval_iff`).
   - Direct-sum split for LPPs (`isLocalPermutation_rename_inl_add_rename_inr_iff` and
     `isLocalPermutation_rename_castAdd_add_rename_natAdd_iff`).
   - Direct-sum split for PPs (`isPermutation_rename_inl_add_rename_inr_of_or`,
     `isPermutation_rename_castAdd_add_rename_natAdd_of_or`) and the prime-field converse via
     complex $p$-th roots of unity and cyclotomic irreducibility
     (`isPermutation_rename_inl_add_rename_inr_iff_of_prime`,
     `isPermutation_rename_castAdd_add_rename_natAdd_iff_of_prime`).

3. **Concrete `[Nontrivial]` and sharpness witnesses**:
   - `X 0 + X 1` is an LPP and a PP (`isLocalPermutation_X_add_X`, `isPermutation_X_add_X`).
   - $X_0^{q - 1} + X_1$ is a PP but not an LPP for $q > 2$
     (`isPermutation_X_pow_card_sub_one_add_X`, `not_isLocalPermutation_X_pow_card_sub_one_add_X`).
   - Counterexample to the Lidl–Niederreiter converse over `GaloisField 2 2`
     (`exists_isPermutation_sum_of_not_isPermutation_galoisField`).

## Main declarations

- `MvPolynomial.IsPermutation`, `MvPolynomial.slicePoly`, `MvPolynomial.IsLocalPermutation`,
  `MvPolynomial.IsLocalPermutation.isPermutation`
- `MvPolynomial.isPermutation_eval₂_C_iff`, `MvPolynomial.isLocalPermutation_eval₂_C_iff`,
  `MvPolynomial.isPermutation_eval₂_C_of_isLocalPermutation`,
  `MvPolynomial.isLocalPermutation_eval₂_C_of_isLocalPermutation`
- `MvPolynomial.isPermutation_bind₁_aeval_iff`, `MvPolynomial.isLocalPermutation_bind₁_aeval_iff`
- `MvPolynomial.isLocalPermutation_rename_inl_add_rename_inr_iff`,
  `MvPolynomial.isPermutation_rename_inl_add_rename_inr_of_or`,
  `MvPolynomial.isPermutation_rename_inl_add_rename_inr_iff_of_prime`

## References

* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

open scoped Polynomial

namespace MvPolynomial

section BasicDefs

variable {σ τ R : Type*} [CommSemiring R]

/-- A multivariate polynomial $f \in R[\sigma]$ over a commutative semiring $R$ is a
*permutation polynomial* if every value $\alpha \in R$ has fiber cardinality
$|R|^{|\sigma| - 1}$. -/
def IsPermutation (f : MvPolynomial σ R) : Prop :=
  ∀ α : R, Nat.card {x : σ → R // MvPolynomial.eval x f = α} = Nat.card R ^ (Nat.card σ - 1)

/-- Definitional unfolding of `MvPolynomial.IsPermutation`. -/
theorem isPermutation_def (f : MvPolynomial σ R) :
    f.IsPermutation =
      ∀ α : R, Nat.card {x : σ → R // MvPolynomial.eval x f = α} =
        Nat.card R ^ (Nat.card σ - 1) :=
  rfl

/-- Equivalence characterization of `MvPolynomial.IsPermutation`. -/
@[grind =]
theorem isPermutation_iff {f : MvPolynomial σ R} :
    f.IsPermutation ↔
      ∀ α : R, Nat.card {x : σ → R // MvPolynomial.eval x f = α} =
        Nat.card R ^ (Nat.card σ - 1) :=
  Iff.rfl

/-- Over finite types with decidable equality, `MvPolynomial.IsPermutation` holds if and only if
every fiber filter has cardinality $|R|^{|\sigma| - 1}$. -/
theorem isPermutation_iff_card_filter [DecidableEq σ] [Fintype σ] [Fintype R] [DecidableEq R]
    (f : MvPolynomial σ R) :
    f.IsPermutation ↔
      ∀ α : R, #{x : σ → R | MvPolynomial.eval x f = α} =
        Fintype.card R ^ (Fintype.card σ - 1) := by
  rw [isPermutation_iff]
  refine forall_congr' fun α ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- `MvPolynomial.IsPermutation` is invariant under variable equivalences `MvPolynomial.rename e`.
-/
theorem isPermutation_rename_iff (e : σ ≃ τ) (f : MvPolynomial σ R) :
    (MvPolynomial.rename e f).IsPermutation ↔ f.IsPermutation := by
  rw [isPermutation_iff, isPermutation_iff, Nat.card_congr e.symm]
  refine forall_congr' fun α ↦ ?_
  have heq : Nat.card {y : τ → R // MvPolynomial.eval y (MvPolynomial.rename e f) = α} =
      Nat.card {x : σ → R // MvPolynomial.eval x f = α} := by
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y ∘ e, by simpa [MvPolynomial.eval_rename] using hy⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x ∘ e.symm, by
          simpa [MvPolynomial.eval_rename, Function.comp_assoc] using hx⟩
        left_inv := fun ⟨y, _⟩ ↦
          Subtype.ext (_root_.funext fun j ↦ congrArg y (e.apply_symm_apply j))
        right_inv := fun ⟨x, _⟩ ↦
          Subtype.ext (_root_.funext fun i ↦ congrArg x (e.symm_apply_apply i)) }
  rw [heq]

/-- Over any commutative semiring $R$ and unique variable type $\sigma$, `f : MvPolynomial σ R`
is a permutation polynomial if and only if its univariate image under `uniqueAlgEquiv R σ` is a
univariate permutation polynomial. -/
theorem isPermutation_uniqueAlgEquiv_iff [Unique σ] (f : MvPolynomial σ R) :
    (MvPolynomial.uniqueAlgEquiv R σ f).IsPermutation ↔ f.IsPermutation := by
  rw [Polynomial.isPermutation_iff, isPermutation_iff, Function.bijective_iff_existsUnique]
  have hcard : Nat.card σ = 1 := Nat.card_unique
  rw [hcard, Nat.sub_self, pow_zero]
  have hev : ∀ y : σ → R,
      (MvPolynomial.uniqueAlgEquiv R σ f).eval (y default) = MvPolynomial.eval y f :=
    fun y ↦ MvPolynomial.eval₂_uniqueAlgEquiv
  refine forall_congr' fun α ↦ ?_
  have heq : Nat.card {x : σ → R // MvPolynomial.eval x f = α} =
      Nat.card {r : R // (MvPolynomial.uniqueAlgEquiv R σ f).eval r = α} := by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x default, (hev x).trans hx⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, (hev (fun _ ↦ r)).symm.trans hr⟩
        left_inv := fun ⟨x, _⟩ ↦
          Subtype.ext (_root_.funext fun i ↦ congrArg x (Unique.eq_default i).symm)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨r, hr, huniq⟩
    refine ⟨⟨fun y₁ y₂ ↦ Subtype.ext ((huniq y₁.val y₁.property).trans
        (huniq y₂.val y₂.property).symm)⟩,
      ⟨⟨r, hr⟩⟩⟩
  · rintro ⟨hsub, ⟨r, hr⟩⟩
    exact ⟨r, hr, fun y hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨r, hr⟩)⟩

/-- In one variable (`Fin 1`), `f : MvPolynomial (Fin 1) R` is a multivariate permutation polynomial
if and only if `MvPolynomial.uniqueAlgEquiv R (Fin 1) f` is a univariate permutation polynomial. -/
theorem isPermutation_fin_one_iff (f : MvPolynomial (Fin 1) R) :
    (MvPolynomial.uniqueAlgEquiv R (Fin 1) f).IsPermutation ↔ f.IsPermutation :=
  isPermutation_uniqueAlgEquiv_iff f

/-- The univariate coordinate slice of $f \in R[\sigma]$ at variable $i \in \sigma$ and base point
$a : \sigma \to R$, substituting $X$ for $X_i$ and $a_j$ for $X_j$ ($j \neq i$). -/
noncomputable def slicePoly (f : MvPolynomial σ R) (i : σ) (a : σ → R) : R[X] := by
  classical
  exact MvPolynomial.eval₂ Polynomial.C
    (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)) f

/-- Definitional unfolding of `MvPolynomial.slicePoly`. -/
theorem slicePoly_def [DecidableEq σ] (f : MvPolynomial σ R) (i : σ) (a : σ → R) :
    slicePoly f i a =
      MvPolynomial.eval₂ Polynomial.C
        (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)) f := by
  classical
  rw [slicePoly]
  congr!

/-- Evaluating `MvPolynomial.slicePoly f i a` at $x \in R$ agrees with evaluating $f$ at
`Function.update a i x`. -/
@[simp]
theorem eval_slicePoly [DecidableEq σ] (f : MvPolynomial σ R) (i : σ) (a : σ → R) (x : R) :
    (slicePoly f i a).eval x = MvPolynomial.eval (Function.update a i x) f := by
  classical
  rw [slicePoly_def, MvPolynomial.polynomial_eval_eval₂, MvPolynomial.eval]
  have hring : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id R := by ext r; simp
  rw [hring]
  exact congrArg (fun φ : σ → R ↦ (MvPolynomial.eval₂Hom (RingHom.id R) φ) f)
    (_root_.funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])

/-- `MvPolynomial.slicePoly f i a` depends only on the values of $a$ at coordinates $j \neq i$. -/
theorem slicePoly_congr_ne (f : MvPolynomial σ R) (i : σ) {a b : σ → R}
    (h : ∀ j, j ≠ i → a j = b j) : slicePoly f i a = slicePoly f i b := by
  classical
  simp only [slicePoly]
  exact congrArg (fun φ : σ → R[X] ↦ MvPolynomial.eval₂ Polynomial.C φ f)
    (_root_.funext fun j ↦ by
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, h j hj])

@[simp]
theorem slicePoly_add (f g : MvPolynomial σ R) (i : σ) (a : σ → R) :
    slicePoly (f + g) i a = slicePoly f i a + slicePoly g i a := by
  classical simp [slicePoly]

@[simp]
theorem slicePoly_C (r : R) (i : σ) (a : σ → R) :
    slicePoly (MvPolynomial.C r) i a = Polynomial.C r := by
  classical simp [slicePoly]

@[simp]
theorem slicePoly_X_self (i : σ) (a : σ → R) :
    slicePoly (MvPolynomial.X i) i a = Polynomial.X := by
  classical simp [slicePoly]

@[simp]
theorem slicePoly_X_of_ne {i j : σ} (h : j ≠ i) (a : σ → R) :
    slicePoly (MvPolynomial.X j) i a = Polynomial.C (a j) := by
  classical simp [slicePoly, h]

@[simp]
theorem slicePoly_update_self [DecidableEq σ] (f : MvPolynomial σ R) (i : σ) (a : σ → R)
    (y : R) : slicePoly f i (Function.update a i y) = slicePoly f i a :=
  slicePoly_congr_ne f i fun _ hj ↦ Function.update_of_ne hj y a

theorem slicePoly_rename (e : σ ≃ τ) (f : MvPolynomial σ R) (j : τ) (b : τ → R) :
    slicePoly (MvPolynomial.rename e f) j b = slicePoly f (e.symm j) (b ∘ e) := by
  classical
  simp only [slicePoly, MvPolynomial.eval₂_rename]
  have hfun : (fun k ↦ if k = j then Polynomial.X else Polynomial.C (b k)) ∘ e =
      fun i ↦ if i = e.symm j then Polynomial.X else Polynomial.C ((b ∘ e) i) :=
    _root_.funext fun i ↦ by dsimp; simp [← e.eq_symm_apply]
  rw [hfun]

/-- A multivariate polynomial $f \in R[\sigma]$ is a *local permutation polynomial* (LPP) if for
every coordinate $i \in \sigma$ and every choice of the remaining coordinates $a : \sigma \to R$,
the slice polynomial `slicePoly f i a` is a univariate permutation polynomial. -/
def IsLocalPermutation (f : MvPolynomial σ R) : Prop :=
  ∀ (i : σ) (a : σ → R), (slicePoly f i a).IsPermutation

/-- Definitional unfolding of `MvPolynomial.IsLocalPermutation`. -/
theorem isLocalPermutation_def (f : MvPolynomial σ R) :
    f.IsLocalPermutation = ∀ (i : σ) (a : σ → R), (slicePoly f i a).IsPermutation :=
  rfl

/-- Equivalence characterization of `MvPolynomial.IsLocalPermutation`. -/
@[grind =]
theorem isLocalPermutation_iff {f : MvPolynomial σ R} :
    f.IsLocalPermutation ↔ ∀ (i : σ) (a : σ → R), (slicePoly f i a).IsPermutation :=
  Iff.rfl

/-- Characterization of `MvPolynomial.IsLocalPermutation` via bijectivity of single-coordinate
updates `x ↦ MvPolynomial.eval (Function.update a i x) f`. -/
theorem isLocalPermutation_iff_bijective_update [DecidableEq σ] {f : MvPolynomial σ R} :
    f.IsLocalPermutation ↔
      ∀ (i : σ) (a : σ → R),
        Function.Bijective (fun x : R ↦ MvPolynomial.eval (Function.update a i x) f) := by
  rw [isLocalPermutation_iff]
  refine forall_congr' fun i ↦ forall_congr' fun a ↦ ?_
  rw [Polynomial.isPermutation_iff]
  simp_rw [eval_slicePoly]

/-- `MvPolynomial.IsLocalPermutation` is invariant under variable equivalences
`MvPolynomial.rename e`. -/
theorem isLocalPermutation_rename_iff (e : σ ≃ τ) (f : MvPolynomial σ R) :
    (MvPolynomial.rename e f).IsLocalPermutation ↔ f.IsLocalPermutation := by
  rw [isLocalPermutation_iff, isLocalPermutation_iff]
  constructor
  · intro h i a
    have h1 := h (e i) (a ∘ e.symm)
    rw [slicePoly_rename, Equiv.symm_apply_apply] at h1
    have hcomp : (a ∘ e.symm) ∘ e = a := _root_.funext fun k ↦ congrArg a (e.symm_apply_apply k)
    rwa [hcomp] at h1
  · intro h j b
    rw [slicePoly_rename]
    exact h (e.symm j) (b ∘ e)

/-- Over a unique variable type $\sigma$, `f : MvPolynomial σ R` is a local permutation polynomial
if and only if its univariate image under `uniqueAlgEquiv R σ` is a permutation polynomial. -/
theorem isLocalPermutation_uniqueAlgEquiv_iff [Unique σ] (f : MvPolynomial σ R) :
    (MvPolynomial.uniqueAlgEquiv R σ f).IsPermutation ↔ f.IsLocalPermutation := by
  have hslice : ∀ (i : σ) (a : σ → R), slicePoly f i a = MvPolynomial.uniqueAlgEquiv R σ f := by
    intro i a
    classical
    simp only [slicePoly, MvPolynomial.uniqueAlgEquiv_apply]
    exact congrArg (fun φ : σ → R[X] ↦ MvPolynomial.eval₂ Polynomial.C φ f)
      (_root_.funext fun j ↦ by simp [Unique.eq_default j, Unique.eq_default i])
  rw [isLocalPermutation_iff]
  simp_rw [hslice]
  exact ⟨fun h _ _ ↦ h, fun h ↦ h default (fun _ ↦ 0)⟩

/-- In one variable (`Fin 1`), `f : MvPolynomial (Fin 1) R` is a local permutation polynomial if and
only if `MvPolynomial.uniqueAlgEquiv R (Fin 1) f` is a univariate permutation polynomial. -/
theorem isLocalPermutation_fin_one_iff (f : MvPolynomial (Fin 1) R) :
    (MvPolynomial.uniqueAlgEquiv R (Fin 1) f).IsPermutation ↔ f.IsLocalPermutation :=
  isLocalPermutation_uniqueAlgEquiv_iff f

/-- Every local permutation polynomial in $k \ge 1$ variables (`[Nonempty σ] [Finite σ]`) over a
commutative semiring $R$ is a permutation polynomial. -/
theorem IsLocalPermutation.isPermutation [Nonempty σ] [Finite σ]
    {f : MvPolynomial σ R} (hf : f.IsLocalPermutation) : f.IsPermutation := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let τ := {j : σ // j ≠ i₀}
  let e : (σ → R) ≃ (τ → R) × R :=
    { toFun := fun x ↦ (fun j ↦ x j.val, x i₀)
      invFun := fun p j ↦ if h : j = i₀ then p.2 else p.1 ⟨j, h⟩
      left_inv := fun x ↦ _root_.funext fun j ↦ by
        dsimp only
        split_ifs with h
        · exact congrArg x h.symm
        · rfl
      right_inv := fun ⟨y, r⟩ ↦
        Prod.ext (_root_.funext fun j ↦ dite_eq_right j.property) (dite_eq_left rfl) }
  let base : (τ → R) → (σ → R) := fun y j ↦ if h : j = i₀ then 0 else y ⟨j, h⟩
  have heval : ∀ (y : τ → R) (r : R),
      MvPolynomial.eval (e.symm (y, r)) f = (slicePoly f i₀ (base y)).eval r := fun y r ↦ by
    rw [eval_slicePoly]
    exact congrArg (fun φ : σ → R ↦ MvPolynomial.eval φ f)
      (_root_.funext fun j ↦ by
        dsimp only [e, base]
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj])
  rw [isPermutation_iff]
  intro α
  have hfib : Nat.card {x : σ → R // MvPolynomial.eval x f = α} = Nat.card (τ → R) := by
    refine Nat.card_congr
      { toFun := fun ⟨x, _⟩ ↦ (e x).1
        invFun := fun y ↦
          ⟨e.symm (y, (hf i₀ (base y)).toEquiv.symm α), by
            rw [heval, Polynomial.IsPermutation.eval_toEquiv_symm]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          have hx' : (hf i₀ (base (e x).1)).toEquiv (e x).2 = α := by
            rw [Polynomial.IsPermutation.toEquiv_apply, ← heval, e.symm_apply_apply, hx]
          have hr : (hf i₀ (base (e x).1)).toEquiv.symm α = (e x).2 :=
            (Equiv.symm_apply_eq _).mpr hx'.symm
          change e.symm ((e x).1, (hf i₀ (base (e x).1)).toEquiv.symm α) = x
          rw [hr, e.symm_apply_apply]
        right_inv := fun y ↦ by simp }
  rw [hfib, Nat.card_fun]
  congr 1
  have hopt : Option τ ≃ σ :=
    { toFun := fun o ↦ o.elim i₀ Subtype.val
      invFun := fun j ↦ if h : j = i₀ then none else some ⟨j, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.property]
      right_inv := fun j ↦ by by_cases h : j = i₀ <;> simp [h] }
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite τ
  have hcard : Nat.card σ = Nat.card τ + 1 := by
    rw [← Nat.card_congr hopt, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  omega

end BasicDefs

section Composition

variable {σ R : Type*} [CommSemiring R]

/-- Evaluating `Polynomial.eval₂ MvPolynomial.C g h` at $x$ equals $h(g(x))$. -/
theorem eval_eval₂_C (x : σ → R) (g : MvPolynomial σ R) (h : R[X]) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C g h) = h.eval (MvPolynomial.eval x g) := by
  rw [MvPolynomial.eval, Polynomial.hom_eval₂]
  have hring : (MvPolynomial.eval₂Hom (RingHom.id R) x).comp MvPolynomial.C = RingHom.id R := by
    ext r; simp
  rw [hring]
  rfl

/-- Slicing `Polynomial.eval₂ MvPolynomial.C g h` at coordinate $i$ and base point $a$ yields the
univariate composition `h.comp (slicePoly g i a)`. -/
theorem slicePoly_eval₂_C (g : MvPolynomial σ R) (h : R[X]) (i : σ) (a : σ → R) :
    slicePoly (Polynomial.eval₂ MvPolynomial.C g h) i a = h.comp (slicePoly g i a) := by
  classical
  simp only [slicePoly, Polynomial.comp]
  rw [← MvPolynomial.coe_eval₂Hom, Polynomial.hom_eval₂]
  have hring : (MvPolynomial.eval₂Hom Polynomial.C
      (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j))).comp MvPolynomial.C =
      Polynomial.C := by ext r; simp
  rw [hring]

/-- Outer composition with a univariate permutation polynomial preserves and reflects
`MvPolynomial.IsPermutation`. -/
theorem isPermutation_eval₂_C_iff {g : MvPolynomial σ R} {h : R[X]} (hh : h.IsPermutation) :
    (Polynomial.eval₂ MvPolynomial.C g h).IsPermutation ↔ g.IsPermutation := by
  rw [isPermutation_iff, isPermutation_iff]
  have hfib : ∀ α : R,
      Nat.card {x : σ → R // MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C g h) = α} =
        Nat.card {x : σ → R // MvPolynomial.eval x g = hh.toEquiv.symm α} := fun α ↦ by
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [eval_eval₂_C] at hx
          exact ((hh.toEquiv.symm_apply_eq).mpr hx.symm).symm⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by rw [eval_eval₂_C, hx, hh.eval_toEquiv_symm]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  simp_rw [hfib]
  exact ⟨fun H β ↦ by simpa using H (hh.toEquiv β), fun H α ↦ H (hh.toEquiv.symm α)⟩

/-- Outer composition with a univariate permutation polynomial preserves and reflects
`MvPolynomial.IsLocalPermutation`. -/
theorem isLocalPermutation_eval₂_C_iff {g : MvPolynomial σ R} {h : R[X]} (hh : h.IsPermutation) :
    (Polynomial.eval₂ MvPolynomial.C g h).IsLocalPermutation ↔ g.IsLocalPermutation := by
  rw [isLocalPermutation_iff, isLocalPermutation_iff]
  refine forall_congr' fun i ↦ forall_congr' fun a ↦ ?_
  rw [slicePoly_eval₂_C]
  refine ⟨fun hcomp ↦ ?_, fun hg ↦ hh.comp hg⟩
  rw [Polynomial.isPermutation_iff] at hcomp hh ⊢
  have hfn : (fun x : R ↦ (h.comp (slicePoly g i a)).eval x) =
      (fun y : R ↦ h.eval y) ∘ (fun x : R ↦ (slicePoly g i a).eval x) := by
    ext x; simp [Polynomial.eval_comp]
  rw [hfn] at hcomp
  refine ⟨Function.Injective.of_comp hcomp.1, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcomp.2 (h.eval y)
  exact ⟨x, hh.1 hx⟩

/-- Converse direction for outer composition with a local permutation polynomial: when $h$ is an
LPP in $k \ge 1$ variables over a finite commutative semiring, $f(h(x_1, \dots, x_k))$ is a PP if
and only if $f$ is a PP. -/
theorem isPermutation_eval₂_C_of_isLocalPermutation [Nonempty σ] [Finite σ] [Finite R]
    {f : R[X]} {h : MvPolynomial σ R} (hh : h.IsLocalPermutation) :
    (Polynomial.eval₂ MvPolynomial.C h f).IsPermutation ↔ f.IsPermutation := by
  refine ⟨fun hcomp ↦ ?_, fun hf ↦ (isPermutation_eval₂_C_iff hf).mpr hh.isPermutation⟩
  have hhperm : h.IsPermutation := hh.isPermutation
  rw [Polynomial.isPermutation_iff_surjective]
  intro α
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite (σ → R)
  let s : Finset (σ → R) := Finset.univ.filter (fun x ↦ f.eval (MvPolynomial.eval x h) = α)
  let t : Finset R := Finset.univ.filter (fun b ↦ f.eval b = α)
  have hfib_sum : #s = ∑ b ∈ t, #{x ∈ s | MvPolynomial.eval x h = b} :=
    Finset.card_eq_sum_card_fiberwise fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hterm : ∀ b ∈ t, #{x ∈ s | MvPolynomial.eval x h = b} = Nat.card R ^ (Nat.card σ - 1) := by
    intro b hb
    have hb' : f.eval b = α := (Finset.mem_filter.mp hb).2
    have hfilt : s.filter (fun x ↦ MvPolynomial.eval x h = b) =
        Finset.univ.filter (fun x : σ → R ↦ MvPolynomial.eval x h = b) := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨h2 ▸ hb', h2⟩⟩
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact isPermutation_iff.mp hhperm b
  have hs_card : #s = Nat.card R ^ (Nat.card σ - 1) := by
    simpa [s, eval_eval₂_C, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using
      isPermutation_iff.mp hcomp α
  have hs_eq : #s = #t * Nat.card R ^ (Nat.card σ - 1) := by
    rw [hfib_sum, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcard_eq : #t * Nat.card R ^ (Nat.card σ - 1) = 1 * Nat.card R ^ (Nat.card σ - 1) := by
    rw [← hs_eq, hs_card, one_mul]
  have ht1 : #t = 1 := Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) hcard_eq
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (ht1 ▸ one_pos)
  exact ⟨b, (Finset.mem_filter.mp hb).2⟩

/-- Converse direction for outer LPP composition: when $h$ is an LPP in $k \ge 1$ variables,
$f(h(x_1, \dots, x_k))$ is an LPP if and only if $f$ is a univariate PP. -/
theorem isLocalPermutation_eval₂_C_of_isLocalPermutation [Nonempty σ]
    {f : R[X]} {h : MvPolynomial σ R} (hh : h.IsLocalPermutation) :
    (Polynomial.eval₂ MvPolynomial.C h f).IsLocalPermutation ↔ f.IsPermutation := by
  refine ⟨fun hcomp ↦ ?_, fun hf ↦ (isLocalPermutation_eval₂_C_iff hf).mpr hh⟩
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let a₀ : σ → R := fun _ ↦ 0
  have h1 : Function.Bijective (fun x : R ↦ (f.comp (slicePoly h i₀ a₀)).eval x) := by
    rw [← slicePoly_eval₂_C]; exact hcomp i₀ a₀
  have h2 : (slicePoly h i₀ a₀).IsPermutation := hh i₀ a₀
  rw [Polynomial.isPermutation_iff]
  have hfn : (fun y : R ↦ f.eval y) =
      (fun x : R ↦ (f.comp (slicePoly h i₀ a₀)).eval x) ∘ h2.toEquiv.symm := by
    ext y; simp [Polynomial.eval_comp]
  rw [hfn]
  exact h1.comp h2.toEquiv.symm.bijective

/-- Evaluating the inner coordinate substitution
`MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) g` at $x$ equals
`MvPolynomial.eval (fun i ↦ (h i).eval (x i)) g`. -/
theorem eval_bind₁_aeval (x : σ → R) (g : MvPolynomial σ R) (h : σ → R[X]) :
    MvPolynomial.eval x
        (MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) g) =
      MvPolynomial.eval (fun i ↦ (h i).eval (x i)) g := by
  let φ : MvPolynomial σ R →+* R := MvPolynomial.eval₂Hom (RingHom.id R) x
  have hring : φ.comp MvPolynomial.C = RingHom.id R := by ext r; simp [φ]
  change φ (g.eval₂ MvPolynomial.C (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i))) = _
  rw [MvPolynomial.hom_eval₂, hring]
  exact congrArg (fun ψ : σ → R ↦ MvPolynomial.eval ψ g)
    (_root_.funext fun i ↦ by simp [φ, Polynomial.aeval_def, eval_eval₂_C])

private lemma slicePoly_aeval_X [DecidableEq σ] (p : R[X]) (i j : σ) (a : σ → R) :
    slicePoly (Polynomial.aeval (MvPolynomial.X i) p) j a =
      if i = j then p else Polynomial.C (p.eval (a i)) := by
  rw [slicePoly_def, Polynomial.aeval_def, MvPolynomial.algebraMap_eq]
  let φ : MvPolynomial σ R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C
    (fun k ↦ if k = j then Polynomial.X else Polynomial.C (a k))
  have hring : φ.comp MvPolynomial.C = Polynomial.C := by ext r; simp [φ]
  have h1 : MvPolynomial.eval₂ Polynomial.C
      (fun k ↦ if k = j then Polynomial.X else Polynomial.C (a k))
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p) =
      p.eval₂ Polynomial.C (φ (MvPolynomial.X i)) := by
    change φ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p) = _
    rw [Polynomial.hom_eval₂ (f := MvPolynomial.C) (g := φ) (p := p) (x := MvPolynomial.X i),
      hring]
  rw [h1]
  by_cases hij : i = j
  · subst hij; simp [φ]
  · simp only [hij, ↓reduceIte, φ, MvPolynomial.eval₂Hom_X']
    exact (Polynomial.hom_eval₂ (f := RingHom.id R) (g := Polynomial.C) (p := p) (x := a i)).symm

/-- Slicing `MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) g` at
coordinate $j$ and base point $a$ yields `(slicePoly g j fun i ↦ (h i).eval (a i)).comp (h j)`. -/
theorem slicePoly_bind₁_aeval (g : MvPolynomial σ R) (h : σ → R[X]) (j : σ) (a : σ → R) :
    slicePoly (MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) g) j a =
      (slicePoly g j fun i ↦ (h i).eval (a i)).comp (h j) := by
  classical
  rw [slicePoly_def, slicePoly_def]
  let φ₁ : MvPolynomial σ R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C
    (fun k ↦ if k = j then Polynomial.X else Polynomial.C (a k))
  let φ₂ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (h j)
  have hring₁ : φ₁.comp MvPolynomial.C = Polynomial.C := by ext r; simp [φ₁]
  have hring₂ : φ₂.comp Polynomial.C = Polynomial.C := by ext r; simp [φ₂]
  change φ₁ (g.eval₂ MvPolynomial.C (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i))) =
    φ₂ (g.eval₂ Polynomial.C
      (fun i ↦ if i = j then Polynomial.X else Polynomial.C ((h i).eval (a i))))
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hring₁, hring₂]
  congr 1
  exact _root_.funext fun i ↦ by
    have h1 := slicePoly_aeval_X (h i) i j a
    rw [slicePoly_def] at h1
    by_cases hi : i = j
    · subst hi; simpa [φ₁, φ₂] using h1
    · simpa [φ₁, φ₂, hi] using h1

/-- Inner coordinate composition with univariate permutation polynomials preserves and reflects
`MvPolynomial.IsPermutation`. -/
theorem isPermutation_bind₁_aeval_iff (g : MvPolynomial σ R) (h : σ → R[X])
    (hh : ∀ i, (h i).IsPermutation) :
    IsPermutation
        (MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X (R := R) i) (h i)) g) ↔
      g.IsPermutation := by
  let Φ : (σ → R) ≃ (σ → R) := Equiv.piCongrRight fun i ↦ (hh i).toEquiv
  have hcard : ∀ α : R,
      Nat.card {x : σ → R //
        MvPolynomial.eval x
          (MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X i) (h i)) g) = α} =
        Nat.card {y : σ → R // MvPolynomial.eval y g = α} := fun α ↦
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Φ x, by rw [eval_bind₁_aeval] at hx; exact hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨Φ.symm y, by rw [eval_bind₁_aeval]; simpa [Φ] using hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Φ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Φ.apply_symm_apply y) }
  rw [isPermutation_iff, isPermutation_iff]
  simp_rw [hcard]

/-- Inner coordinate composition with univariate permutation polynomials preserves and reflects
`MvPolynomial.IsLocalPermutation`. -/
theorem isLocalPermutation_bind₁_aeval_iff (g : MvPolynomial σ R) (h : σ → R[X])
    (hh : ∀ i, (h i).IsPermutation) :
    IsLocalPermutation
        (MvPolynomial.aeval (fun i ↦ Polynomial.aeval (MvPolynomial.X (R := R) i) (h i)) g) ↔
      g.IsLocalPermutation := by
  rw [isLocalPermutation_iff, isLocalPermutation_iff]
  simp_rw [slicePoly_bind₁_aeval]
  constructor
  · intro hcomp j b
    let a : σ → R := fun i ↦ (hh i).toEquiv.symm (b i)
    have hcomp_ja := hcomp j a
    have hb : (fun i : σ ↦ (h i).eval (a i)) = b :=
      _root_.funext fun i : σ ↦ (hh i).eval_toEquiv_symm (b i)
    rw [hb] at hcomp_ja
    rw [Polynomial.isPermutation_iff] at hcomp_ja ⊢
    have hfn : (fun x : R ↦ (slicePoly g j b).eval x) =
        (fun x : R ↦ ((slicePoly g j b).comp (h j)).eval x) ∘ (hh j).toEquiv.symm := by
      ext x; simp [Polynomial.eval_comp]
    rw [hfn]
    exact hcomp_ja.comp (hh j).toEquiv.symm.bijective
  · intro hg j a
    exact (hg j _).comp (hh j)

end Composition

section DirectSum

private lemma isPermutation_add_C_iff {R : Type*} [CommRing R] (p : R[X]) (c : R) :
    (p + Polynomial.C c).IsPermutation ↔ p.IsPermutation := by
  rw [Polynomial.isPermutation_iff, Polynomial.isPermutation_iff]
  have hfn : (fun x : R ↦ (p + Polynomial.C c).eval x) =
      Equiv.addRight c ∘ (fun x : R ↦ p.eval x) := by ext x; simp
  rw [hfn]
  exact (Equiv.addRight c).bijective.of_comp_iff' _

private lemma slicePoly_rename_inl_add_rename_inr_inl {σ₁ σ₂ R : Type*} [CommRing R]
    (g : MvPolynomial σ₁ R) (h : MvPolynomial σ₂ R) (i : σ₁) (a : σ₁ ⊕ σ₂ → R) :
    slicePoly (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) (Sum.inl i) a =
      slicePoly g i (a ∘ Sum.inl) + Polynomial.C (MvPolynomial.eval (a ∘ Sum.inr) h) := by
  classical
  rw [slicePoly_add]
  congr 1
  · simp only [slicePoly, MvPolynomial.eval₂_rename]
    exact congrArg (fun φ ↦ MvPolynomial.eval₂ Polynomial.C φ g) (_root_.funext fun j ↦ by simp)
  · have h1 : ((fun j : σ₁ ⊕ σ₂ ↦
        if j = Sum.inl i then Polynomial.X else Polynomial.C (a j)) ∘ Sum.inr) =
        fun x : σ₂ ↦ Polynomial.C (a (Sum.inr x)) := _root_.funext fun x ↦ by simp
    rw [slicePoly_def, MvPolynomial.eval₂_rename, h1]
    exact (MvPolynomial.hom_eval₂ h (RingHom.id R) Polynomial.C (a ∘ Sum.inr)).symm

private lemma slicePoly_rename_inl_add_rename_inr_inr {σ₁ σ₂ R : Type*} [CommRing R]
    (g : MvPolynomial σ₁ R) (h : MvPolynomial σ₂ R) (j : σ₂) (a : σ₁ ⊕ σ₂ → R) :
    slicePoly (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) (Sum.inr j) a =
      slicePoly h j (a ∘ Sum.inr) + Polynomial.C (MvPolynomial.eval (a ∘ Sum.inl) g) := by
  classical
  rw [slicePoly_add, add_comm]
  congr 1
  · simp only [slicePoly, MvPolynomial.eval₂_rename]
    exact congrArg (fun φ ↦ MvPolynomial.eval₂ Polynomial.C φ h) (_root_.funext fun k ↦ by simp)
  · have h1 : ((fun k : σ₁ ⊕ σ₂ ↦
        if k = Sum.inr j then Polynomial.X else Polynomial.C (a k)) ∘ Sum.inl) =
        fun x : σ₁ ↦ Polynomial.C (a (Sum.inl x)) := _root_.funext fun x ↦ by simp
    rw [slicePoly_def, MvPolynomial.eval₂_rename, h1]
    exact (MvPolynomial.hom_eval₂ g (RingHom.id R) Polynomial.C (a ∘ Sum.inl)).symm

/-- Direct-sum split for local permutation polynomials over `Sum σ₁ σ₂`:
`rename Sum.inl g + rename Sum.inr h` is an LPP if and only if both `g` and `h` are LPPs. -/
theorem isLocalPermutation_rename_inl_add_rename_inr_iff {σ₁ σ₂ R : Type*} [CommRing R]
    (g : MvPolynomial σ₁ R) (h : MvPolynomial σ₂ R) :
    (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsLocalPermutation ↔
      g.IsLocalPermutation ∧ h.IsLocalPermutation := by
  rw [isLocalPermutation_iff, isLocalPermutation_iff, isLocalPermutation_iff]
  constructor
  · intro hsum
    refine ⟨fun i a₁ ↦ ?_, fun j a₂ ↦ ?_⟩
    · have h1 := hsum (Sum.inl i) (Sum.elim a₁ (fun _ ↦ 0))
      rw [slicePoly_rename_inl_add_rename_inr_inl, isPermutation_add_C_iff] at h1
      simpa [Function.comp_def] using h1
    · have h2 := hsum (Sum.inr j) (Sum.elim (fun _ ↦ 0) a₂)
      rw [slicePoly_rename_inl_add_rename_inr_inr, isPermutation_add_C_iff] at h2
      simpa [Function.comp_def] using h2
  · rintro ⟨hg, hh⟩ (i | j) a
    · rw [slicePoly_rename_inl_add_rename_inr_inl, isPermutation_add_C_iff]
      exact hg i (a ∘ Sum.inl)
    · rw [slicePoly_rename_inl_add_rename_inr_inr, isPermutation_add_C_iff]
      exact hh j (a ∘ Sum.inr)

private lemma rename_finSumFinEquiv_sum {R : Type*} [CommSemiring R] {m n : ℕ}
    (g : MvPolynomial (Fin m) R) (h : MvPolynomial (Fin n) R) :
    MvPolynomial.rename finSumFinEquiv
        (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) =
      MvPolynomial.rename (Fin.castAdd n) g + MvPolynomial.rename (Fin.natAdd m) h := by
  rw [map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename]; rfl

/-- Direct-sum split for local permutation polynomials over `Fin (m + n)`:
`rename (Fin.castAdd n) g + rename (Fin.natAdd m) h` is an LPP if and only if both `g` and `h`
are LPPs. -/
theorem isLocalPermutation_rename_castAdd_add_rename_natAdd_iff {R : Type*} [CommRing R] {m n : ℕ}
    (g : MvPolynomial (Fin m) R) (h : MvPolynomial (Fin n) R) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsLocalPermutation ↔
      g.IsLocalPermutation ∧ h.IsLocalPermutation := by
  rw [← rename_finSumFinEquiv_sum, isLocalPermutation_rename_iff finSumFinEquiv]
  exact isLocalPermutation_rename_inl_add_rename_inr_iff g h

private lemma eval_sum_elim {σ₁ σ₂ R : Type*} [CommSemiring R]
    (g : MvPolynomial σ₁ R) (h : MvPolynomial σ₂ R) (x₁ : σ₁ → R) (x₂ : σ₂ → R) :
    MvPolynomial.eval (Sum.elim x₁ x₂)
        (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) =
      MvPolynomial.eval x₁ g + MvPolynomial.eval x₂ h := by
  simp [MvPolynomial.eval_rename]

private lemma sum_elim_comp_inl_inr {σ₁ σ₂ R : Type*} (z : σ₁ ⊕ σ₂ → R) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z :=
  _root_.funext fun x ↦ by rcases x with i | j <;> rfl

private lemma isPermutation_rename_inl_add_rename_inr_of_left {σ₁ σ₂ R : Type*} [CommRing R]
    [Nonempty σ₁] [Nonempty σ₂] [Finite σ₁] [Finite σ₂] [Finite R]
    {g : MvPolynomial σ₁ R} {h : MvPolynomial σ₂ R} (hg : g.IsPermutation) :
    (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsPermutation := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite (σ₁ → R)
  let _ := Fintype.ofFinite (σ₂ → R)
  have hm : 1 ≤ Nat.card σ₁ := Nat.card_pos
  have hn : 1 ≤ Nat.card σ₂ := Nat.card_pos
  rw [isPermutation_iff]
  intro α
  have heq : {z : σ₁ ⊕ σ₂ → R //
      MvPolynomial.eval z (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) = α} ≃
      Σ x₂ : σ₂ → R, {x₁ : σ₁ → R // MvPolynomial.eval x₁ g = α - MvPolynomial.eval x₂ h} :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z ∘ Sum.inr, ⟨z ∘ Sum.inl, by
        rw [← sum_elim_comp_inl_inr z, eval_sum_elim] at hz
        exact eq_sub_of_add_eq hz⟩⟩
      invFun := fun ⟨x₂, ⟨x₁, hx₁⟩⟩ ↦ ⟨Sum.elim x₁ x₂, by rw [eval_sum_elim, hx₁, sub_add_cancel]⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sum_elim_comp_inl_inr z)
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl (fun x₂ _ ↦ by
      rw [← Nat.card_eq_fintype_card, isPermutation_iff.mp hg (α - MvPolynomial.eval x₂ h)]),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_fun, ← pow_add, Nat.card_sum]
  congr 1; omega

/-- Sufficient condition for the direct-sum of multivariate polynomials over `Sum σ₁ σ₂` to be a
permutation polynomial: if at least one of $g$ or $h$ is a PP, then
`rename Sum.inl g + rename Sum.inr h` is a PP. -/
theorem isPermutation_rename_inl_add_rename_inr_of_or {σ₁ σ₂ R : Type*} [CommRing R]
    [Nonempty σ₁] [Nonempty σ₂] [Finite σ₁] [Finite σ₂] [Finite R]
    {g : MvPolynomial σ₁ R} {h : MvPolynomial σ₂ R} (hgh : g.IsPermutation ∨ h.IsPermutation) :
    (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsPermutation := by
  rcases hgh with hg | hh
  · exact isPermutation_rename_inl_add_rename_inr_of_left hg
  · have hswap : MvPolynomial.rename (Equiv.sumComm σ₂ σ₁)
        (MvPolynomial.rename Sum.inl h + MvPolynomial.rename Sum.inr g) =
        MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h := by
      rw [map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename, add_comm]; rfl
    rw [← hswap, isPermutation_rename_iff (Equiv.sumComm σ₂ σ₁)]
    exact isPermutation_rename_inl_add_rename_inr_of_left hh

/-- Sufficient condition for the direct-sum of multivariate polynomials over `Fin (m + n)`
(`0 < m`, `0 < n`) to be a permutation polynomial. -/
theorem isPermutation_rename_castAdd_add_rename_natAdd_of_or {R : Type*} [CommRing R] [Finite R]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {g : MvPolynomial (Fin m) R} {h : MvPolynomial (Fin n) R}
    (hgh : g.IsPermutation ∨ h.IsPermutation) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsPermutation := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← rename_finSumFinEquiv_sum, isPermutation_rename_iff finSumFinEquiv]
  exact isPermutation_rename_inl_add_rename_inr_of_or hgh

private lemma charP_of_prime_card (F : Type*) [Field F] [Fintype F]
    (hp : Nat.Prime (Fintype.card F)) : CharP F (Fintype.card F) := by
  obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hchar_eq : ringChar F = Fintype.card F := by
    have hdvd : ringChar F ∣ Fintype.card F := hcard ▸ dvd_pow_self _ n.ne_zero
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exfalso; rw [h1, one_pow] at hcard; exact hp.ne_one hcard
    · exact heq
  exact ringChar.of_eq hchar_eq

private noncomputable def ringEquiv_zmod_of_prime_card (F : Type*) [Field F] [Fintype F]
    (hp : Nat.Prime (Fintype.card F)) : ZMod (Fintype.card F) ≃+* F := by
  have : CharP F (Fintype.card F) := charP_of_prime_card F hp
  have : Fact (Nat.Prime (Fintype.card F)) := ⟨hp⟩
  refine RingEquiv.ofBijective (ZMod.castHom (dvd_refl (Fintype.card F)) F) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨RingHom.injective _, ZMod.card (Fintype.card F)⟩

private lemma cexp_pow_zmod_add (p : ℕ) [NeZero p] (ζ : ℂ) (hζ : ζ ^ p = 1)
    (k l : ZMod p) : ζ ^ (k + l).val = ζ ^ k.val * ζ ^ l.val := by
  rw [ZMod.val_add]
  have h1 : (ζ ^ p) ^ ((k.val + l.val) / p) * ζ ^ ((k.val + l.val) % p) =
      ζ ^ k.val * ζ ^ l.val := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod, pow_add]
  simpa [hζ] using h1

private lemma isPermutation_of_sum_root_eq_zero {σ F : Type*} [Field F] [Finite F]
    [Nonempty σ] [Finite σ] {p : ℕ} [NeZero p] (hp : Nat.Prime p) (eF : ZMod p ≃+* F) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (g : MvPolynomial σ F)
    (hsum0 : ∑ k : ZMod p,
      ((Nat.card {x : σ → F // MvPolynomial.eval x g = eF k} : ℤ) : ℂ) * ζ ^ k.val = 0) :
    g.IsPermutation := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (σ → F)
  let A : F → ℕ := fun c ↦ Nat.card {x : σ → F // MvPolynomial.eval x g = c}
  have hconst : ∀ c₁ c₂ : F, A c₁ = A c₂ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    let a : Fin (m + 1) → ℤ := fun k ↦ (A (eF k) : ℤ)
    have hS' : ∑ i : Fin (m + 1), (a i : ℂ) * ζ ^ i.val = 0 := hsum0
    have hall : ∀ i j : Fin (m + 1), a i = a j :=
      (hζ.sum_eq_zero_iff_forall_eq_int hp a).mp hS'
    intro c₁ c₂
    have h12 := hall (eF.symm c₁) (eF.symm c₂)
    simp only [a, RingEquiv.apply_symm_apply] at h12
    exact Int.ofNat.inj h12
  have hsum : ∑ c : F, A c = Fintype.card F ^ Nat.card σ := by
    have heq : (σ → F) ≃ Σ c : F, {x : σ → F // MvPolynomial.eval x g = c} :=
      { toFun := fun x ↦ ⟨MvPolynomial.eval x g, ⟨x, rfl⟩⟩
        invFun := fun ⟨_, ⟨x, _⟩⟩ ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fun, Nat.card_congr heq,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ ↦ by dsimp only [A]; rw [Nat.card_eq_fintype_card]
  rw [isPermutation_iff]
  intro α
  have hmul : Fintype.card F * A α = Fintype.card F ^ Nat.card σ := by
    calc Fintype.card F * A α
        = ∑ _c : F, A α := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ c : F, A c := Finset.sum_congr rfl fun c _ ↦ hconst α c
      _ = Fintype.card F ^ Nat.card σ := hsum
  have hm_pos : 0 < Nat.card σ := Nat.card_pos
  have hpow : Fintype.card F ^ Nat.card σ =
      Fintype.card F * Fintype.card F ^ (Nat.card σ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
  rw [hpow] at hmul
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F))
    (by simpa [A, Nat.card_eq_fintype_card] using hmul)

/-- **Lidl–Niederreiter direct-sum theorem** over a prime finite field: for $g \in F[\sigma_1]$ and
$h \in F[\sigma_2]$ with $\sigma_1, \sigma_2$ finite and nonempty and $|F| = p$ prime,
`rename Sum.inl g + rename Sum.inr h` is a permutation polynomial if and only if $g$ or $h$ is a
permutation polynomial. -/
theorem isPermutation_rename_inl_add_rename_inr_iff_of_prime {σ₁ σ₂ F : Type*} [Field F]
    [Fintype F] [Nonempty σ₁] [Nonempty σ₂] [Finite σ₁] [Finite σ₂]
    (hp : Nat.Prime (Fintype.card F)) (g : MvPolynomial σ₁ F) (h : MvPolynomial σ₂ F) :
    (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsPermutation ↔
      g.IsPermutation ∨ h.IsPermutation := by
  refine ⟨fun hsum ↦ ?_, isPermutation_rename_inl_add_rename_inr_of_or⟩
  classical
  let p := Fintype.card F
  have : Fact p.Prime := ⟨hp⟩
  let eF : ZMod p ≃+* F := ringEquiv_zmod_of_prime_card F hp
  let A : F → ℕ := fun c ↦ Nat.card {x : σ₁ → F // MvPolynomial.eval x g = c}
  let B : F → ℕ := fun c ↦ Nat.card {y : σ₂ → F // MvPolynomial.eval y h = c}
  let _ := Fintype.ofFinite (σ₁ → F)
  let _ := Fintype.ofFinite (σ₂ → F)
  let _ := Fintype.ofFinite (σ₁ ⊕ σ₂ → F)
  have hconv : ∀ α : F,
      ∑ c : F, (A c : ℤ) * (B (α - c) : ℤ) = (p ^ (Nat.card σ₁ + Nat.card σ₂ - 1) : ℤ) := by
    intro α
    let s : Finset (σ₁ ⊕ σ₂ → F) := Finset.univ.filter
      (fun z ↦ MvPolynomial.eval z
        (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) = α)
    have hfib_sum : #s = ∑ c : F, #{z ∈ s | MvPolynomial.eval (z ∘ Sum.inl) g = c} :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    have hterm : ∀ c : F, #{z ∈ s | MvPolynomial.eval (z ∘ Sum.inl) g = c} = A c * B (α - c) := by
      intro c
      have heq : {z // z ∈ s.filter (fun z ↦ MvPolynomial.eval (z ∘ Sum.inl) g = c)} ≃
          {x : σ₁ → F // MvPolynomial.eval x g = c} ×
            {y : σ₂ → F // MvPolynomial.eval y h = α - c} :=
        { toFun := fun ⟨z, hz⟩ ↦ by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hz1 := hz.1
            rw [← sum_elim_comp_inl_inr z, eval_sum_elim, hz.2] at hz1
            exact (⟨z ∘ Sum.inl, hz.2⟩, ⟨z ∘ Sum.inr, eq_sub_of_add_eq' hz1⟩)
          invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨Sum.elim x y, by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_def,
              Sum.elim_inl]
            refine ⟨?_, hx⟩
            rw [eval_sum_elim, hx, hy, add_sub_cancel]⟩
          left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sum_elim_comp_inl_inr z)
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_prod,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hs_card : #s = p ^ (Nat.card σ₁ + Nat.card σ₂ - 1) := by
      simpa [s, p, Nat.card_sum, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using
        isPermutation_iff.mp hsum α
    have hnat : ∑ c : F, A c * B (α - c) = p ^ (Nat.card σ₁ + Nat.card σ₂ - 1) := by
      rw [← hs_card, hfib_sum]
      exact Finset.sum_congr rfl fun c _ ↦ (hterm c).symm
    exact_mod_cast hnat
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let a : ZMod p → ℤ := fun k ↦ (A (eF k) : ℤ)
  let b : ZMod p → ℤ := fun l ↦ (B (eF l) : ℤ)
  let S₁ : ℂ := ∑ k : ZMod p, (a k : ℂ) * ζ ^ k.val
  let S₂ : ℂ := ∑ l : ZMod p, (b l : ℂ) * ζ ^ l.val
  have hprod : S₁ * S₂ = 0 := by
    have h1 : S₁ * S₂ = ∑ k : ZMod p, ∑ l : ZMod p,
        ((a k * b l : ℤ) : ℂ) * ζ ^ (k + l).val := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [cexp_pow_zmod_add p ζ hζ.pow_eq_one k l, Int.cast_mul]; ring
    have h2 : (∑ k : ZMod p, ∑ l : ZMod p, ((a k * b l : ℤ) : ℂ) * ζ ^ (k + l).val) =
        ∑ r : ZMod p, (∑ k : ZMod p, ((a k * b (r - k) : ℤ) : ℂ)) * ζ ^ r.val := by
      have hshift : ∀ k : ZMod p,
          (∑ l : ZMod p, ((a k * b l : ℤ) : ℂ) * ζ ^ (k + l).val) =
            ∑ r : ZMod p, ((a k * b (r - k) : ℤ) : ℂ) * ζ ^ r.val := fun k ↦ by
        have hsub : (∑ l : ZMod p, ((a k * b l : ℤ) : ℂ) * ζ ^ (k + l).val) =
            ∑ l : ZMod p, ((a k * b ((k + l) - k) : ℤ) : ℂ) * ζ ^ (k + l).val := by
          simp_rw [add_sub_cancel_left]
        exact hsub.trans (Equiv.sum_comp (Equiv.addLeft k)
          (fun r : ZMod p ↦ ((a k * b (r - k) : ℤ) : ℂ) * ζ ^ r.val))
      simp_rw [hshift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
    have h3 : ∀ r : ZMod p, (∑ k : ZMod p, ((a k * b (r - k) : ℤ) : ℂ)) =
        ((p ^ (Nat.card σ₁ + Nat.card σ₂ - 1) : ℤ) : ℂ) := fun r ↦ by
      have hint : ∑ k : ZMod p, a k * b (r - k) = (p ^ (Nat.card σ₁ + Nat.card σ₂ - 1) : ℤ) := by
        have hcomp : ∑ k : ZMod p, (A (eF k) : ℤ) * (B (eF r - eF k) : ℤ) =
            ∑ c : F, (A c : ℤ) * (B (eF r - c) : ℤ) :=
          Equiv.sum_comp eF.toEquiv (fun c : F ↦ (A c : ℤ) * (B (eF r - c) : ℤ))
        simpa only [a, b, map_sub] using hcomp.trans (hconv (eF r))
      exact_mod_cast hint
    rw [h1, h2]
    simp_rw [h3]
    rw [← Finset.mul_sum]
    have hgeom : (∑ r : ZMod p, ζ ^ r.val) = 0 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      have hfin : (∑ r : ZMod p, ζ ^ r.val) = ∑ i ∈ Finset.range p, ζ ^ i := by
        refine Finset.sum_bij (fun r _ ↦ r.val) (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
          (fun _ _ _ _ h ↦ ZMod.val_injective p h)
          (fun i hi ↦ ⟨i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
          (fun _ _ ↦ rfl)
      rw [hfin, hζ.geom_sum_eq_zero hp.one_lt]
    rw [hgeom, mul_zero]
  rcases mul_eq_zero.mp hprod with hS₁ | hS₂
  · exact Or.inl (isPermutation_of_sum_root_eq_zero hp eF hζ g hS₁)
  · exact Or.inr (isPermutation_of_sum_root_eq_zero hp eF hζ h hS₂)

/-- **Lidl–Niederreiter direct-sum theorem** over `Fin (m + n)` (`0 < m`, `0 < n`) and a prime
finite field $F$: `rename (Fin.castAdd n) g + rename (Fin.natAdd m) h` is a permutation polynomial
if and only if $g$ is a permutation polynomial or $h$ is a permutation polynomial. -/
theorem isPermutation_rename_castAdd_add_rename_natAdd_iff_of_prime {F : Type*}
    [Field F] [Fintype F] (hp : Nat.Prime (Fintype.card F)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (g : MvPolynomial (Fin m) F) (h : MvPolynomial (Fin n) F) :
    (MvPolynomial.rename (Fin.castAdd n) g +
      MvPolynomial.rename (Fin.natAdd m) h).IsPermutation ↔
      g.IsPermutation ∨ h.IsPermutation := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← rename_finSumFinEquiv_sum, isPermutation_rename_iff finSumFinEquiv]
  exact isPermutation_rename_inl_add_rename_inr_iff_of_prime hp g h

end DirectSum

section Witnesses

/-- Over any commutative ring $R$, the bivariate linear polynomial $X_0 + X_1$ is a local
permutation polynomial. -/
theorem isLocalPermutation_X_add_X {R : Type*} [CommRing R] :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).IsLocalPermutation := by
  rw [isLocalPermutation_iff]
  intro i a
  fin_cases i
  · change (slicePoly
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) 0 a).IsPermutation
    have hslice : slicePoly (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) 0 a =
        Polynomial.C 1 * Polynomial.X + Polynomial.C (a 1) := by
      simp [slicePoly_add, slicePoly_X_self, slicePoly_X_of_ne]
    rw [hslice]
    exact isUnit_one.isPermutation_C_mul_X_add_C (a 1)
  · change (slicePoly
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) 1 a).IsPermutation
    have hslice : slicePoly (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) 1 a =
        Polynomial.C 1 * Polynomial.X + Polynomial.C (a 0) := by
      simp [slicePoly_add, slicePoly_X_self, slicePoly_X_of_ne, add_comm]
    rw [hslice]
    exact isUnit_one.isPermutation_C_mul_X_add_C (a 0)

/-- Over any commutative ring $R$, the bivariate linear polynomial $X_0 + X_1$ is a permutation
polynomial. -/
theorem isPermutation_X_add_X {R : Type*} [CommRing R] :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).IsPermutation :=
  (isLocalPermutation_X_add_X (R := R)).isPermutation

/-- Over any finite field $F$, the polynomial $X_0^{|F| - 1} + X_1$ is a permutation polynomial. -/
theorem isPermutation_X_pow_card_sub_one_add_X {F : Type*} [Field F] [Fintype F] :
    (MvPolynomial.X 0 ^ (Fintype.card F - 1) + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) F).IsPermutation := by
  let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ (Fintype.card F - 1)
  let h : MvPolynomial (Fin 1) F := MvPolynomial.X 0
  have hh : h.IsPermutation := (isPermutation_fin_one_iff h).mp (by simp [h])
  have heq : MvPolynomial.rename (Fin.castAdd 1) g + MvPolynomial.rename (Fin.natAdd 1) h =
      (MvPolynomial.X 0 ^ (Fintype.card F - 1) + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) := by
    simp [g, h]
  rw [← heq]
  exact isPermutation_rename_castAdd_add_rename_natAdd_of_or one_pos one_pos (Or.inr hh)

/-- When $|F| > 2$, $X_0^{|F| - 1} + X_1$ is not a local permutation polynomial, separating
`MvPolynomial.IsPermutation` from `MvPolynomial.IsLocalPermutation`. -/
theorem not_isLocalPermutation_X_pow_card_sub_one_add_X {F : Type*} [Field F] [Fintype F]
    (hq : 2 < Fintype.card F) :
    ¬ (MvPolynomial.X 0 ^ (Fintype.card F - 1) + MvPolynomial.X 1 :
        MvPolynomial (Fin 2) F).IsLocalPermutation := by
  intro hloc
  have hslice_perm := hloc 0 0
  have hslice : slicePoly
      (MvPolynomial.X 0 ^ (Fintype.card F - 1) + MvPolynomial.X 1 : MvPolynomial (Fin 2) F) 0 0 =
      Polynomial.X ^ (Fintype.card F - 1) := by classical simp [slicePoly]
  rw [hslice, FiniteField.isPermutation_X_pow_iff (by omega : 0 < Fintype.card F - 1),
    Nat.card_eq_fintype_card, Nat.coprime_self] at hslice_perm
  omega

/-- Counterexample to the converse of the Lidl–Niederreiter direct-sum theorem over the non-prime
field `GaloisField 2 2` ($|F| = 4$): with $\omega \in \mathbb{F}_4$ satisfying
$\omega^2 + \omega + 1 = 0$, $g(X_0) = X_0^2 + X_0$ and $h(X_0) = \omega X_0^2 + \omega X_0$ are
not permutation polynomials, yet $g(X_0) + h(X_1)$ is a permutation polynomial. -/
theorem exists_isPermutation_sum_of_not_isPermutation_galoisField :
    ∃ (g h : MvPolynomial (Fin 1) (GaloisField 2 2)),
      ¬ g.IsPermutation ∧ ¬ h.IsPermutation ∧
        (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsPermutation ∧
        (MvPolynomial.rename (Fin.castAdd 1) g +
          MvPolynomial.rename (Fin.natAdd 1) h).IsPermutation := by
  let F := GaloisField 2 2
  have hcard4 : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard4
  let e : ZMod 2 × ZMod 2 ≃+ F := TauCeti.zmodTwoProdAddEquiv hcard4 hω
  let g : MvPolynomial (Fin 1) F := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0
  let h : MvPolynomial (Fin 1) F := MvPolynomial.C ω * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C ω * MvPolynomial.X 0
  have hg_eval : ∀ a b : ZMod 2, MvPolynomial.eval (fun _ ↦ e (a, b)) g = (b.val : F) := by
    intro a b
    have hcases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard4
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · have h0 : e (0, 0) = 0 := map_zero e; simp [g, h0]
    · simp only [g, e, TauCeti.zmodTwoProdAddEquiv_apply_zero_one, MvPolynomial.eval_add,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, ZMod.val_one, Nat.cast_one]
      linear_combination hω - h2
    · simp only [g, e, TauCeti.zmodTwoProdAddEquiv_apply_one_zero, MvPolynomial.eval_add,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, one_pow, ZMod.val_zero, Nat.cast_zero]
      linear_combination h2
    · simp only [g, e, TauCeti.zmodTwoProdAddEquiv_apply_one_one, MvPolynomial.eval_add,
        MvPolynomial.eval_pow, MvPolynomial.eval_X, ZMod.val_one, Nat.cast_one]
      linear_combination TauCeti.sq_sq_add_sq_add_one_eq_zero hω - h2
  have hh_eval : ∀ c d : ZMod 2, MvPolynomial.eval (fun _ ↦ e (c, d)) h = (d.val : F) * ω := by
    intro c d
    have h1 : MvPolynomial.eval (fun _ ↦ e (c, d)) h =
        ω * MvPolynomial.eval (fun _ ↦ e (c, d)) g := by
      simp only [h, g, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_pow, MvPolynomial.eval_X]; ring
    rw [h1, hg_eval c d, mul_comm]
  have hnot : ∀ p : MvPolynomial (Fin 1) F,
      MvPolynomial.eval (fun _ ↦ e (0, 0)) p = MvPolynomial.eval (fun _ ↦ e (1, 0)) p →
      ¬ p.IsPermutation := by
    intro p hp
    rw [← isPermutation_fin_one_iff, Polynomial.isPermutation_iff]
    intro hbij
    have hev : ∀ x : F,
        (MvPolynomial.uniqueAlgEquiv F (Fin 1) p).eval x = MvPolynomial.eval (fun _ ↦ x) p :=
      fun x ↦ MvPolynomial.eval₂_uniqueAlgEquiv
        (R := F) (S := F) (σ := Fin 1) (φ := RingHom.id F) (a := fun _ ↦ x)
    rw [← hev, ← hev] at hp
    exact absurd (congrArg Prod.fst (e.injective (hbij.1 hp))) (by decide)
  have hg_not : ¬ g.IsPermutation := hnot g (by rw [hg_eval 0 0, hg_eval 1 0])
  have hh_not : ¬ h.IsPermutation := hnot h (by rw [hh_eval 0 0, hh_eval 1 0])
  have hsum_perm :
      (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h).IsPermutation := by
    rw [isPermutation_iff]
    intro α
    obtain ⟨⟨u, v⟩, huv⟩ := e.surjective α
    have hfib_eq : {z : Fin 1 ⊕ Fin 1 → F //
        MvPolynomial.eval z (MvPolynomial.rename Sum.inl g + MvPolynomial.rename Sum.inr h) = α} ≃
        ZMod 2 × ZMod 2 :=
      { toFun := fun z ↦
          ((e.symm (z.val (Sum.inl 0))).1, (e.symm (z.val (Sum.inr 0))).1)
        invFun := fun ⟨a, c⟩ ↦
          ⟨Sum.elim (fun _ ↦ e (a, u)) (fun _ ↦ e (c, v)), by
            rw [eval_sum_elim, hg_eval a u, hh_eval c v,
              ← TauCeti.zmodTwoProdAddEquiv_apply hcard4 hω u v]
            exact huv⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
          obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (z (Sum.inl 0))
          obtain ⟨⟨c, d⟩, hcd⟩ := e.surjective (z (Sum.inr 0))
          have hzelim : Sum.elim (fun _ : Fin 1 ↦ e (a, b)) (fun _ : Fin 1 ↦ e (c, d)) = z := by
            ext x; rcases x with i | j
            · rw [Fin.eq_zero i]; exact hab
            · rw [Fin.eq_zero j]; exact hcd
          have hz' := hz
          rw [← hzelim, eval_sum_elim, hg_eval a b, hh_eval c d,
            ← TauCeti.zmodTwoProdAddEquiv_apply hcard4 hω b d, ← huv] at hz'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.injective hz')
          have hab' : e.symm (z (Sum.inl 0)) = (a, b) := (e.symm_apply_eq).mpr hab.symm
          have hcd' : e.symm (z (Sum.inr 0)) = (c, d) := (e.symm_apply_eq).mpr hcd.symm
          ext x; rcases x with i | j
          · dsimp only; rw [hab', hcd', Fin.eq_zero i]; exact hab
          · dsimp only; rw [hab', hcd', Fin.eq_zero j]; exact hcd
        right_inv := fun ⟨a, c⟩ ↦ by simp }
    rw [Nat.card_congr hfib_eq, Nat.card_prod, Nat.card_zmod, Nat.card_sum, hcard4]
    norm_num
  refine ⟨g, h, hg_not, hh_not, hsum_perm, ?_⟩
  rw [← rename_finSumFinEquiv_sum, isPermutation_rename_iff finSumFinEquiv]
  exact hsum_perm

end Witnesses

end MvPolynomial
