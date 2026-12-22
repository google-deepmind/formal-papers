module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import TauCeti.RingTheory.Derivation.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Logic.Equiv.Fintype
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Locally Nilpotent Derivations, Plinth Ideals, Slices, and Coordinate Rank

Foundational algebra of locally nilpotent derivations, kernel subalgebras, automorphism
conjugation, plinth ideals, slices, irreducibility, coordinate rank on `R[X_ι]`, and unique
factorization transfer to derivation kernels (`ker(D)`).

## Main declarations

- `Derivation.IsLocallyNilpotent`, `Derivation.locallyNilpotentSubalgebra`,
  `MvPolynomial.isLocallyNilpotent_iff_forall_X`, `Derivation.isLocallyNilpotent_pderiv`.
- `Derivation.kerSubalgebra`, `Derivation.kerSubalgebraAlgEquiv`,
  `Derivation.isLocallyNilpotent_conjAlgEquiv_iff`.
- `Derivation.plinthIdeal`, `Derivation.plinthIdeal_eq_top_iff`,
  `Derivation.plinthIdeal_eq_bot_iff`, `Derivation.slicePolyAlgEquivOfRatAlgebra`,
  `Derivation.slicePolyAlgEquiv`.
- `Derivation.IsIrreducible`, `MvPolynomial.isIrreducible_derivation_iff`, `Derivation.rank`,
  `Derivation.rank_le_iff`, `Derivation.rank_eq_zero_iff`, `Derivation.rank_conjAlgEquiv`,
  `Derivation.rank_fin_le_iff`, `Derivation.rank_pderiv_eq_one`.
- `Derivation.mul_mem_kerSubalgebra_iff`, `Derivation.mem_kerSubalgebra_of_isUnit`,
  `Derivation.smul_isLocallyNilpotent_iff`, `Derivation.isUnit_kerSubalgebra_iff`,
  `Derivation.dvd_kerSubalgebra_iff`, `Derivation.irreducible_kerSubalgebra_iff`,
  `Derivation.prime_kerSubalgebra_of_prime`, `Derivation.uniqueFactorizationMonoid_kerSubalgebra`,
  `Derivation.prime_kerSubalgebra_iff`, `Derivation.associated_kerSubalgebra_iff`,
  `Derivation.emultiplicity_kerSubalgebra_eq`.
- `Derivation.exists_nontrivial_isLocallyNilpotent_and_not_isLocallyNilpotent`,
  `Derivation.exists_nontrivial_isIrreducible_and_not_isIrreducible`.

## References

* Angelo Bianchi, Adriana Freitas, Marcelo Veloso, *On the tame isotropy group of a derivation*,
  arXiv:2501.10520 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

/-! ### 1. Local nilpotency -/

namespace Derivation
section Semiring
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem iterate_eq_zero_of_le {D : Derivation R A A} {a : A} {n m : ℕ} (hnm : n ≤ m)
    (hn : (⇑D)^[n] a = 0) : (⇑D)^[m] a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm, Function.iterate_add_apply, hn, iterate_map_zero]

/-- An `R`-derivation `D` on a commutative `R`-algebra `A` is locally nilpotent if every element
of `A` is annihilated by some iterate of `D`. -/
def IsLocallyNilpotent (D : Derivation R A A) : Prop :=
  ∀ a : A, ∃ n : ℕ, (⇑D)^[n] a = 0

@[simp, grind =] theorem isLocallyNilpotent_iff (D : Derivation R A A) :
    D.IsLocallyNilpotent ↔ ∀ a : A, ∃ n : ℕ, (⇑D)^[n] a = 0 := Iff.rfl

/-- The `R`-subalgebra $\mathrm{Nil}(D) \subseteq A$ consisting of elements annihilated by some
iterate of `D`. -/
def locallyNilpotentSubalgebra (D : Derivation R A A) : Subalgebra R A where
  carrier := {a : A | ∃ n : ℕ, (⇑D)^[n] a = 0}
  mul_mem' ha hb := by exact D.exists_iterate_mul_eq_zero ha hb
  one_mem' := ⟨1, D.map_one_eq_zero⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, by rw [iterate_map_add, iterate_eq_zero_of_le (le_max_left n m) hn,
      iterate_eq_zero_of_le (le_max_right n m) hm, add_zero]⟩
  zero_mem' := ⟨0, rfl⟩
  algebraMap_mem' r := ⟨1, D.map_algebraMap r⟩

theorem locallyNilpotentSubalgebra_def (D : Derivation R A A) :
    (D.locallyNilpotentSubalgebra : Set A) = {a : A | ∃ n : ℕ, (⇑D)^[n] a = 0} := rfl

@[simp, grind =] theorem mem_locallyNilpotentSubalgebra_iff (D : Derivation R A A) (a : A) :
    a ∈ D.locallyNilpotentSubalgebra ↔ ∃ n : ℕ, (⇑D)^[n] a = 0 := Iff.rfl
end Semiring
end Derivation

namespace MvPolynomial
/-- An `R`-derivation `D` on `R[X_ι]` is locally nilpotent if and only if every indeterminate
`X i` is annihilated by some iterate of `D`. -/
theorem isLocallyNilpotent_iff_forall_X {R ι : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    D.IsLocallyNilpotent ↔ ∀ i : ι, ∃ n : ℕ, (⇑D)^[n] (MvPolynomial.X i) = 0 := by
  refine ⟨fun hD i ↦ hD (X i), fun hX ↦ ?_⟩
  rw [Derivation.isLocallyNilpotent_iff]
  exact D.exists_iterate_eq_zero_of_adjoin_eq_top adjoin_range_X
    (by rintro _ ⟨i, rfl⟩; exact hX i)
end MvPolynomial

namespace Derivation
/-- Every formal partial derivative $\partial_i = \partial / \partial X_i$ on `R[X_ι]` is locally
nilpotent. -/
theorem isLocallyNilpotent_pderiv (R : Type*) [CommSemiring R] {ι : Type*} (i : ι) :
    (MvPolynomial.pderiv i :
      Derivation R (MvPolynomial ι R) (MvPolynomial ι R)).IsLocallyNilpotent := by
  classical
  rw [MvPolynomial.isLocallyNilpotent_iff_forall_X]
  refine fun j ↦ ⟨2, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp

/-! ### 2. Kernel subalgebra and automorphism conjugation -/

section KernelAndConjugation
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The kernel `R`-subalgebra $\ker(D) = \{a \in A \mid D(a) = 0\} \subseteq A$ of an
`R`-derivation `D`. -/
def kerSubalgebra (D : Derivation R A A) : Subalgebra R A where
  carrier := {a : A | D a = 0}
  mul_mem' {a b} ha hb := by
    change D (a * b) = 0; rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by change D (a + b) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' r := D.map_algebraMap r

theorem kerSubalgebra_def (D : Derivation R A A) :
    (D.kerSubalgebra : Set A) = {a : A | D a = 0} := rfl

@[simp, grind =] theorem mem_kerSubalgebra_iff (D : Derivation R A A) (a : A) :
    a ∈ D.kerSubalgebra ↔ D a = 0 := Iff.rfl

@[simp, grind =]
theorem kerSubalgebra_zero : (0 : Derivation R A A).kerSubalgebra = ⊤ := by ext a; simp

/-- Elements of `Derivation.kerSubalgebra` commute as left factors through `D`: if
`a ∈ D.kerSubalgebra`, then `D (a * b) = a * D b`. -/
theorem map_mul_of_mem_kerSubalgebra_left {D : Derivation R A A} {a : A}
    (ha : a ∈ D.kerSubalgebra) (b : A) : D (a * b) = a * D b := by
  rw [D.leibniz, (D.mem_kerSubalgebra_iff a).mp ha, smul_zero, add_zero, smul_eq_mul]

theorem conjAlgEquiv_def (D : Derivation R A A) (σ : A ≃ₐ[R] A) :
    (D.conjAlgEquiv σ).toLinearMap =
      σ.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp σ.symm.toLinearEquiv.toLinearMap) := by
  ext a; simp [conjAlgEquiv_apply]

@[simp, grind =]
theorem conjAlgEquiv_refl (D : Derivation R A A) : D.conjAlgEquiv AlgEquiv.refl = D := by
  ext a; simp

/-- Conjugating a derivation along `σ.trans τ` agrees with successive conjugation by `σ` and `τ`. -/
theorem conjAlgEquiv_trans (D : Derivation R A A) (σ τ : A ≃ₐ[R] A) :
    D.conjAlgEquiv (σ.trans τ) = (D.conjAlgEquiv σ).conjAlgEquiv τ := by ext a; simp

/-- Iterates of a conjugate derivation satisfy $(D^\sigma)^n(a) = \sigma(D^n(\sigma^{-1}(a)))$. -/
theorem iterate_conjAlgEquiv_apply (D : Derivation R A A) (σ : A ≃ₐ[R] A) (n : ℕ) (a : A) :
    (⇑(D.conjAlgEquiv σ))^[n] a = σ ((⇑D)^[n] (σ.symm a)) := by
  induction n with
  | zero => exact (σ.apply_symm_apply a).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjAlgEquiv_apply,
      σ.symm_apply_apply]

/-- Conjugation by an `R`-algebra automorphism preserves `Derivation.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_conjAlgEquiv_iff (D : Derivation R A A) (σ : A ≃ₐ[R] A) :
    (D.conjAlgEquiv σ).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (σ a)
    rw [iterate_conjAlgEquiv_apply, σ.symm_apply_apply] at hn
    exact ⟨n, σ.injective (hn.trans (map_zero σ).symm)⟩
  · obtain ⟨n, hn⟩ := h (σ.symm a)
    exact ⟨n, by rw [iterate_conjAlgEquiv_apply, hn, map_zero]⟩

/-- An `R`-algebra automorphism `σ` restricts to an `R`-algebra isomorphism
$\ker(D) \simeq_R \ker(D^\sigma)$. -/
noncomputable def kerSubalgebraAlgEquiv (D : Derivation R A A) (σ : A ≃ₐ[R] A) :
    D.kerSubalgebra ≃ₐ[R] (D.conjAlgEquiv σ).kerSubalgebra where
  toFun x := ⟨σ x.val, by
    rw [mem_kerSubalgebra_iff, conjAlgEquiv_apply, σ.symm_apply_apply,
      (D.mem_kerSubalgebra_iff x.val).mp x.property, map_zero]⟩
  invFun y := ⟨σ.symm y.val, by
    have hy : σ (D (σ.symm y.val)) = 0 := by
      have h := (mem_kerSubalgebra_iff (D.conjAlgEquiv σ) y.val).mp y.property
      rwa [conjAlgEquiv_apply] at h
    exact σ.injective (by rwa [map_zero])⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (σ.apply_symm_apply y.val)
  map_mul' x₁ x₂ := Subtype.ext (map_mul σ x₁.val x₂.val)
  map_add' x₁ x₂ := Subtype.ext (map_add σ x₁.val x₂.val)
  map_smul' r x := Subtype.ext (_root_.map_smul σ r x.val)

/-- Pointwise coercion of `Derivation.kerSubalgebraAlgEquiv` to the ambient algebra `A`. -/
@[simp, grind =]
theorem kerSubalgebraAlgEquiv_apply (D : Derivation R A A) (σ : A ≃ₐ[R] A) (x : D.kerSubalgebra) :
    (D.kerSubalgebraAlgEquiv σ x : A) = σ x.val := rfl

@[simp, grind =] theorem kerSubalgebraAlgEquiv_symm_apply (D : Derivation R A A) (σ : A ≃ₐ[R] A)
    (y : (D.conjAlgEquiv σ).kerSubalgebra) :
    ((D.kerSubalgebraAlgEquiv σ).symm y : A) = σ.symm y.val := rfl
end KernelAndConjugation

/-! ### 3. Plinth ideal and the Algebraic Slice Theorem -/

section PlinthIdeal
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The plinth ideal $\mathrm{pl}(D) = \ker(D) \cap D(A)$ of a derivation `D`, realized as an
ideal of `D.kerSubalgebra`. -/
def plinthIdeal (D : Derivation R A A) : Ideal D.kerSubalgebra where
  carrier := {x : D.kerSubalgebra | ∃ g : A, D g = (x : A)}
  add_mem' := by rintro x y ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩; exact ⟨g₁ + g₂, by simp [hg₁, hg₂]⟩
  zero_mem' := ⟨0, map_zero D⟩
  smul_mem' := by
    rintro c x ⟨g, hg⟩
    exact ⟨(c : A) * g, by
      rw [D.map_mul_of_mem_kerSubalgebra_left c.property, hg, smul_eq_mul, Subalgebra.coe_mul]⟩

theorem plinthIdeal_def (D : Derivation R A A) :
    (D.plinthIdeal : Set D.kerSubalgebra) = {x : D.kerSubalgebra | ∃ g : A, D g = (x : A)} := rfl

@[simp, grind =] theorem mem_plinthIdeal_iff (D : Derivation R A A) (x : D.kerSubalgebra) :
    x ∈ D.plinthIdeal ↔ ∃ g : A, D g = (x : A) := Iff.rfl

/-- The plinth ideal equals `⊤` if and only if `D` admits a slice `s ∈ A` with `D s = 1`. -/
theorem plinthIdeal_eq_top_iff (D : Derivation R A A) :
    D.plinthIdeal = ⊤ ↔ ∃ s : A, D s = 1 := by
  rw [Ideal.eq_top_iff_one, mem_plinthIdeal_iff, OneMemClass.coe_one]

/-- For a locally nilpotent derivation `D`, the plinth ideal is `⊥` if and only if `D = 0`. -/
theorem plinthIdeal_eq_bot_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent) :
    D.plinthIdeal = ⊥ ↔ D = 0 := by
  classical
  refine ⟨fun hbot ↦ ?_, fun h0 ↦ ?_⟩
  · ext a
    rw [zero_apply]
    by_contra ha
    have hn0 : Nat.find (hD a) ≠ 0 := fun h0 ↦
      ha (by rw [show a = 0 by simpa [h0] using Nat.find_spec (hD a), map_zero])
    have hn1 : Nat.find (hD a) ≠ 1 := fun h1 ↦ ha (by simpa [h1] using Nat.find_spec (hD a))
    let k : ℕ := Nat.find (hD a) - 2
    have hk_eq : k + 2 = Nat.find (hD a) := by omega
    let g : A := (⇑D)^[k] a
    have hDg_ne : D g ≠ 0 :=
      by simpa [g, Function.iterate_succ_apply'] using Nat.find_min (hD a) (by omega : k + 1 < _)
    have hDDg : D (D g) = 0 := by
      have hspec := Nat.find_spec (hD a)
      rw [← hk_eq] at hspec; simpa [g, Function.iterate_succ_apply'] using hspec
    have hmem : (⟨D g, hDDg⟩ : D.kerSubalgebra) ∈ D.plinthIdeal := ⟨g, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact hDg_ne (congr_arg Subtype.val hmem)
  · subst h0; rw [Submodule.eq_bot_iff]; rintro x ⟨g, hg⟩; exact Subtype.ext hg.symm

private def toKerSubalgebraDerivation (D : Derivation R A A) : Derivation D.kerSubalgebra A A where
  toLinearMap :=
    { toFun := D
      map_add' := map_add D
      map_smul' := fun c a ↦ D.map_mul_of_mem_kerSubalgebra_left c.property a }
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz
end PlinthIdeal

section SliceRatAlgebra
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

private theorem map_ratSmul_derivation (D : Derivation R A A) (q : ℚ) (a : A) :
    D (q • a) = q • D a :=
  D.toLinearMap.toAddMonoidHom.toRatLinearMap.map_smul q a

private noncomputable def sliceRetraction {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : A →ₐ[D.kerSubalgebra] D.kerSubalgebra :=
  let D₀ : Derivation D.kerSubalgebra A A := D.toKerSubalgebraDerivation
  let π : A →ₐ[D.kerSubalgebra] A :=
    ((Polynomial.aeval (-s)).restrictScalars D.kerSubalgebra).comp (D₀.taylorExpPolynomial hD)
  have hπ : ∀ a : A, π a ∈ D.kerSubalgebra := fun a ↦ by
    rw [mem_kerSubalgebra_iff]
    obtain ⟨n, hn⟩ := hD a
    have hn1 : (⇑D₀)^[n + 1] a = 0 := by
      change (⇑D)^[n + 1] a = 0; rw [Function.iterate_succ_apply', hn, map_zero]
    have hcoe : (⇑D₀ : A → A) = ⇑D := rfl
    change D (Polynomial.aeval (-s) (D₀.taylorExpPolynomial hD a)) = 0
    rw [D₀.aeval_taylorExpPolynomial_eq_sum hD (-s) hn1, hcoe, map_sum]
    let F : ℕ → A := fun k ↦ (-s) ^ k * ((k ! : ℚ)⁻¹ • (⇑D)^[k + 1] a)
    have hterm : ∀ k : ℕ,
        D ((-s) ^ (k + 1) * (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a)) = F (k + 1) - F k := fun k ↦ by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.map_ratSmul_derivation,
        D.leibniz_pow, Nat.add_sub_cancel, map_neg, hs]
      simp only [smul_neg, smul_eq_mul, mul_one, nsmul_eq_mul, mul_neg]
      have hfac : ((k + 1 : ℕ) : ℚ) * (((k + 1)! : ℚ)⁻¹) = (k ! : ℚ)⁻¹ := by
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hk1, one_mul]
      have hscale : ((k + 1 : ℕ) : A) * (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a) =
          (k ! : ℚ)⁻¹ • (⇑D)^[k + 1] a := by
        rw [← nsmul_one (k + 1), ← Nat.cast_smul_eq_nsmul ℚ, smul_mul_smul_comm, one_mul, hfac]
      have h1 : (-s) ^ (k + 1) * (((k + 1)! : ℚ)⁻¹ • D ((⇑D)^[k + 1] a)) = F (k + 1) := by
        simp only [F, Function.iterate_succ_apply']
      have h2 : (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a) * (((k + 1 : ℕ) : A) * (-s) ^ k) = F k := by
        rw [show (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a) * (((k + 1 : ℕ) : A) * (-s) ^ k) =
          (-s) ^ k * (((k + 1 : ℕ) : A) * (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a)) by ring, hscale]
      rw [h1, h2, ← sub_eq_add_neg]
    rw [Finset.sum_range_succ']
    have h0 : D ((-s) ^ 0 * ((0 ! : ℚ)⁻¹ • (⇑D)^[0] a)) = F 0 := by simp [F]
    have htele : (∑ k ∈ Finset.range n,
        D ((-s) ^ (k + 1) * (((k + 1)! : ℚ)⁻¹ • (⇑D)^[k + 1] a))) = F n - F 0 := by
      simp_rw [hterm]; exact Finset.sum_range_sub F n
    have hFn : F n = 0 := by
      dsimp only [F]; rw [show (⇑D)^[n + 1] a = 0 from hn1, smul_zero, mul_zero]
    rw [h0, htele, hFn, zero_sub, neg_add_cancel]
  { toFun := fun a ↦ ⟨π a, hπ a⟩
    map_one' := Subtype.ext (map_one π)
    map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
    map_zero' := Subtype.ext (map_zero π)
    map_add' := fun a b ↦ Subtype.ext (map_add π a b)
    commutes' := fun c ↦ Subtype.ext (π.commutes c) }

private noncomputable def sliceInverseAlgHom {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : A →ₐ[D.kerSubalgebra] Polynomial D.kerSubalgebra :=
  (Polynomial.mapAlgHom (sliceRetraction hD hs)).comp
    (D.toKerSubalgebraDerivation.taylorExpPolynomial hD)

private theorem sliceInverseAlgHom_comp_aeval {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    (sliceInverseAlgHom hD hs).comp (Polynomial.aeval s) =
      AlgHom.id D.kerSubalgebra (Polynomial D.kerSubalgebra) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.coe_comp, Function.comp_apply, Polynomial.aeval_X, AlgHom.coe_id, id_eq]
  let D₀ : Derivation D.kerSubalgebra A A := D.toKerSubalgebraDerivation
  have hs2 : (⇑D₀)^[2] s = 0 := by change D (D s) = 0; rw [hs, D.map_one_eq_zero]
  have hEs : D₀.taylorExpPolynomial hD s = Polynomial.C s + Polynomial.X := by
    ext n; rw [D₀.coeff_taylorExpPolynomial hD s n]
    rcases n with _ | _ | n
    · simp
    · change (1 ! : ℚ)⁻¹ • D s = _; simp [hs]
    · rw [iterate_eq_zero_of_le (by omega : 2 ≤ n + 2) hs2, smul_zero, Polynomial.coeff_add,
        Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_of_ne_one (by omega)]
  have hπs : sliceRetraction hD hs s = 0 := by
    apply Subtype.ext
    change Polynomial.aeval (-s) (D₀.taylorExpPolynomial hD s) = 0
    rw [D₀.aeval_taylorExpPolynomial_eq_sum hD (-s) hs2, Finset.sum_range_succ,
      Finset.sum_range_one]
    change (-s) ^ 0 * ((0 ! : ℚ)⁻¹ • s) + (-s) ^ 1 * ((1 ! : ℚ)⁻¹ • D s) = 0; simp [hs]
  change Polynomial.map (sliceRetraction hD hs).toRingHom (D₀.taylorExpPolynomial hD s) =
    Polynomial.X
  rw [hEs, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hπs, Polynomial.C_0, zero_add]

private theorem aeval_comp_sliceInverseAlgHom {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    (Polynomial.aeval s : Polynomial D.kerSubalgebra →ₐ[D.kerSubalgebra] A).comp
      (sliceInverseAlgHom hD hs) = AlgHom.id D.kerSubalgebra A := by
  have hπ_iter : ∀ n : ℕ, ∀ b : A, (⇑D)^[n] b = 0 →
      (∀ i : ℕ, (sliceRetraction hD hs ((⇑D)^[i] b) : A) = 0) → b = 0 := fun n ↦ by
    induction n with
    | zero => exact fun _ hb _ ↦ hb
    | succ k ih =>
      intro b hb hπ
      have hDb : D b = 0 := ih (D b) (by simpa [Function.iterate_succ_apply] using hb) fun i ↦ by
        simpa [Function.iterate_succ_apply] using hπ (i + 1)
      exact (congr_arg Subtype.val ((sliceRetraction hD hs).commutes ⟨b, hDb⟩)).symm.trans (hπ 0)
  ext a
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq]
  let b : A := Polynomial.aeval s (sliceInverseAlgHom hD hs a) - a
  suffices hb0 : b = 0 from sub_eq_zero.mp hb0
  have hΨb : sliceInverseAlgHom hD hs b = 0 := by
    simp only [b, map_sub]
    simpa using sub_eq_zero.mpr
      (AlgHom.congr_fun (sliceInverseAlgHom_comp_aeval hD hs) (sliceInverseAlgHom hD hs a))
  obtain ⟨n, hn⟩ := hD b
  refine hπ_iter n b hn fun i ↦ ?_
  have hcoeff : ((sliceInverseAlgHom hD hs b).coeff i : A) = 0 := by
    rw [hΨb, Polynomial.coeff_zero, ZeroMemClass.coe_zero]
  simp only [sliceInverseAlgHom, AlgHom.coe_comp, Function.comp_apply, Polynomial.coe_mapAlgHom,
    Polynomial.coeff_map, RingHom.coe_coe,
    D.toKerSubalgebraDerivation.coeff_taylorExpPolynomial hD b i] at hcoeff
  let π_rat : A →ₗ[ℚ] A :=
    (AddMonoidHom.mk' (fun x : A ↦ (sliceRetraction hD hs x : A))
      (fun x y ↦ by simp)).toRatLinearMap
  have hsmul : (i ! : ℚ)⁻¹ • π_rat ((⇑D)^[i] b) = 0 := (π_rat.map_smul _ _).symm.trans hcoeff
  have hfac : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hres := congr_arg ((i ! : ℚ) • ·) hsmul
  rwa [smul_smul, mul_inv_cancel₀ hfac, one_smul, smul_zero] at hres

/-- **Algebraic Slice Theorem** (over any `ℚ`-algebra): for a locally nilpotent `R`-derivation
`D : A → A` admitting a slice `s ∈ A` with `D s = 1`, univariate polynomial evaluation at `s` is
an isomorphism of `D.kerSubalgebra`-algebras `(D.kerSubalgebra)[X] ≃ₐ[D.kerSubalgebra] A`. -/
noncomputable def slicePolyAlgEquivOfRatAlgebra {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : Polynomial D.kerSubalgebra ≃ₐ[D.kerSubalgebra] A :=
  AlgEquiv.ofBijective (Polynomial.aeval s) (by
    exact ⟨Function.LeftInverse.injective (g := sliceInverseAlgHom hD hs)
        (AlgHom.congr_fun (sliceInverseAlgHom_comp_aeval hD hs)),
      Function.RightInverse.surjective (g := sliceInverseAlgHom hD hs)
        (AlgHom.congr_fun (aeval_comp_sliceInverseAlgHom hD hs))⟩)

theorem slicePolyAlgEquivOfRatAlgebra_def {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) :
    (slicePolyAlgEquivOfRatAlgebra hD hs).toAlgHom = Polynomial.aeval s := rfl

@[simp, grind =]
theorem slicePolyAlgEquivOfRatAlgebra_apply {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) (P : Polynomial D.kerSubalgebra) :
    slicePolyAlgEquivOfRatAlgebra hD hs P = Polynomial.aeval s P := rfl

@[grind =]
theorem slicePolyAlgEquivOfRatAlgebra_X {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : slicePolyAlgEquivOfRatAlgebra hD hs Polynomial.X = s := by simp

@[grind =]
theorem slicePolyAlgEquivOfRatAlgebra_C {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) (c : D.kerSubalgebra) :
    slicePolyAlgEquivOfRatAlgebra hD hs (Polynomial.C c) = (c : A) := by simp

@[simp, grind =]
theorem slicePolyAlgEquivOfRatAlgebra_symm_self {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {s : A} (hs : D s = 1) : (slicePolyAlgEquivOfRatAlgebra hD hs).symm s = Polynomial.X :=
  (slicePolyAlgEquivOfRatAlgebra hD hs).injective (by simp)
end SliceRatAlgebra

section SliceCharZeroField
variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **Algebraic Slice Theorem** (over a characteristic-zero field `k`): for a locally nilpotent
`k`-derivation `D : A → A` admitting a slice `s ∈ A` with `D s = 1`, univariate evaluation at `s`
is an isomorphism of `D.kerSubalgebra`-algebras `(D.kerSubalgebra)[X] ≃ₐ[D.kerSubalgebra] A`. -/
noncomputable def slicePolyAlgEquiv {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) : Polynomial D.kerSubalgebra ≃ₐ[D.kerSubalgebra] A :=
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  slicePolyAlgEquivOfRatAlgebra hD hs

theorem slicePolyAlgEquiv_def {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) : (slicePolyAlgEquiv hD hs).toAlgHom = Polynomial.aeval s := rfl

@[simp, grind =]
theorem slicePolyAlgEquiv_apply {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) (P : Polynomial D.kerSubalgebra) :
    slicePolyAlgEquiv hD hs P = Polynomial.aeval s P := rfl

@[grind =] theorem slicePolyAlgEquiv_X {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) : slicePolyAlgEquiv hD hs Polynomial.X = s := by simp

@[grind =] theorem slicePolyAlgEquiv_C {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) (c : D.kerSubalgebra) :
    slicePolyAlgEquiv hD hs (Polynomial.C c) = (c : A) := by simp

@[simp, grind =]
theorem slicePolyAlgEquiv_symm_self {D : Derivation k A A} (hD : D.IsLocallyNilpotent) {s : A}
    (hs : D s = 1) : (slicePolyAlgEquiv hD hs).symm s = Polynomial.X :=
  (slicePolyAlgEquiv hD hs).injective (by simp)
end SliceCharZeroField

/-! ### 4. Irreducibility and coordinate rank -/

section Irreducibility
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- An `R`-derivation `D` on `A` is irreducible if every common divisor of the image of `D` in `A`
is a unit of `A`. -/
def IsIrreducible (D : Derivation R A A) : Prop :=
  ∀ a : A, (∀ x : A, a ∣ D x) → IsUnit a

@[simp, grind =] theorem isIrreducible_iff (D : Derivation R A A) :
    D.IsIrreducible ↔ ∀ a : A, (∀ x : A, a ∣ D x) → IsUnit a := Iff.rfl

/-- Conjugation by an `R`-algebra automorphism preserves `Derivation.IsIrreducible`. -/
theorem isIrreducible_conjAlgEquiv_iff (D : Derivation R A A) (σ : A ≃ₐ[R] A) :
    (D.conjAlgEquiv σ).IsIrreducible ↔ D.IsIrreducible := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have hu : IsUnit (σ a) := h (σ a) fun y ↦ by
      rw [conjAlgEquiv_apply]; exact map_dvd σ.toRingEquiv.toRingHom (ha (σ.symm y))
    simpa using hu.map σ.symm.toRingEquiv.toRingHom
  · have hu : IsUnit (σ.symm a) := h (σ.symm a) fun x ↦ by
      simpa [conjAlgEquiv_apply] using map_dvd σ.symm.toRingEquiv.toRingHom (ha (σ x))
    simpa using hu.map σ.toRingEquiv.toRingHom

/-- Any derivation `D` admitting a slice `s ∈ A` with `D s = 1` satisfies
`Derivation.IsIrreducible`. -/
theorem isIrreducible_of_exists_apply_eq_one {D : Derivation R A A} (hs : ∃ s : A, D s = 1) :
    D.IsIrreducible := by
  rcases hs with ⟨s, hs⟩; exact fun a ha ↦ isUnit_of_dvd_one (hs ▸ ha s)
end Irreducibility
end Derivation

namespace MvPolynomial
/-- An `R`-derivation `D` on `R[X_ι]` is irreducible if and only if every common divisor of
`{D (X i) | i : ι}` in `R[X_ι]` is a unit. -/
theorem isIrreducible_derivation_iff {R ι : Type*} [CommSemiring R]
    (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    D.IsIrreducible ↔
      ∀ a : MvPolynomial ι R, (∀ i : ι, a ∣ D (MvPolynomial.X i)) → IsUnit a := by
  refine ⟨fun h a ha ↦ h a fun f ↦ ?_, fun h a ha ↦ h a fun i ↦ ha (X i)⟩
  induction f using MvPolynomial.induction_on with
  | C r => rw [← algebraMap_eq, D.map_algebraMap]; exact dvd_zero a
  | add p q hp hq => rw [map_add]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_right (ha i) p) (dvd_mul_of_dvd_right hp (X i))
end MvPolynomial

namespace Derivation
section Rank
variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The coordinate rank $\mathrm{rank}(D) \in \mathbb{N}$ of an `R`-derivation `D` on `R[X_ι]`,
defined as the least `m : ℕ` for which some `R`-algebra automorphism `e` maps all but at most `m`
indeterminates into `D.kerSubalgebra`. -/
noncomputable def rank (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) : ℕ :=
  sInf {m : ℕ | m ≤ Fintype.card ι ∧
    ∃ (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (s : Finset ι),
      s.card ≤ m ∧ ∀ j : ι, j ∉ s → e (MvPolynomial.X j) ∈ D.kerSubalgebra}

theorem rank_def (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    D.rank = sInf {m : ℕ | m ≤ Fintype.card ι ∧
      ∃ (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (s : Finset ι),
        s.card ≤ m ∧ ∀ j : ι, j ∉ s → e (MvPolynomial.X j) ∈ D.kerSubalgebra} := rfl

/-- Characterization of upper bounds on `Derivation.rank`. -/
theorem rank_le_iff (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) {m : ℕ} :
    D.rank ≤ m ↔
      ∃ (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (s : Finset ι),
        s.card ≤ m ∧ ∀ j : ι, j ∉ s → e (MvPolynomial.X j) ∈ D.kerSubalgebra := by
  let S : Set ℕ := {k : ℕ | k ≤ Fintype.card ι ∧
    ∃ (e : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (s : Finset ι),
      s.card ≤ k ∧ ∀ j : ι, j ∉ s → e (MvPolynomial.X j) ∈ D.kerSubalgebra}
  have hne : S.Nonempty :=
    ⟨Fintype.card ι, le_rfl, AlgEquiv.refl, Finset.univ, Finset.card_univ.le, fun j hj ↦
      False.elim (hj (Finset.mem_univ j))⟩
  refine ⟨fun hle ↦ ?_, fun ⟨e, s, hs, hker⟩ ↦
    (Nat.sInf_le (s := S) ⟨Finset.card_le_univ s, e, s, le_rfl, hker⟩).trans hs⟩
  obtain ⟨_, e, s, hs, hker⟩ := Nat.sInf_mem hne
  exact ⟨e, s, hs.trans hle, hker⟩

/-- The coordinate rank of any derivation on `R[X_ι]` is at most `Fintype.card ι`. -/
theorem rank_le_card (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    D.rank ≤ Fintype.card ι :=
  D.rank_le_iff.mpr ⟨AlgEquiv.refl, Finset.univ, le_rfl, fun j hj ↦
    False.elim (hj (Finset.mem_univ j))⟩

/-- A derivation on `R[X_ι]` has coordinate rank `0` if and only if it is the zero derivation. -/
theorem rank_eq_zero_iff (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)) :
    D.rank = 0 ↔ D = 0 := by
  rw [← Nat.le_zero, D.rank_le_iff]
  refine ⟨fun ⟨e, s, hs, hker⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    have hconj0 : D.conjAlgEquiv e.symm = 0 :=
      MvPolynomial.derivation_ext fun j ↦ by
        have hj : e (MvPolynomial.X j) ∈ D.kerSubalgebra := hker j (by simp [hs0])
        rw [conjAlgEquiv_apply, AlgEquiv.symm_symm, (D.mem_kerSubalgebra_iff _).mp hj, map_zero,
          zero_apply]
    refine Derivation.ext fun p ↦ ?_
    have hp := DFunLike.congr_fun hconj0 (e.symm p)
    rw [conjAlgEquiv_apply, AlgEquiv.symm_symm, e.apply_symm_apply, zero_apply] at hp
    exact e.symm.injective (hp.trans (map_zero e.symm).symm)
  · subst h0; exact ⟨AlgEquiv.refl, ∅, le_rfl, fun j _ ↦ by simp⟩

@[simp, grind =]
theorem rank_zero : (0 : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)).rank = 0 :=
  (rank_eq_zero_iff 0).mpr rfl

private theorem rank_conjAlgEquiv_le (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R))
    (σ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    (D.conjAlgEquiv σ).rank ≤ D.rank := by
  obtain ⟨e, s, hs, hker⟩ := D.rank_le_iff.mp le_rfl
  refine (D.conjAlgEquiv σ).rank_le_iff.mpr ⟨e.trans σ, s, hs, fun j hj ↦ ?_⟩
  rw [mem_kerSubalgebra_iff, AlgEquiv.trans_apply, conjAlgEquiv_apply, σ.symm_apply_apply,
    (D.mem_kerSubalgebra_iff _).mp (hker j hj), map_zero]

/-- Coordinate rank is invariant under conjugation by `R`-algebra automorphisms of `R[X_ι]`. -/
theorem rank_conjAlgEquiv (D : Derivation R (MvPolynomial ι R) (MvPolynomial ι R))
    (σ : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    (D.conjAlgEquiv σ).rank = D.rank := by
  refine le_antisymm (rank_conjAlgEquiv_le D σ) ?_
  have h := rank_conjAlgEquiv_le (D.conjAlgEquiv σ) σ.symm
  rwa [← conjAlgEquiv_trans, AlgEquiv.self_trans_symm, conjAlgEquiv_refl] at h

/-- Over a nontrivial commutative semiring `R`, every formal partial derivative `pderiv i` on
`R[X_ι]` (`[Fintype ι]`) has coordinate rank `1`. -/
theorem rank_pderiv_eq_one [Nontrivial R] (i : ι) :
    (MvPolynomial.pderiv i : Derivation R (MvPolynomial ι R) (MvPolynomial ι R)).rank = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine rank_le_iff _ |>.mpr ⟨AlgEquiv.refl, {i}, by simp, fun j hj ↦ ?_⟩
    rw [mem_kerSubalgebra_iff, AlgEquiv.coe_refl, id_eq]
    exact MvPolynomial.pderiv_X_of_ne (Finset.notMem_singleton.mp hj)
  · refine Nat.one_le_iff_ne_zero.mpr ?_
    rw [ne_eq, rank_eq_zero_iff]; intro h0
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X i)
    rw [MvPolynomial.pderiv_X_self, zero_apply] at h1; exact one_ne_zero h1
end Rank

section RankFin
/-- On `R[X_0, ..., X_{n-1}]` with `m ≤ n`, a derivation `D` satisfies `D.rank ≤ m` if and only if
some `R`-algebra automorphism sends `X_i` into `D.kerSubalgebra` for all `m ≤ i < n`. -/
theorem rank_fin_le_iff {R : Type*} [CommSemiring R] {n m : ℕ} (hm : m ≤ n)
    (D : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) :
    D.rank ≤ m ↔
      ∃ e : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R,
        ∀ i : Fin n, m ≤ (i : ℕ) → e (MvPolynomial.X i) ∈ D.kerSubalgebra := by
  rw [D.rank_le_iff]
  let u : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hm)
  have hu_card : u.card = m := by simp [u]
  have hmem_u : ∀ i : Fin n, i ∈ u ↔ (i : ℕ) < m := fun i ↦ by
    simp only [u, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩⟩
  refine ⟨fun ⟨e, s, hs, hker⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨e, u, hu_card.le, fun j hj ↦
    he j (by rwa [hmem_u, not_lt] at hj)⟩⟩
  obtain ⟨t, hst, ht_card⟩ := Finset.exists_superset_card_eq hs (by simpa using hm)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq u t (hu_card.trans ht_card.symm)
  refine ⟨(MvPolynomial.renameEquiv R σ).trans e, fun i hi ↦ ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  refine hker (σ i) fun hmem_s ↦ ?_
  obtain ⟨k, hk_u, hk_eq⟩ := Finset.mem_map.mp (hσ ▸ hst hmem_s)
  have hi_lt : (i : ℕ) < m := (hmem_u i).mp (σ.injective hk_eq ▸ hk_u)
  omega
end RankFin

/-! ### 5. Factorial closedness and UFD transfer on `D.kerSubalgebra` -/

section NilpDeg
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private noncomputable def nilpDeg {D : Derivation R A A} (hD : D.IsLocallyNilpotent) (z : A) : ℕ :=
  by classical exact Nat.find (hD z) - 1

private theorem iterate_nilpDeg_ne_zero {D : Derivation R A A} (hD : D.IsLocallyNilpotent) {z : A}
    (hz : z ≠ 0) : (⇑D)^[nilpDeg hD z] z ≠ 0 := by
  classical
  have hne0 : Nat.find (hD z) ≠ 0 := fun h0 ↦ hz (by simpa [h0] using Nat.find_spec (hD z))
  exact Nat.find_min (hD z) (by dsimp [nilpDeg]; omega)

private theorem iterate_eq_zero_of_nilpDeg_lt {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (z : A) {i : ℕ} (hi : nilpDeg hD z < i) : (⇑D)^[i] z = 0 := by
  classical
  by_cases hz : z = 0
  · rw [hz, iterate_map_zero]
  · have hne0 : Nat.find (hD z) ≠ 0 := fun h0 ↦ hz (by simpa [h0] using Nat.find_spec (hD z))
    exact iterate_eq_zero_of_le (by dsimp [nilpDeg] at hi; omega) (Nat.find_spec (hD z))

private theorem nilpDeg_eq_zero_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent) {z : A}
    (hz : z ≠ 0) : nilpDeg hD z = 0 ↔ D z = 0 := by
  refine ⟨fun h0 ↦ by simpa using iterate_eq_zero_of_nilpDeg_lt hD z (by omega : nilpDeg hD z < 1),
    fun hDz ↦ ?_⟩
  by_contra hpos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hne := iterate_nilpDeg_ne_zero hD hz
  rw [hk, Function.iterate_succ_apply, hDz, iterate_map_zero] at hne
  exact hne rfl

private theorem iterate_smul_of_mem_kerSubalgebra {D : Derivation R A A} {f : A}
    (hf : f ∈ D.kerSubalgebra) (n : ℕ) (a : A) :
    (⇑(f • D))^[n] a = f ^ n * (⇑D)^[n] a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_apply, smul_eq_mul,
      D.map_mul_of_mem_kerSubalgebra_left (Subalgebra.pow_mem _ hf n), ← mul_assoc, ← pow_succ']
end NilpDeg

section DomainTransfer
variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [CharZero A] [Algebra R A]

private theorem nilpDeg_mul {D : Derivation R A A} (hD : D.IsLocallyNilpotent) {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) : nilpDeg hD (a * b) = nilpDeg hD a + nilpDeg hD b := by
  let p := nilpDeg hD a
  let q := nilpDeg hD b
  have hpq_ne : (⇑D)^[p + q] (a * b) ≠ 0 := by
    rw [D.iterate_apply_mul, Finset.sum_eq_single (p, q)]
    · rw [nsmul_eq_mul]
      have hchoose : (((p + q).choose p : ℕ) : A) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right p q)).ne'
      exact mul_ne_zero hchoose
        (mul_ne_zero (iterate_nilpDeg_ne_zero hD ha) (iterate_nilpDeg_ne_zero hD hb))
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hip : p < ij.1
      · rw [iterate_eq_zero_of_nilpDeg_lt hD a hip, zero_mul, smul_zero]
      · have hjq : q < ij.2 := by
          have hne1 : ij.1 ≠ p := fun heq ↦ hne (Prod.ext heq (by omega))
          omega
        rw [iterate_eq_zero_of_nilpDeg_lt hD b hjq, mul_zero, smul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  refine le_antisymm ?_ (by
    by_contra hlt; exact hpq_ne (iterate_eq_zero_of_nilpDeg_lt hD (a * b) (not_le.mp hlt)))
  by_contra hgt; rw [not_le] at hgt
  refine iterate_nilpDeg_ne_zero hD (mul_ne_zero ha hb) ?_
  rw [D.iterate_apply_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hip : p < ij.1
  · rw [iterate_eq_zero_of_nilpDeg_lt hD a hip, zero_mul, smul_zero]
  · rw [iterate_eq_zero_of_nilpDeg_lt hD b (by omega : q < ij.2), mul_zero, smul_zero]

/-- **Factorial closedness of `Derivation.kerSubalgebra`**: for a locally nilpotent derivation `D`
on a characteristic-zero integral domain `A` and nonzero elements `a, b ∈ A`, `a * b ∈ ker(D)`
holds if and only if `a ∈ ker(D)` and `b ∈ ker(D)`. -/
theorem mul_mem_kerSubalgebra_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent) {a b : A}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ∈ D.kerSubalgebra ↔ a ∈ D.kerSubalgebra ∧ b ∈ D.kerSubalgebra := by
  rw [mem_kerSubalgebra_iff, mem_kerSubalgebra_iff, mem_kerSubalgebra_iff,
    ← nilpDeg_eq_zero_iff hD (mul_ne_zero ha hb), ← nilpDeg_eq_zero_iff hD ha,
    ← nilpDeg_eq_zero_iff hD hb, nilpDeg_mul hD ha hb, Nat.add_eq_zero_iff]

/-- Every unit of a characteristic-zero integral domain `A` lies in `Derivation.kerSubalgebra` of
any locally nilpotent derivation `D` on `A`. -/
theorem mem_kerSubalgebra_of_isUnit {D : Derivation R A A} (hD : D.IsLocallyNilpotent) {u : A}
    (hu : IsUnit u) : u ∈ D.kerSubalgebra := by
  obtain ⟨v, rfl⟩ := hu
  exact ((D.mul_mem_kerSubalgebra_iff hD v.ne_zero v⁻¹.ne_zero).mp
    (Units.mul_inv v ▸ Subalgebra.one_mem _)).1

/-- Over a characteristic-zero integral domain `A`, for any nonzero `f ∈ A`, the scaled derivation
`f • D` is locally nilpotent if and only if `f ∈ D.kerSubalgebra` and `D` is locally nilpotent. -/
theorem smul_isLocallyNilpotent_iff (D : Derivation R A A) {f : A} (hf : f ≠ 0) :
    (f • D).IsLocallyNilpotent ↔ f ∈ D.kerSubalgebra ∧ D.IsLocallyNilpotent := by
  refine ⟨fun hE ↦ ?_, fun ⟨hf_ker, hD⟩ a ↦ ?_⟩
  · have hf_ker : f ∈ D.kerSubalgebra := by
      rw [mem_kerSubalgebra_iff]; by_contra hDf
      let E : Derivation R A A := f • D
      have hmul : nilpDeg hE (E f) = nilpDeg hE f + nilpDeg hE (D f) := nilpDeg_mul hE hf hDf
      have hiter : (⇑E)^[nilpDeg hE (E f) + 1] f ≠ 0 := by
        rw [Function.iterate_succ_apply]; exact iterate_nilpDeg_ne_zero hE (mul_ne_zero hf hDf)
      have hlt : nilpDeg hE (E f) + 1 ≤ nilpDeg hE f := by
        by_contra hge; exact hiter (iterate_eq_zero_of_nilpDeg_lt hE f (not_le.mp hge))
      omega
    refine ⟨hf_ker, fun a ↦ ?_⟩
    obtain ⟨n, hn⟩ := hE a
    rw [iterate_smul_of_mem_kerSubalgebra hf_ker n a] at hn
    exact ⟨n, (mul_eq_zero.mp hn).resolve_left (pow_ne_zero n hf)⟩
  · obtain ⟨n, hn⟩ := hD a
    exact ⟨n, by rw [iterate_smul_of_mem_kerSubalgebra hf_ker n a, hn, mul_zero]⟩

/-- Units in `Derivation.kerSubalgebra` of a locally nilpotent derivation on a characteristic-zero
integral domain `A` coincide with elements of `ker(D)` that are units in `A`. -/
theorem isUnit_kerSubalgebra_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (x : D.kerSubalgebra) : IsUnit x ↔ IsUnit (x : A) := by
  refine ⟨fun hx ↦ hx.map D.kerSubalgebra.val.toRingHom, fun ⟨u, hu⟩ ↦ ?_⟩
  have hu_inv : (↑u⁻¹ : A) ∈ D.kerSubalgebra := D.mem_kerSubalgebra_of_isUnit hD u⁻¹.isUnit
  exact ⟨⟨x, ⟨↑u⁻¹, hu_inv⟩, Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

/-- Divisibility in `Derivation.kerSubalgebra` of a locally nilpotent derivation on a
characteristic-zero integral domain `A` agrees with divisibility in `A`. -/
theorem dvd_kerSubalgebra_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (x y : D.kerSubalgebra) : x ∣ y ↔ (x : A) ∣ (y : A) := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, congr_arg Subtype.val hz⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  by_cases hy0 : y = 0
  · exact hy0 ▸ dvd_zero x
  · have hyA : (y : A) ≠ 0 := fun h0 ↦ hy0 (Subtype.ext h0)
    have hxA : (x : A) ≠ 0 := fun h0 ↦ hyA (by simp [hc, h0])
    have hc0 : c ≠ 0 := fun h0 ↦ hyA (by simp [hc, h0])
    exact ⟨⟨c, ((D.mul_mem_kerSubalgebra_iff hD hxA hc0).mp (hc ▸ y.property)).2⟩, Subtype.ext hc⟩

/-- Irreducibility in `Derivation.kerSubalgebra` agrees with irreducibility in `A`. -/
theorem irreducible_kerSubalgebra_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (x : D.kerSubalgebra) : Irreducible x ↔ Irreducible (x : A) := by
  refine ⟨fun hx ↦ ⟨(isUnit_kerSubalgebra_iff hD x).not.mp hx.not_isUnit, fun a b hab ↦ ?_⟩,
    fun hx ↦ ⟨(isUnit_kerSubalgebra_iff hD x).not.mpr hx.not_isUnit, fun a b hab ↦
      (hx.isUnit_or_isUnit (congr_arg Subtype.val hab)).imp
        (isUnit_kerSubalgebra_iff hD a).mpr (isUnit_kerSubalgebra_iff hD b).mpr⟩⟩
  have hx0 : (x : A) ≠ 0 := fun h0 ↦ hx.ne_zero (Subtype.ext h0)
  have ha0 : a ≠ 0 := fun h0 ↦ hx0 (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 ↦ hx0 (by simp [hab, h0])
  obtain ⟨ha_ker, hb_ker⟩ := (D.mul_mem_kerSubalgebra_iff hD ha0 hb0).mp (hab ▸ x.property)
  exact (hx.isUnit_or_isUnit (Subtype.ext hab : x = ⟨a, ha_ker⟩ * ⟨b, hb_ker⟩)).imp
    (isUnit_kerSubalgebra_iff hD _).mp (isUnit_kerSubalgebra_iff hD _).mp

/-- Any element of `Derivation.kerSubalgebra` that is prime in `A` is prime in
`Derivation.kerSubalgebra`. -/
theorem prime_kerSubalgebra_of_prime {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {x : D.kerSubalgebra} (hx : Prime (x : A)) : Prime x :=
  ⟨fun h0 ↦ hx.ne_zero (congr_arg Subtype.val h0),
    (isUnit_kerSubalgebra_iff hD x).not.mpr hx.not_isUnit, fun a b hab ↦
      (hx.dvd_or_dvd ((dvd_kerSubalgebra_iff hD x (a * b)).mp hab)).imp
        (dvd_kerSubalgebra_iff hD x a).mpr (dvd_kerSubalgebra_iff hD x b).mpr⟩

/-- Over any characteristic-zero unique factorization domain `A`, `Derivation.kerSubalgebra` of any
locally nilpotent derivation `D` is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_kerSubalgebra [UniqueFactorizationMonoid A]
    {D : Derivation R A A} (hD : D.IsLocallyNilpotent) :
    UniqueFactorizationMonoid D.kerSubalgebra := by
  have hwf : @WellFounded D.kerSubalgebra DvdNotUnit := by
    refine Subrelation.wf (r := InvImage DvdNotUnit Subtype.val) (fun {x y} hxy ↦ ?_)
      (InvImage.wf Subtype.val wellFounded_dvdNotUnit)
    rcases hxy with ⟨hx0, c, hc_nu, rfl⟩
    exact ⟨fun h0 ↦ hx0 (Subtype.ext h0), c.val, (isUnit_kerSubalgebra_iff hD c).not.mp hc_nu, rfl⟩
  refine { toWellFounded := hwf, irreducible_iff_prime := fun {p} ↦ ?_ }
  exact ⟨fun hp ↦ prime_kerSubalgebra_of_prime hD
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      ((irreducible_kerSubalgebra_iff hD p).mp hp)), Prime.irreducible⟩

/-- Over a characteristic-zero unique factorization domain `A`, primality in
`Derivation.kerSubalgebra` agrees with primality in `A`. -/
theorem prime_kerSubalgebra_iff [UniqueFactorizationMonoid A]
    {D : Derivation R A A} (hD : D.IsLocallyNilpotent) (x : D.kerSubalgebra) :
    Prime x ↔ Prime (x : A) := by
  let : UniqueFactorizationMonoid D.kerSubalgebra := uniqueFactorizationMonoid_kerSubalgebra hD
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime,
    ← UniqueFactorizationMonoid.irreducible_iff_prime, irreducible_kerSubalgebra_iff hD]

/-- Associatedness in `Derivation.kerSubalgebra` agrees with associatedness in `A`. -/
theorem associated_kerSubalgebra_iff {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (x y : D.kerSubalgebra) : Associated x y ↔ Associated (x : A) (y : A) := by
  rw [← dvd_dvd_iff_associated, ← dvd_dvd_iff_associated, dvd_kerSubalgebra_iff hD,
    dvd_kerSubalgebra_iff hD]

/-- Extended multiplicity `emultiplicity` in `Derivation.kerSubalgebra` of a locally nilpotent
derivation on a characteristic-zero integral domain `A` agrees with `emultiplicity` in `A`. -/
theorem emultiplicity_kerSubalgebra_eq {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    (x y : D.kerSubalgebra) : emultiplicity x y = emultiplicity (x : A) (y : A) := by
  rw [emultiplicity_eq_emultiplicity_iff]
  exact fun n ↦ by simpa only [SubmonoidClass.coe_pow] using dvd_kerSubalgebra_iff hD (x ^ n) y
end DomainTransfer

/-! ### 6. Non-degenerate witnesses on $\mathbb{Q}[X_0, X_1]$ -/

section NontrivialWitnesses
/-- On $\mathbb{Q}[X_0, X_1]$, the Euler derivation $X_0 \partial_0$ is nonzero and not locally
nilpotent. -/
theorem not_isLocallyNilpotent_X_zero_smul_pderiv_zero :
    ¬ ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0 :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).IsLocallyNilpotent := by
  intro hlnp
  have hker := ((smul_isLocallyNilpotent_iff
    (MvPolynomial.pderiv (0 : Fin 2) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ))
    (MvPolynomial.X_ne_zero 0)).mp hlnp).1
  rw [mem_kerSubalgebra_iff, MvPolynomial.pderiv_X_self] at hker
  exact one_ne_zero hker

/-- On $\mathbb{Q}[X_0, X_1]$, the partial derivative $\partial_0$ is irreducible. -/
theorem isIrreducible_pderiv_zero :
    (MvPolynomial.pderiv (0 : Fin 2) :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).IsIrreducible :=
  isIrreducible_of_exists_apply_eq_one ⟨MvPolynomial.X 0, MvPolynomial.pderiv_X_self 0⟩

/-- On $\mathbb{Q}[X_0, X_1]$, the scaled derivation $X_1 \partial_0$ is locally nilpotent. -/
theorem isLocallyNilpotent_X_one_smul_pderiv_zero :
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0 :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).IsLocallyNilpotent := by
  refine (smul_isLocallyNilpotent_iff _ (MvPolynomial.X_ne_zero 1)).mpr
    ⟨?_, isLocallyNilpotent_pderiv ℚ (0 : Fin 2)⟩
  rw [mem_kerSubalgebra_iff, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- On $\mathbb{Q}[X_0, X_1]$, the locally nilpotent derivation $X_1 \partial_0$ is not
irreducible. -/
theorem not_isIrreducible_X_one_smul_pderiv_zero :
    ¬ ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0 :
      Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)).IsIrreducible := by
  intro hirr
  have hu : IsUnit (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) :=
    hirr (MvPolynomial.X 1) fun p ↦ dvd_mul_right _ _
  have hu0 : IsUnit ((MvPolynomial.aeval (0 : Fin 2 → ℚ)) (MvPolynomial.X 1)) :=
    hu.map (MvPolynomial.aeval (0 : Fin 2 → ℚ)).toRingHom
  simp at hu0

/-- Non-degenerate positive and negative witnesses for `Derivation.IsLocallyNilpotent` on
$\mathbb{Q}[X_0, X_1]$ (`pderiv 0` vs `X 0 • pderiv 0`). -/
theorem exists_nontrivial_isLocallyNilpotent_and_not_isLocallyNilpotent :
    ∃ D₁ D₂ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ),
      D₁ ≠ 0 ∧ D₁.IsLocallyNilpotent ∧ D₂ ≠ 0 ∧ ¬ D₂.IsLocallyNilpotent := by
  refine ⟨MvPolynomial.pderiv 0,
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0, ?_,
    isLocallyNilpotent_pderiv ℚ 0, ?_, not_isLocallyNilpotent_X_zero_smul_pderiv_zero⟩
  · intro h0; have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0); simp at h1
  · intro h0
    have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
    simp [MvPolynomial.X_ne_zero] at h1

/-- Non-degenerate positive and negative witnesses for `Derivation.IsIrreducible` among nonzero
locally nilpotent derivations on $\mathbb{Q}[X_0, X_1]$ (`pderiv 0` vs `X 1 • pderiv 0`). -/
theorem exists_nontrivial_isIrreducible_and_not_isIrreducible :
    ∃ D₁ D₂ : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ),
      D₁.IsLocallyNilpotent ∧ D₁.IsIrreducible ∧
        D₂ ≠ 0 ∧ D₂.IsLocallyNilpotent ∧ ¬ D₂.IsIrreducible := by
  refine ⟨MvPolynomial.pderiv 0,
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) • MvPolynomial.pderiv 0,
    isLocallyNilpotent_pderiv ℚ 0, isIrreducible_pderiv_zero, ?_,
    isLocallyNilpotent_X_one_smul_pderiv_zero, not_isIrreducible_X_one_smul_pderiv_zero⟩
  intro h0
  have h1 := DFunLike.congr_fun h0 (MvPolynomial.X 0)
  simp [MvPolynomial.X_ne_zero] at h1
end NontrivialWitnesses
end Derivation

