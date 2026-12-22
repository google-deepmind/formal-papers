module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Derivation.Basic

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Kannappan–Kurepa Functional Equation and Real Additive Derivations

This module develops the theory of real additive derivations and proves the **Kannappan–Kurepa
theorem** (1970) characterizing pairs of additive endomorphisms `f, g : ℝ →+ ℝ` satisfying
$$f(x^n) = x^{n - m} g(x^m) \qquad (x \in \mathbb{R} \setminus \{0\})$$
for distinct nonzero integers `n, m ∈ ℤ \ {0}`, across all four sign regimes (`n, m > 0`,
`n, m < 0`, `n = -m`, and `n.sign ≠ m.sign` with `n ≠ -m`).

We characterize additive real derivations via `Real.IsAdditiveDerivation`, establish their
`ℚ`-linearity and integer-power differentiation rule (`Derivation.map_zpow_real`), construct a
nontrivial `ℚ`-derivation of `ℝ` (`Real.exists_derivation_ne_zero`) by extending a derivation from
`liouvilleNumber 2` along a transcendence basis via localization and formally étale extension,
prove the Kannappan–Kurepa classification (`Real.kannappan_kurepa`), derive the single-function
power corollary (`Real.derivation_of_pow_eq`), the Jurkat–Kurepa linearity theorem for
`f(x⁻¹) = x⁻² f(x)` (`Real.jurkat_kurepa_linear_of_inv`), and Maksa's inset-measure derivation
theorem for `f(x⁻¹) = -x⁻² f(x)` (`Real.maksa_inset_derivation_of_inv_neg`), and exhibit
positive and negative witnesses separating `Derivation ℚ ℝ ℝ` from general Hamel additive maps
`ℝ →+ ℝ`.

## Main declarations

- `Real.IsAdditiveDerivation`, `Real.isAdditiveDerivation_def`, `Real.isAdditiveDerivation_iff`,
  `Real.IsAdditiveDerivation.map_zero`, `Real.IsAdditiveDerivation.map_one`,
  `Real.IsAdditiveDerivation.map_ratCast`, `Real.IsAdditiveDerivation.map_zpow`,
  `Real.IsAdditiveDerivation.toDerivation`, `Real.IsAdditiveDerivation.toDerivation_apply`,
  `Real.isAdditiveDerivation_iff_exists_derivation`:
  predicate, algebraic properties, and equivalence with `Derivation ℚ ℝ ℝ`.
- `Derivation.map_zpow_real`: integer-power Leibniz rule `D (x ^ k) = k * x ^ (k - 1) * D x`.
- `Real.exists_derivation_ne_zero`: existence of a nonzero `ℚ`-derivation of `ℝ` sending
  `liouvilleNumber 2` to `1`.
- `Real.kannappan_kurepa`: the Kannappan–Kurepa classification theorem for all nonzero `n ≠ m`.
- `Real.derivation_of_pow_eq`, `Real.jurkat_kurepa_linear_of_inv`,
  `Real.maksa_inset_derivation_of_inv_neg`: corollaries for single-function power equations and
  reciprocal functional equations.
- `Real.exists_derivation_ne_zero_pow_eq`, `Real.exists_addMonoidHom_not_pow_two_eq`: positive
  nontrivial derivation witness and negative Hamel additive witness.

## References

* Zoltán Boros, Eszter Gselmann, *Hyers--Ulam stability of derivations and linear functions*,
  arXiv:1307.0638 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Polynomial fwdDiff

namespace Real

section AdditiveDerivation

/-- A function `f : ℝ → ℝ` is an **additive real derivation** if it is additive and satisfies the
Leibniz product rule `f (x * y) = x * f y + y * f x` for all `x, y : ℝ`. -/
def IsAdditiveDerivation (f : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, f (x + y) = f x + f y) ∧ (∀ x y : ℝ, f (x * y) = x * f y + y * f x)

/-- Definitional equality for `Real.IsAdditiveDerivation`. -/
theorem isAdditiveDerivation_def (f : ℝ → ℝ) :
    IsAdditiveDerivation f =
      ((∀ x y : ℝ, f (x + y) = f x + f y) ∧ (∀ x y : ℝ, f (x * y) = x * f y + y * f x)) :=
  rfl

/-- Characterization of `Real.IsAdditiveDerivation` by additivity and the Leibniz rule. -/
@[simp, grind =]
theorem isAdditiveDerivation_iff (f : ℝ → ℝ) :
    IsAdditiveDerivation f ↔
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧ (∀ x y : ℝ, f (x * y) = x * f y + y * f x) :=
  Iff.rfl

/-- An additive real derivation vanishes at `0`. -/
theorem IsAdditiveDerivation.map_zero {f : ℝ → ℝ} (hf : IsAdditiveDerivation f) : f 0 = 0 := by
  have h0 := hf.1 0 0
  rw [add_zero] at h0
  linarith

/-- An additive real derivation vanishes at `1`. -/
theorem IsAdditiveDerivation.map_one {f : ℝ → ℝ} (hf : IsAdditiveDerivation f) : f 1 = 0 := by
  have h1 := hf.2 1 1
  rw [mul_one, one_mul] at h1
  linarith

/-- An additive real derivation vanishes on all rational numbers. -/
theorem IsAdditiveDerivation.map_ratCast {f : ℝ → ℝ} (hf : IsAdditiveDerivation f) (q : ℚ) :
    f (q : ℝ) = 0 := by
  let ψ : ℝ →+ ℝ := ⟨⟨f, hf.map_zero⟩, hf.1⟩
  simpa [ψ, hf.map_one] using addMonoidHom_ratCast_mul ψ q 1

/-- Bundling an additive real derivation `f : ℝ → ℝ` as a `ℚ`-derivation `Derivation ℚ ℝ ℝ`. -/
def IsAdditiveDerivation.toDerivation {f : ℝ → ℝ} (hf : IsAdditiveDerivation f) :
    Derivation ℚ ℝ ℝ where
  toLinearMap :=
    { toFun := f
      map_add' := hf.1
      map_smul' := fun q x ↦ by
        let ψ : ℝ →+ ℝ := ⟨⟨f, hf.map_zero⟩, hf.1⟩
        simpa [ψ, Rat.smul_def] using addMonoidHom_ratCast_mul ψ q x }
  map_one_eq_zero' := hf.map_one
  leibniz' x y := by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using hf.2 x y

/-- Pointwise evaluation of `IsAdditiveDerivation.toDerivation`. -/
@[simp, grind =]
theorem IsAdditiveDerivation.toDerivation_apply {f : ℝ → ℝ} (hf : IsAdditiveDerivation f)
    (x : ℝ) : hf.toDerivation x = f x :=
  rfl

/-- Every `ℚ`-derivation `D : Derivation ℚ ℝ ℝ` differentiates nonzero integer powers according to
`D (x ^ k) = (k : ℝ) * x ^ (k - 1) * D x`. -/
theorem _root_.Derivation.map_zpow_real (D : Derivation ℚ ℝ ℝ) {x : ℝ} (hx : x ≠ 0) (k : ℤ) :
    D (x ^ k) = (k : ℝ) * x ^ (k - 1) * D x := by
  rcases k with n | n
  · cases n with
    | zero => simp
    | succ m =>
      have h := D.leibniz_pow x (m + 1)
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, smul_eq_mul,
        Nat.add_sub_cancel] at h ⊢
      have hpow : x ^ ((m : ℤ) + 1) = x ^ (m + 1) := by norm_cast
      have hexp : x ^ ((m : ℤ) + 1 - 1) = x ^ m := by
        rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring, zpow_natCast]
      rw [hpow, h, hexp]; push_cast; ring
  · have hpow : (x ^ (n + 1))⁻¹ = x ^ Int.negSucc n := by rw [zpow_negSucc]
    have hinv : D (x ^ (n + 1))⁻¹ = -((x ^ (n + 1))⁻¹ ^ 2) * D (x ^ (n + 1)) := by
      simpa [smul_eq_mul] using D.leibniz_inv (x ^ (n + 1))
    have hpos := D.leibniz_pow x (n + 1)
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel] at hpos
    rw [← hpow, hinv, hpos]
    have hsq : ((x ^ (n + 1)) ^ 2)⁻¹ = x ^ (-2 * ((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast x (n + 1), ← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg]; congr 1; ring
    have hzx : x ^ (Int.negSucc n - 1) = x ^ (n : ℤ) * ((x ^ (n + 1)) ^ 2)⁻¹ := by
      rw [hsq, ← zpow_add₀ hx]; congr 1; omega
    rw [inv_pow, hzx, zpow_natCast]; push_cast; ring

/-- An additive real derivation differentiates nonzero integer powers according to
`f (x ^ k) = (k : ℝ) * x ^ (k - 1) * f x`. -/
theorem IsAdditiveDerivation.map_zpow {f : ℝ → ℝ} (hf : IsAdditiveDerivation f)
    {x : ℝ} (hx : x ≠ 0) (k : ℤ) : f (x ^ k) = (k : ℝ) * x ^ (k - 1) * f x :=
  hf.toDerivation.map_zpow_real hx k

/-- A function `f : ℝ → ℝ` is an additive real derivation if and only if it agrees pointwise with a
`ℚ`-derivation `D : Derivation ℚ ℝ ℝ`. -/
theorem isAdditiveDerivation_iff_exists_derivation (f : ℝ → ℝ) :
    IsAdditiveDerivation f ↔ ∃ D : Derivation ℚ ℝ ℝ, ∀ x : ℝ, f x = D x :=
  ⟨fun hf ↦ ⟨hf.toDerivation, fun _ ↦ rfl⟩,
    fun ⟨D, hD⟩ ↦ ⟨fun x y ↦ by simp [hD], fun x y ↦ by simp [hD, D.leibniz, smul_eq_mul]⟩⟩

end AdditiveDerivation

section Existence

open scoped IntermediateField.algebraAdjoinAdjoin

/-- There exists a nonzero `ℚ`-derivation of `ℝ` (constructed by sending `liouvilleNumber 2` to
`1` on a transcendence basis of `ℝ / ℚ` and extending via localization and formally étale
extension). -/
theorem exists_derivation_ne_zero : ∃ D : Derivation ℚ ℝ ℝ, D ≠ 0 := by
  classical
  let t₀ : ℝ := liouvilleNumber 2
  have htransZ : Transcendental ℤ t₀ := transcendental_liouvilleNumber (by norm_num)
  have htrans : Transcendental ℚ t₀ := fun h ↦
    htransZ ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  have hsing : AlgebraicIndepOn ℚ id ({t₀} : Set ℝ) := by
    let : Unique ({t₀} : Set ℝ) :=
      ⟨⟨t₀, Set.mem_singleton t₀⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx)⟩
    exact algebraicIndependent_unique_type_iff.mpr htrans
  obtain ⟨s, hs_sub, hs_tb⟩ := exists_isTranscendenceBasis_superset hsing
  have ht₀_mem : t₀ ∈ s := hs_sub (Set.mem_singleton t₀)
  let A_s : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))
  let F_s : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))
  let ePoly : MvPolynomial s ℚ ≃ₐ[ℚ] A_s := hs_tb.1.aevalEquiv
  let dPoly : Derivation ℚ (MvPolynomial s ℚ) (MvPolynomial s ℚ) :=
    MvPolynomial.mkDerivation ℚ fun i : s ↦ if i.val = t₀ then 1 else 0
  let dAs : Derivation ℚ A_s ℝ :=
    { toFun := fun a ↦ (ePoly (dPoly (ePoly.symm a)) : ℝ)
      map_add' := fun a b ↦ by simp only [map_add, Subalgebra.coe_add]
      map_smul' := fun q a ↦ by
        rw [map_smul, dPoly.map_smul, map_smul, RingHom.id_apply]; rfl
      map_one_eq_zero' := by
        change (ePoly (dPoly (ePoly.symm 1)) : ℝ) = 0
        rw [map_one, Derivation.map_one_eq_zero, map_zero, ZeroMemClass.coe_zero]
      leibniz' := fun a b ↦ by
        change (ePoly (dPoly (ePoly.symm (a * b))) : ℝ) =
          (a : ℝ) * (ePoly (dPoly (ePoly.symm b)) : ℝ) +
            (b : ℝ) * (ePoly (dPoly (ePoly.symm a)) : ℝ)
        rw [map_mul, dPoly.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          ePoly.apply_symm_apply, ePoly.apply_symm_apply, Subalgebra.coe_add,
          Subalgebra.coe_mul, Subalgebra.coe_mul] }
  have hdAs_t₀ : dAs ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ = 1 := by
    have hX : ePoly (MvPolynomial.X ⟨t₀, ht₀_mem⟩) =
        ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ :=
      Subtype.ext (MvPolynomial.aeval_X _ _)
    change (ePoly (dPoly (ePoly.symm ⟨t₀, Algebra.subset_adjoin ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩)) : ℝ) = 1
    rw [← hX, ePoly.symm_apply_apply]; simp [dPoly]
  let dFs : Derivation ℚ F_s ℝ := dAs.extendOfIsLocalization (nonZeroDivisors A_s)
  have hdFs_t₀ : dFs ⟨t₀, IntermediateField.subset_adjoin ℚ _ ⟨⟨t₀, ht₀_mem⟩, rfl⟩⟩ = 1 :=
    (Derivation.extendOfIsLocalization_algebraMap _ _ _).trans hdAs_t₀
  have : Algebra.IsAlgebraic F_s ℝ := hs_tb.isAlgebraic_field
  have : CharZero F_s := charZero_of_injective_algebraMap (algebraMap ℚ F_s).injective
  have : Algebra.IsSeparable F_s ℝ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale F_s ℝ := Algebra.FormallyEtale.of_isSeparable F_s ℝ
  let δ : Derivation ℚ ℝ ℝ := dFs.extendOfFormallyEtale ℝ
  refine ⟨δ, fun h0 ↦ ?_⟩
  have h1 : δ t₀ = 1 :=
    (Derivation.extendOfFormallyEtale_algebraMap (T := ℝ) dFs _).trans hdFs_t₀
  rw [h0] at h1
  exact zero_ne_one h1

end Existence

section KannappanKurepaHelpers

private lemma addMonoidHom_ratCast_eq_zero {F : ℝ →+ ℝ} (hF1 : F 1 = 0) (q : ℚ) :
    F (q : ℝ) = 0 := by
  simpa [hF1] using addMonoidHom_ratCast_mul F q 1

private lemma addMonoidHom_add_ratCast {F : ℝ →+ ℝ} (hF1 : F 1 = 0) (x : ℝ) (q : ℚ) :
    F (x + (q : ℝ)) = F x := by
  rw [map_add, addMonoidHom_ratCast_eq_zero hF1 q, add_zero]

private lemma addMonoidHom_add_ratCast_pow (F : ℝ →+ ℝ) (x : ℝ) (r : ℚ) (d : ℕ) :
    F ((x + (r : ℝ)) ^ d) =
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * F (x ^ (d - i)) * (r : ℝ) ^ i := by
  have hpow : (x + (r : ℝ)) ^ d =
      ∑ i ∈ Finset.range (d + 1), (((r ^ i * (d.choose i : ℚ) : ℚ) : ℝ)) * x ^ (d - i) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
  rw [hpow, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addMonoidHom_ratCast_mul]; push_cast; ring

private lemma addMonoidHom_add_ratCast_pow_of_one {F : ℝ →+ ℝ} (hF1 : F 1 = 0)
    (x : ℝ) (r : ℚ) (d : ℕ) :
    F ((x + (r : ℝ)) ^ d) =
      ∑ i ∈ Finset.range d, (d.choose i : ℝ) * F (x ^ (d - i)) * (r : ℝ) ^ i := by
  rw [addMonoidHom_add_ratCast_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, hF1]; simp

private lemma addMonoidHom_one_add_ratCast_mul_pow_of_one {F : ℝ →+ ℝ} (hF1 : F 1 = 0)
    (x : ℝ) (r : ℚ) (d : ℕ) :
    F ((1 + (r : ℝ) * x) ^ d) =
      ∑ j ∈ Finset.range d, (d.choose (j + 1) : ℝ) * F (x ^ (j + 1)) * (r : ℝ) ^ (j + 1) := by
  have hpow : (1 + (r : ℝ) * x) ^ d =
      1 + ∑ j ∈ Finset.range d, (((r ^ (j + 1) * (d.choose (j + 1) : ℚ) : ℚ) : ℝ)) *
        x ^ (j + 1) := by
    rw [add_comm 1 _, add_pow, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  rw [hpow, map_add, hF1, zero_add, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [addMonoidHom_ratCast_mul]; push_cast; ring

private lemma isAdditiveDerivation_of_sq {F : ℝ →+ ℝ} (hsq : ∀ x : ℝ, F (x ^ 2) = 2 * x * F x) :
    IsAdditiveDerivation F := by
  refine ⟨F.map_add, fun x y ↦ ?_⟩
  have hxy : F ((x + y) ^ 2) = 2 * (x + y) * F (x + y) := hsq (x + y)
  have hexp : (x + y) ^ 2 = x ^ 2 + (2 : ℕ) • (x * y) + y ^ 2 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hexp, map_add, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hsq x, hsq y, map_add] at hxy
  linarith

private lemma isAdditiveDerivation_of_sq_pos {F : ℝ →+ ℝ} (hF1 : F 1 = 0)
    (hsq : ∀ x : ℝ, 0 < x → F (x ^ 2) = 2 * x * F x) : IsAdditiveDerivation F := by
  refine isAdditiveDerivation_of_sq fun x ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-x)
  have h1 := hsq (x + (N : ℝ)) (by linarith)
  have hFxN : F (x + (N : ℝ)) = F x := by simpa using addMonoidHom_add_ratCast hF1 x (N : ℚ)
  have hexp : (x + (N : ℝ)) ^ 2 = x ^ 2 + (2 * N : ℕ) • x + ((N ^ 2 : ℕ) : ℝ) := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
  have hFN2 : F ((N : ℝ) ^ 2) = 0 := by
    simpa [← Nat.cast_pow] using addMonoidHom_ratCast_eq_zero hF1 ((N ^ 2 : ℕ) : ℚ)
  rw [hexp, map_add, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_pow, hFN2, add_zero, hFxN] at h1
  push_cast at h1; linarith

private lemma isAdditiveDerivation_smul_real {F : ℝ → ℝ} (hF : IsAdditiveDerivation F) (c : ℝ) :
    IsAdditiveDerivation (fun x ↦ c * F x) :=
  ⟨fun x y ↦ by simp only [hF.1, mul_add], fun x y ↦ by simp only [hF.2]; ring⟩

private lemma kannappan_kurepa_swap {F G : ℝ →+ ℝ} {n m : ℤ}
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ n) = x ^ (n - m) * G (x ^ m)) :
    ∀ x : ℝ, x ≠ 0 → G (x ^ m) = x ^ (m - n) * F (x ^ n) := fun x hx ↦ by
  have hx' := h x hx
  have hpow : x ^ (n - m) = (x ^ (m - n))⁻¹ := by rw [← zpow_neg, neg_sub]
  have hne : x ^ (m - n) ≠ 0 := zpow_ne_zero _ hx
  rw [hpow] at hx'
  calc G (x ^ m) = x ^ (m - n) * ((x ^ (m - n))⁻¹ * G (x ^ m)) := by field_simp [hne]
    _ = x ^ (m - n) * F (x ^ n) := by rw [← hx']

private lemma choose_pred {n : ℕ} (hn : 0 < n) : n.choose (n - 1) = n := by
  rw [← Nat.choose_symm (by omega), show n - (n - 1) = 1 by omega, Nat.choose_one_right]

private lemma choose_sub_two {n : ℕ} (hn : 2 ≤ n) : n.choose (n - 2) = n * (n - 1) / 2 := by
  rw [← Nat.choose_symm (by omega), show n - (n - 2) = 2 by omega, Nat.choose_two_right]

private lemma eval_range_C_mul_X_pow (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).eval x =
      ∑ i ∈ Finset.range n, c i * x ^ i := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

private lemma coeff_sum_C_mul_X_pow (n : ℕ) (c : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i).coeff t =
      if t < n then c t else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with ht
  · rw [Finset.sum_eq_single t]
    · simp
    · intro i _ hit; simp [hit.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr ht) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [show t ≠ i from fun h ↦ ht (h ▸ Finset.mem_range.mp hi)]

private lemma coeff_X_add_C_pow (c : ℝ) (d t : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ d).coeff t =
      if t ≤ d then c ^ (d - t) * (d.choose t : ℝ) else 0 := by
  have hexp : (Polynomial.X + Polynomial.C c) ^ d =
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (c ^ (d - i) * (d.choose i : ℝ)) *
        Polynomial.X ^ i := by
    rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [hexp, coeff_sum_C_mul_X_pow]; simp

private lemma coeff_C_sub_X_pow (c : ℝ) (d t : ℕ) :
    ((Polynomial.C c - Polynomial.X) ^ d).coeff t =
      if t ≤ d then c ^ (d - t) * (-1 : ℝ) ^ t * (d.choose t : ℝ) else 0 := by
  have hexp : (Polynomial.C c - Polynomial.X) ^ d =
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (c ^ (d - i) * (-1 : ℝ) ^ i * (d.choose i : ℝ)) * Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hneg : (-Polynomial.X) ^ i = Polynomial.C ((-1 : ℝ) ^ i) * Polynomial.X ^ i := by
      rw [neg_eq_neg_one_mul, mul_pow, Polynomial.C_pow, map_neg, map_one]
    rw [hneg]; simp only [map_mul, map_pow, map_natCast]; ring
  rw [hexp, coeff_sum_C_mul_X_pow]; simp

private lemma kannappan_kurepa_pos_lt {F G : ℝ →+ ℝ} (hG1 : G 1 = 0)
    {a b : ℕ} (hb : 0 < b) (hba : b < a)
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ a) = x ^ (a - b) * G (x ^ b)) :
    IsAdditiveDerivation F ∧ IsAdditiveDerivation G ∧ ∀ x : ℝ, (a : ℝ) * F x = (b : ℝ) * G x := by
  have ha2 : 2 ≤ a := by omega
  have hall : ∀ x : ℝ, F (x ^ a) = x ^ (a - b) * G (x ^ b) := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [zero_pow (by omega), zero_pow (by omega), map_zero, zero_mul]
    · exact h x hx
  let P : ℝ → ℝ[X] := fun x ↦ ∑ i ∈ Finset.range (a + 1),
    Polynomial.C ((a.choose i : ℝ) * F (x ^ (a - i))) * Polynomial.X ^ i
  let Q₁ : ℝ → ℝ[X] := fun x ↦ ∑ j ∈ Finset.range b,
    Polynomial.C ((b.choose j : ℝ) * G (x ^ (b - j))) * Polynomial.X ^ j
  let Q : ℝ → ℝ[X] := fun x ↦ (Polynomial.X + Polynomial.C x) ^ (a - b) * Q₁ x
  have hPQ : ∀ x : ℝ, P x = Q x := fun x ↦ by
    refine Polynomial.eq_of_infinite_eval_eq (P x) (Q x) ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨r, rfl⟩
    have hPe : (P x).eval (r : ℝ) = F ((x + (r : ℝ)) ^ a) := by
      rw [show (r : ℝ) = ((r : ℚ) : ℝ) by norm_cast, addMonoidHom_add_ratCast_pow]
      dsimp only [P]
      rw [eval_range_C_mul_X_pow]
    have hQe : (Q x).eval (r : ℝ) = ((r : ℝ) + x) ^ (a - b) * G ((x + (r : ℝ)) ^ b) := by
      have hGpow : G ((x + (r : ℝ)) ^ b) = (Q₁ x).eval (r : ℝ) := by
        rw [show (r : ℝ) = ((r : ℚ) : ℝ) by norm_cast, addMonoidHom_add_ratCast_pow_of_one hG1]
        dsimp only [Q₁]
        rw [eval_range_C_mul_X_pow]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, hGpow]
    simp only [Set.mem_ofPred_eq, hPe, hQe, add_comm (r : ℝ) x]
    exact hall (x + (r : ℝ))
  have hrel : ∀ x : ℝ, (a : ℝ) * F x = (b : ℝ) * G x := fun x ↦ by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (a - 1)) (hPQ x)
    have hP1 : (P x).coeff (a - 1) = (a : ℝ) * F x := by
      rw [coeff_sum_C_mul_X_pow]
      simp only [show a - 1 < a + 1 by omega, ↓reduceIte, show a - (a - 1) = 1 by omega, pow_one]
      rw [choose_pred (by omega)]
    have hQ1 : (Q x).coeff (a - 1) = (b : ℝ) * G x := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (a - b, b - 1)]
      · rw [coeff_X_add_C_pow, coeff_sum_C_mul_X_pow]
        simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
          one_mul, show b - 1 < b by omega, show b - (b - 1) = 1 by omega, pow_one, choose_pred hb]
      · rintro ⟨t, j⟩ htj hne
        rw [Finset.mem_antidiagonal] at htj
        have hcase : a - b < t ∨ b ≤ j := by
          by_contra hnot; push Not at hnot; apply hne; ext <;> omega
        rcases hcase with ht | hj
        · rw [coeff_X_add_C_pow]; simp [show ¬t ≤ a - b by omega]
        · rw [coeff_sum_C_mul_X_pow]; simp [show ¬j < b by omega]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    linarith
  have hsq : ∀ x : ℝ, F (x ^ 2) = 2 * x * F x := fun x ↦ by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (a - 2)) (hPQ x)
    have hP2 : (P x).coeff (a - 2) = (a : ℝ) * ((a : ℝ) - 1) / 2 * F (x ^ 2) := by
      rw [coeff_sum_C_mul_X_pow]
      simp only [show a - 2 < a + 1 by omega, ↓reduceIte, show a - (a - 2) = 2 by omega,
        choose_sub_two ha2]
      rw [Nat.cast_div (Nat.even_mul_pred_self a).two_dvd (by norm_num), Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_one]; norm_num
    have hQ2 : (Q x).coeff (a - 2) =
        (a : ℝ) * ((b : ℝ) - 1) / 2 * F (x ^ 2) + (a : ℝ) * ((a : ℝ) - b) * x * F x := by
      rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (a - 2, 0)]
        · rw [coeff_X_add_C_pow, coeff_sum_C_mul_X_pow]
          simp only [show a - 2 ≤ a - 1 by omega, ↓reduceIte, show a - 1 - (a - 2) = 1 by omega,
            pow_one, zero_lt_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
          rw [show a - 2 = (a - 1) - 1 by omega, choose_pred (by omega)]
          have hx1 : (a : ℝ) * F x = G x := by simpa using hrel x
          rw [← hx1, Nat.cast_sub (by omega)]; push_cast; ring
        · rintro ⟨t, j⟩ htj hne
          rw [Finset.mem_antidiagonal] at htj
          rcases (show j = 0 ∨ 1 ≤ j by omega) with rfl | hj
          · exact absurd (by ext <;> omega) hne
          · rw [coeff_sum_C_mul_X_pow]; simp [show ¬j < 1 by omega]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
      · have hsub : ({(a - b, b - 2), (a - b - 1, b - 1)} : Finset (ℕ × ℕ)) ⊆
            Finset.antidiagonal (a - 2) := by
          intro ij hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hij
          rw [Finset.mem_antidiagonal]; rcases hij with rfl | rfl <;> omega
        rw [Polynomial.coeff_mul, ← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by intro heq; have := congrArg Prod.fst heq; omega)]
          have hT11 : ((Polynomial.X + Polynomial.C x) ^ (a - b)).coeff (a - b) = 1 := by
            rw [coeff_X_add_C_pow]; simp
          have hT12 : (Q₁ x).coeff (b - 2) = ((b * (b - 1) / 2 : ℕ) : ℝ) * G (x ^ 2) := by
            rw [coeff_sum_C_mul_X_pow]
            simp [show b - 2 < b by omega, show b - (b - 2) = 2 by omega, choose_sub_two hb2]
          have hT21 : ((Polynomial.X + Polynomial.C x) ^ (a - b)).coeff (a - b - 1) =
              ((a - b : ℕ) : ℝ) * x := by
            rw [coeff_X_add_C_pow]
            simp [show a - b - 1 ≤ a - b by omega, show a - b - (a - b - 1) = 1 by omega,
              choose_pred (by omega : 0 < a - b), mul_comm]
          have hT22 : (Q₁ x).coeff (b - 1) = (b : ℝ) * G x := by
            rw [coeff_sum_C_mul_X_pow]
            simp [show b - 1 < b by omega, show b - (b - 1) = 1 by omega, choose_pred hb]
          rw [hT11, one_mul, hT12, hT21, hT22,
            Nat.cast_div (Nat.even_mul_pred_self b).two_dvd (by norm_num), Nat.cast_mul,
            Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega)]
          have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hGx2 : G (x ^ 2) = (a : ℝ) / (b : ℝ) * F (x ^ 2) := by
            rw [div_mul_eq_mul_div, eq_div_iff hb_ne, mul_comm, hrel (x ^ 2)]
          have hGx : G x = (a : ℝ) / (b : ℝ) * F x := by
            rw [div_mul_eq_mul_div, eq_div_iff hb_ne, mul_comm, hrel x]
          rw [hGx2, hGx]; field_simp [hb_ne]; ring
        · rintro ⟨t, j⟩ htj hnot
          rw [Finset.mem_antidiagonal] at htj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hcase : a - b < t ∨ b ≤ j := by
            by_contra hc0; push Not at hc0
            rcases (show t = a - b ∧ j = b - 2 ∨ t = a - b - 1 ∧ j = b - 1 by omega) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot.1 rfl
            · exact hnot.2 rfl
          rcases hcase with ht | hj
          · rw [coeff_X_add_C_pow]; simp [show ¬t ≤ a - b by omega]
          · rw [coeff_sum_C_mul_X_pow]; simp [show ¬j < b by omega]
    have hdiff : ((a : ℝ) * ((a : ℝ) - b) / 2) * (F (x ^ 2) - 2 * x * F x) = 0 := by linarith
    have hne : (a : ℝ) * ((a : ℝ) - b) / 2 ≠ 0 := by
      have : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < (a : ℝ) - b := sub_pos.mpr (Nat.cast_lt.mpr hba)
      positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hFder : IsAdditiveDerivation F := isAdditiveDerivation_of_sq hsq
  have hGeq : (G : ℝ → ℝ) = fun x ↦ ((a : ℝ) / (b : ℝ)) * F x := by
    ext x; have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_mul_eq_mul_div, eq_div_iff hb_ne, mul_comm, hrel x]
  exact ⟨hFder, hGeq ▸ isAdditiveDerivation_smul_real hFder ((a : ℝ) / (b : ℝ)), hrel⟩

private lemma kannappan_kurepa_pos {F G : ℝ →+ ℝ} (hF1 : F 1 = 0) (hG1 : G 1 = 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ a) = x ^ ((a : ℤ) - (b : ℤ)) * G (x ^ b)) :
    IsAdditiveDerivation F ∧ IsAdditiveDerivation G ∧ ∀ x : ℝ, (a : ℝ) * F x = (b : ℝ) * G x := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hswap := kannappan_kurepa_swap (n := (a : ℤ)) (m := (b : ℤ)) (fun x hx ↦ by
      simpa [zpow_natCast] using h x hx)
    have hswap' : ∀ x : ℝ, x ≠ 0 → G (x ^ b) = x ^ (b - a) * F (x ^ a) := fun x hx ↦ by
      have hpow : x ^ ((b : ℤ) - (a : ℤ)) = x ^ (b - a) := by
        rw [← Int.ofNat_sub hlt.le, zpow_natCast]
      simpa [zpow_natCast, hpow] using hswap x hx
    obtain ⟨hGder, hFder, hrel⟩ := kannappan_kurepa_pos_lt hF1 ha hlt hswap'
    exact ⟨hFder, hGder, fun x ↦ (hrel x).symm⟩
  · refine kannappan_kurepa_pos_lt hG1 hb hgt (fun x hx ↦ ?_)
    have hpow : x ^ ((a : ℤ) - (b : ℤ)) = x ^ (a - b) := by
      rw [← Int.ofNat_sub hgt.le, zpow_natCast]
    simpa [hpow] using h x hx

private lemma kannappan_kurepa_neg_self {F G : ℝ →+ ℝ} (hF1 : F 1 = 0) (hG1 : G 1 = 0)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ (k : ℤ)) = x ^ ((k : ℤ) - (-(k : ℤ))) * G (x ^ (-(k : ℤ)))) :
    IsAdditiveDerivation F ∧ IsAdditiveDerivation G ∧
      ∀ x : ℝ, (k : ℝ) * F x = -(k : ℝ) * G x := by
  have hpos_eq : ∀ u : ℝ, 0 < u → F u = u ^ 2 * G u⁻¹ := fun u hu ↦ by
    let x : ℝ := u ^ ((k : ℝ)⁻¹)
    have hxk : x ^ k = u := Real.rpow_inv_natCast_pow hu.le hk.ne'
    have hx := h x (Real.rpow_pos_of_pos hu _).ne'
    have hpow2 : x ^ ((k : ℤ) - (-(k : ℤ))) = u ^ 2 := by
      rw [sub_neg_eq_add, ← mul_two, zpow_mul, zpow_natCast, hxk, zpow_two, sq]
    rwa [zpow_natCast, hxk, hpow2, zpow_neg, zpow_natCast, hxk] at hx
  have hsq_pos : ∀ u : ℝ, 0 < u → F (u ^ 2) = 2 * u * F u := fun u hu ↦ by
    have hu1 : 0 < u + 1 := by linarith
    have huu1 : 0 < u * (u + 1) := mul_pos hu hu1
    have hGpart := congrArg G (show (u * (u + 1))⁻¹ = u⁻¹ - (u + 1)⁻¹ by
      field_simp [hu.ne', hu1.ne']; ring)
    rw [map_sub] at hGpart
    have hGu : G u⁻¹ = F u / u ^ 2 := by
      have h1 := hpos_eq u hu; field_simp [hu.ne'] at h1 ⊢; linarith
    have hGu1 : G (u + 1)⁻¹ = F u / (u + 1) ^ 2 := by
      have h1 := hpos_eq (u + 1) hu1
      rw [show F (u + 1) = F u by rw [map_add, hF1, add_zero]] at h1
      field_simp [hu1.ne'] at h1 ⊢; linarith
    have hGuu1 : G (u * (u + 1))⁻¹ = (F (u ^ 2) + F u) / (u * (u + 1)) ^ 2 := by
      have h1 := hpos_eq (u * (u + 1)) huu1
      rw [show F (u * (u + 1)) = F (u ^ 2) + F u by
        rw [show u * (u + 1) = u ^ 2 + u by ring, map_add]] at h1
      field_simp [huu1.ne'] at h1 ⊢; linarith
    rw [hGuu1, hGu, hGu1] at hGpart
    have hcleared := congrArg (· * (u ^ 2 * (u + 1) ^ 2)) hGpart
    have hne1 : u ≠ 0 := hu.ne'
    have hne2 : u + 1 ≠ 0 := hu1.ne'
    field_simp [hne1, hne2] at hcleared
    linarith
  have hFder : IsAdditiveDerivation F := isAdditiveDerivation_of_sq_pos hF1 hsq_pos
  have hGneg_pos : ∀ v : ℝ, 0 < v → G v = -F v := fun v hv ↦ by
    have h1 := hpos_eq v⁻¹ (inv_pos.mpr hv)
    have hFv : F v⁻¹ = -(v⁻¹ ^ 2) * F v := by simpa using hFder.map_zpow hv.ne' (-1)
    rw [inv_inv, hFv] at h1
    have hne : v ≠ 0 := hv.ne'
    field_simp [hne] at h1 ⊢; linarith
  have hGneg : ∀ x : ℝ, G x = -F x := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    have hGxN : G (x + (N : ℝ)) = G x := by simpa using addMonoidHom_add_ratCast hG1 x (N : ℚ)
    have hFxN : F (x + (N : ℝ)) = F x := by simpa using addMonoidHom_add_ratCast hF1 x (N : ℚ)
    rw [← hGxN, hGneg_pos _ (by linarith), hFxN]
  have hGeq : (G : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * F x := by ext x; simp [hGneg x]
  exact ⟨hFder, hGeq ▸ isAdditiveDerivation_smul_real hFder (-1), fun x ↦ by rw [hGneg x]; ring⟩

private def altSum {R : Type*} [CommRing R] (a : ℕ) (f : ℕ → R) : R :=
  ∑ i ∈ Finset.range a, ((-1 : ℤ) ^ (a - 1 - i) * ((a - 1).choose i : ℤ)) • f i

private lemma altSum_sum {R : Type*} [CommRing R] {ι : Type*} (a : ℕ) (s : Finset ι)
    (f : ι → ℕ → R) :
    altSum a (fun i ↦ ∑ j ∈ s, f j i) = ∑ j ∈ s, altSum a (fun i ↦ f j i) := by
  simp only [altSum, Finset.smul_sum]; exact Finset.sum_comm

private lemma altSum_mul_const {R : Type*} [CommRing R] (a : ℕ) (f : ℕ → R) (c : R) :
    altSum a (fun i ↦ c * f i) = c * altSum a f := by
  simp only [altSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

private lemma altSum_congr {R : Type*} [CommRing R] {a : ℕ} {f g : ℕ → R}
    (h : ∀ i ∈ Finset.range a, f i = g i) : altSum a f = altSum a g := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [h i hi]

private lemma altSum_add_pow_eq {R : Type*} [CommRing R] {a j : ℕ} (ha : 0 < a) (c : R) :
    altSum a (fun i ↦ (c + (i : R)) ^ j) = (Δ_[(1 : R)]^[a - 1] (fun r : R ↦ r ^ j)) (0 + c) := by
  have hsh := fwdDiff_iter_eq_sum_shift (1 : R) (fun r : R ↦ (r + c) ^ j) (a - 1) 0
  have halg : altSum a (fun i ↦ (c + (i : R)) ^ j) =
      Δ_[(1 : R)]^[a - 1] (fun r : R ↦ (r + c) ^ j) 0 := by
    rw [hsh, altSum, show a - 1 + 1 = a by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [nsmul_eq_mul, mul_one, zero_add, add_comm c (i : R)]
  rw [halg, fwdDiff_iter_comp_add (1 : R) (fun r : R ↦ r ^ j) c (a - 1) 0]

private lemma altSum_add_pow_lt {R : Type*} [CommRing R] {a j : ℕ} (ha : 0 < a) (hj : j < a - 1)
    (c : R) : altSum a (fun i ↦ (c + (i : R)) ^ j) = 0 := by
  rw [altSum_add_pow_eq ha c, fwdDiff_iter_pow_eq_zero_of_lt hj, Pi.zero_apply]

private lemma altSum_add_pow_pred {R : Type*} [CommRing R] {a : ℕ} (ha : 0 < a) (c : R) :
    altSum a (fun i ↦ (c + (i : R)) ^ (a - 1)) = (Nat.factorial (a - 1) : R) := by
  rw [altSum_add_pow_eq ha c, fwdDiff_iter_eq_factorial]; rfl

private lemma altSum_addMonoidHom_add_pow {F : ℝ →+ ℝ} (hF1 : F 1 = 0) {a : ℕ} (ha : 0 < a)
    (z : ℝ) (q : ℕ) :
    altSum a (fun i ↦ F ((z + ((q + i : ℕ) : ℝ)) ^ a)) =
      (Nat.factorial (a - 1) : ℝ) * (a : ℝ) * F z := by
  have hexp : ∀ i : ℕ, F ((z + ((q + i : ℕ) : ℝ)) ^ a) =
      ∑ t ∈ Finset.range a, (a.choose t : ℝ) * F (z ^ (a - t)) * ((q : ℝ) + (i : ℝ)) ^ t := by
    intro i
    rw [show ((q + i : ℕ) : ℝ) = (((q + i : ℕ) : ℚ) : ℝ) by norm_cast,
      addMonoidHom_add_ratCast_pow_of_one hF1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; push_cast; rfl
  rw [altSum_congr (fun i _ ↦ hexp i), altSum_sum, Finset.sum_eq_single (a - 1)]
  · rw [altSum_mul_const, altSum_add_pow_pred ha (q : ℝ), show a - (a - 1) = 1 by omega, pow_one,
      choose_pred ha]; ring
  · intro t ht _; rw [Finset.mem_range] at ht
    rw [altSum_mul_const, altSum_add_pow_lt ha (by omega) (q : ℝ), mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma kannappan_kurepa_pos_neg_coeff {F G : ℝ →+ ℝ} (hF1 : F 1 = 0) (hG1 : G 1 = 0)
    {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ (a : ℤ)) = x ^ ((a : ℤ) - (-(k : ℤ))) * G (x ^ (-(k : ℤ))))
    (z : ℝ) : (a : ℝ) * F z = -(k : ℝ) * G z := by
  obtain ⟨q, hq⟩ := exists_nat_gt (-z)
  let A : ℕ → ℝ := fun i ↦ z + ((q + i : ℕ) : ℝ)
  have hA_pos : ∀ i : ℕ, 0 < A i := fun i ↦ by dsimp [A]; push_cast; linarith
  let P_L : ℝ[X] := Polynomial.C (Nat.factorial (a - 1) : ℝ) *
    ∑ j ∈ Finset.range k, Polynomial.C ((k.choose j : ℝ) * G (z ^ (k - j))) * Polynomial.X ^ j
  let P_R : ℝ[X] := altSum a (fun i ↦ ∑ j ∈ Finset.range k,
    Polynomial.C ((-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
      (A i ^ (a + k) * G ((A i)⁻¹ ^ (j + 1)))) *
      (Polynomial.C ((q + i : ℕ) : ℝ) - Polynomial.X) ^ j)
  have hPL_eval : ∀ s : ℕ, P_L.eval (s : ℝ) = (Nat.factorial (a - 1) : ℝ) * G ((z + (s : ℝ)) ^ k) :=
    fun s ↦ by
      have hGs : G ((z + (s : ℝ)) ^ k) =
          ∑ j ∈ Finset.range k, (k.choose j : ℝ) * G (z ^ (k - j)) * (s : ℝ) ^ j := by
        rw [show (s : ℝ) = ((s : ℚ) : ℝ) by norm_cast, addMonoidHom_add_ratCast_pow_of_one hG1]
      dsimp only [P_L]
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_range_C_mul_X_pow, hGs]
  have hPR_eval : ∀ s : ℕ, q + a ≤ s → P_L.eval (s : ℝ) = P_R.eval (s : ℝ) := by
    intro s hs
    let B : ℝ := z + (s : ℝ)
    have hqs : (q : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : q ≤ s)
    have hB_ne : B ≠ 0 := (by dsimp [B]; linarith : 0 < B).ne'
    let r : ℕ → ℤ := fun i ↦ ((q + i : ℕ) : ℤ) - (s : ℤ)
    have hr_ne : ∀ i ∈ Finset.range a, (r i : ℝ) ≠ 0 := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega : (q + i : ℤ) ≠ s))
    have hLHS_i : ∀ i ∈ Finset.range a,
        B ^ (a + k) * F ((A i / B) ^ a) / (r i : ℝ) =
          ∑ j ∈ Finset.range a, (a.choose (j + 1) : ℝ) * (B ^ (a + k) * F (B⁻¹ ^ (j + 1))) *
            ((((q : ℝ) - (s : ℝ)) + (i : ℝ)) ^ j) := by
      intro i hi
      have hAiB : A i / B = 1 + ((r i : ℚ) : ℝ) * B⁻¹ := by
        have hAB : A i - B = (r i : ℝ) := by dsimp [A, B, r]; push_cast; ring
        push_cast; field_simp [hB_ne]; linarith
      rw [hAiB, addMonoidHom_one_add_ratCast_mul_pow_of_one hF1, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hri_ne : (r i : ℝ) ≠ 0 := hr_ne i hi
      have hri_cast : (r i : ℝ) = ((q : ℝ) - (s : ℝ)) + (i : ℝ) := by
        dsimp [r]; push_cast; ring
      rw [Rat.cast_intCast, ← hri_cast]; field_simp [hri_ne]; ring
    have hLHS_sum :
        altSum a (fun i ↦ B ^ (a + k) * F ((A i / B) ^ a) / (r i : ℝ)) = P_L.eval (s : ℝ) := by
      rw [altSum_congr hLHS_i, altSum_sum, Finset.sum_eq_single (a - 1)]
      · rw [altSum_mul_const, altSum_add_pow_pred ha ((q : ℝ) - (s : ℝ)),
          show (a - 1) + 1 = a by omega, Nat.choose_self, Nat.cast_one, one_mul]
        have hinv := h B⁻¹ (inv_ne_zero hB_ne)
        have h2 : (B⁻¹) ^ ((a : ℤ) - (-(k : ℤ))) = B ^ (-((a + k : ℕ) : ℤ)) := by
          rw [sub_neg_eq_add, inv_zpow, zpow_neg]; push_cast; rfl
        have h3 : (B⁻¹) ^ (-(k : ℤ)) = B ^ k := by
          rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
        rw [zpow_natCast, h2, h3] at hinv
        have hBk : B ^ (a + k) * F (B⁻¹ ^ a) = G (B ^ k) := by
          rw [hinv, ← zpow_natCast B (a + k), ← mul_assoc, ← zpow_add₀ hB_ne,
            add_neg_cancel, zpow_zero, one_mul]
        rw [hBk, hPL_eval s, mul_comm]
      · intro j hj _; rw [Finset.mem_range] at hj
        rw [altSum_mul_const, altSum_add_pow_lt ha (by omega) ((q : ℝ) - (s : ℝ)), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hRHS_i : ∀ i ∈ Finset.range a,
        B ^ (a + k) * F ((A i / B) ^ a) / (r i : ℝ) =
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
            (A i ^ (a + k) * G ((A i)⁻¹ ^ (j + 1))) * (((q + i : ℕ) : ℝ) - (s : ℝ)) ^ j := by
      intro i hi
      have hAi_ne : A i ≠ 0 := (hA_pos i).ne'
      have hx_eq := h (A i / B) (div_ne_zero hAi_ne hB_ne)
      have hexp_pow : (A i / B) ^ ((a : ℤ) - (-(k : ℤ))) = A i ^ (a + k) / B ^ (a + k) := by
        rw [sub_neg_eq_add, ← Nat.cast_add, zpow_natCast, div_pow]
      have hinv_pow : (A i / B) ^ (-(k : ℤ)) = (B / A i) ^ k := by
        rw [zpow_neg, zpow_natCast, div_pow, inv_div, div_pow]
      have hBA : B / A i = 1 + ((-r i : ℚ) : ℝ) * (A i)⁻¹ := by
        have hAB : A i - B = (r i : ℝ) := by dsimp [A, B, r]; push_cast; ring
        push_cast; field_simp [hAi_ne]; linarith
      rw [zpow_natCast, hexp_pow, hinv_pow, hBA,
        addMonoidHom_one_add_ratCast_mul_pow_of_one hG1] at hx_eq
      rw [hx_eq, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hB_ne), Finset.mul_sum,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hri_ne : (r i : ℝ) ≠ 0 := hr_ne i hi
      have hri_cast : (r i : ℝ) = ((q + i : ℕ) : ℝ) - (s : ℝ) := by
        dsimp [r]; push_cast; ring
      push_cast; rw [neg_pow, pow_succ (r i : ℝ)]
      have hterm : A i ^ (a + k) * ((k.choose (j + 1) : ℝ) * G ((A i)⁻¹ ^ (j + 1)) *
          ((-1 : ℝ) ^ (j + 1) * ((r i : ℝ) ^ j * (r i : ℝ)))) / (r i : ℝ) =
          (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
            (A i ^ (a + k) * G ((A i)⁻¹ ^ (j + 1))) * (r i : ℝ) ^ j := by field_simp [hri_ne]
      rw [hterm, hri_cast]; push_cast; rfl
    have hPR_val : P_R.eval (s : ℝ) =
        altSum a (fun i ↦ B ^ (a + k) * F ((A i / B) ^ a) / (r i : ℝ)) := by
      rw [altSum_congr hRHS_i]; dsimp only [P_R, altSum]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, map_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [← hLHS_sum, hPR_val]
  have hPLR : P_L = P_R := by
    refine Polynomial.eq_of_infinite_eval_eq P_L P_R ?_
    have hinj : Function.Injective (fun s : ℕ ↦ ((q + a + s : ℕ) : ℝ)) := fun s₁ s₂ hs ↦ by
      have hnat := Nat.cast_injective (R := ℝ) hs; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨s, rfl⟩; exact hPR_eval (q + a + s) (by omega)
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (k - 1)) hPLR
  have hPL_coeff : P_L.coeff (k - 1) = (Nat.factorial (a - 1) : ℝ) * (k : ℝ) * G z := by
    dsimp [P_L]; rw [Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]
    simp only [show k - 1 < k by omega, ↓reduceIte, show k - (k - 1) = 1 by omega, pow_one,
      choose_pred hk]; ring
  have hPR_coeff : P_R.coeff (k - 1) = -((Nat.factorial (a - 1) : ℝ) * (a : ℝ) * F z) := by
    have hcoeff_alt : ∀ (g : ℕ → ℝ[X]) (t : ℕ),
        (altSum a g).coeff t = altSum a (fun i ↦ (g i).coeff t) := fun g t ↦ by
      simp only [altSum, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply]
    dsimp [P_R]; rw [hcoeff_alt]
    have hterm : ∀ i ∈ Finset.range a,
        (∑ j ∈ Finset.range k,
          Polynomial.C ((-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
            (A i ^ (a + k) * G ((A i)⁻¹ ^ (j + 1)))) *
            (Polynomial.C ((q + i : ℕ) : ℝ) - Polynomial.X) ^ j).coeff (k - 1) =
          -F (A i ^ a) := by
      intro i _
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (k - 1)]
      · rw [Polynomial.coeff_C_mul, coeff_C_sub_X_pow]
        simp only [le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
          one_mul, mul_one, show (k - 1) + 1 = k by omega]
        have hpow_neg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1) = -1 := by
          rw [← pow_add, show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]; norm_num
        have hAi_eq := h (A i) (hA_pos i).ne'
        rw [zpow_natCast, sub_neg_eq_add, ← Nat.cast_add, zpow_natCast, zpow_neg, zpow_natCast,
          ← inv_pow] at hAi_eq
        calc (-1 : ℝ) ^ k * (A i ^ (a + k) * G ((A i)⁻¹ ^ k)) * (-1 : ℝ) ^ (k - 1)
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) * (A i ^ (a + k) * G ((A i)⁻¹ ^ k)) := by ring
          _ = -1 * F (A i ^ a) := by rw [hpow_neg, ← hAi_eq]
          _ = -F (A i ^ a) := by ring
      · intro j hj _; rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_C_mul, coeff_C_sub_X_pow]; simp [show ¬k - 1 ≤ j by omega]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [altSum_congr hterm]
    have hneg_sum : altSum a (fun i ↦ -F (A i ^ a)) = -altSum a (fun i ↦ F (A i ^ a)) := by
      simp only [altSum, zsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    rw [hneg_sum, altSum_addMonoidHom_add_pow hF1 ha z q]
  rw [hPL_coeff, hPR_coeff] at hc
  have hfac : (Nat.factorial (a - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_left_cancel₀ hfac (by
    linarith : (Nat.factorial (a - 1) : ℝ) * ((a : ℝ) * F z) =
      (Nat.factorial (a - 1) : ℝ) * (-(k : ℝ) * G z))

private lemma kannappan_kurepa_pos_neg {F G : ℝ →+ ℝ} (hF1 : F 1 = 0) (hG1 : G 1 = 0)
    {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hak : a ≠ k)
    (h : ∀ x : ℝ, x ≠ 0 → F (x ^ (a : ℤ)) = x ^ ((a : ℤ) - (-(k : ℤ))) * G (x ^ (-(k : ℤ)))) :
    IsAdditiveDerivation F ∧ IsAdditiveDerivation G ∧
      ∀ x : ℝ, (a : ℝ) * F x = -(k : ℝ) * G x := by
  have hrel := kannappan_kurepa_pos_neg_coeff hF1 hG1 ha hk h
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let c : ℝ := -(a : ℝ) / (k : ℝ)
  let H : ℝ →+ ℝ := ⟨⟨fun z ↦ c * G z, by simp⟩, fun x y ↦ by dsimp; rw [map_add, mul_add]⟩
  have hH1 : H 1 = 0 := by simp [H, hG1]
  have hG_to_F : ∀ z : ℝ, G z = c * F z := fun z ↦ by
    have hrz := hrel z; dsimp [c]; field_simp [hk_ne] at hrz ⊢; linarith
  have hsq_eq : ∀ x : ℝ, x ≠ 0 →
      F (x ^ (a ^ 2)) = x ^ (((a ^ 2 : ℕ) : ℤ) - ((k ^ 2 : ℕ) : ℤ)) * H (x ^ (k ^ 2)) := by
    intro x hx
    have h1 := h (x ^ a) (pow_ne_zero a hx)
    have h2 := h (x ^ (-(k : ℤ))) (zpow_ne_zero _ hx)
    rw [show (x ^ a) ^ (a : ℤ) = x ^ (a ^ 2) by rw [zpow_natCast, ← pow_mul, ← sq],
      show (x ^ a) ^ (-(k : ℤ)) = (x ^ (-(k : ℤ))) ^ (a : ℤ) by
        rw [← zpow_natCast x a, ← zpow_mul, ← zpow_mul, mul_comm]] at h1
    rw [show (x ^ (-(k : ℤ))) ^ (-(k : ℤ)) = x ^ (k ^ 2) by
      rw [← zpow_mul, neg_mul_neg, ← Nat.cast_mul, zpow_natCast, ← sq]] at h2
    rw [hG_to_F, h2] at h1
    have hp1 : (x ^ a) ^ ((a : ℤ) - (-(k : ℤ))) = x ^ ((a : ℤ) ^ 2 + (a : ℤ) * (k : ℤ)) := by
      rw [← zpow_natCast x a, ← zpow_mul]; congr 1; ring
    have hp2 : (x ^ (-(k : ℤ))) ^ ((a : ℤ) - (-(k : ℤ))) =
        x ^ (-(a : ℤ) * (k : ℤ) - (k : ℤ) ^ 2) := by
      rw [← zpow_mul]; congr 1; ring
    have hmul_p : x ^ ((a : ℤ) ^ 2 + (a : ℤ) * (k : ℤ)) *
        x ^ (-(a : ℤ) * (k : ℤ) - (k : ℤ) ^ 2) =
        x ^ (((a ^ 2 : ℕ) : ℤ) - ((k ^ 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hx]; congr 1; push_cast; ring
    rw [hp1, hp2] at h1
    change F (x ^ (a ^ 2)) = x ^ ((a : ℤ) ^ 2 + (a : ℤ) * (k : ℤ)) *
      (c * (x ^ (-(a : ℤ) * (k : ℤ) - (k : ℤ) ^ 2) * G (x ^ (k ^ 2)))) at h1
    rw [mul_left_comm c, ← mul_assoc (x ^ _), hmul_p] at h1; exact h1
  have ha2k2 : a ^ 2 ≠ k ^ 2 := fun heq ↦ hak (Nat.pow_left_injective (by norm_num) heq)
  obtain ⟨hFder, _, _⟩ :=
    kannappan_kurepa_pos hF1 hH1 (sq_pos_of_pos ha) (sq_pos_of_pos hk) ha2k2 hsq_eq
  have hGeq : (G : ℝ → ℝ) = fun z ↦ c * F z := funext hG_to_F
  exact ⟨hFder, hGeq ▸ isAdditiveDerivation_smul_real hFder c, hrel⟩

end KannappanKurepaHelpers

section KannappanKurepa

/-- **Kannappan–Kurepa Theorem (1970).** Let `f, g : ℝ →+ ℝ` be additive endomorphisms and let
`n, m : ℤ` be distinct nonzero integers such that `f (x ^ n) = x ^ (n - m) * g (x ^ m)` for all
`x ≠ 0`. Then there exist `ℚ`-derivations `F, G : Derivation ℚ ℝ ℝ` such that
`(n : ℝ) * F x = (m : ℝ) * G x`, `f x = F x + f 1 * x`, and `g x = G x + g 1 * x` for all
`x : ℝ`. -/
theorem kannappan_kurepa {f g : ℝ →+ ℝ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n ≠ m)
    (h : ∀ x : ℝ, x ≠ 0 → f (x ^ n) = x ^ (n - m) * g (x ^ m)) :
    ∃ F G : Derivation ℚ ℝ ℝ, (∀ x : ℝ, (n : ℝ) * F x = (m : ℝ) * G x) ∧
      (∀ x : ℝ, f x = F x + f 1 * x) ∧ (∀ x : ℝ, g x = G x + g 1 * x) := by
  have hf1_eq_g1 : f 1 = g 1 := by simpa using h 1 one_ne_zero
  let F₀ : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ f x - f 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  let G₀ : ℝ →+ ℝ :=
    ⟨⟨fun x ↦ g x - g 1 * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
  have hF1 : F₀ 1 = 0 := by simp [F₀]
  have hG1 : G₀ 1 = 0 := by simp [G₀]
  have heq₀ : ∀ x : ℝ, x ≠ 0 → F₀ (x ^ n) = x ^ (n - m) * G₀ (x ^ m) := fun x hx ↦ by
    have hpow : x ^ (n - m) * x ^ m = x ^ n := by rw [← zpow_add₀ hx, sub_add_cancel]
    change f (x ^ n) - f 1 * x ^ n = x ^ (n - m) * (g (x ^ m) - g 1 * x ^ m)
    rw [h x hx, hf1_eq_g1, mul_sub, ← mul_assoc, mul_comm (x ^ (n - m)) (g 1), mul_assoc, hpow]
  have hpos_neg_case : ∀ {P Q : ℝ →+ ℝ} {u v : ℤ}, P 1 = 0 → Q 1 = 0 → 0 < u → v < 0 →
      (∀ x : ℝ, x ≠ 0 → P (x ^ u) = x ^ (u - v) * Q (x ^ v)) →
      IsAdditiveDerivation P ∧ IsAdditiveDerivation Q ∧ ∀ x : ℝ, (u : ℝ) * P x = (v : ℝ) * Q x :=
    fun {P Q u v} hP1 hQ1 hu hv hPQ ↦ by
      have hua : 0 < u.toNat := by omega
      have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
      have huR : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hu_eq
      by_cases huv : u = -v
      · have hv_eq : v = -u := by omega
        obtain ⟨hPder, hQder, hrel⟩ := kannappan_kurepa_neg_self hP1 hQ1 hua
          (fun x hx ↦ by rw [hu_eq, ← hv_eq]; exact hPQ x hx)
        refine ⟨hPder, hQder, fun x ↦ ?_⟩
        have hx := hrel x
        have hvR : -(u : ℝ) = (v : ℝ) := by exact_mod_cast hv_eq.symm
        rw [huR] at hx; rw [hx, ← hvR]
      · have hka : 0 < (-v).toNat := by omega
        have hv_eq : -((-v).toNat : ℤ) = v := by rw [Int.toNat_of_nonneg (by omega), neg_neg]
        obtain ⟨hPder, hQder, hrel⟩ := kannappan_kurepa_pos_neg hP1 hQ1 hua hka (by omega)
          (fun x hx ↦ by rw [hu_eq, hv_eq]; exact hPQ x hx)
        refine ⟨hPder, hQder, fun x ↦ ?_⟩
        have hx := hrel x
        have hvR : (((-v).toNat : ℕ) : ℝ) = -(v : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [huR, hvR] at hx; linarith
  have hcore : IsAdditiveDerivation F₀ ∧ IsAdditiveDerivation G₀ ∧
      ∀ x : ℝ, (n : ℝ) * F₀ x = (m : ℝ) * G₀ x := by
    rcases lt_or_gt_of_ne hn with hn_neg | hn_pos <;>
      rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have hna_eq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have hma_eq : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have heq_pos : ∀ y : ℝ, y ≠ 0 →
          F₀ (y ^ (-n).toNat) = y ^ (((-n).toNat : ℤ) - ((-m).toNat : ℤ)) * G₀ (y ^ (-m).toNat) :=
        fun y hy ↦ by
          have hy' := heq₀ y⁻¹ (inv_ne_zero hy)
          rw [show (y⁻¹) ^ n = y ^ (-n).toNat by rw [inv_zpow', ← zpow_natCast, hna_eq],
            show (y⁻¹) ^ m = y ^ (-m).toNat by rw [inv_zpow', ← zpow_natCast, hma_eq],
            show (y⁻¹) ^ (n - m) = y ^ (((-n).toNat : ℤ) - ((-m).toNat : ℤ)) by
              rw [inv_zpow', hna_eq, hma_eq]; congr 1; ring] at hy'
          exact hy'
      obtain ⟨hFder, hGder, hrel⟩ :=
        kannappan_kurepa_pos hF1 hG1 (by omega) (by omega) (by omega) heq_pos
      refine ⟨hFder, hGder, fun x ↦ ?_⟩
      have hx := hrel x
      have hnaR : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by exact_mod_cast hna_eq
      have hmaR : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by exact_mod_cast hma_eq
      rw [hnaR, hmaR] at hx; linarith
    · obtain ⟨hGder, hFder, hrel⟩ :=
        hpos_neg_case hG1 hF1 hm_pos hn_neg (kannappan_kurepa_swap heq₀)
      exact ⟨hFder, hGder, fun x ↦ (hrel x).symm⟩
    · exact hpos_neg_case hF1 hG1 hn_pos hm_neg heq₀
    · have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have heq_pos : ∀ x : ℝ, x ≠ 0 →
          F₀ (x ^ n.toNat) = x ^ ((n.toNat : ℤ) - (m.toNat : ℤ)) * G₀ (x ^ m.toNat) :=
        fun x hx ↦ by
          rw [← zpow_natCast x n.toNat, ← zpow_natCast x m.toNat, hn_eq, hm_eq]
          exact heq₀ x hx
      obtain ⟨hFder, hGder, hrel⟩ :=
        kannappan_kurepa_pos hF1 hG1 (by omega) (by omega) (by omega) heq_pos
      refine ⟨hFder, hGder, fun x ↦ ?_⟩
      have hx := hrel x
      have hnR : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      have hmR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      rwa [hnR, hmR] at hx
  obtain ⟨hFder, hGder, hrel⟩ := hcore
  refine ⟨hFder.toDerivation, hGder.toDerivation, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [hFder.toDerivation_apply, hGder.toDerivation_apply] using hrel x
  · rw [hFder.toDerivation_apply]; change f x = (f x - f 1 * x) + f 1 * x; ring
  · rw [hGder.toDerivation_apply]; change g x = (g x - g 1 * x) + g 1 * x; ring

end KannappanKurepa

section CorollariesAndWitnesses

/-- **Single-function power characterization of additive real derivations.** If `f : ℝ →+ ℝ`
satisfies `f (x ^ k) = (k : ℝ) * x ^ (k - 1) * f x` for all `x ≠ 0` for some `k ∈ ℤ \ {0, 1}`,
then `f` is an additive real derivation. -/
theorem derivation_of_pow_eq {f : ℝ →+ ℝ} {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (h : ∀ x : ℝ, x ≠ 0 → f (x ^ k) = (k : ℝ) * x ^ (k - 1) * f x) :
    IsAdditiveDerivation f := by
  have hf1 : f 1 = 0 := by
    have h1 := h 1 one_ne_zero
    simp only [one_zpow, mul_one] at h1
    have hne : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk1)
    exact (mul_eq_zero.mp (by linarith : ((k : ℝ) - 1) * f 1 = 0)).resolve_left hne
  let g : ℝ →+ ℝ := ⟨⟨fun x ↦ (k : ℝ) * f x, by simp⟩, fun x y ↦ by dsimp; rw [map_add, mul_add]⟩
  have hfg : ∀ x : ℝ, x ≠ 0 → f (x ^ k) = x ^ (k - 1) * g (x ^ (1 : ℤ)) := fun x hx ↦ by
    simp only [g, zpow_one, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    calc f (x ^ k) = (k : ℝ) * x ^ (k - 1) * f x := h x hx
      _ = x ^ (k - 1) * ((k : ℝ) * f x) := by ring
  obtain ⟨F, _, _, hf_eq, _⟩ := kannappan_kurepa hk0 one_ne_zero hk1 hfg
  refine (isAdditiveDerivation_iff_exists_derivation f).mpr ⟨F, fun x ↦ ?_⟩
  rw [hf_eq x, hf1, zero_mul, add_zero]

/-- **Jurkat–Kurepa Theorem (1965).** Every additive endomorphism `f : ℝ →+ ℝ` satisfying
`f x⁻¹ = x⁻¹ ^ 2 * f x` for all `x ≠ 0` is `ℝ`-linear: `f x = f 1 * x` for all `x : ℝ`. -/
theorem jurkat_kurepa_linear_of_inv {f : ℝ →+ ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → f x⁻¹ = x⁻¹ ^ 2 * f x) : ∀ x : ℝ, f x = f 1 * x := by
  have hpow : ∀ x : ℝ, x ≠ 0 → f (x ^ (-1 : ℤ)) = x ^ ((-1 : ℤ) - (1 : ℤ)) * f (x ^ (1 : ℤ)) :=
    fun x hx ↦ by
      simpa [zpow_neg, zpow_one, show (-1 : ℤ) - 1 = -2 by norm_num, inv_pow] using h x hx
  obtain ⟨F, G, hrel, hfF, hfG⟩ :=
    kannappan_kurepa (by norm_num : (-1 : ℤ) ≠ 0) one_ne_zero (by norm_num : (-1 : ℤ) ≠ 1) hpow
  intro x
  have hFG : F x = G x := by linarith [hfF x, hfG x]
  have hF0 : F x = 0 := by
    have hr := hrel x; rw [← hFG] at hr; push_cast at hr; linarith
  rw [hfF x, hF0, zero_add]

/-- **Maksa Inset-Measure Reciprocal Derivation Theorem.** Every additive endomorphism `f : ℝ →+ ℝ`
satisfying `f x⁻¹ = -(x⁻¹ ^ 2) * f x` for all `x ≠ 0` has the form `f x = F x + f 1 * x` for a
`ℚ`-derivation `F : Derivation ℚ ℝ ℝ`. -/
theorem maksa_inset_derivation_of_inv_neg {f : ℝ →+ ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → f x⁻¹ = -(x⁻¹ ^ 2) * f x) :
    ∃ F : Derivation ℚ ℝ ℝ, ∀ x : ℝ, f x = F x + f 1 * x := by
  have hpow : ∀ x : ℝ, x ≠ 0 →
      f (x ^ (-1 : ℤ)) = x ^ ((-1 : ℤ) - (1 : ℤ)) * (-f) (x ^ (1 : ℤ)) := fun x hx ↦ by
    simp only [zpow_neg, zpow_one, show (-1 : ℤ) - 1 = -2 by norm_num, AddMonoidHom.neg_apply]
    rw [h x hx]; field_simp [hx]
  obtain ⟨F, _, _, hfF, _⟩ :=
    kannappan_kurepa (by norm_num : (-1 : ℤ) ≠ 0) one_ne_zero (by norm_num : (-1 : ℤ) ≠ 1) hpow
  exact ⟨F, hfF⟩

/-- **Positive Nontrivial Derivation Witness.** There exists a nonzero `ℚ`-derivation `D` on `ℝ`
(which in particular is unbounded above on every non-degenerate open interval), and it satisfies
`(m : ℝ) * D (x ^ n) = (n : ℝ) * x ^ (n - m) * D (x ^ m)` for all `n, m : ℤ` and `x ≠ 0`. -/
theorem exists_derivation_ne_zero_pow_eq :
    ∃ D : Derivation ℚ ℝ ℝ, D ≠ 0 ∧
      (∀ a b M : ℝ, a < b → ¬ ∀ x ∈ Set.Ioo a b, D x ≤ M) ∧
      ∀ (n m : ℤ) {x : ℝ}, x ≠ 0 →
        (m : ℝ) * D (x ^ n) = (n : ℝ) * x ^ (n - m) * D (x ^ m) := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  refine ⟨D, hD, ?_, ?_⟩
  · intro a b M hab hbdd; apply hD; ext x
    have hlin := eq_mul_one_of_bddAbove_Ioo (f := (D : ℝ →+ ℝ)) hab hbdd x
    simpa [D.map_one_eq_zero] using hlin
  · intro n m x hx
    rw [D.map_zpow_real hx n, D.map_zpow_real hx m]
    have hpow : x ^ (n - m) * x ^ (m - 1) = x ^ (n - 1) := by
      rw [← zpow_add₀ hx]; congr 1; ring
    calc (m : ℝ) * ((n : ℝ) * x ^ (n - 1) * D x)
        = (n : ℝ) * (m : ℝ) * x ^ (n - 1) * D x := by ring
      _ = (n : ℝ) * (m : ℝ) * (x ^ (n - m) * x ^ (m - 1)) * D x := by rw [hpow]
      _ = (n : ℝ) * x ^ (n - m) * ((m : ℝ) * x ^ (m - 1) * D x) := by ring

/-- **Negative Hamel Additive Witness.** Not every `ℚ`-linear additive endomorphism `f : ℝ →+ ℝ`
vanishing at `1` is a derivation: the Hamel additive map sending `1 ↦ 0` and `√2 ↦ 1` fails
`f (x ^ 2) = 2 * x * f x` at `x = √2`, and is not an additive real derivation. -/
theorem exists_addMonoidHom_not_pow_two_eq :
    ∃ f : ℝ →+ ℝ, f 1 = 0 ∧ ¬ (∀ x : ℝ, f (x ^ 2) = 2 * x * f x) ∧ ¬ IsAdditiveDerivation f := by
  obtain ⟨f, hf1, hfsqrt⟩ := exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  have hnot_sq : ¬ (∀ x : ℝ, f (x ^ 2) = 2 * x * f x) := by
    intro hsq
    have h := hsq (√2)
    have hsq2 : (√2 : ℝ) ^ 2 = (2 : ℕ) := by norm_num
    have hf2 : f ((2 : ℕ) : ℝ) = 0 := by simpa [hf1] using addMonoidHom_ratCast_mul f 2 1
    rw [hsq2, hf2, hfsqrt, mul_one] at h
    have hpos : (0 : ℝ) < √2 := by positivity
    linarith
  refine ⟨f, hf1, hnot_sq, fun hder ↦ ?_⟩
  exact hnot_sq fun x ↦ by rw [sq, hder.2 x x]; ring

end CorollariesAndWitnesses

end Real
