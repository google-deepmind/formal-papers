module

public import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Multi-Character Kummer Function Fields and Twisted Monic $L$-Series

This module develops the function-field Kummer geometry and formal monic $L$-series underlying
products of shifted multiplicative characters over $\mathbb{Z}/p\mathbb{Z}$:
1. **Cyclic exponent decomposition**: every nonempty family of nontrivial multiplicative characters
   $(\chi_a)_{a \in A}$ on $\mathbb{Z}/p\mathbb{Z}$ can be written simultaneously as
   $\chi_a = \eta^{e_a}$ for a single character $\eta$ of order $d \ge 2$ dividing $p - 1$ with
   $1 \le e_a < d$ and $\gcd(d, \gcd_{a \in A} e_a) = 1$.
2. **Multi-character Kummer cover and exact constant field**: for
   $u(X) = \prod_{a \in A} (X - a)^{e_a} \in \mathbb{F}_p(X)$ with
   $\gcd(d, \gcd_{a \in A} e_a) = 1$ and $d \mid p - 1$, the polynomial $Y^d - u(X)$ is irreducible
   over $\mathbb{F}_p(X)$ and its rupture field $K = \mathbb{F}_p(X)[Y]/(Y^d - u(X))$ has exact
   constant field $\mathbb{F}_p$.
3. **Multi-character monic $L$-series and Lagrange polynomiality**: the monic polynomial $L$-series
   attached to $(\psi_a)_{a \in S}$ and linear phase $b X$ admits a `PowerSeries.seqZeta` Euler
   product representation and truncates to a polynomial of degree at most $|S|$ (and at most
   $|S| - 1$ when $b = 0$) whenever $S$ is nonempty and every $\psi_a \ne 1$.
4. **Local fibre splitting and finite-place trace decomposition**: over every finite place $P_q$ of
   $\mathbb{F}_p(X)$, including partially ramified linear places $X - a$ ($a \in A$) resolved via
   the unramified intermediate Kummer subextension $M_a = \mathbb{F}_p(X)(z_a)$ of degree
   $g_a = \gcd(d, e_a)$, the additive trace sum over places of $K$ above $P_q$ decomposes into the
   trivial monic trace term plus the $d - 1$ branch-character monic trace terms.

## Main declarations

- `ZMod.finsetNatGcd`, `ZMod.dvd_finsetNatGcd_iff`, `ZMod.exists_mulChar_generator`,
  `ZMod.exists_cyclic_finset_decomposition`: cyclic generator of `MulChar (ZMod p) ℂ` and reduced
  common-base exponent representation of finite character families.
- `ZMod.multiKummerPoly`, `ZMod.multiKummerElem`, `ZMod.irreducible_X_pow_sub_C_multiKummer`,
  `ZMod.isIntegrallyClosedIn_adjoinRoot_multiKummer`: Kummer rational function
  $\prod_{a \in A} (X - a)^{e_a}$, irreducibility of $Y^d - u(X)$, and exactness of the constant
  field $\mathbb{Z}/p\mathbb{Z}$.
- `ZMod.multiMixedWeight`, `ZMod.multiMixedLSeries`, `ZMod.coeff_zero_multiMixedLSeries`,
  `ZMod.coeff_one_multiMixedLSeries`, `ZMod.multiMixedLSeries_eq_seqZeta`,
  `ZMod.coeff_multiMixedLSeries_eq_zero`, `ZMod.multiMixedLPoly`,
  `ZMod.natDegree_multiMixedLPoly_le`, `ZMod.coe_multiMixedLPoly_eq`,
  `ZMod.coe_multiMixedLPoly_zero_eq`: multi-character monic $L$-series and Lagrange-interpolation
  polynomiality.
- `ZMod.branchChar`, `ZMod.branchSet`, `ZMod.reduced_branch_nonempty_and_nontrivial`,
  `ZMod.IsMultiKummerCover`, `ZMod.multiKummer_finite_place_trace_sum`: branch character systems,
  multi-character Kummer cover predicate, and finite-place trace-sum identity.
- `ZMod.nonvacuity_multiKummer_mod_five`: concrete witness at $p = 5$ with $A = \{0, 1\}$ and
  distinct nontrivial characters of orders $4$ and $2$.

## References

* Arne Winterhof, Zibi Xiao, *Binary Sequences Derived from Differences of Consecutive Primitive
  Roots*, arXiv:2105.08003 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ZMod

/-! ### 1. Cyclic exponent decomposition -/

section FinsetGcd

/-- Greatest common divisor of natural-number values `f a` over a finite set `s`. -/
def finsetNatGcd {α : Type*} (s : Finset α) (f : α → ℕ) : ℕ :=
  s.fold Nat.gcd 0 f

theorem finsetNatGcd_def {α : Type*} (s : Finset α) (f : α → ℕ) :
    finsetNatGcd s f = s.fold Nat.gcd 0 f := by
  rfl

/-- A natural number `m` divides `finsetNatGcd s f` if and only if `m` divides `f a` for every
`a ∈ s`. -/
@[simp, grind =]
theorem dvd_finsetNatGcd_iff {α : Type*} (s : Finset α) (f : α → ℕ) (m : ℕ) :
    m ∣ finsetNatGcd s f ↔ ∀ a ∈ s, m ∣ f a := by
  classical
  induction s using Finset.induction with
  | empty => simp [finsetNatGcd_def]
  | insert a s ha ih =>
    simp only [finsetNatGcd_def, fold_insert ha, Nat.dvd_gcd_iff, mem_insert, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

end FinsetGcd

section CyclicDecomposition

variable {p : ℕ} [Fact p.Prime]

private lemma orderOf_mulChar_dvd (χ : MulChar (ZMod p) ℂ) : orderOf χ ∣ p - 1 := by
  simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ

private lemma orderOf_mulChar_pos (χ : MulChar (ZMod p) ℂ) : 0 < orderOf χ :=
  ExponentialSum.orderOf_mulChar_pos χ

private lemma orderOf_mulChar_cast_ne_zero (χ : MulChar (ZMod p) ℂ) :
    ((orderOf χ : ℕ) : ZMod p) ≠ 0 :=
  ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one
    (by simpa [ZMod.card] using orderOf_mulChar_dvd χ)

private lemma exists_nat_pow_eq_of_generator {G : Type*} [Group G] [Finite G] {g : G}
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (v : G) : ∃ r : ℕ, g ^ r = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg v)
  exact ⟨(k % (orderOf g : ℤ)).toNat, by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k
      (by exact_mod_cast (orderOf_pos g).ne')), zpow_mod_orderOf]⟩

/-- The group `MulChar (ZMod p) ℂ` of complex multiplicative characters modulo a prime `p` admits a
cyclic generator `η₀` of order `p - 1`. -/
theorem exists_mulChar_generator :
    ∃ η₀ : MulChar (ZMod p) ℂ, orderOf η₀ = p - 1 ∧
      ∀ ψ : MulChar (ZMod p) ℂ, ∃ r < p - 1, η₀ ^ r = ψ := by
  classical
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let eqv : MulChar (ZMod p) ℂ ≃* (ZMod p)ˣ := (MulChar.nonempty_mulEquiv_units).some
  have _ : Finite (MulChar (ZMod p) ℂ) := Finite.of_equiv _ eqv.symm.toEquiv
  have hcyc : IsCyclic (MulChar (ZMod p) ℂ) := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    exact ⟨eqv.symm g, fun ψ ↦ by
      obtain ⟨k, hk⟩ := hg (eqv ψ)
      exact ⟨k, by
        change (eqv.symm g) ^ k = ψ; change g ^ k = eqv ψ at hk
        rw [← map_zpow, hk, MulEquiv.symm_apply_apply]⟩⟩
  obtain ⟨η₀, hη₀⟩ := IsCyclic.exists_generator (α := MulChar (ZMod p) ℂ)
  have hη₀_ord : orderOf η₀ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hη₀, MulChar.natCard_eq_natCard_units,
      Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  refine ⟨η₀, hη₀_ord, fun ψ ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_generator hη₀ ψ
  exact ⟨r % (p - 1), Nat.mod_lt r hp1_pos, by rw [← hr, ← hη₀_ord, pow_mod_orderOf]⟩

/-- Every nonempty finite family of nontrivial multiplicative characters `(χ a)_{a ∈ A}` on
`ZMod p` admits a common cyclic base character `η` of order `d ≥ 2` and exponents `e : ZMod p → ℕ`
with `1 ≤ e a < d`, `χ a = η ^ e a` for all `a ∈ A`, and `gcd(d, finsetNatGcd A e) = 1`. -/
theorem exists_cyclic_finset_decomposition {A : Finset (ZMod p)} (hA : A.Nonempty)
    {χ : ZMod p → MulChar (ZMod p) ℂ} (hall : ∀ a ∈ A, χ a ≠ 1) :
    ∃ (η : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ),
      2 ≤ orderOf η ∧ (∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf η ∧ χ a = η ^ e a) ∧
      Nat.gcd (orderOf η) (finsetNatGcd A e) = 1 := by
  classical
  obtain ⟨η₀, hη₀_ord, hη₀_gen⟩ := exists_mulChar_generator (p := p)
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  let k : ZMod p → ℕ := fun a ↦ (hη₀_gen (χ a)).choose
  have hk_lt : ∀ a : ZMod p, k a < p - 1 := fun a ↦ (hη₀_gen (χ a)).choose_spec.1
  have hk_eq : ∀ a : ZMod p, η₀ ^ k a = χ a := fun a ↦ (hη₀_gen (χ a)).choose_spec.2
  have hk_pos : ∀ a ∈ A, 1 ≤ k a := fun a ha ↦ by
    by_contra h0; exact hall a ha (by rw [← hk_eq a, show k a = 0 by omega, pow_zero])
  set g₀ := Nat.gcd (p - 1) (finsetNatGcd A k)
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hp1_pos
  have hg₀_p1 : g₀ ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hg₀_k : ∀ a ∈ A, g₀ ∣ k a := (dvd_finsetNatGcd_iff A k g₀).mp (Nat.gcd_dvd_right _ _)
  set d := (p - 1) / g₀
  set η : MulChar (ZMod p) ℂ := η₀ ^ g₀
  set e : ZMod p → ℕ := fun a ↦ k a / g₀
  have hη_ord : orderOf η = d := by rw [orderOf_pow, hη₀_ord, Nat.gcd_eq_right hg₀_p1]
  have hd_mul : g₀ * d = p - 1 := Nat.mul_div_cancel' hg₀_p1
  have he_spec : ∀ a ∈ A, 1 ≤ e a ∧ e a < d ∧ χ a = η ^ e a := fun a ha ↦ by
    have hmul : g₀ * e a = k a := Nat.mul_div_cancel' (hg₀_k a ha)
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0; have : e a = 0 := by omega
      rw [this, mul_zero] at hmul; have := hk_pos a ha; omega
    · nlinarith [hk_lt a]
    · rw [← hk_eq a, ← pow_mul, hmul]
  obtain ⟨a₀, ha₀⟩ := hA
  have hd_ge2 : 2 ≤ d := by obtain ⟨h1, hlt, _⟩ := he_spec a₀ ha₀; omega
  have hgcd : Nat.gcd d (finsetNatGcd A e) = 1 := by
    have hmul : g₀ * Nat.gcd d (finsetNatGcd A e) = g₀ := by
      rw [← Nat.gcd_mul_left, hd_mul]
      have hfold : g₀ * finsetNatGcd A e = finsetNatGcd A k := by
        refine Nat.dvd_antisymm ?_ ?_
        · rw [dvd_finsetNatGcd_iff]; intro a ha
          rw [← Nat.mul_div_cancel' (hg₀_k a ha)]
          exact mul_dvd_mul_left g₀ ((dvd_finsetNatGcd_iff A e _).mp dvd_rfl a ha)
        · obtain ⟨m, hm⟩ : g₀ ∣ finsetNatGcd A k := Nat.gcd_dvd_right _ _
          have hm_dvd : m ∣ finsetNatGcd A e := by
            rw [dvd_finsetNatGcd_iff]; intro a ha
            have : g₀ * m ∣ g₀ * e a := by
              rw [← hm, Nat.mul_div_cancel' (hg₀_k a ha)]
              exact (dvd_finsetNatGcd_iff A k _).mp dvd_rfl a ha
            exact (Nat.mul_dvd_mul_iff_left hg₀_pos).mp this
          rw [hm]; exact mul_dvd_mul_left g₀ hm_dvd
      rw [hfold]
    exact Nat.eq_of_mul_eq_mul_left hg₀_pos (by simpa using hmul)
  exact ⟨η, e, hη_ord ▸ hd_ge2, fun a ha ↦ hη_ord ▸ he_spec a ha, hη_ord ▸ hgcd⟩

end CyclicDecomposition

/-! ### 2. Multi-character Kummer cover and exact constant field -/

section MultiKummerField

variable {p : ℕ} [Fact p.Prime]

/-- Multi-character Kummer polynomial $\prod_{a \in A} (X - a)^{e_a}$ in
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def multiKummerPoly (A : Finset (ZMod p)) (e : ZMod p → ℕ) : (ZMod p)[X] :=
  ∏ a ∈ A, (X - C a) ^ e a

theorem multiKummerPoly_def (A : Finset (ZMod p)) (e : ZMod p → ℕ) :
    multiKummerPoly A e = ∏ a ∈ A, (X - C a) ^ e a := by
  rfl

/-- `ZMod.multiKummerPoly A e` is nonzero over `ZMod p`. -/
theorem multiKummerPoly_ne_zero (A : Finset (ZMod p)) (e : ZMod p → ℕ) :
    multiKummerPoly A e ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ ↦ pow_ne_zero _ (X_sub_C_ne_zero a)

/-- Image of `ZMod.multiKummerPoly A e` in the rational function field `RatFunc (ZMod p)`. -/
noncomputable def multiKummerElem (A : Finset (ZMod p)) (e : ZMod p → ℕ) :
    RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (multiKummerPoly A e)

theorem multiKummerElem_def (A : Finset (ZMod p)) (e : ZMod p → ℕ) :
    multiKummerElem A e = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (multiKummerPoly A e) := by
  rfl

/-- `ZMod.multiKummerElem A e` is nonzero in `RatFunc (ZMod p)`. -/
theorem multiKummerElem_ne_zero (A : Finset (ZMod p)) (e : ZMod p → ℕ) :
    multiKummerElem A e ≠ 0 :=
  RatFunc.algebraMap_ne_zero (multiKummerPoly_ne_zero A e)

private lemma not_associated_X_sub_C_of_ne {a b : ZMod p} (hne : a ≠ b) :
    ¬ Associated (X - C a : (ZMod p)[X]) (X - C b) := fun hass ↦ by
  have heq := eq_of_monic_of_associated (monic_X_sub_C a) (monic_X_sub_C b) hass
  have h0 := congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) heq
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj] at h0
  exact hne h0

private lemma ord_adicOfIrreducible_multiKummerElem (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    {q : (ZMod p)[X]} (hq : Irreducible q) :
    (Place.adicOfIrreducible hq).ord (multiKummerElem A e) =
      let _ := Classical.propDecidable
      ∑ a ∈ A, (e a : ℤ) * (if Associated q (X - C a) then 1 else 0) := by
  classical
  induction A using Finset.induction with
  | empty => simp [multiKummerElem_def, multiKummerPoly_def, Place.ord_one]
  | insert a s ha ih =>
    have hins : multiKummerElem (insert a s) e =
        algebraMap (ZMod p)[X] (RatFunc (ZMod p)) ((X - C a) ^ e a) * multiKummerElem s e := by
      rw [multiKummerElem_def, multiKummerElem_def, multiKummerPoly_def, multiKummerPoly_def,
        prod_insert ha, map_mul]
    rw [hins, (Place.adicOfIrreducible hq).ord_mul
        (RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)))
        (multiKummerElem_ne_zero s e),
      map_pow, (Place.adicOfIrreducible hq).ord_pow,
      Place.ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C a),
      sum_insert ha, ih]
    simp

private lemma ord_adicOfIrreducible_X_sub_C_multiKummerElem {A : Finset (ZMod p)}
    (e : ZMod p → ℕ) {a₀ : ZMod p} (ha₀ : a₀ ∈ A) :
    (Place.adicOfIrreducible (irreducible_X_sub_C a₀)).ord (multiKummerElem A e) = e a₀ := by
  classical
  rw [ord_adicOfIrreducible_multiKummerElem A e (irreducible_X_sub_C a₀),
    sum_eq_single a₀ (fun a _ hne ↦ by
      simp [not_associated_X_sub_C_of_ne hne.symm]) (fun h ↦ absurd ha₀ h)]
  simp

private lemma exists_place_ord_not_dvd_multiKummer {d ℓ : ℕ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} (hgcd : Nat.gcd d (finsetNatGcd A e) = 1)
    (hℓ : ℓ.Prime) (hℓd : ℓ ∣ d) :
    ∃ P : Place (ZMod p) (RatFunc (ZMod p)), ¬ (ℓ : ℤ) ∣ P.ord (multiKummerElem A e) := by
  by_contra hall; push Not at hall
  have hℓ_all : ∀ a ∈ A, ℓ ∣ e a := fun a ha ↦ by
    have h1 := hall (Place.adicOfIrreducible (irreducible_X_sub_C a))
    rw [ord_adicOfIrreducible_X_sub_C_multiKummerElem e ha] at h1
    exact_mod_cast h1
  exact hℓ.not_dvd_one (hgcd ▸ Nat.dvd_gcd hℓd ((dvd_finsetNatGcd_iff A e ℓ).mpr hℓ_all))

/-- **Kummer irreducibility for shifted linear products**: when `0 < d`, `d ∣ p - 1`, and
`gcd(d, finsetNatGcd A e) = 1`, the polynomial `X ^ d - C (multiKummerElem A e)` is irreducible
over `RatFunc (ZMod p)`. -/
theorem irreducible_X_pow_sub_C_multiKummer {d : ℕ} (hd_pos : 0 < d) (hd : d ∣ p - 1)
    {A : Finset (ZMod p)} {e : ZMod p → ℕ} (hgcd : Nat.gcd d (finsetNatGcd A e) = 1) :
    Irreducible (X ^ d - C (multiKummerElem A e) : (RatFunc (ZMod p))[X]) := by
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
    (F := ZMod p) hd_pos (by simpa [ZMod.card] using hd)
  have hζ_rf : IsPrimitiveRoot (algebraMap (ZMod p) (RatFunc (ZMod p)) ζ) d :=
    hζ.map_of_injective (algebraMap (ZMod p) (RatFunc (ZMod p))).injective
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ_rf fun ℓ hℓ hℓd c hc ↦ ?_
  obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_multiKummer hgcd hℓ hℓd
  exact hP ⟨P.ord c, by rw [← hc, P.ord_pow]⟩

/-- **Exact constant field of the multi-character Kummer cover**: when `0 < d`, `d ∣ p - 1`, and
`gcd(d, finsetNatGcd A e) = 1`, `ZMod p` is integrally closed in the rupture field
`AdjoinRoot (X ^ d - C (multiKummerElem A e))`. -/
theorem isIntegrallyClosedIn_adjoinRoot_multiKummer {d : ℕ} (hd_pos : 0 < d)
    (hd : d ∣ p - 1) {A : Finset (ZMod p)} {e : ZMod p → ℕ}
    (hgcd : Nat.gcd d (finsetNatGcd A e) = 1)
    [Fact (Irreducible (X ^ d - C (multiKummerElem A e) : (RatFunc (ZMod p))[X]))] :
    IsIntegrallyClosedIn (ZMod p)
      (AdjoinRoot (X ^ d - C (multiKummerElem A e) : (RatFunc (ZMod p))[X])) := by
  set u := multiKummerElem A e
  let K := AdjoinRoot (X ^ d - C u : (RatFunc (ZMod p))[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc (ZMod p))[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hF : IsFunctionField (ZMod p) (RatFunc (ZMod p)) := IsFunctionField.ratFunc (ZMod p)
  have hmon : (X ^ d - C u : (RatFunc (ZMod p))[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc (ZMod p)) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc (ZMod p))[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0; exact sub_eq_zero.mp h0
  have hgen : (RatFunc (ZMod p))⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ : FiniteDimensional (RatFunc (ZMod p)) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc (ZMod p)) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := ExponentialSum.exists_isPrimitiveRoot_of_dvd_card_sub_one
    (F := ZMod p) hd_pos (by simpa [ZMod.card] using hd)
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun c hc ↦ ?_
  let k' := (ZMod p)⟮c⟯; let E := constantCompositum (RatFunc (ZMod p)) k' K
  let _ : FiniteDimensional (ZMod p) k' := IntermediateField.adjoin.finiteDimensional hc.isIntegral
  have _ : Finite k' := Module.finite_of_finite (ZMod p)
  let _ : Algebra.IsSeparable (ZMod p) k' := inferInstance
  let _ : Algebra k' E := constantCompositumAlgebra (RatFunc (ZMod p)) k' K
  have _ : IsScalarTower (ZMod p) k' E :=
    isScalarTower_base_constantCompositum (ZMod p) (RatFunc (ZMod p)) k' K
  have _ : IsScalarTower k' E K :=
    isScalarTower_constantCompositum (RatFunc (ZMod p)) k' K
  have hcomp : constantCompositum (RatFunc (ZMod p)) k' E = ⊤ :=
    (constantCompositum_eq_top_iff (RatFunc (ZMod p)) k' K E).mpr rfl
  let _ : FiniteDimensional (RatFunc (ZMod p)) E :=
    finiteDimensional_of_constantCompositum_eq_top (k := ZMod p) hcomp
  let _ : FiniteDimensional E K := FiniteDimensional.right (RatFunc (ZMod p)) E K
  have hle_y : (RatFunc (ZMod p))⟮y⟯ ≤ (E⟮y⟯).restrictScalars (RatFunc (ZMod p)) :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E y))
  have hK_gen : E⟮y⟯ = ⊤ := top_unique fun z _ ↦ hle_y (by rw [hgen]; trivial)
  have hζE : IsPrimitiveRoot
      (algebraMap (RatFunc (ZMod p)) E (algebraMap (ZMod p) (RatFunc (ZMod p)) ζ)) d :=
    (hζ.map_of_injective (algebraMap (ZMod p) (RatFunc (ZMod p))).injective).map_of_injective
      (algebraMap (RatFunc (ZMod p)) E).injective
  have hy_powE : y ^ d = algebraMap E K (algebraMap (RatFunc (ZMod p)) E u) := by
    rw [hy_pow, ← IsScalarTower.algebraMap_apply (RatFunc (ZMod p)) E K]
  obtain ⟨w, _, hw_pow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζE hy_powE hK_gen
  set m := Module.finrank E K; set r := Module.finrank (RatFunc (ZMod p)) E
  have hrm : r * m = d := (Module.finrank_mul_finrank (RatFunc (ZMod p)) E K).trans hfin
  rw [show d / m = r by rw [← hrm, Nat.mul_div_cancel _ Module.finrank_pos]] at hw_pow
  have hr1 : r = 1 := by
    by_contra hrne1
    obtain ⟨ℓ, hℓ, hℓr⟩ := Nat.exists_prime_and_dvd hrne1
    obtain ⟨P, hP⟩ := exists_place_ord_not_dvd_multiKummer hgcd hℓ (hℓr.trans ⟨m, hrm.symm⟩)
    obtain ⟨Q_F, hQF⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
      (F' := E) hF hF.finite_extension P
    let Q : Place k' E := Place.constantsEquiv (ZMod p) k' E Q_F
    have he1 : Q_F.ramificationIdx (RatFunc (ZMod p)) = 1 := by
      simpa only [Q, Place.ramificationIdx_def, Place.valuation_constantsEquiv] using
        Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := ZMod p) hcomp Q
    have hord_eq : Q_F.ord (algebraMap (RatFunc (ZMod p)) E u) = P.ord u := by
      have h := Place.ord_algebraMap_restrict (k := ZMod p) (k' := ZMod p)
        (F := RatFunc (ZMod p)) (F' := E) Q_F u
      change Q_F.restrict (ZMod p) (RatFunc (ZMod p)) = P at hQF
      rwa [he1, hQF, Nat.cast_one, one_mul] at h
    exact hP (dvd_trans (Int.ofNat_dvd.mpr hℓr)
      ⟨Q_F.ord w, by rw [← hord_eq, ← hw_pow, Q_F.ord_pow]⟩)
  have hcE : c ∈ E := algebraMap_mem_constantCompositum (RatFunc (ZMod p)) k' K
    ⟨c, IntermediateField.mem_adjoin_simple_self (ZMod p) c⟩
  rw [IntermediateField.finrank_eq_one_iff.mp hr1, IntermediateField.mem_bot] at hcE
  obtain ⟨f, hf⟩ := hcE
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hf ▸ hc.isIntegral) : IsIntegral (ZMod p) f)
  exact ⟨a, by rw [IsScalarTower.algebraMap_apply (ZMod p) (RatFunc (ZMod p)) K, ha, hf]⟩

end MultiKummerField

/-! ### 3. Multi-character monic $L$-series and Lagrange-interpolation polynomiality -/

section MultiMixedLSeries

variable {p : ℕ} [Fact p.Prime]

/-- Multi-character mixed polynomial weight
$\bigl(\prod_{a \in S} \psi_a((-1)^{\deg g} g(a))\bigr) e_p(-b \cdot \mathrm{nextCoeff}(g))$ on
$(\mathbb{Z}/p\mathbb{Z})[X]$. -/
noncomputable def multiMixedWeight (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (g : (ZMod p)[X]) : ℂ :=
  (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ g.natDegree * g.eval a)) *
    (stdAddChar (b * (-g.nextCoeff)) : ℂ)

theorem multiMixedWeight_def (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (g : (ZMod p)[X]) :
    multiMixedWeight ψ S b g =
      (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ g.natDegree * g.eval a)) *
        (stdAddChar (b * (-g.nextCoeff)) : ℂ) := by
  rfl

@[simp, grind =]
theorem multiMixedWeight_one (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) : multiMixedWeight ψ S b 1 = 1 := by
  simp [multiMixedWeight_def, nextCoeff]

/-- Multiplicativity of `ZMod.multiMixedWeight` on monic polynomials. -/
theorem multiMixedWeight_mul (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) {g₁ g₂ : (ZMod p)[X]}
    (h₁ : g₁.Monic) (h₂ : g₂.Monic) :
    multiMixedWeight ψ S b (g₁ * g₂) = multiMixedWeight ψ S b g₁ * multiMixedWeight ψ S b g₂ := by
  simp only [multiMixedWeight_def, h₁.natDegree_mul h₂, pow_add, eval_mul, h₁.nextCoeff_mul h₂,
    neg_add]
  have hprod : (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ g₁.natDegree * (-1 : ZMod p) ^ g₂.natDegree *
      (g₁.eval a * g₂.eval a))) =
      (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ g₁.natDegree * g₁.eval a)) *
      (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ g₂.natDegree * g₂.eval a)) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun a _ ↦ ?_
    rw [← map_mul]; congr 1; ring
  have hadd : (stdAddChar (b * (-g₁.nextCoeff + -g₂.nextCoeff)) : ℂ) =
      (stdAddChar (b * (-g₁.nextCoeff)) : ℂ) * (stdAddChar (b * (-g₂.nextCoeff)) : ℂ) := by
    rw [mul_add, AddChar.map_add_eq_mul]
  rw [hprod, hadd]; ring

/-- Formal monic $L$-series $\sum_{n \ge 0} \bigl(\sum_{g \in \mathcal{M}_n}
w_{\psi, S, b}(g)\bigr) X^n \in \mathbb{C}\llbracket X\rrbracket$ attached to a family of
multiplicative characters $\psi$ on $S$ and additive frequency $b$. -/
noncomputable def multiMixedLSeries (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) : PowerSeries ℂ :=
  monicLSeries (multiMixedWeight ψ S b)

theorem multiMixedLSeries_def (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) :
    multiMixedLSeries ψ S b = monicLSeries (multiMixedWeight ψ S b) := by
  rfl

@[simp, grind =]
theorem coeff_zero_multiMixedLSeries (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) :
    PowerSeries.coeff 0 (multiMixedLSeries ψ S b) = 1 := by
  rw [multiMixedLSeries_def, coeff_zero_monicLSeries, multiMixedWeight_one]

/-- Linear coefficient of `ZMod.multiMixedLSeries`:
`[X^1] multiMixedLSeries ψ S b = ∑ x, (∏ a ∈ S, (ψ a) (x - a)) * stdAddChar (b * x)`. -/
theorem coeff_one_multiMixedLSeries (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) :
    PowerSeries.coeff 1 (multiMixedLSeries ψ S b) =
      ∑ x : ZMod p, (∏ a ∈ S, (ψ a) (x - a)) * (stdAddChar (b * x) : ℂ) := by
  rw [multiMixedLSeries_def, coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) h]
  refine sum_congr rfl fun x _ ↦ ?_
  have hnext : (X - C x : (ZMod p)[X]).nextCoeff = -x := by
    rw [nextCoeff_of_natDegree_pos (by simp), natDegree_X_sub_C]; simp
  simp only [multiMixedWeight_def, natDegree_X_sub_C, eval_sub, eval_X, eval_C, pow_one, hnext,
    neg_neg]
  congr 1; exact prod_congr rfl fun a _ ↦ by congr 1; ring

/-- `PowerSeries.seqZeta` Euler-product representation of `ZMod.multiMixedLSeries`. -/
theorem multiMixedLSeries_eq_seqZeta (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) :
    multiMixedLSeries ψ S b = PowerSeries.seqZeta (monicTraceSum (multiMixedWeight ψ S b)) :=
  monicLSeries_eq_seqZeta (multiMixedWeight_one ψ S b)
    (fun _ _ h₁ h₂ ↦ multiMixedWeight_mul ψ S b h₁ h₂)

private noncomputable def evalLowEquiv (S : Finset (ZMod p)) :
    (Fin S.card → ZMod p) ≃ (S → ZMod p) := by
  let f : (Fin S.card → ZMod p) → (S → ZMod p) :=
    fun c a ↦ (∑ i : Fin S.card, C (c i) * X ^ (i : ℕ)).eval a.val
  have hinj : Function.Injective f := fun c₁ c₂ h ↦ by
    set P : (ZMod p)[X] := ∑ i : Fin S.card, C (c₁ i - c₂ i) * X ^ (i : ℕ)
    have hPsub : P = (∑ i : Fin S.card, C (c₁ i) * X ^ (i : ℕ)) -
        (∑ i : Fin S.card, C (c₂ i) * X ^ (i : ℕ)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [map_sub, sub_mul]
    have hP0 : P = 0 := by
      by_contra hne
      have hle : S.card ≤ P.natDegree := (card_le_card fun a ha ↦ by
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hPsub, eval_sub, sub_eq_zero]
        exact congrFun h ⟨a, ha⟩).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
      have hhi : ∀ k, S.card ≤ k → P.coeff k = 0 := fun k hk ↦ by
        simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
        exact sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]
      exact leadingCoeff_ne_zero.mpr hne (hhi P.natDegree hle)
    ext i; have hi := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i.val) hP0
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hi
    rw [sum_eq_single i (fun j _ hj ↦ by simp [show i.val ≠ j.val from fun e ↦ hj (Fin.ext e.symm)])
      (fun hm ↦ absurd (mem_univ _) hm)] at hi; simpa [sub_eq_zero] using hi
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩)

/-- **Multi-character Lagrange-interpolation polynomiality**: when `S` is nonempty and `ψ a ≠ 1`
for every `a ∈ S`, the degree-`n` coefficient of `multiMixedLSeries ψ S b` vanishes whenever
`n > |S|`, and also at `n = |S|` when `b = 0`. -/
theorem coeff_multiMixedLSeries_eq_zero {ψ : ZMod p → MulChar (ZMod p) ℂ}
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hψ : ∀ a ∈ S, ψ a ≠ 1) (b : ZMod p) {n : ℕ}
    (hn : S.card < n ∨ (S.card = n ∧ b = 0)) :
    PowerSeries.coeff n (multiMixedLSeries ψ S b) = 0 := by
  have hrle : S.card ≤ n := by rcases hn with h | ⟨h, _⟩ <;> omega
  have hnpos : 0 < n := by have := hS.card_pos; omega
  let mkM : (Fin n → ZMod p) → (ZMod p)[X] := fun c ↦ X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hmkM_coeff_all : ∀ c (k : ℕ), (mkM c).coeff k =
      if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := fun c k ↦ by
    simp only [mkM, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · simp only [hlt, ↓reduceDIte, hlt.ne, ↓reduceIte, zero_add]
      rw [sum_eq_single ⟨k, hlt⟩ (fun j _ hj ↦ by simp [show k ≠ j.val from fun e ↦
        hj (Fin.ext e.symm)]) (fun h ↦ absurd (mem_univ _) h)]; simp
    · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [sum_eq_zero fun j _ ↦ by simp [j.isLt.ne'], add_zero]
    · simp only [not_lt.mpr hgt.le, ↓reduceDIte, hgt.ne', ↓reduceIte, zero_add]
      exact sum_eq_zero fun j _ ↦ by simp [show k ≠ j.val by omega]
  have hmkM_deg : ∀ c, (mkM c).natDegree = n := fun c ↦
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hmkM_coeff_all]; simp [not_lt.mpr hk.le, hk.ne'])
      (le_natDegree_of_ne_zero (by rw [hmkM_coeff_all]; simp))
  have hmkM_inj : Function.Injective mkM := fun c₁ c₂ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa only [hmkM_coeff_all, hk, ↓reduceDIte] using congrArg (fun g : (ZMod p)[X] ↦ g.coeff k) h
  rw [multiMixedLSeries_def, coeff_monicLSeries, monicPolys_def,
    sum_image (fun _ _ _ _ h ↦ hmkM_inj h)]
  set r := S.card
  let splitEquiv : (Fin r → ZMod p) × (Fin (n - r) → ZMod p) ≃ (Fin n → ZMod p) :=
    { toFun := fun ⟨c₁, c₂⟩ i ↦ if hi : i.val < r then c₁ ⟨i.val, hi⟩ else c₂ ⟨i.val - r, by omega⟩
      invFun := fun c ↦ (fun i ↦ c ⟨i.val, by omega⟩, fun j ↦ c ⟨r + j.val, by omega⟩)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ r + j.val < r by omega])
      right_inv := fun c ↦ funext fun i ↦ by
        dsimp only; split_ifs with hi
        · rfl
        · exact congrArg c (Fin.ext (by change r + (i.val - r) = i.val; omega)) }
  rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]; refine sum_eq_zero fun c₂ _ ↦ ?_
  set polyHi : (ZMod p)[X] := X ^ n + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val)
  have hdecomp : ∀ c₁, mkM (splitEquiv (c₁, c₂)) =
      polyHi + ∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ) := fun c₁ ↦ by
    have hsplit : ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) =
        (∑ i : Fin r, C (c₁ i) * X ^ (i : ℕ)) + ∑ j : Fin (n - r), C (c₂ j) * X ^ (r + j.val) := by
      rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hrle)), Fin.sum_univ_add]; congr 1
      · exact sum_congr rfl fun i _ ↦ by simp [splitEquiv, Fin.castAdd, i.isLt]
      · exact sum_congr rfl fun j _ ↦ by simp [splitEquiv, Fin.natAdd, show ¬ r +
          j.val < r by omega]
    rw [show mkM (splitEquiv (c₁, c₂)) =
      X ^ n + ∑ i : Fin n, C (splitEquiv (c₁, c₂) i) * X ^ (i : ℕ) from rfl, hsplit]
    simp only [polyHi]; ring
  have hadd_const : ∃ t : ℂ, ∀ c₁ : Fin r → ZMod p,
      (stdAddChar (b * (-(mkM (splitEquiv (c₁, c₂))).nextCoeff)) : ℂ) = t := by
    rcases hn with hlt | ⟨_, rfl⟩
    · refine ⟨(stdAddChar (b * (-c₂ ⟨n - 1 - r, by omega⟩)) : ℂ), fun c₁ ↦ ?_⟩
      rw [nextCoeff_of_natDegree_pos (by rw [hmkM_deg]; exact hnpos), hmkM_deg, hmkM_coeff_all]
      simp [splitEquiv, show n - 1 < n by omega, show ¬ n - 1 < r by omega]
    · exact ⟨1, fun _ ↦ by simp⟩
  obtain ⟨t, ht⟩ := hadd_const
  have hfac : ∑ c₁, multiMixedWeight ψ S b (mkM (splitEquiv (c₁, c₂))) =
      (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ n)) * t *
        ∑ c₁, ∏ a : S, (ψ a.val) (polyHi.eval a.val + evalLowEquiv S c₁ a) := by
    rw [mul_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [multiMixedWeight_def, hmkM_deg, ht c₁,
      show (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ n * (mkM (splitEquiv (c₁, c₂))).eval a)) =
        (∏ a ∈ S, (ψ a) ((-1 : ZMod p) ^ n)) *
          ∏ a : S, (ψ a.val) (polyHi.eval a.val + evalLowEquiv S c₁ a) by
        rw [← prod_coe_sort S (fun a ↦ (ψ a) _),
          ← prod_coe_sort S (fun a ↦ (ψ a) ((-1 : ZMod p) ^ n)), ← prod_mul_distrib]
        refine prod_congr rfl fun a _ ↦ ?_
        rw [← map_mul]; congr 1; rw [hdecomp c₁, eval_add]; rfl]
    ring
  have hshift : ∑ v : S → ZMod p, (∏ a : S, (ψ a.val) (polyHi.eval a.val + v a)) =
      ∑ v : S → ZMod p, (∏ a : S, (ψ a.val) (v a)) :=
    Equiv.sum_comp (Equiv.addLeft fun a : S ↦ polyHi.eval a.val)
      (fun v ↦ ∏ a : S, (ψ a.val) (v a))
  rw [hfac, Equiv.sum_comp (evalLowEquiv S)
    (fun v : S → ZMod p ↦ ∏ a : S, (ψ a.val) (polyHi.eval a.val + v a)), hshift]
  simp_rw [← Fintype.prod_sum]; obtain ⟨a₀, ha₀⟩ := hS
  rw [prod_eq_zero (mem_univ (⟨a₀, ha₀⟩ : S)) (MulChar.sum_eq_zero_of_ne_one (hψ a₀ ha₀)),
    mul_zero]

/-- Truncated multi-character $L$-polynomial in $\mathbb{C}[X]$ up to degree `degBound`. -/
noncomputable def multiMixedLPoly (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (multiMixedLSeries ψ S b))

theorem multiMixedLPoly_def (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (degBound : ℕ) :
    multiMixedLPoly ψ S b degBound =
      ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (multiMixedLSeries ψ S b)) := by
  rfl

@[simp, grind =]
theorem coeff_multiMixedLPoly (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (degBound k : ℕ) :
    (multiMixedLPoly ψ S b degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (multiMixedLSeries ψ S b) else 0 := by
  simp only [multiMixedLPoly_def, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]

/-- Degree bound `(multiMixedLPoly ψ S b degBound).natDegree ≤ degBound`. -/
theorem natDegree_multiMixedLPoly_le (ψ : ZMod p → MulChar (ZMod p) ℂ)
    (S : Finset (ZMod p)) (b : ZMod p) (degBound : ℕ) :
    (multiMixedLPoly ψ S b degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_multiMixedLPoly]; simp [not_le.mpr hk]

/-- When `S` is nonempty and every `ψ a ≠ 1`, `multiMixedLPoly ψ S b S.card` coerces in
`PowerSeries ℂ` to `multiMixedLSeries ψ S b`. -/
theorem coe_multiMixedLPoly_eq {ψ : ZMod p → MulChar (ZMod p) ℂ}
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hψ : ∀ a ∈ S, ψ a ≠ 1) (b : ZMod p) :
    ((multiMixedLPoly ψ S b S.card : ℂ[X]) : PowerSeries ℂ) = multiMixedLSeries ψ S b := by
  ext n; rw [coeff_coe, coeff_multiMixedLPoly]; split_ifs with hle
  · rfl
  · exact (coeff_multiMixedLSeries_eq_zero hS hψ b (Or.inl (not_le.mp hle))).symm

/-- When `S` is nonempty, every `ψ a ≠ 1`, and `b = 0`, `multiMixedLPoly ψ S 0 (S.card - 1)`
coerces in `PowerSeries ℂ` to `multiMixedLSeries ψ S 0`. -/
theorem coe_multiMixedLPoly_zero_eq {ψ : ZMod p → MulChar (ZMod p) ℂ}
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hψ : ∀ a ∈ S, ψ a ≠ 1) :
    ((multiMixedLPoly ψ S 0 (S.card - 1) : ℂ[X]) : PowerSeries ℂ) = multiMixedLSeries ψ S 0 := by
  ext n; rw [coeff_coe, coeff_multiMixedLPoly]; split_ifs with hle
  · rfl
  · have hge : S.card ≤ n := by have := hS.card_pos; omega
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact (coeff_multiMixedLSeries_eq_zero hS hψ 0 (Or.inr ⟨rfl, rfl⟩)).symm
    · exact (coeff_multiMixedLSeries_eq_zero hS hψ 0 (Or.inl hlt)).symm

end MultiMixedLSeries

/-! ### 4. Branch character systems, local fibre splitting, and finite-place trace decomposition -/

section BranchSystem

variable {p : ℕ}

/-- The `j`-th Kummer branch character `(η ^ j) ^ e a` at shift `a`. -/
noncomputable def branchChar (η : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) (j : ℕ)
    (a : ZMod p) : MulChar (ZMod p) ℂ :=
  (η ^ j) ^ e a

theorem branchChar_def (η : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) (j : ℕ) :
    branchChar η e j = fun a ↦ (η ^ j) ^ e a := by
  rfl

theorem branchChar_eq (η : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) (j : ℕ) (a : ZMod p) :
    branchChar η e j a = (η ^ j) ^ e a := by
  rfl

/-- At branch index `j = 1`, `branchChar η e 1` recovers `fun a ↦ η ^ e a`. -/
@[simp, grind =]
theorem branchChar_one (η : MulChar (ZMod p) ℂ) (e : ZMod p → ℕ) :
    branchChar η e 1 = fun a ↦ η ^ e a := by
  ext a x; simp [branchChar_def]

/-- Active shift locus `{a ∈ A | branchChar η e j a ≠ 1}` for the `j`-th Kummer branch. -/
noncomputable def branchSet (η : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (j : ℕ) : Finset (ZMod p) :=
  let _ := Classical.propDecidable
  A.filter (fun a ↦ branchChar η e j a ≠ 1)

theorem branchSet_def (η : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (j : ℕ) :
    branchSet η A e j =
      let _ := Classical.propDecidable
      A.filter (fun a ↦ branchChar η e j a ≠ 1) := by
  rfl

@[simp, grind =]
theorem mem_branchSet {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)} {e : ZMod p → ℕ}
    {j : ℕ} {a : ZMod p} :
    a ∈ branchSet η A e j ↔ a ∈ A ∧ branchChar η e j a ≠ 1 := by
  classical simp [branchSet_def]

/-- `ZMod.branchSet η A e j` is a subset of `A`. -/
theorem branchSet_subset (η : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    (j : ℕ) : branchSet η A e j ⊆ A :=
  fun _ ha ↦ (mem_branchSet.mp ha).1

/-- Cardinality bound `(branchSet η A e j).card ≤ A.card`. -/
theorem card_branchSet_le (η : MulChar (ZMod p) ℂ) (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    (j : ℕ) : (branchSet η A e j).card ≤ A.card :=
  card_le_card (branchSet_subset η A e j)

/-- When `1 ≤ e a < orderOf η` for all `a ∈ A`, the `j = 1` active branch set equals `A`. -/
theorem branchSet_one_eq {A : Finset (ZMod p)} {e : ZMod p → ℕ} {η : MulChar (ZMod p) ℂ}
    (he_lt : ∀ a ∈ A, 1 ≤ e a ∧ e a < orderOf η) : branchSet η A e 1 = A := by
  ext a; simp only [mem_branchSet, branchChar_eq, pow_one, and_iff_left_iff_imp]
  intro ha h1
  obtain ⟨h1e, hlt⟩ := he_lt a ha
  have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1); omega

end BranchSystem

section MultiKummerTraceSum

variable {p : ℕ} [Fact p.Prime]

/-- Under the reduced coprimality condition `gcd(orderOf η, finsetNatGcd A e) = 1`, every branch
index `1 ≤ j < orderOf η` has a nonempty active shift set `branchSet η A e j` on which every
`branchChar η e j a` is nontrivial. -/
theorem reduced_branch_nonempty_and_nontrivial {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {η : MulChar (ZMod p) ℂ}
    (hgcd : Nat.gcd (orderOf η) (finsetNatGcd A e) = 1) {j : ℕ}
    (hj : j ∈ Ico 1 (orderOf η)) :
    (branchSet η A e j).Nonempty ∧ ∀ a ∈ branchSet η A e j, branchChar η e j a ≠ 1 := by
  refine ⟨?_, fun a ha ↦ (mem_branchSet.mp ha).2⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hall1 : ∀ a ∈ A, branchChar η e j a = 1 := fun a ha ↦ by
    by_contra hne; have : a ∈ branchSet η A e j := mem_branchSet.mpr ⟨ha, hne⟩
    rw [hemp] at this; simp at this
  set d := orderOf η; have hd_pos := orderOf_mulChar_pos η
  obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
  set g := Nat.gcd d j; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _; have hgj : g ∣ j := Nat.gcd_dvd_right _ _
  set d₁ := d / g; set j₁ := j / g
  have hd₁_mul : g * d₁ = d := Nat.mul_div_cancel' hgd
  have hj₁_mul : g * j₁ = j := Nat.mul_div_cancel' hgj
  have hcop : Nat.Coprime d₁ j₁ :=
    Nat.eq_of_mul_eq_mul_left hg_pos (by rw [← Nat.gcd_mul_left, hd₁_mul, hj₁_mul, mul_one])
  have hd₁_dvd : d₁ ∣ finsetNatGcd A e := by
    rw [dvd_finsetNatGcd_iff]; intro a ha
    have hdvd : d ∣ j * e a :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul, ← branchChar_eq]; exact hall1 a ha)
    have hdvd' : g * d₁ ∣ g * (j₁ * e a) := by
      rw [hd₁_mul, ← mul_assoc, hj₁_mul]; exact hdvd
    exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd')
  have hd₁_one : d₁ = 1 := Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (Nat.div_dvd_of_dvd hgd) hd₁_dvd)
  have hdj : d ≤ j := by
    rw [show d = g by rw [← hd₁_mul, hd₁_one, mul_one]]; exact Nat.le_of_dvd (by omega) hgj
  omega

private lemma algebraMap_mem_integers_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (r : (ZMod p)[X]) :
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r ∈ (Place.adicOfIrreducible hq).integers := by
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_adicOfIrreducible_algebraMap hq]
  exact Nat.cast_nonneg _

private lemma placeTraceEval_adicOfIrreducible {q : (ZMod p)[X]} (hq : Irreducible q)
    (hqm : q.Monic) (c : ZMod p) :
    placeTraceEval (Place.adicOfIrreducible hq) (RatFunc.C c * RatFunc.X) = c * (-q.nextCoeff) := by
  have hX : (RatFunc.C c * RatFunc.X : RatFunc (ZMod p)) =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (C c * X) := by rw [map_mul]; rfl
  have hmem : (RatFunc.C c * RatFunc.X : RatFunc (ZMod p)) ∈
      (Place.adicOfIrreducible hq).integers := hX ▸ algebraMap_mem_integers_adicOfIrreducible hq _
  rw [placeTraceEval_of_mem_integers hmem]; revert hmem; rw [Place.adicOfIrreducible_def hq]
  intro hmem
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨RatFunc.C c * RatFunc.X, hmem⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (C c * X) by
      rw [Place.algebraMap_residueField]; congr 1; apply Subtype.ext
      exact hX.trans (IsScalarTower.algebraMap_apply (ZMod p)[X] P.integers _ (C c * X)),
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.trace_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.trace_eq_of_algEquiv]
  change Algebra.trace (ZMod p) (AdjoinRoot q) (AdjoinRoot.mk q (C c * X)) = c * (-q.nextCoeff)
  rw [show AdjoinRoot.mk q (C c * X) = c • AdjoinRoot.root q by
      rw [map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def]; rfl,
    map_smul, smul_eq_mul]; congr 1
  have _ : Fact (Irreducible q) := ⟨hq⟩
  have hpb := (AdjoinRoot.powerBasis hq.ne_zero).trace_gen_eq_nextCoeff_minpoly
  change Algebra.trace (ZMod p) (AdjoinRoot q) (AdjoinRoot.root q) =
    -(minpoly (ZMod p) (AdjoinRoot.root q)).nextCoeff at hpb
  rw [hpb, (minpoly.eq_of_irreducible_of_monic hq
    (by rw [aeval_def]; exact AdjoinRoot.eval₂_root q) hqm).symm]

private lemma norm_residue_multiKummerElem_adicOfIrreducible {q : (ZMod p)[X]}
    (hq : Irreducible q) (hqm : q.Monic) (A : Finset (ZMod p)) (e : ZMod p → ℕ)
    (hf : multiKummerElem A e ∈ (Place.adicOfIrreducible hq).integers) :
    Algebra.norm (ZMod p)
        (IsLocalRing.residue (Place.adicOfIrreducible hq).integers ⟨multiKummerElem A e, hf⟩) =
      ∏ a ∈ A, ((-1 : ZMod p) ^ q.natDegree * q.eval a) ^ e a := by
  revert hf; rw [multiKummerElem_def, Place.adicOfIrreducible_def hq]; intro hf
  set P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq)
  rw [show IsLocalRing.residue P.integers ⟨_, hf⟩ =
      algebraMap (ZMod p)[X] P.ResidueField (multiKummerPoly A e) by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm (ZMod p) (AdjoinRoot.mk q (multiKummerPoly A e)) = _
  rw [multiKummerPoly_def, map_prod, map_prod]; have _ : Fact (Irreducible q) := ⟨hq⟩
  have hfr : Module.finrank (ZMod p) (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim hq.ne_zero]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [map_pow, map_pow, show AdjoinRoot.mk q (X - C a) =
      algebraMap (ZMod p) (AdjoinRoot q) (-1) * (AdjoinRoot.of q a - AdjoinRoot.root q) by
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring,
    map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm a]

private lemma placeTraceEval_algebraMap_restrict {F K : Type*} [Field F] [Field K]
    [Algebra (ZMod p) F] [Algebra (ZMod p) K] [Algebra F K] [IsScalarTower (ZMod p) F K]
    [Algebra.IsIntegral F K] (Q : Place (ZMod p) K)
    [FiniteDimensional (ZMod p) (Q.restrict (ZMod p) F).ResidueField]
    [FiniteDimensional (Q.restrict (ZMod p) F).ResidueField Q.ResidueField]
    {x : F} (hx : x ∈ (Q.restrict (ZMod p) F).integers) :
    placeTraceEval Q (algebraMap F K x) =
      (Place.relativeDegree (ZMod p) F Q : ZMod p) * placeTraceEval (Q.restrict (ZMod p) F) x := by
  set P := Q.restrict (ZMod p) F
  have hx' := (Place.mem_integers_restrict_iff (ZMod p) F Q x).mp hx
  rw [placeTraceEval_of_mem_integers hx', placeTraceEval_of_mem_integers hx]
  have _ : IsScalarTower (ZMod p) P.ResidueField Q.ResidueField := .of_algebraMap_eq fun c ↦ by
    simpa using (Place.algebraMap_residueField_algebraMap (k := ZMod p) (k' := ZMod p)
      (F := F) (F' := K) Q c).symm
  have hres : IsLocalRing.residue Q.integers ⟨algebraMap F K x, hx'⟩ =
      algebraMap P.ResidueField Q.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
    rw [show (⟨algebraMap F K x, hx'⟩ : Q.integers) = algebraMap P.integers Q.integers ⟨x, hx⟩ from
      rfl, ← IsLocalRing.ResidueField.algebraMap_residue]
  rw [hres, ← Algebra.trace_trace (R := ZMod p) (S := P.ResidueField) (T := Q.ResidueField),
    Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul, ← Place.relativeDegree_def]

/-- Predicate characterizing a Kummer function field extension `K / RatFunc (ZMod p)` of degree
`orderOf η` generated by a root `y` of `X ^ orderOf η - C (multiKummerElem A e)`. -/
structure IsMultiKummerCover (η : MulChar (ZMod p) ℂ) (A : Finset (ZMod p))
    (e : ZMod p → ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    (y : K) : Prop where
  /-- `y` generates `K` over `RatFunc (ZMod p)`. -/
  gen : (RatFunc (ZMod p))⟮y⟯ = ⊤
  /-- `y ^ orderOf η` equals the image of `multiKummerElem A e` in `K`. -/
  pow_eq : y ^ orderOf η = algebraMap (RatFunc (ZMod p)) K (multiKummerElem A e)
  /-- The minimal polynomial of `y` over `RatFunc (ZMod p)` is
  `X ^ orderOf η - C (multiKummerElem A e)`. -/
  minpoly_eq : minpoly (RatFunc (ZMod p)) y = X ^ orderOf η - C (multiKummerElem A e)
  /-- `[K : RatFunc (ZMod p)] = orderOf η`. -/
  finrank_eq : Module.finrank (RatFunc (ZMod p)) K = orderOf η

private lemma eq_of_le_of_le_of_mul_eq {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d)
    (hc : 0 < c) (hd : 0 < d) (hmul : a * b = c * d) : a = c ∧ b = d := by
  have hb_pos : 0 < b := by
    by_contra h0
    have hcd : 0 < c * d := mul_pos hc hd
    rw [show b = 0 by omega, mul_zero] at hmul; omega
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · by_contra hlt; push Not at hlt
    have h1 : a * b < c * b := Nat.mul_lt_mul_of_pos_right hlt hb_pos
    have h2 : c * b ≤ c * d := Nat.mul_le_mul_left c hb
    omega
  · by_contra hlt; push Not at hlt
    have h1 : a * b ≤ c * b := Nat.mul_le_mul_right b ha
    have h2 : c * b < c * d := Nat.mul_lt_mul_of_pos_left hlt hc
    omega

private lemma unramified_fibre_sum_eq {F L : Type*} [Field F] [Field L]
    [Algebra (ZMod p) F] [Algebra (ZMod p) L] [Algebra F L] [IsScalarTower (ZMod p) F L]
    [FiniteDimensional F L] (hF : IsFunctionField (ZMod p) F) (P : Place (ZMod p) F)
    {z : L} (hz_gen : F⟮z⟯ = ⊤) (χ : MulChar (ZMod p) ℂ)
    {v : F} (hv_mem : v ∈ P.integers) (hv_ne : v ≠ 0) (hPord : P.ord v = 0)
    (hmin : minpoly F z = X ^ orderOf χ - C v) {k : ℕ} (hk : 0 < k) :
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := L) P).toFinset,
        if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      1 + ∑ j ∈ Ico 1 (orderOf χ),
        (((χ ^ j) (Algebra.norm (ZMod p) (IsLocalRing.residue P.integers ⟨v, hv_mem⟩))) : ℂ) ^ k ∧
      ∀ Q : Place (ZMod p) L, Q.restrict (ZMod p) F = P → Place.ramificationIdx F Q = 1 := by
  classical
  set d := orderOf χ; have hd_pos := orderOf_mulChar_pos χ
  set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨v, hv_mem⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos hv_ne).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord v at hpos; omega
  set φ : P.integers[X] := X ^ d - C ⟨v, hv_mem⟩
  have hφ_min : φ.map (algebraMap P.integers F) = minpoly F z := by
    rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
  have _ := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
  have hdL : (d : P.ResidueField) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
    exact (_root_.map_ne_zero _).mpr (orderOf_mulChar_cast_ne_zero χ)
  have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
  have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
  set Sfac := (UniqueFactorizationMonoid.normalizedFactors
    (X ^ d - C c₀ : P.ResidueField[X])).toFinset
  have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
      φ.map (IsLocalRing.residue P.integers) := by
    rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
      show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
        prod_coe_sort Sfac (fun γ ↦ γ),
      prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
        ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
          hsep.squarefree),
      Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
      hmonP.normalize_eq_self]
  have hmon_i : ∀ i : Sfac, (i.val : P.ResidueField[X]).Monic := fun i ↦
    ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).2.1
  have hirr_i : ∀ i : Sfac, Irreducible (i.val : P.ResidueField[X]) := fun i ↦
    ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
        (Multiset.mem_toFinset.mp i.property)).1
  obtain ⟨eF, heF⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
    (k' := ZMod p) hF P hz_gen hφ_min (ι := Sfac) (γ := Subtype.val)
    hmon_i hirr_i Subtype.val_injective hprod_fac
  refine ⟨?_, fun Q hQ ↦ Place.ramificationIdx_eq_one_of_prod_eq_map_residue (k := ZMod p)
    (k' := ZMod p) hF P hz_gen hφ_min (ι := Sfac) (γ := Subtype.val)
    hmon_i hirr_i Subtype.val_injective hprod_fac hQ⟩
  have hsum_fib :
      (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := L) P).toFinset,
        if Place.relativeDegree (ZMod p) F Q ∣ k then
          (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
    (Finset.sum_bij (fun γ hγ ↦ (eF ⟨γ, hγ⟩).val)
      (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (eF ⟨γ, hγ⟩).property)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (eF.injective (Subtype.ext h)))
      (fun Q hQ ↦ ⟨(eF.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
        (eF.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
      fun γ hγ ↦ by rw [heF ⟨γ, hγ⟩]).symm
  rw [hsum_fib]
  exact ExponentialSum.sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk

private lemma multiKummer_fibre_sum_ramified {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {y : K} (hcov : IsMultiKummerCover η A e K y)
    (c : ZMod p) {a : ZMod p} (haA : a ∈ A) {k : ℕ} (hk_pos : 0 < k) :
    ((X - C a : (ZMod p)[X]).natDegree : ℂ) * (trivWeight c (X - C a)) ^ k *
      (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) (RatFunc (ZMod p)) (k' := ZMod p)
          (F' := K) (Place.adicOfIrreducible (irreducible_X_sub_C a))).toFinset,
        if Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) Q ∣ k then
          (Place.relativeDegree (ZMod p) (RatFunc (ZMod p)) Q : ℂ) else 0) =
    ((X - C a : (ZMod p)[X]).natDegree : ℂ) * (trivWeight c (X - C a)) ^ k +
      ∑ j ∈ Ico 1 (orderOf η),
        ((X - C a : (ZMod p)[X]).natDegree : ℂ) *
          (multiMixedWeight (branchChar η e j) (branchSet η A e j) c (X - C a)) ^ k := by
  classical
  set F := RatFunc (ZMod p)
  set P := Place.adicOfIrreducible (irreducible_X_sub_C a)
  set fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
  set d := orderOf η; have hd_pos := orderOf_mulChar_pos η
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  set g_a := Nat.gcd d (e a)
  have hg_pos : 0 < g_a := Nat.gcd_pos_of_pos_left _ hd_pos
  have hg_d : g_a ∣ d := Nat.gcd_dvd_left _ _; have hg_ea : g_a ∣ e a := Nat.gcd_dvd_right _ _
  set d' := d / g_a; set e' := e a / g_a
  have hd'_pos : 0 < d' :=
    Nat.div_pos (Nat.le_of_dvd hd_pos hg_d) (Nat.pos_of_dvd_of_pos hg_d hd_pos)
  have hd'_mul : g_a * d' = d := Nat.mul_div_cancel' hg_d
  have he'_mul : g_a * e' = e a := Nat.mul_div_cancel' hg_ea
  have hcop : Int.gcd d' (e' : ℤ) = 1 := by
    have hnat : Nat.gcd d' e' = 1 :=
      Nat.eq_of_mul_eq_mul_left hg_pos (by rw [← Nat.gcd_mul_left, hd'_mul, he'_mul, mul_one])
    simpa [Int.gcd] using hnat
  set t_a : F := algebraMap (ZMod p)[X] F (X - C a)
  set v_a : F := multiKummerElem (A.erase a) e
  have ht_ne : t_a ≠ 0 := RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
  have hv_ne : v_a ≠ 0 := multiKummerElem_ne_zero _ _
  have hu_eq : multiKummerElem A e = t_a ^ e a * v_a := by
    rw [multiKummerElem_def, multiKummerPoly_def, ← mul_prod_erase A _ haA, map_mul, map_pow]
    rfl
  set t_K : K := algebraMap F K t_a
  have htK_ne : t_K ≠ 0 := (_root_.map_ne_zero _).mpr ht_ne
  set z_a : K := y ^ d' * (t_K ^ e')⁻¹
  have hz_pow : z_a ^ g_a = algebraMap F K v_a := by
    have hy_d : y ^ d = t_K ^ e a * algebraMap F K v_a := by
      rw [hcov.pow_eq, hu_eq, map_mul, map_pow]
    calc z_a ^ g_a = (y ^ d') ^ g_a * ((t_K ^ e') ^ g_a)⁻¹ := by rw [mul_pow, inv_pow]
      _ = y ^ d * (t_K ^ e a)⁻¹ := by
          rw [← pow_mul, ← pow_mul, mul_comm d' g_a, mul_comm e' g_a, hd'_mul, he'_mul]
      _ = algebraMap F K v_a := by
          rw [hy_d, mul_comm (t_K ^ e a), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ htK_ne),
            mul_one]
  let M : IntermediateField F K := F⟮z_a⟯
  set z_M : M := ⟨z_a, IntermediateField.mem_adjoin_simple_self F z_a⟩
  have hM_gen : F⟮z_M⟯ = ⊤ := top_unique fun w _ ↦ by
    let ι : M →ₐ[F] K := IsScalarTower.toAlgHom F M K
    have hle : M ≤ (F⟮z_M⟯).map ι := IntermediateField.adjoin_le_iff.mpr fun x hx ↦ by
      simp only [Set.mem_singleton_iff] at hx; subst hx
      exact ⟨z_M, IntermediateField.mem_adjoin_simple_self F z_M, rfl⟩
    obtain ⟨u, huM, huw⟩ := hle w.property
    exact (ι.injective huw) ▸ huM
  have hzM_pow : z_M ^ g_a = algebraMap F M v_a :=
    Subtype.ext (hz_pow.trans (IsScalarTower.algebraMap_apply F M K v_a).symm)
  have hzM_int : IsIntegral F z_M := ⟨X ^ g_a - C v_a, monic_X_pow_sub_C v_a hg_pos.ne', by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hzM_pow, sub_self]⟩
  have hM_fin_le : Module.finrank F M ≤ g_a := by
    have htop : Module.finrank F M = Module.finrank F F⟮z_M⟯ := by
      rw [hM_gen]
      exact (IntermediateField.topEquiv (F := F) (E := M)).toLinearEquiv.finrank_eq.symm
    calc Module.finrank F M = (minpoly F z_M).natDegree :=
          htop.trans (IntermediateField.adjoin.finrank hzM_int)
      _ ≤ (X ^ g_a - C v_a : F[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd F z_M (by
            rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, hzM_pow, sub_self]))
            (monic_X_pow_sub_C v_a hg_pos.ne').ne_zero
      _ = g_a := natDegree_X_pow_sub_C v_a
  set w_M : M := algebraMap F M t_a ^ e' * z_M
  have hy_d'_eq : y ^ d' = algebraMap M K w_M := by
    have hwK : algebraMap M K w_M = t_K ^ e' * z_a := by
      simp only [w_M, map_mul, map_pow, ← IsScalarTower.algebraMap_apply F M K, t_K]; rfl
    rw [hwK]; dsimp [z_a]; rw [mul_comm (t_K ^ e'), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ htK_ne), mul_one]
  have hle_K : F⟮y⟯ ≤ (M⟮y⟯).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self M y))
  have hK_gen_M : M⟮y⟯ = ⊤ := top_unique fun u _ ↦ hle_K (by rw [hcov.gen]; trivial)
  have hK_fin_le : Module.finrank M K ≤ d' := by
    have hint : IsIntegral M y := ⟨X ^ d' - C w_M, monic_X_pow_sub_C w_M hd'_pos.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hy_d'_eq, sub_self]⟩
    have htop : Module.finrank M K = Module.finrank M M⟮y⟯ := by
      rw [hK_gen_M]
      exact (IntermediateField.topEquiv (F := M) (E := K)).toLinearEquiv.finrank_eq.symm
    calc Module.finrank M K = (minpoly M y).natDegree :=
          htop.trans (IntermediateField.adjoin.finrank hint)
      _ ≤ (X ^ d' - C w_M : M[X]).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd M y (by
            rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, hy_d'_eq, sub_self]))
            (monic_X_pow_sub_C w_M hd'_pos.ne').ne_zero
      _ = d' := natDegree_X_pow_sub_C w_M
  obtain ⟨hM_fin, hK_fin⟩ := eq_of_le_of_le_of_mul_eq hM_fin_le hK_fin_le hg_pos hd'_pos
    ((Module.finrank_mul_finrank F M K).trans (hcov.finrank_eq.trans hd'_mul.symm))
  have hmin_zM : minpoly F z_M = X ^ g_a - C v_a := by
    have htop : Module.finrank F M = Module.finrank F F⟮z_M⟯ := by
      rw [hM_gen]
      exact (IntermediateField.topEquiv (F := F) (E := M)).toLinearEquiv.finrank_eq.symm
    have hdeg : (minpoly F z_M).natDegree = (X ^ g_a - C v_a : F[X]).natDegree := by
      rw [← IntermediateField.adjoin.finrank hzM_int, ← htop, hM_fin, natDegree_X_pow_sub_C v_a]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzM_int)
      (monic_X_pow_sub_C v_a hg_pos.ne') (minpoly.dvd F z_M (by
        rw [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hzM_pow, sub_self])) hdeg.ge).symm
  have hv_mem : v_a ∈ P.integers :=
    algebraMap_mem_integers_adicOfIrreducible (irreducible_X_sub_C a)
      (multiKummerPoly (A.erase a) e)
  have hPv_ord : P.ord v_a = 0 := by
    rw [show v_a = multiKummerElem (A.erase a) e from rfl,
      ord_adicOfIrreducible_multiKummerElem (A.erase a) e (irreducible_X_sub_C a)]
    exact sum_eq_zero fun b hb ↦ by simp [not_associated_X_sub_C_of_ne (mem_erase.mp hb).1.symm]
  have hηd'_ord : orderOf (η ^ d') = g_a := by
    rw [orderOf_pow]; change d / Nat.gcd d d' = g_a
    have hgd : Nat.gcd d d' = d' := Nat.gcd_eq_right ⟨g_a, by rw [← hd'_mul, mul_comm]⟩
    rw [hgd, ← hd'_mul, Nat.mul_div_cancel _ hd'_pos]
  obtain ⟨hsum_M, he_unram⟩ := unramified_fibre_sum_eq hF P hM_gen (η ^ d') hv_mem hv_ne hPv_ord
    (hηd'_ord.symm ▸ hmin_zM) hk_pos
  have hM : IsFunctionField (ZMod p) M := hF.finite_extension
  have hQ'_tr : ∀ Q' : Place (ZMod p) M, Q'.restrict (ZMod p) F = P →
      ∃ Q₀ : Place (ZMod p) K, Q₀.restrict (ZMod p) M = Q' ∧
        Place.IsTotallyRamified M Q₀ := fun Q' hQ' ↦ by
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p)
      (F' := K) hM hK Q'
    have hQ₀' : Q₀.restrict (ZMod p) M = Q' := hQ₀
    have hord_wM : Q'.ord w_M = (e' : ℤ) := by
      have hz_ord : Q'.ord z_M = 0 := by
        have h1 : (g_a : ℤ) * Q'.ord z_M = 0 := by
          rw [← Q'.ord_pow, hzM_pow, Place.ord_algebraMap_restrict (ZMod p) F Q' v_a,
            hQ', hPv_ord, mul_zero]
        exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hg_pos.ne')
      have ht_ord : Q'.ord (algebraMap F M t_a) = 1 := by
        rw [Place.ord_algebraMap_restrict (ZMod p) F Q' t_a, he_unram Q' hQ', hQ',
          show t_a = RatFunc.X - RatFunc.C a by simp [t_a]; rfl,
          Place.ord_adicOfIrreducible_X_sub_C_self a]; simp
      rw [show w_M = algebraMap F M t_a ^ e' * z_M from rfl,
        Q'.ord_mul (pow_ne_zero _ ((_root_.map_ne_zero _).mpr ht_ne))
          (fun h0 ↦ hv_ne ((_root_.map_eq_zero _).mp (by rw [← hzM_pow, h0, zero_pow hg_pos.ne']))),
        Q'.ord_pow, ht_ord, hz_ord]; ring
    refine ⟨Q₀, hQ₀', Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (P' := Q₀)
      (ZMod p) M hK_fin hy_d'_eq hd'_pos.ne' (by rw [hQ₀', hord_wM]; exact hcop)⟩
  set fib_M := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := M) P).toFinset
  have hfib_bij : (∑ Q ∈ fib, if Place.relativeDegree (ZMod p) F Q ∣ k then
      (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      ∑ Q' ∈ fib_M, if Place.relativeDegree (ZMod p) F Q' ∣ k then
        (Place.relativeDegree (ZMod p) F Q' : ℂ) else 0 := by
    refine Finset.sum_bij (fun Q _ ↦ Q.restrict (ZMod p) M) ?_ ?_ ?_ ?_
    · intro Q hQ
      have hQF : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
      refine (Set.Finite.mem_toFinset _).mpr ?_
      rw [Set.mem_ofPred_eq]
      rwa [Place.restrict_restrict (k₀ := ZMod p) (F₀ := F) (k₁ := ZMod p) (F₁ := M) Q]
    · intro Q₁ hQ₁ Q₂ _ heq
      have hQ₁F : Q₁.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ₁
      have hQM : (Q₁.restrict (ZMod p) M).restrict (ZMod p) F = P := by
        rwa [Place.restrict_restrict (k₀ := ZMod p) (F₀ := F) (k₁ := ZMod p) (F₁ := M) Q₁]
      obtain ⟨Q₀, hQ₀, htr⟩ := hQ'_tr (Q₁.restrict (ZMod p) M) hQM
      have h1 : Q₁ = Q₀ := Place.eq_of_isTotallyRamified (ZMod p) M htr hQ₀.symm
      have h2 : Q₂ = Q₀ := Place.eq_of_isTotallyRamified (ZMod p) M htr (hQ₀.trans heq).symm
      exact h1.trans h2.symm
    · intro Q' hQ'
      have hQ'F : Q'.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ'
      obtain ⟨Q₀, hQ₀, _⟩ := hQ'_tr Q' hQ'F
      refine ⟨Q₀, (Set.Finite.mem_toFinset _).mpr ?_, hQ₀⟩
      rw [Set.mem_ofPred_eq,
        ← Place.restrict_restrict (k₀ := ZMod p) (F₀ := F) (k₁ := ZMod p) (F₁ := M) Q₀, hQ₀]
      exact hQ'F
    · intro Q hQ
      have hQF : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
      have hQM : (Q.restrict (ZMod p) M).restrict (ZMod p) F = P := by
        rwa [Place.restrict_restrict (k₀ := ZMod p) (F₀ := F) (k₁ := ZMod p) (F₁ := M) Q]
      obtain ⟨Q₀, hQ₀, htr⟩ := hQ'_tr (Q.restrict (ZMod p) M) hQM
      have hQQ₀ : Q = Q₀ := Place.eq_of_isTotallyRamified (ZMod p) M htr hQ₀.symm
      have hrel1 : Place.relativeDegree (ZMod p) M Q = 1 :=
        hQQ₀ ▸ Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) M htr
      rw [Place.relativeDegree_restrict_mul (k₀ := ZMod p) (F₀ := F)
        (k₁ := ZMod p) (F₁ := M) Q, hrel1, one_mul]
  have hnorm_ca : Algebra.norm (ZMod p) (IsLocalRing.residue P.integers ⟨v_a, hv_mem⟩) =
      ∏ b ∈ A.erase a, (a - b) ^ e b := by
    rw [norm_residue_multiKummerElem_adicOfIrreducible (irreducible_X_sub_C a) (monic_X_sub_C a)
      (A.erase a) e hv_mem]
    refine prod_congr rfl fun b _ ↦ ?_; congr 1
    simp only [natDegree_X_sub_C, pow_one, eval_sub, eval_X, eval_C]; ring
  rw [hfib_bij, hsum_M, hηd'_ord, mul_add, mul_one, mul_sum]; congr 1
  have hnot_mem_iff : ∀ j : ℕ, a ∉ branchSet η A e j ↔ d' ∣ j := fun j ↦ by
    simp only [mem_branchSet, haA, true_and, not_not, branchChar_eq, ← pow_mul,
      ← orderOf_dvd_iff_pow_eq_one]
    change d ∣ j * e a ↔ d' ∣ j
    rw [← hd'_mul, ← he'_mul, show j * (g_a * e') = g_a * (j * e') by ring,
      mul_dvd_mul_iff_left hg_pos.ne']
    exact ⟨fun h ↦ Nat.Coprime.dvd_of_dvd_mul_right (by simpa [Int.gcd] using hcop) h,
      fun h ↦ dvd_mul_of_dvd_left h e'⟩
  rw [← sum_filter_add_sum_filter_not (Ico 1 d) (fun j ↦ a ∉ branchSet η A e j)]
  have hzero_part : (∑ j ∈ (Ico 1 d).filter (fun j ↦ ¬ a ∉ branchSet η A e j),
      ((X - C a : (ZMod p)[X]).natDegree : ℂ) *
        (multiMixedWeight (branchChar η e j) (branchSet η A e j) c (X - C a)) ^ k) = 0 :=
    sum_eq_zero fun j hj ↦ by
      have haAj : a ∈ branchSet η A e j := by simpa using (mem_filter.mp hj).2
      rw [show multiMixedWeight (branchChar η e j) (branchSet η A e j) c (X - C a) = 0 by
        rw [multiMixedWeight_def, prod_eq_zero haAj
          (by simp [sub_self, MulChar.map_zero]), zero_mul], zero_pow hk_pos.ne', mul_zero]
  rw [hzero_part, add_zero]
  refine Finset.sum_bij (fun t _ ↦ d' * t)
    (fun t ht ↦ by
      obtain ⟨ht1, htg⟩ := mem_Ico.mp ht
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hd'_pos ht1, by
        rw [← hd'_mul, mul_comm g_a d']; exact Nat.mul_lt_mul_of_pos_left htg hd'_pos⟩,
        (hnot_mem_iff (d' * t)).mpr (dvd_mul_right d' t)⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd'_pos h)
    (fun j hj ↦ by
      obtain ⟨hjI, hnot⟩ := mem_filter.mp hj; obtain ⟨hj1, hjd⟩ := mem_Ico.mp hjI
      obtain ⟨t, rfl⟩ := (hnot_mem_iff j).mp hnot
      refine ⟨t, mem_Ico.mpr ⟨by by_contra h0; simp [show t = 0 by omega] at hj1, ?_⟩, rfl⟩
      rw [← hd'_mul, mul_comm g_a d'] at hjd; exact Nat.lt_of_mul_lt_mul_left hjd)
    fun t _ ↦ ?_
  have hAj_sub : branchSet η A e (d' * t) ⊆ A.erase a := fun b hb ↦ by
    obtain ⟨hbA, hb1⟩ := mem_branchSet.mp hb
    exact mem_erase.mpr ⟨fun hba ↦ hb1 (by
      have h0 : a ∉ branchSet η A e (d' * t) := (hnot_mem_iff (d' * t)).mpr (dvd_mul_right d' t)
      rw [mem_branchSet] at h0; push Not at h0; exact hba ▸ h0 haA), hbA⟩
  have hwt_eq : multiMixedWeight (branchChar η e (d' * t)) (branchSet η A e (d' * t)) c (X - C a) =
      (((η ^ d') ^ t) (Algebra.norm (ZMod p) (IsLocalRing.residue P.integers ⟨v_a, hv_mem⟩))) *
        trivWeight c (X - C a) := by
    rw [multiMixedWeight_def, trivWeight_def, hnorm_ca, map_prod]; congr 1
    rw [prod_subset hAj_sub (fun b hb hbnot ↦ by
      have hb1 : branchChar η e (d' * t) b = 1 := by
        rw [mem_branchSet] at hbnot; push Not at hbnot; exact hbnot (mem_erase.mp hb).2
      have hval : (-1 : ZMod p) ^ (X - C a : (ZMod p)[X]).natDegree * (X - C a).eval b = a - b := by
        simp only [natDegree_X_sub_C, pow_one, eval_sub, eval_X, eval_C]; ring
      rw [hb1, hval,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm))])]
    refine prod_congr rfl fun b hb ↦ ?_
    have hu : IsUnit (a - b) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)
    rw [← hu.unit_spec, map_pow, ← MulChar.pow_apply_coe, ← pow_mul]
    simp only [branchChar_eq, natDegree_X_sub_C, pow_one, eval_sub, eval_X, eval_C]
    rw [show (-1 : ZMod p) * (b - a) = (hu.unit : ZMod p) by rw [hu.unit_spec]; ring,
      ← pow_mul, ← pow_mul, mul_assoc d' t (e b), mul_comm t (e b), ← mul_assoc d' (e b) t]
  rw [hwt_eq, mul_pow]; ring

private lemma multiKummer_fibre_sum {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {y : K} (hcov : IsMultiKummerCover η A e K y)
    (c : ZMod p) {n : ℕ} (hn : 0 < n) {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q) :
    (∑ Q ∈ (Place.finite_setOf_restrict_eq (ZMod p) (RatFunc (ZMod p)) (k' := ZMod p) (F' := K)
        (Place.adicOfIrreducible hqi)).toFinset,
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap (RatFunc (ZMod p)) K (RatFunc.C c * RatFunc.X))) : ℂ)
      else 0) =
    (if q.natDegree ∣ n then (q.natDegree : ℂ) * (trivWeight c q) ^ (n / q.natDegree) else 0) +
      ∑ j ∈ Ico 1 (orderOf η),
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) *
            (multiMixedWeight (branchChar η e j) (branchSet η A e j) c q) ^ (n / q.natDegree)
        else 0 := by
  classical
  set F := RatFunc (ZMod p); set d := orderOf η
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  set P := Place.adicOfIrreducible hqi; have hP_deg := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  have hx_mem : (RatFunc.C c * RatFunc.X : F) ∈ P.integers := by
    rw [show (RatFunc.C c * RatFunc.X : F) = algebraMap (ZMod p)[X] F (C c * X) by
      rw [map_mul]; rfl]
    exact algebraMap_mem_integers_adicOfIrreducible hqi (C c * X)
  have hP_tr := placeTraceEval_adicOfIrreducible hqi hqm c
  set fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
  by_cases hqn : q.natDegree ∣ n
  · simp only [hqn, ↓reduceIte]; set k := n / q.natDegree
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
    have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
    have hterm : ∀ Q ∈ fib,
        (if Q.degree ∣ n then (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
        (q.natDegree : ℂ) * (trivWeight c q) ^ k *
          (if Place.relativeDegree (ZMod p) F Q ∣ k then
            (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := by
      intro Q hQ; have hQr : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
      have hQdeg : Q.degree = q.natDegree * Place.relativeDegree (ZMod p) F Q := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q, hQr, hP_deg]
      have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
        rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
      by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
      · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
        have _ := (Q.restrict (ZMod p) F).finiteDimensional_residueField hF
        have htr := placeTraceEval_algebraMap_restrict Q (hQr ▸ hx_mem)
        rw [show Q.restrict (ZMod p) F = P from hQr] at htr
        have hdiv_mul : (n / Q.degree) * Place.relativeDegree (ZMod p) F Q = k := by
          obtain ⟨t, ht⟩ := hdiv
          have hQpos := hQdeg ▸ mul_pos hq_pos (Place.one_le_relativeDegree (ZMod p) F Q)
          rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
            Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
        rw [htr, hP_tr, ← mul_assoc, ← Nat.cast_mul, hdiv_mul, hQdeg, Nat.cast_mul,
          show (stdAddChar ((k : ZMod p) * (c * -q.nextCoeff)) : ℂ) = (trivWeight c q) ^ k by
            rw [trivWeight_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]]; ring
      · simp [hdiv, mt hdvd_iff.mp hdiv]
    rw [sum_congr rfl hterm, ← mul_sum]
    by_cases hlin : ∃ a ∈ A, q = X - C a
    · obtain ⟨a, haA, rfl⟩ := hlin
      exact multiKummer_fibre_sum_ramified hcov c haA hk_pos
    · have hq_not_div : ∀ a ∈ A, ¬ q ∣ (X - C a : (ZMod p)[X]) := fun a ha hqd ↦ hlin ⟨a, ha,
        eq_of_monic_of_associated hqm (monic_X_sub_C a)
          (hqi.associated_of_dvd (irreducible_X_sub_C a) hqd)⟩
      have hq_eval_ne : ∀ a ∈ A, q.eval a ≠ 0 := fun a ha h0 ↦
        hq_not_div a ha
          ((irreducible_X_sub_C a).associated_of_dvd hqi (dvd_iff_isRoot.mpr h0)).symm.dvd
      have hu_mem : multiKummerElem A e ∈ P.integers :=
        algebraMap_mem_integers_adicOfIrreducible hqi (multiKummerPoly A e)
      have hPord0 : P.ord (multiKummerElem A e) = 0 := by
        rw [ord_adicOfIrreducible_multiKummerElem A e hqi]
        exact sum_eq_zero fun a ha ↦ by
          have hnass : ¬ Associated q (X - C a : (ZMod p)[X]) := fun hass ↦
            hq_not_div a ha hass.dvd
          simp [hnass]
      have hu_ne : multiKummerElem A e ≠ 0 := multiKummerElem_ne_zero A e
      have hsum_unram := (unramified_fibre_sum_eq hF P hcov.gen η hu_mem hu_ne hPord0
        hcov.minpoly_eq hk_pos).1
      rw [hsum_unram, mul_add, mul_one, mul_sum]; congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      have hneg_ne : (-1 : ZMod p) ^ q.natDegree ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hwt_eq : multiMixedWeight (branchChar η e j) (branchSet η A e j) c q =
          (η ^ j) (Algebra.norm (ZMod p)
            (IsLocalRing.residue P.integers ⟨multiKummerElem A e, hu_mem⟩)) *
            trivWeight c q := by
        rw [multiMixedWeight_def, trivWeight_def,
          norm_residue_multiKummerElem_adicOfIrreducible hqi hqm A e hu_mem, map_prod]; congr 1
        rw [prod_subset (branchSet_subset η A e j) (fun a ha hanot ↦ by
          have ha1 : branchChar η e j a = 1 := by
            rw [mem_branchSet] at hanot; push Not at hanot; exact hanot ha
          rw [ha1, MulChar.one_apply
            (isUnit_iff_ne_zero.mpr (mul_ne_zero hneg_ne (hq_eval_ne a ha)))])]
        refine prod_congr rfl fun a ha ↦ ?_
        have hu : IsUnit ((-1 : ZMod p) ^ q.natDegree * q.eval a) :=
          isUnit_iff_ne_zero.mpr (mul_ne_zero hneg_ne (hq_eval_ne a ha))
        rw [branchChar_eq, ← hu.unit_spec, map_pow, ← MulChar.pow_apply_coe]
      rw [hwt_eq, mul_pow]; ring
  · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
    refine sum_eq_zero fun Q hQ ↦ by
      have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
          (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
        exact dvd_trans (dvd_mul_right _ _) hdvd
      simp [hnd]

/-- **Finite-place trace-sum decomposition for multi-character Kummer covers**: for any multi-Kummer
cover `K / RatFunc (ZMod p)` attached to `(η, A, e)`, additive frequency `c : ZMod p`, and degree
`n > 0`, the weighted sum of `placeTraceEval` over places of `K` of degree dividing `n` not lying
above `Place.infty (ZMod p)` equals `monicTraceSum (trivWeight c) n` plus the sum of
`monicTraceSum (multiMixedWeight (branchChar η e j) (branchSet η A e j) c) n` over
`1 ≤ j < orderOf η`. -/
theorem multiKummer_finite_place_trace_sum {η : MulChar (ZMod p) ℂ} {A : Finset (ZMod p)}
    {e : ZMod p → ℕ} {K : Type*} [Field K] [Algebra (ZMod p) K] [Algebra (RatFunc (ZMod p)) K]
    [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
    {y : K} [DecidableEq (Place (ZMod p) K)]
    (hcov : IsMultiKummerCover η A e K y) (c : ZMod p) {n : ℕ} (hn : 0 < n) :
    (∑ Q ∈ (Place.finite_setOf_degree_le
          ((IsFunctionField.ratFunc (ZMod p)).finite_extension : IsFunctionField (ZMod p) K)
          n).toFinset.filter
        (· ∉ (Place.finite_setOf_restrict_eq (ZMod p) (RatFunc (ZMod p))
          (Place.infty (ZMod p))).toFinset),
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
          placeTraceEval Q (algebraMap (RatFunc (ZMod p)) K (RatFunc.C c * RatFunc.X))) : ℂ)
      else 0) =
    monicTraceSum (trivWeight c) n +
      ∑ j ∈ Ico 1 (orderOf η),
        monicTraceSum (multiMixedWeight (branchChar η e j) (branchSet η A e j) c) n := by
  classical
  set F := RatFunc (ZMod p)
  set hK : IsFunctionField (ZMod p) K := (IsFunctionField.ratFunc (ZMod p)).finite_extension
  set Sinf : Finset (Place (ZMod p) K) :=
    (Place.finite_setOf_restrict_eq (ZMod p) F (Place.infty (ZMod p))).toFinset
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sinf)
  let toPoly : Place (ZMod p) K → (ZMod p)[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F) with
    | none => 0 | some q => q.val
  have htoPoly : ∀ Q : Place (ZMod p) K, Q ∉ Sinf →
      ∃ (q : (ZMod p)[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict (ZMod p) F ≠ Place.infty (ZMod p) := fun h ↦
      hQ ((Set.Finite.mem_toFinset _).mpr h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible (ZMod p)).symm (Q.restrict (ZMod p) F)
      with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible (ZMod p)) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe n : Finset (ZMod p)[X])) (g := toPoly)
    (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQnot; rw [hto, mem_monicIrredsLe]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q)
      exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩)]
  have hmatch : ∀ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q), if Q.degree ∣ n then
          (Q.degree : ℂ) * (stdAddChar (((n / Q.degree : ℕ) : ZMod p) *
            placeTraceEval Q (algebraMap F K (RatFunc.C c * RatFunc.X))) : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) * (trivWeight c q) ^ (n / q.natDegree) else 0) +
        ∑ j ∈ Ico 1 (orderOf η), if q.natDegree ∣ n then
          (q.natDegree : ℂ) *
            (multiMixedWeight (branchChar η e j) (branchSet η A e j) c q) ^ (n / q.natDegree)
        else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    rw [← multiKummer_fibre_sum hcov c hn hqm hqi]
    refine sum_subset (fun Q hQ ↦ ?_) (fun Q hQ hnot ↦ ?_)
    · obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
      obtain ⟨q', _, _, hto', hres'⟩ := htoPoly Q (mem_filter.mp hQT).2
      have : q' = q := hto'.symm.trans hto; subst this; exact (Set.Finite.mem_toFinset _).mpr hres'
    · by_cases hdvd : Q.degree ∣ n
      · exfalso; apply hnot
        have hQr : Q.restrict (ZMod p) F = Place.adicOfIrreducible hqi :=
          (Set.Finite.mem_toFinset _).mp hQ
        have hQnot : Q ∉ Sinf := fun hm ↦
          Place.adicOfIrreducible_ne_infty hqi (hQr.symm.trans ((Set.Finite.mem_toFinset _).mp hm))
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
          (Nat.le_of_dvd hn hdvd), hQnot⟩, ?_⟩
        simp only [toPoly, hQr,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨q, hqm, hqi⟩]
      · simp [hdvd]
  rw [sum_congr rfl hmatch, sum_add_distrib, sum_comm]; simp only [monicTraceSum_def]

end MultiKummerTraceSum

/-! ### 5. Concrete non-vacuity witness at `p = 5` -/

section Witness

/-- **Non-vacuity witness (`p = 5`, `A = {0, 1}`, distinct nontrivial characters of orders `4` and
`2`)**: over `ZMod 5`, there exist `η : MulChar (ZMod 5) ℂ` of order `4` and exponents
`e : ZMod 5 → ℕ` with `e 0 = 1`, `e 1 = 2` (so `0` is totally ramified and `1` is partially
ramified of index `2`) such that `X ^ 4 - C (multiKummerElem {0, 1} e)` is irreducible over
`RatFunc (ZMod 5)` and `[X^2] multiMixedLSeries (branchChar η e 1) {0, 1} 0 = 0`. -/
theorem nonvacuity_multiKummer_mod_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (η : MulChar (ZMod 5) ℂ) (e : ZMod 5 → ℕ),
      orderOf η = 4 ∧ e 0 = 1 ∧ e 1 = 2 ∧
      Irreducible (X ^ 4 - C (multiKummerElem ({0, 1} : Finset (ZMod 5)) e) :
        (RatFunc (ZMod 5))[X]) ∧
      PowerSeries.coeff 2
        (multiMixedLSeries (branchChar η e 1) ({0, 1} : Finset (ZMod 5)) 0) = 0 := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨η, hη4, _⟩ := exists_mulChar_generator (p := 5)
  let e : ZMod 5 → ℕ := fun a ↦ if a = 0 then 1 else 2
  have hgcd : Nat.gcd 4 (finsetNatGcd ({0, 1} : Finset (ZMod 5)) e) = 1 := by
    refine Nat.dvd_one.mp ?_
    have hd1 : Nat.gcd 4 (finsetNatGcd ({0, 1} : Finset (ZMod 5)) e) ∣ e 0 :=
      (dvd_finsetNatGcd_iff ({0, 1} : Finset (ZMod 5)) e _).mp (Nat.gcd_dvd_right _ _) 0 (by simp)
    simpa [e] using hd1
  have hirr : Irreducible (X ^ 4 - C (multiKummerElem ({0, 1} : Finset (ZMod 5)) e) :
      (RatFunc (ZMod 5))[X]) :=
    irreducible_X_pow_sub_C_multiKummer (by decide) (by decide) hgcd
  have h1_mem : 1 ∈ Ico 1 (orderOf η) := by rw [hη4]; decide
  have hgcd_ord : Nat.gcd (orderOf η) (finsetNatGcd ({0, 1} : Finset (ZMod 5)) e) = 1 := by
    rw [hη4]; exact hgcd
  obtain ⟨hB_ne, hB_nontriv⟩ := reduced_branch_nonempty_and_nontrivial hgcd_ord h1_mem
  have hB_eq : branchSet η ({0, 1} : Finset (ZMod 5)) e 1 = {0, 1} :=
    branchSet_one_eq fun a ha ↦ by
      rw [hη4]; rcases mem_insert.mp ha with rfl | h1
      · simp [e]
      · rw [mem_singleton.mp h1]; simp [e, h01.symm]
  rw [hB_eq] at hB_ne hB_nontriv
  exact ⟨η, e, hη4, by simp [e], by simp [e, h01.symm], hirr,
    coeff_multiMixedLSeries_eq_zero hB_ne hB_nontriv 0
      (Or.inr ⟨card_pair h01, rfl⟩)⟩

end Witness

end ZMod
