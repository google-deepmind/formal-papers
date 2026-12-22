module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Map
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Subgroup Indices and Analytic Covering Degrees of Congruence Towers

This module formalizes the Dedekind $\psi$-function `Nat.dedekindPsi`, the subnormal quotient
isomorphisms and closed index formulas along the congruence subgroup tower
$\Gamma(N) \trianglelefteq \Gamma_1(N) \trianglelefteq \Gamma_0(N) \le \mathrm{SL}_2(\mathbb{Z})$,
the orders of $\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$ and
$\mathrm{GL}_2(\mathbb{Z} / N\mathbb{Z})$, the projective (`Subgroup.withCenter`) indices in
$\mathrm{PSL}_2(\mathbb{Z})$, and the analytic covering degrees across vertical and horizontal
towers of compactified modular curves $X(N) \to X_1(N) \to X_0(N) \to X(1)$.

## Main declarations

* `Nat.dedekindPsi`: Dedekind's $\psi$-function
  $\psi(N) := [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$,
  together with `Nat.dedekindPsi_prime`, `Nat.dedekindPsi_prime_pow`,
  `Nat.dedekindPsi_mul_of_coprime`, `Nat.dedekindPsi_eq_prod_factorization`,
  `Nat.dedekindPsi_mul_prod_primeFactors`, `Nat.le_dedekindPsi`, and `Nat.dvd_dedekindPsi_of_dvd`.
* `CongruenceSubgroup.quotientGammaMulEquiv`,
  `CongruenceSubgroup.gamma0QuotientGamma1MulEquiv`,
  `CongruenceSubgroup.gamma1UpperRightHom`, and
  `CongruenceSubgroup.gamma1QuotientGammaMulEquiv`: explicit multiplicative group isomorphisms
  $\mathrm{SL}_2(\mathbb{Z}) / \Gamma(N) \simeq \mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$,
  $\Gamma_0(N) / \Gamma_1(N) \simeq (\mathbb{Z} / N\mathbb{Z})^\times$, and
  $\Gamma_1(N) / \Gamma(N) \simeq \mathrm{Multiplicative}(\mathbb{Z} / N\mathbb{Z})$.
* `CongruenceSubgroup.Gamma1_relIndex_Gamma0`, `CongruenceSubgroup.Gamma_relIndex_Gamma1`,
  `CongruenceSubgroup.Gamma_relIndex_Gamma0`, `CongruenceSubgroup.Gamma1_index_congruence_index`,
    and
  `CongruenceSubgroup.Gamma_index`: exact relative and full subgroup index formulas in terms of
  $N$, `Nat.totient`, and `Nat.dedekindPsi`, plus prime-power and coprime-multiplicativity laws.
* `CongruenceSubgroup.natCard_specialLinearGroup_fin_two_zmod`,
  `CongruenceSubgroup.natCard_specialLinearGroup_fin_two_zmod_mul_prod_primeFactors_sq`, and
  `CongruenceSubgroup.natCard_generalLinearGroup_fin_two_zmod`: exact cardinalities of
  $\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Z} / N\mathbb{Z})$.
* `CongruenceSubgroup.neg_one_mem_Gamma_iff_congruence_index`,
  `CongruenceSubgroup.Gamma0_withCenter_index`,
  `CongruenceSubgroup.Gamma1_withCenter_index`, and `CongruenceSubgroup.Gamma_withCenter_index`:
  center membership criteria and projective (`withCenter`) indices in $\mathrm{SL}_2(\mathbb{Z})$.
* `Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma1_to_Gamma0`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma_to_Gamma1`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma_to_Gamma0`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma0_of_dvd`,
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma1_of_dvd`, and
  `CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma_of_dvd`: analytic covering degrees across
  vertical and horizontal modular curve towers.
-/

public noncomputable section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup TauCeti.RiemannSurface
open scoped MatrixGroups

/-! ### Dedekind's $\psi$-function -/

namespace Nat

/-- Dedekind's $\psi$-function $\psi(N) := [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(N)]$, equal to $0$
at $N = 0$ (since $\Gamma_0(0)$ has infinite index in $\mathrm{SL}_2(\mathbb{Z})$) and to
$\prod_{p^k \parallel N} p^{k - 1}(p + 1)$ for every positive integer $N \ge 1$. -/
def dedekindPsi (N : ℕ) : ℕ :=
  (CongruenceSubgroup.Gamma0 N).index

/-- Unfolded subgroup-index definition of `Nat.dedekindPsi`. -/
theorem dedekindPsi_def (N : ℕ) :
    N.dedekindPsi = (CongruenceSubgroup.Gamma0 N).index := by
  rfl

/-- At level $0$, $\psi(0) = 0$. -/
@[simp, grind =]
theorem dedekindPsi_zero : (0 : ℕ).dedekindPsi = 0 :=
  Gamma0_zero_index

/-- At level $1$, $\psi(1) = 1$. -/
@[simp, grind =]
theorem dedekindPsi_one : (1 : ℕ).dedekindPsi = 1 := by
  rw [dedekindPsi_def, Gamma0_one_top, Subgroup.index_top]

/-- For every positive integer $N$, `N.dedekindPsi` is strictly positive. -/
theorem dedekindPsi_pos {N : ℕ} (hN : 0 < N) : 0 < N.dedekindPsi := by
  have : NeZero N := ⟨hN.ne'⟩
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- For every nonzero natural number $N$, `N.dedekindPsi` is nonzero. -/
theorem dedekindPsi_ne_zero {N : ℕ} (hN : N ≠ 0) : N.dedekindPsi ≠ 0 :=
  (dedekindPsi_pos (Nat.pos_of_ne_zero hN)).ne'

/-- Characterization of vanishing: $\psi(N) = 0$ if and only if $N = 0$. -/
@[simp]
theorem dedekindPsi_eq_zero_iff {N : ℕ} : N.dedekindPsi = 0 ↔ N = 0 :=
  ⟨fun h ↦ by_contra fun hN ↦ dedekindPsi_ne_zero hN h, fun h ↦ h ▸ dedekindPsi_zero⟩

/-- At any prime $p$, $\psi(p) = p + 1$. -/
theorem dedekindPsi_prime {p : ℕ} (hp : p.Prime) : p.dedekindPsi = p + 1 :=
  Gamma0_prime_index p hp

/-- At any prime power $p^k$ ($p$ prime, $0 < k$), $\psi(p^k) = p^{k - 1}(p + 1)$. -/
theorem dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).dedekindPsi = p ^ (k - 1) * (p + 1) :=
  Gamma0_prime_power_index p hp k hk

/-- Dedekind's $\psi$-function is multiplicative on coprime natural numbers. -/
theorem dedekindPsi_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    (a * b).dedekindPsi = a.dedekindPsi * b.dedekindPsi :=
  Gamma0_index_mul_of_coprime hab

/-- Prime-factorization product formula $\psi(N) = \prod_{p^k \parallel N} p^{k - 1}(p + 1)$ for
every nonzero $N \in \mathbb{N}$. -/
theorem dedekindPsi_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    N.dedekindPsi = N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) :=
  Gamma0_index_eq_prod_factorization hN

/-- Denominator-cleared Euler-type product identity
$\psi(N) \prod_{p \mid N} p = N \prod_{p \mid N} (p + 1)$, valid for every $N \in \mathbb{N}$
(including $N = 0$). -/
theorem dedekindPsi_mul_prod_primeFactors (N : ℕ) :
    N.dedekindPsi * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) :=
  Gamma0_index_mul_prod_primeFactors

/-- Every natural number $N$ satisfies $N \le \psi(N)$. -/
theorem le_dedekindPsi (N : ℕ) : N ≤ N.dedekindPsi := by
  by_cases hN : N = 0
  · simp [hN]
  have hprod_pos : 0 < ∏ p ∈ N.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hle : N * ∏ p ∈ N.primeFactors, p ≤ N.dedekindPsi * ∏ p ∈ N.primeFactors, p := by
    rw [dedekindPsi_mul_prod_primeFactors]
    exact Nat.mul_le_mul_left N (Finset.prod_le_prod fun p _ ↦ p.le_succ)
  exact Nat.le_of_mul_le_mul_right hle hprod_pos

/-- Divisibility monotonicity of Dedekind's $\psi$-function: if $M \mid N$, then
$\psi(M) \mid \psi(N)$. -/
theorem dvd_dedekindPsi_of_dvd {M N : ℕ} (h : M ∣ N) :
    M.dedekindPsi ∣ N.dedekindPsi :=
  Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd h)

/-- Order monotonicity of Dedekind's $\psi$-function on positive levels: if $M \mid N$ and
$N \neq 0$, then $\psi(M) \le \psi(N)$. -/
theorem dedekindPsi_le_dedekindPsi_of_dvd {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) :
    M.dedekindPsi ≤ N.dedekindPsi := by
  have : NeZero N := ⟨hN⟩
  exact Subgroup.index_antitone (Gamma0_le_Gamma0_of_dvd h)

/-- Pointwise identity $\varphi(N) \psi(N) \prod_{p \mid N} p^2 = N^2 \prod_{p \mid N} (p^2 - 1)$
connecting Euler's totient and Dedekind's $\psi$-function at every natural number $N$. -/
theorem totient_mul_dedekindPsi_mul_prod_primeFactors_sq (N : ℕ) :
    N.totient * N.dedekindPsi * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 2 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  have hpow : ∏ p ∈ N.primeFactors, p ^ 2 =
      (∏ p ∈ N.primeFactors, p) * ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ sq p
  have hdiff : ∏ p ∈ N.primeFactors, (p ^ 2 - 1) =
      (∏ p ∈ N.primeFactors, (p + 1)) * ∏ p ∈ N.primeFactors, (p - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by
      simpa only [one_pow] using Nat.sq_sub_sq p 1
  calc
    N.totient * N.dedekindPsi * ∏ p ∈ N.primeFactors, p ^ 2
        = (N.totient * ∏ p ∈ N.primeFactors, p) *
            (N.dedekindPsi * ∏ p ∈ N.primeFactors, p) := by
          rw [hpow]
          ring
    _ = (N * ∏ p ∈ N.primeFactors, (p - 1)) *
          (N * ∏ p ∈ N.primeFactors, (p + 1)) := by
          rw [Nat.totient_mul_prod_primeFactors, dedekindPsi_mul_prod_primeFactors]
    _ = N ^ 2 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
          rw [hdiff]
          ring

/-- Evaluation $\psi(2) = 3$. -/
theorem dedekindPsi_two : (2 : ℕ).dedekindPsi = 3 :=
  dedekindPsi_prime Nat.prime_two

/-- Evaluation $\psi(3) = 4$. -/
theorem dedekindPsi_three : (3 : ℕ).dedekindPsi = 4 :=
  dedekindPsi_prime Nat.prime_three

/-- Evaluation $\psi(4) = 6$. -/
theorem dedekindPsi_four : (4 : ℕ).dedekindPsi = 6 := by
  simpa using dedekindPsi_prime_pow (k := 2) Nat.prime_two (by decide)

/-- Evaluation $\psi(5) = 6$. -/
theorem dedekindPsi_five : (5 : ℕ).dedekindPsi = 6 :=
  dedekindPsi_prime (by decide)

/-- Evaluation $\psi(6) = 12$. -/
theorem dedekindPsi_six : (6 : ℕ).dedekindPsi = 12 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, dedekindPsi_mul_of_coprime (by decide), dedekindPsi_two, dedekindPsi_three]

end Nat

/-! ### Subnormal quotient equivalences and exact index formulas -/

namespace CongruenceSubgroup

/-- The congruence subgroup $\Gamma_1(N)$ is normal as a subgroup of $\Gamma_0(N)$. -/
instance instNormalGamma1SubgroupOfGamma0 (N : ℕ) :
    ((Gamma1 N).subgroupOf (Gamma0 N)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer (Gamma0_le_normalizer_Gamma1 N)

/-- The principal congruence subgroup $\Gamma(N)$ is normal as a subgroup of $\Gamma_1(N)$. -/
instance instNormalGammaSubgroupOfGamma1 (N : ℕ) :
    ((Gamma N).subgroupOf (Gamma1 N)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer Subgroup.le_normalizer_of_normal

/-- The principal congruence subgroup $\Gamma(N)$ is normal as a subgroup of $\Gamma_0(N)$. -/
instance instNormalGammaSubgroupOfGamma0 (N : ℕ) :
    ((Gamma N).subgroupOf (Gamma0 N)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer Subgroup.le_normalizer_of_normal

/-- At level $0$, $\Gamma_1(0)$ has infinite index in $\mathrm{SL}_2(\mathbb{Z})$ (represented by
$0 \in \mathbb{N}$). -/
@[simp]
theorem Gamma1_zero_index : (Gamma1 0).index = 0 := by
  have h0 := Subgroup.relIndex_mul_index (Gamma1_le_Gamma0 0)
  simpa [Gamma0_zero_index] using h0.symm

/-- At level $1$, $\Gamma_1(1)$ is the full modular group $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp]
theorem Gamma1_one_top : Gamma1 1 = ⊤ :=
  top_unique (Gamma_one_top ▸ Gamma_le_Gamma1 1)

/-- At level $0$, $\Gamma(0) = \bot$ has infinite index in $\mathrm{SL}_2(\mathbb{Z})$
(represented by $0 \in \mathbb{N}$). -/
@[simp]
theorem Gamma_zero_index : (Gamma 0).index = 0 := by
  have h0 := Subgroup.relIndex_mul_index (Gamma_le_Gamma0 0)
  simpa [Gamma0_zero_index] using h0.symm

/-- Canonical multiplicative group isomorphism
$\mathrm{SL}_2(\mathbb{Z}) / \Gamma(N) \simeq \mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$ induced by
modulo-$N$ entrywise reduction and strong approximation for $\mathrm{SL}_2(\mathbb{Z})$, valid
at every natural number $N$ (including $N = 0$, where $\Gamma(0) = \bot$ and
$\mathbb{Z} / 0\mathbb{Z} = \mathbb{Z}$). -/
def quotientGammaMulEquiv (N : ℕ) :
    SL(2, ℤ) ⧸ Gamma N ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
  QuotientGroup.quotientKerEquivOfSurjective
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)))
    Matrix.SpecialLinearGroup.map_intCast_zmod_surjective

/-- On a coset $\gamma \Gamma(N)$, `quotientGammaMulEquiv N` evaluates to the modulo-$N$
reduction of $\gamma$. -/
@[simp]
theorem quotientGammaMulEquiv_mk (N : ℕ) (γ : SL(2, ℤ)) :
    quotientGammaMulEquiv N (γ : SL(2, ℤ) ⧸ Gamma N) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ := by
  rfl

/-- Choosing a representative of `(quotientGammaMulEquiv N).symm A` and reducing modulo $N$
recovers $A$. -/
@[simp]
theorem map_quotientGammaMulEquiv_symm_out (N : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
      ((quotientGammaMulEquiv N).symm A).out = A := by
  simpa only [← quotientGammaMulEquiv_mk, QuotientGroup.out_eq'] using
    (quotientGammaMulEquiv N).apply_symm_apply A

/-- The kernel of the unit-valued lower-right-entry homomorphism
`(Gamma0Map N).toHomUnits : Γ₀(N) →* (ZMod N)ˣ` is `Γ₁(N)` viewed inside `Γ₀(N)`. -/
theorem ker_Gamma0Map_toHomUnits (N : ℕ) :
    (Gamma0Map N).toHomUnits.ker = (Gamma1 N).subgroupOf (Gamma0 N) := by
  ext g
  exact (mem_Gamma1_iff_toHomUnits_eq_one g).symm

/-- Canonical multiplicative group isomorphism
$\Gamma_0(N) / \Gamma_1(N) \simeq (\mathbb{Z} / N\mathbb{Z})^\times$ induced by the unit-valued
lower-right-entry homomorphism `(Gamma0Map N).toHomUnits` and its explicit Bézout right inverse
`gamma0TwistOfUnit`. -/
def gamma0QuotientGamma1MulEquiv (N : ℕ) [NeZero N] :
    ↥(Gamma0 N) ⧸ (Gamma1 N).subgroupOf (Gamma0 N) ≃* (ZMod N)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_Gamma0Map_toHomUnits N).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (Gamma0Map N).toHomUnits
      (fun u ↦ ⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩)
      Gamma0Map_toHomUnits_gamma0TwistOfUnit)

/-- On a coset $g \Gamma_1(N)$ with $g \in \Gamma_0(N)$, `gamma0QuotientGamma1MulEquiv N`
evaluates to `(Gamma0Map N).toHomUnits g`. -/
@[simp]
theorem gamma0QuotientGamma1MulEquiv_mk (N : ℕ) [NeZero N] (g : ↥(Gamma0 N)) :
    gamma0QuotientGamma1MulEquiv N (g : ↥(Gamma0 N) ⧸ (Gamma1 N).subgroupOf (Gamma0 N)) =
      (Gamma0Map N).toHomUnits g := by
  rfl

/-- The inverse `(gamma0QuotientGamma1MulEquiv N).symm` sends a unit
$u \in (\mathbb{Z} / N\mathbb{Z})^\times$ to the coset of the Bézout lift
`gamma0TwistOfUnit u`. -/
@[simp]
theorem gamma0QuotientGamma1MulEquiv_symm_apply (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    (gamma0QuotientGamma1MulEquiv N).symm u =
      (⟨gamma0TwistOfUnit u, gamma0TwistOfUnit_mem_Gamma0 u⟩ : ↥(Gamma0 N)) := by
  rfl

/-- The upper-right-entry group homomorphism
$\tau_N : \Gamma_1(N) \to \mathrm{Multiplicative}(\mathbb{Z} / N\mathbb{Z})$ sending
$\gamma \in \Gamma_1(N)$ to $\gamma_{0, 1} \bmod N$. Because $\gamma_{0, 0} \equiv \gamma_{1, 1}
\equiv 1 \pmod{N}$ on $\Gamma_1(N)$, matrix multiplication adds upper-right entries modulo $N$. -/
def gamma1UpperRightHom (N : ℕ) : ↥(Gamma1 N) →* Multiplicative (ZMod N) where
  toFun γ := Multiplicative.ofAdd ((γ.val 0 1 : ℤ) : ZMod N)
  map_one' := by simp
  map_mul' γ δ := by
    obtain ⟨hγ00, -, -⟩ := (Gamma1_mem N γ.val).mp γ.property
    obtain ⟨-, hδ11, -⟩ := (Gamma1_mem N δ.val).mp δ.property
    rw [← ofAdd_add]
    congr 1
    simp only [Subgroup.coe_mul, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul, hγ00, hδ11, one_mul, mul_one]
    exact add_comm _ _

/-- Unfolded evaluation of `CongruenceSubgroup.gamma1UpperRightHom`. -/
theorem gamma1UpperRightHom_def (N : ℕ) (γ : ↥(Gamma1 N)) :
    gamma1UpperRightHom N γ = Multiplicative.ofAdd ((γ.val 0 1 : ℤ) : ZMod N) := by
  rfl

/-- Viewing `gamma1UpperRightHom N γ` additively gives the upper-right entry $\gamma_{0, 1}
\bmod N$. -/
@[simp, grind =]
theorem toAdd_gamma1UpperRightHom_apply (N : ℕ) (γ : ↥(Gamma1 N)) :
    Multiplicative.toAdd (gamma1UpperRightHom N γ) = ((γ.val 0 1 : ℤ) : ZMod N) := by
  rfl

/-- Evaluating `gamma1UpperRightHom N` on a translation power $T^b$ gives `ofAdd (b : ZMod N)`. -/
@[simp]
theorem gamma1UpperRightHom_T_zpow (N : ℕ) (b : ℤ) :
    gamma1UpperRightHom N ⟨ModularGroup.T ^ b, T_zpow_mem_Gamma1 N b⟩ =
      Multiplicative.ofAdd (b : ZMod N) := by
  simp [gamma1UpperRightHom_def, ModularGroup.coe_T_zpow]

/-- The upper-right-entry homomorphism `gamma1UpperRightHom N` is surjective at every level $N$,
realized explicitly by powers $T^b$ of the translation matrix. -/
theorem gamma1UpperRightHom_surjective (N : ℕ) :
    Function.Surjective (gamma1UpperRightHom N) := by
  intro x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  exact ⟨⟨ModularGroup.T ^ b, T_zpow_mem_Gamma1 N b⟩, by
    rw [gamma1UpperRightHom_T_zpow, hb, ofAdd_toAdd]⟩

/-- The kernel of `gamma1UpperRightHom N` is the principal congruence subgroup $\Gamma(N)$ viewed
inside $\Gamma_1(N)$. -/
theorem ker_gamma1UpperRightHom (N : ℕ) :
    (gamma1UpperRightHom N).ker = (Gamma N).subgroupOf (Gamma1 N) := by
  ext ⟨γ, hγ⟩
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem N γ).mp hγ
  simp [MonoidHom.mem_ker, gamma1UpperRightHom_def, Subgroup.mem_subgroupOf, Gamma_mem,
    h00, h11, h10]

/-- Canonical multiplicative group isomorphism
$\Gamma_1(N) / \Gamma(N) \simeq \mathrm{Multiplicative}(\mathbb{Z} / N\mathbb{Z})$ induced by the
upper-right-entry homomorphism `gamma1UpperRightHom N` with section $b \mapsto T^b$. -/
def gamma1QuotientGammaMulEquiv (N : ℕ) :
    ↥(Gamma1 N) ⧸ (Gamma N).subgroupOf (Gamma1 N) ≃* Multiplicative (ZMod N) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_gamma1UpperRightHom N).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (gamma1UpperRightHom N)
      (fun x ↦ ⟨ModularGroup.T ^ (ZMod.cast (Multiplicative.toAdd x) : ℤ),
        T_zpow_mem_Gamma1 N _⟩)
      fun x ↦ by simp [gamma1UpperRightHom_T_zpow])

/-- On a coset $\gamma \Gamma(N)$ with $\gamma \in \Gamma_1(N)$, `gamma1QuotientGammaMulEquiv N`
evaluates to `gamma1UpperRightHom N γ`. -/
@[simp]
theorem gamma1QuotientGammaMulEquiv_mk (N : ℕ) (γ : ↥(Gamma1 N)) :
    gamma1QuotientGammaMulEquiv N (γ : ↥(Gamma1 N) ⧸ (Gamma N).subgroupOf (Gamma1 N)) =
      gamma1UpperRightHom N γ := by
  rfl

/-- The inverse `(gamma1QuotientGammaMulEquiv N).symm` sends `x` to the coset of the translation
power $T^{\mathrm{cast}(\mathrm{toAdd}\;x)}$. -/
@[simp]
theorem gamma1QuotientGammaMulEquiv_symm_apply (N : ℕ) (x : Multiplicative (ZMod N)) :
    (gamma1QuotientGammaMulEquiv N).symm x =
      (⟨ModularGroup.T ^ (ZMod.cast (Multiplicative.toAdd x) : ℤ),
        T_zpow_mem_Gamma1 N _⟩ : ↥(Gamma1 N)) := by
  rfl

/-- At every positive level $N$, the relative index $[\Gamma_0(N) : \Gamma_1(N)]$ equals Euler's
totient $\varphi(N)$. -/
theorem Gamma1_relIndex_Gamma0 (N : ℕ) [NeZero N] :
    (Gamma1 N).relIndex (Gamma0 N) = Nat.totient N := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (gamma0QuotientGamma1MulEquiv N).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

/-- At every level $N \in \mathbb{N}$ (including $N = 0$, where $\Gamma_1(0) / \Gamma(0) \simeq
\mathbb{Z}$ is infinite and both sides are $0$), the relative index $[\Gamma_1(N) : \Gamma(N)]$
equals $N$. -/
theorem Gamma_relIndex_Gamma1 (N : ℕ) :
    (Gamma N).relIndex (Gamma1 N) = N := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (gamma1QuotientGammaMulEquiv N).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- At every positive level $N$, the relative index $[\Gamma_0(N) : \Gamma(N)]$ equals
$N \varphi(N)$. -/
theorem Gamma_relIndex_Gamma0 (N : ℕ) [NeZero N] :
    (Gamma N).relIndex (Gamma0 N) = N * Nat.totient N := by
  rw [← Subgroup.relIndex_mul_relIndex (Gamma N) (Gamma1 N) (Gamma0 N)
    (Gamma_le_Gamma1 N) (Gamma1_le_Gamma0 N), Gamma_relIndex_Gamma1, Gamma1_relIndex_Gamma0]

/-- Closed index formula $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_1(N)] = \varphi(N)\psi(N)$, valid at
every natural number $N$ (at $N = 0$ both sides vanish). -/
theorem Gamma1_index_congruence_index (N : ℕ) :
    (Gamma1 N).index = Nat.totient N * N.dedekindPsi := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have : NeZero N := ⟨hN⟩
    rw [← Subgroup.relIndex_mul_index (Gamma1_le_Gamma0 N), Gamma1_relIndex_Gamma0,
      ← Nat.dedekindPsi_def]

/-- Closed index formula $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma(N)] = N \varphi(N)\psi(N)$, valid at
every natural number $N$ (at $N = 0$ both sides vanish). -/
theorem Gamma_index (N : ℕ) :
    (Gamma N).index = N * Nat.totient N * N.dedekindPsi := by
  rw [← Subgroup.relIndex_mul_index (Gamma_le_Gamma1 N), Gamma_relIndex_Gamma1,
    Gamma1_index_congruence_index,
    mul_assoc]

/-! ### Cardinalities of $\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})$ and
$\mathrm{GL}_2(\mathbb{Z} / N\mathbb{Z})$ -/

/-- Exact cardinality $|\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})| = N \varphi(N)\psi(N)$ at every
natural number $N$ (at $N = 0$, $\mathrm{SL}_2(\mathbb{Z})$ is infinite so `Nat.card` and the
right-hand side both vanish). -/
theorem natCard_specialLinearGroup_fin_two_zmod (N : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) =
      N * Nat.totient N * N.dedekindPsi := by
  rw [← Nat.card_congr (quotientGammaMulEquiv N).toEquiv, ← Subgroup.index_eq_card, Gamma_index]

/-- Denominator-cleared prime-factor product formula for
$|\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})|$:
$|\mathrm{SL}_2(\mathbb{Z} / N\mathbb{Z})| \prod_{p \mid N} p^2 = N^3 \prod_{p \mid N} (p^2 - 1)$
at every natural number $N$. -/
theorem natCard_specialLinearGroup_fin_two_zmod_mul_prod_primeFactors_sq (N : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) * ∏ p ∈ N.primeFactors, p ^ 2 =
      N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by
  calc
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) * ∏ p ∈ N.primeFactors, p ^ 2
        = N * (N.totient * N.dedekindPsi * ∏ p ∈ N.primeFactors, p ^ 2) := by
          rw [natCard_specialLinearGroup_fin_two_zmod]
          ring
    _ = N * (N ^ 2 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1)) := by
          rw [Nat.totient_mul_dedekindPsi_mul_prod_primeFactors_sq]
    _ = N ^ 3 * ∏ p ∈ N.primeFactors, (p ^ 2 - 1) := by ring

/-- Exact cardinality $|\mathrm{GL}_2(\mathbb{Z} / N\mathbb{Z})| = N \varphi(N)^2 \psi(N)$ at every
positive level $N$. -/
theorem natCard_generalLinearGroup_fin_two_zmod (N : ℕ) [NeZero N] :
    Nat.card (GL (Fin 2) (ZMod N)) = N * Nat.totient N ^ 2 * N.dedekindPsi := by
  rw [← Matrix.card_SL_mul_card_units, natCard_specialLinearGroup_fin_two_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  ring

/-! ### Multiplicativity and prime-power formulas for $\Gamma_1(N)$ and $\Gamma(N)$ -/

/-- The index $N \mapsto [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_1(N)]$ is multiplicative on coprime
levels. -/
theorem Gamma1_index_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    (Gamma1 (a * b)).index = (Gamma1 a).index * (Gamma1 b).index := by
  rw [Gamma1_index_congruence_index, Gamma1_index_congruence_index, Gamma1_index_congruence_index,
    Nat.totient_mul hab,
    Nat.dedekindPsi_mul_of_coprime hab]
  ring

/-- The index $N \mapsto [\mathrm{SL}_2(\mathbb{Z}) : \Gamma(N)]$ is multiplicative on coprime
levels. -/
theorem Gamma_index_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    (Gamma (a * b)).index = (Gamma a).index * (Gamma b).index := by
  rw [Gamma_index, Gamma_index, Gamma_index, Nat.totient_mul hab,
    Nat.dedekindPsi_mul_of_coprime hab]
  ring

/-- At any prime power $p^k$ ($p$ prime, $0 < k$),
$[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_1(p^k)] = p^{2k - 2}(p^2 - 1)$. -/
theorem Gamma1_prime_power_index {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (Gamma1 (p ^ k)).index = p ^ (2 * k - 2) * (p ^ 2 - 1) := by
  rw [Gamma1_index_congruence_index, Nat.totient_prime_pow hp hk, Nat.dedekindPsi_prime_pow hp hk]
  calc
    p ^ (k - 1) * (p - 1) * (p ^ (k - 1) * (p + 1))
        = (p ^ (k - 1) * p ^ (k - 1)) * ((p + 1) * (p - 1)) := by ring
    _ = p ^ (2 * k - 2) * (p ^ 2 - 1) := by
          rw [← pow_add, show k - 1 + (k - 1) = 2 * k - 2 by omega, ← Nat.sq_sub_sq, one_pow]

/-- At any prime $p$, $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma(p)] = p(p^2 - 1)$. -/
theorem Gamma_prime_index {p : ℕ} (hp : p.Prime) :
    (Gamma p).index = p * (p ^ 2 - 1) := by
  rw [← Subgroup.relIndex_mul_index (Gamma_le_Gamma1 p), Gamma_relIndex_Gamma1,
    Gamma1_prime_index p hp, mul_comm (p - 1), ← Nat.sq_sub_sq, one_pow]

/-- At any prime power $p^k$ ($p$ prime, $0 < k$),
$[\mathrm{SL}_2(\mathbb{Z}) : \Gamma(p^k)] = p^{3k - 2}(p^2 - 1)$. -/
theorem Gamma_prime_power_index {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (Gamma (p ^ k)).index = p ^ (3 * k - 2) * (p ^ 2 - 1) := by
  rw [← Subgroup.relIndex_mul_index (Gamma_le_Gamma1 (p ^ k)), Gamma_relIndex_Gamma1,
    Gamma1_prime_power_index hp hk, ← mul_assoc, ← pow_add,
    show k + (2 * k - 2) = 3 * k - 2 by omega]

/-! ### Center membership and projective (`withCenter`) indices -/

/-- The central matrix $-I \in \mathrm{SL}_2(\mathbb{Z})$ belongs to the principal congruence
subgroup $\Gamma(N)$ if and only if $N \mid 2$ (that is, $N \in \{1, 2\}$). -/
theorem neg_one_mem_Gamma_iff_congruence_index {N : ℕ} : (-1 : SL(2, ℤ)) ∈ Gamma N ↔ N ∣ 2 := by
  have h : (-1 : ZMod N) = 1 ↔ N ∣ 2 := by
    rw [neg_eq_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff 2 N]
    norm_num
  simp [Gamma_mem, h]

/-- The center $\{\pm I\}$ of $\mathrm{SL}_2(\mathbb{Z})$ lies in $\Gamma_1(N)$ if and only if
$N \mid 2$. -/
theorem center_le_Gamma1_iff {N : ℕ} : Subgroup.center SL(2, ℤ) ≤ Gamma1 N ↔ N ∣ 2 := by
  refine ⟨fun h ↦ neg_one_mem_Gamma1_iff.mp
    (h (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))), fun h z hz ↦ ?_⟩
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact one_mem _
  · exact neg_one_mem_Gamma1_iff.mpr h

/-- The center $\{\pm I\}$ of $\mathrm{SL}_2(\mathbb{Z})$ lies in $\Gamma(N)$ if and only if
$N \mid 2$. -/
theorem center_le_Gamma_iff {N : ℕ} : Subgroup.center SL(2, ℤ) ≤ Gamma N ↔ N ∣ 2 := by
  refine ⟨fun h ↦ neg_one_mem_Gamma_iff_congruence_index.mp
    (h (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))), fun h z hz ↦ ?_⟩
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact one_mem _
  · exact neg_one_mem_Gamma_iff_congruence_index.mpr h

/-- Because $-I \in \Gamma_0(N)$ at every level $N$, enlarging $\Gamma_0(N)$ by the center leaves
it unchanged. -/
@[simp]
theorem Gamma0_withCenter_eq (N : ℕ) : (Gamma0 N).withCenter = Gamma0 N :=
  le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 N).le_withCenter

/-- Because $-I \in \Gamma_0(N)$ at every level, the projective index
$[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma_0(N)]$ equals $\psi(N)$. -/
theorem Gamma0_withCenter_index (N : ℕ) : (Gamma0 N).withCenter.index = N.dedekindPsi := by
  rw [Gamma0_withCenter_eq, Nat.dedekindPsi_def]

/-- For $N \le 2$, $[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma_1(N)] = \varphi(N)\psi(N)$ (vanishing
at $N = 0$ and unmodified by $-I \in \Gamma_1(N)$ at $N \in \{1, 2\}$). -/
theorem Gamma1_withCenter_index_of_le_two {N : ℕ} (hN : N ≤ 2) :
    (Gamma1 N).withCenter.index = Nat.totient N * N.dedekindPsi := by
  interval_cases N
  · have h0 := Subgroup.relIndex_mul_index (withCenter_le_Gamma0 (Gamma1_le_Gamma0 0))
    simpa [Gamma0_zero_index] using h0.symm
  · rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_Gamma1_iff.mpr (one_dvd 2)),
    Gamma1_index_congruence_index]
  · rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_Gamma1_iff.mpr dvd_rfl),
    Gamma1_index_congruence_index]

/-- For $N \ge 3$, $-I \notin \Gamma_1(N)$, so
$2 [\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma_1(N)] = \varphi(N)\psi(N)$. -/
theorem two_mul_Gamma1_withCenter_index {N : ℕ} (hN : 3 ≤ N) :
    2 * (Gamma1 N).withCenter.index = Nat.totient N * N.dedekindPsi := by
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma1 N := fun h ↦ by
    have := Nat.le_of_dvd two_pos (neg_one_mem_Gamma1_iff.mp h)
    omega
  rw [← (Gamma1 N).index_eq_two_mul_index_withCenter
      (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)) hneg
      (fun _ ↦ mem_center_iff_eq_one_or_eq_neg_one.mp),
    Gamma1_index_congruence_index]

/-- For $N \ge 3$, $\varphi(N)$ is even and
$[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma_1(N)] = (\varphi(N) / 2) \psi(N)$. -/
theorem Gamma1_withCenter_index_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (Gamma1 N).withCenter.index = (Nat.totient N / 2) * N.dedekindPsi := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.totient_even hN)
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_Gamma1_withCenter_index hN, hk, Nat.mul_div_cancel_left _ two_pos, mul_assoc]

/-- Exact projective index formula for $\Gamma_1(N)$ across all levels $N \in \mathbb{N}$:
$\varphi(N)\psi(N)$ for $N \le 2$ and $(\varphi(N) / 2)\psi(N)$ for $N \ge 3$. -/
theorem Gamma1_withCenter_index (N : ℕ) :
    (Gamma1 N).withCenter.index =
      if N ≤ 2 then Nat.totient N * N.dedekindPsi else (Nat.totient N / 2) * N.dedekindPsi := by
  split_ifs with hN
  · exact Gamma1_withCenter_index_of_le_two hN
  · exact Gamma1_withCenter_index_of_three_le (by omega)

/-- For $N \le 2$, $[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma(N)] = N \varphi(N)\psi(N)$ (vanishing
at $N = 0$ and unmodified by $-I \in \Gamma(N)$ at $N \in \{1, 2\}$). -/
theorem Gamma_withCenter_index_of_le_two {N : ℕ} (hN : N ≤ 2) :
    (Gamma N).withCenter.index = N * Nat.totient N * N.dedekindPsi := by
  interval_cases N
  · have h0 := Subgroup.relIndex_mul_index (withCenter_le_Gamma0 (Gamma_le_Gamma0 0))
    simpa [Gamma0_zero_index] using h0.symm
  · rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_Gamma_iff.mpr (one_dvd 2)), Gamma_index]
  · rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_Gamma_iff.mpr dvd_rfl), Gamma_index]

/-- For $N \ge 3$, $-I \notin \Gamma(N)$, so
$2 [\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma(N)] = N \varphi(N)\psi(N)$. -/
theorem two_mul_Gamma_withCenter_index {N : ℕ} (hN : 3 ≤ N) :
    2 * (Gamma N).withCenter.index = N * Nat.totient N * N.dedekindPsi := by
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma N := fun h ↦ by
    have := Nat.le_of_dvd two_pos (neg_one_mem_Gamma_iff_congruence_index.mp h)
    omega
  rw [← (Gamma N).index_eq_two_mul_index_withCenter
      (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)) hneg
      (fun _ ↦ mem_center_iff_eq_one_or_eq_neg_one.mp),
    Gamma_index]

/-- For $N \ge 3$, $\varphi(N)$ is even and
$[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma(N)] = N (\varphi(N) / 2) \psi(N)$. -/
theorem Gamma_withCenter_index_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (Gamma N).withCenter.index = N * (Nat.totient N / 2) * N.dedekindPsi := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.totient_even hN)
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_Gamma_withCenter_index hN, hk, Nat.mul_div_cancel_left _ two_pos]
  ring

/-- Exact projective index formula for $\Gamma(N)$ across all levels $N \in \mathbb{N}$:
$N \varphi(N)\psi(N)$ for $N \le 2$ and $N (\varphi(N) / 2)\psi(N)$ for $N \ge 3$. -/
theorem Gamma_withCenter_index (N : ℕ) :
    (Gamma N).withCenter.index =
      if N ≤ 2 then N * Nat.totient N * N.dedekindPsi
      else N * (Nat.totient N / 2) * N.dedekindPsi := by
  split_ifs with hN
  · exact Gamma_withCenter_index_of_le_two hN
  · exact Gamma_withCenter_index_of_three_le (by omega)

end CongruenceSubgroup

/-! ### Analytic covering degrees across modular curve towers -/

namespace Subgroup

/-- General tower degree identity for compactified modular curves: for any subgroup inclusion
$H' \le H \le \mathrm{SL}_2(\mathbb{Z})$ with $H'$ of finite index in $\mathrm{SL}_2(\mathbb{Z})$
(so $H$ also has finite index), the analytic degree of the induced holomorphic covering
$X(H') \to X(H)$ multiplied by $[\mathrm{SL}_2(\mathbb{Z}) : \pm H]$ equals
$[\mathrm{SL}_2(\mathbb{Z}) : \pm H']$. -/
theorem degree_compactifiedQuotientMap_mul_withCenter_index
    {H' H : Subgroup SL(2, ℤ)} (h : H' ≤ H) [H'.FiniteIndex] :
    degree (compactifiedQuotientMap (Subgroup.map_mono h :
      H'.map sl2zToPSL2R ≤ H.map sl2zToPSL2R)) * H.withCenter.index = H'.withCenter.index := by
  have : (H'.map sl2zToPSL2R).IsFiniteRelIndex (H.map sl2zToPSL2R) :=
    Subgroup.IsFiniteRelIndex.map sl2zToPSL2R Subgroup.isFiniteRelIndex_of_finiteIndex
  rw [degree_compactifiedQuotientMap, ← relIndex, relIndex_map_map, sl2zToPSL2R_ker,
    ← withCenter_def, ← withCenter_def]
  exact relIndex_mul_index (withCenter_le_iff.mpr ⟨h.trans H.le_withCenter, H.center_le_withCenter⟩)

end Subgroup

namespace CongruenceSubgroup

private lemma totient_eq_one_of_pos_of_le_two {N : ℕ} (hpos : 0 < N) (hN : N ≤ 2) :
    N.totient = 1 := by
  interval_cases N
  · exact Nat.totient_one
  · exact Nat.totient_two

/-- At every positive level $N$, the holomorphic modular covering $X_0(N) \to X(1)$ has analytic
degree $\psi(N)$. -/
theorem degree_compactifiedQuotientMap_Gamma0_eq_dedekindPsi (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) = N.dedekindPsi :=
  degree_compactifiedQuotientMap_Gamma0 N

/-- For $N \in \{1, 2\}$, $-I \in \Gamma_1(N)$ and $\varphi(N) = 1$, so the covering
$X_1(N) \to X_0(N)$ has analytic degree $1$. -/
theorem degree_compactifiedQuotientMap_Gamma1_to_Gamma0_of_le_two
    {N : ℕ} [NeZero N] (hN : N ≤ 2) :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma0 N) :
        (Gamma1 N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) = 1 := by
  have hpos : 0 < N.dedekindPsi := Nat.dedekindPsi_pos (NeZero.pos N)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← Gamma0_withCenter_index N,
    Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma1_le_Gamma0 N),
    Gamma1_withCenter_index_of_le_two hN, Gamma0_withCenter_index N,
    totient_eq_one_of_pos_of_le_two (NeZero.pos N) hN]

/-- For $N \ge 3$, twice the analytic degree of the covering $X_1(N) \to X_0(N)$ equals
$\varphi(N)$. -/
theorem two_mul_degree_compactifiedQuotientMap_Gamma1_to_Gamma0
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    2 * degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma0 N) :
        (Gamma1 N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) = Nat.totient N := by
  have hpos : 0 < N.dedekindPsi := Nat.dedekindPsi_pos (NeZero.pos N)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [mul_assoc, ← Gamma0_withCenter_index N,
    Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma1_le_Gamma0 N),
    two_mul_Gamma1_withCenter_index hN, Gamma0_withCenter_index N]

/-- For $N \ge 3$, the holomorphic covering $X_1(N) \to X_0(N)$ has analytic degree
$\varphi(N) / 2$. -/
theorem degree_compactifiedQuotientMap_Gamma1_to_Gamma0_of_three_le
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma0 N) :
        (Gamma1 N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) = Nat.totient N / 2 :=
  Nat.eq_div_of_mul_eq_right two_ne_zero
    (two_mul_degree_compactifiedQuotientMap_Gamma1_to_Gamma0 hN)

/-- Analytic degree of the vertical covering $X_1(N) \to X_0(N)$ at any positive level $N$:
$1$ for $N \le 2$ and $\varphi(N) / 2$ for $N \ge 3$. -/
theorem degree_compactifiedQuotientMap_Gamma1_to_Gamma0 (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma0 N) :
        (Gamma1 N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) =
      if N ≤ 2 then 1 else Nat.totient N / 2 := by
  split_ifs with hN
  · exact degree_compactifiedQuotientMap_Gamma1_to_Gamma0_of_le_two hN
  · exact degree_compactifiedQuotientMap_Gamma1_to_Gamma0_of_three_le (by omega)

/-- Analytic degree of the vertical covering $X(N) \to X_1(N)$: unconditionally equal to $N$ at
every positive level $N \ge 1$ (for $N \in \{1, 2\}$, both $\Gamma(N)$ and $\Gamma_1(N)$ contain
$-I$, while for $N \ge 3$ neither contains $-I$). -/
theorem degree_compactifiedQuotientMap_Gamma_to_Gamma1 (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma_le_Gamma1 N) :
        (Gamma N).map sl2zToPSL2R ≤ (Gamma1 N).map sl2zToPSL2R)) = N := by
  have hpos : 0 < (Gamma1 N).withCenter.index :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma_le_Gamma1 N)]
  by_cases hN : N ≤ 2
  · rw [Gamma_withCenter_index_of_le_two hN, Gamma1_withCenter_index_of_le_two hN, mul_assoc]
  · have hN3 : 3 ≤ N := by omega
    rw [Gamma_withCenter_index_of_three_le hN3, Gamma1_withCenter_index_of_three_le hN3, mul_assoc]

/-- Analytic degree of the composite vertical covering $X(N) \to X_0(N)$ at any positive level $N$:
$N$ for $N \le 2$ and $N (\varphi(N) / 2)$ for $N \ge 3$. -/
theorem degree_compactifiedQuotientMap_Gamma_to_Gamma0 (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma_le_Gamma0 N) :
        (Gamma N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) =
      if N ≤ 2 then N else N * (Nat.totient N / 2) := by
  have hpos : 0 < N.dedekindPsi := Nat.dedekindPsi_pos (NeZero.pos N)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← Gamma0_withCenter_index N,
    Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma_le_Gamma0 N),
    Gamma0_withCenter_index N]
  split_ifs with hN
  · rw [Gamma_withCenter_index_of_le_two hN, totient_eq_one_of_pos_of_le_two (NeZero.pos N) hN,
      mul_one]
  · rw [Gamma_withCenter_index_of_three_le (by omega)]

/-- For $N \ge 3$, twice the analytic degree of the vertical covering $X(N) \to X_0(N)$ equals
$N \varphi(N)$. -/
theorem two_mul_degree_compactifiedQuotientMap_Gamma_to_Gamma0
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    2 * degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma_le_Gamma0 N) :
        (Gamma N).map sl2zToPSL2R ≤ (Gamma0 N).map sl2zToPSL2R)) = N * Nat.totient N := by
  have hpos : 0 < N.dedekindPsi := Nat.dedekindPsi_pos (NeZero.pos N)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [mul_assoc, ← Gamma0_withCenter_index N,
    Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma_le_Gamma0 N),
    two_mul_Gamma_withCenter_index hN, Gamma0_withCenter_index N]

/-- Analytic degree of the full-level modular covering $X(N) \to X(1)$ at any positive level $N$:
$N \varphi(N)\psi(N)$ for $N \le 2$ and $N (\varphi(N) / 2)\psi(N)$ for $N \ge 3$. -/
theorem degree_compactifiedQuotientMap_Gamma (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) =
      if N ≤ 2 then N * Nat.totient N * N.dedekindPsi
      else N * (Nat.totient N / 2) * N.dedekindPsi := by
  rw [Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R, Gamma_withCenter_index]

/-- For $N \ge 3$, twice the analytic degree of $X(N) \to X(1)$ equals $N \varphi(N)\psi(N)$. -/
theorem two_mul_degree_compactifiedQuotientMap_Gamma {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    2 * degree (Subgroup.compactifiedQuotientMap
      (Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) =
      N * Nat.totient N * N.dedekindPsi := by
  rw [Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R, two_mul_Gamma_withCenter_index hN]

/-- Analytic degree of $X_1(N) \to X(1)$ at any positive level $N$: $\varphi(N)\psi(N)$ for
$N \le 2$ and $(\varphi(N) / 2)\psi(N)$ for $N \ge 3$. -/
theorem degree_compactifiedQuotientMap_Gamma1 (N : ℕ) [NeZero N] :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma1 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) =
      if N ≤ 2 then Nat.totient N * N.dedekindPsi else (Nat.totient N / 2) * N.dedekindPsi := by
  rw [Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R, Gamma1_withCenter_index]

/-- Horizontal level-divisibility covering degree for $X_0$: whenever $M \mid N$ ($N \ge 1$,
which forces $M \ge 1$),
$\deg(X_0(N) \to X_0(M)) \cdot \psi(M) = \psi(N)$. -/
theorem degree_compactifiedQuotientMap_Gamma0_of_dvd {M N : ℕ} [NeZero N]
    (h : M ∣ N) :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd h) :
        (Gamma0 N).map sl2zToPSL2R ≤ (Gamma0 M).map sl2zToPSL2R)) * M.dedekindPsi =
      N.dedekindPsi := by
  rw [← Gamma0_withCenter_index M, ← Gamma0_withCenter_index N,
    Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index (Gamma0_le_Gamma0_of_dvd h)]

/-- Horizontal level-divisibility covering degree for $X_1$: whenever $M \mid N$ and $3 \le M$
($N \ge 1$), $\deg(X_1(N) \to X_1(M)) \cdot (\varphi(M)\psi(M)) = \varphi(N)\psi(N)$. -/
theorem degree_compactifiedQuotientMap_Gamma1_of_dvd {M N : ℕ} [NeZero N]
    (h : M ∣ N) (hM : 3 ≤ M) :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h) :
        (Gamma1 N).map sl2zToPSL2R ≤ (Gamma1 M).map sl2zToPSL2R)) *
        (Nat.totient M * M.dedekindPsi) = Nat.totient N * N.dedekindPsi := by
  have hN : 3 ≤ N := hM.trans (Nat.le_of_dvd (NeZero.pos N) h)
  calc
    degree (Subgroup.compactifiedQuotientMap
        (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h) :
          (Gamma1 N).map sl2zToPSL2R ≤ (Gamma1 M).map sl2zToPSL2R)) *
        (M.totient * M.dedekindPsi)
        = degree (Subgroup.compactifiedQuotientMap
            (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h) :
              (Gamma1 N).map sl2zToPSL2R ≤ (Gamma1 M).map sl2zToPSL2R)) *
            (2 * (Gamma1 M).withCenter.index) := by
          rw [two_mul_Gamma1_withCenter_index hM]
    _ = 2 * (degree (Subgroup.compactifiedQuotientMap
          (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd h) :
            (Gamma1 N).map sl2zToPSL2R ≤ (Gamma1 M).map sl2zToPSL2R)) *
          (Gamma1 M).withCenter.index) := by ring
    _ = 2 * (Gamma1 N).withCenter.index := by
          rw [Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index
            (Gamma1_le_Gamma1_of_dvd h)]
    _ = N.totient * N.dedekindPsi := two_mul_Gamma1_withCenter_index hN

/-- Horizontal level-divisibility covering degree for $X(N)$: whenever $M \mid N$ and $3 \le M$
($N \ge 1$), $\deg(X(N) \to X(M)) \cdot (M \varphi(M)\psi(M)) = N \varphi(N)\psi(N)$. -/
theorem degree_compactifiedQuotientMap_Gamma_of_dvd {M N : ℕ} [NeZero N]
    (h : M ∣ N) (hM : 3 ≤ M) :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h) :
        (Gamma N).map sl2zToPSL2R ≤ (Gamma M).map sl2zToPSL2R)) *
        (M * Nat.totient M * M.dedekindPsi) = N * Nat.totient N * N.dedekindPsi := by
  have hN : 3 ≤ N := hM.trans (Nat.le_of_dvd (NeZero.pos N) h)
  calc
    degree (Subgroup.compactifiedQuotientMap
        (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h) :
          (Gamma N).map sl2zToPSL2R ≤ (Gamma M).map sl2zToPSL2R)) *
        (M * M.totient * M.dedekindPsi)
        = degree (Subgroup.compactifiedQuotientMap
            (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h) :
              (Gamma N).map sl2zToPSL2R ≤ (Gamma M).map sl2zToPSL2R)) *
            (2 * (Gamma M).withCenter.index) := by
          rw [two_mul_Gamma_withCenter_index hM]
    _ = 2 * (degree (Subgroup.compactifiedQuotientMap
          (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h) :
            (Gamma N).map sl2zToPSL2R ≤ (Gamma M).map sl2zToPSL2R)) *
          (Gamma M).withCenter.index) := by ring
    _ = 2 * (Gamma N).withCenter.index := by
          rw [Subgroup.degree_compactifiedQuotientMap_mul_withCenter_index
            (Gamma_le_Gamma_of_dvd h)]
    _ = N * N.totient * N.dedekindPsi := two_mul_Gamma_withCenter_index hN

/-! ### Concrete evaluations and non-vacuity witnesses -/

private lemma totient_six : (6 : ℕ).totient = 2 := by
  have h6 : (6 : ℕ) = 2 * 3 := rfl
  rw [h6, Nat.totient_mul (by decide), Nat.totient_two, Nat.totient_prime Nat.prime_three]

/-- Concrete evaluation $|\mathrm{SL}_2(\mathbb{Z} / 2\mathbb{Z})| = 6$. -/
theorem natCard_specialLinearGroup_fin_two_zmod_two :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  rw [natCard_specialLinearGroup_fin_two_zmod, Nat.totient_two, Nat.dedekindPsi_two]

/-- Concrete evaluation $|\mathrm{SL}_2(\mathbb{Z} / 3\mathbb{Z})| = 24$. -/
theorem natCard_specialLinearGroup_fin_two_zmod_three :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [natCard_specialLinearGroup_fin_two_zmod, Nat.totient_prime Nat.prime_three,
    Nat.dedekindPsi_three]

/-- Concrete evaluation $|\mathrm{SL}_2(\mathbb{Z} / 5\mathbb{Z})| = 120$. -/
theorem natCard_specialLinearGroup_fin_two_zmod_five :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  rw [natCard_specialLinearGroup_fin_two_zmod, Nat.totient_prime (by decide),
    Nat.dedekindPsi_five]

/-- Concrete composite-level evaluation $|\mathrm{SL}_2(\mathbb{Z} / 6\mathbb{Z})| = 144$. -/
theorem natCard_specialLinearGroup_fin_two_zmod_six :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 6)) = 144 := by
  rw [natCard_specialLinearGroup_fin_two_zmod, totient_six, Nat.dedekindPsi_six]

/-- Concrete composite-level evaluation $|\mathrm{GL}_2(\mathbb{Z} / 6\mathbb{Z})| = 288$. -/
theorem natCard_generalLinearGroup_fin_two_zmod_six :
    Nat.card (GL (Fin 2) (ZMod 6)) = 288 := by
  rw [natCard_generalLinearGroup_fin_two_zmod, totient_six, Nat.dedekindPsi_six]
  rfl

/-- Concrete projective-index evaluation $[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma(6)] = 72$
(the order of $\mathrm{PSL}_2(\mathbb{Z} / 6\mathbb{Z})$ and degree of $X(6) \to X(1)$). -/
theorem Gamma_withCenter_index_six : (Gamma 6).withCenter.index = 72 := by
  rw [Gamma_withCenter_index_of_three_le (by decide), totient_six, Nat.dedekindPsi_six]

/-- Positive center-membership witness at level $2$: $-I \in \Gamma(2)$, whereas $-I \notin
\Gamma(3)$. -/
theorem neg_one_mem_Gamma_two_and_notMem_Gamma_three :
    (-1 : SL(2, ℤ)) ∈ Gamma 2 ∧ (-1 : SL(2, ℤ)) ∉ Gamma 3 :=
  ⟨neg_one_mem_Gamma_iff_congruence_index.mpr dvd_rfl,
    fun h ↦ absurd (neg_one_mem_Gamma_iff_congruence_index.mp h) (by decide)⟩

/-- Concrete covering-degree evaluation $\deg(X_1(5) \to X_0(5)) = 2$. -/
theorem degree_compactifiedQuotientMap_Gamma1_to_Gamma0_five :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma0 5) :
        (Gamma1 5).map sl2zToPSL2R ≤ (Gamma0 5).map sl2zToPSL2R)) = 2 := by
  rw [degree_compactifiedQuotientMap_Gamma1_to_Gamma0_of_three_le (by decide),
    Nat.totient_prime (by decide)]

/-- Concrete horizontal covering-degree evaluation $\deg(X_0(6) \to X_0(2)) = 4$. -/
theorem degree_compactifiedQuotientMap_Gamma0_six_to_two :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by decide : 2 ∣ 6)) :
        (Gamma0 6).map sl2zToPSL2R ≤ (Gamma0 2).map sl2zToPSL2R)) = 4 := by
  have h := degree_compactifiedQuotientMap_Gamma0_of_dvd (M := 2) (N := 6) (by decide)
  rw [Nat.dedekindPsi_two, Nat.dedekindPsi_six] at h
  omega

/-- Concrete horizontal covering-degree evaluation $\deg(X_1(6) \to X_1(3)) = 3$. -/
theorem degree_compactifiedQuotientMap_Gamma1_six_to_three :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd (by decide : 3 ∣ 6)) :
        (Gamma1 6).map sl2zToPSL2R ≤ (Gamma1 3).map sl2zToPSL2R)) = 3 := by
  have h := degree_compactifiedQuotientMap_Gamma1_of_dvd (M := 3) (N := 6) (by decide) (by decide)
  rw [Nat.totient_prime Nat.prime_three, Nat.dedekindPsi_three, totient_six,
    Nat.dedekindPsi_six] at h
  omega

/-- Concrete horizontal covering-degree evaluation $\deg(X(6) \to X(3)) = 6$. -/
theorem degree_compactifiedQuotientMap_Gamma_six_to_three :
    degree (Subgroup.compactifiedQuotientMap
      (Subgroup.map_mono (Gamma_le_Gamma_of_dvd (by decide : 3 ∣ 6)) :
        (Gamma 6).map sl2zToPSL2R ≤ (Gamma 3).map sl2zToPSL2R)) = 6 := by
  have h := degree_compactifiedQuotientMap_Gamma_of_dvd (M := 3) (N := 6) (by decide) (by decide)
  rw [Nat.totient_prime Nat.prime_three, Nat.dedekindPsi_three, totient_six,
    Nat.dedekindPsi_six] at h
  omega

end CongruenceSubgroup

end
