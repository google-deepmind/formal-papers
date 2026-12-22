module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Power Residue Symbols in Polynomial Rings and Polynomial Reciprocity

This module develops the theory of $d$-th power residue symbols in univariate polynomial rings
$F[X]$ over a finite field $F$ of cardinality $q = |F|$ for divisors $d \mid (q - 1)$, culminating
in the Schmidt–Carlitz resultant formula, the general $d$-th power reciprocity law, and the
Dedekind–Artin quadratic reciprocity law.

1. **Residue fields and $d$-th roots of unity modulo monic irreducibles**:
   using the $R$-algebra equivalence $(R[X] \mathbin{/} (B)) \simeq_R \mathrm{AdjoinRoot}(B)$
   (`Polynomial.quotientSpanAlgEquivAdjoinRoot` from `TauCeti.RingTheory.AdjoinRoot.Basic`), we
   establish the cardinality formula $|R[X] \mathbin{/} (B)| = |R|^{\deg(B)}$ for monic $B$, prove
   that $F \hookrightarrow F[X] \mathbin{/} (P)$ induces a group isomorphism
   $\mu_d(F) \xrightarrow{\sim} \mu_d(F[X] \mathbin{/} (P))$ of order $d$ for monic irreducible $P$,
   and deduce unique lifting of $(f \bmod P)^{(q^{\deg(P)} - 1) / d}$ to $\mu_d(F)$ when
   $P \nmid f$.
2. **Prime and general monic polynomial $d$-th power residue symbols**:
   we define `Polynomial.primePowerResidueSym` at monic irreducibles via unique root-of-unity
   congruence lifting (with value $0$ on multiples of $P$) and extend multiplicatively along monic
   irreducible factorizations to `Polynomial.powerResidueSym` for arbitrary monic moduli
   $B \in F[X]$.
3. **Congruence invariance, Euler's criterion, and complete bimultiplicativity**:
   we prove congruence invariance modulo $B$, the vanishing characterization via coprimality, the
   $d$-th root of unity law on coprime inputs, Euler's criterion characterizing $d$-th power
   residues modulo monic irreducibles, complete bimultiplicativity in both arguments, and closed
   evaluations for constant numerators $C(c)$ and linear moduli $X - C(a)$.
4. **Sylvester resultants, the Schmidt–Carlitz formula, and polynomial reciprocity**:
   bridging `AdjoinRoot.norm_mk_eq_resultant` and finite-field algebra norms, we prove the
   Schmidt–Carlitz resultant identity
   $\left(\frac{f}{B}\right)_d = \mathrm{Res}(B, f)^{(q - 1) / d}$
   for every monic $B$ and arbitrary $f \in F[X]$, deduce the general $d$-th power reciprocity law
   and Dedekind–Artin quadratic reciprocity ($d = 2$, $2 \nmid q$), and exhibit concrete non-vacuity
   witnesses over $\mathbb{F}_3$, $\mathbb{F}_5$, and $\mathbb{F}_7$.

## Main declarations

- `Polynomial.natCard_quotient_span_of_monic`: $|R[X] \mathbin{/} (B)| = |R|^{\deg(B)}$ for monic
  $B \in R[X]$ over a finite commutative ring $R$.
- `Polynomial.rootsOfUnityQuotientEquiv`: multiplicative isomorphism
  $\mu_d(F) \simeq^* \mu_d(F[X] \mathbin{/} (P))$ for $d \mid (|F| - 1)$ and irreducible
  $P \in F[X]$.
- `Polynomial.existsUnique_pow_eq_one_and_dvd_pow_sub_C`: unique $\zeta \in F$ with $\zeta^d = 1$
  and $P \mid f^{(|F|^{\deg(P)} - 1) / d} - C(\zeta)$ when $P \nmid f$.
- `Polynomial.primePowerResidueSym`: $d$-th power residue symbol modulo a monic irreducible
  polynomial $P \in F[X]$.
- `Polynomial.powerResidueSym`: general $d$-th power residue symbol
  $\left(\frac{f}{B}\right)_d \in F$
  modulo a monic polynomial $B \in F[X]$.
- `Polynomial.powerResidueSym_eq_zero_iff`:
  $\left(\frac{f}{B}\right)_d = 0 \iff \neg\,\mathrm{IsCoprime}(f, B)$ for monic $B$.
- `Polynomial.primePowerResidueSym_eq_one_iff`: Euler's criterion modulo monic irreducible $P$:
  $\left(\frac{f}{P}\right)_d = 1$ iff $f \bmod P$ is a $d$-th power in $F[X] \mathbin{/} (P)$.
- `Polynomial.powerResidueSym_mul_left`, `Polynomial.powerResidueSym_mul_right`: complete
  bimultiplicativity of $\left(\frac{f}{B}\right)_d$.
- `Polynomial.powerResidueSym_C_left`, `Polynomial.powerResidueSym_X_sub_C_right`: evaluations at
  constant numerators and linear moduli.
- `Polynomial.norm_quotient_mk_eq_resultant`, `Polynomial.det_lmul_quotient_mk_eq_resultant`,
  `Polynomial.Monic.resultant_mul_left`: Sylvester resultant norm and determinant identities and
  monic left multiplicativity.
- `Polynomial.powerResidueSym_eq_resultant_pow`: Schmidt–Carlitz resultant formula
  $\left(\frac{f}{B}\right)_d = \mathrm{Res}(B, f)^{(|F| - 1) / d}$.
- `Polynomial.powerResidueSym_reciprocity`: general $d$-th power reciprocity law for monic
  $A, B \in F[X]$.
- `Polynomial.powerResidueSym_quadratic_reciprocity`: Dedekind–Artin quadratic reciprocity for
  $2 \nmid |F|$ and monic $A, B \in F[X]$.
-/

@[expose] public section

noncomputable section

namespace Polynomial

/-! ### Quotient-to-`AdjoinRoot` Bridge and Sylvester Resultant Identities -/

section QuotientAndResultant

variable {R : Type*} [CommRing R]

/-- `quotientSpanAlgEquivAdjoinRoot` commutes with `algebraMap R`. -/
theorem quotientSpanAlgEquivAdjoinRoot_algebraMap (B : R[X]) (c : R) :
    quotientSpanAlgEquivAdjoinRoot B (algebraMap R (R[X] ⧸ Ideal.span {B}) c) =
      algebraMap R (AdjoinRoot B) c := (quotientSpanAlgEquivAdjoinRoot B).commutes c

/-- `(quotientSpanAlgEquivAdjoinRoot B).symm` commutes with `algebraMap R`. -/
theorem quotientSpanAlgEquivAdjoinRoot_symm_algebraMap (B : R[X]) (c : R) :
    (quotientSpanAlgEquivAdjoinRoot B).symm (algebraMap R (AdjoinRoot B) c) =
      algebraMap R (R[X] ⧸ Ideal.span {B}) c := (quotientSpanAlgEquivAdjoinRoot B).symm.commutes c

/-- `(quotientSpanAlgEquivAdjoinRoot B).symm` sends `AdjoinRoot.of B c` to `algebraMap R _ c`. -/
@[simp] theorem quotientSpanAlgEquivAdjoinRoot_symm_of (B : R[X]) (c : R) :
    (quotientSpanAlgEquivAdjoinRoot B).symm (AdjoinRoot.of B c) =
      algebraMap R (R[X] ⧸ Ideal.span {B}) c := quotientSpanAlgEquivAdjoinRoot_symm_algebraMap B c

/-- Over any commutative ring $R$, the quotient $R[X] \mathbin{/} (B)$ modulo a monic polynomial
$B$ has `Nat.card` equal to $|R|^{\deg(B)}$. -/
theorem natCard_quotient_span_of_monic {B : R[X]} (hB : B.Monic) :
    Nat.card (R[X] ⧸ Ideal.span {B}) = Nat.card R ^ B.natDegree := by
  have e1 : (R[X] ⧸ Ideal.span {B}) ≃ AdjoinRoot B :=
    (quotientSpanAlgEquivAdjoinRoot B).toEquiv
  have e2 : AdjoinRoot B ≃ degreeLT R B.natDegree :=
    (AdjoinRoot.degreeLTEquiv hB).symm.toEquiv
  have e3 : degreeLT R B.natDegree ≃ (Fin B.natDegree → R) :=
    (Polynomial.degreeLTEquiv R B.natDegree).toEquiv
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_fun, Nat.card_fin]

/-- For monic $B \in R[X]$ and arbitrary $f \in R[X]$, the $R$-algebra norm of $f \bmod B$ in
$R[X] \mathbin{/} (B)$ equals the Sylvester resultant $\mathrm{Res}(B, f)$ at exact degrees
$(\deg(B), \deg(f))$. -/
theorem norm_quotient_mk_eq_resultant {B : R[X]} (hB : B.Monic) (f : R[X]) :
    Algebra.norm R (Ideal.Quotient.mk (Ideal.span {B}) f) = B.resultant f := by
  rw [← Algebra.norm_eq_of_algEquiv (quotientSpanAlgEquivAdjoinRoot B),
    quotientSpanAlgEquivAdjoinRoot_mk, AdjoinRoot.norm_mk_eq_resultant hB]

/-- For monic $B \in R[X]$ and arbitrary $f \in R[X]$, the determinant of $R$-linear multiplication
by $f \bmod B$ on $R[X] \mathbin{/} (B)$ equals the Sylvester resultant $\mathrm{Res}(B, f)$. -/
theorem det_lmul_quotient_mk_eq_resultant {B : R[X]} (hB : B.Monic) (f : R[X]) :
    LinearMap.det (Algebra.lmul R (R[X] ⧸ Ideal.span {B})
      (Ideal.Quotient.mk (Ideal.span {B}) f)) = B.resultant f := by
  rw [← Algebra.norm_apply, norm_quotient_mk_eq_resultant hB]

/-- Multiplicativity of the Sylvester resultant in a monic left argument: for monic
$B_1, B_2 \in R[X]$ and arbitrary $f \in R[X]$,
$\mathrm{Res}(B_1 B_2, f) = \mathrm{Res}(B_1, f) \cdot \mathrm{Res}(B_2, f)$. -/
theorem Monic.resultant_mul_left {B₁ B₂ : R[X]} (hB₁ : B₁.Monic) (hB₂ : B₂.Monic) (f : R[X]) :
    (B₁ * B₂).resultant f = B₁.resultant f * B₂.resultant f := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [hB₁.natDegree_mul hB₂]
    exact Polynomial.resultant_mul_left B₁ B₂ f f.natDegree le_rfl

end QuotientAndResultant

/-! ### Monic Factorization Induction Over Fields -/

section MonicFactorization

variable {K : Type*} [Field K]

/-- Induction principle for monic polynomials over a field via monic irreducible factors. -/
private lemma monic_induction {motive : K[X] → Prop} (h1 : motive 1)
    (hmul : ∀ {P B : K[X]}, P.Monic → Irreducible P → B.Monic → motive B → motive (P * B))
    {B : K[X]} (hB : B.Monic) : motive B := by
  classical
  have hprod : (UniqueFactorizationMonoid.normalizedFactors B).prod = B := by
    have h := leadingCoeff_mul_prod_normalizedFactors B
    rwa [hB.leadingCoeff, C_1, one_mul] at h
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors B, P.Monic ∧ Irreducible P := by
    intro P hP
    have hiff := (Polynomial.mem_normalizedFactors_iff hB.ne_zero).mp hP
    exact ⟨hiff.2.1, hiff.1⟩
  rw [← hprod]
  exact Multiset.induction_on (UniqueFactorizationMonoid.normalizedFactors B)
    (by simpa using h1)
    (fun P s ih hs ↦ by
      have hP := hs P (Multiset.mem_cons_self P s)
      have hs' : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q :=
        fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
      have hs_monic : s.prod.Monic := by
        simpa using monic_multiset_prod_of_monic s id (fun Q hQ ↦ (hs' Q hQ).1)
      rw [Multiset.prod_cons]
      exact hmul hP.1 hP.2 hs_monic (ih hs'))
    hmem

end MonicFactorization

/-! ### Roots of Unity Modulo Monic Irreducibles -/

section RootsOfUnityQuotient

variable {F : Type*} [Field F] [Finite F]

/-- Every divisor $d$ of $|F| - 1$ over a finite field $F$ satisfies $1 \le d$. -/
theorem pos_of_dvd_card_sub_one {d : ℕ} (hd : d ∣ Nat.card F - 1) : 1 ≤ d := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rcases eq_or_ne d 0 with rfl | hd0
  · have := Nat.eq_zero_of_zero_dvd hd
    omega
  · omega

/-- For every divisor $d$ of $|F| - 1$ over a finite field $F$, the quotient $(|F| - 1) / d$ is
strictly positive. -/
theorem div_pos_of_dvd_card_sub_one {d : ℕ} (hd : d ∣ Nat.card F - 1) :
    1 ≤ (Nat.card F - 1) / d := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (pos_of_dvd_card_sub_one hd)

private lemma geom_mul_div_eq_pow_sub_one_div {d : ℕ} (hd : d ∣ Nat.card F - 1) (k : ℕ) :
    ((Nat.card F ^ k - 1) / (Nat.card F - 1)) * ((Nat.card F - 1) / d) =
      (Nat.card F ^ k - 1) / d := by
  refine (Nat.div_eq_of_eq_mul_right (pos_of_dvd_card_sub_one hd) ?_).symm
  calc
    Nat.card F ^ k - 1
      = ((Nat.card F ^ k - 1) / (Nat.card F - 1)) * (Nat.card F - 1) :=
        (Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one (Nat.card F) k)).symm
    _ = ((Nat.card F ^ k - 1) / (Nat.card F - 1)) * (d * ((Nat.card F - 1) / d)) := by
        rw [Nat.mul_div_cancel' hd]
    _ = d * (((Nat.card F ^ k - 1) / (Nat.card F - 1)) * ((Nat.card F - 1) / d)) := by ring

/-- If $d \mid (|F| - 1)$ in a finite field $F$, then the group $\mu_d(F)$ of $d$-th roots of unity
in $F$ has exact order $d$. -/
theorem natCard_rootsOfUnity_eq {d : ℕ} (hd : d ∣ Nat.card F - 1) :
    Nat.card (rootsOfUnity d F) = d := by
  have hker : rootsOfUnity d F = (powMonoidHom d : Fˣ →* Fˣ).ker := by
    ext u
    simp [mem_rootsOfUnity]
  rw [hker, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right hd]

/-- For $d \mid (|F| - 1)$ and irreducible $P \in F[X]$, the constant-field embedding
$F \hookrightarrow F[X] \mathbin{/} (P)$ restricts to a multiplicative group isomorphism
$\mu_d(F) \simeq^* \mu_d(F[X] \mathbin{/} (P))$. -/
def rootsOfUnityQuotientEquiv {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPi : Irreducible P) :
    rootsOfUnity d F ≃* rootsOfUnity d (F[X] ⧸ Ideal.span {P}) :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap F (F[X] ⧸ Ideal.span {P})) d) <| by
    have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
    let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
    have hd0 : NeZero d := ⟨Nat.ne_of_gt (pos_of_dvd_card_sub_one hd)⟩
    refine Function.Injective.bijective_of_nat_card_le (fun x y hxy ↦ ?_) ?_
    · ext
      apply (algebraMap F (F[X] ⧸ Ideal.span {P})).injective
      simpa [restrictRootsOfUnity_coe_apply] using
        congrArg (fun z : rootsOfUnity d (F[X] ⧸ Ideal.span {P}) ↦
          ((z : (F[X] ⧸ Ideal.span {P})ˣ) : F[X] ⧸ Ideal.span {P})) hxy
    · rw [natCard_rootsOfUnity_eq hd]
      exact card_rootsOfUnity (F[X] ⧸ Ideal.span {P}) d

/-- The underlying quotient element of `rootsOfUnityQuotientEquiv hd hPi ζ` is
`algebraMap F _ ζ`. -/
@[simp]
theorem coe_rootsOfUnityQuotientEquiv_apply {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPi : Irreducible P) (ζ : rootsOfUnity d F) :
    ((rootsOfUnityQuotientEquiv hd hPi ζ : (F[X] ⧸ Ideal.span {P})ˣ) : F[X] ⧸ Ideal.span {P}) =
      algebraMap F (F[X] ⧸ Ideal.span {P}) ((ζ : Fˣ) : F) :=
  restrictRootsOfUnity_coe_apply _ ζ

/-- Lifting `η ∈ μ_d(F[X] / (P))` via `(rootsOfUnityQuotientEquiv hd hPi).symm` and mapping back
via `algebraMap` recovers `η`. -/
@[simp]
theorem algebraMap_coe_rootsOfUnityQuotientEquiv_symm_apply {d : ℕ} (hd : d ∣ Nat.card F - 1)
    {P : F[X]} (hPi : Irreducible P) (η : rootsOfUnity d (F[X] ⧸ Ideal.span {P})) :
    algebraMap F (F[X] ⧸ Ideal.span {P})
        (((rootsOfUnityQuotientEquiv hd hPi).symm η : Fˣ) : F) =
      ((η : (F[X] ⧸ Ideal.span {P})ˣ) : F[X] ⧸ Ideal.span {P}) := by
  rw [← coe_rootsOfUnityQuotientEquiv_apply hd hPi, MulEquiv.apply_symm_apply]

/-- If $d \mid (|F| - 1)$ and $P \in F[X]$ is irreducible, then $\mu_d(F[X] \mathbin{/} (P))$ has
exact cardinality $d$. -/
theorem natCard_rootsOfUnity_quotient_eq {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPi : Irreducible P) :
    Nat.card (rootsOfUnity d (F[X] ⧸ Ideal.span {P})) = d := by
  rw [← Nat.card_congr (rootsOfUnityQuotientEquiv hd hPi).toEquiv, natCard_rootsOfUnity_eq hd]

private lemma finite_quotient_of_monic {P : F[X]} (hPm : P.Monic) :
    Finite (F[X] ⧸ Ideal.span {P}) := by
  have hcard : Nat.card (F[X] ⧸ Ideal.span {P}) = Nat.card F ^ P.natDegree :=
    natCard_quotient_span_of_monic hPm
  have hpos : 0 < Nat.card (F[X] ⧸ Ideal.span {P}) := by
    rw [hcard]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ Nat.card_pos.ne')
  exact (Nat.card_pos_iff.mp hpos).2

private lemma pow_card_pow_sub_one_div_mem_rootsOfUnity {d : ℕ} (hd : d ∣ Nat.card F - 1)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) (u : (F[X] ⧸ Ideal.span {P})ˣ) :
    u ^ ((Nat.card F ^ P.natDegree - 1) / d) ∈ rootsOfUnity d (F[X] ⧸ Ideal.span {P}) := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hfin : Finite (F[X] ⧸ Ideal.span {P}) := finite_quotient_of_monic hPm
  have hdvd : d ∣ Nat.card F ^ P.natDegree - 1 :=
    dvd_trans hd (Nat.sub_one_dvd_pow_sub_one (Nat.card F) P.natDegree)
  rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel hdvd, ← natCard_quotient_span_of_monic hPm,
    ← Nat.card_units]
  exact pow_card_eq_one'

/-- Unique root-of-unity lift modulo a monic irreducible polynomial: for $d \mid (|F| - 1)$, monic
irreducible $P \in F[X]$, and $f \in F[X]$ with $P \nmid f$, there exists a unique $\zeta \in F$
such that $\zeta^d = 1$ and $P \mid f^{(|F|^{\deg(P)} - 1) / d} - C(\zeta)$. -/
theorem existsUnique_pow_eq_one_and_dvd_pow_sub_C {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    ∃! ζ : F, ζ ^ d = 1 ∧ P ∣ f ^ ((Nat.card F ^ P.natDegree - 1) / d) - C ζ := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hd0 : NeZero d := ⟨Nat.ne_of_gt (pos_of_dvd_card_sub_one hd)⟩
  have hmk_ne : Ideal.Quotient.mk (Ideal.span {P}) f ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let u : (F[X] ⧸ Ideal.span {P})ˣ := Units.mk0 _ hmk_ne
  let η : rootsOfUnity d (F[X] ⧸ Ideal.span {P}) :=
    ⟨u ^ ((Nat.card F ^ P.natDegree - 1) / d),
      pow_card_pow_sub_one_div_mem_rootsOfUnity hd hPm hPi u⟩
  let ζ₀ : rootsOfUnity d F := (rootsOfUnityQuotientEquiv hd hPi).symm η
  refine ⟨((ζ₀ : Fˣ) : F), ⟨?_, ?_⟩, fun ζ ⟨hζ1, hζ2⟩ ↦ ?_⟩
  · rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity d (ζ₀ : Fˣ)).mp ζ₀.property, Units.val_one]
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
      map_pow]
    have hC : Ideal.Quotient.mk (Ideal.span {P}) (C (((ζ₀ : Fˣ) : F))) =
        algebraMap F (F[X] ⧸ Ideal.span {P}) (((ζ₀ : Fˣ) : F)) := rfl
    rw [hC, algebraMap_coe_rootsOfUnityQuotientEquiv_symm_apply]
    rfl
  · let ζu : rootsOfUnity d F := rootsOfUnity.mkOfPowEq ζ hζ1
    have hval : ((ζu : Fˣ) : F) = ζ := by simp [ζu]
    have himg : rootsOfUnityQuotientEquiv hd hPi ζu = η := by
      ext
      rw [coe_rootsOfUnityQuotientEquiv_apply, hval]
      have hsub : Ideal.Quotient.mk (Ideal.span {P})
          (f ^ ((Nat.card F ^ P.natDegree - 1) / d) - C ζ) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hζ2)
      rw [map_sub, sub_eq_zero, map_pow] at hsub
      exact hsub.symm
    have heq : ζu = ζ₀ := by
      simpa [ζ₀] using congrArg (rootsOfUnityQuotientEquiv hd hPi).symm himg
    rw [← hval]
    exact congrArg (fun z : rootsOfUnity d F ↦ ((z : Fˣ) : F)) heq

end RootsOfUnityQuotient

/-! ### Prime and Monic Polynomial Power Residue Symbols -/

section Definitions

variable {F : Type*} [Field F] [Finite F]

/-- The $d$-th power residue symbol $\left(\frac{f}{P}\right)_d \in F$ modulo a monic irreducible
polynomial $P \in F[X]$. When $d \mid (|F| - 1)$ and $P$ is monic irreducible, it equals $0$ if
$P \mid f$, and otherwise equals the unique $\zeta \in F$ with $\zeta^d = 1$ satisfying
$P \mid f^{(|F|^{\deg(P)} - 1) / d} - C(\zeta)$ (defaulting to $1$ outside that domain). -/
def primePowerResidueSym (d : ℕ) (f P : F[X]) : F := by
  classical
  exact if hd : d ∣ Nat.card F - 1 then
    if hP : P.Monic ∧ Irreducible P then
      if hf : P ∣ f then 0
      else (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hP.1 hP.2 hf).choose
    else 1
  else 1

/-- Definitional unfolding of `primePowerResidueSym` when $d \mid (|F| - 1)$ and $P$ is monic
irreducible. -/
theorem primePowerResidueSym_def (d : ℕ) (f : F[X]) [DecidablePred (· ∣ f)] {P : F[X]}
    (hd : d ∣ Nat.card F - 1) (hPm : P.Monic) (hPi : Irreducible P) :
    primePowerResidueSym d f P =
      if hf : P ∣ f then 0
      else (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose := by
  by_cases hf : P ∣ f
  · simp [primePowerResidueSym, hd, hPm, hPi, hf]
  · simp [primePowerResidueSym, hd, hPm, hPi, hf]

/-- When $P \nmid f$, `primePowerResidueSym d f P` equals the unique root-of-unity lift. -/
theorem primePowerResidueSym_of_not_dvd {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    primePowerResidueSym d f P =
      (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose := by
  simp [primePowerResidueSym, hd, hPm, hPi, hf]

/-- When $P \mid f$, $\left(\frac{f}{P}\right)_d = 0$. -/
@[simp] theorem primePowerResidueSym_of_dvd (d : ℕ) {f P : F[X]} (hd : d ∣ Nat.card F - 1)
    (hPm : P.Monic) (hPi : Irreducible P) (hf : P ∣ f) : primePowerResidueSym d f P = 0 := by
  simp [primePowerResidueSym, hd, hPm, hPi, hf]

/-- When $P \nmid f$, $\left(\frac{f}{P}\right)_d^d = 1$ in $F$. -/
theorem primePowerResidueSym_pow_eq_one {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    primePowerResidueSym d f P ^ d = 1 := by
  rw [primePowerResidueSym_of_not_dvd hd hPm hPi hf]
  exact (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose_spec.1.1

/-- Defining congruence $P \mid f^{(|F|^{\deg(P)} - 1) / d} - C((f / P)_d)$ when $P \nmid f$. -/
theorem dvd_pow_sub_C_primePowerResidueSym {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    P ∣ f ^ ((Nat.card F ^ P.natDegree - 1) / d) - C (primePowerResidueSym d f P) := by
  rw [primePowerResidueSym_of_not_dvd hd hPm hPi hf]
  exact (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose_spec.1.2

/-- Defining characterization of `primePowerResidueSym`: for $d \mid (|F| - 1)$, monic irreducible
$P \in F[X]$, and $P \nmid f$, $\left(\frac{f}{P}\right)_d = \zeta$ iff $\zeta^d = 1$ and
$P \mid f^{(|F|^{\deg(P)} - 1) / d} - C(\zeta)$. -/
theorem primePowerResidueSym_eq_iff {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) {ζ : F} :
    primePowerResidueSym d f P = ζ ↔
      ζ ^ d = 1 ∧ P ∣ f ^ ((Nat.card F ^ P.natDegree - 1) / d) - C ζ := by
  constructor
  · rintro rfl
    exact ⟨primePowerResidueSym_pow_eq_one hd hPm hPi hf,
      dvd_pow_sub_C_primePowerResidueSym hd hPm hPi hf⟩
  · intro hζ
    have hdef : primePowerResidueSym d f P =
        (existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose := by
      simp [primePowerResidueSym, hd, hPm, hPi, hf]
    rw [hdef]
    exact ((existsUnique_pow_eq_one_and_dvd_pow_sub_C hd hPm hPi hf).choose_spec.2 ζ hζ).symm

/-- Image of `primePowerResidueSym d f P` in $F[X] \mathbin{/} (P)$ equals
$(f \bmod P)^{(|F|^{\deg(P)} - 1) / d}$. -/
theorem algebraMap_primePowerResidueSym {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    algebraMap F (F[X] ⧸ Ideal.span {P}) (primePowerResidueSym d f P) =
      (Ideal.Quotient.mk (Ideal.span {P}) f) ^ ((Nat.card F ^ P.natDegree - 1) / d) := by
  have hdvd := dvd_pow_sub_C_primePowerResidueSym hd hPm hPi hf
  have hq : Ideal.Quotient.mk (Ideal.span {P})
      (f ^ ((Nat.card F ^ P.natDegree - 1) / d) - C (primePowerResidueSym d f P)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  rw [map_sub, sub_eq_zero, map_pow] at hq
  exact hq.symm

/-- The general polynomial $d$-th power residue symbol $\left(\frac{f}{B}\right)_d \in F$ modulo a
monic polynomial $B \in F[X]$, defined as the product of $\left(\frac{f}{P_i}\right)_d$ over the
monic irreducible factors $P_i$ of $B$ with multiplicity (with empty product $1$ at $B = 1$). -/
def powerResidueSym (d : ℕ) (f B : F[X]) : F := by
  classical
  exact ((UniqueFactorizationMonoid.normalizedFactors B).map
    (fun P ↦ primePowerResidueSym d f P)).prod

/-- Definitional unfolding of `powerResidueSym` as the product over `normalizedFactors B`. -/
theorem powerResidueSym_def [DecidableEq F] (d : ℕ) (f B : F[X]) :
    powerResidueSym d f B =
      ((UniqueFactorizationMonoid.normalizedFactors B).map
        (fun P ↦ primePowerResidueSym d f P)).prod := by
  have hdec : ‹DecidableEq F› = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst hdec
  rfl

/-- Modulo $1$, $\left(\frac{f}{1}\right)_d = 1$. -/
@[simp] theorem powerResidueSym_one_right (d : ℕ) (f : F[X]) : powerResidueSym d f 1 = 1 := by
  classical simp [powerResidueSym]

/-- At a monic irreducible modulus $P$, `powerResidueSym` agrees with `primePowerResidueSym`. -/
@[simp] theorem powerResidueSym_of_irreducible (d : ℕ) (f : F[X]) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) :
    powerResidueSym d f P = primePowerResidueSym d f P := by
  classical
  simp only [powerResidueSym]
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self,
    Multiset.map_singleton, Multiset.prod_singleton]

/-- Multiplicativity of the polynomial $d$-th power residue symbol in its monic bottom argument:
$\left(\frac{f}{B_1 B_2}\right)_d = \left(\frac{f}{B_1}\right)_d \left(\frac{f}{B_2}\right)_d$. -/
theorem powerResidueSym_mul_right (d : ℕ) {B₁ B₂ : F[X]} (hB₁ : B₁.Monic) (hB₂ : B₂.Monic)
    (f : F[X]) :
    powerResidueSym d f (B₁ * B₂) = powerResidueSym d f B₁ * powerResidueSym d f B₂ := by
  classical
  simp only [powerResidueSym]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hB₁.ne_zero hB₂.ne_zero,
    Multiset.map_add, Multiset.prod_add]

/-- Power law in the monic bottom argument: $\left(\frac{f}{B^n}\right)_d =
\left(\frac{f}{B}\right)_d^n$. -/
theorem powerResidueSym_pow_right (d : ℕ) {B : F[X]} (hB : B.Monic) (f : F[X]) (n : ℕ) :
    powerResidueSym d f (B ^ n) = powerResidueSym d f B ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, powerResidueSym_one_right]
  | succ n ih => rw [pow_succ, powerResidueSym_mul_right d (hB.pow n) hB, ih, pow_succ]

end Definitions

/-! ### Congruence Invariance, Euler's Criterion, and Bimultiplicativity -/

section BasicProperties

variable {F : Type*} [Field F] [Finite F]

private lemma primePowerResidueSym_congr_of_dvd_sub {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f₁ f₂ : F[X]} (hcong : P ∣ f₁ - f₂) :
    primePowerResidueSym d f₁ P = primePowerResidueSym d f₂ P := by
  have hdvd_iff : P ∣ f₁ ↔ P ∣ f₂ := by
    constructor
    · intro h1
      have := dvd_sub h1 hcong
      rwa [sub_sub_cancel] at this
    · intro h2
      have := dvd_add hcong h2
      rwa [sub_add_cancel] at this
  by_cases hf₁ : P ∣ f₁
  · rw [primePowerResidueSym_of_dvd d hd hPm hPi hf₁,
      primePowerResidueSym_of_dvd d hd hPm hPi (hdvd_iff.mp hf₁)]
  · have hf₂ : ¬ P ∣ f₂ := fun h ↦ hf₁ (hdvd_iff.mpr h)
    rw [primePowerResidueSym_eq_iff hd hPm hPi hf₁]
    refine ⟨primePowerResidueSym_pow_eq_one hd hPm hPi hf₂, ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
      map_pow]
    have hmk_eq : Ideal.Quotient.mk (Ideal.span {P}) f₁ = Ideal.Quotient.mk (Ideal.span {P}) f₂ :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hcong)
    rw [hmk_eq]
    exact (algebraMap_primePowerResidueSym hd hPm hPi hf₂).symm

/-- Congruence invariance of the polynomial $d$-th power residue symbol: if $B$ is monic and
$B \mid (f_1 - f_2)$, then $\left(\frac{f_1}{B}\right)_d = \left(\frac{f_2}{B}\right)_d$. -/
theorem powerResidueSym_congr_of_dvd_sub {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) {f₁ f₂ : F[X]} (hcong : B ∣ f₁ - f₂) :
    powerResidueSym d f₁ B = powerResidueSym d f₂ B := by
  refine monic_induction (motive := fun B ↦ B ∣ f₁ - f₂ →
    powerResidueSym d f₁ B = powerResidueSym d f₂ B) ?_ ?_ hB hcong
  · intro _
    rw [powerResidueSym_one_right, powerResidueSym_one_right]
  · intro P B' hPm hPi hB' ih hdvd
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_mul_right d hPm hB',
      powerResidueSym_of_irreducible d f₁ hPm hPi, powerResidueSym_of_irreducible d f₂ hPm hPi,
      primePowerResidueSym_congr_of_dvd_sub hd hPm hPi (dvd_of_mul_right_dvd hdvd),
      ih (dvd_of_mul_left_dvd hdvd)]

/-- Remainder invariance of the polynomial $d$-th power residue symbol modulo a monic polynomial
$B \in F[X]$. -/
theorem powerResidueSym_congr_of_modByMonic_eq {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) {f₁ f₂ : F[X]} (hmod : f₁ %ₘ B = f₂ %ₘ B) :
    powerResidueSym d f₁ B = powerResidueSym d f₂ B := by
  refine powerResidueSym_congr_of_dvd_sub hd hB ?_
  rw [← modByMonic_eq_zero_iff_dvd hB, sub_modByMonic, hmod, sub_self]

/-- Reduction modulo monic $B$ in the numerator leaves `powerResidueSym` unchanged. -/
@[simp]
theorem powerResidueSym_modByMonic {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) (f : F[X]) :
    powerResidueSym d (f %ₘ B) B = powerResidueSym d f B := by
  refine powerResidueSym_congr_of_dvd_sub hd hB ?_
  have hdiv : f %ₘ B + B * (f /ₘ B) = f := modByMonic_add_div f B
  have hsub : f %ₘ B - f = -(B * (f /ₘ B)) := by
    calc
      f %ₘ B - f = f %ₘ B - (f %ₘ B + B * (f /ₘ B)) := by rw [hdiv]
      _ = -(B * (f /ₘ B)) := by ring
  rw [hsub, dvd_neg]
  exact dvd_mul_right B (f /ₘ B)

private lemma primePowerResidueSym_ne_zero {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    primePowerResidueSym d f P ≠ 0 := by
  intro h0
  have hpow := primePowerResidueSym_pow_eq_one hd hPm hPi hf
  rw [h0, zero_pow (Nat.ne_of_gt (pos_of_dvd_card_sub_one hd))] at hpow
  exact zero_ne_one hpow

/-- Vanishing criterion for the polynomial $d$-th power residue symbol: for $d \mid (|F| - 1)$ and
monic $B \in F[X]$, $\left(\frac{f}{B}\right)_d = 0$ if and only if $f$ and $B$ are not coprime. -/
theorem powerResidueSym_eq_zero_iff {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) (f : F[X]) :
    powerResidueSym d f B = 0 ↔ ¬ IsCoprime f B := by
  refine monic_induction (motive := fun B ↦ powerResidueSym d f B = 0 ↔ ¬ IsCoprime f B) ?_ ?_ hB
  · simp [isCoprime_one_right]
  · intro P B' hPm hPi hB' ih
    have hcopP : ¬ IsCoprime f P ↔ P ∣ f := by
      rw [isCoprime_comm, hPi.coprime_iff_not_dvd, not_not]
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_of_irreducible d f hPm hPi,
      mul_eq_zero, ih, IsCoprime.mul_right_iff, not_and_or, hcopP]
    constructor
    · rintro (h0 | hnotcop)
      · left
        by_contra hf
        exact primePowerResidueSym_ne_zero hd hPm hPi hf h0
      · exact Or.inr hnotcop
    · rintro (hdvd | hnotcop)
      · exact Or.inl (primePowerResidueSym_of_dvd d hd hPm hPi hdvd)
      · exact Or.inr hnotcop

/-- Non-vanishing criterion for the polynomial $d$-th power residue symbol: for $d \mid (|F| - 1)$
and monic $B \in F[X]$, $\left(\frac{f}{B}\right)_d \ne 0$ iff $\mathrm{IsCoprime}(f, B)$. -/
theorem powerResidueSym_ne_zero_iff {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) (f : F[X]) :
    powerResidueSym d f B ≠ 0 ↔ IsCoprime f B := by
  rw [Ne, powerResidueSym_eq_zero_iff hd hB, not_not]

/-- Root-of-unity law: if $d \mid (|F| - 1)$, $B \in F[X]$ is monic, and $\mathrm{IsCoprime}(f, B)$,
then $\left(\frac{f}{B}\right)_d^d = 1$. -/
theorem powerResidueSym_pow_eq_one {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) {f : F[X]} (hcop : IsCoprime f B) :
    powerResidueSym d f B ^ d = 1 := by
  refine monic_induction (motive := fun B ↦ IsCoprime f B → powerResidueSym d f B ^ d = 1)
    ?_ ?_ hB hcop
  · intro _
    rw [powerResidueSym_one_right, one_pow]
  · intro P B' hPm hPi hB' ih hcop'
    rw [IsCoprime.mul_right_iff] at hcop'
    have hndvd : ¬ P ∣ f := (hPi.coprime_iff_not_dvd.mp hcop'.1.symm)
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_of_irreducible d f hPm hPi, mul_pow,
      primePowerResidueSym_pow_eq_one hd hPm hPi hndvd, ih hcop'.2, one_mul]

/-- **Euler's criterion modulo monic irreducibles**: for $d \mid (|F| - 1)$, monic irreducible
$P \in F[X]$, and $P \nmid f$, $\left(\frac{f}{P}\right)_d = 1$ if and only if the residue class of
$f$ in $F[X] \mathbin{/} (P)$ is a $d$-th power. -/
theorem primePowerResidueSym_eq_one_iff {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    primePowerResidueSym d f P = 1 ↔
      ∃ u : F[X] ⧸ Ideal.span {P}, u ^ d = Ideal.Quotient.mk (Ideal.span {P}) f := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hfin : Finite (F[X] ⧸ Ideal.span {P}) := finite_quotient_of_monic hPm
  have hcard : Nat.card (F[X] ⧸ Ideal.span {P}) = Nat.card F ^ P.natDegree :=
    natCard_quotient_span_of_monic hPm
  have hdvd : d ∣ Nat.card (F[X] ⧸ Ideal.span {P}) - 1 := by
    rw [hcard]
    exact dvd_trans hd (Nat.sub_one_dvd_pow_sub_one (Nat.card F) P.natDegree)
  have hmk_ne : Ideal.Quotient.mk (Ideal.span {P}) f ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hdvd hmk_ne, hcard,
    primePowerResidueSym_eq_iff hd hPm hPi hf, one_pow, C_1, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, sub_eq_zero]
  simp

/-- Polynomial congruence formulation of Euler's criterion modulo monic irreducible $P \in F[X]$:
for $P \nmid f$, $\left(\frac{f}{P}\right)_d = 1$ iff $P \mid (g^d - f)$ for some $g \in F[X]$. -/
theorem primePowerResidueSym_eq_one_iff_exists_dvd_pow_sub {d : ℕ} (hd : d ∣ Nat.card F - 1)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P) {f : F[X]} (hf : ¬ P ∣ f) :
    primePowerResidueSym d f P = 1 ↔ ∃ g : F[X], P ∣ g ^ d - f := by
  rw [primePowerResidueSym_eq_one_iff hd hPm hPi hf]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨g, ?_⟩
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hu,
      sub_self]
  · rintro ⟨g, hg⟩
    refine ⟨Ideal.Quotient.mk (Ideal.span {P}) g, ?_⟩
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg)
    rwa [map_sub, map_pow, sub_eq_zero] at hq

private lemma primePowerResidueSym_mul_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (f₁ f₂ : F[X]) :
    primePowerResidueSym d (f₁ * f₂) P =
      primePowerResidueSym d f₁ P * primePowerResidueSym d f₂ P := by
  by_cases hf₁ : P ∣ f₁
  · rw [primePowerResidueSym_of_dvd d hd hPm hPi hf₁,
      primePowerResidueSym_of_dvd d hd hPm hPi (dvd_mul_of_dvd_left hf₁ f₂), zero_mul]
  · by_cases hf₂ : P ∣ f₂
    · rw [primePowerResidueSym_of_dvd d hd hPm hPi hf₂,
        primePowerResidueSym_of_dvd d hd hPm hPi (dvd_mul_of_dvd_right hf₂ f₁), mul_zero]
    · have hf₁₂ : ¬ P ∣ f₁ * f₂ := fun h ↦
        (hPi.prime.dvd_or_dvd h).elim hf₁ hf₂
      rw [primePowerResidueSym_eq_iff hd hPm hPi hf₁₂]
      refine ⟨?_, ?_⟩
      · rw [mul_pow, primePowerResidueSym_pow_eq_one hd hPm hPi hf₁,
          primePowerResidueSym_pow_eq_one hd hPm hPi hf₂, one_mul]
      · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
          map_pow, map_mul, mul_pow]
        have hC : Ideal.Quotient.mk (Ideal.span {P})
            (C (primePowerResidueSym d f₁ P * primePowerResidueSym d f₂ P)) =
          algebraMap F (F[X] ⧸ Ideal.span {P}) (primePowerResidueSym d f₁ P) *
            algebraMap F (F[X] ⧸ Ideal.span {P}) (primePowerResidueSym d f₂ P) := by
          rw [C_mul, map_mul]; rfl
        rw [hC, algebraMap_primePowerResidueSym hd hPm hPi hf₁,
          algebraMap_primePowerResidueSym hd hPm hPi hf₂]

/-- Multiplicativity of the polynomial $d$-th power residue symbol in its top argument:
for $d \mid (|F| - 1)$ and monic $B \in F[X]$,
$\left(\frac{f_1 f_2}{B}\right)_d = \left(\frac{f_1}{B}\right)_d \left(\frac{f_2}{B}\right)_d$. -/
theorem powerResidueSym_mul_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]} (hB : B.Monic)
    (f₁ f₂ : F[X]) :
    powerResidueSym d (f₁ * f₂) B = powerResidueSym d f₁ B * powerResidueSym d f₂ B := by
  refine monic_induction (motive := fun B ↦
    powerResidueSym d (f₁ * f₂) B = powerResidueSym d f₁ B * powerResidueSym d f₂ B) ?_ ?_ hB
  · simp
  · intro P B' hPm hPi hB' ih
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_mul_right d hPm hB',
      powerResidueSym_mul_right d hPm hB', powerResidueSym_of_irreducible _ _ hPm hPi,
      powerResidueSym_of_irreducible _ _ hPm hPi, powerResidueSym_of_irreducible _ _ hPm hPi,
      primePowerResidueSym_mul_left hd hPm hPi f₁ f₂, ih]
    ring

/-- On numerator $1$, $\left(\frac{1}{B}\right)_d = 1$ for $d \mid (|F| - 1)$ and monic $B$. -/
@[simp]
theorem powerResidueSym_one_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]} (hB : B.Monic) :
    powerResidueSym d 1 B = 1 := by
  have h1 : powerResidueSym d (1 * 1) B = powerResidueSym d 1 B * powerResidueSym d 1 B :=
    powerResidueSym_mul_left hd hB 1 1
  rw [one_mul] at h1
  have hne : powerResidueSym d 1 B ≠ 0 :=
    (powerResidueSym_ne_zero_iff hd hB 1).mpr isCoprime_one_left
  exact mul_left_cancel₀ hne (by rw [← h1, mul_one])

/-- Power law in the top argument: $\left(\frac{f^n}{B}\right)_d =
\left(\frac{f}{B}\right)_d^n$ for $d \mid (|F| - 1)$ and monic $B$. -/
theorem powerResidueSym_pow_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]} (hB : B.Monic)
    (f : F[X]) (n : ℕ) :
    powerResidueSym d (f ^ n) B = powerResidueSym d f B ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, powerResidueSym_one_left hd hB]
  | succ m ihm => rw [pow_succ, powerResidueSym_mul_left hd hB, ihm, pow_succ]

/-- Evaluation of the polynomial $d$-th power residue symbol on a nonzero constant numerator
$C(c)$ ($c \in F^\times$): $\left(\frac{C(c)}{B}\right)_d = c^{\frac{|F| - 1}{d} \deg(B)}$. -/
theorem powerResidueSym_C_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]} (hB : B.Monic)
    {c : F} (hc : c ≠ 0) :
    powerResidueSym d (C c) B = c ^ (((Nat.card F - 1) / d) * B.natDegree) := by
  refine monic_induction (motive := fun B ↦
    powerResidueSym d (C c) B = c ^ (((Nat.card F - 1) / d) * B.natDegree)) ?_ ?_ hB
  · simp
  · intro P B' hPm hPi hB' ih
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_of_irreducible d (C c) hPm hPi, ih,
      hPm.natDegree_mul hB', mul_add, pow_add]
    congr 1
    have hndvd : ¬ P ∣ C c := fun hdvd ↦
      hPi.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr hc.isUnit))
    rw [primePowerResidueSym_eq_iff hd hPm hPi hndvd]
    let _ := Fintype.ofFinite F
    have hpow_q : ∀ j : ℕ, c ^ (Nat.card F ^ j) = c := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [pow_succ, pow_mul, ihj, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hgeom : c ^ ((Nat.card F ^ P.natDegree - 1) / (Nat.card F - 1)) = c ^ P.natDegree := by
      have hcard2 : 2 ≤ Nat.card F := Finite.one_lt_card
      rw [← Nat.geomSum_eq hcard2 P.natDegree, ← Finset.prod_pow_eq_pow_sum]
      trans ∏ _j ∈ Finset.range P.natDegree, c
      · exact Finset.prod_congr rfl fun j _ ↦ hpow_q j
      · simp
    have hexp : (Nat.card F ^ P.natDegree - 1) / d =
        ((Nat.card F ^ P.natDegree - 1) / (Nat.card F - 1)) * ((Nat.card F - 1) / d) :=
      (geom_mul_div_eq_pow_sub_one_div hd P.natDegree).symm
    refine ⟨?_, ?_⟩
    · rw [← pow_mul, mul_right_comm, Nat.div_mul_cancel hd, pow_mul, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one c hc, one_pow]
    · have hCpow : (C c) ^ ((Nat.card F ^ P.natDegree - 1) / d) =
          C (c ^ (((Nat.card F - 1) / d) * P.natDegree)) := by
        rw [← C_pow, hexp, pow_mul, hgeom, ← pow_mul, mul_comm P.natDegree]
      rw [hCpow, sub_self]
      exact dvd_zero P

/-- At $c = 0$, the constant-numerator formula $\left(\frac{0}{B}\right)_d =
0^{\frac{|F| - 1}{d} \deg(B)} = 0$ also holds whenever $B$ is monic of positive degree. -/
theorem powerResidueSym_C_zero_left {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]} (hB : B.Monic)
    (hdeg : 1 ≤ B.natDegree) :
    powerResidueSym d 0 B = (0 : F) ^ (((Nat.card F - 1) / d) * B.natDegree) := by
  have hnot_unit : ¬ IsUnit B := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hnot_cop : ¬ IsCoprime (0 : F[X]) B := by
    rwa [isCoprime_zero_left]
  have hexp_pos : 0 < ((Nat.card F - 1) / d) * B.natDegree :=
    Nat.mul_pos (div_pos_of_dvd_card_sub_one hd) hdeg
  rw [(powerResidueSym_eq_zero_iff hd hB 0).mpr hnot_cop, zero_pow hexp_pos.ne']

/-- Evaluation of the polynomial $d$-th power residue symbol modulo a linear polynomial
$X - C(a)$: $\left(\frac{f}{X - C(a)}\right)_d = f(a)^{(|F| - 1) / d}$. -/
theorem powerResidueSym_X_sub_C_right {d : ℕ} (hd : d ∣ Nat.card F - 1) (f : F[X]) (a : F) :
    powerResidueSym d f (X - C a) = (f.eval a) ^ ((Nat.card F - 1) / d) := by
  have hm : (X - C a).Monic := monic_X_sub_C a
  rw [← powerResidueSym_modByMonic hd hm f, modByMonic_X_sub_C_eq_C_eval]
  rcases eq_or_ne (f.eval a) 0 with h0 | hne
  · rw [h0, C_0, powerResidueSym_C_zero_left hd hm (by simp), natDegree_X_sub_C, mul_one]
  · rw [powerResidueSym_C_left hd hm hne, natDegree_X_sub_C, mul_one]

end BasicProperties

/-! ### The Schmidt–Carlitz Resultant Formula and Power Reciprocity -/

section Reciprocity

variable {F : Type*} [Field F] [Finite F]

private lemma primePowerResidueSym_eq_resultant_pow {d : ℕ} (hd : d ∣ Nat.card F - 1) {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) :
    primePowerResidueSym d f P = (P.resultant f) ^ ((Nat.card F - 1) / d) := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hPi
  let _ : Field (F[X] ⧸ Ideal.span {P}) := Ideal.Quotient.field (Ideal.span {P})
  have hcard : Nat.card (F[X] ⧸ Ideal.span {P}) = Nat.card F ^ P.natDegree :=
    natCard_quotient_span_of_monic hPm
  have hfin : Finite (F[X] ⧸ Ideal.span {P}) := finite_quotient_of_monic hPm
  let b := (AdjoinRoot.powerBasis' hPm).basis.map
    (quotientSpanAlgEquivAdjoinRoot P).symm.toLinearEquiv
  have hres : P.resultant f = Algebra.norm F (Ideal.Quotient.mk (Ideal.span {P}) f) :=
    (norm_quotient_mk_eq_resultant hPm f).symm
  by_cases hf : P ∣ f
  · rw [primePowerResidueSym_of_dvd d hd hPm hPi hf, hres]
    have hmk0 : Ideal.Quotient.mk (Ideal.span {P}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hf)
    rw [hmk0, (Algebra.norm_eq_zero_iff_of_basis b).mpr rfl,
      zero_pow (Nat.ne_of_gt (div_pos_of_dvd_card_sub_one hd))]
  · rw [primePowerResidueSym_eq_iff hd hPm hPi hf]
    have hmk_ne : Ideal.Quotient.mk (Ideal.span {P}) f ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hres_ne : P.resultant f ≠ 0 := by
      rw [hres]
      exact (Algebra.norm_ne_zero_iff_of_basis b).mpr hmk_ne
    constructor
    · rw [← pow_mul, Nat.div_mul_cancel hd]
      let _ := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one _ hres_ne
    · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
        map_pow]
      have hC : Ideal.Quotient.mk (Ideal.span {P})
          (C ((P.resultant f) ^ ((Nat.card F - 1) / d))) =
        algebraMap F (F[X] ⧸ Ideal.span {P}) ((P.resultant f) ^ ((Nat.card F - 1) / d)) := rfl
      rw [hC, map_pow, hres, FiniteField.algebraMap_norm_eq_pow, ← pow_mul, hcard]
      rw [geom_mul_div_eq_pow_sub_one_div hd P.natDegree]

/-- **Schmidt–Carlitz Resultant Formula**: for $d \mid (|F| - 1)$, every monic polynomial
$B \in F[X]$, and every polynomial $f \in F[X]$ (including $f = 0$ and non-coprime $f$),
$\left(\frac{f}{B}\right)_d = \mathrm{Res}(B, f)^{(|F| - 1) / d}$, where $\mathrm{Res}(B, f)$ is
the Sylvester resultant at exact degrees $(\deg(B), \deg(f))$. -/
theorem powerResidueSym_eq_resultant_pow {d : ℕ} (hd : d ∣ Nat.card F - 1) {B : F[X]}
    (hB : B.Monic) (f : F[X]) :
    powerResidueSym d f B = (B.resultant f) ^ ((Nat.card F - 1) / d) := by
  refine monic_induction (motive := fun B ↦
    powerResidueSym d f B = (B.resultant f) ^ ((Nat.card F - 1) / d)) ?_ ?_ hB
  · change powerResidueSym d f 1 = ((1 : F[X]).resultant f (1 : F[X]).natDegree f.natDegree) ^ _
    simp
  · intro P B' hPm hPi hB' ih
    rw [powerResidueSym_mul_right d hPm hB', powerResidueSym_of_irreducible d f hPm hPi,
      primePowerResidueSym_eq_resultant_pow hd hPm hPi f, ih, hPm.resultant_mul_left hB' f,
      mul_pow]

/-- **General $d$-th Power Reciprocity Law** in $F[X]$: for $d \mid (|F| - 1)$ and any two monic
polynomials $A, B \in F[X]$,
$\left(\frac{A}{B}\right)_d =
(-1)^{\frac{|F| - 1}{d} \deg(A) \deg(B)} \left(\frac{B}{A}\right)_d$. -/
theorem powerResidueSym_reciprocity {d : ℕ} (hd : d ∣ Nat.card F - 1) {A B : F[X]}
    (hA : A.Monic) (hB : B.Monic) :
    powerResidueSym d A B =
      (-1 : F) ^ (((Nat.card F - 1) / d) * A.natDegree * B.natDegree) *
        powerResidueSym d B A := by
  rw [powerResidueSym_eq_resultant_pow hd hB A, powerResidueSym_eq_resultant_pow hd hA B]
  change (B.resultant A B.natDegree A.natDegree) ^ ((Nat.card F - 1) / d) =
    (-1 : F) ^ (((Nat.card F - 1) / d) * A.natDegree * B.natDegree) *
      (A.resultant B A.natDegree B.natDegree) ^ ((Nat.card F - 1) / d)
  rw [Polynomial.resultant_comm B A B.natDegree A.natDegree, mul_pow, ← pow_mul]
  congr 2
  ring

/-- **Dedekind–Artin Quadratic Reciprocity Law** in $F[X]$ ($d = 2$, $2 \nmid |F|$): when
$2 \nmid |F|$, for any two monic polynomials $A, B \in F[X]$,
$\left(\frac{A}{B}\right)_2 =
(-1)^{\frac{|F| - 1}{2} \deg(A) \deg(B)} \left(\frac{B}{A}\right)_2$. -/
theorem powerResidueSym_quadratic_reciprocity (hq : ¬ 2 ∣ Nat.card F) {A B : F[X]}
    (hA : A.Monic) (hB : B.Monic) :
    powerResidueSym 2 A B =
      (-1 : F) ^ (((Nat.card F - 1) / 2) * A.natDegree * B.natDegree) *
        powerResidueSym 2 B A := by
  have hd : 2 ∣ Nat.card F - 1 := by omega
  exact powerResidueSym_reciprocity hd hA hB

/-- Dedekind–Artin quadratic reciprocity in $F[X]$ stated under $\mathrm{ringChar}(F) \ne 2$. -/
theorem powerResidueSym_quadratic_reciprocity_of_ringChar_ne_two (hchar : ringChar F ≠ 2)
    {A B : F[X]} (hA : A.Monic) (hB : B.Monic) :
    powerResidueSym 2 A B =
      (-1 : F) ^ (((Nat.card F - 1) / 2) * A.natDegree * B.natDegree) *
        powerResidueSym 2 B A := by
  let _ := Fintype.ofFinite F
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hq : ¬ 2 ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    omega
  exact powerResidueSym_quadratic_reciprocity hq hA hB

end Reciprocity

/-! ### Explicit Finite-Field Non-Vacuity and Sign-Flip Witnesses -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 3)` for finite-field witnesses over $\mathbb{F}_3$. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 5)` for finite-field witnesses over $\mathbb{F}_5$. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 7)` for finite-field witnesses over $\mathbb{F}_7$. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over $\mathbb{F}_3$ ($q = 3$, $(3 - 1) / 2 = 1$), $\left(\frac{X}{X - 1}\right)_2 = 1$. -/
theorem powerResidueSym_two_zmod_three_X_X_sub_one :
    powerResidueSym 2 (X : (ZMod 3)[X]) (X - 1) = (1 : ZMod 3) := by
  have hd : 2 ∣ Nat.card (ZMod 3) - 1 := by rw [Nat.card_zmod]
  have h1 : (X - 1 : (ZMod 3)[X]) = X - C 1 := by simp
  rw [h1, powerResidueSym_X_sub_C_right hd, Nat.card_zmod]
  simp

/-- Over $\mathbb{F}_3$ ($q = 3$, $(3 - 1) / 2 = 1$), $\left(\frac{X - 1}{X}\right)_2 = -1$. -/
theorem powerResidueSym_two_zmod_three_X_sub_one_X :
    powerResidueSym 2 (X - 1 : (ZMod 3)[X]) X = (-1 : ZMod 3) := by
  have hd : 2 ∣ Nat.card (ZMod 3) - 1 := by rw [Nat.card_zmod]
  have h0 : (X : (ZMod 3)[X]) = X - C 0 := by simp
  rw [h0, powerResidueSym_X_sub_C_right hd, Nat.card_zmod]
  simp

/-- Genuine quadratic reciprocity sign flip over $\mathbb{F}_3$: $A = X$ and $B = X - 1$ satisfy
$\left(\frac{X}{X - 1}\right)_2 = 1 \ne -1 = \left(\frac{X - 1}{X}\right)_2$. -/
theorem powerResidueSym_two_zmod_three_asymmetric :
    powerResidueSym 2 (X : (ZMod 3)[X]) (X - 1) = 1 ∧
      powerResidueSym 2 (X - 1 : (ZMod 3)[X]) X = -1 ∧
      powerResidueSym 2 (X : (ZMod 3)[X]) (X - 1) ≠
        powerResidueSym 2 (X - 1 : (ZMod 3)[X]) X := by
  rw [powerResidueSym_two_zmod_three_X_X_sub_one, powerResidueSym_two_zmod_three_X_sub_one_X]
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Over $\mathbb{F}_5$ ($q = 5$, $(5 - 1) / 2 = 2$ even), quadratic reciprocity is unconditionally
symmetric for all monic polynomials $A, B \in \mathbb{F}_5[X]$. -/
theorem powerResidueSym_two_zmod_five_comm {A B : (ZMod 5)[X]} (hA : A.Monic) (hB : B.Monic) :
    powerResidueSym 2 A B = powerResidueSym 2 B A := by
  have hq : ¬ 2 ∣ Nat.card (ZMod 5) := by rw [Nat.card_zmod]; decide
  rw [powerResidueSym_quadratic_reciprocity hq hA hB, Nat.card_zmod]
  have hexp : (5 - 1) / 2 * A.natDegree * B.natDegree = 2 * (A.natDegree * B.natDegree) := by ring
  rw [hexp, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Concrete cubic ($d = 3$) non-vacuity witness over $\mathbb{F}_7$ ($3 \mid 7 - 1$):
$\left(\frac{X}{X - 2}\right)_3 = 4$ and $\left(\frac{X}{X - 3}\right)_3 = 2$ attain both
primitive cube roots of unity ($\ne 0, 1$), cubic reciprocity is symmetric on linear factors since
$(7 - 1) / 3 = 2$ is even ($\left(\frac{X - 2}{X}\right)_3 = 4$),
$\left(\frac{X}{X - 1}\right)_3 = 1$, and $\left(\frac{X}{X}\right)_3 = 0$. -/
theorem powerResidueSym_three_zmod_seven_witness :
    powerResidueSym 3 (X : (ZMod 7)[X]) (X - C 2) = (4 : ZMod 7) ∧
      powerResidueSym 3 (X - C 2 : (ZMod 7)[X]) X = (4 : ZMod 7) ∧
      powerResidueSym 3 (X : (ZMod 7)[X]) (X - C 3) = (2 : ZMod 7) ∧
      powerResidueSym 3 (X : (ZMod 7)[X]) (X - C 1) = (1 : ZMod 7) ∧
      powerResidueSym 3 (X : (ZMod 7)[X]) X = (0 : ZMod 7) := by
  have hd : 3 ∣ Nat.card (ZMod 7) - 1 := by rw [Nat.card_zmod]; decide
  have hX : (X : (ZMod 7)[X]) = X - C 0 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [powerResidueSym_X_sub_C_right hd, Nat.card_zmod, eval_X]; decide
  · rw [powerResidueSym_reciprocity hd (monic_X_sub_C 2) monic_X,
      powerResidueSym_X_sub_C_right hd, Nat.card_zmod]
    simp only [natDegree_X_sub_C, natDegree_X, eval_X]
    decide
  · rw [powerResidueSym_X_sub_C_right hd, Nat.card_zmod, eval_X]; decide
  · rw [powerResidueSym_X_sub_C_right hd, Nat.card_zmod, eval_X]; decide
  · have h0 := powerResidueSym_X_sub_C_right hd (X : (ZMod 7)[X]) 0
    rw [← hX, Nat.card_zmod, eval_X] at h0
    rw [h0]
    decide

end Witnesses

end Polynomial

end
