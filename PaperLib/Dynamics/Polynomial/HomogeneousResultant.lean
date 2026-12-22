module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Projective Wronskian, Homogeneous Chain Rule, and Resultant Composition

This module develops the algebraic theory of root multiplicity via Taylor-shifted polynomials,
associativity of homogenized univariate composition (`Polynomial.homComp_assoc`), polynomial
reflection identities, preservation of coprime rational map pairs under coordinate reflection
(`Polynomial.IsRationalMapPair.reflect_swap`), Euler's reflection derivative identity, the sharp
degree bound $2d - 2$ and reflection symmetry for `Polynomial.wronskian`, the homogeneous chain
rule, the Wronskian composition law, Euclidean division and Bézout resultant certificates, and
resultant multiplicativity under homogenized composition.

## Main declarations
- `Polynomial.coeff_taylor_eq_zero_of_lt_rootMultiplicity`,
  `Polynomial.coeff_taylor_rootMultiplicity_ne_zero`, `Polynomial.exists_taylor_eq_X_pow_mul`,
  `Polynomial.rootMultiplicity_le_natDegree`: Taylor-shift vanishing, root-multiplicity
  factorization, and degree bound over commutative rings.
- `Polynomial.homComp_assoc`: associativity of `Polynomial.homComp`.
- `Polynomial.IsRationalMapPair.reflect_swap`,
  `Polynomial.X_mul_derivative_reflect_add_reflect_derivative`, `Polynomial.natDegree_wronskian_le`,
  `Polynomial.wronskian_reflect`: preservation of coprime rational map pairs under coordinate
  reflection, Euler's reflection derivative identity, degree bound $2d - 2$, and reflection symmetry
  of `Polynomial.wronskian`.
- `Polynomial.mul_derivative_homComp_sub`, `Polynomial.mul_derivative_homComp_sub_eq_neg`,
  `Polynomial.wronskian_homComp`, `Polynomial.wronskian_homComp_eq_neg`, `Polynomial.homCompQuot`,
  `Polynomial.homComp_eq_C_eval_mul_pow_add_mul_homCompQuot`,
  `Polynomial.exists_bezout_common_factor_certificate`: the homogeneous chain rule, Wronskian
  composition law, division certificate by $p - a q$, and Bézout resultant certificate.
- `Polynomial.resultant_sub_C_mul_homComp`, `Polynomial.resultant_homComp_left`,
  `Polynomial.resultant_homComp_homComp`, `Polynomial.resultant_homComp_derivative`: resultant
  composition identities for homogenized univariate compositions.

## Source correspondence
- Section
- Definition: `Polynomial.taylor`, `Polynomial.rootMultiplicity`,
  `Polynomial.natTrailingDegree_taylor`
- Lemma:
  `Polynomial.coeff_taylor_eq_zero_of_lt_rootMultiplicity`,
  `Polynomial.coeff_taylor_rootMultiplicity_ne_zero`, `Polynomial.exists_taylor_eq_X_pow_mul`,
  `Polynomial.rootMultiplicity_C_mul`, `Polynomial.rootMultiplicity_le_natDegree`,
  `Polynomial.homComp_assoc`, `Polynomial.IsRationalMapPair.natDegree_right_eq_of_coeff_ne_zero`,
  `Polynomial.IsRationalMapPair.natDegree_left_eq_of_coeff_ne_zero`
- Lemma: `Polynomial.reflect_eq_reverse_mul_X_pow`,
  `Polynomial.natTrailingDegree_reflect`, `Polynomial.rootMultiplicity_reflect_zero`,
  `Polynomial.reflect_succ`, `Polynomial.eval_zero_reflect`, `Polynomial.coeff_reflect_self`,
  `Polynomial.coeff_self_reflect`, `Polynomial.natDegree_reflect_le_of_natDegree_le`,
  `Polynomial.isCoprime_X_of_eval_zero_ne_zero`, `Polynomial.IsRationalMapPair.reflect_swap`,
  `Polynomial.X_mul_derivative_reflect_add_reflect_derivative`, `Polynomial.coeff_wronskian`,
  `Polynomial.wronskian_C_mul_left`, `Polynomial.wronskian_C_mul_right`,
  `Polynomial.wronskian_sum_left`, `Polynomial.wronskian_sum_right`, `Polynomial.wronskian_C_left`,
  `Polynomial.wronskian_C_right`, `Polynomial.natDegree_wronskian_le`,
  `Polynomial.wronskian_reflect`
- Proposition: `Polynomial.derivative_pow_mul_pow`,
  `Polynomial.mul_derivative_pow`, `Polynomial.mul_derivative_pow_mul_pow_sub`,
  `Polynomial.mul_derivative_homComp_sub`, `Polynomial.mul_derivative_homComp_sub_eq_neg`,
  `Polynomial.wronskian_pow_mul_pow`, `Polynomial.homComp_C_mul_X_pow`,
  `Polynomial.wronskian_homComp`, `Polynomial.wronskian_homComp_eq_neg`,
  `Polynomial.natDegree_multiset_prod_le_card_mul`, `Polynomial.homComp_multiset_prod_X_sub_C`,
  `Polynomial.homComp_eq_C_leadingCoeff_mul_prod_roots`, `Polynomial.homCompQuot`,
  `Polynomial.homCompQuot_def`, `Polynomial.homCompQuot_zero_left`, `Polynomial.homCompQuot_zero`,
  `Polynomial.natDegree_homCompQuot_le`, `Polynomial.homComp_eq_C_eval_mul_pow_add_mul_homCompQuot`,
  `Polynomial.exists_bezout_common_factor_certificate`
- Proposition: `Polynomial.resultant_mul_right_of_natDegree_le`,
  `Polynomial.resultant_mul_left_of_natDegree_le`, `Polynomial.resultant_pow_right_of_natDegree_le`,
  `Polynomial.resultant_multiset_prod_left_of_natDegree_le`, `Polynomial.resultant_sub_C_mul_left`,
  `Polynomial.resultant_sub_C_mul_homComp`, `Polynomial.resultant_homComp_left_of_splits`,
  `Polynomial.resultant_homComp_left`, `Polynomial.resultant_homComp_homComp_of_splits`,
  `Polynomial.resultant_homComp_homComp`, `Polynomial.resultant_homComp_derivative`
-/

@[expose] public section

namespace Polynomial

section OrderOfVanishing

variable {R : Type*} [CommRing R]

/-- Every coefficient of `Polynomial.taylor α g` strictly below `g.rootMultiplicity α` vanishes. -/
lemma coeff_taylor_eq_zero_of_lt_rootMultiplicity {α : R} {g : R[X]} {i : ℕ}
    (hi : i < g.rootMultiplicity α) : (taylor α g).coeff i = 0 := by
  rw [← natTrailingDegree_taylor] at hi
  exact coeff_eq_zero_of_lt_natTrailingDegree hi

/-- For a nonzero polynomial $g \in R[X]$ and $\alpha \in R$, the coefficient of
`Polynomial.taylor α g` in degree `g.rootMultiplicity α` is nonzero. -/
lemma coeff_taylor_rootMultiplicity_ne_zero {g : R[X]} (hg : g ≠ 0) (α : R) :
    (taylor α g).coeff (g.rootMultiplicity α) ≠ 0 := by
  rw [← natTrailingDegree_taylor, ← trailingCoeff, trailingCoeff_ne_zero, ne_eq,
    taylor_eq_zero]
  exact hg

/-- For a nonzero polynomial $g \in R[X]$ and $\alpha \in R$, the Taylor shift
`Polynomial.taylor α g` factors as $X^e h(X)$ where $e = \mathrm{mult}(\alpha, g)$ and
$h(0) \neq 0$. -/
lemma exists_taylor_eq_X_pow_mul {g : R[X]} (hg : g ≠ 0) (α : R) :
    ∃ h : R[X], taylor α g = X ^ g.rootMultiplicity α * h ∧ h.eval 0 ≠ 0 := by
  obtain ⟨q, hq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg α
  refine ⟨taylor α q, ?_, ?_⟩
  · conv_lhs => rw [hq]
    simp
  · rw [taylor_eval, zero_add]
    exact mt (dvd_iff_isRoot.mpr ∘ IsRoot.def.mpr) hndvd

/-- Over any commutative ring $R$, the root multiplicity of $p \in R[X]$ at any $a \in R$ is at most
`p.natDegree`. -/
lemma rootMultiplicity_le_natDegree (p : R[X]) (a : R) :
    p.rootMultiplicity a ≤ p.natDegree := by
  rw [← natTrailingDegree_taylor]
  exact (taylor a p).natTrailingDegree_le_natDegree.trans (natDegree_taylor p a).le

end OrderOfVanishing

section SemiringFoundations

variable {R : Type*} [CommSemiring R]

/-- Associativity of `Polynomial.homComp`: when $\deg p \le d$ and $\deg q \le d$,
$\Phi_{m d}(\Phi_m(f; p, q); A, B) = \Phi_m(f; \Phi_d(p; A, B), \Phi_d(q; A, B))$. -/
lemma homComp_assoc (m d : ℕ) (f : R[X]) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (A B : R[X]) :
    homComp (m * d) (homComp m f p q) A B =
      homComp m f (homComp d p A B) (homComp d q A B) := by
  rw [← aeval_homogenize_eq_homComp, homogenize_homComp m d f hp hq, MvPolynomial.aeval_mvComp,
    aeval_homogenize_eq_homComp, aeval_homogenize_eq_homComp, aeval_homogenize_eq_homComp]

/-- When $\deg f \le N$, the index-$N$ reflection satisfies
$\mathcal{R}_N(f) = \widetilde{f} \cdot X^{N - \deg f}$, where $\widetilde{f}$ is
`Polynomial.reverse`. -/
lemma reflect_eq_reverse_mul_X_pow {N : ℕ} {f : R[X]} (hf : f.natDegree ≤ N) :
    reflect N f = f.reverse * X ^ (N - f.natDegree) := by
  rw [reverse, ← reflect_one (N - f.natDegree), ← reflect_mul f 1 le_rfl (by simp),
    Nat.add_sub_of_le hf, mul_one]

/-- For a nonzero polynomial $f \in R[X]$ with $\deg f \le N$, the trailing degree of
$\mathcal{R}_N(f)$ equals $N - \deg f$. -/
lemma natTrailingDegree_reflect {N : ℕ} {f : R[X]} (hf0 : f ≠ 0) (hf : f.natDegree ≤ N) :
    (reflect N f).natTrailingDegree = N - f.natDegree := by
  rw [reflect_eq_reverse_mul_X_pow hf, natTrailingDegree_mul_X_pow (mt reverse_eq_zero.mp hf0),
    natTrailingDegree_reverse, zero_add]

/-- When $\deg f \le N$, incrementing the reflection index multiplies by $X$:
$\mathcal{R}_{N + 1}(f) = \mathcal{R}_N(f) \cdot X$. -/
lemma reflect_succ {N : ℕ} {f : R[X]} (hf : f.natDegree ≤ N) :
    reflect (N + 1) f = reflect N f * X := by
  simpa using reflect_mul f 1 hf (by simp : (1 : R[X]).natDegree ≤ 1)

/-- Evaluating the index-$N$ polynomial reflection $\mathcal{R}_N(f)$ at $0 \in R$ recovers the
degree-$N$ coefficient $f_N$. -/
@[simp] lemma eval_zero_reflect (N : ℕ) (f : R[X]) : (reflect N f).eval 0 = f.coeff N := by
  rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]

/-- The degree-$N$ coefficient of the index-$N$ polynomial reflection $\mathcal{R}_N(f)$ equals
$f(0)$. -/
lemma coeff_self_reflect (N : ℕ) (f : R[X]) : (reflect N f).coeff N = f.eval 0 := by
  rw [coeff_reflect_self, coeff_zero_eq_eval_zero]

/-- If $\deg f(a) \le d$ for every $a$ in a multiset $s$, then
$\deg\bigl(\prod_{a \in s} f(a)\bigr) \le |s| d$. -/
lemma natDegree_multiset_prod_le_card_mul {α : Type*} (s : Multiset α) (f : α → R[X]) {d : ℕ}
    (hf : ∀ a ∈ s, (f a).natDegree ≤ d) :
    (s.map f).prod.natDegree ≤ s.card * d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.succ_mul, add_comm]
    exact natDegree_mul_le.trans (add_le_add (hf a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)))

/-- Explicit quotient polynomial $Q_N(h, a; p, q)$ in the division of $\Phi_N(h; p, q)$ by
$p - a q$ with remainder $h(a) q^N$. -/
noncomputable def homCompQuot (N : ℕ) (h : R[X]) (a : R) (p q : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (N + 1), C (h.coeff i) *
    (∑ j ∈ Finset.range i, p ^ j * (C a * q) ^ (i - 1 - j)) * q ^ (N - i)

/-- Explicit finite-sum unfolding of `Polynomial.homCompQuot`. -/
lemma homCompQuot_def (N : ℕ) (h : R[X]) (a : R) (p q : R[X]) :
    homCompQuot N h a p q =
      ∑ i ∈ Finset.range (N + 1), C (h.coeff i) *
        (∑ j ∈ Finset.range i, p ^ j * (C a * q) ^ (i - 1 - j)) * q ^ (N - i) := rfl

/-- At formal degree $N = 0$, `Polynomial.homCompQuot` vanishes identically. -/
@[simp, grind =] lemma homCompQuot_zero_left (h : R[X]) (a : R) (p q : R[X]) :
    homCompQuot 0 h a p q = 0 := by
  simp [homCompQuot_def]

/-- `Polynomial.homCompQuot` vanishes when the outer polynomial is $0$. -/
@[simp, grind =] lemma homCompQuot_zero (N : ℕ) (a : R) (p q : R[X]) :
    homCompQuot N 0 a p q = 0 := by
  simp [homCompQuot_def]

/-- When $N \ge 1$, $\deg p \le d$, and $\deg q \le d$, the quotient polynomial
`Polynomial.homCompQuot` has degree at most $(N - 1) d$. -/
lemma natDegree_homCompQuot_le {N d : ℕ} (hN : 1 ≤ N) (h : R[X]) (a : R) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (homCompQuot N h a p q).natDegree ≤ (N - 1) * d := by
  rw [homCompQuot_def]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinner : (∑ j ∈ Finset.range i, p ^ j * (C a * q) ^ (i - 1 - j)).natDegree ≤
        (i - 1) * d := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
      have hj_le : j ≤ i - 1 := by have := Finset.mem_range.mp hj; omega
      have h1 : (p ^ j).natDegree ≤ j * d := natDegree_pow_le.trans (Nat.mul_le_mul_left j hp)
      have h2 : ((C a * q) ^ (i - 1 - j)).natDegree ≤ (i - 1 - j) * d :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ ((natDegree_C_mul_le a q).trans hq))
      exact (natDegree_mul_le.trans (add_le_add h1 h2)).trans
        (by rw [← Nat.add_mul, Nat.add_sub_of_le hj_le])
    have hqpow : (q ^ (N - i)).natDegree ≤ (N - i) * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq)
    have hC : (C (h.coeff i) * ∑ j ∈ Finset.range i, p ^ j * (C a * q) ^ (i - 1 - j)).natDegree ≤
        (i - 1) * d := (natDegree_C_mul_le _ _).trans hinner
    refine (natDegree_mul_le.trans (add_le_add hC hqpow)).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right d (by omega)

end SemiringFoundations

section ReflectCoprimeField

variable {K : Type*} [Field K]

/-- Over a field $K$, any polynomial $f \in K[X]$ with $f(0) \neq 0$ is coprime to $X$. -/
lemma isCoprime_X_of_eval_zero_ne_zero {f : K[X]} (hf : f.eval 0 ≠ 0) : IsCoprime X f := by
  have hdvd : X ∣ f - C (f.eval 0) := by
    simpa using (dvd_iff_isRoot (p := f - C (f.eval 0)) (a := (0 : K))).mpr (by simp)
  rcases hdvd with ⟨g, hg⟩
  refine ⟨-C (f.eval 0)⁻¹ * g, C (f.eval 0)⁻¹, ?_⟩
  have hf_eq : f - X * g = C (f.eval 0) := by linear_combination hg
  calc -C (f.eval 0)⁻¹ * g * X + C (f.eval 0)⁻¹ * f
      = C (f.eval 0)⁻¹ * (f - X * g) := by ring
    _ = C (f.eval 0)⁻¹ * C (f.eval 0) := by rw [hf_eq]
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hf, C_1]

/-- If $(p, q)$ satisfies `Polynomial.IsRationalMapPair` of formal degree $d$ over a field $K$, then
the reflected swapped pair $(\mathcal{R}_d(q), \mathcal{R}_d(p))$ also satisfies
`Polynomial.IsRationalMapPair` of formal degree $d$. -/
theorem IsRationalMapPair.reflect_swap {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) :
    IsRationalMapPair d (reflect d q) (reflect d p) := by
  have hp_le := h.natDegree_left_le
  have hq_le := h.natDegree_right_le
  have h0 : p.eval 0 ≠ 0 ∨ q.eval 0 ≠ 0 := by
    simpa using aeval_ne_zero_of_isCoprime h.isCoprime (0 : K)
  have hne : reflect d q ≠ 0 ∨ reflect d p ≠ 0 :=
    h.ne_zero_or_ne_zero.elim (fun hp0 ↦ Or.inr (mt reflect_eq_zero_iff.mp hp0))
      (fun hq0 ↦ Or.inl (mt reflect_eq_zero_iff.mp hq0))
  have hmax : max (reflect d q).natDegree (reflect d p).natDegree = d := by
    refine le_antisymm (max_le (natDegree_reflect_le_of_natDegree_le hq_le)
      (natDegree_reflect_le_of_natDegree_le hp_le)) ?_
    rcases h0 with hp0 | hq0
    · exact (le_natDegree_of_ne_zero (by rwa [coeff_self_reflect])).trans (le_max_right _ _)
    · exact (le_natDegree_of_ne_zero (by rwa [coeff_self_reflect])).trans (le_max_left _ _)
  refine ⟨hne, hmax, ?_⟩
  obtain ⟨a, b, hab⟩ := h.isCoprime
  set M := max a.natDegree b.natDegree
  have href : reflect M a * reflect d p + reflect M b * reflect d q = X ^ (M + d) := by
    rw [← reflect_mul a p (le_max_left _ _) hp_le, ← reflect_mul b q (le_max_right _ _) hq_le,
      ← reflect_add, hab, reflect_one]
  rcases h.coeff_ne_zero with hpd | hqd
  · obtain ⟨u, v, huv⟩ := (isCoprime_X_of_eval_zero_ne_zero
      (by rwa [eval_zero_reflect] : (reflect d p).eval 0 ≠ 0)).pow_left (m := M + d)
    exact ⟨u * reflect M b, u * reflect M a + v, by linear_combination u * href + huv⟩
  · obtain ⟨u, v, huv⟩ := (isCoprime_X_of_eval_zero_ne_zero
      (by rwa [eval_zero_reflect] : (reflect d q).eval 0 ≠ 0)).pow_left (m := M + d)
    exact ⟨u * reflect M b + v, u * reflect M a, by linear_combination u * href + huv⟩

end ReflectCoprimeField

section WronskianAndChainRule

variable {R : Type*} [CommRing R]

/-- Euler's reflection derivative identity: for $d \ge 1$ and $f \in R[X]$ with $\deg f \le d$,
$X \cdot (\mathcal{R}_d(f))' + \mathcal{R}_{d - 1}(f') = d \cdot \mathcal{R}_d(f)$. -/
lemma X_mul_derivative_reflect_add_reflect_derivative {d : ℕ} (hd : 1 ≤ d) {f : R[X]}
    (hf : f.natDegree ≤ d) :
    X * derivative (reflect d f) + reflect (d - 1) (derivative f) = C (d : R) * reflect d f := by
  ext i
  rw [coeff_add, coeff_C_mul, coeff_reflect]
  rcases eq_or_ne i 0 with rfl | hi0
  · have hd_cast : ((d - 1 : ℕ) : R) + 1 = (d : R) := by
      simpa using congrArg (Nat.cast : ℕ → R) (Nat.sub_add_cancel hd)
    rw [coeff_X_mul_zero, zero_add, coeff_reflect, revAt_zero, revAt_zero, coeff_derivative,
      Nat.sub_add_cancel hd, hd_cast, mul_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [Nat.succ_eq_add_one, coeff_X_mul, coeff_derivative, coeff_reflect, coeff_derivative]
    rcases lt_trichotomy (k + 1) d with hlt | heq | hgt
    · have hk_cast : ((k : R) + 1) + (((d - 1 - (k + 1) : ℕ) : R) + 1) = (d : R) := by
        simpa [add_assoc] using
          congrArg (Nat.cast : ℕ → R) (by omega : (k + 1) + (d - 1 - (k + 1) + 1) = d)
      rw [revAt_le hlt.le, revAt_le (by omega : k + 1 ≤ d - 1),
        show d - 1 - (k + 1) + 1 = d - (k + 1) by omega, ← left_distrib, hk_cast, mul_comm]
    · have hk_cast : (k : R) + 1 = (d : R) := by
        simpa using congrArg (Nat.cast : ℕ → R) heq
      rw [heq, revAt_le le_rfl, Nat.sub_self, revAt_eq_self_of_lt (by omega : d - 1 < d),
        coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_succ_self d)), zero_mul, add_zero,
        hk_cast, mul_comm]
    · rw [revAt_eq_self_of_lt hgt, revAt_eq_self_of_lt (by omega : d - 1 < k + 1),
        coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt (hf.trans_lt (hgt.trans (Nat.lt_succ_self _)))]; ring

/-- Degree-$n$ coefficient formula for `Polynomial.wronskian` $W(a, b) = a b' - a' b$. -/
lemma coeff_wronskian (a b : R[X]) (n : ℕ) :
    (wronskian a b).coeff n = (a * derivative b).coeff n - (derivative a * b).coeff n :=
  coeff_sub _ _ n

/-- Left scalar linearity of `Polynomial.wronskian` under multiplication by $C c$. -/
lemma wronskian_C_mul_left (c : R) (a b : R[X]) :
    wronskian (C c * a) b = C c * wronskian a b := by
  simpa only [smul_eq_C_mul, wronskianBilin_apply] using (wronskianBilin R).map_smul₂ c a b

/-- Right scalar linearity of `Polynomial.wronskian` under multiplication by $C c$. -/
lemma wronskian_C_mul_right (a : R[X]) (c : R) (b : R[X]) :
    wronskian a (C c * b) = C c * wronskian a b := by
  simpa only [smul_eq_C_mul, wronskianBilin_apply] using (wronskianBilin R a).map_smul c b

/-- Finite-sum linearity of `Polynomial.wronskian` in its left argument. -/
lemma wronskian_sum_left {ι : Type*} (s : Finset ι) (f : ι → R[X]) (b : R[X]) :
    wronskian (∑ i ∈ s, f i) b = ∑ i ∈ s, wronskian (f i) b := by
  simpa only [LinearMap.flip_apply, wronskianBilin_apply] using
    map_sum ((wronskianBilin R).flip b) f s

/-- Finite-sum linearity of `Polynomial.wronskian` in its right argument. -/
lemma wronskian_sum_right {ι : Type*} (a : R[X]) (s : Finset ι) (g : ι → R[X]) :
    wronskian a (∑ j ∈ s, g j) = ∑ j ∈ s, wronskian a (g j) :=
  map_sum (wronskianBilin R a) g s

/-- Wronskian with a constant polynomial on the left: $W(c, b) = c b'$. -/
@[simp] lemma wronskian_C_left (c : R) (b : R[X]) :
    wronskian (C c) b = C c * derivative b := by
  simp [wronskian]

/-- Wronskian with a constant polynomial on the right: $W(a, c) = -c a'$. -/
@[simp] lemma wronskian_C_right (a : R[X]) (c : R) :
    wronskian a (C c) = -(C c * derivative a) := by
  simp [wronskian, mul_comm]

/-- Sharp degree bound $\deg W(p, q) \le 2d - 2$ when $d \ge 1$, $\deg p \le d$, and
$\deg q \le d$. -/
lemma natDegree_wronskian_le {d : ℕ} (hd : 1 ≤ d) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (wronskian p q).natDegree ≤ 2 * d - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have hdp : (derivative p).natDegree ≤ d - 1 :=
    (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
  have hdq : (derivative q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le q).trans (Nat.sub_le_sub_right hq 1)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h_eq | hgt
  · rw [show n = d + (d - 1) by omega, coeff_wronskian,
      coeff_mul_add_eq_of_natDegree_le hp hdq,
      show d + (d - 1) = (d - 1) + d by omega,
      coeff_mul_add_eq_of_natDegree_le hdp hq,
      coeff_derivative, coeff_derivative, Nat.sub_add_cancel hd]
    ring
  · have hdeg1 : (p * derivative q).natDegree < n :=
      natDegree_mul_le.trans_lt (by have := add_le_add hp hdq; omega)
    have hdeg2 : (derivative p * q).natDegree < n :=
      natDegree_mul_le.trans_lt (by have := add_le_add hdp hq; omega)
    rw [coeff_wronskian, coeff_eq_zero_of_natDegree_lt hdeg1,
      coeff_eq_zero_of_natDegree_lt hdeg2, sub_zero]

/-- Reflection symmetry for `Polynomial.wronskian`: for $d \ge 1$ and $p, q \in R[X]$ with
$\deg p \le d$ and $\deg q \le d$, $W(\mathcal{R}_d(q), \mathcal{R}_d(p)) =
\mathcal{R}_{2d - 2}(W(p, q))$. -/
theorem wronskian_reflect {d : ℕ} (hd : 1 ≤ d) {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    wronskian (reflect d q) (reflect d p) = reflect (2 * d - 2) (wronskian p q) := by
  have hp' : (derivative p).natDegree ≤ d - 1 :=
    (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
  have hq' : (derivative q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le q).trans (Nat.sub_le_sub_right hq 1)
  have hid_p := X_mul_derivative_reflect_add_reflect_derivative hd hp
  have hid_q := X_mul_derivative_reflect_add_reflect_derivative hd hq
  have hmul : X * wronskian (reflect d q) (reflect d p) =
      reflect d p * reflect (d - 1) (derivative q) -
        reflect (d - 1) (derivative p) * reflect d q := by
    rw [wronskian]
    linear_combination reflect d q * hid_p - reflect d p * hid_q
  have href : reflect d p * reflect (d - 1) (derivative q) -
        reflect (d - 1) (derivative p) * reflect d q =
      X * reflect (2 * d - 2) (wronskian p q) := by
    rw [← reflect_mul p (derivative q) hp hq',
      show d + (d - 1) = (d - 1) + d by omega,
      ← reflect_mul (derivative p) q hp' hq, ← reflect_sub, ← wronskian,
      show (d - 1) + d = (2 * d - 2) + 1 by omega,
      reflect_succ (natDegree_wronskian_le hd hp hq), mul_comm]
  have hX := hmul.trans href
  ext i
  simpa only [coeff_X_mul] using congrArg (fun f : R[X] ↦ f.coeff (i + 1)) hX

/-- For $p \in R[X]$ and $a, b \in \mathbb{N}$, $(p^a)' p^b = a p^{a + b - 1} p'$. -/
lemma derivative_pow_mul_pow (p : R[X]) (a b : ℕ) :
    derivative (p ^ a) * p ^ b = C (a : R) * p ^ (a + b - 1) * derivative p := by
  rcases a with _ | a
  · simp
  · rw [derivative_pow, C_eq_natCast, Nat.add_sub_cancel,
      show a + 1 + b - 1 = a + b by omega, pow_add]
    ring

/-- For $q \in R[X]$ and $k \in \mathbb{N}$, $q (q^k)' = k q' q^k$. -/
lemma mul_derivative_pow (q : R[X]) (k : ℕ) :
    q * derivative (q ^ k) = C (k : R) * derivative q * q ^ k := by
  rcases k with _ | k
  · simp
  · simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using derivative_pow_mul_pow q (k + 1) 1

/-- Monomial homogeneous derivative identity: for $p, q \in R[X]$ and $i \le M$,
$q (p^i q^{M - i})' - M q' (p^i q^{M - i}) = i W(q, p) p^{i - 1} q^{M - i}$. -/
lemma mul_derivative_pow_mul_pow_sub (p q : R[X]) {M i : ℕ} (hi : i ≤ M) :
    q * derivative (p ^ i * q ^ (M - i)) - C (M : R) * derivative q * (p ^ i * q ^ (M - i)) =
      C (i : R) * wronskian q p * p ^ (i - 1) * q ^ (M - i) := by
  rcases i with _ | j
  · simp [mul_derivative_pow, mul_assoc]
  · have h1 : q * derivative (p ^ (j + 1) * q ^ (M - (j + 1))) =
        C ((j + 1 : ℕ) : R) * p ^ j * derivative p * q * q ^ (M - (j + 1)) +
          p ^ (j + 1) * (q * derivative (q ^ (M - (j + 1)))) := by
      rw [derivative_mul, derivative_pow, Nat.add_sub_cancel, C_eq_natCast]
      ring
    have hM : C (M : R) = C ((j + 1 : ℕ) : R) + C ((M - (j + 1) : ℕ) : R) := by
      rw [← C_add, ← Nat.cast_add, Nat.add_sub_of_le hi]
    rw [h1, mul_derivative_pow, wronskian, hM, Nat.add_sub_cancel, pow_succ]
    ring

/-- Homogeneous chain rule: for $M \ge 1$ and $g, p, q \in R[X]$,
$q \cdot (\Phi_M(g; p, q))' - M q' \cdot \Phi_M(g; p, q) =
W(q, p) \cdot \Phi_{M - 1}(g'; p, q)$. -/
theorem mul_derivative_homComp_sub {M : ℕ} (hM : 1 ≤ M) (g p q : R[X]) :
    q * derivative (homComp M g p q) - C (M : R) * derivative q * homComp M g p q =
      wronskian q p * homComp (M - 1) (derivative g) p q := by
  rw [homComp_def, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum : ∑ i ∈ Finset.range (M + 1),
      (q * derivative (C (g.coeff i) * p ^ i * q ^ (M - i)) -
        C (M : R) * derivative q * (C (g.coeff i) * p ^ i * q ^ (M - i))) =
      ∑ i ∈ Finset.range (M + 1),
        C (g.coeff i) * (C (i : R) * wronskian q p * p ^ (i - 1) * q ^ (M - i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : q * derivative (C (g.coeff i) * p ^ i * q ^ (M - i)) -
        C (M : R) * derivative q * (C (g.coeff i) * p ^ i * q ^ (M - i)) =
        C (g.coeff i) * (q * derivative (p ^ i * q ^ (M - i)) -
          C (M : R) * derivative q * (p ^ i * q ^ (M - i))) := by
      rw [mul_assoc (C (g.coeff i)), derivative_C_mul]
      ring
    rw [hterm, mul_derivative_pow_mul_pow_sub p q hiM]
  rw [hsum, Finset.sum_range_succ', Nat.cast_zero, C_0, zero_mul, zero_mul, zero_mul, mul_zero,
    add_zero, homComp_def, Nat.sub_add_cancel hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff : C ((derivative g).coeff j) = C (g.coeff (j + 1)) * C ((j + 1 : ℕ) : R) := by
    rw [coeff_derivative, C_mul, Nat.cast_add, Nat.cast_one]
  rw [hcoeff, Nat.add_sub_cancel, show M - (j + 1) = M - 1 - j by omega]
  ring

/-- Homogeneous chain rule written in terms of $W(p, q)$: for $M \ge 1$ and $g, p, q \in R[X]$,
$q \cdot (\Phi_M(g; p, q))' - M q' \cdot \Phi_M(g; p, q) =
-(W(p, q) \cdot \Phi_{M - 1}(g'; p, q))$. -/
theorem mul_derivative_homComp_sub_eq_neg {M : ℕ} (hM : 1 ≤ M) (g p q : R[X]) :
    q * derivative (homComp M g p q) - C (M : R) * derivative q * homComp M g p q =
      -(wronskian p q * homComp (M - 1) (derivative g) p q) := by
  rw [mul_derivative_homComp_sub hM g p q, ← wronskian_neg_eq p q, neg_mul]

/-- When $i, j \le k + 1$, the Wronskian of the homogeneous monomials $p^i q^{k + 1 - i}$ and
$p^j q^{k + 1 - j}$ equals $(j - i) p^{i + j - 1} q^{2k - (i + j - 1)} W(q, p)$. -/
lemma wronskian_pow_mul_pow {k i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1) (p q : R[X]) :
    wronskian (p ^ i * q ^ (k + 1 - i)) (p ^ j * q ^ (k + 1 - j)) =
      C ((j : R) - (i : R)) * p ^ (i + j - 1) * q ^ (2 * k - (i + j - 1)) *
        wronskian q p := by
  rcases eq_or_ne i j with rfl | hij
  · simp [wronskian_self_eq_zero]
  · have hp_id : derivative (p ^ i * q ^ (k + 1 - i)) * (p ^ j * q ^ (k + 1 - j)) =
        (derivative (p ^ i) * p ^ j) * (q ^ (k + 1 - i) * q ^ (k + 1 - j)) +
          (p ^ i * p ^ j) * (derivative (q ^ (k + 1 - i)) * q ^ (k + 1 - j)) := by
      rw [derivative_mul]; ring
    have hq_id : (p ^ i * q ^ (k + 1 - i)) * derivative (p ^ j * q ^ (k + 1 - j)) =
        (derivative (p ^ j) * p ^ i) * (q ^ (k + 1 - i) * q ^ (k + 1 - j)) +
          (p ^ i * p ^ j) * (derivative (q ^ (k + 1 - j)) * q ^ (k + 1 - i)) := by
      rw [derivative_mul]; ring
    have h4 : p ^ i * p ^ j = p ^ (i + j - 1) * p := by
      rw [← pow_add, ← pow_succ, show i + j - 1 + 1 = i + j by omega]
    have h5 : q ^ (k + 1 - i) * q ^ (k + 1 - j) = q ^ (2 * k - (i + j - 1)) * q := by
      rw [← pow_add, ← pow_succ,
        show 2 * k - (i + j - 1) + 1 = (k + 1 - i) + (k + 1 - j) by omega]
    rw [wronskian, wronskian, hq_id, hp_id,
      derivative_pow_mul_pow, derivative_pow_mul_pow,
      derivative_pow_mul_pow, derivative_pow_mul_pow,
      show j + i - 1 = i + j - 1 by omega,
      show (k + 1 - i) + (k + 1 - j) - 1 = 2 * k - (i + j - 1) by omega,
      show (k + 1 - j) + (k + 1 - i) - 1 = 2 * k - (i + j - 1) by omega,
      h4, h5, map_sub]
    have hcast :
        C ((k + 1 - j : ℕ) : R) - C ((k + 1 - i : ℕ) : R) = C (i : R) - C (j : R) := by
      have hc1 : C ((k + 1 - i : ℕ) : R) + C (i : R) = C ((k + 1 : ℕ) : R) := by
        rw [← C_add, ← Nat.cast_add, Nat.sub_add_cancel hi]
      have hc2 : C ((k + 1 - j : ℕ) : R) + C (j : R) = C ((k + 1 : ℕ) : R) := by
        rw [← C_add, ← Nat.cast_add, Nat.sub_add_cancel hj]
      linear_combination hc2 - hc1
    linear_combination p ^ (i + j - 1) * q ^ (2 * k - (i + j - 1)) * p * derivative q * hcast

/-- Wronskian composition law: for $d \ge 1$ and $f, g, p, q \in R[X]$ with $\deg f \le d$ and
$\deg g \le d$, $W(\Phi_d(f; p, q), \Phi_d(g; p, q)) =
\Phi_{2d - 2}(W(f, g); p, q) \cdot W(q, p)$. -/
theorem wronskian_homComp {d : ℕ} (hd : 1 ≤ d) {f g : R[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (p q : R[X]) :
    wronskian (homComp d f p q) (homComp d g p q) =
      homComp (2 * d - 2) (wronskian f g) p q * wronskian q p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [show 2 * (k + 1) - 2 = 2 * k by omega]
  have hf_sum : f = ∑ i ∈ Finset.range (k + 1 + 1), C (f.coeff i) * X ^ i :=
    as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)
  have hg_sum : g = ∑ j ∈ Finset.range (k + 1 + 1), C (g.coeff j) * X ^ j :=
    as_sum_range_C_mul_X_pow' g (Nat.lt_succ_of_le hg)
  conv_lhs => rw [homComp_def, wronskian_sum_left]
  conv_rhs => rw [hf_sum, hg_sum, wronskian_sum_left, homComp_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_lhs => rw [homComp_def, wronskian_sum_right]
  conv_rhs => rw [wronskian_sum_right, homComp_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [mul_assoc (C (f.coeff i)), mul_assoc (C (g.coeff j)),
    wronskian_C_mul_left, wronskian_C_mul_right, wronskian_C_mul_left, wronskian_C_mul_right,
    wronskian_pow_mul_pow hi_le hj_le p q, homComp_C_mul, homComp_C_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp [wronskian_self_eq_zero]
  · have hwX : wronskian (X ^ i : R[X]) (X ^ j) = C ((j : R) - (i : R)) * X ^ (i + j - 1) := by
      have h1X := wronskian_pow_mul_pow hi_le hj_le (X : R[X]) 1
      have hw1X : wronskian (1 : R[X]) X = 1 := by simp [wronskian]
      simpa [hw1X] using h1X
    rw [hwX, homComp_C_mul_X_pow (by omega : i + j - 1 ≤ 2 * k)]
    simp only [C_sub]
    ring

/-- Wronskian composition law written in terms of $W(p, q)$: for $d \ge 1$ and
$f, g, p, q \in R[X]$ with $\deg f \le d$ and $\deg g \le d$,
$W(\Phi_d(f; p, q), \Phi_d(g; p, q)) = -(\Phi_{2d - 2}(W(f, g); p, q) \cdot W(p, q))$. -/
theorem wronskian_homComp_eq_neg {d : ℕ} (hd : 1 ≤ d) {f g : R[X]}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (p q : R[X]) :
    wronskian (homComp d f p q) (homComp d g p q) =
      -(homComp (2 * d - 2) (wronskian f g) p q * wronskian p q) := by
  rw [wronskian_homComp hd hf hg p q, ← wronskian_neg_eq p q, mul_neg]

/-- For any multiset $s$ in $R$ and $p, q \in R[X]$,
$\Phi_{|s|}\bigl(\prod_{a \in s} (X - a); p, q\bigr) = \prod_{a \in s} (p - a q)$. -/
lemma homComp_multiset_prod_X_sub_C (s : Multiset R) (p q : R[X]) :
    homComp s.card (s.map fun a ↦ X - C a).prod p q =
      (s.map fun a ↦ p - C a * q).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, add_comm s.card 1, Multiset.map_cons, Multiset.prod_cons,
      homComp_mul (natDegree_X_sub_C_le a) (natDegree_multiset_prod_X_sub_C_le s),
      homComp_X_sub_C, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Over an integral domain $R$, if $g \in R[X]$ splits into linear factors, then
$\Phi_{\deg g}(g; p, q) = \ell(g) \prod_{a \in \mathcal{Z}(g)} (p - a q)$. -/
lemma homComp_eq_C_leadingCoeff_mul_prod_roots [IsDomain R] {g : R[X]} (hg : g.Splits)
    (p q : R[X]) :
    homComp g.natDegree g p q =
      C g.leadingCoeff * (g.roots.map fun a ↦ p - C a * q).prod := by
  have h1 : homComp g.natDegree g p q =
      homComp g.roots.card (C g.leadingCoeff * (g.roots.map fun a ↦ X - C a).prod) p q := by
    conv_lhs => rw [hg.natDegree_eq_card_roots]
    exact congrArg (fun f ↦ homComp g.roots.card f p q) hg.eq_prod_roots
  rw [h1, ← zero_add g.roots.card,
    homComp_mul (natDegree_C g.leadingCoeff).le (natDegree_multiset_prod_X_sub_C_le g.roots),
    homComp_C, pow_zero, mul_one, homComp_multiset_prod_X_sub_C]

/-- Division certificate by $p - a q$: whenever $\deg h \le N$,
$\Phi_N(h; p, q) = h(a) q^N + (p - a q) Q_N(h, a; p, q)$ where $Q_N(h, a; p, q)$ is
`Polynomial.homCompQuot`. -/
theorem homComp_eq_C_eval_mul_pow_add_mul_homCompQuot {N : ℕ} {h : R[X]} (hh : h.natDegree ≤ N)
    (a : R) (p q : R[X]) :
    homComp N h p q = C (h.eval a) * q ^ N + (p - C a * q) * homCompQuot N h a p q := by
  have hgeom : ∀ (x y : R[X]) (i : ℕ),
      (x - y) * (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) = x ^ i - y ^ i := by
    intro x y i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ', Nat.add_sub_cancel]
      have hsum : ∑ k ∈ Finset.range i, x ^ (k + 1) * y ^ (i - (k + 1)) =
          x * ∑ k ∈ Finset.range i, x ^ k * y ^ (i - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ', mul_assoc, show i - (k + 1) = i - 1 - k by omega]
      rw [mul_add, hsum, ← mul_assoc, mul_comm (x - y) x, mul_assoc, ih]
      simp only [pow_succ', pow_zero, one_mul, Nat.sub_zero]
      ring
  have heval : C (h.eval a) * q ^ N =
      ∑ i ∈ Finset.range (N + 1), C (h.coeff i) * (C a * q) ^ i * q ^ (N - i) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hh), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqN : q ^ N = q ^ i * q ^ (N - i) := by rw [← pow_add, Nat.add_sub_of_le hiN]
    rw [C_mul, C_pow, mul_pow, hqN]
    ring
  rw [heval, homCompQuot_def, Finset.mul_sum, ← Finset.sum_add_distrib, homComp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub := hgeom p (C a * q) i
  calc C (h.coeff i) * p ^ i * q ^ (N - i)
      = C (h.coeff i) * (C a * q) ^ i * q ^ (N - i) +
          C (h.coeff i) * (p ^ i - (C a * q) ^ i) * q ^ (N - i) := by ring
    _ = C (h.coeff i) * (C a * q) ^ i * q ^ (N - i) +
          (p - C a * q) * (C (h.coeff i) *
            (∑ j ∈ Finset.range i, p ^ j * (C a * q) ^ (i - 1 - j)) * q ^ (N - i)) := by
      rw [← hsub]
      ring

/-- Bézout resultant certificate for homogenized compositions: for $m, n \ge 1$ and
$f, g, p, q \in R[X]$ with $\deg f \le m$ and $\deg g \le n$, there exist $u, v \in R[X]$ with
$\deg u \le n - 1$ and $\deg v \le m - 1$ satisfying
$\Phi_m(f; p, q)\, \Phi_{n - 1}(u; p, q) + \Phi_n(g; p, q)\, \Phi_{m - 1}(v; p, q) =
\mathrm{Res}_{m, n}(f, g)\, q^{m + n - 1}$. -/
theorem exists_bezout_common_factor_certificate {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {f g : R[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (p q : R[X]) :
    ∃ u v : R[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ m - 1 ∧
      homComp m f p q * homComp (n - 1) u p q + homComp n g p q * homComp (m - 1) v p q =
        C (resultant f g m n) * q ^ (m + n - 1) := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl (by omega))
  have hu' : u.natDegree ≤ n - 1 := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hu0).mpr hu)
  have hv' : v.natDegree ≤ m - 1 := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hv0).mpr hv)
  refine ⟨u, v, hu', hv', ?_⟩
  have hhom := congrArg (fun h : R[X] ↦ homComp (m + n - 1) h p q) huv
  rw [homComp_add, homComp_C, show m + n - 1 = m + (n - 1) by omega,
    homComp_mul hf hu', show m + (n - 1) = n + (m - 1) by omega,
    homComp_mul hg hv', show n + (m - 1) = m + n - 1 by omega] at hhom
  exact hhom

end WronskianAndChainRule

section Resultants

variable {R K : Type*} [CommRing R]

/-- Right multiplicativity of `Polynomial.resultant` at arbitrary valid formal degree bounds:
$\mathrm{Res}_{m, n_1 + n_2}(f, g_1 g_2) = \mathrm{Res}_{m, n_1}(f, g_1)
\mathrm{Res}_{m, n_2}(f, g_2)$ when $\deg f \le m$, $\deg g_1 \le n_1$, and $\deg g_2 \le n_2$. -/
lemma resultant_mul_right_of_natDegree_le (f g₁ g₂ : R[X]) {m n₁ n₂ : ℕ}
    (hm : f.natDegree ≤ m) (hn₁ : g₁.natDegree ≤ n₁) (hn₂ : g₂.natDegree ≤ n₂) :
    resultant f (g₁ * g₂) m (n₁ + n₂) = resultant f g₁ m n₁ * resultant f g₂ m n₂ := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hn₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hn₂
  rw [Nat.add_add_add_comm, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_right _ _ _ _ hm, resultant_add_right_deg _ _ _ _ _ le_rfl,
    resultant_add_right_deg _ _ _ _ _ le_rfl, pow_add]
  ring

/-- Right power law for `Polynomial.resultant` at valid formal degree bounds:
$\mathrm{Res}_{m, N d}(f, g^N) = \mathrm{Res}_{m, d}(f, g)^N$ when $\deg f \le m$ and
$\deg g \le d$. -/
lemma resultant_pow_right_of_natDegree_le (f g : R[X]) {m d : ℕ}
    (hm : f.natDegree ≤ m) (hg : g.natDegree ≤ d) (N : ℕ) :
    resultant f (g ^ N) m (N * d) = (resultant f g m d) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', Nat.succ_mul, add_comm (N * d) d,
      resultant_mul_right_of_natDegree_le f g (g ^ N)
        hm hg (natDegree_pow_le.trans (Nat.mul_le_mul_left N hg)),
      ih, pow_succ']

/-- Multiset left multiplicativity of `Polynomial.resultant` at valid formal degree bounds:
if $\deg f(a) \le d$ for all $a \in s$ and $\deg g \le n$, then
$\mathrm{Res}_{|s| d, n}\bigl(\prod_{a \in s} f(a), g\bigr) =
\prod_{a \in s} \mathrm{Res}_{d, n}(f(a), g)$. -/
lemma resultant_multiset_prod_left_of_natDegree_le {α : Type*} (s : Multiset α) (f : α → R[X])
    (g : R[X]) {d n : ℕ} (hf : ∀ a ∈ s, (f a).natDegree ≤ d) (hn : g.natDegree ≤ n) :
    resultant (s.map f).prod g (s.card * d) n = (s.map fun a ↦ resultant (f a) g d n).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hfs : ∀ b ∈ s, (f b).natDegree ≤ d := fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, Nat.succ_mul, add_comm (s.card * d) d, Multiset.map_cons,
      Multiset.prod_cons, resultant_mul_left_of_natDegree_le
        (hf a (Multiset.mem_cons_self a s)) (natDegree_multiset_prod_le_card_mul s f hfs) hn,
      ih hfs, Multiset.map_cons, Multiset.prod_cons]

/-- Subtracting $a q$ from $p$ preserves $\mathrm{Res}_{d, d}(p, q)$ whenever $\deg q \le d$. -/
lemma resultant_sub_C_mul_left (a : R) {d : ℕ} (p : R[X]) {q : R[X]} (hq : q.natDegree ≤ d) :
    resultant (p - C a * q) q d d = resultant p q d d := by
  rw [show p - C a * q = p + q * (-C a) by ring,
    resultant_add_mul_left p q (-C a) d d (by simp) hq]

/-- For $a \in R$, $d, N \in \mathbb{N}$, and $h, p, q \in R[X]$ with $\deg h \le N$,
$\deg p \le d$, and $\deg q \le d$,
$\mathrm{Res}_{d, N d}(p - a q, \Phi_N(h; p, q)) = h(a)^d \cdot \mathrm{Res}_{d, d}(p, q)^N$. -/
theorem resultant_sub_C_mul_homComp (a : R) {d N : ℕ} {h p q : R[X]}
    (hh : h.natDegree ≤ N) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (p - C a * q) (homComp N h p q) d (N * d) =
      (h.eval a) ^ d * (resultant p q d d) ^ N := by
  have hpaq : (p - C a * q).natDegree ≤ d :=
    (natDegree_sub_le p (C a * q)).trans (max_le hp ((natDegree_C_mul_le a q).trans hq))
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [eval_eq_sum_range' (Nat.lt_succ_of_le hh), homComp_def]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    have hdeg2 : (homCompQuot N h a p q).natDegree + d ≤ N * d := by
      have hq_deg := natDegree_homCompQuot_le hN1 h a hp hq
      have hmul : (N - 1) * d + d = N * d := by
        simpa [Nat.sub_add_cancel hN1] using (Nat.succ_mul (N - 1) d).symm
      omega
    rw [homComp_eq_C_eval_mul_pow_add_mul_homCompQuot hh a p q,
      resultant_add_mul_right (p - C a * q) (C (h.eval a) * q ^ N) (homCompQuot N h a p q)
        d (N * d) hdeg2 hpaq,
      resultant_C_mul_right, resultant_pow_right_of_natDegree_le _ _ hpaq hq N,
      resultant_sub_C_mul_left a p hq]

/-- Over an integral domain $R$, if $g \in R[X]$ splits and $\deg p, \deg q \le d$, then
$\mathrm{Res}_{\deg g \cdot d, d}(\Phi_{\deg g}(g; p, q), q) =
\ell(g)^d \cdot \mathrm{Res}_{d, d}(p, q)^{\deg g}$. -/
lemma resultant_homComp_left_of_splits [IsDomain R] {g : R[X]} (hg : g.Splits) {d : ℕ}
    {p q : R[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (homComp g.natDegree g p q) q (g.natDegree * d) d =
      g.leadingCoeff ^ d * (resultant p q d d) ^ g.natDegree := by
  have hpaq : ∀ a ∈ g.roots, (p - C a * q).natDegree ≤ d := fun a _ ↦
    (natDegree_sub_le p (C a * q)).trans (max_le hp ((natDegree_C_mul_le a q).trans hq))
  rw [homComp_eq_C_leadingCoeff_mul_prod_roots hg p q, resultant_C_mul_left]
  conv_lhs => rw [hg.natDegree_eq_card_roots]
  rw [resultant_multiset_prod_left_of_natDegree_le g.roots (fun a ↦ p - C a * q) q hpaq hq]
  have hmap : (g.roots.map fun a ↦ resultant (p - C a * q) q d d) =
      Multiset.replicate g.roots.card (resultant p q d d) := by
    rw [← Multiset.map_const']
    exact Multiset.map_congr rfl fun a _ ↦ resultant_sub_C_mul_left a p hq
  rw [hmap, Multiset.prod_replicate, ← hg.natDegree_eq_card_roots]

/-- Over a field $K$, for $g, p, q \in K[X]$ with $\deg p \le d$ and $\deg q \le d$,
$\mathrm{Res}_{\deg g \cdot d, d}(\Phi_{\deg g}(g; p, q), q) =
\ell(g)^d \cdot \mathrm{Res}_{d, d}(p, q)^{\deg g}$. -/
theorem resultant_homComp_left [Field K] (g : K[X]) {d : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (homComp g.natDegree g p q) q (g.natDegree * d) d =
      g.leadingCoeff ^ d * (resultant p q d d) ^ g.natDegree := by
  let φ := algebraMap K (AlgebraicClosure K)
  apply φ.injective
  have h1 := resultant_homComp_left_of_splits (IsAlgClosed.splits (g.map φ))
    (by simpa [natDegree_map] using hp : (p.map φ).natDegree ≤ d)
    (by simpa [natDegree_map] using hq : (q.map φ).natDegree ≤ d)
  rw [natDegree_map, ← map_homComp, resultant_map_map, leadingCoeff_map] at h1
  simpa using h1

/-- Over an integral domain $R$, if $g \in R[X]$ splits and $\deg h \le N$, $\deg p \le d$, and
$\deg q \le d$, then $\mathrm{Res}_{\deg g \cdot d, N d}(\Phi_{\deg g}(g; p, q), \Phi_N(h; p, q)) =
\mathrm{Res}_{\deg g, N}(g, h)^d \cdot \mathrm{Res}_{d, d}(p, q)^{\deg g \cdot N}$. -/
lemma resultant_homComp_homComp_of_splits [IsDomain R] {g : R[X]} (hg : g.Splits) {N d : ℕ}
    {h p q : R[X]} (hh : h.natDegree ≤ N) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (homComp g.natDegree g p q) (homComp N h p q) (g.natDegree * d) (N * d) =
      (resultant g h g.natDegree N) ^ d * (resultant p q d d) ^ (g.natDegree * N) := by
  have hpaq : ∀ a ∈ g.roots, (p - C a * q).natDegree ≤ d := fun a _ ↦
    (natDegree_sub_le p (C a * q)).trans (max_le hp ((natDegree_C_mul_le a q).trans hq))
  rw [homComp_eq_C_leadingCoeff_mul_prod_roots hg p q, resultant_C_mul_left]
  conv_lhs => rw [hg.natDegree_eq_card_roots]
  rw [resultant_multiset_prod_left_of_natDegree_le g.roots (fun a ↦ p - C a * q)
    (homComp N h p q) hpaq (natDegree_homComp_le N h hp hq)]
  have hmap : (g.roots.map fun a ↦ resultant (p - C a * q) (homComp N h p q) d (N * d)) =
      (g.roots.map fun a ↦ (h.eval a) ^ d * (resultant p q d d) ^ N) :=
    Multiset.map_congr rfl fun a _ ↦ resultant_sub_C_mul_homComp a hh hp hq
  have hprod_pow : (g.roots.map fun a ↦ h.eval a ^ d).prod =
      (g.roots.map fun a ↦ h.eval a).prod ^ d := by
    simpa [Multiset.map_map] using
      Multiset.prod_hom (g.roots.map fun a ↦ h.eval a) (powMonoidHom d)
  have hresult_pow : g.leadingCoeff ^ (N * d) *
      ((g.roots.map fun a ↦ h.eval a ^ d).prod * (resultant p q d d ^ N) ^ g.natDegree) =
      resultant g h g.natDegree N ^ d * resultant p q d d ^ (g.natDegree * N) := by
    rw [hprod_pow, resultant_eq_prod_eval g h N hh hg, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm N g.natDegree]
    ring
  rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← hg.natDegree_eq_card_roots, hresult_pow]

/-- Over a field $K$, for $g, h, p, q \in K[X]$ with $\deg h \le N$, $\deg p \le d$, and
$\deg q \le d$, $\mathrm{Res}_{\deg g \cdot d, N d}(\Phi_{\deg g}(g; p, q), \Phi_N(h; p, q)) =
\mathrm{Res}_{\deg g, N}(g, h)^d \cdot \mathrm{Res}_{d, d}(p, q)^{\deg g \cdot N}$. -/
theorem resultant_homComp_homComp [Field K] (g : K[X]) {N d : ℕ} {h p q : K[X]}
    (hh : h.natDegree ≤ N) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (homComp g.natDegree g p q) (homComp N h p q) (g.natDegree * d) (N * d) =
      (resultant g h g.natDegree N) ^ d * (resultant p q d d) ^ (g.natDegree * N) := by
  let φ := algebraMap K (AlgebraicClosure K)
  apply φ.injective
  have h1 := resultant_homComp_homComp_of_splits (IsAlgClosed.splits (g.map φ))
    (by simpa [natDegree_map] using hh : (h.map φ).natDegree ≤ N)
    (by simpa [natDegree_map] using hp : (p.map φ).natDegree ≤ d)
    (by simpa [natDegree_map] using hq : (q.map φ).natDegree ≤ d)
  rw [natDegree_map, ← map_homComp, ← map_homComp, resultant_map_map] at h1
  simpa using h1

/-- Over a field $K$, for $g, p, q \in K[X]$ with $\deg g \ge 1$, $\deg p \le d$, and
$\deg q \le d$, $\mathrm{Res}_{\deg g \cdot d, (\deg g - 1) d}(\Phi_{\deg g}(g; p, q),
\Phi_{\deg g - 1}(g'; p, q)) = ((-1)^{\deg g (\deg g - 1) / 2})^d \ell(g)^d
\mathrm{Disc}(g)^d \mathrm{Res}_{d, d}(p, q)^{\deg g (\deg g - 1)}$. -/
theorem resultant_homComp_derivative [Field K] {g : K[X]} (hg : 1 ≤ g.natDegree) {d : ℕ}
    {p q : K[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    resultant (homComp g.natDegree g p q) (homComp (g.natDegree - 1) (derivative g) p q)
        (g.natDegree * d) ((g.natDegree - 1) * d) =
      ((-1) ^ (g.natDegree * (g.natDegree - 1) / 2)) ^ d * g.leadingCoeff ^ d * g.discr ^ d *
        (resultant p q d d) ^ (g.natDegree * (g.natDegree - 1)) := by
  rw [resultant_homComp_homComp g (natDegree_derivative_le g) hp hq,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp (by omega))]
  ring

end Resultants

end Polynomial
