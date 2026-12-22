module

public import PaperLib.Dynamics.Polynomial.RationalIterate
public import Mathlib.FieldTheory.RatFunc.IntermediateField

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Eventual Stability of Rational Maps on the Projective Line

This module develops irreducible factor counting with multiplicity for univariate polynomials over
unique factorization domains (`Polynomial.irredFactorCount`), iterated preimage polynomials and
eventual stability for rational map pairs $(p, q)$ on $\mathbb{P}^1(K)$
(`Polynomial.iteratedPreimagePoly`, `Polynomial.IsEventuallyStablePair`), affine conjugation
invariance for polynomials, the canonical `RatFunc K` degree and projective evaluation interface
(`RatFunc.natDegree`, `RatFunc.evalP1`, `RatFunc.iteratedPreimagePoly`,
`RatFunc.IsEventuallyStable`), coprime fraction invariance matching the textbook formulation
$\phi^n = f_n / g_n$, and the canonical statement of the Jones–Levy Eventual Stability Conjecture
(`RatFunc.JonesLevyConjectureFor`, `RatFunc.JonesLevyConjecture`) together with concrete
`[Nontrivial]` witnesses over $\mathbb{Q}$.

## Main declarations
- `Polynomial.irredFactorCount`: number of irreducible factors of $f \in R[X]$ counted with
  multiplicity via `UniqueFactorizationMonoid.factors`, with multiplicativity, power, product,
  `normalizedFactors`, affine change-of-variables invariance, and degree upper bound lemmas.
- `Polynomial.iteratedPreimagePoly`, `Polynomial.IsEventuallyStablePair`: depth-$n$ preimage
  polynomials $p_n - \alpha q_n$ (for $\alpha \in K$) and $q_n$ (for $\alpha = \infty$), their root
  bridge to `Polynomial.evalP1`, nonvanishing for formal degree $d \ge 1$, boundedness
  characterizations, and affine polynomial conjugation invariance.
- `RatFunc.natDegree`, `RatFunc.evalP1`, `RatFunc.iteratedPreimagePoly`,
  `RatFunc.IsEventuallyStable`: canonical degree
  $\max(\deg \phi.\mathrm{num}, \deg \phi.\mathrm{denom})$, projective evaluation on
  $\mathbb{P}^1(L)$, iterated preimage polynomials, eventual stability, and independence from the
  choice of coprime fraction representation $\phi^n = f_n / g_n$.
- `RatFunc.JonesLevyConjectureFor`, `RatFunc.JonesLevyConjecture`: canonical open conjecture
  predicate and global statement over number fields, with concrete positive and negative degree-$2$
  witnesses for $z \mapsto z^2$ over $\mathbb{Q}$ at $\alpha = -1$ and $\alpha = 0$.
-/

@[expose] public section

namespace Polynomial

section IrredFactorCountUFM

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]

/-- The number of irreducible factors of a polynomial $f \in R[X]$ over a unique factorization
domain $R$, counted with multiplicity via `UniqueFactorizationMonoid.factors` (with value $0$ on
$0$ and on units). -/
noncomputable def irredFactorCount (f : R[X]) : ℕ :=
  (UniqueFactorizationMonoid.factors f).card

/-- Definitional unfolding of `Polynomial.irredFactorCount`. -/
lemma irredFactorCount_def (f : R[X]) :
    f.irredFactorCount = (UniqueFactorizationMonoid.factors f).card := rfl

/-- The irreducible factor count of $0 \in R[X]$ is $0$. -/
@[simp, grind =] lemma irredFactorCount_zero : (0 : R[X]).irredFactorCount = 0 := by
  simp [irredFactorCount_def]

/-- The irreducible factor count of $1 \in R[X]$ is $0$. -/
@[simp, grind =] lemma irredFactorCount_one : (1 : R[X]).irredFactorCount = 0 := by
  simp [irredFactorCount_def]

/-- Any unit polynomial in $R[X]$ has irreducible factor count $0$. -/
lemma irredFactorCount_eq_zero_of_isUnit {f : R[X]} (hf : IsUnit f) :
    f.irredFactorCount = 0 := by
  simp [irredFactorCount_def, UniqueFactorizationMonoid.factors_of_isUnit hf]

/-- Any irreducible polynomial in $R[X]$ has irreducible factor count $1$. -/
lemma irredFactorCount_of_irreducible {f : R[X]} (hf : Irreducible f) :
    f.irredFactorCount = 1 :=
  UniqueFactorizationMonoid.card_factors_of_irreducible hf

/-- Associated polynomials in $R[X]$ have equal irreducible factor counts. -/
lemma irredFactorCount_associated {f g : R[X]} (h : Associated f g) :
    f.irredFactorCount = g.irredFactorCount :=
  h.card_factors_eq

/-- The irreducible factor count is additive on products of nonzero polynomials in $R[X]$. -/
lemma irredFactorCount_mul {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).irredFactorCount = f.irredFactorCount + g.irredFactorCount := by
  have hrel := UniqueFactorizationMonoid.factors_mul hf hg
  simpa [irredFactorCount_def] using Multiset.card_eq_card_of_rel hrel

/-- For any polynomial $f \in R[X]$ and $n \in \mathbb{N}$,
`irredFactorCount (f ^ n) = n * irredFactorCount f` (including at $n = 0$ and $f = 0$). -/
lemma irredFactorCount_pow (f : R[X]) (n : ℕ) :
    (f ^ n).irredFactorCount = n * f.irredFactorCount := by
  have hrel := UniqueFactorizationMonoid.factors_pow (x := f) n
  simpa [irredFactorCount_def] using Multiset.card_eq_card_of_rel hrel

/-- The irreducible factor count of a finite product of nonzero polynomials in $R[X]$ equals the
sum of their irreducible factor counts. -/
lemma irredFactorCount_prod [IsDomain R] {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).irredFactorCount = ∑ i ∈ s, (f i).irredFactorCount := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      irredFactorCount_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- A finite product of irreducible polynomials in $R[X]$ has irreducible factor count equal to the
cardinality of the index finset. -/
lemma irredFactorCount_prod_of_irreducible [IsDomain R] {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf : ∀ i ∈ s, Irreducible (f i)) :
    (∏ i ∈ s, f i).irredFactorCount = s.card := by
  rw [irredFactorCount_prod s fun i hi ↦ (hf i hi).ne_zero]
  calc ∑ i ∈ s, (f i).irredFactorCount
      = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun i hi ↦ irredFactorCount_of_irreducible (hf i hi)
    _ = s.card := by simp

end IrredFactorCountUFM

section IrredFactorCountField

variable {K : Type*} [Field K]

/-- Over a field $K$, every constant polynomial $C c \in K[X]$ has irreducible factor count $0$. -/
@[simp] lemma irredFactorCount_C (c : K) : (C c).irredFactorCount = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact irredFactorCount_eq_zero_of_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))

/-- Multiplying $f \in K[X]$ by a nonzero constant $c \in K^\times$ preserves its irreducible
factor count. -/
lemma irredFactorCount_C_mul {c : K} (hc : c ≠ 0) (f : K[X]) :
    (C c * f).irredFactorCount = f.irredFactorCount :=
  irredFactorCount_associated
    (Associated.symm ⟨(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).unit, mul_comm _ _⟩)

/-- Over a field $K$ with decidable equality, `Polynomial.irredFactorCount` coincides with the
cardinality of `UniqueFactorizationMonoid.normalizedFactors`. -/
lemma irredFactorCount_eq_card_normalizedFactors [DecidableEq K] (f : K[X]) :
    f.irredFactorCount = (UniqueFactorizationMonoid.normalizedFactors f).card := by
  simp [irredFactorCount_def, UniqueFactorizationMonoid.normalizedFactors]

private noncomputable def affineCompRingEquiv {a : K} (ha : a ≠ 0) (b : K) : K[X] ≃+* K[X] where
  toFun := fun p ↦ p.comp (C a * X + C b)
  invFun := fun p ↦ p.comp (C a⁻¹ * X + C (-a⁻¹ * b))
  left_inv p := by
    dsimp only
    rw [comp_assoc, add_comp, mul_comp, C_comp, X_comp, C_comp, mul_add, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ ha, map_one, one_mul, ← C_mul]
    have h0 : a * (-a⁻¹ * b) + b = 0 := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ha, neg_one_mul, neg_add_cancel]
    rw [add_assoc, ← C_add, h0, map_zero, add_zero, comp_X]
  right_inv p := by
    dsimp only
    rw [comp_assoc, add_comp, mul_comp, C_comp, X_comp, C_comp, mul_add, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ ha, map_one, one_mul, ← C_mul]
    have h0 : a⁻¹ * b + -a⁻¹ * b = 0 := by ring
    rw [add_assoc, ← C_add, h0, map_zero, add_zero, comp_X]
  map_mul' p q := mul_comp p q _
  map_add' _ _ := add_comp

private lemma irredFactorCount_ringEquiv (e : K[X] ≃+* K[X]) (f : K[X]) :
    (e f).irredFactorCount = f.irredFactorCount := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hef : e f ≠ 0 := (map_ne_zero_iff e e.injective).mpr hf
    have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (e f))
        ((UniqueFactorizationMonoid.factors f).map e) := by
      refine UniqueFactorizationMonoid.factors_unique
        UniqueFactorizationMonoid.irreducible_of_factor ?_ ?_
      · intro p hp
        rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr
          (UniqueFactorizationMonoid.irreducible_of_factor q hq)
      · rw [← map_multiset_prod]
        refine (UniqueFactorizationMonoid.factors_prod hef).trans ?_
        exact (UniqueFactorizationMonoid.factors_prod hf).symm.map e.toMonoidHom
    simpa [irredFactorCount_def] using Multiset.card_eq_card_of_rel hrel

/-- Over a field $K$, an invertible affine change of variables $X \mapsto a X + b$ ($a \neq 0$)
preserves the irreducible factor count of every polynomial $f \in K[X]$. -/
theorem irredFactorCount_comp_C_mul_X_add_C {a : K} (ha : a ≠ 0) (b : K) (f : K[X]) :
    (f.comp (C a * X + C b)).irredFactorCount = f.irredFactorCount :=
  irredFactorCount_ringEquiv (affineCompRingEquiv ha b) f

/-- Over a field $K$, translation $X \mapsto X + b$ preserves the irreducible factor count of
every polynomial $f \in K[X]$. -/
lemma irredFactorCount_comp_X_add_C (b : K) (f : K[X]) :
    (f.comp (X + C b)).irredFactorCount = f.irredFactorCount := by
  simpa using irredFactorCount_comp_C_mul_X_add_C (a := (1 : K)) one_ne_zero b f

/-- Over a field $K$, translation $X \mapsto X - b$ preserves the irreducible factor count of
every polynomial $f \in K[X]$. -/
lemma irredFactorCount_comp_X_sub_C (b : K) (f : K[X]) :
    (f.comp (X - C b)).irredFactorCount = f.irredFactorCount := by
  simpa [sub_eq_add_neg, map_neg] using irredFactorCount_comp_X_add_C (-b) f

/-- Over a field $K$, the irreducible factor count of any nonzero polynomial $f \in K[X]$ is at
most $\mathrm{natDegree}(f)$. -/
theorem irredFactorCount_le_natDegree {f : K[X]} (hf : f ≠ 0) :
    f.irredFactorCount ≤ f.natDegree := by
  set s := UniqueFactorizationMonoid.factors f
  have hprod : Associated s.prod f := UniqueFactorizationMonoid.factors_prod hf
  have hzero : (0 : K[X]) ∉ s := fun h0 ↦
    (UniqueFactorizationMonoid.irreducible_of_factor 0 h0).ne_zero rfl
  have hdeg_eq : s.prod.natDegree = f.natDegree := by
    obtain ⟨u, hu⟩ := hprod
    obtain ⟨c, hc, hcu⟩ := isUnit_iff.mp u.isUnit
    rw [← hu, ← hcu, mul_comm, natDegree_C_mul hc.ne_zero]
  rw [irredFactorCount_def, ← hdeg_eq, natDegree_multiset_prod s hzero]
  have hle : ∀ p ∈ s, 1 ≤ p.natDegree := fun p hp ↦ by
    have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
    have hpos : 0 < p.natDegree := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hpC : C (p.coeff 0) = p := (eq_C_of_natDegree_eq_zero hdeg0).symm
      have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hirr.ne_zero (by rw [← hpC, hc, map_zero])
      exact hirr.not_isUnit (isUnit_iff.mpr ⟨p.coeff 0, isUnit_iff_ne_zero.mpr hc0, hpC⟩)
    exact hpos
  calc s.card
      = (s.map (fun _ ↦ (1 : ℕ))).sum := by simp
    _ ≤ (s.map natDegree).sum := Multiset.sum_map_le_sum_map (fun _ ↦ (1 : ℕ)) natDegree hle

end IrredFactorCountField

section IteratedPreimagePoly

variable {K L : Type*} [Field K]

/-- Depth-$n$ preimage polynomial of a formal-degree-$d$ pair $(p, q) \in K[X]^2$ at a point
$\alpha \in \mathbb{P}^1(K)$: returns $p_n - C(a) q_n$ at $\alpha = \iota(a)$ and $q_n$ at
$\alpha = \infty$. -/
noncomputable def iteratedPreimagePoly (d : ℕ) (p q : K[X]) (n : ℕ) : P1 K → K[X]
  | P1.finite a => iterateP d p q n - C a * iterateQ d p q n
  | P1.infty => iterateQ d p q n

/-- Definitional case-split unfolding of `Polynomial.iteratedPreimagePoly`. -/
lemma iteratedPreimagePoly_def (d : ℕ) (p q : K[X]) (n : ℕ) (α : P1 K) :
    iteratedPreimagePoly d p q n α =
      match α with
      | P1.finite a => iterateP d p q n - C a * iterateQ d p q n
      | P1.infty => iterateQ d p q n := rfl

/-- Evaluating `Polynomial.iteratedPreimagePoly` at an affine point `P1.finite a` yields
$p_n - C(a) q_n$. -/
@[simp, grind =] lemma iteratedPreimagePoly_finite (d : ℕ) (p q : K[X]) (n : ℕ) (a : K) :
    iteratedPreimagePoly d p q n (P1.finite a) =
      iterateP d p q n - C a * iterateQ d p q n := rfl

/-- Evaluating `Polynomial.iteratedPreimagePoly` at `P1.infty` yields $q_n$. -/
@[simp, grind =] lemma iteratedPreimagePoly_infty (d : ℕ) (p q : K[X]) (n : ℕ) :
    iteratedPreimagePoly d p q n P1.infty = iterateQ d p q n := rfl

/-- At $n = 0$ and an affine point `P1.finite a`, `Polynomial.iteratedPreimagePoly` equals
$X - C(a)$. -/
lemma iteratedPreimagePoly_zero_finite (d : ℕ) (p q : K[X]) (a : K) :
    iteratedPreimagePoly d p q 0 (P1.finite a) = X - C a := by
  simp

/-- At $n = 0$ and `P1.infty`, `Polynomial.iteratedPreimagePoly` equals $1$. -/
lemma iteratedPreimagePoly_zero_infty (d : ℕ) (p q : K[X]) :
    iteratedPreimagePoly d p q 0 P1.infty = 1 := rfl

/-- At denominator $q = 1$ with $\deg p \le d$, `Polynomial.iteratedPreimagePoly` at `P1.finite a`
equals $p^{[n]} - C(a)$. -/
lemma iteratedPreimagePoly_one_right_finite {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d)
    (n : ℕ) (a : K) :
    iteratedPreimagePoly d p 1 n (P1.finite a) = p.polyIterate n - C a := by
  simp [iterateP_one_right hp]

/-- At denominator $q = 1$, `Polynomial.iteratedPreimagePoly` at `P1.infty` equals $1$. -/
lemma iteratedPreimagePoly_one_right_infty (d : ℕ) (p : K[X]) (n : ℕ) :
    iteratedPreimagePoly d p 1 n P1.infty = 1 := by
  simp

/-- Scaling $(p, q)$ by a constant $c \in K$ scales `Polynomial.iteratedPreimagePoly` by
$c^{\sum_{i < n} d^i}$. -/
lemma iteratedPreimagePoly_C_mul (d : ℕ) (p q : K[X]) (c : K) (n : ℕ) (α : P1 K) :
    iteratedPreimagePoly d (C c * p) (C c * q) n α =
      C (c ^ Nat.geomSumExp d n) * iteratedPreimagePoly d p q n α := by
  cases α with
  | finite a =>
    simp only [iteratedPreimagePoly_finite, iterateP_C_mul, iterateQ_C_mul]
    ring
  | infty =>
    simp only [iteratedPreimagePoly_infty, iterateQ_C_mul]

/-- Compatibility of `Polynomial.iteratedPreimagePoly` with base change along a ring homomorphism
$f : K \to L$ between fields. -/
lemma map_iteratedPreimagePoly [Field L] (f : K →+* L) (d : ℕ) (p q : K[X]) (n : ℕ) (α : P1 K) :
    (iteratedPreimagePoly d p q n α).map f =
      iteratedPreimagePoly d (p.map f) (q.map f) n (P1.map f α) := by
  cases α with
  | finite a =>
    simp [map_iterateP, map_iterateQ]
  | infty =>
    simp [map_iterateQ]

/-- Root bridge to `Polynomial.evalP1`: for a rational map pair $(p, q)$ of formal degree $d$ over
$K$ and a field extension $L / K$, an element $x \in L$ is a root of the depth-$n$ preimage
polynomial at $\alpha \in \mathbb{P}^1(K)$ if and only if
$\phi_{d, p, q, L}^{[n]}(\iota(x)) = \iota_{K \to L}(\alpha)$. -/
theorem aeval_iteratedPreimagePoly_eq_zero_iff [Field L] [Algebra K L]
    {d : ℕ} {p q : K[X]} (h : IsRationalMapPair d p q) (n : ℕ) (α : P1 K) (x : L) :
    aeval x (iteratedPreimagePoly d p q n α) = 0 ↔
      (evalP1 L d p q)^[n] (P1.finite x) = P1.map (algebraMap K L) α := by
  rw [← evalP1_iterate h n (P1.finite x),
    evalP1_finite (natDegree_iterateP_le d p q n) (natDegree_iterateQ_le d p q n)]
  have hno : aeval x (iterateP d p q n) ≠ 0 ∨ aeval x (iterateQ d p q n) ≠ 0 := by
    by_contra! hzero
    obtain ⟨u, v, huv⟩ := h.isCoprime_iterate n
    have h1 := congrArg (aeval x) huv
    simp [hzero.1, hzero.2] at h1
  cases α with
  | finite a =>
    simp only [iteratedPreimagePoly_finite, map_sub, map_mul, aeval_C, P1.map_finite]
    by_cases hq : aeval x (iterateQ d p q n) = 0
    · have hp : aeval x (iterateP d p q n) ≠ 0 := hno.resolve_right (not_not.mpr hq)
      simp [hq, hp]
    · rw [P1.mkHom_of_ne_zero _ hq, P1.finite_inj, div_eq_iff hq, sub_eq_zero]
  | infty =>
    simp only [iteratedPreimagePoly_infty, P1.map_infty]
    by_cases hq : aeval x (iterateQ d p q n) = 0
    · simp [hq]
    · simp [hq]

/-- For a rational map pair $(p, q)$ of formal degree $d \ge 1$ over a field $K$, the depth-$n$
preimage polynomial `Polynomial.iteratedPreimagePoly` is nonzero for every $n \in \mathbb{N}$ and
every $\alpha \in \mathbb{P}^1(K)$. -/
theorem IsRationalMapPair.iteratedPreimagePoly_ne_zero {d : ℕ} {p q : K[X]}
    (h : IsRationalMapPair d p q) (hd : 1 ≤ d) (n : ℕ) (α : P1 K) :
    iteratedPreimagePoly d p q n α ≠ 0 := by
  have hn : IsRationalMapPair (d ^ n) (iterateP d p q n) (iterateQ d p q n) := h.iterate n
  have hdn : 1 ≤ d ^ n := Nat.one_le_pow n d hd
  have hcop : IsCoprime (iterateP d p q n) (iterateQ d p q n) := hn.isCoprime
  have hmax : max (iterateP d p q n).natDegree (iterateQ d p q n).natDegree = d ^ n :=
    hn.max_natDegree
  cases α with
  | infty =>
    intro hq0
    rw [iteratedPreimagePoly_infty] at hq0
    rw [hq0, isCoprime_zero_right] at hcop
    have hpdeg : (iterateP d p q n).natDegree = 0 := natDegree_eq_zero_of_isUnit hcop
    rw [hq0, natDegree_zero, hpdeg, max_self] at hmax
    omega
  | finite a =>
    intro h0
    rw [iteratedPreimagePoly_finite, sub_eq_zero] at h0
    rw [h0] at hcop
    have hq_unit : IsUnit (iterateQ d p q n) := by
      obtain ⟨u, v, huv⟩ := hcop
      refine isUnit_of_dvd_one ⟨u * C a + v, ?_⟩
      linear_combination huv.symm
    have hqdeg : (iterateQ d p q n).natDegree = 0 := natDegree_eq_zero_of_isUnit hq_unit
    have hpdeg : (iterateP d p q n).natDegree = 0 := by
      rw [h0]
      exact Nat.eq_zero_of_le_zero ((natDegree_C_mul_le a _).trans hqdeg.le)
    rw [hpdeg, hqdeg, max_self] at hmax
    omega

/-- A formal-degree-$d$ pair $(p, q) \in K[X]^2$ is *eventually stable* at
$\alpha \in \mathbb{P}^1(K)$ if the irreducible factor counts of
`Polynomial.iteratedPreimagePoly d p q n α` for $n \ge 1$ are uniformly bounded. -/
def IsEventuallyStablePair (d : ℕ) (p q : K[X]) (α : P1 K) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → (iteratedPreimagePoly d p q n α).irredFactorCount ≤ B

/-- Definitional equality for `Polynomial.IsEventuallyStablePair`. -/
lemma isEventuallyStablePair_def (d : ℕ) (p q : K[X]) (α : P1 K) :
    IsEventuallyStablePair d p q α =
      (∃ B : ℕ, ∀ n : ℕ, 1 ≤ n →
        (iteratedPreimagePoly d p q n α).irredFactorCount ≤ B) := rfl

/-- Equivalence characterization of `Polynomial.IsEventuallyStablePair`. -/
@[simp, grind =] lemma isEventuallyStablePair_iff (d : ℕ) (p q : K[X]) (α : P1 K) :
    IsEventuallyStablePair d p q α ↔
      ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → (iteratedPreimagePoly d p q n α).irredFactorCount ≤ B := Iff.rfl

/-- Eventual stability for $n \ge 1$ is equivalent to uniform boundedness over all
$n \in \mathbb{N}$ (including $n = 0$). -/
lemma isEventuallyStablePair_iff_forall_nat (d : ℕ) (p q : K[X]) (α : P1 K) :
    IsEventuallyStablePair d p q α ↔
      ∃ B : ℕ, ∀ n : ℕ, (iteratedPreimagePoly d p q n α).irredFactorCount ≤ B := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨max B (iteratedPreimagePoly d p q 0 α).irredFactorCount, fun n ↦ ?_⟩,
    fun ⟨B, hB⟩ ↦ ⟨B, fun n _ ↦ hB n⟩⟩
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact (hB (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).trans (le_max_left _ _)

/-- Eventual stability of $(p, q)$ at $\alpha \in \mathbb{P}^1(K)$ is equivalent to `BddAbove` of
the set of irreducible factor counts over $n \ge 1$. -/
lemma isEventuallyStablePair_iff_bddAbove (d : ℕ) (p q : K[X]) (α : P1 K) :
    IsEventuallyStablePair d p q α ↔
      BddAbove {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧
        (iteratedPreimagePoly d p q n α).irredFactorCount = k} := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, by rintro k ⟨n, hn, rfl⟩; exact hB n hn⟩
  · rintro ⟨B, hB⟩
    exact ⟨B, fun n hn ↦ hB ⟨n, hn, rfl⟩⟩

/-- Scaling $(p, q)$ by a nonzero scalar $c \in K^\times$ preserves
`Polynomial.IsEventuallyStablePair`. -/
lemma isEventuallyStablePair_C_mul (d : ℕ) (p q : K[X]) {c : K} (hc : c ≠ 0) (α : P1 K) :
    IsEventuallyStablePair d (C c * p) (C c * q) α ↔ IsEventuallyStablePair d p q α := by
  simp only [isEventuallyStablePair_iff, iteratedPreimagePoly_C_mul]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun n hn ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B, fun n hn ↦ ?_⟩⟩
  · have h := hB n hn
    rwa [irredFactorCount_C_mul (pow_ne_zero _ hc)] at h
  · rw [irredFactorCount_C_mul (pow_ne_zero _ hc)]
    exact hB n hn

/-- For an affine bijection $\mu(X) = a X + b$ ($a \neq 0$) over a field $K$ with inverse
$\mu^{-1}(X) = a^{-1} (X - b)$, the $n$-th iterate of the conjugate polynomial
$\mu \circ p \circ \mu^{-1}$ equals $\mu \circ p^{[n]} \circ \mu^{-1}$. -/
theorem polyIterate_affine_conj (p : K[X]) {a : K} (ha : a ≠ 0) (b : K) (n : ℕ) :
    ((C a * X + C b).comp (p.comp (C a⁻¹ * (X - C b)))).polyIterate n =
      (C a * X + C b).comp ((p.polyIterate n).comp (C a⁻¹ * (X - C b))) := by
  set μ : K[X] := C a * X + C b
  set μinv : K[X] := C a⁻¹ * (X - C b)
  have hcomp_left : μinv.comp μ = X := by
    simp only [μ, μinv, mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc,
      ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hcomp_right : μ.comp μinv = X := by
    simp only [μ, μinv, add_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
  induction n with
  | zero =>
    simp [hcomp_right]
  | succ n ih =>
    rw [polyIterate_succ, ih, polyIterate_succ]
    calc (μ.comp (p.comp μinv)).comp (μ.comp ((p.polyIterate n).comp μinv))
        = μ.comp ((p.comp μinv).comp (μ.comp ((p.polyIterate n).comp μinv))) := comp_assoc _ _ _
      _ = μ.comp (p.comp (μinv.comp (μ.comp ((p.polyIterate n).comp μinv)))) := by
          rw [comp_assoc p μinv]
      _ = μ.comp (p.comp ((μinv.comp μ).comp ((p.polyIterate n).comp μinv))) := by
          rw [← comp_assoc μinv μ]
      _ = μ.comp (p.comp ((p.polyIterate n).comp μinv)) := by rw [hcomp_left, X_comp]
      _ = μ.comp ((p.comp (p.polyIterate n)).comp μinv) := by rw [← comp_assoc p]

/-- Under affine conjugation $p_{\mathrm{conj}} = \mu \circ p \circ \mu^{-1}$ with
$\mu(X) = a X + b$ ($a \neq 0$), the irreducible factor count of
$p_{\mathrm{conj}}^{[n]} - C(a \alpha + b)$ equals that of $p^{[n]} - C(\alpha)$. -/
theorem irredFactorCount_polyIterate_affine_conj (p : K[X]) {a : K} (ha : a ≠ 0) (b α : K)
    (n : ℕ) :
    (((C a * X + C b).comp (p.comp (C a⁻¹ * (X - C b)))).polyIterate n -
        C (a * α + b)).irredFactorCount =
      (p.polyIterate n - C α).irredFactorCount := by
  rw [polyIterate_affine_conj p ha b n]
  have hμinv : C a⁻¹ * (X - C b) = C a⁻¹ * X + C (-a⁻¹ * b) := by
    rw [C_mul, C_neg]
    ring
  have hrew :
      (C a * X + C b).comp ((p.polyIterate n).comp (C a⁻¹ * (X - C b))) - C (a * α + b) =
        C a * ((p.polyIterate n - C α).comp (C a⁻¹ * X + C (-a⁻¹ * b))) := by
    rw [hμinv]
    simp only [add_comp, mul_comp, sub_comp, C_comp, X_comp, C_add, C_mul]
    ring
  rw [hrew, irredFactorCount_C_mul ha,
    irredFactorCount_comp_C_mul_X_add_C (inv_ne_zero ha) (-a⁻¹ * b)]

/-- Affine polynomial conjugation invariance of `Polynomial.IsEventuallyStablePair`: for
$p \in K[X]$ and an affine bijection $\mu(X) = a X + b$ ($a \neq 0$), let
$p_{\mathrm{conj}} = \mu \circ p \circ \mu^{-1}$. Then $(p_{\mathrm{conj}}, 1)$ is eventually
stable at $\iota(a \alpha + b)$ if and only if $(p, 1)$ is eventually stable at $\iota(\alpha)$. -/
theorem isEventuallyStablePair_affine_conj_iff (p : K[X]) {a : K} (ha : a ≠ 0) (b α : K) :
    IsEventuallyStablePair
        ((C a * X + C b).comp (p.comp (C a⁻¹ * (X - C b)))).natDegree
        ((C a * X + C b).comp (p.comp (C a⁻¹ * (X - C b)))) 1 (P1.finite (a * α + b)) ↔
      IsEventuallyStablePair p.natDegree p 1 (P1.finite α) := by
  simp only [isEventuallyStablePair_iff, iteratedPreimagePoly_one_right_finite le_rfl,
    irredFactorCount_polyIterate_affine_conj p ha b α]

end IteratedPreimagePoly

end Polynomial

namespace RatFunc

open Polynomial

section BasicInterface

variable {K L : Type*} [Field K]

/-- The degree $\deg(\phi) := \max(\deg \phi.\mathrm{num}, \deg \phi.\mathrm{denom}) \in \mathbb{N}$
of a rational function $\phi \in K(X)$. -/
noncomputable def natDegree (φ : RatFunc K) : ℕ :=
  max φ.num.natDegree φ.denom.natDegree

/-- Definitional unfolding of `RatFunc.natDegree`. -/
lemma natDegree_def (φ : RatFunc K) :
    φ.natDegree = max φ.num.natDegree φ.denom.natDegree := rfl

/-- The rational-function degree of $0 \in K(X)$ is $0$. -/
@[simp] lemma natDegree_zero : (0 : RatFunc K).natDegree = 0 := by
  simp [natDegree_def]

/-- The rational-function degree of $1 \in K(X)$ is $0$. -/
@[simp] lemma natDegree_one : (1 : RatFunc K).natDegree = 0 := by
  simp [natDegree_def]

/-- The rational-function degree of a constant $C c \in K(X)$ is $0$. -/
@[simp] lemma natDegree_C (c : K) : (RatFunc.C c).natDegree = 0 := by
  simp [natDegree_def]

/-- The rational-function degree of the indeterminate $X \in K(X)$ is $1$. -/
@[simp] lemma natDegree_X : (RatFunc.X : RatFunc K).natDegree = 1 := by
  simp [natDegree_def]

/-- The rational-function degree of a polynomial $p \in K[X]$ viewed in $K(X)$ equals
$p.\mathrm{natDegree}$. -/
@[simp] lemma natDegree_algebraMap (p : K[X]) :
    (algebraMap K[X] (RatFunc K) p).natDegree = p.natDegree := by
  simp [natDegree_def]

/-- If $\phi = p / q$ in $K(X)$ with $p, q \in K[X]$ coprime and $q \neq 0$, then
$\deg(\phi) = \max(\deg p, \deg q)$. -/
lemma natDegree_div_of_isCoprime {p q : K[X]} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).natDegree =
      max p.natDegree q.natDegree := by
  set c : K := q.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hq_monic : (Polynomial.C c * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq)]
  have hcop : IsCoprime (Polynomial.C c * p) (Polynomial.C c * q) := by
    obtain ⟨u, v, huv⟩ := hpq
    refine ⟨Polynomial.C q.leadingCoeff * u, Polynomial.C q.leadingCoeff * v, ?_⟩
    have hcc : Polynomial.C q.leadingCoeff * Polynomial.C c = (1 : K[X]) := by
      rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq), map_one]
    calc Polynomial.C q.leadingCoeff * u * (Polynomial.C c * p) +
          Polynomial.C q.leadingCoeff * v * (Polynomial.C c * q)
        = (Polynomial.C q.leadingCoeff * Polynomial.C c) * (u * p + v * q) := by ring
      _ = 1 := by rw [hcc, huv, mul_one]
  have hdiv : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q =
      algebraMap K[X] (RatFunc K) (Polynomial.C c * p) /
        algebraMap K[X] (RatFunc K) (Polynomial.C c * q) := by
    rw [map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc))]
  have hnd := (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div hcop hq_monic).mpr hdiv
  rw [natDegree_def, hnd.1, hnd.2, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_C_mul hc]

/-- The field-extension degree $[K(X) : K(\phi)]$ equals `RatFunc.natDegree φ`. -/
lemma finrank_adjoin_eq_natDegree (φ : RatFunc K) :
    Module.finrank (IntermediateField.adjoin K ({φ} : Set (RatFunc K))) (RatFunc K) =
      φ.natDegree :=
  φ.finrank_eq_max_natDegree

/-- The canonical numerator and denominator $(\phi.\mathrm{num}, \phi.\mathrm{denom})$ of any
$\phi \in K(X)$ form a `Polynomial.IsRationalMapPair` of formal degree `φ.natDegree`. -/
lemma isRationalMapPair_num_denom (φ : RatFunc K) :
    Polynomial.IsRationalMapPair φ.natDegree φ.num φ.denom :=
  ⟨Or.inr φ.denom_ne_zero, rfl, φ.isCoprime_num_denom⟩

variable (L) in
/-- Projective evaluation self-map $\mathbb{P}^1(L) \to \mathbb{P}^1(L)$ induced by a rational
function $\phi \in K(X)$ over a field extension $L / K$. -/
noncomputable def evalP1 [Field L] [Algebra K L] (φ : RatFunc K) : P1 L → P1 L :=
  Polynomial.evalP1 L φ.natDegree φ.num φ.denom

variable (L) in
/-- Definitional unfolding of `RatFunc.evalP1`. -/
lemma evalP1_def [Field L] [Algebra K L] (φ : RatFunc K) (z : P1 L) :
    φ.evalP1 L z = Polynomial.evalP1 L φ.natDegree φ.num φ.denom z := rfl

/-- Evaluating a polynomial $p \in K[X]$ viewed in $K(X)$ via `RatFunc.evalP1` at `P1.finite x`
gives `P1.finite (aeval x p)`. -/
@[simp] lemma evalP1_algebraMap_finite [Field L] [Algebra K L] (p : K[X]) (x : L) :
    (algebraMap K[X] (RatFunc K) p).evalP1 L (P1.finite x) = P1.finite (Polynomial.aeval x p) := by
  rw [evalP1_def, natDegree_algebraMap, num_algebraMap, denom_algebraMap,
    Polynomial.evalP1_one_right_finite le_rfl]

/-- Evaluating a nonconstant polynomial $p \in K[X]$ ($\deg p \ge 1$) viewed in $K(X)$ via
`RatFunc.evalP1` at `P1.infty` fixes `P1.infty`. -/
@[simp] lemma evalP1_algebraMap_infty [Field L] [Algebra K L] {p : K[X]} (hp : 1 ≤ p.natDegree) :
    (algebraMap K[X] (RatFunc K) p).evalP1 L P1.infty = P1.infty := by
  have hp0 : p.natDegree ≠ 0 := Nat.ne_of_gt hp
  rw [evalP1_def, natDegree_algebraMap, num_algebraMap, denom_algebraMap, Polynomial.evalP1_infty,
    Polynomial.coeff_one]
  simp [hp0]

/-- Iterating `RatFunc.evalP1` for a polynomial $p \in K[X]$ on an affine point `P1.finite x`
agrees with evaluating `Polynomial.polyIterate`. -/
lemma evalP1_iterate_algebraMap_finite [Field L] [Algebra K L] (p : K[X]) (n : ℕ) (x : L) :
    ((algebraMap K[X] (RatFunc K) p).evalP1 L)^[n] (P1.finite x) =
      P1.finite (Polynomial.aeval x (p.polyIterate n)) := by
  rw [evalP1, natDegree_algebraMap, num_algebraMap, denom_algebraMap,
    Polynomial.evalP1_iterate_one_right_finite le_rfl]

/-- The depth-$n$ preimage polynomial of a rational function $\phi \in K(X)$ at
$\alpha \in \mathbb{P}^1(K)$, defined via its canonical normalized pair
$(\phi.\mathrm{num}, \phi.\mathrm{denom})$. -/
noncomputable def iteratedPreimagePoly (φ : RatFunc K) (n : ℕ) (α : P1 K) : K[X] :=
  Polynomial.iteratedPreimagePoly φ.natDegree φ.num φ.denom n α

/-- Definitional unfolding of `RatFunc.iteratedPreimagePoly`. -/
lemma iteratedPreimagePoly_def (φ : RatFunc K) (n : ℕ) (α : P1 K) :
    φ.iteratedPreimagePoly n α =
      Polynomial.iteratedPreimagePoly φ.natDegree φ.num φ.denom n α := rfl

/-- For a polynomial $p \in K[X]$ viewed in $K(X)$, `RatFunc.iteratedPreimagePoly` at
`P1.finite a` equals $p^{[n]} - C(a)$. -/
@[simp] lemma iteratedPreimagePoly_algebraMap_finite (p : K[X]) (n : ℕ) (a : K) :
    (algebraMap K[X] (RatFunc K) p).iteratedPreimagePoly n (P1.finite a) =
      p.polyIterate n - Polynomial.C a := by
  rw [iteratedPreimagePoly_def, natDegree_algebraMap, num_algebraMap, denom_algebraMap,
    Polynomial.iteratedPreimagePoly_one_right_finite le_rfl]

/-- For a polynomial $p \in K[X]$ viewed in $K(X)$, `RatFunc.iteratedPreimagePoly` at `P1.infty`
equals $1$. -/
@[simp] lemma iteratedPreimagePoly_algebraMap_infty (p : K[X]) (n : ℕ) :
    (algebraMap K[X] (RatFunc K) p).iteratedPreimagePoly n P1.infty = 1 := by
  rw [iteratedPreimagePoly_def, natDegree_algebraMap, num_algebraMap, denom_algebraMap,
    Polynomial.iteratedPreimagePoly_one_right_infty]

/-- A rational function $\phi \in K(X)$ is *eventually stable* at $\alpha \in \mathbb{P}^1(K)$ if
the number of irreducible factors of its depth-$n$ preimage polynomial in $K[X]$, counted with
multiplicity, is bounded independently of $n \ge 1$. -/
def IsEventuallyStable (φ : RatFunc K) (α : P1 K) : Prop :=
  Polynomial.IsEventuallyStablePair φ.natDegree φ.num φ.denom α

/-- Definitional equality for `RatFunc.IsEventuallyStable`. -/
lemma isEventuallyStable_def (φ : RatFunc K) (α : P1 K) :
    φ.IsEventuallyStable α =
      Polynomial.IsEventuallyStablePair φ.natDegree φ.num φ.denom α := rfl

/-- Equivalence characterization of `RatFunc.IsEventuallyStable`. -/
@[simp, grind =] lemma isEventuallyStable_iff (φ : RatFunc K) (α : P1 K) :
    φ.IsEventuallyStable α ↔
      ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → (φ.iteratedPreimagePoly n α).irredFactorCount ≤ B := Iff.rfl

/-- Every polynomial $p \in K[X]$ viewed as a rational function is eventually stable at $\infty$. -/
lemma isEventuallyStable_algebraMap_infty (p : K[X]) :
    (algebraMap K[X] (RatFunc K) p).IsEventuallyStable P1.infty :=
  ⟨0, fun n _ ↦ by simp⟩

/-- A point $\alpha \in \mathbb{P}^1(K)$ is nonperiodic under `RatFunc.evalP1` if and only if
$\phi^{[r]}(\alpha) \neq \alpha$ for every $r \ge 1$. -/
lemma notMem_periodicPts_evalP1_iff (φ : RatFunc K) (α : P1 K) :
    α ∉ Function.periodicPts (φ.evalP1 K) ↔
      ∀ r : ℕ, 1 ≤ r → (φ.evalP1 K)^[r] α ≠ α := by
  simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt, not_exists,
    not_and, Nat.succ_le_iff]

private lemma exists_unit_mul_eq_of_isCoprime_div_eq {f₁ g₁ f₂ g₂ : K[X]}
    (h1 : IsCoprime f₁ g₁) (h2 : IsCoprime f₂ g₂) (hg1 : g₁ ≠ 0) (hg2 : g₂ ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) f₁ / algebraMap K[X] (RatFunc K) g₁ =
      algebraMap K[X] (RatFunc K) f₂ / algebraMap K[X] (RatFunc K) g₂) :
    ∃ c : K, c ≠ 0 ∧ f₁ = Polynomial.C c * f₂ ∧ g₁ = Polynomial.C c * g₂ := by
  have hcross : f₁ * g₂ = f₂ * g₁ := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    have hg1' : algebraMap K[X] (RatFunc K) g₁ ≠ 0 := RatFunc.algebraMap_ne_zero hg1
    have hg2' : algebraMap K[X] (RatFunc K) g₂ ≠ 0 := RatFunc.algebraMap_ne_zero hg2
    rwa [div_eq_div_iff hg1' hg2'] at heq
  have hdvd12 : g₁ ∣ g₂ := h1.symm.dvd_of_dvd_mul_left ⟨f₂, by rw [hcross, mul_comm]⟩
  have hdvd21 : g₂ ∣ g₁ := h2.symm.dvd_of_dvd_mul_left ⟨f₁, by rw [← hcross, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd21 hdvd12
  obtain ⟨c, hc_unit, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc : c ≠ 0 := hc_unit.ne_zero
  have hg : g₁ = Polynomial.C c * g₂ := by
    rw [← hu, ← hcu, mul_comm]
  have hf : f₁ = Polynomial.C c * f₂ := by
    apply mul_right_cancel₀ hg2
    rw [hcross, hg]
    ring
  exact ⟨c, hc, hf, hg⟩

private lemma iterate_C_mul_of_div_eq {φ : RatFunc K} {p q : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hφ : φ = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    ∃ c : K, c ≠ 0 ∧ p = Polynomial.C c * φ.num ∧ q = Polynomial.C c * φ.denom ∧
      max p.natDegree q.natDegree = φ.natDegree := by
  obtain ⟨c, hc, hp, hq'⟩ := exists_unit_mul_eq_of_isCoprime_div_eq hpq φ.isCoprime_num_denom
    hq φ.denom_ne_zero (hφ.symm.trans (RatFunc.num_div_denom φ).symm)
  refine ⟨c, hc, hp, hq', ?_⟩
  rw [natDegree_def, hp, hq', Polynomial.natDegree_C_mul hc, Polynomial.natDegree_C_mul hc]

/-- Coprime fraction invariance at an affine point `P1.finite a`: if $\phi = p / q$ with coprime
$p, q \in K[X]$ ($q \neq 0$) and $(f_n, g_n)$ is any coprime polynomial representation of the
$n$-th iterate fraction $p_n / q_n$ ($g_n \neq 0$, $q_n \neq 0$), then $f_n - C(a) g_n$ has the
same irreducible factor count as `φ.iteratedPreimagePoly n (P1.finite a)`. -/
theorem irredFactorCount_sub_C_mul_eq_iteratedPreimagePoly {φ : RatFunc K} {p q fₙ gₙ : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hφ : φ = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
    (n : ℕ) (hfg : IsCoprime fₙ gₙ) (hgₙ : gₙ ≠ 0)
    (hqₙ : Polynomial.iterateQ (max p.natDegree q.natDegree) p q n ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) fₙ / algebraMap K[X] (RatFunc K) gₙ =
      algebraMap K[X] (RatFunc K) (Polynomial.iterateP (max p.natDegree q.natDegree) p q n) /
        algebraMap K[X] (RatFunc K) (Polynomial.iterateQ (max p.natDegree q.natDegree) p q n))
    (a : K) :
    (fₙ - Polynomial.C a * gₙ).irredFactorCount =
      (φ.iteratedPreimagePoly n (P1.finite a)).irredFactorCount := by
  obtain ⟨c, hc, hp_eq, hq_eq, hdeg⟩ := iterate_C_mul_of_div_eq hpq hq hφ
  have hpair : Polynomial.IsRationalMapPair (max p.natDegree q.natDegree) p q :=
    ⟨Or.inr hq, rfl, hpq⟩
  obtain ⟨u, hu, hf_eq, hg_eq⟩ := exists_unit_mul_eq_of_isCoprime_div_eq hfg
    (hpair.isCoprime_iterate n) hgₙ hqₙ heq
  rw [hf_eq, hg_eq, hdeg, hp_eq, hq_eq, Polynomial.iterateP_C_mul, Polynomial.iterateQ_C_mul]
  have hrew : Polynomial.C u * (Polynomial.C (c ^ Nat.geomSumExp φ.natDegree n) *
        Polynomial.iterateP φ.natDegree φ.num φ.denom n) -
      Polynomial.C a * (Polynomial.C u * (Polynomial.C (c ^ Nat.geomSumExp φ.natDegree n) *
        Polynomial.iterateQ φ.natDegree φ.num φ.denom n)) =
      Polynomial.C (u * c ^ Nat.geomSumExp φ.natDegree n) *
        φ.iteratedPreimagePoly n (P1.finite a) := by
    rw [iteratedPreimagePoly_def, Polynomial.iteratedPreimagePoly_finite, Polynomial.C_mul]
    ring
  rw [hrew, Polynomial.irredFactorCount_C_mul (mul_ne_zero hu (pow_ne_zero _ hc))]

/-- Coprime fraction invariance at `P1.infty`: under the same hypotheses as
`RatFunc.irredFactorCount_sub_C_mul_eq_iteratedPreimagePoly`, the denominator $g_n$ has the same
irreducible factor count as `φ.iteratedPreimagePoly n P1.infty`. -/
theorem irredFactorCount_denom_eq_iteratedPreimagePoly_infty {φ : RatFunc K} {p q fₙ gₙ : K[X]}
    (hpq : IsCoprime p q) (hq : q ≠ 0)
    (hφ : φ = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
    (n : ℕ) (hfg : IsCoprime fₙ gₙ) (hgₙ : gₙ ≠ 0)
    (hqₙ : Polynomial.iterateQ (max p.natDegree q.natDegree) p q n ≠ 0)
    (heq : algebraMap K[X] (RatFunc K) fₙ / algebraMap K[X] (RatFunc K) gₙ =
      algebraMap K[X] (RatFunc K) (Polynomial.iterateP (max p.natDegree q.natDegree) p q n) /
        algebraMap K[X] (RatFunc K) (Polynomial.iterateQ (max p.natDegree q.natDegree) p q n)) :
    gₙ.irredFactorCount = (φ.iteratedPreimagePoly n P1.infty).irredFactorCount := by
  obtain ⟨c, hc, hp_eq, hq_eq, hdeg⟩ := iterate_C_mul_of_div_eq hpq hq hφ
  have hpair : Polynomial.IsRationalMapPair (max p.natDegree q.natDegree) p q :=
    ⟨Or.inr hq, rfl, hpq⟩
  obtain ⟨u, hu, _, hg_eq⟩ := exists_unit_mul_eq_of_isCoprime_div_eq hfg
    (hpair.isCoprime_iterate n) hgₙ hqₙ heq
  rw [hg_eq, hdeg, hp_eq, hq_eq, Polynomial.iterateQ_C_mul, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.irredFactorCount_C_mul (mul_ne_zero hu (pow_ne_zero _ hc)),
    iteratedPreimagePoly_def, Polynomial.iteratedPreimagePoly_infty]

end BasicInterface

section JonesLevyConjecture

universe u

/-- The Jones–Levy Eventual Stability Conjecture over a fixed field $K$: every rational function
$\phi \in K(X)$ of degree $\ge 2$ is eventually stable at every nonperiodic point
$\alpha \in \mathbb{P}^1(K)$. -/
def JonesLevyConjectureFor (K : Type*) [Field K] : Prop :=
  ∀ φ : RatFunc K, 2 ≤ φ.natDegree → ∀ α : P1 K,
    α ∉ Function.periodicPts (φ.evalP1 K) → φ.IsEventuallyStable α

/-- Definitional equality for `RatFunc.JonesLevyConjectureFor`. -/
lemma jonesLevyConjectureFor_def (K : Type*) [Field K] :
    JonesLevyConjectureFor K =
      (∀ φ : RatFunc K, 2 ≤ φ.natDegree → ∀ α : P1 K,
        α ∉ Function.periodicPts (φ.evalP1 K) → φ.IsEventuallyStable α) := rfl

/-- Equivalence characterization of `RatFunc.JonesLevyConjectureFor`. -/
@[simp, grind =] lemma jonesLevyConjectureFor_iff (K : Type*) [Field K] :
    JonesLevyConjectureFor K ↔
      ∀ φ : RatFunc K, 2 ≤ φ.natDegree → ∀ α : P1 K,
        α ∉ Function.periodicPts (φ.evalP1 K) → φ.IsEventuallyStable α := Iff.rfl

/-- The Jones–Levy Eventual Stability Conjecture over number fields: for every number field $K$,
every rational function $\phi \in K(X)$ of degree $\ge 2$ is eventually stable at every
nonperiodic point $\alpha \in \mathbb{P}^1(K)$. -/
def JonesLevyConjecture : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], JonesLevyConjectureFor K

/-- Definitional equality for `RatFunc.JonesLevyConjecture`. -/
lemma jonesLevyConjecture_def :
    JonesLevyConjecture.{u} =
      (∀ (K : Type u) [Field K] [NumberField K], JonesLevyConjectureFor K) := rfl

/-- Equivalence characterization of `RatFunc.JonesLevyConjecture`. -/
@[simp, grind =] lemma jonesLevyConjecture_iff :
    JonesLevyConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [NumberField K], JonesLevyConjectureFor K := Iff.rfl

/-- Conditional specialization of `RatFunc.JonesLevyConjecture` to a fixed number field $K$. -/
theorem jonesLevyConjectureFor_of_jonesLevyConjecture {K : Type u} [Field K] [NumberField K]
    (hJL : JonesLevyConjecture.{u}) : JonesLevyConjectureFor K :=
  hJL K

/-- Conditional specialization of `RatFunc.JonesLevyConjectureFor` to a given rational map $\phi$
and nonperiodic point $\alpha \in \mathbb{P}^1(K)$. -/
theorem isEventuallyStable_of_jonesLevyConjectureFor {K : Type*} [Field K]
    (hJL : JonesLevyConjectureFor K) {φ : RatFunc K} (hdeg : 2 ≤ φ.natDegree)
    {α : P1 K} (hα : α ∉ Function.periodicPts (φ.evalP1 K)) :
    φ.IsEventuallyStable α :=
  hJL φ hdeg α hα

end JonesLevyConjecture

section RationalWitnesses

private lemma polyIterate_X_sq (n : ℕ) :
    ((Polynomial.X ^ 2 : ℚ[X]).polyIterate n) = Polynomial.X ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.polyIterate_succ, ih, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
      mul_comm (2 ^ n) 2, ← pow_succ']

/-- The squaring map $X^2 \in \mathbb{Q}(X)$ has rational-function degree $2$. -/
lemma natDegree_X_sq_rat : ((RatFunc.X : RatFunc ℚ) ^ 2).natDegree = 2 := by
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h, natDegree_algebraMap, Polynomial.natDegree_X_pow]

/-- Over $\mathbb{Q}$, the affine point $\iota(-1) \in \mathbb{P}^1(\mathbb{Q})$ is nonperiodic
under $z \mapsto z^2$ (its orbit is $-1 \mapsto 1 \mapsto 1$). -/
lemma notMem_periodicPts_evalP1_X_sq_neg_one :
    P1.finite (-1 : ℚ) ∉ Function.periodicPts (((RatFunc.X : RatFunc ℚ) ^ 2).evalP1 ℚ) := by
  rw [notMem_periodicPts_evalP1_iff]
  intro r hr
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h, evalP1_iterate_algebraMap_finite, polyIterate_X_sq]
  simp only [map_pow, Polynomial.aeval_X, ne_eq, P1.finite_inj]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pow_succ', pow_mul, neg_one_sq, one_pow]
  norm_num

/-- Positive degree-$2$ witness over $\mathbb{Q}$: the squaring map $z \mapsto z^2$ is eventually
stable at the nonperiodic point $\iota(-1)$, since $X^{2^n} + 1 = \Phi_{2^{n+1}}(X)$ is irreducible
over $\mathbb{Q}$ for every $n \in \mathbb{N}$. -/
theorem isEventuallyStable_X_sq_neg_one :
    ((RatFunc.X : RatFunc ℚ) ^ 2).IsEventuallyStable (P1.finite (-1 : ℚ)) := by
  rw [isEventuallyStable_iff]
  refine ⟨1, fun n _ ↦ ?_⟩
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [h, iteratedPreimagePoly_algebraMap_finite, polyIterate_X_sq]
  have hcyc : Polynomial.X ^ (2 ^ n) - Polynomial.C (-1 : ℚ) =
      Polynomial.cyclotomic (2 ^ (n + 1)) ℚ := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [hcyc, Polynomial.irredFactorCount_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (pow_pos Nat.zero_lt_two (n + 1)))]

/-- Non-vacuity witness: there exist a degree-$2$ rational function $\phi \in \mathbb{Q}(X)$ and a
nonperiodic point $\alpha \in \mathbb{P}^1(\mathbb{Q})$ at which $\phi$ is eventually stable. -/
lemma exists_isEventuallyStable :
    ∃ (φ : RatFunc ℚ) (α : P1 ℚ), 2 ≤ φ.natDegree ∧
      α ∉ Function.periodicPts (φ.evalP1 ℚ) ∧ φ.IsEventuallyStable α :=
  ⟨RatFunc.X ^ 2, P1.finite (-1), by rw [natDegree_X_sq_rat],
    notMem_periodicPts_evalP1_X_sq_neg_one, isEventuallyStable_X_sq_neg_one⟩

/-- Negative degree-$2$ witness over $\mathbb{Q}$: the squaring map $z \mapsto z^2$ is not
eventually stable at the fixed point $\iota(0)$, since $X^{2^n}$ has $2^n$ irreducible factors. -/
theorem not_isEventuallyStable_X_sq_zero :
    ¬ ((RatFunc.X : RatFunc ℚ) ^ 2).IsEventuallyStable (P1.finite (0 : ℚ)) := by
  rw [isEventuallyStable_iff]
  rintro ⟨B, hB⟩
  have h : (RatFunc.X : RatFunc ℚ) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  have hcount : ∀ n : ℕ,
      (((RatFunc.X : RatFunc ℚ) ^ 2).iteratedPreimagePoly n (P1.finite 0)).irredFactorCount =
        2 ^ n := fun n ↦ by
    rw [h, iteratedPreimagePoly_algebraMap_finite, polyIterate_X_sq, map_zero, sub_zero,
      Polynomial.irredFactorCount_pow,
      Polynomial.irredFactorCount_of_irreducible Polynomial.irreducible_X, mul_one]
  have hle : 2 ^ (B + 1) ≤ B := by
    have hstep := hB (B + 1) (Nat.succ_le_succ (Nat.zero_le B))
    rwa [hcount (B + 1)] at hstep
  have hlt : B < 2 ^ (B + 1) := lt_trans (Nat.lt_succ_self B) (Nat.lt_two_pow_self)
  omega

/-- Non-tautology witness: there exist a degree-$2$ rational function $\phi \in \mathbb{Q}(X)$ and
a point $\alpha \in \mathbb{P}^1(\mathbb{Q})$ at which $\phi$ is not eventually stable. -/
lemma exists_not_isEventuallyStable :
    ∃ (φ : RatFunc ℚ) (α : P1 ℚ), 2 ≤ φ.natDegree ∧ ¬ φ.IsEventuallyStable α :=
  ⟨RatFunc.X ^ 2, P1.finite 0, by rw [natDegree_X_sq_rat], not_isEventuallyStable_X_sq_zero⟩

end RationalWitnesses

end RatFunc
