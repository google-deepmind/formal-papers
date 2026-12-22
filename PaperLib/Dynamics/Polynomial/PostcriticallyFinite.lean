module

public import PaperLib.Dynamics.Polynomial.CompositionRigidity
public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import TauCeti.Algebra.Polynomial.CriticalValues

/-!
# Polynomial Critical Points, Algebraic Riemann–Hurwitz, Post-Critical Sets, and Linear Conjugacy

This module develops critical loci, local degrees, the fiber degree identity and genus-zero
algebraic Riemann–Hurwitz formula, post-critical sets and post-critically finite polynomials, and
affine-linear polynomial conjugacy over commutative rings, integral domains, and fields, together
with bridges to `TauCeti`'s `Polynomial.criticalValues` and `Polynomial.IsLinear`.

## Main declarations
- `Polynomial.criticalPoints`, `Polynomial.localDegree`, `Polynomial.criticalPointsFinset`,
  `Polynomial.preimageFinset`, `Polynomial.preimageFinsetOfFinset`,
  `Polynomial.criticalPreimageFinset`: critical points, local degrees, and fiber/critical finsets.
- `Polynomial.image_criticalPoints_eq_criticalValues`,
  `Polynomial.criticalValues_subset_postCriticalSet`: bridges to `Polynomial.criticalValues`.
- `Polynomial.sum_localDegree_preimage_eq_natDegree`,
  `Polynomial.sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one`: fiber degree identity
  and algebraic Riemann–Hurwitz formula.
- `Polynomial.postCriticalSet`, `Polynomial.IsPostcriticallyFinite`: post-critical locus $P_f$ and
  post-critically finite polynomials.
- `Polynomial.IsLinearConjugacy`, `Polynomial.IsLinearlyConjugate`: affine-linear polynomial
  conjugacy, dynamical invariants, bridges to `Polynomial.IsLinear`, and quadratic normal-form
  uniqueness `Polynomial.existsUnique_isLinearlyConjugate_X_sq_add_C`.

## Source correspondence
- Section: `Polynomial.criticalPoints`,
  `Polynomial.localDegree`, `Polynomial.postCriticalSet`, `Polynomial.IsPostcriticallyFinite`,
  `Polynomial.IsLinearConjugacy`, `Polynomial.IsLinearlyConjugate`
- Definition: `Polynomial.criticalPoints`,
  `Polynomial.criticalPoints_def`, `Polynomial.mem_criticalPoints`, `Polynomial.localDegree`,
  `Polynomial.localDegree_def`, `Polynomial.localDegree_C`, `Polynomial.localDegree_zero`,
  `Polynomial.localDegree_X`, `Polynomial.criticalPointsFinset`,
  `Polynomial.criticalPointsFinset_def`, `Polynomial.preimageFinset`,
  `Polynomial.preimageFinset_def`, `Polynomial.preimageFinsetOfFinset`,
  `Polynomial.preimageFinsetOfFinset_def`, `Polynomial.criticalPreimageFinset`,
  `Polynomial.criticalPreimageFinset_def`
- Lemma: `Polynomial.isRoot_sub_C_eval`,
  `Polynomial.sub_C_ne_zero_of_one_le_natDegree`, `Polynomial.one_le_localDegree`,
  `Polynomial.one_lt_localDegree_iff_mem_criticalPoints`,
  `Polynomial.localDegree_eq_one_iff_notMem_criticalPoints`,
  `Polynomial.rootMultiplicity_derivative_eq_localDegree_sub_one`,
  `Polynomial.mem_criticalPointsFinset`, `Polynomial.coe_criticalPointsFinset`,
  `Polynomial.criticalPoints_finite`, `Polynomial.image_criticalPoints_eq_criticalValues`,
  `Polynomial.mem_preimageFinset`, `Polynomial.coe_preimageFinset`,
  `Polynomial.mem_preimageFinsetOfFinset`, `Polynomial.mem_criticalPreimageFinset`
- Theorem: `Polynomial.sum_localDegree_preimage_eq_natDegree`,
  `Polynomial.sum_localDegree_preimageFinsetOfFinset`,
  `Polynomial.sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one`,
  `Polynomial.card_criticalPreimageFinset_le_sum_localDegree_sub_one`,
  `Polynomial.sum_localDegree_sub_one_criticalPreimageFinset_le`,
  `Polynomial.localDegree_eq_two_of_card_criticalPointsFinset_eq`
- Definition: `Polynomial.postCriticalSet`,
  `Polynomial.postCriticalSet_def`, `Polynomial.mem_postCriticalSet`,
  `Polynomial.postCriticalSet_eq_iUnion_polyIterate`,
  `Polynomial.mem_postCriticalSet_iff_exists_polyIterate`, `Polynomial.IsPostcriticallyFinite`,
  `Polynomial.isPostcriticallyFinite_def`, `Polynomial.isPostcriticallyFinite_iff`
- Lemma: `Polynomial.image_criticalPoints_subset_postCriticalSet`,
  `Polynomial.criticalValues_subset_postCriticalSet`, `Polynomial.mapsTo_postCriticalSet`,
  `Polynomial.image_postCriticalSet_subset`, `Polynomial.criticalPoints_X_pow`,
  `Polynomial.postCriticalSet_X_pow`, `Polynomial.isPostcriticallyFinite_X_pow`,
  `Polynomial.exists_isPostcriticallyFinite`, `Polynomial.criticalPoints_X_sq_add_C`,
  `Polynomial.not_isPostcriticallyFinite_X_sq_add_one`,
  `Polynomial.exists_not_isPostcriticallyFinite`
- Definition: `Polynomial.IsLinearConjugacy`,
  `Polynomial.isLinearConjugacy_def`, `Polynomial.isLinearConjugacy_iff`,
  `Polynomial.IsLinearlyConjugate`, `Polynomial.isLinearlyConjugate_def`,
  `Polynomial.isLinearlyConjugate_iff`, `Polynomial.isLinearlyConjugate_iff_exists`
- Proposition: `Polynomial.IsLinearConjugacy.refl`,
  `Polynomial.IsLinearConjugacy.symm`, `Polynomial.IsLinearConjugacy.trans`,
  `Polynomial.IsLinearlyConjugate.refl`, `Polynomial.IsLinearlyConjugate.symm`,
  `Polynomial.IsLinearlyConjugate.trans`, `Polynomial.equivalence_isLinearlyConjugate`,
  `Polynomial.IsLinearConjugacy.C_mul_add_C_eq`, `Polynomial.IsLinearConjugacy.eval_eq`,
  `Polynomial.IsLinearConjugacy.polyIterate`, `Polynomial.IsLinearlyConjugate.polyIterate`,
  `Polynomial.IsLinearConjugacy.eval_polyIterate_eq`,
  `Polynomial.IsLinearConjugacy.iterate_eval_eq`, `Polynomial.IsLinearConjugacy.natDegree_eq`,
  `Polynomial.IsLinearlyConjugate.natDegree_eq`, `Polynomial.IsLinearConjugacy.derivative_eq`,
  `Polynomial.IsLinearConjugacy.derivative_eval_eq`,
  `Polynomial.IsLinearConjugacy.mem_criticalPoints_iff`,
  `Polynomial.IsLinearConjugacy.image_criticalPoints`,
  `Polynomial.IsLinearConjugacy.localDegree_eq`,
  `Polynomial.IsLinearConjugacy.image_postCriticalSet`,
  `Polynomial.IsLinearlyConjugate.isPostcriticallyFinite_iff`,
  `Polynomial.exists_isLinearlyConjugate_ne`, `Polynomial.not_isLinearConjugacy_X_sq_X`,
  `Polynomial.exists_not_isLinearlyConjugate`, `Polynomial.exists_isLinearConjugacy_monic`,
  `Polynomial.isLinearlyConjugate_X_sq_add_C_iff`,
  `Polynomial.exists_isLinearlyConjugate_X_sq_add_C`,
  `Polynomial.existsUnique_isLinearlyConjugate_X_sq_add_C`
- Lemma:
  `Polynomial.IsLinearConjugacy.isLinear`, `Polynomial.IsLinear.isLinearConjugacy`,
  `Polynomial.isLinearlyConjugate_iff_exists_isLinear`,
  `Polynomial.IsLinear.isLinearlyConjugate_comp_linearInv`
- Theorem:
  `Polynomial.rootMultiplicity_one_sub_sq_eq_localDegree`

## References

* Ramona Anton, Nicolae Mihalache, François Vigneron, *A short ODE proof of the Fundamental
  Theorem of Algebra*, arXiv:2304.03776 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section CriticalPointsAndLocalDegree

variable {R : Type*} [CommRing R]

/-- The set of critical points $\mathrm{Crit}(f) = \{c \in R \mid f'(c) = 0\}$ of a polynomial $f
\in R[X]$ over a commutative ring $R$. -/
def criticalPoints (f : R[X]) : Set R :=
  {c : R | f.derivative.eval c = 0}

/-- Definitional unfolding of `Polynomial.criticalPoints`. -/
lemma criticalPoints_def (f : R[X]) : f.criticalPoints = {c : R | f.derivative.eval c = 0} := rfl

/-- Over a commutative ring $R$, an element $c \in R$ belongs to `Polynomial.criticalPoints` of $f
\in R[X]$ if and only if $f'(c) = 0$. -/
@[simp, grind =] lemma mem_criticalPoints {f : R[X]} {c : R} :
    c ∈ f.criticalPoints ↔ f.derivative.eval c = 0 := Iff.rfl

/-- The local degree (order of vanishing / ramification multiplicity) $\mathrm{ord}_f(y)$ of a
polynomial $f \in R[X]$ at $y \in R$, defined as the root multiplicity of $y$ in $f(X) - C(f(y))$
(with `Polynomial.rootMultiplicity` convention $0$ on the zero polynomial). -/
noncomputable def localDegree (f : R[X]) (y : R) : ℕ :=
  (f - C (f.eval y)).rootMultiplicity y

/-- Definitional unfolding of `Polynomial.localDegree`. -/
lemma localDegree_def (f : R[X]) (y : R) :
    f.localDegree y = (f - C (f.eval y)).rootMultiplicity y := rfl

/-- The local degree of a constant polynomial $C(a) \in R[X]$ vanishes at every $y \in R$ under the
zero-polynomial `Polynomial.rootMultiplicity` convention. -/
@[simp] lemma localDegree_C (a y : R) : (C a).localDegree y = 0 := by
  simp only [localDegree_def, eval_C, sub_self, rootMultiplicity_zero]

/-- The local degree of $0 \in R[X]$ vanishes at every $y \in R$. -/
@[simp] lemma localDegree_zero (y : R) : (0 : R[X]).localDegree y = 0 := by
  simpa only [C_0] using localDegree_C (0 : R) y

/-- Over a nontrivial commutative ring $R$, the local degree of $X \in R[X]$ equals $1$ at every $y
\in R$. -/
@[simp] lemma localDegree_X [Nontrivial R] (y : R) : (X : R[X]).localDegree y = 1 := by
  classical
  rw [localDegree_def, eval_X, rootMultiplicity_X_sub_C]
  simp only [↓reduceIte]

/-- For any polynomial $f \in R[X]$ over a commutative ring $R$ and any $y \in R$, $y$ is a root of
$f(X) - C(f(y))$. -/
lemma isRoot_sub_C_eval (f : R[X]) (y : R) : (f - C (f.eval y)).IsRoot y := by
  simp only [IsRoot.def, eval_sub, eval_C, sub_self]

/-- Over a commutative ring $R$, if $f \in R[X]$ satisfies $\mathrm{natDegree}(f) \ge 1$, then $f -
C(z) \ne 0$ for every $z \in R$. -/
lemma sub_C_ne_zero_of_one_le_natDegree {f : R[X]} (hf : 1 ≤ f.natDegree) (z : R) :
    f - C z ≠ 0 := by
  intro h
  have hdeg : f.natDegree = (C z).natDegree := congr_arg natDegree (sub_eq_zero.mp h)
  rw [natDegree_C] at hdeg
  omega

/-- Over a commutative ring $R$, for any $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and any $y
\in R$, the local degree satisfies $\mathrm{ord}_f(y) \ge 1$. -/
lemma one_le_localDegree {f : R[X]} (hf : 1 ≤ f.natDegree) (y : R) : 1 ≤ f.localDegree y := by
  rw [localDegree_def, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero,
    rootMultiplicity_pos (sub_C_ne_zero_of_one_le_natDegree hf (f.eval y))]
  exact isRoot_sub_C_eval f y

/-- Over a commutative ring $R$, for any $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and any $y
\in R$, $\mathrm{ord}_f(y) > 1$ if and only if $y \in \mathrm{Crit}(f)$. -/
lemma one_lt_localDegree_iff_mem_criticalPoints {f : R[X]} (hf : 1 ≤ f.natDegree) (y : R) :
    1 < f.localDegree y ↔ y ∈ f.criticalPoints := by
  rw [localDegree_def, one_lt_rootMultiplicity_iff_isRoot (sub_C_ne_zero_of_one_le_natDegree hf _)]
  simp only [IsRoot.def, eval_sub, eval_C, sub_self, derivative_sub, derivative_C, sub_zero,
    mem_criticalPoints, true_and]

/-- Over a commutative ring $R$, for any $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and any $y
\in R$, $\mathrm{ord}_f(y) = 1$ if and only if $y \notin \mathrm{Crit}(f)$. -/
lemma localDegree_eq_one_iff_notMem_criticalPoints {f : R[X]} (hf : 1 ≤ f.natDegree) (y : R) :
    f.localDegree y = 1 ↔ y ∉ f.criticalPoints := by
  rw [← one_lt_localDegree_iff_mem_criticalPoints hf]
  have h1 : 1 ≤ f.localDegree y := one_le_localDegree hf y
  omega

/-- Over a commutative ring $R$ without zero divisors and of characteristic zero, for any $f \in
R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and any $y \in R$, the root multiplicity of $y$ in $f'$
equals $\mathrm{ord}_f(y) - 1$. -/
lemma rootMultiplicity_derivative_eq_localDegree_sub_one [NoZeroDivisors R] [CharZero R]
    {f : R[X]} (hf : 1 ≤ f.natDegree) (y : R) :
    f.derivative.rootMultiplicity y = f.localDegree y - 1 := by
  have hderiv : (f - C (f.eval y)).derivative = f.derivative := by
    simp only [derivative_sub, derivative_C, sub_zero]
  have hpos : 1 ≤ (f - C (f.eval y)).rootMultiplicity y := by
    rw [← localDegree_def]
    exact one_le_localDegree hf y
  rw [← hderiv, localDegree_def, derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors
    (isRoot_sub_C_eval f y)
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- Over an integral domain $R$ of characteristic zero, if $f \in R[X]$ satisfies
$\mathrm{natDegree}(f) \ge 1$ and $f(a) \in \{1, -1\}$, then the root multiplicity of $a$ in $1 -
f^2$ equals $\mathrm{ord}_f(a)$ (`Polynomial.localDegree`). -/
lemma rootMultiplicity_one_sub_sq_eq_localDegree [IsDomain R] [CharZero R] {f : R[X]}
    (hf : 1 ≤ f.natDegree) {a : R} (ha_sq : f.eval a = 1 ∨ f.eval a = -1) :
    rootMultiplicity a (1 - f ^ 2) = f.localDegree a := by
  have hfac : 1 - f ^ 2 = C (-1) * (f - C 1) * (f - C (-1)) := by
    rw [map_neg, map_one]
    ring
  have hC_ne : (C (-1) : R[X]) ≠ 0 := C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
  have hf1_ne : f - C 1 ≠ 0 := sub_C_ne_zero_of_one_le_natDegree hf 1
  have hfm1_ne : f - C (-1) ≠ 0 := sub_C_ne_zero_of_one_le_natDegree hf (-1)
  have hC_rm : rootMultiplicity a (C (-1)) = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot.def])
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hC_ne hf1_ne) hfm1_ne),
    rootMultiplicity_mul (mul_ne_zero hC_ne hf1_ne), hC_rm, zero_add]
  rcases ha_sq with ha1 | ham1
  · have hnot : ¬ IsRoot (f - C (-1)) a := by
      rw [IsRoot.def, eval_sub, eval_C, ha1, sub_neg_eq_add, one_add_one_eq_two]
      exact two_ne_zero
    rw [rootMultiplicity_eq_zero hnot, add_zero, localDegree_def, ha1]
  · have hnot : ¬ IsRoot (f - C 1) a := by
      rw [IsRoot.def, eval_sub, eval_C, ham1]
      intro h0
      have h2 : (2 : R) = 0 := by linear_combination -h0
      exact two_ne_zero h2
    rw [rootMultiplicity_eq_zero hnot, zero_add, localDegree_def, ham1]

/-- Over an integral domain $R$, for any polynomial $f \in R[X]$ with $f' \ne 0$, the critical
value image $f(\mathrm{Crit}(f))$ coincides with `Polynomial.criticalValues` in $R$. -/
theorem image_criticalPoints_eq_criticalValues [IsDomain R] {f : R[X]} (hf : f.derivative ≠ 0) :
    f.eval '' f.criticalPoints = f.criticalValues R := by
  ext y
  rw [Set.mem_image, mem_criticalValues_self_iff hf]
  simp only [mem_criticalPoints, IsRoot.def]

/-- Over an integral domain $R$, the finite critical set $\mathcal{C}(f)$ of $f \in R[X]$, defined
as the finite set of distinct roots of $f'$ in $R$. -/
noncomputable def criticalPointsFinset [IsDomain R] [DecidableEq R] (f : R[X]) : Finset R :=
  f.derivative.roots.toFinset

/-- Definitional unfolding of `Polynomial.criticalPointsFinset`. -/
lemma criticalPointsFinset_def [IsDomain R] [DecidableEq R] (f : R[X]) :
    f.criticalPointsFinset = f.derivative.roots.toFinset := rfl

/-- Over an integral domain $R$, for $f \in R[X]$ with $f' \ne 0$, membership in
`Polynomial.criticalPointsFinset` is equivalent to membership in `Polynomial.criticalPoints`. -/
@[simp, grind =] lemma mem_criticalPointsFinset [IsDomain R] [DecidableEq R] {f : R[X]}
    (hfd : f.derivative ≠ 0) {c : R} :
    c ∈ f.criticalPointsFinset ↔ c ∈ f.criticalPoints := by
  rw [criticalPointsFinset_def, Multiset.mem_toFinset, mem_roots hfd, IsRoot.def,
    mem_criticalPoints]

/-- Over an integral domain $R$ of characteristic zero, if $\mathrm{natDegree}(f) \ge 1$, then the
underlying set of `Polynomial.criticalPointsFinset` in $R$ equals `Polynomial.criticalPoints`. -/
@[simp] lemma coe_criticalPointsFinset [IsDomain R] [CharZero R] [DecidableEq R] {f : R[X]}
    (hf : 1 ≤ f.natDegree) :
    (f.criticalPointsFinset : Set R) = f.criticalPoints := by
  have hfd : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  ext c
  exact mem_criticalPointsFinset hfd

/-- Over an integral domain $R$ of characteristic zero, every polynomial $f \in R[X]$ with
$\mathrm{natDegree}(f) \ge 1$ has finitely many critical points. -/
lemma criticalPoints_finite [IsDomain R] [CharZero R] {f : R[X]} (hf : 1 ≤ f.natDegree) :
    f.criticalPoints.Finite := by
  classical
  rw [← coe_criticalPointsFinset hf]
  exact Finset.finite_toSet _

/-- Over an integral domain $R$, the finite fiber $f^{-1}_{\mathrm{fin}}(z_0)$ of $z_0 \in R$ under
$f \in R[X]$, defined as the finite set of distinct roots of $f - C(z_0)$ in $R$. -/
noncomputable def preimageFinset [IsDomain R] [DecidableEq R] (f : R[X]) (z₀ : R) : Finset R :=
  (f - C z₀).roots.toFinset

/-- Definitional unfolding of `Polynomial.preimageFinset`. -/
lemma preimageFinset_def [IsDomain R] [DecidableEq R] (f : R[X]) (z₀ : R) :
    f.preimageFinset z₀ = (f - C z₀).roots.toFinset := rfl

/-- Over an integral domain $R$, for $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and $z_0 \in
R$, $c \in f^{-1}_{\mathrm{fin}}(z_0)$ if and only if $f(c) = z_0$. -/
@[simp, grind =]
lemma mem_preimageFinset [IsDomain R] [DecidableEq R] {f : R[X]} (hf : 1 ≤ f.natDegree) {z₀ c : R} :
    c ∈ f.preimageFinset z₀ ↔ f.eval c = z₀ := by
  rw [preimageFinset_def, Multiset.mem_toFinset,
    mem_roots (sub_C_ne_zero_of_one_le_natDegree hf z₀), IsRoot.def, eval_sub, eval_C, sub_eq_zero]

/-- Over an integral domain $R$, for $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and $z_0 \in
R$, the underlying set of `Polynomial.preimageFinset` equals $f^{-1}(\{z_0\})$. -/
@[simp] lemma coe_preimageFinset [IsDomain R] [DecidableEq R] {f : R[X]} (hf : 1 ≤ f.natDegree)
    (z₀ : R) :
    (f.preimageFinset z₀ : Set R) = f.eval ⁻¹' {z₀} := by
  ext c
  simp only [Finset.mem_coe, mem_preimageFinset hf, Set.mem_preimage, Set.mem_singleton_iff]

/-- Over an integral domain $R$, the finite preimage $f^{-1}_{\mathrm{fin}}(S_0)$ of a finite set
$S_0 \subseteq R$ under $f \in R[X]$. -/
noncomputable def preimageFinsetOfFinset [IsDomain R] [DecidableEq R] (f : R[X])
    (S₀ : Finset R) : Finset R :=
  S₀.biUnion f.preimageFinset

/-- Definitional unfolding of `Polynomial.preimageFinsetOfFinset`. -/
lemma preimageFinsetOfFinset_def [IsDomain R] [DecidableEq R] (f : R[X]) (S₀ : Finset R) :
    f.preimageFinsetOfFinset S₀ = S₀.biUnion f.preimageFinset := rfl

/-- Over an integral domain $R$, for $f \in R[X]$ with $\mathrm{natDegree}(f) \ge 1$ and finite
$S_0 \subseteq R$, $x \in f^{-1}_{\mathrm{fin}}(S_0)$ if and only if $f(x) \in S_0$. -/
@[simp, grind =] lemma mem_preimageFinsetOfFinset [IsDomain R] [DecidableEq R] {f : R[X]}
    (hf : 1 ≤ f.natDegree) {S₀ : Finset R} {x : R} :
    x ∈ f.preimageFinsetOfFinset S₀ ↔ f.eval x ∈ S₀ := by
  simp only [preimageFinsetOfFinset_def, Finset.mem_biUnion, mem_preimageFinset hf]
  exact ⟨fun ⟨a, ha, hxa⟩ ↦ hxa ▸ ha, fun hx ↦ ⟨f.eval x, hx, rfl⟩⟩

/-- Over an integral domain $R$, the finite critical preimage $\Gamma(f, S_0) = \{c \in
\mathcal{C}(f) \mid f(c) \in S_0\}$ above $S_0$. -/
noncomputable def criticalPreimageFinset [IsDomain R] [DecidableEq R] (f : R[X])
    (S₀ : Finset R) : Finset R :=
  f.criticalPointsFinset.filter (fun c ↦ f.eval c ∈ S₀)

/-- Definitional unfolding of `Polynomial.criticalPreimageFinset`. -/
lemma criticalPreimageFinset_def [IsDomain R] [DecidableEq R] (f : R[X]) (S₀ : Finset R) :
    f.criticalPreimageFinset S₀ = f.criticalPointsFinset.filter (fun c ↦ f.eval c ∈ S₀) := rfl

/-- Over an integral domain $R$ of characteristic zero, for $f \in R[X]$ with
$\mathrm{natDegree}(f) \ge 1$ and $S_0 \subseteq R$, $c \in \Gamma(f, S_0)$ if and only if $c \in
\mathrm{Crit}(f)$ and $f(c) \in S_0$. -/
@[simp, grind =]
lemma mem_criticalPreimageFinset [IsDomain R] [CharZero R] [DecidableEq R] {f : R[X]}
    (hf : 1 ≤ f.natDegree) {S₀ : Finset R} {c : R} :
    c ∈ f.criticalPreimageFinset S₀ ↔ c ∈ f.criticalPoints ∧ f.eval c ∈ S₀ := by
  have hfd : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  simp only [criticalPreimageFinset_def, Finset.mem_filter, mem_criticalPointsFinset hfd]

/-- Over an integral domain $R$ of characteristic zero, for $f \in R[X]$ with
$\mathrm{natDegree}(f) \ge 1$, $\#\Gamma(f, S_0) \le \sum_{c \in \Gamma(f, S_0)} (\mathrm{ord}_f(c)
- 1)$. -/
lemma card_criticalPreimageFinset_le_sum_localDegree_sub_one [IsDomain R] [CharZero R]
    [DecidableEq R] {f : R[X]} (hf : 1 ≤ f.natDegree) (S₀ : Finset R) :
    (f.criticalPreimageFinset S₀).card ≤
      ∑ c ∈ f.criticalPreimageFinset S₀, (f.localDegree c - 1) := by
  calc (f.criticalPreimageFinset S₀).card
      = ∑ _ ∈ f.criticalPreimageFinset S₀, 1 := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ c ∈ f.criticalPreimageFinset S₀, (f.localDegree c - 1) := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcrit : c ∈ f.criticalPoints := ((mem_criticalPreimageFinset hf).mp hc).1
      have hlt : 1 < f.localDegree c := (one_lt_localDegree_iff_mem_criticalPoints hf c).mpr hcrit
      omega

end CriticalPointsAndLocalDegree

section AlgebraicRiemannHurwitz

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Fiber degree identity: over an algebraically closed field $K$, for any $f \in K[X]$ with
$\mathrm{natDegree}(f) \ge 1$ and any $z_0 \in K$, the local degrees across the fiber
$f^{-1}_{\mathrm{fin}}(z_0)$ sum to $\mathrm{natDegree}(f)$. -/
theorem sum_localDegree_preimage_eq_natDegree {f : K[X]} (hf : 1 ≤ f.natDegree) (z₀ : K) :
    ∑ c ∈ f.preimageFinset z₀, f.localDegree c = f.natDegree := by
  have hcongr : ∑ c ∈ f.preimageFinset z₀, f.localDegree c =
      ∑ c ∈ (f - C z₀).roots.toFinset, (f - C z₀).roots.count c := by
    rw [preimageFinset_def]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [← preimageFinset_def] at hc
    have hc' : f.eval c = z₀ := (mem_preimageFinset hf).mp hc
    rw [localDegree_def, hc', count_roots]
  rw [hcongr, Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_sub_C]

/-- Over an algebraically closed field $K$, for any $f \in K[X]$ with $\mathrm{natDegree}(f) \ge 1$
and any finite set $S_0 \subseteq K$, the local degrees across $f^{-1}_{\mathrm{fin}}(S_0)$ sum to
$\mathrm{natDegree}(f) \cdot \#S_0$. -/
lemma sum_localDegree_preimageFinsetOfFinset {f : K[X]} (hf : 1 ≤ f.natDegree) (S₀ : Finset K) :
    ∑ c ∈ f.preimageFinsetOfFinset S₀, f.localDegree c = f.natDegree * S₀.card := by
  rw [preimageFinsetOfFinset_def, Finset.sum_biUnion]
  · simp_rw [sum_localDegree_preimage_eq_natDegree hf, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro z₁ _ z₂ _ hz12
    exact Finset.disjoint_left.mpr fun c hc1 hc2 ↦
      hz12 (((mem_preimageFinset hf).mp hc1).symm.trans ((mem_preimageFinset hf).mp hc2))

/-- Algebraic genus-zero Riemann–Hurwitz formula: over an algebraically closed field $K$ of
characteristic zero, for any $f \in K[X]$ with $\mathrm{natDegree}(f) \ge 1$, $\sum_{c \in
\mathcal{C}(f)} (\mathrm{ord}_f(c) - 1) = \mathrm{natDegree}(f) - 1$. -/
theorem sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one [CharZero K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) :
    ∑ c ∈ f.criticalPointsFinset, (f.localDegree c - 1) = f.natDegree - 1 := by
  have hcongr : ∑ c ∈ f.criticalPointsFinset, (f.localDegree c - 1) =
      ∑ c ∈ f.derivative.roots.toFinset, f.derivative.roots.count c := by
    rw [criticalPointsFinset_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [count_roots, rootMultiplicity_derivative_eq_localDegree_sub_one hf]
  rw [hcongr, Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_derivative]

/-- Over an algebraically closed field $K$ of characteristic zero, for any $f \in K[X]$ with
$\mathrm{natDegree}(f) \ge 1$ and any finite set $S_0 \subseteq K$, $\sum_{c \in \Gamma(f, S_0)}
(\mathrm{ord}_f(c) - 1) \le \mathrm{natDegree}(f) - 1$. -/
lemma sum_localDegree_sub_one_criticalPreimageFinset_le [CharZero K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (S₀ : Finset K) :
    ∑ c ∈ f.criticalPreimageFinset S₀, (f.localDegree c - 1) ≤ f.natDegree - 1 := by
  rw [← sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hf, criticalPreimageFinset_def]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Over an algebraically closed field $K$ of characteristic zero, if $f \in K[X]$ satisfies
$\mathrm{natDegree}(f) \ge 1$ and $\#\mathcal{C}(f) = \mathrm{natDegree}(f) - 1$, then every
critical point $c \in \mathrm{Crit}(f)$ is simple ($\mathrm{ord}_f(c) = 2$). -/
lemma localDegree_eq_two_of_card_criticalPointsFinset_eq [CharZero K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hcrit_card : f.criticalPointsFinset.card = f.natDegree - 1) {c : K}
    (hc : c ∈ f.criticalPoints) :
    f.localDegree c = 2 := by
  have hfd : f.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcFin : c ∈ f.criticalPointsFinset := (mem_criticalPointsFinset hfd).mpr hc
  have hge : ∀ x ∈ f.criticalPointsFinset, 1 ≤ f.localDegree x - 1 := by
    intro x hx
    have hx' : x ∈ f.criticalPoints := (mem_criticalPointsFinset hfd).mp hx
    have hlt : 1 < f.localDegree x := (one_lt_localDegree_iff_mem_criticalPoints hf x).mpr hx'
    omega
  have hsum1 : ∑ x ∈ f.criticalPointsFinset, (f.localDegree x - 1) =
      ∑ _ ∈ f.criticalPointsFinset, 1 := by
    rw [sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hf, Finset.sum_const,
      smul_eq_mul, mul_one, hcrit_card]
  have heq1 := (Finset.sum_eq_sum_iff_of_le hge).mp hsum1.symm c hcFin
  omega

end AlgebraicRiemannHurwitz

section PostCriticalSet

section CommRing

variable {R : Type*} [CommRing R]

/-- The post-critical set $P_f = \bigcup_{n \ge 1} f^n(\mathrm{Crit}(f))$ of a polynomial $f \in
R[X]$ over a commutative ring $R$. -/
def postCriticalSet (f : R[X]) : Set R :=
  ⋃ n ≥ 1, (f.eval^[n]) '' f.criticalPoints

/-- Definitional unfolding of `Polynomial.postCriticalSet`. -/
lemma postCriticalSet_def (f : R[X]) :
    f.postCriticalSet = ⋃ n ≥ 1, (f.eval^[n]) '' f.criticalPoints := rfl

/-- Over a commutative ring $R$, an element $z \in R$ belongs to `Polynomial.postCriticalSet` of $f
\in R[X]$ if and only if $z = f^n(c)$ for some $n \ge 1$ and $c \in \mathrm{Crit}(f)$. -/
@[simp, grind =] lemma mem_postCriticalSet {f : R[X]} {z : R} :
    z ∈ f.postCriticalSet ↔ ∃ n ≥ 1, ∃ c ∈ f.criticalPoints, (f.eval^[n]) c = z := by
  simp [postCriticalSet_def]

/-- Over a commutative ring $R$, the post-critical set $P_f$ equals the union over $n \ge 1$ of the
images of $\mathrm{Crit}(f)$ under the polynomial iterates $f^{[n]}$ (`Polynomial.polyIterate`). -/
lemma postCriticalSet_eq_iUnion_polyIterate (f : R[X]) :
    f.postCriticalSet = ⋃ n ≥ 1, (f.polyIterate n).eval '' f.criticalPoints := by
  ext z
  simp only [mem_postCriticalSet, Set.mem_iUnion, Set.mem_image, eval_polyIterate, exists_prop]

/-- Over a commutative ring $R$, $z \in P_f$ if and only if $(f^{[n]})(c) = z$
(`Polynomial.polyIterate`) for some $n \ge 1$ and $c \in \mathrm{Crit}(f)$. -/
lemma mem_postCriticalSet_iff_exists_polyIterate {f : R[X]} {z : R} : z ∈ f.postCriticalSet ↔
      ∃ n ≥ 1, ∃ c ∈ f.criticalPoints, (f.polyIterate n).eval c = z := by
  simp only [mem_postCriticalSet, eval_polyIterate]

/-- A polynomial $f \in R[X]$ over a commutative ring $R$ is post-critically finite if its
post-critical set $P_f$ is finite. -/
def IsPostcriticallyFinite (f : R[X]) : Prop :=
  f.postCriticalSet.Finite

/-- Definitional unfolding of `Polynomial.IsPostcriticallyFinite`. -/
lemma isPostcriticallyFinite_def (f : R[X]) :
    f.IsPostcriticallyFinite = f.postCriticalSet.Finite := rfl

/-- Simp characterization of `Polynomial.IsPostcriticallyFinite`. -/
@[simp, grind =] lemma isPostcriticallyFinite_iff {f : R[X]} :
    f.IsPostcriticallyFinite ↔ f.postCriticalSet.Finite := Iff.rfl

/-- Over a commutative ring $R$, the critical values $f(\mathrm{Crit}(f))$ are contained in the
post-critical set $P_f$. -/
lemma image_criticalPoints_subset_postCriticalSet (f : R[X]) :
    f.eval '' f.criticalPoints ⊆ f.postCriticalSet := by
  rintro _ ⟨c, hc, rfl⟩
  exact mem_postCriticalSet.mpr ⟨1, le_rfl, c, hc, rfl⟩

/-- Over an integral domain $R$, `Polynomial.criticalValues` of $f \in R[X]$ in $R$ is contained in
`Polynomial.postCriticalSet`. -/
theorem criticalValues_subset_postCriticalSet [IsDomain R] (f : R[X]) :
    f.criticalValues R ⊆ f.postCriticalSet := by
  intro y hy
  rcases mem_criticalValues.mp hy with ⟨c, hc, rfl⟩
  refine image_criticalPoints_subset_postCriticalSet f ⟨c, ?_, by simp⟩
  rw [mem_criticalPoints]
  simpa using aeval_eq_zero_of_mem_rootSet hc

/-- Over a commutative ring $R$, the post-critical set $P_f$ is forward-invariant under evaluation
of $f$. -/
lemma mapsTo_postCriticalSet (f : R[X]) :
    Set.MapsTo f.eval f.postCriticalSet f.postCriticalSet := by
  intro z hz
  rcases mem_postCriticalSet.mp hz with ⟨n, hn, c, hc, rfl⟩
  refine mem_postCriticalSet.mpr ⟨n + 1, by omega, c, hc, ?_⟩
  rw [Function.iterate_succ_apply']

/-- Over a commutative ring $R$, the image $f(P_f)$ is contained in $P_f$. -/
lemma image_postCriticalSet_subset (f : R[X]) : f.eval '' f.postCriticalSet ⊆ f.postCriticalSet :=
  (mapsTo_postCriticalSet f).image_subset

/-- Over an integral domain $R$ of characteristic zero, the critical locus of $X^d \in R[X]$ equals
$\{0\}$ whenever $d \ge 2$. -/
@[simp] theorem criticalPoints_X_pow [IsDomain R] [CharZero R] {d : ℕ} (hd : 2 ≤ d) :
    criticalPoints (X ^ d : R[X]) = {0} := by
  ext c
  simp only [mem_criticalPoints, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X,
    mul_eq_zero, Set.mem_singleton_iff]
  have hd0 : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hd0, show d - 1 ≠ 0 by omega]

/-- Over an integral domain $R$ of characteristic zero, the post-critical set of the power map $X^d
\in R[X]$ ($d \ge 2$) equals $\{0\}$. -/
@[simp] theorem postCriticalSet_X_pow [IsDomain R] [CharZero R] {d : ℕ} (hd : 2 ≤ d) :
    postCriticalSet (X ^ d : R[X]) = {0} := by
  ext z
  simp only [mem_postCriticalSet, criticalPoints_X_pow hd, Set.mem_singleton_iff, exists_eq_left]
  have hiter : ∀ n ≥ 1, (((X ^ d : R[X]).eval)^[n] (0 : R)) = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [zero_pow (by omega : d ≠ 0)]
      · rw [Function.iterate_succ_apply', ih (by omega), eval_pow, eval_X,
          zero_pow (by omega : d ≠ 0)]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hiter n hn
  · rintro rfl
    exact ⟨1, le_rfl, hiter 1 le_rfl⟩

/-- Over an integral domain $R$ of characteristic zero, the power map $X^d \in R[X]$ ($d \ge 2$) is
post-critically finite. -/
theorem isPostcriticallyFinite_X_pow [IsDomain R] [CharZero R] {d : ℕ} (hd : 2 ≤ d) :
    IsPostcriticallyFinite (X ^ d : R[X]) := by
  rw [isPostcriticallyFinite_iff, postCriticalSet_X_pow hd]
  exact Set.finite_singleton 0

/-- Over an integral domain $R$ of characteristic zero, the critical locus of $X^2 + C(c)$ is
$\{0\}$ for every $c \in R$. -/
@[simp] theorem criticalPoints_X_sq_add_C [IsDomain R] [CharZero R] (c : R) :
    (X ^ 2 + C c).criticalPoints = {0} := by
  ext x
  simp [mem_criticalPoints]

/-- Over any commutative ring $R$ of characteristic zero, the quadratic polynomial $X^2 + 1 \in
R[X]$ is not post-critically finite. -/
theorem not_isPostcriticallyFinite_X_sq_add_one [CharZero R] :
    ¬ IsPostcriticallyFinite (X ^ 2 + 1 : R[X]) := by
  rw [isPostcriticallyFinite_iff, ← Set.Infinite]
  let g : ℕ → ℕ := fun m ↦ m ^ 2 + 1
  have hiter : ∀ n : ℕ, ((X ^ 2 + 1 : R[X]).eval^[n] (0 : R)) = ((g^[n] 0 : ℕ) : R) := by
    intro n
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [g]
  have hmono : StrictMono (fun n : ℕ ↦ g^[n + 1] 0) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [Function.iterate_succ_apply' g (n + 1) 0]
      exact Nat.lt_succ_of_le (Nat.le_self_pow (by decide) _)
  have hinj : Function.Injective (fun n : ℕ ↦ ((X ^ 2 + 1 : R[X]).eval^[n + 1] (0 : R))) := by
    intro m n hmn
    dsimp only at hmn
    rw [hiter (m + 1), hiter (n + 1)] at hmn
    exact hmono.injective (Nat.cast_injective hmn)
  have hmem : ∀ n : ℕ,
      ((X ^ 2 + 1 : R[X]).eval^[n + 1] (0 : R)) ∈ (X ^ 2 + 1 : R[X]).postCriticalSet := by
    intro n
    refine mem_postCriticalSet.mpr ⟨n + 1, by omega, 0, ?_, rfl⟩
    simp [mem_criticalPoints]
  exact Set.infinite_of_injective_forall_mem hinj hmem

end CommRing

/-- Concrete satisfiability witness for `Polynomial.IsPostcriticallyFinite` of degree at least $2$
over $\mathbb{Z}$. -/
theorem exists_isPostcriticallyFinite : ∃ f : ℤ[X], 2 ≤ f.natDegree ∧ f.IsPostcriticallyFinite :=
  ⟨X ^ 2, by simp, isPostcriticallyFinite_X_pow le_rfl⟩

/-- Concrete non-tautology witness for `Polynomial.IsPostcriticallyFinite` of degree at least $2$
over $\mathbb{Z}$. -/
theorem exists_not_isPostcriticallyFinite :
    ∃ f : ℤ[X], 2 ≤ f.natDegree ∧ ¬ f.IsPostcriticallyFinite :=
  ⟨X ^ 2 + 1, by simp, not_isPostcriticallyFinite_X_sq_add_one⟩

end PostCriticalSet

section LinearConjugacy

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring $R$, the pair $(a, b) \in R^2$ is an explicit linear conjugacy from $f
\in R[X]$ to $g \in R[X]$ if $a \in R^\times$ is a unit and $(C(a) X + C(b)) \circ f = g \circ
(C(a) X + C(b))$. -/
def IsLinearConjugacy (f g : R[X]) (a b : R) : Prop :=
  IsUnit a ∧ (C a * X + C b).comp f = g.comp (C a * X + C b)

/-- Definitional unfolding of `Polynomial.IsLinearConjugacy`. -/
lemma isLinearConjugacy_def (f g : R[X]) (a b : R) :
    f.IsLinearConjugacy g a b = (IsUnit a ∧ (C a * X + C b).comp f = g.comp (C a * X + C b)) := rfl

/-- Simp characterization of `Polynomial.IsLinearConjugacy`. -/
@[simp, grind =] lemma isLinearConjugacy_iff {f g : R[X]} {a b : R} :
    f.IsLinearConjugacy g a b ↔ IsUnit a ∧ (C a * X + C b).comp f = g.comp (C a * X + C b) :=
  Iff.rfl

/-- Two polynomials $f, g \in R[X]$ over a commutative ring $R$ are linearly conjugate if there
exist $a, b \in R$ forming an explicit linear conjugacy from $f$ to $g$. -/
def IsLinearlyConjugate (f g : R[X]) : Prop :=
  ∃ a b : R, f.IsLinearConjugacy g a b

/-- Definitional unfolding of `Polynomial.IsLinearlyConjugate`. -/
lemma isLinearlyConjugate_def (f g : R[X]) :
    f.IsLinearlyConjugate g = ∃ a b : R, f.IsLinearConjugacy g a b := rfl

/-- Simp characterization of `Polynomial.IsLinearlyConjugate` via `Polynomial.IsLinearConjugacy`. -/
@[simp, grind =] lemma isLinearlyConjugate_iff {f g : R[X]} :
    f.IsLinearlyConjugate g ↔ ∃ a b : R, f.IsLinearConjugacy g a b := Iff.rfl

/-- Expanded characterization of `Polynomial.IsLinearlyConjugate`. -/
lemma isLinearlyConjugate_iff_exists {f g : R[X]} : f.IsLinearlyConjugate g ↔
      ∃ a b : R, IsUnit a ∧ (C a * X + C b).comp f = g.comp (C a * X + C b) := Iff.rfl

/-- Over a nontrivial commutative ring $R$, the affine polynomial $C(a) X + C(b)$ of an explicit
linear conjugacy `Polynomial.IsLinearConjugacy` satisfies `Polynomial.IsLinear`. -/
theorem IsLinearConjugacy.isLinear [Nontrivial R] {f g : R[X]} {a b : R}
    (h : f.IsLinearConjugacy g a b) :
    (C a * X + C b).IsLinear :=
  isLinear_C_mul_X_add_C_of_isUnit h.1 b

/-- Every polynomial $f \in R[X]$ over a commutative ring $R$ is explicitly linearly conjugate to
itself via $(1, 0)$. -/
lemma IsLinearConjugacy.refl (f : R[X]) : f.IsLinearConjugacy f 1 0 := by
  refine ⟨isUnit_one, ?_⟩
  simp only [map_one, one_mul, map_zero, add_zero, X_comp, comp_X]

private lemma isUnit_ringInverse {a : R} (ha : IsUnit a) : IsUnit (Ring.inverse a) := by
  rcases ha with ⟨u, rfl⟩
  exact Ring.inverse_unit u ▸ Units.isUnit u⁻¹

/-- Symmetry of explicit linear conjugacy over a commutative ring $R$: if $(a, b)$ conjugates $f$
to $g$, then $(\mathrm{Ring.inverse}(a), -\mathrm{Ring.inverse}(a) b)$ conjugates $g$ to $f$. -/
lemma IsLinearConjugacy.symm {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) :
    g.IsLinearConjugacy f (Ring.inverse a) (-Ring.inverse a * b) := by
  rcases h with ⟨ha, hcomp⟩
  let q := C (Ring.inverse a) * X + C (-Ring.inverse a * b)
  refine ⟨isUnit_ringInverse ha, ?_⟩
  calc q.comp g = (q.comp (g.comp (C a * X + C b))).comp q := by
        rw [comp_assoc, comp_assoc, linear_comp_inv_linear ha, comp_X]
    _ = (q.comp ((C a * X + C b).comp f)).comp q := by rw [hcomp]
    _ = f.comp q := by rw [← comp_assoc q, inv_linear_comp_linear ha, X_comp]

/-- Transitivity of explicit linear conjugacy over a commutative ring $R$. -/
lemma IsLinearConjugacy.trans {f g p : R[X]} {a b c d : R}
    (h1 : f.IsLinearConjugacy g a b) (h2 : g.IsLinearConjugacy p c d) :
    f.IsLinearConjugacy p (c * a) (c * b + d) := by
  rcases h1 with ⟨ha, hcomp1⟩
  rcases h2 with ⟨hc, hcomp2⟩
  refine ⟨hc.mul ha, ?_⟩
  rw [← linear_comp_linear, comp_assoc, hcomp1, ← comp_assoc, hcomp2, comp_assoc]

/-- Reflexivity of `Polynomial.IsLinearlyConjugate` over a commutative ring $R$. -/
@[refl] lemma IsLinearlyConjugate.refl (f : R[X]) : f.IsLinearlyConjugate f :=
  ⟨1, 0, IsLinearConjugacy.refl f⟩

/-- Symmetry of `Polynomial.IsLinearlyConjugate` over a commutative ring $R$. -/
@[symm] lemma IsLinearlyConjugate.symm {f g : R[X]} (h : f.IsLinearlyConjugate g) :
    g.IsLinearlyConjugate f :=
  let ⟨a, b, hab⟩ := h; ⟨Ring.inverse a, -Ring.inverse a * b, hab.symm⟩

/-- Transitivity of `Polynomial.IsLinearlyConjugate` over a commutative ring $R$. -/
@[trans] lemma IsLinearlyConjugate.trans {f g p : R[X]}
    (h1 : f.IsLinearlyConjugate g) (h2 : g.IsLinearlyConjugate p) : f.IsLinearlyConjugate p :=
  let ⟨a, b, hab⟩ := h1; let ⟨c, d, hcd⟩ := h2; ⟨c * a, c * b + d, hab.trans hcd⟩

/-- `Polynomial.IsLinearlyConjugate` is an equivalence relation on $R[X]$ over any commutative ring
$R$. -/
lemma equivalence_isLinearlyConjugate : Equivalence (IsLinearlyConjugate (R := R)) :=
  ⟨IsLinearlyConjugate.refl, IsLinearlyConjugate.symm, IsLinearlyConjugate.trans⟩

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $C(a) f + C(b) = g \circ
(C(a) X + C(b))$. -/
lemma IsLinearConjugacy.C_mul_add_C_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) :
    C a * f + C b = g.comp (C a * X + C b) := by
  simpa only [add_comp, mul_comp, C_comp, X_comp] using h.2

/-- Pointwise evaluation relation for explicitly linearly conjugate polynomials over a commutative
ring $R$: $a f(x) + b = g(a x + b)$ for all $x \in R$. -/
lemma IsLinearConjugacy.eval_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) (x : R) :
    a * f.eval x + b = g.eval (a * x + b) := by
  have hval := congr_arg (fun p : R[X] ↦ p.eval x) h.C_mul_add_C_eq
  simpa only [eval_add, eval_mul, eval_C, eval_comp, eval_X] using hval

/-- Explicit linear conjugacy over a commutative ring $R$ commutes with `Polynomial.polyIterate`:
if $(a, b)$ conjugates $f$ to $g$, then $(a, b)$ conjugates $f^{[n]}$ to $g^{[n]}$ for all $n \in
\mathbb{N}$. -/
lemma IsLinearConjugacy.polyIterate {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) (n : ℕ) :
    (f.polyIterate n).IsLinearConjugacy (g.polyIterate n) a b := by
  refine ⟨h.1, ?_⟩
  induction n with
  | zero => simp only [polyIterate_zero, comp_X, X_comp]
  | succ n ih =>
    rw [polyIterate_succ, polyIterate_succ, ← comp_assoc, h.2, comp_assoc, ih, ← comp_assoc]

/-- Linear conjugacy over a commutative ring $R$ is preserved under `Polynomial.polyIterate`. -/
lemma IsLinearlyConjugate.polyIterate {f g : R[X]} (h : f.IsLinearlyConjugate g) (n : ℕ) :
    (f.polyIterate n).IsLinearlyConjugate (g.polyIterate n) :=
  let ⟨a, b, hab⟩ := h; ⟨a, b, hab.polyIterate n⟩

/-- Polynomial-iterate evaluation relation for explicitly linearly conjugate polynomials over a
commutative ring $R$: $a (f^{[n]})(x) + b = (g^{[n]})(a x + b)$ for all $n \in \mathbb{N}$. -/
lemma IsLinearConjugacy.eval_polyIterate_eq {f g : R[X]} {a b : R}
    (h : f.IsLinearConjugacy g a b) (n : ℕ) (x : R) :
    a * (f.polyIterate n).eval x + b = (g.polyIterate n).eval (a * x + b) :=
  (h.polyIterate n).eval_eq x

/-- Iterated evaluation relation for explicitly linearly conjugate polynomials over a commutative
ring $R$: $a f^n(x) + b = g^n(a x + b)$ for all $n \in \mathbb{N}$. -/
lemma IsLinearConjugacy.iterate_eval_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b)
    (n : ℕ) (x : R) :
    a * (f.eval^[n] x) + b = g.eval^[n] (a * x + b) := by
  simpa only [eval_polyIterate] using h.eval_polyIterate_eq n x

/-- Explicit linear conjugacy over a commutative ring $R$ preserves `Polynomial.natDegree`. -/
lemma IsLinearConjugacy.natDegree_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) :
    f.natDegree = g.natDegree := by
  have hle : ∀ {p q : R[X]} {c d : R}, p.IsLinearConjugacy q c d → p.natDegree ≤ q.natDegree := by
    intro p q c d hpq
    have hdeg := congr_arg natDegree hpq.C_mul_add_C_eq
    rw [natDegree_add_C, natDegree_C_mul_of_isUnit hpq.1] at hdeg
    rw [hdeg]
    refine natDegree_comp_le.trans ?_
    have hlin : (C c * X + C d).natDegree ≤ 1 := by
      rw [natDegree_add_C, natDegree_C_mul_of_isUnit hpq.1]
      exact natDegree_X_le
    nlinarith
  exact le_antisymm (hle h) (hle h.symm)

/-- Linearly conjugate polynomials over a commutative ring $R$ have equal `Polynomial.natDegree`. -/
lemma IsLinearlyConjugate.natDegree_eq {f g : R[X]} (h : f.IsLinearlyConjugate g) :
    f.natDegree = g.natDegree :=
  let ⟨_, _, hab⟩ := h; hab.natDegree_eq

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $f' = g' \circ (C(a) X +
C(b))$. -/
lemma IsLinearConjugacy.derivative_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b) :
    f.derivative = g.derivative.comp (C a * X + C b) := by
  have hd := congr_arg derivative h.C_mul_add_C_eq
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, add_zero,
    derivative_comp, derivative_X, mul_one] at hd
  exact (isUnit_C.mpr h.1).mul_left_cancel hd

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $f'(x) = g'(a x + b)$ for
all $x \in R$. -/
lemma IsLinearConjugacy.derivative_eval_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b)
    (x : R) :
    f.derivative.eval x = g.derivative.eval (a * x + b) := by
  have hd := congr_arg (fun p : R[X] ↦ p.eval x) h.derivative_eq
  simpa only [eval_comp, eval_add, eval_mul, eval_C, eval_X] using hd

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $x \in \mathrm{Crit}(f)$
if and only if $a x + b \in \mathrm{Crit}(g)$. -/
lemma IsLinearConjugacy.mem_criticalPoints_iff {f g : R[X]} {a b : R}
    (h : f.IsLinearConjugacy g a b) (x : R) :
    x ∈ f.criticalPoints ↔ a * x + b ∈ g.criticalPoints := by
  simp only [mem_criticalPoints, h.derivative_eval_eq]

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $x \mapsto a x + b$ maps
$\mathrm{Crit}(f)$ onto $\mathrm{Crit}(g)$. -/
lemma IsLinearConjugacy.image_criticalPoints {f g : R[X]} {a b : R}
    (h : f.IsLinearConjugacy g a b) :
    (fun x ↦ a * x + b) '' f.criticalPoints = g.criticalPoints := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.mem_criticalPoints_iff x).mp hx
  · intro hy
    have heq : a * (Ring.inverse a * (y - b)) + b = y := by
      linear_combination (y - b) * Ring.mul_inverse_cancel a h.1
    exact ⟨Ring.inverse a * (y - b), (h.mem_criticalPoints_iff _).mpr (heq.symm ▸ hy), heq⟩

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then local degree is preserved:
$\mathrm{ord}_g(a x + b) = \mathrm{ord}_f(x)$ for every $x \in R$. -/
lemma IsLinearConjugacy.localDegree_eq {f g : R[X]} {a b : R} (h : f.IsLinearConjugacy g a b)
    (x : R) :
    g.localDegree (a * x + b) = f.localDegree x := by
  rw [localDegree_def, localDegree_def,
    ← rootMultiplicity_comp_C_mul_X_add_C (g - C (g.eval (a * x + b))) a b x h.1]
  have hpoly : (g - C (g.eval (a * x + b))).comp (C a * X + C b) =
      C a * (f - C (f.eval x)) := by
    rw [sub_comp, C_comp, ← h.C_mul_add_C_eq, ← h.eval_eq, C_add, C_mul]
    ring
  rw [hpoly]
  have hle : ∀ {u : R} (hu : IsUnit u) (q : R[X]),
      q.rootMultiplicity x ≤ (C u * q).rootMultiplicity x := by
    intro u hu q
    rcases eq_or_ne q 0 with rfl | hq
    · simp only [mul_zero, le_refl]
    · have hCuq : C u * q ≠ 0 := fun h0 ↦ hq ((isUnit_C.mpr hu).mul_right_eq_zero.mp h0)
      rw [le_rootMultiplicity_iff hCuq]
      exact dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd q x) (C u)
  refine le_antisymm ?_ (hle h.1 (f - C (f.eval x)))
  have hinv := hle (isUnit_ringInverse h.1) (C a * (f - C (f.eval x)))
  rwa [← mul_assoc, ← C_mul, Ring.inverse_mul_cancel a h.1, C_1, one_mul] at hinv

/-- Over a commutative ring $R$, if $(a, b)$ conjugates $f$ to $g$, then $x \mapsto a x + b$ maps
$P_f$ onto $P_g$. -/
lemma IsLinearConjugacy.image_postCriticalSet {f g : R[X]} {a b : R}
    (h : f.IsLinearConjugacy g a b) :
    (fun x ↦ a * x + b) '' f.postCriticalSet = g.postCriticalSet := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_postCriticalSet.mp hx with ⟨n, hn, c, hc, rfl⟩
    exact mem_postCriticalSet.mpr
      ⟨n, hn, a * c + b, (h.mem_criticalPoints_iff c).mp hc, (h.iterate_eval_eq n c).symm⟩
  · intro hy
    rcases mem_postCriticalSet.mp hy with ⟨n, hn, c', hc', rfl⟩
    rw [← h.image_criticalPoints] at hc'
    rcases hc' with ⟨c, hc, rfl⟩
    exact ⟨f.eval^[n] c, mem_postCriticalSet.mpr ⟨n, hn, c, hc, rfl⟩, h.iterate_eval_eq n c⟩

/-- Linearly conjugate polynomials over a commutative ring $R$ are simultaneously post-critically
finite. -/
lemma IsLinearlyConjugate.isPostcriticallyFinite_iff {f g : R[X]} (h : f.IsLinearlyConjugate g) :
    f.IsPostcriticallyFinite ↔ g.IsPostcriticallyFinite := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨fun hf ↦ by rw [isPostcriticallyFinite_def, ← hab.image_postCriticalSet]; exact hf.image _,
    fun hg ↦ by rw [isPostcriticallyFinite_def, ← hab.symm.image_postCriticalSet]; exact hg.image _⟩

/-- Over any nontrivial commutative ring $R$, there exist distinct non-constant polynomials $f \ne
g \in R[X]$ that are linearly conjugate (namely $X^2 + X$ and $X^2 - X + 1$ via $(1, 1)$). -/
theorem exists_isLinearlyConjugate_ne [Nontrivial R] :
    ∃ f g : R[X], f ≠ g ∧ f.IsLinearlyConjugate g := by
  refine ⟨X ^ 2 + X, X ^ 2 - X + 1, fun h ↦ ?_, 1, 1, isUnit_one, ?_⟩
  · have h0 := congr_arg (eval 0) h
    simp at h0
  · simp only [map_one, one_mul, add_comp, sub_comp, pow_comp, one_comp, X_comp]
    ring

/-- Over any nontrivial commutative ring $R$, the polynomials $X^2$ and $X$ are not explicitly
linearly conjugate via any pair $(a, b) \in R^2$. -/
theorem not_isLinearConjugacy_X_sq_X [Nontrivial R] (a b : R) :
    ¬ (X ^ 2 : R[X]).IsLinearConjugacy X a b := fun h ↦ by
  have hdeg := h.natDegree_eq
  simp at hdeg

/-- Over any nontrivial commutative ring $R$, there exist non-constant polynomials $f, g \in R[X]$
that are not linearly conjugate (for instance, $X^2$ and $X$). -/
theorem exists_not_isLinearlyConjugate [Nontrivial R] :
    ∃ f g : R[X], 1 ≤ f.natDegree ∧ 1 ≤ g.natDegree ∧ ¬ f.IsLinearlyConjugate g := by
  refine ⟨X ^ 2, X, by simp, by simp, fun h ↦ ?_⟩
  have hdeg := h.natDegree_eq
  simp at hdeg

/-- Over an integral domain $R$ of characteristic zero, two quadratic polynomials in normal form
$X^2 + C(c_1)$ and $X^2 + C(c_2)$ are linearly conjugate if and only if $c_1 = c_2$. -/
theorem isLinearlyConjugate_X_sq_add_C_iff [IsDomain R] [CharZero R] (c₁ c₂ : R) :
    (X ^ 2 + C c₁).IsLinearlyConjugate (X ^ 2 + C c₂) ↔ c₁ = c₂ := by
  constructor
  · rintro ⟨a, b, hconj⟩
    have hb0 : b = 0 := by
      have hcrit := hconj.mem_criticalPoints_iff (x := 0)
      simpa using hcrit
    have he0 := hconj.eval_eq 0
    have he1 := hconj.eval_eq 1
    simp only [hb0, mul_zero, add_zero, mul_one, eval_add, eval_pow, eval_X, eval_C,
      zero_pow two_ne_zero, zero_add, one_pow] at he0 he1
    have ha_mul : a * (a - 1) = 0 := by linear_combination he0 - he1
    have ha1 : a = 1 := sub_eq_zero.mp (hconj.1.mul_right_eq_zero.mp ha_mul)
    rw [ha1, one_mul] at he0
    exact he0
  · rintro rfl
    exact IsLinearlyConjugate.refl _

end CommRing

section FieldLinearConjugacy

variable {K : Type*} [Field K]

/-- Over a field $K$, any linear polynomial $l \in K[X]$ intertwining $l \circ f = g \circ l$
yields an explicit linear conjugacy `Polynomial.IsLinearConjugacy` via `Polynomial.leadingCoeff`
and constant coefficient `Polynomial.coeff` at $0$. -/
theorem IsLinear.isLinearConjugacy {f g l : K[X]} (hl : l.IsLinear) (hcomp : l.comp f = g.comp l) :
    f.IsLinearConjugacy g l.leadingCoeff (l.coeff 0) :=
  ⟨hl.leadingCoeff_ne_zero.isUnit,
    by rwa [← eq_C_mul_X_add_C_of_natDegree_eq_one hl.natDegree_eq]⟩

/-- Over a field $K$, two polynomials $f, g \in K[X]$ satisfy `Polynomial.IsLinearlyConjugate` if
and only if there exists a linear polynomial $l \in K[X]$ such that $l \circ f = g \circ l$. -/
theorem isLinearlyConjugate_iff_exists_isLinear {f g : K[X]} :
    f.IsLinearlyConjugate g ↔ ∃ l : K[X], l.IsLinear ∧ l.comp f = g.comp l := by
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨C a * X + C b, hab.isLinear, hab.2⟩
  · rintro ⟨l, hl, hcomp⟩
    exact ⟨l.leadingCoeff, l.coeff 0, hl.isLinearConjugacy hcomp⟩

/-- Over a field $K$, conjugating any polynomial $f \in K[X]$ by a linear polynomial $l \in K[X]$
as $(l \circ f) \circ l^{-1}$ (`Polynomial.linearInv`) yields a polynomial linearly conjugate to
$f$. -/
theorem IsLinear.isLinearlyConjugate_comp_linearInv (f : K[X]) {l : K[X]} (hl : l.IsLinear) :
    f.IsLinearlyConjugate ((l.comp f).comp l.linearInv) :=
  isLinearlyConjugate_iff_exists_isLinear.mpr
    ⟨l, hl, by rw [comp_assoc, linearInv_comp hl.natDegree_eq, comp_X]⟩

/-- Any polynomial of natural degree at least $2$ over an algebraically closed field $K$ is
explicitly linearly conjugate via a pure scaling $(u, 0)$ to a monic polynomial. -/
theorem exists_isLinearConjugacy_monic [IsAlgClosed K] {f₁ : K[X]} (hf1 : 2 ≤ f₁.natDegree) :
    ∃ (g : K[X]) (u : K), f₁.IsLinearConjugacy g u 0 ∧ g.Monic := by
  have hf1_ne : f₁ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf1; omega
  obtain ⟨u, hu⟩ : ∃ u : K, u ^ (f₁.natDegree - 1) = f₁.leadingCoeff :=
    IsAlgClosed.exists_pow_nat_eq f₁.leadingCoeff (by omega)
  have hu_ne : u ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hu; exact leadingCoeff_ne_zero.mpr hf1_ne hu.symm
  let g := (C u * X + C 0).comp (f₁.comp (C u⁻¹ * X + C 0))
  have hconj2 : f₁.IsLinearConjugacy g u 0 := ⟨hu_ne.isUnit, by
    dsimp only [g]; rw [comp_assoc, comp_assoc, linear_comp_linear, inv_mul_cancel₀ hu_ne]
    simp only [mul_zero, add_zero, map_one, one_mul, map_zero, comp_X]⟩
  refine ⟨g, u, hconj2, ?_⟩
  have hg_eq : g = C u * f₁.comp (C u⁻¹ * X) := by simp [g, add_comp, mul_comp, C_comp, X_comp]
  have hdeg_lin : (C u⁻¹ * X : K[X]).natDegree = 1 := natDegree_C_mul_X u⁻¹ (inv_ne_zero hu_ne)
  have hlc_lin : (C u⁻¹ * X : K[X]).leadingCoeff = u⁻¹ := by
    rw [leadingCoeff, hdeg_lin, coeff_C_mul, coeff_X_one, mul_one]
  rw [Monic, hg_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega), hlc_lin]
  have hdeg_split : f₁.natDegree = (f₁.natDegree - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  calc u * (f₁.leadingCoeff * u⁻¹ ^ f₁.natDegree)
      = u * (u ^ (f₁.natDegree - 1) * (u⁻¹ ^ (f₁.natDegree - 1) * u⁻¹)) := by
        rw [← hu]; nth_rw 2 [hdeg_split]; rw [pow_succ]
    _ = (u * u⁻¹) * (u * u⁻¹) ^ (f₁.natDegree - 1) := by rw [mul_pow]; ring
    _ = 1 := by rw [mul_inv_cancel₀ hu_ne, one_pow, mul_one]

/-- Over a field $K$ of characteristic zero, every quadratic polynomial $f \in K[X]$ of natural
degree $2$ is linearly conjugate to $X^2 + C(c)$ for some $c \in K$. -/
theorem exists_isLinearlyConjugate_X_sq_add_C [CharZero K] {f : K[X]} (hf : f.natDegree = 2) :
    ∃ c : K, f.IsLinearlyConjugate (X ^ 2 + C c) := by
  have ha : f.coeff 2 ≠ 0 := by
    rw [← hf]
    exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hf; omega)
  let a := f.coeff 2
  let b := f.coeff 1 * 2⁻¹
  let c := a * f.coeff 0 + b - b ^ 2
  refine ⟨c, a, b, ha.isUnit, ?_⟩
  have h2b : 2 * b = f.coeff 1 := by
    dsimp only [b]
    rw [← mul_assoc, mul_comm 2, mul_inv_cancel_right₀ two_ne_zero]
  have hf_eq : f = C a * X ^ 2 + C (2 * b) * X + C (f.coeff 0) := by
    ext (_ | _ | _ | n) <;> simp [a, h2b, coeff_eq_zero_of_natDegree_lt, hf]
  rw [hf_eq]
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [c, map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Over a field $K$ of characteristic zero, every quadratic polynomial $f \in K[X]$ of natural
degree $2$ is linearly conjugate to $X^2 + C(c)$ for a unique $c \in K$. -/
theorem existsUnique_isLinearlyConjugate_X_sq_add_C [CharZero K] {f : K[X]} (hf : f.natDegree = 2) :
    ∃! c : K, f.IsLinearlyConjugate (X ^ 2 + C c) := by
  obtain ⟨c, hc⟩ := exists_isLinearlyConjugate_X_sq_add_C hf
  exact ⟨c, hc, fun c' hc' ↦ (isLinearlyConjugate_X_sq_add_C_iff c' c).mp (hc'.symm.trans hc)⟩

end FieldLinearConjugacy

end LinearConjugacy

end Polynomial

end
