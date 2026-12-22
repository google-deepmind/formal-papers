module

public import PaperLib.Dynamics.Nonarchimedean.Resonance
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Multiplicative Independence, Zariski-Dense Orbits, and Parametric Linearization

Once a nonlinear local map is conjugated to its diagonal linear part `yᵢ ↦ eig i * yᵢ`, polynomial
relations along forward orbits reduce to linear iterates
`linearIterate eig y k = fun i ↦ eig i ^ k * y i`.
Over an integral domain `R`, evaluating a multivariate polynomial `P: MvPolynomial ι R` along
forward linear iterates produces a finite linear combination of geometric progressions
`k ↦ (multiIndexMonomial eig m) ^ k`. When `eig: ι → Rˣ` is multiplicatively independent, these
monomial bases are pairwise distinct, and Vandermonde elimination forces Zariski density of every
forward orbit starting outside the coordinate hyperplanes. Along a positive-dimensional fixed
subvariety of dimension `r`, tangential unit eigenvalues `eig i = 1` (`i < r`) create automatic
tangential resonances while collapsing all eigenvalue monomials to their normal factor
`transverseMonomial r eig m`, as illustrated on Voisin's cubic-fourfold tuple `(1, 1, -2, -2)`.

## Main declarations

- `Dynamics.zpowProd`, `Dynamics.zpowProdMonoidHom`, `Dynamics.IsMultiplicativelyIndependent`:
  integer-exponent Laurent monomials `∏ i, eig i ^ a i`, the bundled Laurent evaluation
  homomorphism `Multiplicative (ι → ℤ) →* G`, and group-theoretic multiplicative independence,
  together with injectivity, kernel, coordinate-power, monomial-injectivity, and non-resonance
  consequences.
- `Dynamics.prime_pow_prod_unique`, `Dynamics.isMultiplicativelyIndependent_primes_rat`,
  `Dynamics.isMultiplicativelyIndependent_two_three_rat`,
  `Dynamics.isMultiplicativelyIndependent_two_rat`,
  `Dynamics.isMultiplicativelyIndependent_neg_two`,
  `Dynamics.not_isMultiplicativelyIndependent_const_one`: prime-factorization and
  characteristic-zero
  witnesses for multiplicative independence and its negation.
- `Dynamics.linearIterate`, `Dynamics.IsOutsideCoordHyperplanes`, `Dynamics.IsZariskiDenseSet`,
  `Dynamics.isZariskiDenseSet_iff_vanishingIdeal_eq_bot`,
  `Dynamics.IsZariskiDenseSet.zariskiClosure_eq_univ`,
  `Dynamics.isZariskiDenseSet_iff_zariskiClosure_eq_univ`: diagonal linear iterates, the
  outside-coordinate-hyperplanes predicate, polynomial Zariski density over commutative semirings,
  and bridges to `MvPolynomial.vanishingIdeal` and `MvPolynomial.zariskiClosure`.
- `Dynamics.eq_zero_of_sum_mul_pow_eq_zero`,
  `Dynamics.IsMultiplicativelyIndependent.eq_zero_of_eval_linearIterate_eq_zero`,
  `Dynamics.IsMultiplicativelyIndependent.isZariskiDenseSet_range_linearIterate`,
  `Dynamics.IsMultiplicativelyIndependent.zariskiClosure_range_linearIterate_eq_univ`:
  Vandermonde elimination of geometric progressions and Zariski density of forward linear orbits
  outside coordinate hyperplanes.
- `Dynamics.IsFixedSubvarietyEigenvalues`, `Dynamics.transverseDegree`,
  `Dynamics.transverseMonomial`, `Dynamics.IsTransverselyNonResonant`,
  `Dynamics.transverseLinearizerStep_spec`, `Dynamics.transverseLinearizerStep_unique`:
  eigenvalue tuples adapted to an `r`-dimensional fixed subvariety, tangential resonances,
  transverse non-resonance, and single-step transverse homological equations.
- `Dynamics.voisinEigenvalues`, `Dynamics.isTransverselyNonResonant_voisinEigenvalues`,
  `Dynamics.voisinAffineLine`,
  `Dynamics.eval_voisinAffineLine_eq_zero_of_eval_linearIterate_eq_zero`: Voisin's cubic-fourfold
  eigenvalue tuple `(1, 1, -2, -2)`, its affine orbit line, and Zariski closure along the normal
  line over characteristic-zero fields.

## Source correspondence

-
: multiplicative independence, Vandermonde
  elimination, Zariski-dense forward linear orbits, and parametric linearization along fixed
  subvarieties.
- `Dynamics.zpowProd`,
  `Dynamics.zpowProdMonoidHom`, `Dynamics.IsMultiplicativelyIndependent`,
  `Dynamics.linearIterate`, `Dynamics.IsOutsideCoordHyperplanes`, `Dynamics.IsZariskiDenseSet`.
-
  `Dynamics.isMultiplicativelyIndependent_comp_equiv_iff`,
  `Dynamics.isMultiplicativelyIndependent_iff_injective_zpowProdMonoidHom`,
  `Dynamics.isMultiplicativelyIndependent_iff_ker_zpowProdMonoidHom_eq_bot`,
  `Dynamics.IsMultiplicativelyIndependent.zpowProd_injective`,
  `Dynamics.IsMultiplicativelyIndependent.zpow_eq_one_iff`,
  `Dynamics.IsMultiplicativelyIndependent.multiIndexMonomial_injective`,
  `Dynamics.IsMultiplicativelyIndependent.isNonResonant`,
  `Dynamics.prime_pow_prod_unique`,
  `Dynamics.isMultiplicativelyIndependent_primes_rat`,
  `Dynamics.isMultiplicativelyIndependent_two_three_rat`,
  `Dynamics.isMultiplicativelyIndependent_two_rat`,
  `Dynamics.isMultiplicativelyIndependent_neg_two`,
  `Dynamics.not_isMultiplicativelyIndependent_const_one`,
  `Dynamics.isZariskiDenseSet_iff_vanishingIdeal_eq_bot`,
  `Dynamics.IsZariskiDenseSet.zariskiClosure_eq_univ`,
  `Dynamics.isZariskiDenseSet_iff_zariskiClosure_eq_univ`.
-
  `Dynamics.eq_zero_of_sum_mul_pow_eq_zero`,
  `Dynamics.IsMultiplicativelyIndependent.eq_zero_of_eval_linearIterate_eq_zero`,
  `Dynamics.IsMultiplicativelyIndependent.isZariskiDenseSet_range_linearIterate`,
  `Dynamics.IsMultiplicativelyIndependent.zariskiClosure_range_linearIterate_eq_univ`.
- `Dynamics.IsFixedSubvarietyEigenvalues`,
  `Dynamics.transverseDegree`, `Dynamics.transverseMonomial`,
  `Dynamics.IsTransverselyNonResonant`.
-
  `Dynamics.IsFixedSubvarietyEigenvalues.hasResonance`,
  `Dynamics.IsFixedSubvarietyEigenvalues.multiIndexMonomial_eq_transverseMonomial`,
  `Dynamics.IsTransverselyNonResonant.resonanceDenom_ne_zero`,
  `Dynamics.transverseLinearizerStep_spec`, `Dynamics.transverseLinearizerStep_unique`,
  `Dynamics.voisinEigenvalues`, `Dynamics.isFixedSubvarietyEigenvalues_voisinEigenvalues`,
  `Dynamics.hasResonance_voisinEigenvalues`,
  `Dynamics.isTransverselyNonResonant_voisinEigenvalues`,
  `Dynamics.isZariskiDenseSet_range_linearIterate_neg_two`,
  `Dynamics.isZariskiDenseSet_range_linearIterate_neg_two_rat`,
  `Dynamics.voisinAffineLine`, `Dynamics.voisinAffineLine_injective`,
  `Dynamics.linearIterate_voisinEigenvalues_eq_voisinAffineLine`,
  `Dynamics.eval_voisinAffineLine_eq_zero_of_eval_linearIterate_eq_zero`.

## References

* Mehdi Golafshan, Ivan Mitrofanov, *Factor Complexity of the Most Significant Digits
  of~$a^{n^d}$*, arXiv:2402.16210 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section LaurentMonomials

variable {ι ι' G : Type*} [Fintype ι] [Fintype ι'] [CommGroup G]

/-- The integer-exponent Laurent monomial $\lambda^a = \prod_{i \in \iota} \lambda_i^{a_i}$ of a
tuple $\lambda : \iota \to G$ in a commutative group $G$ over a finite index type $\iota$. -/
def zpowProd (eig : ι → G) (a : ι → ℤ) : G :=
  ∏ i, eig i ^ a i

/-- Definitional expansion of `Dynamics.zpowProd` as $\prod_i \lambda_i^{a_i}$. -/
lemma zpowProd_def (eig : ι → G) (a : ι → ℤ) :
    zpowProd eig a = ∏ i, eig i ^ a i :=
  rfl

/-- Evaluating a Laurent monomial at the zero integer exponent tuple yields $1$. -/
@[simp, grind =]
lemma zpowProd_zero (eig : ι → G) :
    zpowProd eig 0 = 1 := by
  simp [zpowProd]

/-- On nonnegative exponents cast from $\mathbb{N}$ to $\mathbb{Z}$, `Dynamics.zpowProd` coincides
with `Dynamics.multiIndexMonomial`. -/
@[simp]
lemma zpowProd_natCast (eig : ι → G) (m : ι → ℕ) :
    zpowProd eig (fun i ↦ (m i : ℤ)) = multiIndexMonomial eig m := by
  simp [zpowProd, multiIndexMonomial_def]

/-- Multiplicativity of `Dynamics.zpowProd` in the integer exponent tuple:
$\lambda^{a + b} = \lambda^a \cdot \lambda^b$. -/
lemma zpowProd_add (eig : ι → G) (a b : ι → ℤ) :
    zpowProd eig (a + b) = zpowProd eig a * zpowProd eig b := by
  simp only [zpowProd, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add (eig i) (a i) (b i)

/-- Division law for `Dynamics.zpowProd` under subtraction of integer exponent tuples:
$\lambda^{a - b} = \lambda^a / \lambda^b$. -/
lemma zpowProd_sub (eig : ι → G) (a b : ι → ℤ) :
    zpowProd eig (a - b) = zpowProd eig a / zpowProd eig b := by
  simp only [zpowProd, Pi.sub_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, zpow_sub]

/-- The Laurent monomial at a single-coordinate integer exponent $k e_i$ equals $\lambda_i^k$. -/
@[simp, grind =]
lemma zpowProd_single [DecidableEq ι] (eig : ι → G) (i : ι) (k : ℤ) :
    zpowProd eig (Pi.single i k) = eig i ^ k := by
  rw [zpowProd, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- `Dynamics.zpowProd` is invariant under simultaneous reindexing of eigenvalues and exponents
along an equivalence $e : \iota' \simeq \iota$. -/
@[simp, grind =]
lemma zpowProd_comp_equiv (e : ι' ≃ ι) (eig : ι → G) (a : ι → ℤ) :
    zpowProd (eig ∘ e) (a ∘ e) = zpowProd eig a :=
  Equiv.prod_comp e fun i ↦ eig i ^ a i

/-- Bundled multiplicative monoid homomorphism sending $a \in \mathbb{Z}^\iota$ (viewed in
`Multiplicative (ι → ℤ)`) to the Laurent monomial $\prod_{i \in \iota} \lambda_i^{a_i} \in G$. -/
def zpowProdMonoidHom (eig : ι → G) : Multiplicative (ι → ℤ) →* G where
  toFun a := zpowProd eig a.toAdd
  map_one' := zpowProd_zero eig
  map_mul' a b := zpowProd_add eig a.toAdd b.toAdd

/-- Evaluation of `Dynamics.zpowProdMonoidHom eig` on $a \in \mathrm{Multiplicative}(\iota \to
\mathbb{Z})$ equals `zpowProd eig a.toAdd`. -/
@[simp, grind =]
lemma zpowProdMonoidHom_apply (eig : ι → G) (a : Multiplicative (ι → ℤ)) :
    zpowProdMonoidHom eig a = zpowProd eig a.toAdd :=
  rfl

/-- Evaluation of `Dynamics.zpowProdMonoidHom eig` on `Multiplicative.ofAdd a` equals
`zpowProd eig a`. -/
@[simp, grind =]
lemma zpowProdMonoidHom_ofAdd (eig : ι → G) (a : ι → ℤ) :
    zpowProdMonoidHom eig (Multiplicative.ofAdd a) = zpowProd eig a :=
  rfl

/-- A tuple $\lambda : \iota \to G$ in a commutative group $G$ over a finite index type $\iota$ is
multiplicatively independent if $\prod_{i \in \iota} \lambda_i^{a_i} = 1 \implies a = 0$ for every
$a : \iota \to \mathbb{Z}$. -/
def IsMultiplicativelyIndependent (eig : ι → G) : Prop :=
  ∀ a : ι → ℤ, zpowProd eig a = 1 → a = 0

/-- Definitional expansion of `Dynamics.IsMultiplicativelyIndependent`. -/
lemma isMultiplicativelyIndependent_def (eig : ι → G) :
    IsMultiplicativelyIndependent eig = (∀ a : ι → ℤ, zpowProd eig a = 1 → a = 0) :=
  rfl

/-- Characterization of `Dynamics.IsMultiplicativelyIndependent`: $\lambda^a = 1 \implies a = 0$
for every $a : \iota \to \mathbb{Z}$. -/
@[simp, grind =]
lemma isMultiplicativelyIndependent_iff {eig : ι → G} :
    IsMultiplicativelyIndependent eig ↔ ∀ a : ι → ℤ, zpowProd eig a = 1 → a = 0 :=
  Iff.rfl

/-- Multiplicative independence of $\lambda : \iota \to G$ is invariant under reindexing along an
equivalence $e : \iota' \simeq \iota$. -/
lemma isMultiplicativelyIndependent_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → G) :
    IsMultiplicativelyIndependent (eig ∘ e) ↔ IsMultiplicativelyIndependent eig := by
  rw [isMultiplicativelyIndependent_iff, isMultiplicativelyIndependent_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a' ha' ↦ ?_⟩
  · have ha' : zpowProd (eig ∘ e) (a ∘ e) = 1 := by rwa [zpowProd_comp_equiv]
    have hzero := h (a ∘ e) ha'
    ext i
    simpa using congrFun hzero (e.symm i)
  · have hcomp : (a' ∘ e.symm) ∘ e = a' := by ext x; simp
    have ha : zpowProd eig (a' ∘ e.symm) = 1 := by
      rwa [← zpowProd_comp_equiv e eig (a' ∘ e.symm), hcomp]
    have hzero := h (a' ∘ e.symm) ha
    ext i'
    simpa using congrFun hzero (e i')

/-- A tuple $\lambda : \iota \to G$ in a commutative group $G$ is multiplicatively independent if
and only if the Laurent evaluation homomorphism `zpowProdMonoidHom eig` is injective. -/
theorem isMultiplicativelyIndependent_iff_injective_zpowProdMonoidHom (eig : ι → G) :
    IsMultiplicativelyIndependent eig ↔ Function.Injective (zpowProdMonoidHom eig) := by
  refine ⟨fun h a b hab ↦ ?_, fun hinj a ha ↦ ?_⟩
  · have hdiv : zpowProd eig (a.toAdd - b.toAdd) = 1 := by
      rw [zpowProd_sub, div_eq_one]
      exact hab
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp (h _ hdiv))
  · exact Multiplicative.ofAdd.injective (hinj (by simp [ha]))

/-- A tuple $\lambda : \iota \to G$ in a commutative group $G$ is multiplicatively independent if
and only if the kernel of `zpowProdMonoidHom eig` is trivial. -/
theorem isMultiplicativelyIndependent_iff_ker_zpowProdMonoidHom_eq_bot (eig : ι → G) :
    IsMultiplicativelyIndependent eig ↔ (zpowProdMonoidHom eig).ker = ⊥ := by
  rw [isMultiplicativelyIndependent_iff_injective_zpowProdMonoidHom, MonoidHom.ker_eq_bot_iff]

/-- If $\lambda : \iota \to G$ is multiplicatively independent, then $a \mapsto \lambda^a$ is
injective on $\iota \to \mathbb{Z}$. -/
theorem IsMultiplicativelyIndependent.zpowProd_injective {eig : ι → G}
    (h : IsMultiplicativelyIndependent eig) :
    Function.Injective (zpowProd eig) := fun _ _ hab ↦
  Multiplicative.ofAdd.injective
    (((isMultiplicativelyIndependent_iff_injective_zpowProdMonoidHom eig).mp h) hab)

/-- If $\lambda : \iota \to G$ is multiplicatively independent, then each coordinate satisfies
$\lambda_i^k = 1 \iff k = 0$ for all $i \in \iota$ and $k \in \mathbb{Z}$. -/
theorem IsMultiplicativelyIndependent.zpow_eq_one_iff {eig : ι → G}
    (h : IsMultiplicativelyIndependent eig) (i : ι) (k : ℤ) :
    eig i ^ k = 1 ↔ k = 0 := by
  classical
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have hprod : zpowProd eig (Pi.single i k) = 1 := by
    rw [zpowProd_single]
    exact hk
  simpa using congrFun (h (Pi.single i k) hprod) i

/-- If $\lambda : \iota \to G$ is multiplicatively independent, then $m \mapsto \lambda^m$ is
injective on $\iota \to \mathbb{N}$. -/
theorem IsMultiplicativelyIndependent.multiIndexMonomial_injective {eig : ι → G}
    (h : IsMultiplicativelyIndependent eig) :
    Function.Injective (multiIndexMonomial eig) := fun m₁ m₂ hm ↦ by
  have hz : zpowProd eig (fun i ↦ (m₁ i : ℤ)) = zpowProd eig (fun i ↦ (m₂ i : ℤ)) := by
    simpa only [zpowProd_natCast] using hm
  exact funext fun i ↦ Int.ofNat.inj (congrFun (h.zpowProd_injective hz) i)

/-- On any nonempty finite index type $\iota$ and commutative group $G$, the constant identity
tuple $(1)_{i \in \iota}$ is not multiplicatively independent. -/
theorem not_isMultiplicativelyIndependent_const_one [Nonempty ι] :
    ¬ IsMultiplicativelyIndependent (fun _ : ι ↦ (1 : G)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have h10 : (1 : ℤ) = 0 := congrFun (h (fun _ ↦ 1) (by simp [zpowProd])) i
  omega

end LaurentMonomials

section MultiplicativeIndependenceNonResonant

/-- If a tuple of units $\lambda : \iota \to R^\times$ over a commutative ring $R$ is
multiplicatively independent on a finite index type $\iota$, then its underlying tuple in
$\iota \to R$ is non-resonant. -/
theorem IsMultiplicativelyIndependent.isNonResonant {ι R : Type*} [Fintype ι] [CommRing R]
    {eig : ι → Rˣ} (h : IsMultiplicativelyIndependent eig) :
    IsNonResonant (fun i ↦ (eig i : R)) := by
  classical
  rw [isNonResonant_iff]
  intro m hm j hres
  rw [resonanceDenom_def] at hres
  have heq_val : multiIndexMonomial (fun i ↦ (eig i : R)) m =
      multiIndexMonomial (fun i ↦ (eig i : R)) (Pi.single j 1) := by
    rw [multiIndexMonomial_single, pow_one, ← sub_eq_zero]
    exact hres
  rw [multiIndexMonomial_coe_units, multiIndexMonomial_coe_units, ← Units.ext_iff] at heq_val
  have hm_eq : m = Pi.single j 1 := h.multiIndexMonomial_injective heq_val
  have hdeg : multiIndexDegree m = 1 := by rw [hm_eq, multiIndexDegree_single]
  omega

end MultiplicativeIndependenceNonResonant

section MultiplicativeIndependenceWitnesses

private lemma four_pow_eq_one_iff {K : Type*} [DivisionRing K] [CharZero K] {k : ℕ} :
    (4 : K) ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, pow_zero]⟩
  have hnat : (4 : ℕ) ^ k = 1 := by exact_mod_cast hk
  rcases k with _ | k
  · rfl
  · exact absurd (Nat.le_self_pow (Nat.succ_ne_zero k) 4) (by omega)

private lemma neg_two_zpow_eq_one {K : Type*} [DivisionRing K] [CharZero K] {a : ℤ}
    (h : (-2 : K) ^ a = 1) : a = 0 := by
  have hsq : ((-2 : K) ^ a) ^ (2 : ℤ) = 1 := by rw [h, one_zpow]
  have h4 : (-2 : K) ^ (2 : ℤ) = 4 := by norm_num
  rw [← zpow_mul, mul_comm a 2, zpow_mul, h4] at hsq
  rcases Int.eq_nat_or_neg a with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, four_pow_eq_one_iff] at hsq
    exact congrArg Int.ofNat hsq
  · rw [zpow_neg, inv_eq_one, zpow_natCast, four_pow_eq_one_iff] at hsq
    simp [hsq]

/-- Uniqueness of prime-power products along an injective family of primes indexed by a finite
type $\iota$: if $\prod_i p_i^{e_{1, i}} = \prod_i p_i^{e_{2, i}}$, then $e_1 = e_2$. -/
theorem prime_pow_prod_unique {ι : Type*} [Fintype ι] {p : ι → ℕ} (hinj : Function.Injective p)
    (hp : ∀ i, Nat.Prime (p i)) {e₁ e₂ : ι → ℕ}
    (h : (∏ i, p i ^ e₁ i) = ∏ i, p i ^ e₂ i) : e₁ = e₂ := by
  classical
  ext i
  by_contra hne
  wlog hlt : e₁ i < e₂ i generalizing e₁ e₂
  · exact this h.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdvd_rhs : p i ^ (e₁ i + 1) ∣ ∏ j, p j ^ e₂ j :=
    dvd_trans (pow_dvd_pow (p i) (Nat.succ_le_of_lt hlt))
      (Finset.dvd_prod_of_mem (fun j ↦ p j ^ e₂ j) (Finset.mem_univ i))
  rw [← h, ← Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ e₁ j) (Finset.mem_univ i),
    pow_succ] at hdvd_rhs
  have hdvd_erase : p i ∣ ∏ j ∈ Finset.univ.erase i, p j ^ e₁ j :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (hp i).ne_zero)).mp hdvd_rhs
  rcases Prime.exists_mem_finset_dvd (hp i).prime hdvd_erase with ⟨j, hj, hpdvd⟩
  have heq_p : p i = p j :=
    ((Nat.dvd_prime (hp j)).mp ((hp i).prime.dvd_of_dvd_pow hpdvd)).resolve_left (hp i).ne_one
  exact Finset.ne_of_mem_erase hj (hinj heq_p).symm

/-- Any injective family of prime numbers $(p_i)_{i \in \iota}$ on a finite index type $\iota$,
viewed in $\mathbb{Q}^\times$, is multiplicatively independent. -/
theorem isMultiplicativelyIndependent_primes_rat {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    IsMultiplicativelyIndependent
      (fun i : ι ↦ Units.mk0 (p i : ℚ) (Nat.cast_ne_zero.mpr (hp i).ne_zero)) := by
  intro a ha
  let u : ι → ℚˣ := fun i ↦ Units.mk0 (p i : ℚ) (Nat.cast_ne_zero.mpr (hp i).ne_zero)
  let aPos : ι → ℕ := fun i ↦ (a i).toNat
  let aNeg : ι → ℕ := fun i ↦ (-a i).toNat
  have hdecomp : a = (fun i ↦ (aPos i : ℤ)) - (fun i ↦ (aNeg i : ℤ)) := funext fun i ↦ by
    simp only [Pi.sub_apply, aPos, aNeg]
    omega
  have hprod_eq : zpowProd u ((fun i ↦ (aPos i : ℤ)) - (fun i ↦ (aNeg i : ℤ))) = 1 :=
    hdecomp ▸ ha
  rw [zpowProd_sub, zpowProd_natCast, zpowProd_natCast, div_eq_one] at hprod_eq
  have hval := congrArg Units.val hprod_eq
  rw [← multiIndexMonomial_coe_units, ← multiIndexMonomial_coe_units] at hval
  simp only [u, Units.val_mk0, multiIndexMonomial_def] at hval
  have hnat_eq : (∏ i, p i ^ aPos i) = ∏ i, p i ^ aNeg i := by
    exact_mod_cast hval
  have hexp_eq := prime_pow_prod_unique hinj hp hnat_eq
  ext i
  have hi : aPos i = aNeg i := congrFun hexp_eq i
  simp only [Pi.zero_apply, aPos, aNeg] at hi ⊢
  omega

/-- The prime pair $(2, 3) \in (\mathbb{Q}^\times)^2$ is multiplicatively independent. -/
theorem isMultiplicativelyIndependent_two_three_rat :
    IsMultiplicativelyIndependent
      (fun i : Fin 2 ↦ if i = 0 then Units.mk0 (2 : ℚ) (by norm_num)
        else Units.mk0 (3 : ℚ) (by norm_num)) := by
  have hp : ∀ i : Fin 2, Nat.Prime (if i = 0 then 2 else 3) := by decide
  have hinj : Function.Injective (fun i : Fin 2 ↦ if i = 0 then 2 else 3) := by decide
  convert isMultiplicativelyIndependent_primes_rat hp hinj using 1
  ext i : 1
  fin_cases i <;> rfl

/-- The $1$-tuple $(2) \in (\mathbb{Q}^\times)^1$ is multiplicatively independent. -/
theorem isMultiplicativelyIndependent_two_rat :
    IsMultiplicativelyIndependent (fun _ : Fin 1 ↦ Units.mk0 (2 : ℚ) (by norm_num)) :=
  isMultiplicativelyIndependent_primes_rat (p := fun _ : Fin 1 ↦ 2)
    (fun _ ↦ Nat.prime_two) (Function.injective_of_subsingleton _)

/-- Over any characteristic-zero field $K$, the $1$-tuple $(-2) \in (K^\times)^1$ is
multiplicatively independent. -/
theorem isMultiplicativelyIndependent_neg_two {K : Type*} [Field K] [CharZero K] :
    IsMultiplicativelyIndependent (fun _ : Fin 1 ↦ Units.mk0 (-2 : K) (by norm_num)) := by
  intro a ha
  ext i
  have ha0 : (-2 : K) ^ a 0 = 1 := by
    have hval := congrArg Units.val ha
    simpa [zpowProd] using hval
  rw [Fin.eq_zero i]
  exact neg_two_zpow_eq_one ha0

end MultiplicativeIndependenceWitnesses

section LinearIteratesAndZariskiDensity

/-- The $k$-th linear iterate $\Phi_\lambda^k(y) = (\lambda_i^k y_i)_{i \in \iota}$ of the
diagonal map $y \mapsto (\lambda_i y_i)_{i \in \iota}$ over a monoid $R$. -/
def linearIterate {ι R : Type*} [Monoid R] (eig y : ι → R) (k : ℕ) : ι → R :=
  fun i ↦ eig i ^ k * y i

/-- Definitional expansion of `Dynamics.linearIterate`. -/
lemma linearIterate_def {ι R : Type*} [Monoid R] (eig y : ι → R) (k : ℕ) :
    linearIterate eig y k = fun i ↦ eig i ^ k * y i :=
  rfl

/-- Coordinate evaluation of `Dynamics.linearIterate` at $i \in \iota$. -/
lemma linearIterate_apply {ι R : Type*} [Monoid R] (eig y : ι → R) (k : ℕ) (i : ι) :
    linearIterate eig y k i = eig i ^ k * y i :=
  rfl

/-- The $0$-th linear iterate $\Phi_\lambda^0(y)$ is the initial point $y$. -/
@[simp, grind =]
lemma linearIterate_zero {ι R : Type*} [Monoid R] (eig y : ι → R) :
    linearIterate eig y 0 = y := by
  ext i
  simp [linearIterate]

/-- Recurrence for linear iterates over a commutative monoid:
$\Phi_\lambda^{k + 1}(y)_i = \lambda_i \cdot \Phi_\lambda^k(y)_i$. -/
@[simp, grind =]
lemma linearIterate_succ {ι R : Type*} [CommMonoid R] (eig y : ι → R) (k : ℕ) :
    linearIterate eig y (k + 1) = fun i ↦ eig i * linearIterate eig y k i := by
  ext i
  simp only [linearIterate, pow_succ']
  rw [mul_assoc]

/-- A point $y : \iota \to R$ lies outside the coordinate hyperplanes if $y_i \ne 0$ for every
$i \in \iota$. -/
def IsOutsideCoordHyperplanes {ι R : Type*} [Zero R] (y : ι → R) : Prop :=
  ∀ i : ι, y i ≠ 0

/-- Definitional expansion of `Dynamics.IsOutsideCoordHyperplanes`. -/
lemma isOutsideCoordHyperplanes_def {ι R : Type*} [Zero R] (y : ι → R) :
    IsOutsideCoordHyperplanes y = ∀ i : ι, y i ≠ 0 :=
  rfl

/-- Characterization of `Dynamics.IsOutsideCoordHyperplanes`: $y_i \ne 0$ for every $i \in \iota$.
-/
@[simp, grind =]
lemma isOutsideCoordHyperplanes_iff {ι R : Type*} [Zero R] {y : ι → R} :
    IsOutsideCoordHyperplanes y ↔ ∀ i : ι, y i ≠ 0 :=
  Iff.rfl

/-- The constant point $(1, 1) \in \mathbb{Q}^2$ lies outside the coordinate hyperplanes. -/
lemma isOutsideCoordHyperplanes_const_one_rat :
    IsOutsideCoordHyperplanes (fun _ : Fin 2 ↦ (1 : ℚ)) :=
  fun _ ↦ one_ne_zero

/-- The origin $0 \in \mathbb{Q}^2$ does not lie outside the coordinate hyperplanes. -/
lemma not_isOutsideCoordHyperplanes_zero_rat :
    ¬ IsOutsideCoordHyperplanes (0 : Fin 2 → ℚ) :=
  fun h ↦ h 0 rfl

/-- A subset $S \subseteq \iota \to R$ over a commutative semiring $R$ is Zariski-dense if every
multivariate polynomial $P \in R[X_i : i \in \iota]$ vanishing on $S$ equals $0$. -/
def IsZariskiDenseSet {ι R : Type*} [CommSemiring R] (S : Set (ι → R)) : Prop :=
  ∀ P : MvPolynomial ι R, (∀ x ∈ S, MvPolynomial.eval x P = 0) → P = 0

/-- Definitional expansion of `Dynamics.IsZariskiDenseSet`. -/
lemma isZariskiDenseSet_def {ι R : Type*} [CommSemiring R] (S : Set (ι → R)) :
    IsZariskiDenseSet S =
      ∀ P : MvPolynomial ι R, (∀ x ∈ S, MvPolynomial.eval x P = 0) → P = 0 :=
  rfl

/-- Characterization of `Dynamics.IsZariskiDenseSet`: every multivariate polynomial vanishing on $S$
equals $0$. -/
@[simp, grind =]
lemma isZariskiDenseSet_iff {ι R : Type*} [CommSemiring R] {S : Set (ι → R)} :
    IsZariskiDenseSet S ↔
      ∀ P : MvPolynomial ι R, (∀ x ∈ S, MvPolynomial.eval x P = 0) → P = 0 :=
  Iff.rfl

/-- The singleton $\{0\} \subseteq \mathbb{Q}^2$ is not Zariski-dense in $\mathbb{Q}^2$. -/
lemma not_isZariskiDenseSet_singleton_zero_rat :
    ¬ IsZariskiDenseSet ({0} : Set (Fin 2 → ℚ)) := by
  intro h
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 :=
    h (MvPolynomial.X 0) fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      simp
  exact MvPolynomial.X_ne_zero 0 hX

/-- Over a field $K$, a subset $S \subseteq \iota \to K$ is Zariski-dense if and only if its
vanishing ideal `MvPolynomial.vanishingIdeal K S` is trivial. -/
theorem isZariskiDenseSet_iff_vanishingIdeal_eq_bot {ι K : Type*} [Field K]
    {S : Set (ι → K)} :
    IsZariskiDenseSet S ↔ MvPolynomial.vanishingIdeal K S = ⊥ := by
  rw [isZariskiDenseSet_iff, Submodule.eq_bot_iff]
  refine ⟨fun h P hP ↦ h P ?_, fun h P hP ↦ h P ?_⟩
  · intro x hx
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp hP x hx
  · rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    simpa using hP x hx

/-- Over any field $K$, if $S \subseteq \iota \to K$ is Zariski-dense, then its Zariski closure
`MvPolynomial.zariskiClosure K S` is the entire affine space $\iota \to K$. -/
theorem IsZariskiDenseSet.zariskiClosure_eq_univ {ι K : Type*} [Field K]
    {S : Set (ι → K)} (hS : IsZariskiDenseSet S) :
    MvPolynomial.zariskiClosure K S = Set.univ := by
  rw [MvPolynomial.zariskiClosure_apply, isZariskiDenseSet_iff_vanishingIdeal_eq_bot.mp hS,
    MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- Over an infinite field $K$, a subset $S \subseteq \iota \to K$ is Zariski-dense if and only if
its Zariski closure `MvPolynomial.zariskiClosure K S` is the entire affine space $\iota \to K$. -/
theorem isZariskiDenseSet_iff_zariskiClosure_eq_univ {ι K : Type*} [Field K] [Infinite K]
    {S : Set (ι → K)} :
    IsZariskiDenseSet S ↔ MvPolynomial.zariskiClosure K S = Set.univ := by
  refine ⟨IsZariskiDenseSet.zariskiClosure_eq_univ, fun hS ↦ ?_⟩
  rw [isZariskiDenseSet_iff_vanishingIdeal_eq_bot,
    ← MvPolynomial.vanishingIdeal_zariskiClosure, hS]
  have huniv : (Set.univ : Set (ι → K)) = Set.univ.pi fun _ ↦ (Set.univ : Set K) := by
    ext x
    simp
  rw [huniv]
  exact MvPolynomial.vanishingIdeal_pi_eq_bot fun _ ↦ Set.infinite_univ

end LinearIteratesAndZariskiDensity

section VandermondeAndZariskiDenseOrbits

private lemma multiIndexMonomial_linearIterate {ι R : Type*} [Fintype ι] [CommMonoid R]
    (eig y : ι → R) (m : ι → ℕ) (k : ℕ) :
    multiIndexMonomial (linearIterate eig y k) m =
      multiIndexMonomial y m * (multiIndexMonomial eig m) ^ k := by
  simp only [multiIndexMonomial_def, linearIterate_def, mul_pow, Finset.prod_mul_distrib]
  rw [mul_comm, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]

private lemma mvPolynomial_eval_linearIterate {ι R : Type*} [Fintype ι] [CommSemiring R]
    (eig y : ι → R) (P : MvPolynomial ι R) (k : ℕ) :
    MvPolynomial.eval (linearIterate eig y k) P =
      ∑ m ∈ P.support, (P.coeff m * multiIndexMonomial y (fun i ↦ m i)) *
        (multiIndexMonomial eig (fun i ↦ m i)) ^ k := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : (∏ i ∈ m.support, linearIterate eig y k i ^ m i) =
      multiIndexMonomial (linearIterate eig y k) (fun i ↦ m i) :=
    (multiIndexMonomial_finsupp (linearIterate eig y k) m).symm
  rw [hprod, multiIndexMonomial_linearIterate, mul_assoc]

/-- Vandermonde elimination over an integral domain $R$: if a finite linear combination of
pairwise distinct geometric progressions vanishes at every $k \in \mathbb{N}$, then all
coefficients vanish. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {R : Type*} [CommRing R] [IsDomain R] {α : Type*}
    (s : Finset α) {c u : α → R} (hu : Set.InjOn u s)
    (hsum : ∀ k : ℕ, ∑ m ∈ s, c m * u m ^ k = 0) : ∀ m ∈ s, c m = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    intro m hm
    exact False.elim (Finset.notMem_empty m hm)
  | @insert a s ha ih =>
    have hus : Set.InjOn u s := hu.mono (Finset.subset_insert a s)
    have hshift : ∀ k : ℕ, ∑ m ∈ s, (c m * (u m - u a)) * u m ^ k = 0 := fun k ↦ by
      have hk1 := hsum (k + 1)
      have hk0 := congrArg (· * u a) (hsum k)
      simp only [Finset.sum_insert ha, pow_succ, zero_mul, add_mul, Finset.sum_mul] at hk1 hk0
      have hdiff : (c a * (u a ^ k * u a) + ∑ x ∈ s, c x * (u x ^ k * u x)) -
          (c a * u a ^ k * u a + ∑ x ∈ s, c x * u x ^ k * u a) = 0 := by
        rw [hk1, hk0, sub_self]
      rw [mul_assoc (c a), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hdiff
      rw [← hdiff]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hcs_zero : ∀ m ∈ s, c m = 0 := fun m hm ↦
      (mul_eq_zero.mp (ih hus hshift m hm)).resolve_right <| sub_ne_zero.mpr fun heq ↦
        ha (hu (Finset.mem_insert_of_mem hm) (Finset.mem_insert_self a s) heq ▸ hm)
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hms
    · have h0 := hsum 0
      rw [Finset.sum_insert ha, pow_zero, mul_one,
        Finset.sum_eq_zero (fun x hx ↦ by rw [hcs_zero x hx, zero_mul]), add_zero] at h0
      exact h0
    · exact hcs_zero m hms

/-- Over an integral domain $R$, if $\lambda : \iota \to R^\times$ is multiplicatively independent
on a finite index type $\iota$ and $y : \iota \to R$ lies outside the coordinate hyperplanes, then
any polynomial $P \in R[X_i : i \in \iota]$ vanishing on all forward iterates $\Phi_\lambda^k(y)$
($k \in \mathbb{N}$) equals $0$. -/
theorem IsMultiplicativelyIndependent.eq_zero_of_eval_linearIterate_eq_zero
    {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
    {eig : ι → Rˣ} {y : ι → R}
    (heig : IsMultiplicativelyIndependent eig) (hy : IsOutsideCoordHyperplanes y)
    {P : MvPolynomial ι R}
    (hP : ∀ k : ℕ, MvPolynomial.eval (linearIterate (fun i ↦ (eig i : R)) y k) P = 0) :
    P = 0 := by
  classical
  have hsum : ∀ k : ℕ, ∑ m ∈ P.support, (P.coeff m * multiIndexMonomial y (fun i ↦ m i)) *
      (multiIndexMonomial (fun i ↦ (eig i : R)) (fun i ↦ m i)) ^ k = 0 := fun k ↦ by
    rw [← mvPolynomial_eval_linearIterate, hP k]
  have hinj : Set.InjOn
      (fun m : ι →₀ ℕ ↦ multiIndexMonomial (fun i ↦ (eig i : R)) (fun i ↦ m i)) P.support := by
    intro m₁ _ m₂ _ hm
    dsimp only at hm
    rw [multiIndexMonomial_coe_units, multiIndexMonomial_coe_units, ← Units.ext_iff] at hm
    exact Finsupp.ext fun i ↦ congrFun (heig.multiIndexMonomial_injective hm) i
  have hcoeff := eq_zero_of_sum_mul_pow_eq_zero P.support hinj hsum
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hym_ne : multiIndexMonomial y (fun i ↦ m i) ≠ 0 := by
    rw [multiIndexMonomial_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) (hy i)
  have hzero : P.coeff m = 0 := (mul_eq_zero.mp (hcoeff m hm)).resolve_right hym_ne
  exact MvPolynomial.mem_support_iff.mp hm hzero

/-- Over an integral domain $R$, if $\lambda : \iota \to R^\times$ is multiplicatively independent
on a finite index type $\iota$ and $y : \iota \to R$ lies outside the coordinate hyperplanes, then
the forward linear orbit $\{\Phi_\lambda^k(y) \mid k \in \mathbb{N}\}$ is Zariski-dense in
$\iota \to R$. -/
theorem IsMultiplicativelyIndependent.isZariskiDenseSet_range_linearIterate
    {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
    {eig : ι → Rˣ} {y : ι → R}
    (heig : IsMultiplicativelyIndependent eig) (hy : IsOutsideCoordHyperplanes y) :
    IsZariskiDenseSet (Set.range (linearIterate (fun i ↦ (eig i : R)) y)) :=
  isZariskiDenseSet_iff.mpr fun _ hP ↦
    heig.eq_zero_of_eval_linearIterate_eq_zero hy fun k ↦ hP _ ⟨k, rfl⟩

/-- Over a field $K$, if $\lambda : \iota \to K^\times$ is multiplicatively independent on a finite
index type $\iota$ and $y : \iota \to K$ lies outside the coordinate hyperplanes, then the Zariski
closure of $\{\Phi_\lambda^k(y) \mid k \in \mathbb{N}\}$ is the entire affine space
$\iota \to K$. -/
theorem IsMultiplicativelyIndependent.zariskiClosure_range_linearIterate_eq_univ
    {ι : Type*} [Fintype ι] {K : Type*} [Field K]
    {eig : ι → Kˣ} {y : ι → K}
    (heig : IsMultiplicativelyIndependent eig) (hy : IsOutsideCoordHyperplanes y) :
    MvPolynomial.zariskiClosure K (Set.range (linearIterate (fun i ↦ (eig i : K)) y)) =
      Set.univ :=
  (heig.isZariskiDenseSet_range_linearIterate hy).zariskiClosure_eq_univ

end VandermondeAndZariskiDenseOrbits

section ParametricLinearizationFixedSubvariety

/-- An eigenvalue tuple $\lambda : \mathrm{Fin}\,n \to R$ is adapted to an $r$-dimensional fixed
subvariety if $\lambda_i = 1$ for all $i < r$. -/
def IsFixedSubvarietyEigenvalues {R : Type*} [One R] {n : ℕ} (r : ℕ) (eig : Fin n → R) : Prop :=
  ∀ i : Fin n, i.val < r → eig i = 1

/-- Definitional expansion of `Dynamics.IsFixedSubvarietyEigenvalues`. -/
lemma isFixedSubvarietyEigenvalues_def {R : Type*} [One R] {n : ℕ} (r : ℕ) (eig : Fin n → R) :
    IsFixedSubvarietyEigenvalues r eig = ∀ i : Fin n, i.val < r → eig i = 1 :=
  rfl

/-- Characterization of `Dynamics.IsFixedSubvarietyEigenvalues`: $\lambda_i = 1$ for every
$i < r$. -/
@[simp, grind =]
lemma isFixedSubvarietyEigenvalues_iff {R : Type*} [One R] {n r : ℕ} {eig : Fin n → R} :
    IsFixedSubvarietyEigenvalues r eig ↔ ∀ i : Fin n, i.val < r → eig i = 1 :=
  Iff.rfl

/-- The constant integer pair $(2, 2) \in \mathbb{Z}^2$ is not adapted to $r = 1$. -/
lemma not_isFixedSubvarietyEigenvalues_const_two_int :
    ¬ IsFixedSubvarietyEigenvalues 1 (fun _ : Fin 2 ↦ (2 : ℤ)) := fun h ↦ by
  have h0 := h 0 (by decide)
  norm_num at h0

/-- Whenever $0 < r \le n$ and $\lambda_i = 1$ for all $i < r$, the eigenvalue tuple
$\lambda : \mathrm{Fin}\,n \to R$ over a commutative ring $R$ has a tangential resonance. -/
theorem IsFixedSubvarietyEigenvalues.hasResonance {R : Type*} [CommRing R] {n r : ℕ}
    {eig : Fin n → R} (h : IsFixedSubvarietyEigenvalues r eig) (hr : 0 < r) (hn : r ≤ n) :
    HasResonance eig := by
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le hr hn⟩
  have hi₀ : eig i₀ = 1 := h i₀ hr
  rw [hasResonance_iff]
  refine ⟨Pi.single i₀ 2, i₀, ?_⟩
  rw [isResonantMultiIndex_iff, multiIndexDegree_single, resonanceDenom_def,
    multiIndexMonomial_single, hi₀]
  exact ⟨le_rfl, by ring⟩

/-- The transverse degree $|m|_\perp = \sum_{r \le i < n} m_i$ of a multi-index
$m : \mathrm{Fin}\,n \to \mathbb{N}$ relative to tangential dimension $r$. -/
def transverseDegree {n : ℕ} (r : ℕ) (m : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val), m i

/-- Definitional expansion of `Dynamics.transverseDegree`. -/
lemma transverseDegree_def {n : ℕ} (r : ℕ) (m : Fin n → ℕ) :
    transverseDegree r m = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val), m i :=
  rfl

/-- The zero multi-index has transverse degree $0$. -/
@[simp, grind =]
lemma transverseDegree_zero {n : ℕ} (r : ℕ) :
    transverseDegree r (0 : Fin n → ℕ) = 0 := by
  simp [transverseDegree]

/-- The transverse eigenvalue monomial $\lambda_\perp^m = \prod_{r \le i < n} \lambda_i^{m_i}$ of
$\lambda : \mathrm{Fin}\,n \to R$ in a commutative monoid $R$. -/
def transverseMonomial {R : Type*} [CommMonoid R] {n : ℕ} (r : ℕ) (eig : Fin n → R)
    (m : Fin n → ℕ) : R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val), eig i ^ m i

/-- Definitional expansion of `Dynamics.transverseMonomial`. -/
lemma transverseMonomial_def {R : Type*} [CommMonoid R] {n : ℕ} (r : ℕ) (eig : Fin n → R)
    (m : Fin n → ℕ) :
    transverseMonomial r eig m =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.val), eig i ^ m i :=
  rfl

/-- Evaluating a transverse eigenvalue monomial at the zero multi-index yields $1$. -/
@[simp, grind =]
lemma transverseMonomial_zero {R : Type*} [CommMonoid R] {n : ℕ} (r : ℕ) (eig : Fin n → R) :
    transverseMonomial r eig 0 = 1 := by
  simp [transverseMonomial]

/-- When $\lambda_i = 1$ for all $i < r$, the full eigenvalue monomial $\lambda^m$ equals the
transverse monomial $\lambda_\perp^m$. -/
theorem IsFixedSubvarietyEigenvalues.multiIndexMonomial_eq_transverseMonomial {R : Type*}
    [CommMonoid R] {n r : ℕ} {eig : Fin n → R} (h : IsFixedSubvarietyEigenvalues r eig)
    (m : Fin n → ℕ) : multiIndexMonomial eig m = transverseMonomial r eig m := by
  rw [multiIndexMonomial_def, transverseMonomial_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ r ≤ i.val)]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ r ≤ i.val), eig i ^ m i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [h i (not_le.mp (Finset.mem_filter.mp hi).2), one_pow]
  rw [h1, mul_one]

/-- An eigenvalue tuple $\lambda : \mathrm{Fin}\,n \to R$ over a commutative ring $R$ is
transversely non-resonant relative to $r$ if $\lambda_i = 1$ for all $i < r$ and
$\lambda_\perp^m - \lambda_j \ne 0$ whenever $|m|_\perp \ge 2$. -/
def IsTransverselyNonResonant {R : Type*} [CommRing R] {n : ℕ} (r : ℕ) (eig : Fin n → R) : Prop :=
  IsFixedSubvarietyEigenvalues r eig ∧
    ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n,
      transverseMonomial r eig m - eig j ≠ 0

/-- Definitional expansion of `Dynamics.IsTransverselyNonResonant`. -/
lemma isTransverselyNonResonant_def {R : Type*} [CommRing R] {n r : ℕ} (eig : Fin n → R) :
    IsTransverselyNonResonant r eig =
      (IsFixedSubvarietyEigenvalues r eig ∧
        ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n,
          transverseMonomial r eig m - eig j ≠ 0) :=
  rfl

/-- Characterization of `Dynamics.IsTransverselyNonResonant`: $\lambda$ is adapted to $r$ and
$\lambda_\perp^m - \lambda_j \ne 0$ whenever $|m|_\perp \ge 2$. -/
@[simp, grind =]
lemma isTransverselyNonResonant_iff {R : Type*} [CommRing R] {n r : ℕ} {eig : Fin n → R} :
    IsTransverselyNonResonant r eig ↔
      IsFixedSubvarietyEigenvalues r eig ∧
        ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n,
          transverseMonomial r eig m - eig j ≠ 0 :=
  Iff.rfl

/-- The constant integer tuple $(2, 2, 2, 2) \in \mathbb{Z}^4$ is not transversely non-resonant
relative to $r = 2$. -/
lemma not_isTransverselyNonResonant_const_two_int :
    ¬ IsTransverselyNonResonant 2 (fun _ : Fin 4 ↦ (2 : ℤ)) := fun h ↦ by
  have h0 := h.1 0 (by decide)
  norm_num at h0

/-- Under transverse non-resonance relative to $r$, $\Delta_{m, j}(\lambda) \ne 0$ whenever
$|m|_\perp \ge 2$. -/
theorem IsTransverselyNonResonant.resonanceDenom_ne_zero {R : Type*} [CommRing R] {n r : ℕ}
    {eig : Fin n → R} (h : IsTransverselyNonResonant r eig) {m : Fin n → ℕ}
    (hm : 2 ≤ transverseDegree r m) (j : Fin n) : resonanceDenom eig m j ≠ 0 := by
  rw [resonanceDenom_def, h.1.multiIndexMonomial_eq_transverseMonomial]
  exact h.2 m hm j

/-- Specification of the parametric transverse formal linearizer step along a fixed subvariety:
if $\lambda$ is adapted to $r$ and $u \in R^\times$ equals $\lambda_\perp^m - \lambda_j$, then
`formalLinearizerStep u rhs` solves $\lambda^m c = \lambda_j c + \mathrm{rhs}$. -/
theorem transverseLinearizerStep_spec {R : Type*} [CommRing R] {n r : ℕ} {eig : Fin n → R}
    (h : IsFixedSubvarietyEigenvalues r eig) (m : Fin n → ℕ) (j : Fin n) (u : Rˣ)
    (hu : (u : R) = transverseMonomial r eig m - eig j) (rhs : R) :
    multiIndexMonomial eig m * formalLinearizerStep u rhs =
      eig j * formalLinearizerStep u rhs + rhs := by
  apply formalLinearizerStep_spec eig m j u _ rhs
  rw [resonanceDenom_def, h.multiIndexMonomial_eq_transverseMonomial, ← hu]

/-- Uniqueness of the parametric transverse formal linearizer step along a fixed subvariety: if
$\lambda$ is adapted to $r$ and $u \in R^\times$ equals $\lambda_\perp^m - \lambda_j$, then any
$c \in R$ solving $\lambda^m c = \lambda_j c + \mathrm{rhs}$ equals
`formalLinearizerStep u rhs`. -/
theorem transverseLinearizerStep_unique {R : Type*} [CommRing R] {n r : ℕ} {eig : Fin n → R}
    (h : IsFixedSubvarietyEigenvalues r eig) (m : Fin n → ℕ) (j : Fin n) (u : Rˣ)
    (hu : (u : R) = transverseMonomial r eig m - eig j) (rhs c : R)
    (hc : multiIndexMonomial eig m * c = eig j * c + rhs) :
    c = formalLinearizerStep u rhs := by
  apply formalLinearizerStep_unique eig m j u _ rhs c hc
  rw [resonanceDenom_def, h.multiIndexMonomial_eq_transverseMonomial, ← hu]

/-- Voisin's eigenvalue $4$-tuple $\lambda_{\mathrm{V}} = (1, 1, -2, -2) \in \mathbb{Z}^4$ along
the $2$-dimensional fixed locus of the duplication rational self-map of a cubic fourfold. -/
def voisinEigenvalues (i : Fin 4) : ℤ :=
  if i.val < 2 then 1 else -2

/-- Definitional expansion of `Dynamics.voisinEigenvalues`. -/
lemma voisinEigenvalues_def (i : Fin 4) :
    voisinEigenvalues i = if i.val < 2 then 1 else -2 :=
  rfl

/-- Tangential coordinates ($i < 2$) of `Dynamics.voisinEigenvalues` equal $1$. -/
@[simp]
lemma voisinEigenvalues_of_lt_two {i : Fin 4} (hi : i.val < 2) : voisinEigenvalues i = 1 := by
  simp [voisinEigenvalues, hi]

/-- Normal coordinates ($i \ge 2$) of `Dynamics.voisinEigenvalues` equal $-2$. -/
@[simp]
lemma voisinEigenvalues_of_two_le {i : Fin 4} (hi : 2 ≤ i.val) : voisinEigenvalues i = -2 := by
  simp [voisinEigenvalues, not_lt.mpr hi]

/-- Voisin's eigenvalue tuple $(1, 1, -2, -2)$ is adapted to $r = 2$. -/
theorem isFixedSubvarietyEigenvalues_voisinEigenvalues :
    IsFixedSubvarietyEigenvalues 2 voisinEigenvalues :=
  fun _ hi ↦ voisinEigenvalues_of_lt_two hi

/-- Voisin's eigenvalue tuple $(1, 1, -2, -2)$ has tangential resonances. -/
theorem hasResonance_voisinEigenvalues : HasResonance voisinEigenvalues :=
  isFixedSubvarietyEigenvalues_voisinEigenvalues.hasResonance (by decide) (by decide)

private lemma transverseMonomial_voisinEigenvalues (m : Fin 4 → ℕ) :
    transverseMonomial 2 voisinEigenvalues m = (-2 : ℤ) ^ transverseDegree 2 m := by
  rw [transverseMonomial_def, transverseDegree_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun _ hi ↦ by
    rw [voisinEigenvalues_of_two_le (Finset.mem_filter.mp hi).2]

/-- Voisin's eigenvalue tuple $(1, 1, -2, -2)$ is transversely non-resonant relative to $r = 2$. -/
theorem isTransverselyNonResonant_voisinEigenvalues :
    IsTransverselyNonResonant 2 voisinEigenvalues := by
  refine ⟨isFixedSubvarietyEigenvalues_voisinEigenvalues, fun m hm j hsub ↦ ?_⟩
  rw [transverseMonomial_voisinEigenvalues] at hsub
  have habs_two : |(-2 : ℤ)| = 2 := rfl
  have hge4 : (4 : ℤ) ≤ |(-2 : ℤ) ^ transverseDegree 2 m| := by
    rw [abs_pow, habs_two]
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm
  have hj_le : |voisinEigenvalues j| ≤ 2 := by
    rw [voisinEigenvalues_def]
    split_ifs <;> decide
  have habs := congrArg abs (sub_eq_zero.mp hsub)
  omega

/-- Over any characteristic-zero field $K$, for any $y : \mathrm{Fin}\,1 \to K$ outside the
coordinate hyperplanes, the forward $(-2)$-orbit $\{((-2)^k y_0) \mid k \in \mathbb{N}\}$ is
Zariski-dense in $K^1$. -/
theorem isZariskiDenseSet_range_linearIterate_neg_two {K : Type*} [Field K] [CharZero K]
    {y : Fin 1 → K} (hy : IsOutsideCoordHyperplanes y) :
    IsZariskiDenseSet (Set.range (linearIterate (fun _ : Fin 1 ↦ (-2 : K)) y)) :=
  isMultiplicativelyIndependent_neg_two.isZariskiDenseSet_range_linearIterate hy

/-- Over $\mathbb{Q}$, for any $y : \mathrm{Fin}\,1 \to \mathbb{Q}$ outside the coordinate
hyperplanes, the forward $(-2)$-orbit $\{((-2)^k y_0) \mid k \in \mathbb{N}\}$ is Zariski-dense in
$\mathbb{Q}^1$. -/
theorem isZariskiDenseSet_range_linearIterate_neg_two_rat {y : Fin 1 → ℚ}
    (hy : IsOutsideCoordHyperplanes y) :
    IsZariskiDenseSet (Set.range (linearIterate (fun _ : Fin 1 ↦ (-2 : ℚ)) y)) :=
  isZariskiDenseSet_range_linearIterate_neg_two hy

/-- The $1$-dimensional affine line $L_y(t) = (y_0, y_1, t y_2, t y_3)$ in $R^4$. -/
def voisinAffineLine {R : Type*} [Mul R] (y : Fin 4 → R) (t : R) (i : Fin 4) : R :=
  if i.val < 2 then y i else t * y i

/-- Definitional expansion of `Dynamics.voisinAffineLine`. -/
lemma voisinAffineLine_def {R : Type*} [Mul R] (y : Fin 4 → R) (t : R) (i : Fin 4) :
    voisinAffineLine y t i = if i.val < 2 then y i else t * y i :=
  rfl

/-- Tangential coordinates ($i < 2$) of `Dynamics.voisinAffineLine y t` equal $y_i$. -/
@[simp]
lemma voisinAffineLine_of_lt_two {R : Type*} [Mul R] (y : Fin 4 → R) (t : R) {i : Fin 4}
    (hi : i.val < 2) : voisinAffineLine y t i = y i := by
  simp [voisinAffineLine, hi]

/-- Normal coordinates ($i \ge 2$) of `Dynamics.voisinAffineLine y t` equal $t y_i$. -/
@[simp]
lemma voisinAffineLine_of_two_le {R : Type*} [Mul R] (y : Fin 4 → R) (t : R) {i : Fin 4}
    (hi : 2 ≤ i.val) : voisinAffineLine y t i = t * y i := by
  simp [voisinAffineLine, not_lt.mpr hi]

/-- Over an integral domain $R$, if $y_2 \ne 0$ or $y_3 \ne 0$, then $t \mapsto L_y(t)$ is
injective. -/
theorem voisinAffineLine_injective {R : Type*} [CommRing R] [IsDomain R] {y : Fin 4 → R}
    (hy : y 2 ≠ 0 ∨ y 3 ≠ 0) : Function.Injective (voisinAffineLine y) := fun t₁ t₂ ht ↦ by
  rcases hy with hy2 | hy3
  · have h2 : ¬ (2 : Fin 4).val < 2 := by decide
    have heq := congrFun ht 2
    simp only [voisinAffineLine, h2, ↓reduceIte] at heq
    exact mul_right_cancel₀ hy2 heq
  · have h3 : ¬ (3 : Fin 4).val < 2 := by decide
    have heq := congrFun ht 3
    simp only [voisinAffineLine, h3, ↓reduceIte] at heq
    exact mul_right_cancel₀ hy3 heq

/-- The $k$-th linear iterate of Voisin's eigenvalue tuple at $y$ equals $L_y((-2)^k)$. -/
theorem linearIterate_voisinEigenvalues_eq_voisinAffineLine {R : Type*} [CommRing R]
    (y : Fin 4 → R) (k : ℕ) :
    linearIterate (fun i ↦ (voisinEigenvalues i : R)) y k = voisinAffineLine y ((-2 : R) ^ k) := by
  ext i
  rw [linearIterate_apply]
  by_cases hi : i.val < 2
  · simp [hi]
  · simp [not_lt.mp hi]

/-- Over a characteristic-zero field $K$, any polynomial $P \in K[X_0, X_1, X_2, X_3]$ vanishing on
all forward Voisin iterates $(y_0, y_1, (-2)^k y_2, (-2)^k y_3)$ ($k \in \mathbb{N}$) vanishes
along the entire affine line $L_y(t)$ for all $t \in K$. -/
theorem eval_voisinAffineLine_eq_zero_of_eval_linearIterate_eq_zero
    {K : Type*} [Field K] [CharZero K] (y : Fin 4 → K) {P : MvPolynomial (Fin 4) K}
    (hP : ∀ k : ℕ,
      MvPolynomial.eval (linearIterate (fun i ↦ (voisinEigenvalues i : K)) y k) P = 0)
    (t : K) : MvPolynomial.eval (voisinAffineLine y t) P = 0 := by
  let Q : MvPolynomial (Fin 1) K := MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin 4 ↦
      if i.val < 2 then MvPolynomial.C (y i) else MvPolynomial.X 0 * MvPolynomial.C (y i)) P
  have heval : ∀ s : K, MvPolynomial.eval (fun _ : Fin 1 ↦ s) Q =
      MvPolynomial.eval (voisinAffineLine y s) P := fun s ↦ by
    rw [MvPolynomial.eval_eval₂, MvPolynomial.eval]
    congr 1
    · ext r
      simp
    · ext i
      rw [voisinAffineLine_def]
      by_cases hi : i.val < 2 <;> simp [hi]
  have hzero : Q = 0 := by
    apply isMultiplicativelyIndependent_neg_two.eq_zero_of_eval_linearIterate_eq_zero
      (y := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    intro k
    have hk : linearIterate (fun _ : Fin 1 ↦ (-2 : K)) (fun _ ↦ 1) k =
        fun _ ↦ (-2 : K) ^ k := by
      ext
      simp [linearIterate]
    simp only [Units.val_mk0]
    rw [hk, heval, ← linearIterate_voisinEigenvalues_eq_voisinAffineLine]
    exact hP k
  rw [← heval t, hzero, map_zero]

end ParametricLinearizationFixedSubvariety

end Dynamics
