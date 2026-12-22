module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Reduced Product Rings and the Kontsevich--Kaneko--Zagier Ring

This module formalizes the ideal of finitely supported elements in an arbitrary indexed product of
semirings, the associated reduced product commutative ring modulo finite support, and the
Kontsevich--Kaneko--Zagier ring
$\mathcal{A} = (\prod_{p} \mathbb{Z}/p\mathbb{Z}) / (\bigoplus_{p} \mathbb{Z}/p\mathbb{Z})$
together with its cofinite and odd-prime equality principles, characteristic-zero arithmetic, and
unique $\mathbb{Q}$-algebra structure.

## Main declarations

- `MultipleZeta.finiteSupportIdeal`: the ideal $I_{\mathrm{fin}}(R)$ of finitely supported elements
  in $\prod_{i \in \iota} R_i$.
- `MultipleZeta.ReducedPi`: the reduced product commutative ring
  $(\prod_{i \in \iota} R_i) / I_{\mathrm{fin}}(R)$.
- `MultipleZeta.mkReducedPi`: the canonical quotient ring homomorphism
  $(\prod_{i \in \iota} R_i) \to \mathrm{ReducedPi}\, R$.
- `MultipleZeta.nontrivial_reducedPi_of_infinite`: nontriviality of $\mathrm{ReducedPi}\, R$
  whenever infinitely many factors $R_i$ are nontrivial.
- `MultipleZeta.KanekoZagierRing`: the Kontsevich--Kaneko--Zagier commutative ring $\mathcal{A}$
  over all prime numbers $p \in \mathcal{P}$.
- `MultipleZeta.mkKanekoZagier`: the canonical quotient ring homomorphism
  $(\prod_{p \in \mathcal{P}} \mathbb{Z}/p\mathbb{Z}) \to \mathcal{A}$.
- `MultipleZeta.isUnit_intCast_kanekoZagierRing`: invertibility in $\mathcal{A}$ of every nonzero
  integer $n \in \mathbb{Z} \setminus \{0\}$.
- `MultipleZeta.instCharZeroKanekoZagierRing`: characteristic-zero instance on $\mathcal{A}$.
- `MultipleZeta.ratToKanekoZagierRingHom`: the canonical ring homomorphism $\mathbb{Q} \to
  \mathcal{A}$ induced by localization of $\mathbb{Z}$ at $\mathbb{Z} \setminus \{0\}$.
- `MultipleZeta.instAlgebraRatKanekoZagierRing`: the canonical $\mathbb{Q}$-algebra structure on
  $\mathcal{A}$.
- `MultipleZeta.instUniqueAlgebraRatKanekoZagierRing`: uniqueness of the $\mathbb{Q}$-algebra
  structure on $\mathcal{A}$.
- `MultipleZeta.algebraMap_rat_div_kanekoZagierRing`: primewise representation of rational scalars
  $a / b \in \mathbb{Q}$ in $\mathcal{A}$.

## References

* Zhonghua Li, Zhenlu Wang, Lihui Zhang, *A proof of a weighted sum conjecture for finite
  multiple zeta values of level two*, arXiv:2608.10675 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

section FiniteSupportIdeal

variable {ι : Type*}

/-- For an indexed family of semirings $(R_i)_{i \in \iota}$, `finiteSupportIdeal R` is the ideal
of the direct product $\prod_{i \in \iota} R_i$ consisting of elements whose support
$\{i \in \iota \mid f(i) \ne 0\}$ is finite. -/
def finiteSupportIdeal (R : ι → Type*) [∀ i, Semiring (R i)] : Ideal (Π i, R i) where
  carrier := {f : Π i, R i | {i : ι | f i ≠ 0}.Finite}
  add_mem' {f g} hf hg := (hf.union hg).subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Set.mem_union] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (by rw [hnot.1, hnot.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, ne_eq, not_true_eq_false, Set.ofPred_false,
      Set.finite_empty]
  smul_mem' c {f} hf := hf.subset fun i hi ↦ by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hi ⊢
    exact right_ne_zero_of_mul hi

/-- Underlying carrier set of `finiteSupportIdeal R`. -/
lemma finiteSupportIdeal_def (R : ι → Type*) [∀ i, Semiring (R i)] :
    (finiteSupportIdeal R : Set (Π i, R i)) = {f : Π i, R i | {i : ι | f i ≠ 0}.Finite} :=
  rfl

/-- An element $f \in \prod_{i \in \iota} R_i$ belongs to `finiteSupportIdeal R` if and only if
its support $\{i \in \iota \mid f(i) \ne 0\}$ is finite. -/
@[simp, grind =]
lemma mem_finiteSupportIdeal_iff {R : ι → Type*} [∀ i, Semiring (R i)] {f : Π i, R i} :
    f ∈ finiteSupportIdeal R ↔ {i : ι | f i ≠ 0}.Finite :=
  Iff.rfl

/-- Over a family of rings, the difference $f - g$ belongs to `finiteSupportIdeal R` if and only if
the disagreement set $\{i \in \iota \mid f(i) \ne g(i)\}$ is finite. -/
lemma sub_mem_finiteSupportIdeal_iff {R : ι → Type*} [∀ i, Ring (R i)] {f g : Π i, R i} :
    f - g ∈ finiteSupportIdeal R ↔ {i : ι | f i ≠ g i}.Finite := by
  rw [mem_finiteSupportIdeal_iff]
  have hsupp : {i : ι | (f - g) i ≠ 0} = {i : ι | f i ≠ g i} := by
    ext i
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, ne_eq, sub_eq_zero]
  rw [hsupp]

/-- The zero family belongs to the finite-support ideal `finiteSupportIdeal R`. -/
lemma zero_mem_finiteSupportIdeal (R : ι → Type*) [∀ i, Semiring (R i)] :
    (0 : Π i, R i) ∈ finiteSupportIdeal R :=
  (finiteSupportIdeal R).zero_mem

/-- Every single-coordinate element `Pi.single i₀ r` belongs to `finiteSupportIdeal R`. -/
lemma single_mem_finiteSupportIdeal {R : ι → Type*} [DecidableEq ι] [∀ i, Semiring (R i)]
    (i₀ : ι) (r : R i₀) :
    Pi.single i₀ r ∈ finiteSupportIdeal R := by
  rw [mem_finiteSupportIdeal_iff]
  refine (Set.finite_singleton i₀).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi ⊢
  by_contra hne
  exact hi (Pi.single_eq_of_ne hne r)

/-- On an infinite index type $\iota$ with nontrivial semiring factors $R_i$, the multiplicative
identity $1 \in \prod_{i \in \iota} R_i$ does not belong to `finiteSupportIdeal R`. -/
lemma one_notMem_finiteSupportIdeal (R : ι → Type*) [Infinite ι] [∀ i, Semiring (R i)]
    [∀ i, Nontrivial (R i)] :
    (1 : Π i, R i) ∉ finiteSupportIdeal R := by
  rw [mem_finiteSupportIdeal_iff]
  have hsupp : {i : ι | (1 : Π j, R j) i ≠ 0} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true,
      Set.mem_univ]
  rw [hsupp]
  exact Set.infinite_univ

/-- Non-vacuity witness: on an infinite index type $\iota$ with nontrivial semiring factors $R_i$,
there exists a nonzero finitely supported element in `finiteSupportIdeal R`. -/
lemma exists_ne_zero_mem_finiteSupportIdeal (R : ι → Type*) [Infinite ι]
    [∀ i, Semiring (R i)] [∀ i, Nontrivial (R i)] :
    ∃ f : Π i, R i, f ≠ 0 ∧ f ∈ finiteSupportIdeal R := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨Pi.single i₀ 1, ?_, single_mem_finiteSupportIdeal i₀ 1⟩
  intro h
  have h1 : (Pi.single i₀ (1 : R i₀)) i₀ = (0 : Π i, R i) i₀ := congr_fun h i₀
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1

end FiniteSupportIdeal

section ReducedPi

variable {ι : Type*}

/-- For an indexed family of commutative rings $(R_i)_{i \in \iota}$, `ReducedPi R` is the reduced
product ring $(\prod_{i \in \iota} R_i) / I_{\mathrm{fin}}(R)$ modulo the ideal of finitely
supported families. -/
def ReducedPi (R : ι → Type*) [∀ i, CommRing (R i)] : Type _ :=
  (Π i, R i) ⧸ finiteSupportIdeal R

/-- Commutative ring structure on `ReducedPi R`. -/
instance instCommRingReducedPi (R : ι → Type*) [∀ i, CommRing (R i)] :
    CommRing (ReducedPi R) :=
  inferInstanceAs (CommRing ((Π i, R i) ⧸ finiteSupportIdeal R))

/-- The canonical quotient ring homomorphism from $\prod_{i \in \iota} R_i$ onto `ReducedPi R`. -/
def mkReducedPi (R : ι → Type*) [∀ i, CommRing (R i)] : (Π i, R i) →+* ReducedPi R :=
  Ideal.Quotient.mk (finiteSupportIdeal R)

/-- Definitional identity equating `mkReducedPi R` with the ideal quotient projection modulo
`finiteSupportIdeal R`. -/
lemma mkReducedPi_def (R : ι → Type*) [∀ i, CommRing (R i)] :
    mkReducedPi R = Ideal.Quotient.mk (finiteSupportIdeal R) :=
  rfl

/-- Pointwise evaluation of `mkReducedPi R` as the quotient projection modulo
`finiteSupportIdeal R`. -/
lemma mkReducedPi_apply (R : ι → Type*) [∀ i, CommRing (R i)] (f : Π i, R i) :
    mkReducedPi R f = Ideal.Quotient.mk (finiteSupportIdeal R) f :=
  rfl

/-- Surjectivity of the canonical quotient projection `mkReducedPi R` onto `ReducedPi R`. -/
lemma mkReducedPi_surjective (R : ι → Type*) [∀ i, CommRing (R i)] :
    Function.Surjective (mkReducedPi R) :=
  Ideal.Quotient.mk_surjective

/-- Quotient-projection form of `mkReducedPi_eq_zero_iff`: the quotient class of $f$ modulo
`finiteSupportIdeal R` vanishes if and only if the support of $f$ is finite. -/
lemma quotient_mk_finiteSupportIdeal_eq_zero_iff {R : ι → Type*} [∀ i, CommRing (R i)]
    {f : Π i, R i} :
    Ideal.Quotient.mk (finiteSupportIdeal R) f = 0 ↔ {i : ι | f i ≠ 0}.Finite := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_finiteSupportIdeal_iff]

/-- The residue class of $f \in \prod_{i \in \iota} R_i$ in `ReducedPi R` vanishes if and only if
the support $\{i \in \iota \mid f(i) \ne 0\}$ is finite. -/
@[simp, grind =]
lemma mkReducedPi_eq_zero_iff {R : ι → Type*} [∀ i, CommRing (R i)] {f : Π i, R i} :
    mkReducedPi R f = 0 ↔ {i : ι | f i ≠ 0}.Finite :=
  quotient_mk_finiteSupportIdeal_eq_zero_iff

/-- Quotient-projection form of `mkReducedPi_eq_iff`: two families $f, g$ agree modulo
`finiteSupportIdeal R` if and only if $\{i \in \iota \mid f(i) \ne g(i)\}$ is finite. -/
lemma quotient_mk_finiteSupportIdeal_eq_iff {R : ι → Type*} [∀ i, CommRing (R i)]
    {f g : Π i, R i} :
    Ideal.Quotient.mk (finiteSupportIdeal R) f = Ideal.Quotient.mk (finiteSupportIdeal R) g ↔
      {i : ι | f i ≠ g i}.Finite := by
  rw [Ideal.Quotient.eq, sub_mem_finiteSupportIdeal_iff]

/-- Two families $f, g \in \prod_{i \in \iota} R_i$ have equal images in `ReducedPi R` if and only
if their disagreement set $\{i \in \iota \mid f(i) \ne g(i)\}$ is finite. -/
@[simp, grind =]
lemma mkReducedPi_eq_iff {R : ι → Type*} [∀ i, CommRing (R i)] {f g : Π i, R i} :
    mkReducedPi R f = mkReducedPi R g ↔ {i : ι | f i ≠ g i}.Finite :=
  quotient_mk_finiteSupportIdeal_eq_iff

/-- Cofinite-filter characterization of equality in `ReducedPi R`: two families represent the same
element of `ReducedPi R` if and only if they agree eventually along `Filter.cofinite`. -/
lemma mkReducedPi_eq_iff_eventuallyEq_cofinite {R : ι → Type*} [∀ i, CommRing (R i)]
    {f g : Π i, R i} :
    mkReducedPi R f = mkReducedPi R g ↔ ∀ᶠ i in Filter.cofinite, f i = g i := by
  rw [mkReducedPi_eq_iff, Filter.eventually_cofinite]

/-- Quotient-projection form of `mkReducedPi_eq_iff_eventuallyEq_cofinite`: two families $f, g$
agree modulo `finiteSupportIdeal R` if and only if they agree eventually along
`Filter.cofinite`. -/
lemma quotient_mk_finiteSupportIdeal_eq_iff_eventuallyEq_cofinite {R : ι → Type*}
    [∀ i, CommRing (R i)] {f g : Π i, R i} :
    Ideal.Quotient.mk (finiteSupportIdeal R) f = Ideal.Quotient.mk (finiteSupportIdeal R) g ↔
      ∀ᶠ i in Filter.cofinite, f i = g i :=
  mkReducedPi_eq_iff_eventuallyEq_cofinite

/-- If infinitely many factors $R_i$ are nontrivial, then the reduced product ring `ReducedPi R`
is nontrivial. -/
theorem nontrivial_reducedPi_of_infinite {R : ι → Type*} [∀ i, CommRing (R i)]
    (h : {i : ι | Nontrivial (R i)}.Infinite) :
    Nontrivial (ReducedPi R) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h10
  have hmk : mkReducedPi R 1 = 0 := h10
  rw [mkReducedPi_eq_zero_iff] at hmk
  apply h
  refine hmk.subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  have : Nontrivial (R i) := hi
  simp only [Pi.one_apply]
  exact one_ne_zero

end ReducedPi

section KanekoZagierRing

/-- The Kontsevich--Kaneko--Zagier ring
$\mathcal{A} = (\prod_{p \in \mathcal{P}} \mathbb{Z}/p\mathbb{Z}) /
(\bigoplus_{p \in \mathcal{P}} \mathbb{Z}/p\mathbb{Z})$, defined as the reduced product of the
prime residue fields $\mathbb{Z}/p\mathbb{Z}$ over all prime numbers $p \in \mathbb{N}$. -/
def KanekoZagierRing : Type :=
  ReducedPi (fun p : Nat.Primes ↦ ZMod p.val)

/-- Commutative ring structure on the Kontsevich--Kaneko--Zagier ring $\mathcal{A}$. -/
instance instCommRingKanekoZagierRing : CommRing KanekoZagierRing :=
  inferInstanceAs (CommRing (ReducedPi (fun p : Nat.Primes ↦ ZMod p.val)))

/-- The canonical quotient ring homomorphism
$\pi_{\mathcal{A}} : (\prod_{p \in \mathcal{P}} \mathbb{Z}/p\mathbb{Z}) \to \mathcal{A}$ onto the
Kontsevich--Kaneko--Zagier ring. -/
def mkKanekoZagier : (Π p : Nat.Primes, ZMod p.val) →+* KanekoZagierRing :=
  mkReducedPi (fun p : Nat.Primes ↦ ZMod p.val)

/-- Definitional identity equating `mkKanekoZagier` with `mkReducedPi` on prime residue fields. -/
lemma mkKanekoZagier_def :
    mkKanekoZagier = mkReducedPi (fun p : Nat.Primes ↦ ZMod p.val) :=
  rfl

/-- Pointwise evaluation of `mkKanekoZagier` via `mkReducedPi` on prime residue fields. -/
lemma mkKanekoZagier_apply (f : Π p : Nat.Primes, ZMod p.val) :
    mkKanekoZagier f = mkReducedPi (fun p : Nat.Primes ↦ ZMod p.val) f :=
  rfl

/-- Surjectivity of the canonical projection `mkKanekoZagier` onto `KanekoZagierRing`. -/
lemma mkKanekoZagier_surjective : Function.Surjective mkKanekoZagier :=
  mkReducedPi_surjective (fun p : Nat.Primes ↦ ZMod p.val)

/-- An element $\pi_{\mathcal{A}}(f) \in \mathcal{A}$ vanishes if and only if $f(p) \ne 0$ for
only finitely many primes $p$. -/
@[simp, grind =]
lemma mkKanekoZagier_eq_zero_iff {f : Π p : Nat.Primes, ZMod p.val} :
    mkKanekoZagier f = 0 ↔ {p : Nat.Primes | f p ≠ 0}.Finite :=
  mkReducedPi_eq_zero_iff

/-- Two prime-indexed families $f, g \in \prod_{p \in \mathcal{P}} \mathbb{Z}/p\mathbb{Z}$ define
the same element of $\mathcal{A}$ if and only if $\{p \in \mathcal{P} \mid f(p) \ne g(p)\}$ is
finite. -/
@[simp, grind =]
lemma mkKanekoZagier_eq_iff {f g : Π p : Nat.Primes, ZMod p.val} :
    mkKanekoZagier f = mkKanekoZagier g ↔ {p : Nat.Primes | f p ≠ g p}.Finite :=
  mkReducedPi_eq_iff

/-- Two prime-indexed families define the same element of $\mathcal{A}$ if and only if they agree
eventually along `Filter.cofinite` on `Nat.Primes`. -/
lemma mkKanekoZagier_eq_iff_eventuallyEq_cofinite {f g : Π p : Nat.Primes, ZMod p.val} :
    mkKanekoZagier f = mkKanekoZagier g ↔ ∀ᶠ p in Filter.cofinite, f p = g p :=
  mkReducedPi_eq_iff_eventuallyEq_cofinite

/-- If two prime-indexed families $f, g$ agree for all primes $p > B$, then
$\pi_{\mathcal{A}}(f) = \pi_{\mathcal{A}}(g)$ in $\mathcal{A}$. -/
lemma mkKanekoZagier_eq_of_forall_gt {f g : Π p : Nat.Primes, ZMod p.val} (B : ℕ)
    (h : ∀ p : Nat.Primes, B < p.val → f p = g p) :
    mkKanekoZagier f = mkKanekoZagier g := by
  rw [mkKanekoZagier_eq_iff]
  have hfin : {p : Nat.Primes | p.val ≤ B}.Finite :=
    (Set.finite_Iic B).preimage Nat.Primes.coe_nat_injective.injOn
  refine hfin.subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra hlt
  exact hp (h p (Nat.lt_of_not_ge hlt))

/-- If $f(p) = 0$ for all primes $p > B$, then $\pi_{\mathcal{A}}(f) = 0$ in $\mathcal{A}$. -/
lemma mkKanekoZagier_eq_zero_of_forall_gt {f : Π p : Nat.Primes, ZMod p.val} (B : ℕ)
    (h : ∀ p : Nat.Primes, B < p.val → f p = 0) :
    mkKanekoZagier f = 0 := by
  rw [← map_zero mkKanekoZagier]
  exact mkKanekoZagier_eq_of_forall_gt B fun p hp ↦ h p hp

/-- If two prime-indexed families $f, g$ agree at every odd prime ($p \ne 2$), then
$\pi_{\mathcal{A}}(f) = \pi_{\mathcal{A}}(g)$ in $\mathcal{A}$. -/
lemma mkKanekoZagier_eq_of_forall_odd_prime {f g : Π p : Nat.Primes, ZMod p.val}
    (h : ∀ p : Nat.Primes, p.val ≠ 2 → f p = g p) :
    mkKanekoZagier f = mkKanekoZagier g :=
  mkKanekoZagier_eq_of_forall_gt 2 fun p hp ↦ h p (ne_of_gt hp)

/-- If a prime-indexed family $f$ vanishes at every odd prime ($p \ne 2$), then
$\pi_{\mathcal{A}}(f) = 0$ in $\mathcal{A}$. -/
lemma mkKanekoZagier_eq_zero_of_forall_odd_prime {f : Π p : Nat.Primes, ZMod p.val}
    (h : ∀ p : Nat.Primes, p.val ≠ 2 → f p = 0) :
    mkKanekoZagier f = 0 := by
  rw [← map_zero mkKanekoZagier]
  exact mkKanekoZagier_eq_of_forall_odd_prime fun p hp ↦ h p hp

/-- Primewise representation of the natural-number cast $(n : \mathcal{A})$ in
`KanekoZagierRing`. -/
lemma natCast_kanekoZagierRing (n : ℕ) :
    (n : KanekoZagierRing) = mkKanekoZagier (fun p ↦ (n : ZMod p.val)) := by
  rw [← map_natCast mkKanekoZagier]
  rfl

/-- Primewise representation of the integer cast $(z : \mathcal{A})$ in `KanekoZagierRing`. -/
lemma intCast_kanekoZagierRing (z : ℤ) :
    (z : KanekoZagierRing) = mkKanekoZagier (fun p ↦ (z : ZMod p.val)) := by
  rw [← map_intCast mkKanekoZagier]
  rfl

/-- Primewise representation of a numeric literal `(OfNat.ofNat n : KanekoZagierRing)` for
$n \ge 2$. -/
lemma ofNat_kanekoZagierRing (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : KanekoZagierRing) = mkKanekoZagier (fun p ↦ (OfNat.ofNat n : ZMod p.val)) := by
  rw [← map_ofNat mkKanekoZagier]
  rfl

/-- The Kontsevich--Kaneko--Zagier ring $\mathcal{A}$ is nontrivial because $\mathbb{Z}/p\mathbb{Z}$
is nontrivial for every prime $p$ and there are infinitely many primes. -/
instance instNontrivialKanekoZagierRing : Nontrivial KanekoZagierRing := by
  apply nontrivial_reducedPi_of_infinite
  have huniv : {p : Nat.Primes | Nontrivial (ZMod p.val)} = Set.univ := by
    ext p
    have : Fact p.val.Prime := ⟨p.property⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact inferInstance
  rw [huniv]
  exact Set.infinite_univ

/-- Every nonzero integer $n \in \mathbb{Z} \setminus \{0\}$ casts to a unit in the
Kontsevich--Kaneko--Zagier ring $\mathcal{A}$. -/
theorem isUnit_intCast_kanekoZagierRing {n : ℤ} (hn : n ≠ 0) :
    IsUnit (n : KanekoZagierRing) := by
  let invFam : Π p : Nat.Primes, ZMod p.val := fun p ↦ (n : ZMod p.val)⁻¹
  refine IsUnit.of_mul_eq_one (mkKanekoZagier invFam) ?_
  rw [intCast_kanekoZagierRing, ← map_mul, ← map_one mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_gt n.natAbs fun p hp ↦ ?_
  have : Fact p.val.Prime := ⟨p.property⟩
  simp only [Pi.mul_apply, Pi.one_apply, invFam]
  apply mul_inv_cancel₀
  intro hzero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  have hdvd : p.val ∣ n.natAbs := Int.natCast_dvd.mp hzero
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hp)

/-- The Kontsevich--Kaneko--Zagier ring $\mathcal{A}$ has characteristic zero. -/
instance instCharZeroKanekoZagierRing : CharZero KanekoZagierRing := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  by_contra hne
  have hunit : IsUnit ((n : ℤ) : KanekoZagierRing) :=
    isUnit_intCast_kanekoZagierRing (Int.natCast_ne_zero.mpr hne)
  rw [Int.cast_natCast, hn] at hunit
  exact not_isUnit_zero hunit

/-- Canonical ring homomorphism $\mathbb{Q} \to \mathcal{A}$ induced by localization of $\mathbb{Z}$
at $\mathbb{Z} \setminus \{0\}$. -/
noncomputable def ratToKanekoZagierRingHom : ℚ →+* KanekoZagierRing :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom KanekoZagierRing)
    fun y ↦ isUnit_intCast_kanekoZagierRing (mem_nonZeroDivisors_iff_ne_zero.mp y.property)

/-- Explicit localization-lift characterization of `ratToKanekoZagierRingHom`. -/
lemma ratToKanekoZagierRingHom_def :
    ratToKanekoZagierRingHom =
      IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ)
        (g := Int.castRingHom KanekoZagierRing)
        (fun y ↦ isUnit_intCast_kanekoZagierRing (mem_nonZeroDivisors_iff_ne_zero.mp y.property)) :=
  rfl

/-- Canonical $\mathbb{Q}$-algebra structure on the Kontsevich--Kaneko--Zagier ring
$\mathcal{A}$. -/
noncomputable instance instAlgebraRatKanekoZagierRing : Algebra ℚ KanekoZagierRing :=
  ratToKanekoZagierRingHom.toAlgebra

/-- Uniqueness of the $\mathbb{Q}$-algebra structure on the Kontsevich--Kaneko--Zagier ring
$\mathcal{A}$. -/
noncomputable instance instUniqueAlgebraRatKanekoZagierRing :
    Unique (Algebra ℚ KanekoZagierRing) where
  default := instAlgebraRatKanekoZagierRing
  uniq A := Algebra.algebra_ext A instAlgebraRatKanekoZagierRing <|
    DFunLike.congr_fun <| RingHom.ext_rat _ _

/-- The structure map `algebraMap ℚ KanekoZagierRing` coincides with `ratToKanekoZagierRingHom`. -/
lemma algebraMap_rat_eq_ratToKanekoZagierRingHom :
    algebraMap ℚ KanekoZagierRing = ratToKanekoZagierRingHom :=
  rfl

/-- Primewise representation of the rational algebra map on an integer $(z : \mathbb{Q})$. -/
lemma algebraMap_rat_intCast_kanekoZagierRing (z : ℤ) :
    algebraMap ℚ KanekoZagierRing (z : ℚ) = mkKanekoZagier (fun p ↦ (z : ZMod p.val)) := by
  rw [map_intCast, intCast_kanekoZagierRing]

/-- Primewise representation of the rational algebra map on a natural number $(n : \mathbb{Q})$. -/
lemma algebraMap_rat_natCast_kanekoZagierRing (n : ℕ) :
    algebraMap ℚ KanekoZagierRing (n : ℚ) = mkKanekoZagier (fun p ↦ (n : ZMod p.val)) := by
  rw [map_natCast, natCast_kanekoZagierRing]

/-- For $a \in \mathbb{Z}$ and a nonzero $b \in \mathbb{N}$, the image of $(a : \mathbb{Q}) / b$ in
$\mathcal{A}$ is represented primewise by
$(a : \mathbb{Z}/p\mathbb{Z}) \cdot (b : \mathbb{Z}/p\mathbb{Z})^{-1}$. -/
theorem algebraMap_rat_div_kanekoZagierRing (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    algebraMap ℚ KanekoZagierRing ((a : ℚ) / (b : ℚ)) =
      mkKanekoZagier (fun p ↦ (a : ZMod p.val) * (b : ZMod p.val)⁻¹) := by
  have hb_unit : IsUnit ((b : ℤ) : KanekoZagierRing) :=
    isUnit_intCast_kanekoZagierRing (Int.natCast_ne_zero.mpr hb)
  apply hb_unit.mul_left_cancel
  have h_lhs :
      ((b : ℤ) : KanekoZagierRing) * algebraMap ℚ KanekoZagierRing ((a : ℚ) / (b : ℚ)) =
        (a : KanekoZagierRing) := by
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    rw [← map_intCast (algebraMap ℚ KanekoZagierRing) (b : ℤ), ← map_mul, Int.cast_natCast,
      mul_div_cancel₀ _ hbQ, map_intCast]
  rw [h_lhs, intCast_kanekoZagierRing (b : ℤ), intCast_kanekoZagierRing a, ← map_mul]
  refine (mkKanekoZagier_eq_of_forall_gt b fun p hp ↦ ?_).symm
  have : Fact p.val.Prime := ⟨p.property⟩
  simp only [Pi.mul_apply, Int.cast_natCast]
  have hbp : (b : ZMod p.val) ≠ 0 := by
    intro hzero
    rw [ZMod.natCast_eq_zero_iff] at hzero
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hzero) (not_le_of_gt hp)
  rw [mul_comm (b : ZMod p.val), mul_assoc, inv_mul_cancel₀ hbp, mul_one]

/-- For a nonzero $b \in \mathbb{N}$, the image of $(b : \mathbb{Q})^{-1}$ in $\mathcal{A}$ is
represented primewise by $(b : \mathbb{Z}/p\mathbb{Z})^{-1}$. -/
theorem algebraMap_rat_inv_natCast_kanekoZagierRing {b : ℕ} (hb : b ≠ 0) :
    algebraMap ℚ KanekoZagierRing (b : ℚ)⁻¹ = mkKanekoZagier (fun p ↦ (b : ZMod p.val)⁻¹) := by
  have h := algebraMap_rat_div_kanekoZagierRing 1 hb
  simp only [Int.cast_one, one_div, one_mul] at h
  exact h

end KanekoZagierRing

end MultipleZeta
