module

public import PaperLib.Algebra.Hyperstructure.FinsetSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.ENat

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Polynomials, Root Multiplicities, and Varieties over Hyperfields

Univariate and multivariate polynomials over Krasner hyperrings and hyperfields on top of
`PaperLib.Algebra.Hyperstructure.FinsetSum`, establishing Baker and Lorscheid's linear-factor
and root-multiplicity theory (*Journal of Algebra* 569 (2021), 416–441) and formulating the doubly
distributive conjectures of Bowler and Su (*Journal of Algebra* 574 (2021), 669–698) and Maxwell
(*Journal of Algebra* 637 (2024)).

## Main declarations

- `Hyperstructure.HyperPoly`, `Hyperstructure.HyperPoly.eval`, `Hyperstructure.HyperPoly.variety`,
  `Hyperstructure.HyperPoly.hmul`, `Hyperstructure.HyperPoly.rootMult`,
  `Hyperstructure.HyperPoly.mem_variety_iff_exists_hmul_linearFactor`.
- `Hyperstructure.HyperPoly.HasMultiplicityBound`, `Hyperstructure.HyperPoly.HasInheritance`,
  `Hyperstructure.HyperPoly.DoublyDistributiveMultiplicityBoundConjecture`,
  `Hyperstructure.HyperPoly.DoublyDistributiveInheritanceConjecture`,
  `Polynomial.sum_rootMultiplicity_le_rootMult_map`, `Hyperstructure.MvHyperPoly`.

## References

* James Maxwell, *Generalising Kapranov's Theorem For Tropical Geometry Over Hyperfields*,
  arXiv:2108.01524 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-- Univariate polynomials over a pointed carrier `H`, represented by `ℕ →₀ H`. -/
structure HyperPoly (H : Type*) [Zero H] where
  /-- Underlying finitely supported coefficient sequence `ℕ →₀ H`. -/
  toFinsupp : ℕ →₀ H

namespace HyperPoly

section Zero
variable {H : Type*} [Zero H]
/-- The zero univariate polynomial over `H`. -/
instance instZero : Zero (HyperPoly H) := ⟨⟨0⟩⟩

/-- The `n`-th coefficient of `p : HyperPoly H`. -/
def coeff (p : HyperPoly H) (n : ℕ) : H := p.toFinsupp n

@[simp, grind =] theorem coeff_zero (n : ℕ) : (0 : HyperPoly H).coeff n = 0 := by rfl

/-- Extensionality of univariate polynomials by coefficients. -/
@[ext] theorem ext {p q : HyperPoly H} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; congr 1; exact Finsupp.ext h

/-- Finite support `{n : ℕ | p.coeff n ≠ 0}` of `p`. -/
def support (p : HyperPoly H) : Finset ℕ := p.toFinsupp.support

@[simp, grind =] theorem mem_support_iff {p : HyperPoly H} {n : ℕ} :
    n ∈ p.support ↔ p.coeff n ≠ 0 := Finsupp.mem_support_iff

@[simp, grind =] theorem support_zero : (0 : HyperPoly H).support = ∅ := by rfl

@[simp] theorem support_eq_empty {p : HyperPoly H} : p.support = ∅ ↔ p = 0 :=
  Finsupp.support_eq_empty.trans ⟨fun h ↦ by cases p; subst h; rfl, fun h ↦ h ▸ rfl⟩

/-- Monomial `c · Xⁿ` concentrated in degree `n`. -/
noncomputable def monomial (n : ℕ) (c : H) : HyperPoly H := ⟨Finsupp.single n c⟩

@[simp, grind =] theorem coeff_monomial (n m : ℕ) (c : H) :
    (monomial n c).coeff m = if n = m then c else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

@[simp] theorem monomial_zero_right (n : ℕ) : monomial n (0 : H) = 0 := by ext m; simp

/-- Constant polynomial `c` in degree `0`. -/
noncomputable def C (c : H) : HyperPoly H := monomial 0 c

@[simp, grind =] theorem coeff_C (c : H) (n : ℕ) :
    (C c).coeff n = if n = 0 then c else 0 := by simp [C, eq_comm]

/-- Indeterminate `X` as the monic degree-`1` monomial. -/
noncomputable def X [One H] : HyperPoly H := monomial 1 (1 : H)

@[simp, grind =] theorem coeff_X [One H] (n : ℕ) :
    (X : HyperPoly H).coeff n = if n = 1 then 1 else 0 := by simp [X, eq_comm]

/-- Polynomial with prescribed coefficients `c 0, …, c n` in degrees `0, …, n` and `0` above `n`. -/
noncomputable def ofFin {n : ℕ} (c : Fin (n + 1) → H) : HyperPoly H :=
  ⟨Finsupp.onFinset (Finset.range (n + 1)) (fun k ↦ if h : k < n + 1 then c ⟨k, h⟩ else 0)
    fun k hk ↦ Finset.mem_range.mpr (by by_contra hle; simp [hle] at hk)⟩

@[simp, grind =] theorem coeff_ofFin {n : ℕ} (c : Fin (n + 1) → H) (k : ℕ) :
    (ofFin c).coeff k = if h : k < n + 1 then c ⟨k, h⟩ else 0 := by rfl

/-- Degree of `p` in `WithBot ℕ`, equal to `⊥` when `p = 0`. -/
def degree (p : HyperPoly H) : WithBot ℕ := p.support.max

/-- Natural degree of `p`, defaulting to `0` on `0`. -/
def natDegree (p : HyperPoly H) : ℕ := p.degree.unbotD 0

/-- Leading coefficient `p.coeff p.natDegree`. -/
def leadingCoeff (p : HyperPoly H) : H := p.coeff p.natDegree

@[simp, grind =] theorem degree_zero : (0 : HyperPoly H).degree = ⊥ := by rfl

@[simp, grind =] theorem natDegree_zero : (0 : HyperPoly H).natDegree = 0 := by rfl

private lemma exists_max_natDegree {p : HyperPoly H} (hp : p ≠ 0) :
    ∃ m : ℕ, p.support.max = m ∧ p.natDegree = m := by
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty (Finset.ne_empty_iff_nonempty.mp
    (mt support_eq_empty.mp hp))
  exact ⟨m, hm, by rw [natDegree, degree, hm]; rfl⟩

@[simp] theorem coeff_natDegree_ne_zero {p : HyperPoly H} (hp : p ≠ 0) :
    p.coeff p.natDegree ≠ 0 := by
  obtain ⟨m, hm, hnd⟩ := exists_max_natDegree hp
  exact hnd ▸ mem_support_iff.mp (Finset.mem_of_max hm)

@[simp] theorem coeff_eq_zero_of_natDegree_lt {p : HyperPoly H} {n : ℕ} (h : p.natDegree < n) :
    p.coeff n = 0 := by
  by_cases hp : p = 0; · simp [hp]
  · obtain ⟨m, hm, hnd⟩ := exists_max_natDegree hp
    by_contra hne; have hmax := hm ▸ Finset.le_max (mem_support_iff.mpr hne)
    exact absurd (WithBot.coe_le_coe.mp hmax) (hnd ▸ h).not_ge

@[simp] theorem le_natDegree_of_ne_zero {p : HyperPoly H} {n : ℕ} (h : p.coeff n ≠ 0) :
    n ≤ p.natDegree :=
  Nat.le_of_not_lt fun hlt ↦ h (coeff_eq_zero_of_natDegree_lt hlt)

/-- Upper bound characterization `p.natDegree ≤ N` via vanishing of coefficients above `N`. -/
theorem natDegree_le_iff_coeff_eq_zero {p : HyperPoly H} {N : ℕ} :
    p.natDegree ≤ N ↔ ∀ n : ℕ, N < n → p.coeff n = 0 :=
  ⟨fun h _ hn ↦ coeff_eq_zero_of_natDegree_lt (h.trans_lt hn), fun h ↦ by
    by_cases hp : p = 0; · simp [hp]
    · by_contra hlt; exact coeff_natDegree_ne_zero hp (h _ (Nat.lt_of_not_ge hlt))⟩
end Zero

section LinearFactorDef
variable {H : Type*} [Polygroup H] [One H]
/-- Monic linear factor `X + (-a)` with constant term `-a` and degree-`1` coefficient `1`. -/
noncomputable def linearFactor (a : H) : HyperPoly H := ofFin ![-a, (1 : H)]

@[simp, grind =] theorem coeff_linearFactor_zero (a : H) : (linearFactor a).coeff 0 = -a := by rfl

@[simp, grind =] theorem coeff_linearFactor_one (a : H) : (linearFactor a).coeff 1 = 1 := by rfl

@[simp, grind =] theorem coeff_linearFactor_add_two (a : H) (k : ℕ) :
    (linearFactor a).coeff (k + 2) = 0 := by simp [linearFactor]

@[simp] theorem linearFactor_zero : linearFactor (0 : H) = X := by ext (_ | _ | k) <;> simp
end LinearFactorDef

section Eval
variable {H : Type*} [KrasnerHyperring H]
/-- Set-valued evaluation `p(a) = ⊞_{i ∈ p.support} p.coeff i * a ^ i`. -/
def eval (p : HyperPoly H) (a : H) : Set H :=
  AddCanonicalHypergroup.haddFinset p.support (fun i ↦ p.coeff i * a ^ i)

/-- Unfolding identity for `HyperPoly.eval`. -/
lemma eval_def (p : HyperPoly H) (a : H) :
    p.eval a = AddCanonicalHypergroup.haddFinset p.support (fun i ↦ p.coeff i * a ^ i) := by rfl

@[simp, grind =] theorem eval_zero (a : H) : (0 : HyperPoly H).eval a = {0} := by simp [eval]

/-- Whenever `p.natDegree ≤ N`, `p.eval a` agrees with the hypersum over `Finset.range (N + 1)`. -/
theorem eval_eq_haddFinset_range {p : HyperPoly H} (a : H) {N : ℕ} (hN : p.natDegree ≤ N) :
    p.eval a = AddCanonicalHypergroup.haddFinset (Finset.range (N + 1))
      (fun i ↦ p.coeff i * a ^ i) :=
  AddCanonicalHypergroup.haddFinset_subset_of_eq_zero (fun i hi ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hN))) fun i _ hni ↦
    by simp [show p.coeff i = 0 by by_contra hne; exact hni (mem_support_iff.mpr hne)]

@[simp, grind =] theorem eval_monomial (n : ℕ) (c a : H) : (monomial n c).eval a = {c * a ^ n} := by
  classical
  by_cases hc : c = 0; · simp [hc]
  · simp [eval, show (monomial n c).support = {n} by ext m; simp [mem_support_iff, eq_comm, hc]]

@[simp, grind =] theorem eval_C (c a : H) : (C c).eval a = {c} := by simp [C]

@[simp, grind =] theorem eval_X (a : H) : (X : HyperPoly H).eval a = {a} := by simp [X]

@[simp, grind =] theorem eval_zero_arg (p : HyperPoly H) : p.eval 0 = {p.coeff 0} := by
  rw [eval_eq_haddFinset_range 0 le_rfl, ← AddCanonicalHypergroup.haddFinset_subset_of_eq_zero
    (s := {0}) (by simp) fun i _ hi0 ↦ by simp [zero_pow (Finset.notMem_singleton.mp hi0)]]; simp

/-- Zero locus (variety) `{a : H | 0 ∈ p.eval a}` of `p`. -/
def variety (p : HyperPoly H) : Set H := {a : H | (0 : H) ∈ p.eval a}

@[simp, grind =] theorem mem_variety_iff {p : HyperPoly H} {a : H} :
    a ∈ p.variety ↔ (0 : H) ∈ p.eval a := by rfl

/-- Scalar zero lies in `p.variety` if and only if `p.coeff 0 = 0`. -/
@[grind =] theorem zero_mem_variety_iff {p : HyperPoly H} :
    (0 : H) ∈ p.variety ↔ p.coeff 0 = 0 := by
  rw [mem_variety_iff, eval_zero_arg, Set.mem_singleton_iff, eq_comm]

/-- A nonzero constant polynomial has empty variety. -/
theorem variety_C_of_ne_zero {c : H} (hc : c ≠ 0) : (C c).variety = ∅ := by ext; simp [hc.symm]

/-- Multivalued convolution product `p ⊙ q` of two univariate polynomials over `H`. -/
def hmul (p q : HyperPoly H) : Set (HyperPoly H) :=
  {r | ∀ k : ℕ, r.coeff k ∈ AddCanonicalHypergroup.haddFinset (Finset.antidiagonal k)
    (fun ij ↦ p.coeff ij.1 * q.coeff ij.2)}

theorem mem_hmul_iff {p q r : HyperPoly H} :
    r ∈ hmul p q ↔ ∀ k : ℕ, r.coeff k ∈ AddCanonicalHypergroup.haddFinset (Finset.antidiagonal k)
      (fun ij ↦ p.coeff ij.1 * q.coeff ij.2) := by rfl

/-- Iterated multivalued product `(X - a₁) ⊙ ⋯ ⊙ (X - aₘ) ⊙ q` along a list of roots. -/
noncomputable def hmulLinearFactors : List H → HyperPoly H → Set (HyperPoly H)
  | [], q => {q}
  | a :: as, q => ⋃ r ∈ hmulLinearFactors as q, hmul (linearFactor a) r

@[simp, grind =] theorem hmulLinearFactors_nil (q : HyperPoly H) :
    hmulLinearFactors [] q = {q} := by rfl

@[simp, grind =] theorem hmulLinearFactors_cons (a : H) (as : List H) (q : HyperPoly H) :
    hmulLinearFactors (a :: as) q = ⋃ r ∈ hmulLinearFactors as q, hmul (linearFactor a) r := by rfl

/-- Coefficientwise characterization of `r ∈ hmul (linearFactor a) q`. -/
theorem mem_hmul_linearFactor_iff {a : H} {r q : HyperPoly H} :
    r ∈ hmul (linearFactor a) q ↔ r.coeff 0 = (-a) * q.coeff 0 ∧
      ∀ k : ℕ, r.coeff (k + 1) ∈ HyperAdd.hadd (q.coeff k) ((-a) * q.coeff (k + 1)) := by
  rw [mem_hmul_iff]
  have hsucc (k : ℕ) : AddCanonicalHypergroup.haddFinset (Finset.antidiagonal (k + 1))
      (fun ij ↦ (linearFactor a).coeff ij.1 * q.coeff ij.2) =
      HyperAdd.hadd (q.coeff k) ((-a) * q.coeff (k + 1)) := by
    have hsub : ({(1, k), (0, k + 1)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (k + 1) := by
      intro ij hij; simp only [Finset.mem_insert, Finset.mem_singleton] at hij
      rcases hij with rfl | rfl <;> simp [add_comm]
    rw [← AddCanonicalHypergroup.haddFinset_subset_of_eq_zero hsub,
      AddCanonicalHypergroup.haddFinset_insert (by simp),
      AddCanonicalHypergroup.haddFinset_singleton, coeff_linearFactor_one, one_mul,
      coeff_linearFactor_zero, haddLeft_singleton]
    rintro ⟨_ | _ | m, j⟩ hij hnot
    · exact False.elim (hnot (by simp [← Finset.mem_antidiagonal.mp hij]))
    · exact False.elim (hnot (by
        simp [show j = k by have := Finset.mem_antidiagonal.mp hij; omega]))
    · simp
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun k ↦ hsucc k ▸ h (k + 1)⟩, fun ⟨hz, hs⟩ n ↦ ?_⟩
  rcases n with _ | k; · simpa using hz
  · exact (hsucc k).symm ▸ hs k

/-- Nonzero `r ∈ hmul (linearFactor a) q` satisfies `q ≠ 0` and `r.natDegree = q.natDegree + 1`. -/
theorem ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor {a : H} {r q : HyperPoly H} (hr0 : r ≠ 0)
    (hr : r ∈ hmul (linearFactor a) q) : q ≠ 0 ∧ r.natDegree = q.natDegree + 1 := by
  rcases mem_hmul_linearFactor_iff.mp hr with ⟨hc0, hcs⟩
  have hq0 : q ≠ 0 := by rintro rfl; apply hr0; ext (_ | k) <;> [simp [hc0]; simpa using hcs k]
  refine ⟨hq0, le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa [coeff_eq_zero_of_natDegree_lt (show q.natDegree < k by omega),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < k + 1 by omega)] using hcs k
  · have htop := hcs q.natDegree
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, Polygroup.hadd_zero,
      Set.mem_singleton_iff] at htop
    exact le_natDegree_of_ne_zero (htop.symm ▸ coeff_natDegree_ne_zero hq0)
end Eval

section Map
variable {H₁ H₂ H₃ : Type*}
/-- Pushforward of a univariate polynomial along a unital Krasner hyperring homomorphism. -/
noncomputable def map [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁]
    [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂] (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    HyperPoly H₂ := ⟨p.toFinsupp.mapRange f f.map_zero⟩
section MapBasic
variable [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁]
  [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂] [HyperAdd H₃] [Zero H₃] [One H₃] [Mul H₃]
@[simp, grind =] theorem coeff_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) (n : ℕ) :
    (p.map f).coeff n = f (p.coeff n) := by rfl

@[simp] theorem map_id (p : HyperPoly H₁) : p.map (HyperringHom.id H₁) = p := by ext n; simp

/-- Functoriality `(p.map f).map g = p.map (g.comp f)`. -/
theorem map_comp (g : HyperringHom H₂ H₃) (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    p.map (g.comp f) = (p.map f).map g := by ext n; simp

@[simp] theorem map_zero (f : HyperringHom H₁ H₂) : (0 : HyperPoly H₁).map f = 0 := by ext n; simp

@[simp] theorem map_monomial (f : HyperringHom H₁ H₂) (n : ℕ) (c : H₁) :
    (monomial n c).map f = monomial n (f c) := by
  ext m; simp only [coeff_map, coeff_monomial]; split_ifs <;> simp

@[simp] theorem map_C (f : HyperringHom H₁ H₂) (c : H₁) : (C c).map f = C (f c) := by simp [C]

@[simp] theorem map_X (f : HyperringHom H₁ H₂) : (X : HyperPoly H₁).map f = X := by simp [X]
end MapBasic
@[simp] theorem map_linearFactor [Polygroup H₁] [One H₁] [Mul H₁] [Polygroup H₂] [One H₂] [Mul H₂]
    (f : HyperringHom H₁ H₂) (a : H₁) : (linearFactor a).map f = linearFactor (f a) := by
  ext (_ | _ | k) <;> simp
section MapEval
variable [KrasnerHyperring H₁] [KrasnerHyperring H₂]
/-- Homomorphism pushforward satisfies `f '' p.eval a ⊆ (p.map f).eval (f a)`. -/
theorem image_eval_subset_eval_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) (a : H₁) :
    f '' p.eval a ⊆ (p.map f).eval (f a) := by
  refine (f.image_haddFinset_subset _ _).trans_eq ?_; symm
  rw [eval, AddCanonicalHypergroup.haddFinset_subset_of_eq_zero
    (fun i hi ↦ mem_support_iff.mpr fun hc : p.coeff i = 0 ↦ mem_support_iff.mp hi (by simp [hc]))
    (fun i _ hni ↦ by rw [show (p.map f).coeff i = 0 by
      by_contra h; exact hni (mem_support_iff.mpr h), zero_mul])]
  exact AddCanonicalHypergroup.haddFinset_congr rfl fun i _ ↦ by simp [map_pow]

/-- Homomorphisms map roots to roots: `f '' p.variety ⊆ (p.map f).variety`. -/
theorem image_variety_subset_variety_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    f '' p.variety ⊆ (p.map f).variety := by
  rintro _ ⟨a, ha, rfl⟩
  exact mem_variety_iff.mpr (f.map_zero ▸ image_eval_subset_eval_map f p a ⟨0, ha, rfl⟩)

private lemma map_mem_hmul (f : HyperringHom H₁ H₂) {p q r : HyperPoly H₁} (hr : r ∈ hmul p q) :
    r.map f ∈ hmul (p.map f) (q.map f) := fun k ↦ by
  simpa [coeff_map, f.map_mul] using f.image_haddFinset_subset (Finset.antidiagonal k)
    (fun ij ↦ p.coeff ij.1 * q.coeff ij.2) ⟨r.coeff k, hr k, rfl⟩

/-- Iterated linear-factor products push forward along any `HyperringHom`. -/
theorem map_mem_hmulLinearFactors (f : HyperringHom H₁ H₂) {l : List H₁} {p q : HyperPoly H₁}
    (hp : p ∈ hmulLinearFactors l q) : p.map f ∈ hmulLinearFactors (l.map f) (q.map f) := by
  induction l generalizing p with
  | nil => rw [hmulLinearFactors_nil, Set.mem_singleton_iff] at hp; simp [hp]
  | cons a as ih =>
    rw [hmulLinearFactors_cons, Set.mem_iUnion₂] at hp; rcases hp with ⟨r, hr, hpr⟩
    rw [List.map_cons, hmulLinearFactors_cons, Set.mem_iUnion₂]
    exact ⟨r.map f, ih hr, by simpa using map_mem_hmul f hpr⟩
end MapEval
section MapHyperfield
variable [KrasnerHyperfield H₁] [KrasnerHyperfield H₂]
@[simp, grind =] theorem support_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    (p.map f).support = p.support := by ext n; simp [mem_support_iff, f.map_eq_zero_iff]

@[simp, grind =] theorem degree_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    (p.map f).degree = p.degree := by simp [degree]

@[simp, grind =] theorem natDegree_map (f : HyperringHom H₁ H₂) (p : HyperPoly H₁) :
    (p.map f).natDegree = p.natDegree := by simp [natDegree]

@[simp, grind =] theorem map_eq_zero_iff (f : HyperringHom H₁ H₂) {p : HyperPoly H₁} :
    p.map f = 0 ↔ p = 0 := by rw [← support_eq_empty, support_map, support_eq_empty]
end MapHyperfield
end Map

private lemma exists_chain_of_mem_haddFinset_range {H : Type*} [AddCanonicalHypergroup H]
    (g : ℕ → H) : ∀ (m : ℕ) {z : H},
      z ∈ AddCanonicalHypergroup.haddFinset (Finset.range (m + 1)) g →
      ∃ v : ℕ → H, v m = z ∧ v 0 = g 0 ∧
        (∀ k < m, v (k + 1) ∈ HyperAdd.hadd (g (k + 1)) (v k)) ∧ ∀ k, m < k → v k = 0
  | 0, z, hz => ⟨fun k ↦ if k = 0 then z else 0, by simp, by simp [show z = g 0 by simpa using hz],
      fun k hk ↦ by omega, fun k hk ↦ by dsimp only; split_ifs <;> first | omega | rfl⟩
  | m + 1, z, hz => by
    rw [Finset.range_add_one, AddCanonicalHypergroup.haddFinset_insert Finset.notMem_range_self,
      mem_haddLeft_iff] at hz; rcases hz with ⟨w, hw, hzw⟩
    obtain ⟨v₀, hvm, hv0, hstep, hzero⟩ := exists_chain_of_mem_haddFinset_range g m hw
    refine ⟨fun k ↦ if k = m + 1 then z else v₀ k, by simp, by simp [hv0], fun k hk ↦ ?_,
      fun k hk ↦ by dsimp only; split_ifs <;> first | omega | exact hzero k (by omega)⟩
    dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · split_ifs <;> first | omega | exact hstep k hlt
    · simpa [hvm] using hzw

private lemma neg_mul_pow_succ {H : Type*} [CommKrasnerHyperring H] (a b : H) (k : ℕ) :
    (-a) * b * a ^ (k + 1) = -(b * a ^ (k + 2)) := by
  rw [pow_succ a (k + 1), NonUnitalKrasnerHyperring.neg_mul, NonUnitalKrasnerHyperring.neg_mul,
    mul_comm a b, mul_assoc, mul_comm a (a ^ (k + 1))]

/-- Every polynomial divisible by `linearFactor a` has `a` in its variety. -/
theorem mem_variety_of_mem_hmul_linearFactor {H : Type*} [CommKrasnerHyperring H]
    {p q : HyperPoly H} {a : H} (hpq : p ∈ hmul (linearFactor a) q) : a ∈ p.variety := by
  rcases mem_hmul_linearFactor_iff.mp hpq with ⟨hc0, hcs⟩
  have hchain (k : ℕ) : -(q.coeff k * a ^ (k + 1)) ∈
      AddCanonicalHypergroup.haddFinset (Finset.range (k + 1)) (fun i ↦ p.coeff i * a ^ i) := by
    induction k with
    | zero =>
      simp [pow_one, pow_zero, hc0, mul_comm (q.coeff 0) a]
    | succ k ih =>
      rw [Finset.range_add_one, AddCanonicalHypergroup.haddFinset_insert Finset.notMem_range_self,
        mem_haddLeft_iff]; refine ⟨-(q.coeff k * a ^ (k + 1)), ih, ?_⟩
      have himg := (NonUnitalKrasnerHyperring.hadd_mul _ _ (a ^ (k + 1))).subset
        ⟨p.coeff (k + 1), hcs k, rfl⟩
      have hrev := (Polygroup.mem_hadd_rev (neg_mul_pow_succ a (q.coeff (k + 1)) k ▸ himg)).2
      rwa [AddCanonicalHypergroup.hadd_comm] at hrev
  have hN : q.coeff (max p.natDegree (q.natDegree + 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  rw [mem_variety_iff, eval_eq_haddFinset_range a (le_max_left _ (q.natDegree + 1))]
  simpa [hN] using hchain (max p.natDegree (q.natDegree + 1))

section Hyperfield
variable {H : Type*} [KrasnerHyperfield H]
/-- Baker and Lorscheid's linear-factor theorem: over any `KrasnerHyperfield`, `a ∈ p.variety` if
and only if `p ∈ hmul (linearFactor a) q` for some polynomial `q`. -/
theorem mem_variety_iff_exists_hmul_linearFactor {p : HyperPoly H} {a : H} :
    a ∈ p.variety ↔ ∃ q : HyperPoly H, p ∈ hmul (linearFactor a) q := by
  refine ⟨fun ha ↦ ?_, fun ⟨q, hq⟩ ↦ mem_variety_of_mem_hmul_linearFactor hq⟩
  by_cases ha0 : a = 0
  · subst ha0; refine ⟨ofFin (n := p.natDegree) (fun i ↦ p.coeff ((i : ℕ) + 1)),
      mem_hmul_linearFactor_iff.mpr ⟨by simp [zero_mem_variety_iff.mp ha], fun k ↦ ?_⟩⟩
    simp only [Polygroup.neg_zero, zero_mul, Polygroup.hadd_zero, Set.mem_singleton_iff,
      coeff_ofFin]; split_ifs with hk; · rfl
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [mem_variety_iff, eval_eq_haddFinset_range a le_rfl] at ha
    obtain ⟨v, hvd, hv0, hstep, hzero⟩ := exists_chain_of_mem_haddFinset_range _ p.natDegree ha
    have hv_ge (k : ℕ) (hk : p.natDegree ≤ k) : v k = 0 :=
      hk.lt_or_eq.elim (hzero k) fun heq ↦ heq ▸ hvd
    let q : HyperPoly H := ofFin (n := p.natDegree) (fun i ↦ (-v i) * (a ^ ((i : ℕ) + 1))⁻¹)
    have hqc (k : ℕ) : -(q.coeff k * a ^ (k + 1)) = v k := by
      simp only [q, coeff_ofFin]; split_ifs with hk
      · rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (k + 1) ha0), mul_one, neg_neg]
      · simp [hv_ge k (by omega)]
    refine ⟨q, mem_hmul_linearFactor_iff.mpr ⟨?_, fun k ↦ ?_⟩⟩
    · have h0 := hqc 0; rw [pow_one, mul_comm (q.coeff 0) a, ← NonUnitalKrasnerHyperring.neg_mul]
        at h0; simpa [hv0] using h0.symm
    · have hvk : v (k + 1) ∈ HyperAdd.hadd (p.coeff (k + 1) * a ^ (k + 1)) (v k) := by
        by_cases hk : k < p.natDegree; · exact hstep k hk
        · simp [hv_ge k (by omega), hv_ge (k + 1) (by omega),
            coeff_eq_zero_of_natDegree_lt (show p.natDegree < k + 1 by omega)]
      rw [← hqc (k + 1), ← hqc k] at hvk; have hrev := (Polygroup.mem_hadd_rev hvk).1
      rw [neg_neg, AddCanonicalHypergroup.hadd_comm, ← neg_mul_pow_succ,
        ← NonUnitalKrasnerHyperring.hadd_mul] at hrev
      rcases hrev with ⟨u, hu, huc⟩; exact mul_right_cancel₀ (pow_ne_zero (k + 1) ha0) huc ▸ hu

/-- Recursive root multiplicity of `a : H` in `p : HyperPoly H` over a `KrasnerHyperfield`. -/
noncomputable def rootMult (p : HyperPoly H) (a : H) : ℕ := by
  classical
  exact if hp : p = 0 then 0 else if a ∉ p.variety then 0
    else 1 + sSup (Set.range fun q : {q : HyperPoly H // p ∈ hmul (linearFactor a) q} ↦
      q.val.rootMult a)
termination_by p.natDegree
decreasing_by have := (ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hp q.property).2; omega

@[simp, grind =] theorem rootMult_zero (a : H) : (0 : HyperPoly H).rootMult a = 0 := by
  rw [rootMult]; simp

/-- Elements outside `p.variety` have root multiplicity `0`. -/
theorem rootMult_of_notMem_variety {p : HyperPoly H} {a : H} (ha : a ∉ p.variety) :
    p.rootMult a = 0 := by rw [rootMult]; simp [ha]

/-- Recursive unfolding formula for `rootMult` on a root `a ∈ p.variety` of `p ≠ 0`. -/
theorem rootMult_of_mem_variety {p : HyperPoly H} {a : H} (hp : p ≠ 0) (ha : a ∈ p.variety) :
    p.rootMult a = 1 + sSup ((fun q ↦ q.rootMult a) '' {q | p ∈ hmul (linearFactor a) q}) := by
  rw [rootMult]; simp only [hp, ↓reduceDIte, ha, not_true_eq_false, ↓reduceIte]; congr 2; ext; simp

/-- Every individual root multiplicity is bounded by `p.natDegree`. -/
theorem rootMult_le_natDegree (p : HyperPoly H) (a : H) : p.rootMult a ≤ p.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih =>
  by_cases hp0 : p = 0; · subst hp0; simp [← hn]
  · by_cases ha : a ∈ p.variety
    · obtain ⟨q₀, hq₀⟩ := mem_variety_iff_exists_hmul_linearFactor.mp ha
      have hd0 := (ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hp0 hq₀).2
      have hsup : sSup ((fun q ↦ q.rootMult a) '' {q | p ∈ hmul (linearFactor a) q}) ≤ n - 1 :=
        csSup_le ⟨_, q₀, hq₀, rfl⟩ fun _ ⟨q, hq, hqm⟩ ↦ by
          have := (ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hp0 hq).2
          exact hqm ▸ (ih q.natDegree (by omega) q rfl).trans (by omega)
      rw [rootMult_of_mem_variety hp0 ha]; omega
    · rw [rootMult_of_notMem_variety ha]; exact Nat.zero_le _

private lemma bddAbove_rootMult_image {p : HyperPoly H} (hp : p ≠ 0) (a : H) :
    BddAbove ((fun q : HyperPoly H ↦ q.rootMult a) '' {q | p ∈ hmul (linearFactor a) q}) :=
  ⟨p.natDegree, fun _ ⟨q, hq, hqr⟩ ↦ hqr ▸ (rootMult_le_natDegree q a).trans
    (by have := (ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hp hq).2; omega)⟩

@[simp] theorem rootMult_pos_iff {p : HyperPoly H} {a : H} (hp : p ≠ 0) :
    0 < p.rootMult a ↔ a ∈ p.variety :=
  ⟨fun hpos ↦ by by_contra ha; rw [rootMult_of_notMem_variety ha] at hpos; omega,
    fun ha ↦ by rw [rootMult_of_mem_variety hp ha]; omega⟩

/-- Every linear-factor quotient `q` of `p ≠ 0` satisfies `q.rootMult a + 1 ≤ p.rootMult a`. -/
theorem succ_rootMult_le_of_mem_hmul_linearFactor {p q : HyperPoly H} {a : H} (hp : p ≠ 0)
    (hq : p ∈ hmul (linearFactor a) q) : q.rootMult a + 1 ≤ p.rootMult a := by
  rw [rootMult_of_mem_variety hp (mem_variety_of_mem_hmul_linearFactor hq), add_comm]
  exact Nat.add_le_add_left (le_csSup (bddAbove_rootMult_image hp a) ⟨q, hq, rfl⟩) 1

/-- For `p ≠ 0` and `a ∈ p.variety`, the supremum in `rootMult` is attained by some quotient `q`. -/
theorem exists_mem_hmul_linearFactor_rootMult_eq {p : HyperPoly H} {a : H} (hp : p ≠ 0)
    (ha : a ∈ p.variety) :
    ∃ q : HyperPoly H, p ∈ hmul (linearFactor a) q ∧ p.rootMult a = q.rootMult a + 1 := by
  obtain ⟨q₀, hq₀⟩ := mem_variety_iff_exists_hmul_linearFactor.mp ha
  obtain ⟨q, hq, hsup⟩ := (Set.mem_image _ _ _).mp
    (Nat.sSup_mem ⟨_, q₀, hq₀, rfl⟩ (bddAbove_rootMult_image hp a))
  exact ⟨q, hq, by rw [rootMult_of_mem_variety hp ha, ← hsup, add_comm]⟩

/-- Dividing out `(X - b)` `m` times from `p ≠ 0` implies `m ≤ p.rootMult b`. -/
theorem le_rootMult_of_mem_hmulLinearFactors_replicate {m : ℕ} {b : H} {p q : HyperPoly H}
    (hp0 : p ≠ 0) (hp : p ∈ hmulLinearFactors (List.replicate m b) q) : m ≤ p.rootMult b := by
  induction m generalizing p with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [List.replicate_succ, hmulLinearFactors_cons, Set.mem_iUnion₂] at hp
    rcases hp with ⟨r, hr, hpr⟩
    have h1 := ih (ne_zero_and_natDegree_eq_of_mem_hmul_linearFactor hp0 hpr).1 hr
    have h2 := succ_rootMult_le_of_mem_hmul_linearFactor hp0 hpr; omega

/-- Total root multiplicity `∑' a : H, (p.rootMult a : ℕ∞)` in `ℕ∞`. -/
noncomputable def totalRootMult (p : HyperPoly H) : ℕ∞ := ∑' a : H, (p.rootMult a : ℕ∞)

/-- Unfolding identity for `HyperPoly.totalRootMult`. -/
lemma totalRootMult_def (p : HyperPoly H) :
    p.totalRootMult = ∑' a : H, (p.rootMult a : ℕ∞) := by rfl

/-- Linear-factor inheritance at a polynomial `p`. -/
def HasInheritanceAt (p : HyperPoly H) : Prop := by
  classical
  exact ∀ l : List H, (∀ a : H, l.count a ≤ p.rootMult a) → l.length ≤ p.natDegree →
    ∃ q : HyperPoly H, p ∈ hmulLinearFactors l q

theorem hasInheritanceAt_iff [DecidableEq H] {p : HyperPoly H} :
    HasInheritanceAt p ↔ ∀ l : List H, (∀ a : H, l.count a ≤ p.rootMult a) →
      l.length ≤ p.natDegree → ∃ q : HyperPoly H, p ∈ hmulLinearFactors l q := by
  rename_i instDec; unfold HasInheritanceAt
  obtain rfl := Subsingleton.elim instDec (Classical.decEq H); rfl
end Hyperfield

/-- Every nonzero polynomial over `H` has total root multiplicity at most its degree in `ℕ∞`. -/
def HasMultiplicityBound (H : Type*) [KrasnerHyperfield H] : Prop :=
  ∀ p : HyperPoly H, p ≠ 0 → p.totalRootMult ≤ (p.natDegree : ℕ∞)

theorem hasMultiplicityBound_iff {H : Type*} [KrasnerHyperfield H] :
    HasMultiplicityBound H ↔
      ∀ p : HyperPoly H, p ≠ 0 → p.totalRootMult ≤ (p.natDegree : ℕ∞) := by rfl

/-- Every nonzero polynomial over `H` has total root multiplicity equal to its degree in `ℕ∞`. -/
def HasMultiplicityEquality (H : Type*) [KrasnerHyperfield H] : Prop :=
  ∀ p : HyperPoly H, p ≠ 0 → p.totalRootMult = (p.natDegree : ℕ∞)

theorem hasMultiplicityEquality_iff {H : Type*} [KrasnerHyperfield H] :
    HasMultiplicityEquality H ↔
      ∀ p : HyperPoly H, p ≠ 0 → p.totalRootMult = (p.natDegree : ℕ∞) := by rfl

/-- Multiplicity equality implies the multiplicity bound. -/
theorem HasMultiplicityEquality.hasMultiplicityBound {H : Type*} [KrasnerHyperfield H]
    (h : HasMultiplicityEquality H) : HasMultiplicityBound H := fun p hp ↦ (h p hp).le

/-- Linear-factor inheritance for every nonzero polynomial over `H`. -/
def HasInheritance (H : Type*) [KrasnerHyperfield H] : Prop :=
  ∀ p : HyperPoly H, p ≠ 0 → HasInheritanceAt p

theorem hasInheritance_iff {H : Type*} [KrasnerHyperfield H] :
    HasInheritance H ↔ ∀ p : HyperPoly H, p ≠ 0 → HasInheritanceAt p := by rfl

section Conjectures
open CommKrasnerHyperring
universe u
/-- Doubly distributive multiplicity-bound conjecture (Maxwell, *Journal of Algebra* 637 (2024),
Conjecture 4.6; Bowler and Su, *Journal of Algebra* 574 (2021), 669–698). -/
def DoublyDistributiveMultiplicityBoundConjecture : Prop :=
  ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasMultiplicityBound H

lemma doublyDistributiveMultiplicityBoundConjecture_def :
    DoublyDistributiveMultiplicityBoundConjecture.{u} =
      ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasMultiplicityBound H := by
  rfl

theorem doublyDistributiveMultiplicityBoundConjecture_iff :
    DoublyDistributiveMultiplicityBoundConjecture.{u} ↔
      ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasMultiplicityBound H := by
  rfl

/-- Doubly distributive inheritance conjecture (Maxwell, *Journal of Algebra* 637 (2024),
Conjecture 4.7; Bowler and Su, *Journal of Algebra* 574 (2021), 669–698). -/
def DoublyDistributiveInheritanceConjecture : Prop :=
  ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasInheritance H

lemma doublyDistributiveInheritanceConjecture_def :
    DoublyDistributiveInheritanceConjecture.{u} =
      ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasInheritance H := by rfl

theorem doublyDistributiveInheritanceConjecture_iff :
    DoublyDistributiveInheritanceConjecture.{u} ↔
      ∀ (H : Type u) [KrasnerHyperfield H], IsDoublyDistributive H → HasInheritance H := by rfl
end Conjectures
end HyperPoly
end Hyperstructure

namespace Polynomial
open Hyperstructure
variable {K : Type*} [Field K]
/-- Embedding of `p : K[X]` as a `HyperPoly` over `DiscreteHyper K`. -/
noncomputable def toHyperPoly (p : K[X]) : HyperPoly (DiscreteHyper K) :=
  ⟨(AddMonoidAlgebra.coeff p).mapRange DiscreteHyper.mk rfl⟩

/-- Coefficientwise equivalence `K[X] ≃ HyperPoly (DiscreteHyper K)`. -/
noncomputable def equivHyperPoly : K[X] ≃ HyperPoly (DiscreteHyper K) :=
  ⟨toHyperPoly, fun q ↦ ⟨q.toFinsupp.mapRange DiscreteHyper.val rfl⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

@[simp, grind =] theorem equivHyperPoly_apply (p : K[X]) :
    equivHyperPoly p = p.toHyperPoly := by rfl

@[simp, grind =] theorem coeff_toHyperPoly (p : K[X]) (n : ℕ) :
    p.toHyperPoly.coeff n = ⟨p.coeff n⟩ := by rfl

@[simp] theorem toHyperPoly_zero : (0 : K[X]).toHyperPoly = 0 := by ext n; simp

@[simp] theorem support_toHyperPoly (p : K[X]) : p.toHyperPoly.support = p.support := by
  ext n; simp [HyperPoly.mem_support_iff, DiscreteHyper.ext_iff]

@[simp, grind =] theorem natDegree_toHyperPoly (p : K[X]) :
    p.toHyperPoly.natDegree = p.natDegree := by
  simp [HyperPoly.natDegree, HyperPoly.degree, natDegree, degree]

@[simp, grind =] theorem toHyperPoly_eq_zero_iff {p : K[X]} : p.toHyperPoly = 0 ↔ p = 0 :=
  ⟨fun h ↦ equivHyperPoly.injective (h.trans toHyperPoly_zero.symm), fun h ↦ h ▸ toHyperPoly_zero⟩

@[simp, grind =] theorem eval_toHyperPoly (p : K[X]) (a : K) :
    p.toHyperPoly.eval ⟨a⟩ = {⟨p.eval a⟩} := by
  rw [HyperPoly.eval, support_toHyperPoly, AddCanonicalHypergroup.haddFinset_discreteHyper,
    eval_eq_sum, sum_def]; rfl

/-- Over `DiscreteHyper K`, `p.toHyperPoly` vanishes at `a` iff `p.IsRoot a`. -/
@[grind =] theorem mem_variety_toHyperPoly_iff {p : K[X]} {a : K} :
    (⟨a⟩ : DiscreteHyper K) ∈ p.toHyperPoly.variety ↔ p.IsRoot a := by
  simp [HyperPoly.mem_variety_iff, IsRoot, DiscreteHyper.ext_iff, eq_comm]

@[simp, grind =] theorem hmul_toHyperPoly (p q : K[X]) :
    HyperPoly.hmul p.toHyperPoly q.toHyperPoly = {(p * q).toHyperPoly} := by
  ext r; rw [HyperPoly.mem_hmul_iff, Set.mem_singleton_iff, HyperPoly.ext_iff]
  exact forall_congr' fun k ↦ by rw [AddCanonicalHypergroup.haddFinset_discreteHyper,
    Set.mem_singleton_iff, coeff_toHyperPoly, coeff_mul]; rfl

private lemma linearFactor_discreteHyper_eq (a : K) :
    HyperPoly.linearFactor (⟨a⟩ : DiscreteHyper K) = (X - C a).toHyperPoly := by
  ext (_ | _ | k) <;> simp [coeff_X, coeff_C, sub_eq_add_neg]

private lemma toHyperPoly_listProd_mul_mem_hmulLinearFactors (l : List K) (q : K[X]) :
    ((l.map (fun a ↦ X - C a)).prod * q).toHyperPoly ∈
      HyperPoly.hmulLinearFactors (l.map DiscreteHyper.mk) q.toHyperPoly := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, HyperPoly.hmulLinearFactors_cons,
      Set.mem_iUnion₂]; exact ⟨_, ih, by rw [linearFactor_discreteHyper_eq, hmul_toHyperPoly]; rfl⟩

private lemma variety_discreteHyper_eq (p : HyperPoly (DiscreteHyper K)) :
    @HyperPoly.variety (DiscreteHyper K)
      KrasnerHyperfield.toCommKrasnerHyperring.toKrasnerHyperring p = p.variety := rfl

private lemma hmul_discreteHyper_eq (p q : HyperPoly (DiscreteHyper K)) :
    @HyperPoly.hmul (DiscreteHyper K)
      KrasnerHyperfield.toCommKrasnerHyperring.toKrasnerHyperring p q = HyperPoly.hmul p q := rfl

private lemma hmulLinearFactors_discreteHyper_eq (l : List (DiscreteHyper K))
    (q : HyperPoly (DiscreteHyper K)) :
    @HyperPoly.hmulLinearFactors (DiscreteHyper K)
      KrasnerHyperfield.toCommKrasnerHyperring.toKrasnerHyperring l q =
      HyperPoly.hmulLinearFactors l q := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [HyperPoly.hmulLinearFactors_cons, ih, hmul_discreteHyper_eq]

@[simp, grind =] theorem rootMult_toHyperPoly (p : K[X]) (a : K) :
    p.toHyperPoly.rootMult ⟨a⟩ = p.rootMultiplicity a := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with | _ n ih =>
  by_cases hp0 : p = 0; · subst hp0; simp
  · by_cases ha : p.IsRoot a
    · obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr ha
      have hdeg : p.natDegree = q₁.natDegree + 1 := by
        rw [hq₁, natDegree_mul (X_sub_C_ne_zero a) (right_ne_zero_of_mul (hq₁ ▸ hp0)),
          natDegree_X_sub_C, add_comm]
      have hset : {r | p.toHyperPoly ∈ HyperPoly.hmul (HyperPoly.linearFactor ⟨a⟩) r} =
          {q₁.toHyperPoly} := by
        ext r; obtain ⟨r₀, rfl⟩ := equivHyperPoly.surjective r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, equivHyperPoly_apply,
          linearFactor_discreteHyper_eq, hmul_toHyperPoly]
        exact ⟨fun h ↦ congrArg toHyperPoly (mul_left_cancel₀ (X_sub_C_ne_zero a)
            (hq₁.symm.trans (equivHyperPoly.injective h)).symm),
          fun h ↦ congrArg toHyperPoly ((equivHyperPoly.injective h) ▸ hq₁)⟩
      rw [HyperPoly.rootMult_of_mem_variety (mt toHyperPoly_eq_zero_iff.mp hp0)
        (by rw [variety_discreteHyper_eq]; exact mem_variety_toHyperPoly_iff.mpr ha)]
      simp_rw [hmul_discreteHyper_eq]; rw [hset, Set.image_singleton, csSup_singleton,
        ih q₁.natDegree (by omega) q₁ rfl, hq₁, rootMultiplicity_mul (hq₁ ▸ hp0),
        rootMultiplicity_X_sub_C_self]
    · rw [HyperPoly.rootMult_of_notMem_variety
        (by rw [variety_discreteHyper_eq]; exact mt mem_variety_toHyperPoly_iff.mp ha),
        rootMultiplicity_eq_zero ha]

private lemma tsum_rootMultiplicity_eq_card_roots {p : K[X]} (hp : p ≠ 0) :
    (∑' a : K, (p.rootMultiplicity a : ℕ∞)) = (p.roots.card : ℕ∞) := by
  classical
  rw [tsum_eq_sum (s := p.roots.toFinset)]
  · simp_rw [← count_roots]; rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
  · intro a ha; simp [rootMultiplicity_eq_zero (by rw [← mem_roots hp]; simpa using ha)]

/-- Baker and Lorscheid's fiberwise root-multiplicity inequality (`Finset` form). -/
theorem sum_finset_rootMultiplicity_le_rootMult_map {H : Type*} [KrasnerHyperfield H]
    [DecidableEq K] [DecidableEq H] (f : HyperringHom (DiscreteHyper K) H) {p : K[X]} (hp : p ≠ 0)
    (b : H) : ∑ a ∈ p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b), p.rootMultiplicity a ≤
      ((p.toHyperPoly).map f).rootMult b := by
  let M : Multiset K := p.roots.filter (fun a ↦ f ⟨a⟩ = b)
  let l : List K := M.toList
  obtain ⟨q, hq⟩ : (l.map (fun a ↦ X - C a)).prod ∣ p := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hp M).mpr (Multiset.filter_le _ _)
  have hmem := HyperPoly.map_mem_hmulLinearFactors f (show p.toHyperPoly ∈
    @HyperPoly.hmulLinearFactors (DiscreteHyper K)
      KrasnerHyperfield.toCommKrasnerHyperring.toKrasnerHyperring (l.map DiscreteHyper.mk)
      q.toHyperPoly by
    rw [hmulLinearFactors_discreteHyper_eq, hq]
    exact toHyperPoly_listProd_mul_mem_hmulLinearFactors l q)
  have hmap_l : (l.map DiscreteHyper.mk).map f = List.replicate l.length b := by
    rw [List.map_map]; refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy ↦ ?_⟩
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp ha)).2
  rw [hmap_l] at hmem
  have hp_map : (p.toHyperPoly).map f ≠ 0 := by
    rwa [ne_eq, HyperPoly.map_eq_zero_iff, toHyperPoly_eq_zero_iff]
  have hlen : l.length = ∑ a ∈ p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b), p.rootMultiplicity a :=
    by rw [Multiset.length_toList M, ← Multiset.toFinset_sum_count_eq M,
      show M.toFinset = p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b) by ext a; simp [M]]
       exact Finset.sum_congr rfl fun a ha ↦ by simp [M, (Finset.mem_filter.mp ha).2]
  exact hlen ▸ HyperPoly.le_rootMult_of_mem_hmulLinearFactors_replicate hp_map hmem

private lemma tsum_fiber_rootMultiplicity_eq_sum {H : Type*} [KrasnerHyperfield H]
    [DecidableEq K] [DecidableEq H] (f : HyperringHom (DiscreteHyper K) H) {p : K[X]} (hp : p ≠ 0)
    (b : H) : (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.val : ℕ∞)) =
      ((∑ a ∈ p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b), p.rootMultiplicity a : ℕ) : ℕ∞) := by
  let S : Finset K := p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b)
  rw [tsum_eq_sum (s := S.subtype (fun a ↦ f ⟨a⟩ = b)), Nat.cast_sum]
  · exact Finset.sum_bij (fun x _ ↦ x.val) (fun _ hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
        Finset.mem_subtype.mpr ha, rfl⟩) (fun _ _ ↦ rfl)
  · rintro ⟨a, hab⟩ hnot
    have hnr : ¬ p.IsRoot a := fun hr ↦ hnot (Finset.mem_subtype.mpr
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr), hab⟩))
    simp [rootMultiplicity_eq_zero hnr]

/-- Baker and Lorscheid's fiberwise root-multiplicity inequality in `ℕ∞`. -/
theorem sum_rootMultiplicity_le_rootMult_map {H : Type*} [KrasnerHyperfield H]
    (f : HyperringHom (DiscreteHyper K) H) {p : K[X]} (hp : p ≠ 0) (b : H) :
    (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.val : ℕ∞)) ≤
      (((p.toHyperPoly).map f).rootMult b : ℕ∞) := by
  classical
  rw [tsum_fiber_rootMultiplicity_eq_sum f hp b, Nat.cast_le]
  exact sum_finset_rootMultiplicity_le_rootMult_map f hp b

/-- Baker and Lorscheid's fiberwise root-multiplicity equality for splitting polynomials under the
degree bound on total root multiplicity. -/
theorem sum_rootMultiplicity_eq_rootMult_map_of_splits {H : Type*} [KrasnerHyperfield H]
    (f : HyperringHom (DiscreteHyper K) H) {p : K[X]} (hp : p ≠ 0)
    (hbound : ((p.toHyperPoly).map f).totalRootMult ≤ (p.natDegree : ℕ∞)) (hsplits : p.Splits)
    (b : H) : (∑' a : {a : K // f ⟨a⟩ = b}, (p.rootMultiplicity a.val : ℕ∞)) =
      (((p.toHyperPoly).map f).rootMult b : ℕ∞) := by
  classical
  let B : Finset H := insert b (p.roots.toFinset.image (fun a ↦ f ⟨a⟩))
  let lhs : H → ℕ := fun y ↦ ∑ a ∈ p.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = y), p.rootMultiplicity a
  let rhs : H → ℕ := fun y ↦ ((p.toHyperPoly).map f).rootMult y
  have hle : ∀ y ∈ B, lhs y ≤ rhs y := fun y _ ↦ sum_finset_rootMultiplicity_le_rootMult_map f hp y
  have hsum_lhs : ∑ y ∈ B, lhs y = p.natDegree := by
    dsimp only [B, lhs]; rw [Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun x : K ↦ f ⟨x⟩) ha)) _]
    simp_rw [← count_roots]; rw [Multiset.toFinset_sum_count_eq, hsplits.natDegree_eq_card_roots]
  have hsum_rhs : ∑ y ∈ B, rhs y ≤ p.natDegree :=
    Nat.cast_le.mp ((Nat.cast_sum B rhs).trans_le ((sum_le_tsum B).trans hbound))
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (hsum_lhs ▸ Finset.sum_le_sum hle) (hsum_rhs.trans_eq hsum_lhs.symm)) b
    (Finset.mem_insert_self _ _)
  rw [tsum_fiber_rootMultiplicity_eq_sum f hp b]; exact congrArg Nat.cast heq
end Polynomial

namespace DiscreteHyper
open Hyperstructure
private lemma totalRootMult_toHyperPoly {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0) :
    p.toHyperPoly.totalRootMult = (p.roots.card : ℕ∞) := by
  unfold HyperPoly.totalRootMult; rw [← tsum_comp_eq_tsum_of_equiv DiscreteHyper.equiv]
  simp [DiscreteHyper.equiv_apply, Polynomial.rootMult_toHyperPoly,
    Polynomial.tsum_rootMultiplicity_eq_card_roots hp]

/-- Every discrete field `DiscreteHyper K` satisfies `HyperPoly.HasMultiplicityBound`. -/
theorem hasMultiplicityBound {K : Type*} [Field K] :
    HyperPoly.HasMultiplicityBound (DiscreteHyper K) := by
  intro p hp; obtain ⟨p₀, rfl⟩ := Polynomial.equivHyperPoly.surjective p
  rw [Polynomial.equivHyperPoly_apply] at hp ⊢
  rw [totalRootMult_toHyperPoly (mt Polynomial.toHyperPoly_eq_zero_iff.mpr hp),
    Polynomial.natDegree_toHyperPoly, Nat.cast_le]; exact Polynomial.card_roots' p₀

/-- Every algebraically closed discrete field satisfies `HyperPoly.HasMultiplicityEquality`. -/
theorem hasMultiplicityEquality {K : Type*} [Field K] [IsAlgClosed K] :
    HyperPoly.HasMultiplicityEquality (DiscreteHyper K) := by
  intro p hp; obtain ⟨p₀, rfl⟩ := Polynomial.equivHyperPoly.surjective p
  rw [Polynomial.equivHyperPoly_apply] at hp ⊢
  have hp₀ : p₀ ≠ 0 := mt Polynomial.toHyperPoly_eq_zero_iff.mpr hp
  rw [totalRootMult_toHyperPoly hp₀, Polynomial.natDegree_toHyperPoly,
    IsAlgClosed.card_roots_eq_natDegree]

/-- Every discrete field `DiscreteHyper K` satisfies `HyperPoly.HasInheritance`. -/
theorem hasInheritance {K : Type*} [Field K] : HyperPoly.HasInheritance (DiscreteHyper K) := by
  classical
  intro p hp; obtain ⟨p₀, rfl⟩ := Polynomial.equivHyperPoly.surjective p
  rw [Polynomial.equivHyperPoly_apply] at hp ⊢
  have hp₀ : p₀ ≠ 0 := mt Polynomial.toHyperPoly_eq_zero_iff.mpr hp
  rw [HyperPoly.hasInheritanceAt_iff]; intro l hcount _
  let l₀ : List K := l.map DiscreteHyper.val
  have hle : (l₀ : Multiset K) ≤ p₀.roots := Multiset.le_iff_count.mpr fun a ↦ by
    rw [Multiset.coe_count, List.count_map_of_injective l _ (fun _ _ ↦ DiscreteHyper.ext) ⟨a⟩,
      Polynomial.count_roots, ← Polynomial.rootMult_toHyperPoly]; exact hcount ⟨a⟩
  obtain ⟨q₀, hq₀⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp₀ (l₀ : Multiset K)).mpr hle
  rw [Multiset.map_coe, Multiset.prod_coe] at hq₀; refine ⟨q₀.toHyperPoly, ?_⟩
  rw [Polynomial.hmulLinearFactors_discreteHyper_eq,
    ← show l₀.map DiscreteHyper.mk = l by simp [l₀, List.map_map, Function.comp_def], hq₀]
  exact Polynomial.toHyperPoly_listProd_mul_mem_hmulLinearFactors l₀ q₀
end DiscreteHyper

namespace Hyperstructure
/-- Multivariate polynomials in variables `σ` over `H`, represented by `(σ →₀ ℕ) →₀ H`. -/
structure MvHyperPoly (σ H : Type*) [Zero H] where
  /-- Underlying finitely supported multi-index coefficient map `(σ →₀ ℕ) →₀ H`. -/
  toFinsupp : (σ →₀ ℕ) →₀ H

namespace MvHyperPoly
section Zero
variable {σ H : Type*} [Zero H]
/-- The zero multivariate polynomial in variables `σ` over `H`. -/
instance instZero : Zero (MvHyperPoly σ H) := ⟨⟨0⟩⟩

/-- Coefficient of multi-index `m : σ →₀ ℕ` in `p : MvHyperPoly σ H`. -/
def coeff (p : MvHyperPoly σ H) (m : σ →₀ ℕ) : H := p.toFinsupp m

@[simp, grind =] theorem coeff_zero (m : σ →₀ ℕ) : (0 : MvHyperPoly σ H).coeff m = 0 := by rfl

/-- Extensionality of multivariate polynomials by multi-index coefficients. -/
@[ext] theorem ext {p q : MvHyperPoly σ H} (h : ∀ m, p.coeff m = q.coeff m) : p = q := by
  cases p; cases q; congr 1; exact Finsupp.ext h

/-- Finite multi-index support of `p : MvHyperPoly σ H`. -/
def support (p : MvHyperPoly σ H) : Finset (σ →₀ ℕ) := p.toFinsupp.support

@[simp, grind =] theorem mem_support_iff {p : MvHyperPoly σ H} {m : σ →₀ ℕ} :
    m ∈ p.support ↔ p.coeff m ≠ 0 := Finsupp.mem_support_iff

@[simp, grind =] theorem support_zero : (0 : MvHyperPoly σ H).support = ∅ := by rfl

/-- Multivariate monomial `c · X^m` concentrated at multi-index `m`. -/
noncomputable def monomial (m : σ →₀ ℕ) (c : H) : MvHyperPoly σ H := ⟨Finsupp.single m c⟩

/-- Constant multivariate polynomial `c`. -/
noncomputable def C (c : H) : MvHyperPoly σ H := monomial 0 c

/-- Coordinate variable `X_i` in `MvHyperPoly σ H`. -/
noncomputable def X [One H] (i : σ) : MvHyperPoly σ H := monomial (Finsupp.single i 1) 1

@[simp] theorem monomial_zero_right (m : σ →₀ ℕ) : monomial m (0 : H) = 0 := by
  ext n; change (Finsupp.single m (0 : H)) n = 0; simp

@[simp] theorem support_eq_empty {p : MvHyperPoly σ H} : p.support = ∅ ↔ p = 0 :=
  Finsupp.support_eq_empty.trans ⟨fun h ↦ by cases p; subst h; rfl, fun h ↦ h ▸ rfl⟩
end Zero

section Eval
variable {σ H : Type*} [CommKrasnerHyperring H]
/-- Set-valued evaluation of `p : MvHyperPoly σ H` at `x : σ → H`. -/
def eval (p : MvHyperPoly σ H) (x : σ → H) : Set H :=
  AddCanonicalHypergroup.haddFinset p.support (fun m ↦ p.coeff m * m.prod (fun i k ↦ x i ^ k))

/-- Unfolding identity for `MvHyperPoly.eval`. -/
lemma eval_def (p : MvHyperPoly σ H) (x : σ → H) :
    p.eval x =
      AddCanonicalHypergroup.haddFinset p.support
        (fun m ↦ p.coeff m * m.prod (fun i k ↦ x i ^ k)) := by rfl

@[simp, grind =] theorem coeff_monomial_apply {σ₀ H₀ : Type*} [DecidableEq σ₀] [Zero H₀]
    (m n : σ₀ →₀ ℕ) (c : H₀) :
    (monomial m c).coeff n = if m = n then c else 0 :=
  Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)

@[simp, grind =] theorem eval_zero (x : σ → H) : (0 : MvHyperPoly σ H).eval x = {0} := by
  simp [eval]

@[simp, grind =] theorem eval_monomial (m : σ →₀ ℕ) (c : H) (x : σ → H) :
    (monomial m c).eval x = {c * m.prod (fun i k ↦ x i ^ k)} := by
  classical
  by_cases hc : c = 0; · simp [hc]
  · rw [eval, show (monomial m c).support = {m} by
      ext n; by_cases hmn : m = n <;> simp [mem_support_iff, hmn, hc, eq_comm]]
    simp

@[simp, grind =] theorem eval_C (c : H) (x : σ → H) : (C c : MvHyperPoly σ H).eval x = {c} := by
  simp [C]

@[simp, grind =] theorem eval_X (i : σ) (x : σ → H) : (X i : MvHyperPoly σ H).eval x = {x i} := by
  simp [X, Finsupp.prod_single_index]

/-- Affine variety `{x : σ → H | 0 ∈ p.eval x}` of `p : MvHyperPoly σ H`. -/
def variety (p : MvHyperPoly σ H) : Set (σ → H) := {x | (0 : H) ∈ p.eval x}

@[simp, grind =] theorem mem_variety_iff {p : MvHyperPoly σ H} {x : σ → H} :
    x ∈ p.variety ↔ (0 : H) ∈ p.eval x := by rfl
end Eval

section Map
variable {σ H₁ H₂ : Type*}
/-- Coefficientwise pushforward of `MvHyperPoly σ H₁` along `f : HyperringHom H₁ H₂`. -/
noncomputable def map [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁]
    [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂] (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁) :
    MvHyperPoly σ H₂ := ⟨p.toFinsupp.mapRange f f.map_zero⟩

@[simp, grind =] theorem coeff_map [HyperAdd H₁] [Zero H₁] [One H₁] [Mul H₁]
    [HyperAdd H₂] [Zero H₂] [One H₂] [Mul H₂] (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁)
    (m : σ →₀ ℕ) : (p.map f).coeff m = f (p.coeff m) := by rfl

/-- Multivariate polynomial evaluation pushes forward by inclusion along `HyperringHom`. -/
theorem image_eval_subset_eval_map [CommKrasnerHyperring H₁] [CommKrasnerHyperring H₂]
    (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁) (x : σ → H₁) :
    f '' p.eval x ⊆ (p.map f).eval (fun i ↦ f (x i)) := by
  refine (f.image_haddFinset_subset _ _).trans_eq ?_; symm
  rw [eval, AddCanonicalHypergroup.haddFinset_subset_of_eq_zero
    (fun m hm ↦ mem_support_iff.mpr fun hc : p.coeff m = 0 ↦ mem_support_iff.mp hm (by simp [hc]))
    (fun m _ hnm ↦ by rw [show (p.map f).coeff m = 0 by
      by_contra h; exact hnm (mem_support_iff.mpr h), zero_mul])]
  exact AddCanonicalHypergroup.haddFinset_congr rfl fun m _ ↦ by simp [map_finsuppProd, map_pow]

/-- Multivariate varieties push forward along `HyperringHom`. -/
theorem image_variety_subset_variety_map [CommKrasnerHyperring H₁] [CommKrasnerHyperring H₂]
    (f : HyperringHom H₁ H₂) (p : MvHyperPoly σ H₁) :
    (fun x i ↦ f (x i)) '' p.variety ⊆ (p.map f).variety := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_variety_iff.mpr (f.map_zero ▸ image_eval_subset_eval_map f p x ⟨0, hx, rfl⟩)
end Map
end MvHyperPoly
end Hyperstructure

namespace MvPolynomial
open Hyperstructure
variable {σ R : Type*} [CommRing R]
/-- Coefficientwise equivalence `MvPolynomial σ R ≃ MvHyperPoly σ (DiscreteHyper R)`. -/
noncomputable def toMvHyperPoly : MvPolynomial σ R ≃ MvHyperPoly σ (DiscreteHyper R) :=
  ⟨fun p ↦ ⟨(AddMonoidAlgebra.coeff p).mapRange DiscreteHyper.mk rfl⟩,
    fun q ↦ ⟨q.toFinsupp.mapRange DiscreteHyper.val rfl⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

@[simp, grind =] theorem coeff_toMvHyperPoly (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (toMvHyperPoly p).coeff m = ⟨p.coeff m⟩ := by rfl

@[simp] theorem support_toMvHyperPoly (p : MvPolynomial σ R) :
    (toMvHyperPoly p).support = p.support := by
  ext m; simp [MvHyperPoly.mem_support_iff, DiscreteHyper.ext_iff]

/-- Over `DiscreteHyper R`, `toMvHyperPoly p` evaluates to `{⟨MvPolynomial.eval x p⟩}`. -/
theorem eval_toMvHyperPoly (p : MvPolynomial σ R) (x : σ → R) :
    (toMvHyperPoly p).eval (fun i ↦ ⟨x i⟩) = {⟨MvPolynomial.eval x p⟩} := by
  let ψ : DiscreteHyper R →* R := ⟨⟨DiscreteHyper.val, rfl⟩, fun _ _ ↦ rfl⟩
  rw [MvHyperPoly.eval, support_toMvHyperPoly, AddCanonicalHypergroup.haddFinset_discreteHyper,
    eval_eq]; congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (ψ.map_mul _ _).trans (congrArg (p.coeff m * ·) ((map_prod ψ _ _).trans
    (Finset.prod_congr rfl fun i _ ↦ ψ.map_pow ⟨x i⟩ (m i))))

/-- Over `DiscreteHyper R`, `toMvHyperPoly p` vanishes at `x` iff `MvPolynomial.eval x p = 0`. -/
theorem mem_variety_toMvHyperPoly_iff {p : MvPolynomial σ R} {x : σ → R} :
    (fun i ↦ (⟨x i⟩ : DiscreteHyper R)) ∈ (toMvHyperPoly p).variety ↔
      MvPolynomial.eval x p = 0 := by
  simp [MvHyperPoly.mem_variety_iff, eval_toMvHyperPoly, DiscreteHyper.ext_iff, eq_comm]
end MvPolynomial
