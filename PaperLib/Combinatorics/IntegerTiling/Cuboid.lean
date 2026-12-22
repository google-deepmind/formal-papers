module

public import PaperLib.Combinatorics.IntegerTiling.BoxProduct
public import Mathlib.RingTheory.Ideal.Span

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord
import PaperLib.NumberTheory.Cyclotomic.Splitting

/-!
# Periodic Integer Tilings: Generalized Cuboids and the Cyclotomic Cuboid Test

This module develops the cuboid calculus for periodic integer tilings on
$\mathbb{Z}/M\mathbb{Z}$: generalized step-exponent cuboid types $\mathcal{T} = (N, \delta, T)$,
alternating cuboid weights and their mask-polynomial congruences, the $(\Delta, T)$ cuboid
evaluation and its bridge to `ZMod.pairMultisetBox`, the sufficient cyclotomic divisibility
criterion for $\mathcal{T}$-nullity, classic $N$-cuboids and the equivalence between
$\Phi_N(X) \mid W(X)$, $N$-nullity, and $N$-fiber decomposition, and $D(N)$-grid localization of
$\Phi_N(X)$.

## Main declarations

* `ZMod.activePrimes`, `ZMod.IsCuboidExponents`, `ZMod.cuboidWeight`, `ZMod.IsCuboidOfType`:
  active prime directions $\mathfrak{J}_\delta$, step-exponent bounds $\delta(p) \le v_p(N)$,
  alternating cuboid weights, and mask-polynomial congruence modulo $X^N - 1$.
* `ZMod.cuboidEval`, `ZMod.cast_cuboidEval_eq_pairMultisetBox`, `ZMod.IsCuboidTypeNull`,
  `ZMod.isCuboidTypeNull_iff_forall_canonicalStep`: $(\Delta, T)$-evaluation, bridge to
  `ZMod.pairMultisetBox`, $\mathcal{T}$-nullity, and reduction to canonical step cuboids.
* `ZMod.isCuboidTypeNull_of_forall_divisor_cyclotomic_dvd`: sufficient divisor-wise cyclotomic
  divisibility criterion for $\mathcal{T}$-nullity.
* `ZMod.classicCuboidExponents`, `ZMod.IsClassicCuboid`, `ZMod.IsCuboidNull`,
  `ZMod.cyclotomic_dvd_maskPoly_tfae`, `ZMod.cyclotomic_dvd_maskPoly_iff_isCuboidNull`,
  `ZMod.cyclotomic_dvd_setMaskPoly_iff_isCuboidNull`,
  `ZMod.cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber`: classic $N$-cuboids, $N$-nullity, and
  $N$-fiber decomposition.
* `ZMod.cyclotomic_dvd_maskPoly_iff_forall_grid_topGridStep`,
  `ZMod.cyclotomic_dvd_setMaskPoly_iff_forall_grid_topGridStep`: $D(N)$-grid localization of
  cyclotomic divisibility $\Phi_N(X) \mid W(X)$.
* `ZMod.isClassicCuboid_and_not_isClassicCuboid_zmod_six`,
  `ZMod.exists_isCuboidNull_and_ne_zero_zmod_six`, `ZMod.exists_not_isCuboidNull_zmod_six`:
  nontrivial positive and negative witnesses on $\mathbb{Z}/6\mathbb{Z}$.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

section CuboidDefinitions

/-- The active prime directions $\mathfrak{J}_\delta = \{p \in \mathrm{primeFactors}(N) :
\delta(p) \ne 0\}$ of a step-exponent function $\delta : \mathbb{N} \to \mathbb{N}$ at scale $N$. -/
def activePrimes (N : ℕ) (δ : ℕ → ℕ) : Finset ℕ := N.primeFactors.filter fun p ↦ δ p ≠ 0

theorem activePrimes_def (N : ℕ) (δ : ℕ → ℕ) :
    activePrimes N δ = N.primeFactors.filter fun p ↦ δ p ≠ 0 := rfl

@[simp, grind =]
theorem mem_activePrimes_iff {N p : ℕ} {δ : ℕ → ℕ} :
    p ∈ activePrimes N δ ↔ p ∈ N.primeFactors ∧ δ p ≠ 0 := Finset.mem_filter

/-- The active prime set `activePrimes N δ` is a subset of `N.primeFactors`. -/
theorem activePrimes_subset_primeFactors (N : ℕ) (δ : ℕ → ℕ) :
    activePrimes N δ ⊆ N.primeFactors := Finset.filter_subset _ _

/-- Every element of `activePrimes N δ` is prime. -/
theorem prime_of_mem_activePrimes {N p : ℕ} {δ : ℕ → ℕ} (hp : p ∈ activePrimes N δ) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_activePrimes_iff.mp hp).1

/-- Every element of `activePrimes N δ` divides `N`. -/
theorem dvd_of_mem_activePrimes {N p : ℕ} {δ : ℕ → ℕ} (hp : p ∈ activePrimes N δ) : p ∣ N :=
  Nat.dvd_of_mem_primeFactors (mem_activePrimes_iff.mp hp).1

/-- A step-exponent function $\delta : \mathbb{N} \to \mathbb{N}$ is bounded by the prime
factorization of $N$ if $\delta(p) \le v_p(N)$ for every $p \in \mathbb{N}$. -/
def IsCuboidExponents (N : ℕ) (δ : ℕ → ℕ) : Prop := ∀ p, δ p ≤ N.factorization p

theorem isCuboidExponents_def (N : ℕ) (δ : ℕ → ℕ) :
    IsCuboidExponents N δ = ∀ p, δ p ≤ N.factorization p := rfl

@[simp, grind =]
theorem isCuboidExponents_iff {N : ℕ} {δ : ℕ → ℕ} :
    IsCuboidExponents N δ ↔ ∀ p, δ p ≤ N.factorization p := Iff.rfl

/-- Under `IsCuboidExponents N δ`, any $p \notin N.\mathrm{primeFactors}$ has $\delta(p) = 0$. -/
theorem IsCuboidExponents.eq_zero_of_notMem_primeFactors {N p : ℕ} {δ : ℕ → ℕ}
    (hδ : IsCuboidExponents N δ) (hp : p ∉ N.primeFactors) : δ p = 0 :=
  Nat.le_zero.mp ((Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])) ▸ hδ p)

/-- Under `IsCuboidExponents N δ`, $p^{\delta(p)}$ divides $N$ for every $p$. -/
theorem IsCuboidExponents.pow_dvd {N : ℕ} {δ : ℕ → ℕ} (hδ : IsCuboidExponents N δ) (p : ℕ) :
    p ^ δ p ∣ N := (pow_dvd_pow p (hδ p)).trans (Nat.ordProj_dvd N p)

/-- When $N \mid M$ ($M \ne 0$) and `IsCuboidExponents N δ`, filtering `M.primeFactors` by
$\delta(p) \ne 0$ yields `activePrimes N δ`. -/
theorem IsCuboidExponents.filter_primeFactors_eq_activePrimes {M N : ℕ} [NeZero M] (hNM : N ∣ M)
    {δ : ℕ → ℕ} (hδ : IsCuboidExponents N δ) :
    (M.primeFactors.filter fun p ↦ δ p ≠ 0) = activePrimes N δ := by
  ext p; simp only [Finset.mem_filter, mem_activePrimes_iff]
  exact ⟨fun ⟨_, hne⟩ ↦ ⟨by_contra fun hpN ↦ hne (hδ.eq_zero_of_notMem_primeFactors hpN), hne⟩,
    fun ⟨hpN, hne⟩ ↦ ⟨Nat.primeFactors_mono hNM (NeZero.ne M) hpN, hne⟩⟩

/-- Two weighted multisets on $\mathbb{Z}/N\mathbb{Z}$ ($N \ne 0$) have mask polynomials congruent
modulo $X^N - 1$ if and only if they are equal. -/
theorem X_pow_sub_one_dvd_maskPoly_sub_iff {N : ℕ} [NeZero N] {w₁ w₂ : ZMod N → ℤ} :
    (X ^ N - 1 : Polynomial ℤ) ∣ maskPoly w₁ - maskPoly w₂ ↔ w₁ = w₂ := by
  refine ⟨fun hdvd ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
  rw [← maskPoly_sub] at hdvd
  have hpoly_ne : maskPoly (w₁ - w₂) ≠ 0 := by rwa [Ne, maskPoly_eq_zero_iff, sub_eq_zero]
  have hdeg_lt := natDegree_maskPoly_lt hpoly_ne
  have hdeg_le := natDegree_le_of_dvd hdvd hpoly_ne
  have hdeg_XN : (X ^ N - 1 : Polynomial ℤ).natDegree = N := by
    simpa using natDegree_X_pow_sub_C (n := N) (a := (1 : ℤ))
  lia

/-- The alternating vertex-sum weight $\Delta : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ of the
cuboid with base $c$, active direction set $J$, and step family $d$. -/
def cuboidWeight {N : ℕ} (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) (x : ZMod N) : ℤ :=
  ∑ S ∈ J.powerset, if c + ∑ p ∈ S, d p = x then (-1 : ℤ) ^ S.card else 0

theorem cuboidWeight_def {N : ℕ} (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidWeight J c d =
      fun x ↦ ∑ S ∈ J.powerset, if c + ∑ p ∈ S, d p = x then (-1 : ℤ) ^ S.card else 0 := rfl

@[simp, grind =]
theorem cuboidWeight_apply {N : ℕ} (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) (x : ZMod N) :
    cuboidWeight J c d x =
      ∑ S ∈ J.powerset, if c + ∑ p ∈ S, d p = x then (-1 : ℤ) ^ S.card else 0 := rfl

@[simp, grind =]
theorem cuboidWeight_empty {N : ℕ} (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidWeight ∅ c d = setWeight {c} := by
  ext x; by_cases h : x = c <;> simp [cuboidWeight_apply, setWeight_apply, h, eq_comm]

/-- `cuboidWeight J c d` depends only on the restriction of `d` to `J`. -/
theorem cuboidWeight_congr {N : ℕ} {J : Finset ℕ} (c : ZMod N) {d₁ d₂ : ℕ → ZMod N}
    (hd : ∀ p ∈ J, d₁ p = d₂ p) : cuboidWeight J c d₁ = cuboidWeight J c d₂ := by
  ext x; exact Finset.sum_congr rfl fun S hS ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ hd p (Finset.mem_powerset.mp hS hp)]

/-- Translating `cuboidWeight J c d` by $t$ shifts the base point from $c$ to $t + c$. -/
theorem translateWeight_cuboidWeight {N : ℕ} (t : ZMod N) (J : Finset ℕ) (c : ZMod N)
    (d : ℕ → ZMod N) : translateWeight t (cuboidWeight J c d) = cuboidWeight J (t + c) d := by
  ext x; simp only [translateWeight_apply, cuboidWeight_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have heq : (c + ∑ p ∈ S, d p = x - t) ↔ (t + c + ∑ p ∈ S, d p = x) :=
    ⟨fun h ↦ by rw [add_assoc, h, add_sub_cancel],
      fun h ↦ by rw [← h, add_assoc, add_sub_cancel_left]⟩
  simp [heq]

private lemma sum_powerset_insert {α : Type*} [AddCommMonoid α] {p : ℕ} {J : Finset ℕ}
    (hp : p ∉ J) (f : Finset ℕ → α) :
    ∑ S ∈ (insert p J).powerset, f S =
      ∑ S ∈ J.powerset, f S + ∑ S ∈ J.powerset, f (insert p S) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1; refine Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq ↦ ?_
    have hp₁ : p ∉ S₁ := fun h ↦ hp (Finset.mem_powerset.mp hS₁ h)
    have hp₂ : p ∉ S₂ := fun h ↦ hp (Finset.mem_powerset.mp hS₂ h)
    simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using congrArg (·.erase p) heq
  · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact hp (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self p T))

/-- Inserting a fresh direction $p \notin J$ splits `cuboidWeight` into $\Delta_J -
\tau_{d(p)}\Delta_J$. -/
theorem cuboidWeight_insert {N p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidWeight (insert p J) c d =
      cuboidWeight J c d - translateWeight (d p) (cuboidWeight J c d) := by
  ext x
  rw [Pi.sub_apply, translateWeight_cuboidWeight, cuboidWeight_apply, cuboidWeight_apply,
    cuboidWeight_apply, sum_powerset_insert hp, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hpS : p ∉ S := fun h ↦ hp (Finset.mem_powerset.mp hS h)
  rw [Finset.sum_insert hpS, Finset.card_insert_of_notMem hpS, pow_succ,
    show c + (d p + ∑ q ∈ S, d q) = d p + c + ∑ q ∈ S, d q by ring]
  split_ifs <;> ring

/-- Difference form of `cuboidWeight_insert`, expressing $\Delta_{\{p\} \cup J}(c)$ as
$\Delta_J(c) - \Delta_J(c + d(p))$. -/
theorem cuboidWeight_insert_eq_sub_add {N p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (c : ZMod N)
    (d : ℕ → ZMod N) :
    cuboidWeight (insert p J) c d = cuboidWeight J c d - cuboidWeight J (c + d p) d := by
  rw [cuboidWeight_insert hp, translateWeight_cuboidWeight, add_comm]

/-- Telescoping decomposition of `cuboidWeight` when $d(p) = r \cdot s$ for $p \notin J$. -/
theorem cuboidWeight_mul_step {N p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (c : ZMod N)
    (d : ℕ → ZMod N) (s : ZMod N) (r : ℕ) (hd : d p = r • s) :
    cuboidWeight (insert p J) c d =
      ∑ j ∈ Finset.range r, cuboidWeight (insert p J) (c + j • s) (Function.update d p s) := by
  have hcongr : ∀ y : ZMod N, cuboidWeight J y (Function.update d p s) = cuboidWeight J y d :=
    fun y ↦ cuboidWeight_congr y fun q hq ↦ Function.update_of_ne (by rintro rfl; exact hp hq) _ _
  have hterm : ∀ j : ℕ, cuboidWeight (insert p J) (c + j • s) (Function.update d p s) =
      cuboidWeight J (c + j • s) d - cuboidWeight J (c + (j + 1) • s) d := fun j ↦ by
    rw [cuboidWeight_insert_eq_sub_add hp, Function.update_self, hcongr, hcongr, succ_nsmul,
      add_assoc]
  ext x; rw [Finset.sum_apply]; simp_rw [hterm, Pi.sub_apply]
  rw [Finset.sum_range_sub' (fun j ↦ cuboidWeight J (c + j • s) d x) r, zero_nsmul, add_zero,
    ← hd, ← Pi.sub_apply, ← cuboidWeight_insert_eq_sub_add hp]

/-- Mask-polynomial congruence for `cuboidWeight` modulo $X^N - 1$. -/
theorem X_pow_sub_one_dvd_maskPoly_cuboidWeight_sub {N : ℕ} [NeZero N] (J : Finset ℕ)
    (c : ZMod N) (d : ℕ → ZMod N) :
    (X ^ N - 1 : Polynomial ℤ) ∣
      maskPoly (cuboidWeight J c d) - X ^ c.val * ∏ p ∈ J, (1 - X ^ (d p).val) := by
  classical
  induction J using Finset.induction with
  | empty =>
    rw [cuboidWeight_empty, ← setMaskPoly_eq_maskPoly, setMaskPoly_singleton, Finset.prod_empty,
      mul_one, sub_self]
    exact dvd_zero _
  | insert p J hp ih =>
    rw [cuboidWeight_insert hp, maskPoly_sub, Finset.prod_insert hp]
    set P := maskPoly (cuboidWeight J c d)
    have hsplit : P - maskPoly (translateWeight (d p) (cuboidWeight J c d)) -
          X ^ c.val * ((1 - X ^ (d p).val) * ∏ q ∈ J, (1 - X ^ (d q).val)) =
        (1 - X ^ (d p).val) * (P - X ^ c.val * ∏ q ∈ J, (1 - X ^ (d q).val)) +
          (X ^ (d p).val * P - maskPoly (translateWeight (d p) (cuboidWeight J c d))) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih _)
      (X_pow_sub_one_dvd_X_pow_mul_maskPoly_sub_translateWeight (d p) (cuboidWeight J c d))

/-- Pushing forward `cuboidWeight J c d` along $N \mid M$ reduces base and steps modulo $N$. -/
theorem inducedWeight_cuboidWeight {M N : ℕ} [NeZero M] (hN : N ∣ M) (J : Finset ℕ)
    (c : ZMod M) (d : ℕ → ZMod M) :
    inducedWeight N (cuboidWeight J c d) =
      cuboidWeight J (ZMod.castHom hN (ZMod N) c) (fun p ↦ ZMod.castHom hN (ZMod N) (d p)) := by
  ext y; rw [inducedWeight_eq_sum_castHom hN, cuboidWeight_apply]
  simp_rw [cuboidWeight_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  set v : ZMod M := c + ∑ p ∈ S, d p
  rw [show ZMod.castHom hN (ZMod N) c + ∑ p ∈ S, ZMod.castHom hN (ZMod N) (d p) =
    ZMod.castHom hN (ZMod N) v by simp [v, map_add, map_sum]]
  by_cases hv : ZMod.castHom hN (ZMod N) v = y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, Finset.sum_eq_single v]
    · simp
    · intro x _ hxv; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxv
    · exact fun hmem ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hvx ↦
      absurd ((congrArg (ZMod.castHom hN (ZMod N)) hvx).trans (Finset.mem_filter.mp hx).2) hv

/-- A weighted multiset $\Delta : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ is a cuboid of
step-exponent type $\delta$ at scale $N$ if $\Delta = \mathrm{cuboidWeight}(\mathfrak{J}_\delta,
c, d)$ with $\gcd(\mathrm{val}(d(p)), N) = N / p^{\delta(p)}$ for all
$p \in \mathfrak{J}_\delta$. -/
def IsCuboidOfType {N : ℕ} (δ : ℕ → ℕ) (Δ : ZMod N → ℤ) : Prop :=
  ∃ (c : ZMod N) (d : ℕ → ZMod N),
    (∀ p ∈ activePrimes N δ, Nat.gcd (d p).val N = N / p ^ δ p) ∧
      Δ = cuboidWeight (activePrimes N δ) c d

theorem isCuboidOfType_def {N : ℕ} (δ : ℕ → ℕ) (Δ : ZMod N → ℤ) :
    IsCuboidOfType δ Δ = ∃ (c : ZMod N) (d : ℕ → ZMod N),
      (∀ p ∈ activePrimes N δ, Nat.gcd (d p).val N = N / p ^ δ p) ∧
        Δ = cuboidWeight (activePrimes N δ) c d := rfl

@[simp, grind =]
theorem isCuboidOfType_iff {N : ℕ} {δ : ℕ → ℕ} {Δ : ZMod N → ℤ} :
    IsCuboidOfType δ Δ ↔ ∃ (c : ZMod N) (d : ℕ → ZMod N),
      (∀ p ∈ activePrimes N δ, Nat.gcd (d p).val N = N / p ^ δ p) ∧
        Δ = cuboidWeight (activePrimes N δ) c d := Iff.rfl

/-- Mask-polynomial characterization of `IsCuboidOfType` modulo $X^N - 1$. -/
theorem isCuboidOfType_iff_X_pow_sub_one_dvd {N : ℕ} [NeZero N] (δ : ℕ → ℕ) (Δ : ZMod N → ℤ) :
    IsCuboidOfType δ Δ ↔
      ∃ (c : ZMod N) (d : ℕ → ZMod N),
        (∀ p ∈ activePrimes N δ, Nat.gcd (d p).val N = N / p ^ δ p) ∧
          (X ^ N - 1 : Polynomial ℤ) ∣
            maskPoly Δ - X ^ c.val * ∏ p ∈ activePrimes N δ, (1 - X ^ (d p).val) := by
  rw [isCuboidOfType_iff]
  refine exists_congr fun c ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  have hmod := X_pow_sub_one_dvd_maskPoly_cuboidWeight_sub (activePrimes N δ) c d
  exact ⟨fun h ↦ h ▸ hmod,
    fun h ↦ X_pow_sub_one_dvd_maskPoly_sub_iff.mp (by simpa using dvd_sub h hmod)⟩

/-- Translating a cuboid of type $\delta$ preserves `IsCuboidOfType δ`. -/
theorem IsCuboidOfType.translateWeight {N : ℕ} {δ : ℕ → ℕ} {Δ : ZMod N → ℤ}
    (h : IsCuboidOfType δ Δ) (t : ZMod N) : IsCuboidOfType δ (translateWeight t Δ) := by
  rcases h with ⟨c, d, hgcd, rfl⟩
  exact ⟨t + c, d, hgcd, translateWeight_cuboidWeight t (activePrimes N δ) c d⟩

/-- Canonical cuboid with steps $d(p) = N / p^{\delta(p)}$ for valid exponents $\delta$. -/
theorem isCuboidOfType_canonicalStep {N : ℕ} [NeZero N] {δ : ℕ → ℕ}
    (hδ : IsCuboidExponents N δ) (c : ZMod N) :
    IsCuboidOfType δ
      (cuboidWeight (activePrimes N δ) c (fun p ↦ ((N / p ^ δ p : ℕ) : ZMod N))) := by
  refine ⟨c, fun p ↦ ((N / p ^ δ p : ℕ) : ZMod N), fun p hp ↦ ?_, rfl⟩
  have hlt : N / p ^ δ p < N := Nat.div_lt_self (NeZero.pos N)
    (one_lt_pow₀ (prime_of_mem_activePrimes hp).one_lt (mem_activePrimes_iff.mp hp).2)
  rw [val_natCast_of_lt hlt, Nat.gcd_eq_left (Nat.div_dvd_of_dvd (hδ.pow_dvd p))]

@[simp, grind =]
theorem weightConv_setWeight_singleton_right {N : ℕ} [NeZero N] (w : ZMod N → ℤ) (t : ZMod N) :
    weightConv w (setWeight ({t} : Finset (ZMod N))) = translateWeight t w := by
  ext x; rw [weightConv_apply, translateWeight_apply, Finset.sum_eq_single t]
  · simp
  · intro y _ hyt; simp [hyt]
  · exact fun hmem ↦ absurd (Finset.mem_univ t) hmem

/-- Pushing forward a translated weight along $N \mid M$ translates by the reduced shift. -/
theorem inducedWeight_translateWeight {M N : ℕ} [NeZero M] (hN : N ∣ M) (t : ZMod M)
    (w : ZMod M → ℤ) :
    inducedWeight N (translateWeight t w) =
      translateWeight (ZMod.castHom hN (ZMod N) t) (inducedWeight N w) := by
  ext z
  rw [translateWeight_apply, inducedWeight_eq_sum_castHom hN, inducedWeight_eq_sum_castHom hN]
  refine Finset.sum_bij (fun x _ ↦ x - t) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
    (fun _ _ ↦ rfl)
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub] at hx ⊢; rw [hx]
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u + t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, hu, sub_add_cancel]⟩,
      add_sub_cancel_right u t⟩

/-- The $(\Delta, T)$-evaluation $\mathbb{W}^{\mathcal{T}}[\Delta] = \mathbb{W}_N^N[\Delta * T]
= \sum_{z \in \mathbb{Z}/N\mathbb{Z}} w^N(z)\,(\Delta * T)(z)$. -/
def cuboidEval {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ) (w : ZMod M → ℤ)
    (Δ : ZMod N → ℤ) : ℤ := ∑ z : ZMod N, inducedWeight N w z * weightConv Δ T z

theorem cuboidEval_def {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N T w Δ = ∑ z : ZMod N, inducedWeight N w z * weightConv Δ T z := rfl

/-- Exact bridge between `cuboidEval` and the top-divisor entry of `pairMultisetBox`. -/
theorem cast_cuboidEval_eq_pairMultisetBox {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T : ZMod N → ℤ) (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    (cuboidEval N T w Δ : ℝ) = pairMultisetBox N (inducedWeight N w) (weightConv Δ T) N := by
  rw [cuboidEval_def, pairMultisetBox_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hgcd : ∀ z : ZMod N, Nat.gcd (a - z).val N = N ↔ z = a := fun z ↦ by
    rw [Nat.gcd_eq_right_iff_dvd]
    exact ⟨fun h ↦ (sub_eq_zero.mp ((val_eq_zero _).mp
      (Nat.eq_zero_of_dvd_of_lt h (val_lt _)))).symm, fun h ↦ by subst h; simp⟩
  simp [hgcd]

/-- Explicit alternating vertex-sum formula for `cuboidEval` on `cuboidWeight J c d`. -/
theorem cuboidEval_cuboidWeight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N T w (cuboidWeight J c d) =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card *
        ∑ t : ZMod N, T t * inducedWeight N w ((c + ∑ p ∈ S, d p) + t) := by
  rw [cuboidEval_def]
  simp_rw [weightConv_apply, cuboidWeight_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  set v : ZMod N := c + ∑ p ∈ S, d p
  rw [Finset.sum_eq_single (v + t)]
  · simp [v, add_sub_cancel_right]; ring
  · intro z _ hne; simp [v, show v ≠ z - t from fun h ↦ hne (by rw [h, sub_add_cancel])]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Subset and $0$–$1$ template specialization of `cuboidEval_cuboidWeight`. -/
theorem cuboidEval_setWeight_cuboidWeight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T₀ : Finset (ZMod N)) (A : Finset (ZMod M)) (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight T₀) (setWeight A) (cuboidWeight J c d) =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card *
        ∑ t ∈ T₀, inducedWeight N (setWeight A) ((c + ∑ p ∈ S, d p) + t) := by
  rw [cuboidEval_cuboidWeight]; refine Finset.sum_congr rfl fun S _ ↦ congrArg _ ?_
  simp_rw [setWeight_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

@[simp, grind =]
theorem cuboidEval_setWeight_singleton_zero {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w Δ =
      ∑ z : ZMod N, inducedWeight N w z * Δ z := by simp [cuboidEval_def]

@[simp, grind =]
theorem cuboidEval_inducedWeight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N T (inducedWeight N w) Δ = cuboidEval N T w Δ := by
  simp only [cuboidEval_def, inducedWeight_self]

@[simp, grind =]
theorem cuboidEval_zero_weight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (Δ : ZMod N → ℤ) : cuboidEval N T (0 : ZMod M → ℤ) Δ = 0 := by
  simp [cuboidEval_def, inducedWeight_apply]

@[simp, grind =]
theorem cuboidEval_zero_right {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) : cuboidEval N T w 0 = 0 := by simp [cuboidEval_def, weightConv_apply]

/-- `cuboidEval` is additive in the template argument $T$. -/
theorem cuboidEval_add_template {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T₁ T₂ : ZMod N → ℤ) (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N (T₁ + T₂) w Δ = cuboidEval N T₁ w Δ + cuboidEval N T₂ w Δ := by
  simp_rw [cuboidEval_def, weightConv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    mul_add, Finset.sum_add_distrib]

/-- `cuboidEval` respects subtraction in the template argument $T$. -/
theorem cuboidEval_sub_template {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T₁ T₂ : ZMod N → ℤ) (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N (T₁ - T₂) w Δ = cuboidEval N T₁ w Δ - cuboidEval N T₂ w Δ := by
  simp_rw [cuboidEval_def, weightConv_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_sub_distrib]

/-- `cuboidEval` is additive in the multiset weight $w$. -/
theorem cuboidEval_add_weight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w₁ w₂ : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N T (w₁ + w₂) Δ = cuboidEval N T w₁ Δ + cuboidEval N T w₂ Δ := by
  simp_rw [cuboidEval_def, inducedWeight_apply, Pi.add_apply, Finset.sum_add_distrib, add_mul,
    Finset.sum_add_distrib]

/-- `cuboidEval` respects subtraction in the multiset weight $w$. -/
theorem cuboidEval_sub_weight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w₁ w₂ : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N T (w₁ - w₂) Δ = cuboidEval N T w₁ Δ - cuboidEval N T w₂ Δ := by
  simp_rw [cuboidEval_def, inducedWeight_apply, Pi.sub_apply, Finset.sum_sub_distrib, sub_mul,
    Finset.sum_sub_distrib]

/-- `cuboidEval` is additive in the cuboid weight $\Delta$. -/
theorem cuboidEval_add_right {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) (Δ₁ Δ₂ : ZMod N → ℤ) :
    cuboidEval N T w (Δ₁ + Δ₂) = cuboidEval N T w Δ₁ + cuboidEval N T w Δ₂ := by
  simp_rw [cuboidEval_def, weightConv_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.sum_add_distrib]

/-- `cuboidEval` respects subtraction in the cuboid weight $\Delta$. -/
theorem cuboidEval_sub_right {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (T : ZMod N → ℤ)
    (w : ZMod M → ℤ) (Δ₁ Δ₂ : ZMod N → ℤ) :
    cuboidEval N T w (Δ₁ - Δ₂) = cuboidEval N T w Δ₁ - cuboidEval N T w Δ₂ := by
  simp_rw [cuboidEval_def, weightConv_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_sub_distrib]

/-- `cuboidEval` distributes over finite sums in the cuboid weight $\Delta$. -/
theorem cuboidEval_sum_right {ι : Type*} {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T : ZMod N → ℤ) (w : ZMod M → ℤ) (s : Finset ι) (f : ι → ZMod N → ℤ) :
    cuboidEval N T w (∑ i ∈ s, f i) = ∑ i ∈ s, cuboidEval N T w (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, cuboidEval_add_right, ih, Finset.sum_insert ha]

/-- Shifting a convolution factor between the template and cuboid arguments in `cuboidEval`. -/
theorem cuboidEval_weightConv_template {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (U T : ZMod N → ℤ) (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N (weightConv U T) w Δ = cuboidEval N T w (weightConv Δ U) := by
  simp only [cuboidEval_def, weightConv_assoc]

/-- Translating $w$ by $t$ shifts the cuboid argument of `cuboidEval` by $-\bar{t}$. -/
theorem cuboidEval_translateWeight_weight {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (T : ZMod N → ℤ) (t : ZMod M) (w : ZMod M → ℤ) (Δ : ZMod N → ℤ) :
    cuboidEval N T (translateWeight t w) Δ =
      cuboidEval N T w (translateWeight (-ZMod.castHom hN (ZMod N) t) Δ) := by
  rw [cuboidEval_def, cuboidEval_def, inducedWeight_translateWeight hN]
  set t' := ZMod.castHom hN (ZMod N) t
  have hshift : ∀ z : ZMod N,
      weightConv (translateWeight (-t') Δ) T z = weightConv Δ T (z + t') := fun z ↦
    Finset.sum_congr rfl fun y _ ↦ congrArg (· * T y) (congrArg Δ (by ring))
  simp_rw [hshift, translateWeight_apply]
  exact Finset.sum_equiv (Equiv.subRight t') (by simp) fun z _ ↦ by
    change inducedWeight N w (z - t') * weightConv Δ T z =
      inducedWeight N w (z - t') * weightConv Δ T (z - t' + t')
    rw [sub_add_cancel]

/-- A weighted multiset $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$ is $\mathcal{T}$-null for
$\mathcal{T} = (N, \delta, T)$ if $\mathbb{W}^{\mathcal{T}}[\Delta] = 0$ for every cuboid $\Delta$
of step-exponent type $\delta$ at scale $N$. -/
def IsCuboidTypeNull {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (δ : ℕ → ℕ)
    (T : ZMod N → ℤ) (w : ZMod M → ℤ) : Prop :=
  ∀ Δ : ZMod N → ℤ, IsCuboidOfType δ Δ → cuboidEval N T w Δ = 0

theorem isCuboidTypeNull_def {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (δ : ℕ → ℕ)
    (T : ZMod N → ℤ) (w : ZMod M → ℤ) :
    IsCuboidTypeNull N δ T w = ∀ Δ : ZMod N → ℤ, IsCuboidOfType δ Δ → cuboidEval N T w Δ = 0 := rfl

@[simp, grind =]
theorem isCuboidTypeNull_iff {M : ℕ} [NeZero M] {N : ℕ} [NeZero N] {δ : ℕ → ℕ}
    {T : ZMod N → ℤ} {w : ZMod M → ℤ} :
    IsCuboidTypeNull N δ T w ↔
      ∀ Δ : ZMod N → ℤ, IsCuboidOfType δ Δ → cuboidEval N T w Δ = 0 := Iff.rfl

/-- Pushing $w$ forward to $\mathbb{Z}/N\mathbb{Z}$ preserves `IsCuboidTypeNull N δ T`. -/
theorem isCuboidTypeNull_inducedWeight_iff {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (δ : ℕ → ℕ) (T : ZMod N → ℤ) (w : ZMod M → ℤ) :
    IsCuboidTypeNull N δ T (inducedWeight N w) ↔ IsCuboidTypeNull N δ T w := by
  simp [isCuboidTypeNull_iff]

/-- The zero weight is $\mathcal{T}$-null for every cuboid type $(N, \delta, T)$. -/
theorem isCuboidTypeNull_zero {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (δ : ℕ → ℕ)
    (T : ZMod N → ℤ) : IsCuboidTypeNull N δ T (0 : ZMod M → ℤ) :=
  fun _ _ ↦ cuboidEval_zero_weight N T _

/-- The sum of two $\mathcal{T}$-null weights is $\mathcal{T}$-null. -/
theorem IsCuboidTypeNull.add {M : ℕ} [NeZero M] {N : ℕ} [NeZero N] {δ : ℕ → ℕ}
    {T : ZMod N → ℤ} {w₁ w₂ : ZMod M → ℤ} (h₁ : IsCuboidTypeNull N δ T w₁)
    (h₂ : IsCuboidTypeNull N δ T w₂) : IsCuboidTypeNull N δ T (w₁ + w₂) := fun Δ hΔ ↦ by
  rw [cuboidEval_add_weight, h₁ Δ hΔ, h₂ Δ hΔ, add_zero]

/-- The difference of two $\mathcal{T}$-null weights is $\mathcal{T}$-null. -/
theorem IsCuboidTypeNull.sub {M : ℕ} [NeZero M] {N : ℕ} [NeZero N] {δ : ℕ → ℕ}
    {T : ZMod N → ℤ} {w₁ w₂ : ZMod M → ℤ} (h₁ : IsCuboidTypeNull N δ T w₁)
    (h₂ : IsCuboidTypeNull N δ T w₂) : IsCuboidTypeNull N δ T (w₁ - w₂) := fun Δ hΔ ↦ by
  rw [cuboidEval_sub_weight, h₁ Δ hΔ, h₂ Δ hΔ, sub_self]

/-- Translation of a $\mathcal{T}$-null weight preserves `IsCuboidTypeNull` when $N \mid M$. -/
theorem IsCuboidTypeNull.translateWeight {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    {δ : ℕ → ℕ} {T : ZMod N → ℤ} {w : ZMod M → ℤ} (hw : IsCuboidTypeNull N δ T w)
    (t : ZMod M) : IsCuboidTypeNull N δ T (translateWeight t w) := fun Δ hΔ ↦ by
  rw [cuboidEval_translateWeight_weight hN]; exact hw _ (hΔ.translateWeight _)

/-- Nullity against the singleton template $\{0\}$ implies nullity against any template $T$. -/
theorem IsCuboidTypeNull.of_singleton_zero {M N : ℕ} [NeZero M] [NeZero N] {δ : ℕ → ℕ}
    {w : ZMod M → ℤ} (hw : IsCuboidTypeNull N δ (setWeight ({0} : Finset (ZMod N))) w)
    (T : ZMod N → ℤ) : IsCuboidTypeNull N δ T w := fun Δ hΔ ↦ by
  have hexp : cuboidEval N T w Δ = ∑ t : ZMod N, T t *
      cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (ZMod.translateWeight t Δ) := by
    simp_rw [cuboidEval_setWeight_singleton_zero, cuboidEval_def, weightConv_apply,
      translateWeight_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hexp]; exact Finset.sum_eq_zero fun t _ ↦ by rw [hw _ (hΔ.translateWeight t), mul_zero]

/-- Telescoping induction for `cuboidEval`: if `cuboidEval N T w (cuboidWeight J c s) = 0` for
every base $c \in \mathbb{Z}/N\mathbb{Z}$, then the same holds when each step $d(p)$ for $p \in K
\subseteq J$ is a natural-number multiple of $s(p)$ and $d(p) = s(p)$ on $J \setminus K$. -/
theorem cuboidEval_eq_zero_of_forall_mul_step {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (T : ZMod N → ℤ) (w : ZMod M → ℤ) (J : Finset ℕ) (s : ℕ → ZMod N)
    (hbase : ∀ c : ZMod N, cuboidEval N T w (cuboidWeight J c s) = 0) :
    ∀ K ⊆ J, ∀ (c : ZMod N) (d : ℕ → ZMod N),
      (∀ p ∈ J \ K, d p = s p) → (∀ p ∈ K, ∃ r : ℕ, d p = r • s p) →
        cuboidEval N T w (cuboidWeight J c d) = 0 := by
  classical
  intro K; induction K using Finset.induction with
  | empty =>
    intro _ c d hfix _
    rw [cuboidWeight_congr c fun p hp ↦ hfix p (by simp [hp])]; exact hbase c
  | insert p0 K hp0 ih =>
    intro hsub c d hfix hmul
    obtain ⟨r, hr⟩ := hmul p0 (Finset.mem_insert_self p0 K)
    have hJ_eq : J = insert p0 (J.erase p0) :=
      (Finset.insert_erase (hsub (Finset.mem_insert_self p0 K))).symm
    rw [hJ_eq, cuboidWeight_mul_step (Finset.notMem_erase p0 J) c d (s p0) r hr,
      ← hJ_eq, cuboidEval_sum_right]
    refine Finset.sum_eq_zero fun j _ ↦ ih ((Finset.subset_insert p0 K).trans hsub)
      (c + j • s p0) (Function.update d p0 (s p0)) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases eq_or_ne q p0 with rfl | hqp
      · simp
      · rw [Function.update_of_ne hqp]
        exact hfix q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, fun hmem ↦
          (Finset.mem_insert.mp hmem).elim hqp (Finset.mem_sdiff.mp hq).2⟩)
    · rw [Function.update_of_ne (by rintro rfl; exact hp0 hq)]
      exact hmul q (Finset.mem_insert_of_mem hq)

/-- When `IsCuboidExponents N δ`, $\mathcal{T}$-nullity is equivalent to vanishing of `cuboidEval`
on all canonical-step cuboids with steps $N / p^{\delta(p)}$. -/
theorem isCuboidTypeNull_iff_forall_canonicalStep {M : ℕ} [NeZero M] {N : ℕ} [NeZero N]
    {δ : ℕ → ℕ} (hδ : IsCuboidExponents N δ) (T : ZMod N → ℤ) (w : ZMod M → ℤ) :
    IsCuboidTypeNull N δ T w ↔
      ∀ c : ZMod N, cuboidEval N T w
        (cuboidWeight (activePrimes N δ) c (fun p ↦ ((N / p ^ δ p : ℕ) : ZMod N))) = 0 := by
  refine ⟨fun h c ↦ h _ (isCuboidOfType_canonicalStep hδ c), fun h Δ ⟨c, d, hgcd, hΔ⟩ ↦ ?_⟩
  subst hΔ
  refine cuboidEval_eq_zero_of_forall_mul_step N T w (activePrimes N δ)
    (fun p ↦ ((N / p ^ δ p : ℕ) : ZMod N)) h (activePrimes N δ) Finset.Subset.rfl c d
    (fun p hp ↦ absurd (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2) fun p hp ↦ ?_
  have hdvd : N / p ^ δ p ∣ (d p).val := hgcd p hp ▸ Nat.gcd_dvd_left _ _
  exact ⟨(d p).val / (N / p ^ δ p), by
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.div_mul_cancel hdvd, natCast_zmod_val]⟩

end CuboidDefinitions

section SufficientCyclotomicCondition

/-- **Sufficient cyclotomic divisibility criterion for $\mathcal{T}$-nullity**: if $N \mid M$
($M, N \ne 0$) and for every divisor $m \mid N$, $\Phi_m(X)$ divides at least one of $W(X)$,
$T(X)$, or $1 - X^{N / p^{\delta(p)}}$ for some $p \in \mathfrak{J}_\delta$, then $w$ is
$\mathcal{T}$-null. -/
theorem isCuboidTypeNull_of_forall_divisor_cyclotomic_dvd {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) {δ : ℕ → ℕ} (T : ZMod N → ℤ) (w : ZMod M → ℤ)
    (hdiv : ∀ m ∈ N.divisors,
      Polynomial.cyclotomic m ℤ ∣ maskPoly w ∨ Polynomial.cyclotomic m ℤ ∣ maskPoly T ∨
        ∃ p ∈ activePrimes N δ,
          Polynomial.cyclotomic m ℤ ∣ 1 - (X : Polynomial ℤ) ^ (N / p ^ δ p)) :
    IsCuboidTypeNull N δ T w := by
  intro Δ ⟨c, d, hgcd, hΔ⟩; subst hΔ
  let C : ZMod N → ℤ := weightConv (cuboidWeight (activePrimes N δ) c d) T
  let B : ZMod N → ℤ := setWeight ({0} : Finset (ZMod N))
  have hB_box : ∀ m ∈ N.divisors, pairMultisetBox N B B m = if m = N then 1 else 0 := fun m _ ↦ by
    rw [pairMultisetBox_def, Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [B, eq_comm]
      · intro c' _ hc'; simp [B, hc']
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · intro a _ ha; exact Finset.sum_eq_zero fun c' _ ↦ by simp [B, ha]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hinner_eq : boxInner N (pairMultisetBox N (inducedWeight N w) C) (pairMultisetBox N B B) =
      (cuboidEval N T w (cuboidWeight (activePrimes N δ) c d) : ℝ) := by
    rw [boxInner_def, cast_cuboidEval_eq_pairMultisetBox]
    have hN_mem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne N⟩
    rw [Finset.sum_eq_single N]
    · simp [C, hB_box N hN_mem, Nat.div_self (NeZero.pos N)]
    · intro m hm hmN
      rw [hB_box m hm, ite_eq_right_iff.mpr fun h ↦ absurd h hmN, mul_zero, zero_div]
    · exact fun hmem ↦ absurd hN_mem hmem
  have hcomplex_zero :
      ((cuboidEval N T w (cuboidWeight (activePrimes N δ) c d) : ℝ) : ℂ) = 0 := by
    rw [← hinner_eq, boxInner_pairMultisetBox_eq_sum_cyclotomicPairSum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
    have hcyc_XN : Polynomial.cyclotomic m ℤ ∣ X ^ N - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
      exact Finset.dvd_prod_of_mem _ hm
    have hC_mod : Polynomial.cyclotomic m ℤ ∣
        maskPoly (cuboidWeight (activePrimes N δ) c d) * maskPoly T - maskPoly C :=
      hcyc_XN.trans (X_pow_sub_one_dvd_maskPoly_mul_sub_weightConv _ _)
    have hΔ_mod : Polynomial.cyclotomic m ℤ ∣
        maskPoly (cuboidWeight (activePrimes N δ) c d) -
          X ^ c.val * ∏ p ∈ activePrimes N δ, (1 - X ^ (d p).val) :=
      hcyc_XN.trans (X_pow_sub_one_dvd_maskPoly_cuboidWeight_sub _ _ _)
    rcases hdiv m hm with hw_dvd | hT_dvd | ⟨p, hp, hp_dvd⟩
    · have hwN := (cyclotomic_dvd_maskPoly_inducedWeight_iff hN
        (Nat.dvd_of_mem_divisors hm) w).mpr hw_dvd
      rw [cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_left hm_pos hwN, mul_zero, zero_mul]
    · have hC_dvd : Polynomial.cyclotomic m ℤ ∣ maskPoly C := by
        simpa using dvd_sub (dvd_mul_of_dvd_right hT_dvd
          (maskPoly (cuboidWeight (activePrimes N δ) c d))) hC_mod
      rw [cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_right hm_pos _ hC_dvd, mul_zero, zero_mul]
    · obtain ⟨k, hk⟩ : N / p ^ δ p ∣ (d p).val := hgcd p hp ▸ Nat.gcd_dvd_left _ _
      have h1_sub : (1 - (X : Polynomial ℤ) ^ (N / p ^ δ p)) ∣ 1 - X ^ (d p).val := by
        rw [hk, pow_mul]; simpa using sub_dvd_pow_sub_pow (1 : Polynomial ℤ) (X ^ (N / p ^ δ p)) k
      have hprod : Polynomial.cyclotomic m ℤ ∣
          X ^ c.val * ∏ q ∈ activePrimes N δ, (1 - (X : Polynomial ℤ) ^ (d q).val) :=
        dvd_mul_of_dvd_right ((hp_dvd.trans h1_sub).trans
          (Finset.dvd_prod_of_mem (fun q ↦ 1 - (X : Polynomial ℤ) ^ (d q).val) hp)) _
      have hΔ_dvd : Polynomial.cyclotomic m ℤ ∣ maskPoly (cuboidWeight (activePrimes N δ) c d) :=
        by simpa using dvd_add hΔ_mod hprod
      have hC_dvd : Polynomial.cyclotomic m ℤ ∣ maskPoly C := by
        simpa using dvd_sub (dvd_mul_of_dvd_left hΔ_dvd (maskPoly T)) hC_mod
      rw [cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_right hm_pos _ hC_dvd, mul_zero, zero_mul]
  exact Int.cast_eq_zero.mp (Complex.ofReal_eq_zero.mp hcomplex_zero)

end SufficientCyclotomicCondition

section ClassicCuboidsAndCyclotomicTest

private lemma cyclotomic_dvd_one_sub_X_pow_of_dvd {m s : ℕ} (hs : 0 < s) (hm : m ∣ s) :
    Polynomial.cyclotomic m ℤ ∣ 1 - (X : Polynomial ℤ) ^ s := by
  rw [← neg_sub, dvd_neg, ← prod_cyclotomic_eq_X_pow_sub_one hs ℤ]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hm, hs.ne'⟩)

/-- The classic $N$-cuboid step-exponent function $\delta^{(N)}$, equal to $1$ on prime factors of
$N$ and $0$ otherwise. -/
def classicCuboidExponents (N p : ℕ) : ℕ := if p ∈ N.primeFactors then 1 else 0

theorem classicCuboidExponents_def (N p : ℕ) :
    classicCuboidExponents N p = if p ∈ N.primeFactors then 1 else 0 := rfl

@[simp, grind =]
theorem classicCuboidExponents_apply (N p : ℕ) :
    classicCuboidExponents N p = if p ∈ N.primeFactors then 1 else 0 := rfl

@[simp, grind =]
theorem activePrimes_classicCuboidExponents (N : ℕ) :
    activePrimes N (classicCuboidExponents N) = N.primeFactors := by
  ext p; simp [mem_activePrimes_iff]

/-- `classicCuboidExponents N` satisfies `IsCuboidExponents N`. -/
theorem isCuboidExponents_classicCuboidExponents (N : ℕ) :
    IsCuboidExponents N (classicCuboidExponents N) := fun p ↦ by
  rw [classicCuboidExponents_apply]; split_ifs with hp
  · exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)
  · exact Nat.zero_le _

/-- A weighted multiset $\Delta : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ is a classic $N$-cuboid
if it has step-exponent type `classicCuboidExponents N`. -/
def IsClassicCuboid {N : ℕ} (Δ : ZMod N → ℤ) : Prop :=
  IsCuboidOfType (classicCuboidExponents N) Δ

theorem isClassicCuboid_def {N : ℕ} (Δ : ZMod N → ℤ) :
    IsClassicCuboid Δ = IsCuboidOfType (classicCuboidExponents N) Δ := rfl

@[simp, grind =]
theorem isClassicCuboid_iff {N : ℕ} {Δ : ZMod N → ℤ} :
    IsClassicCuboid Δ ↔ IsCuboidOfType (classicCuboidExponents N) Δ := Iff.rfl

/-- A weighted multiset $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$ is $N$-null if its evaluation
against every classic $N$-cuboid (with template $\{0\}$) vanishes. -/
def IsCuboidNull {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (w : ZMod M → ℤ) : Prop :=
  IsCuboidTypeNull N (classicCuboidExponents N) (setWeight ({0} : Finset (ZMod N))) w

theorem isCuboidNull_def {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (w : ZMod M → ℤ) :
    IsCuboidNull N w =
      IsCuboidTypeNull N (classicCuboidExponents N) (setWeight ({0} : Finset (ZMod N))) w := rfl

@[simp, grind =]
theorem isCuboidNull_iff {M : ℕ} [NeZero M] {N : ℕ} [NeZero N] {w : ZMod M → ℤ} :
    IsCuboidNull N w ↔
      IsCuboidTypeNull N (classicCuboidExponents N) (setWeight ({0} : Finset (ZMod N))) w := Iff.rfl

/-- Alternating vertex-sum expansion of `cuboidEval` against the singleton template $\{0\}$. -/
theorem cuboidEval_singleton_zero_cuboidWeight {M : ℕ} [NeZero M] (N : ℕ) [NeZero N]
    (w : ZMod M → ℤ) (J : Finset ℕ) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight J c d) =
      ∑ S ∈ J.powerset, (-1 : ℤ) ^ S.card * inducedWeight N w (c + ∑ p ∈ S, d p) := by
  rw [cuboidEval_cuboidWeight]; refine Finset.sum_congr rfl fun S _ ↦ congrArg _ ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht; simp [ht]
  · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem

/-- `IsCuboidNull N w` holds iff `cuboidEval` against `{0}` vanishes on all canonical-step
classic cuboids with steps $N / p$. -/
theorem isCuboidNull_iff_forall_canonicalStep {M N : ℕ} [NeZero M] [NeZero N] (w : ZMod M → ℤ) :
    IsCuboidNull N w ↔
      ∀ c : ZMod N, cuboidEval N (setWeight ({0} : Finset (ZMod N))) w
        (cuboidWeight N.primeFactors c (fun p ↦ ((N / p : ℕ) : ZMod N))) = 0 := by
  rw [isCuboidNull_iff,
    isCuboidTypeNull_iff_forall_canonicalStep (isCuboidExponents_classicCuboidExponents N),
    activePrimes_classicCuboidExponents]
  exact forall_congr' fun c ↦ by
    rw [cuboidWeight_congr c (d₂ := fun p ↦ ((N / p : ℕ) : ZMod N)) fun p hp ↦ by
      simp [classicCuboidExponents_apply, hp]]

private lemma setMaskPoly_stdFiber {N p : ℕ} [NeZero N] (hp : p ∈ N.primeFactors) :
    setMaskPoly (stdFiber (M := N) p) = (Polynomial.cyclotomic p ℤ).comp (X ^ (N / p)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hq_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp_prime.pos
  have hlt : ∀ k < p, k * (N / p) < N := fun k hk ↦
    (Nat.mul_lt_mul_of_pos_right hk hq_pos).trans_eq (Nat.mul_div_cancel' hpN)
  rw [setMaskPoly_def, stdFiber_def, Finset.sum_image]
  · have : Fact p.Prime := ⟨hp_prime⟩
    rw [Polynomial.cyclotomic_prime ℤ p, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [val_natCast_of_lt (hlt k (Finset.mem_range.mp hk)), Polynomial.pow_comp,
      Polynomial.X_comp, ← pow_mul, mul_comm]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hval := congrArg ZMod.val heq
    rw [val_natCast_of_lt (hlt k₁ (Finset.mem_range.mp hk₁)),
      val_natCast_of_lt (hlt k₂ (Finset.mem_range.mp hk₂))] at hval
    exact Nat.eq_of_mul_eq_mul_right hq_pos hval

private noncomputable def topFiberIdeal (N : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({X ^ N - 1} ∪
    ((fun p ↦ (Polynomial.cyclotomic p ℤ).comp (X ^ (N / p))) '' (N.primeFactors : Set ℕ)))

private lemma X_pow_sub_one_mem_topFiberIdeal (N : ℕ) :
    (X ^ N - 1 : Polynomial ℤ) ∈ topFiberIdeal N :=
  Ideal.subset_span (Set.mem_union_left _ rfl)

private lemma fiberPoly_mem_topFiberIdeal {N p : ℕ} (hp : p ∈ N.primeFactors) :
    (Polynomial.cyclotomic p ℤ).comp (X ^ (N / p)) ∈ topFiberIdeal N :=
  Ideal.subset_span (Set.mem_union_right _ ⟨p, hp, rfl⟩)

private lemma mem_topFiberIdeal_of_dvd_sub {N : ℕ} {P Q : Polynomial ℤ}
    (hdvd : (X ^ N - 1 : Polynomial ℤ) ∣ P - Q) (hQ : Q ∈ topFiberIdeal N) :
    P ∈ topFiberIdeal N := by
  obtain ⟨R, hR⟩ := hdvd
  exact sub_add_cancel P Q ▸ (topFiberIdeal N).add_mem
    (hR ▸ (topFiberIdeal N).mul_mem_right R (X_pow_sub_one_mem_topFiberIdeal N)) hQ

private lemma maskPoly_translateWeight_mem_topFiberIdeal {N : ℕ} [NeZero N] (t : ZMod N)
    {u : ZMod N → ℤ} (hu : maskPoly u ∈ topFiberIdeal N) :
    maskPoly (translateWeight t u) ∈ topFiberIdeal N :=
  mem_topFiberIdeal_of_dvd_sub
    (by simpa using dvd_neg.mpr (X_pow_sub_one_dvd_X_pow_mul_maskPoly_sub_translateWeight t u))
    ((topFiberIdeal N).mul_mem_left _ hu)

private lemma maskPoly_finset_sum {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι)
    (f : ι → ZMod M → ℤ) : maskPoly (∑ i ∈ s, f i) = ∑ i ∈ s, maskPoly (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, maskPoly_add, ih, Finset.sum_insert ha]

private lemma classicCuboid_vertex_mem_grid {N D : ℕ} [NeZero N]
    (hstep : ∀ q ∈ N.primeFactors, D ∣ N / q) (c : ZMod N) {d : ℕ → ZMod N}
    (hgcd : ∀ q ∈ N.primeFactors, Nat.gcd (d q).val N = N / q) {S : Finset ℕ}
    (hS : S ⊆ N.primeFactors) : c + ∑ q ∈ S, d q ∈ grid c D := by
  refine mem_grid_iff.mpr ⟨∑ q ∈ S, (((d q).val / D : ℕ) : ZMod N), ?_⟩
  rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hdvd : D ∣ (d q).val := (hstep q (hS hq)).trans (hgcd q (hS hq) ▸ Nat.gcd_dvd_left _ _)
  rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, natCast_zmod_val]

private lemma isCuboidNull_restrict_grid {N D : ℕ} [NeZero N] (hDN : D ∣ N)
    (hstep : ∀ q ∈ N.primeFactors, D ∣ N / q) {u : ZMod N → ℤ} (hu : IsCuboidNull N u)
    (x : ZMod N) : IsCuboidNull N (fun y ↦ if y ∈ grid x D then u y else 0) := by
  rw [isCuboidNull_iff_forall_canonicalStep]; intro c
  set s : ℕ → ZMod N := fun q ↦ ((N / q : ℕ) : ZMod N)
  have hgcd : ∀ q ∈ N.primeFactors, Nat.gcd (s q).val N = N / q := fun q hq ↦ by
    have hlt : N / q < N := Nat.div_lt_self (NeZero.pos N) (Nat.prime_of_mem_primeFactors hq).one_lt
    simpa [s, val_natCast_of_lt hlt] using
      Nat.gcd_eq_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq))
  rw [cuboidEval_singleton_zero_cuboidWeight]
  by_cases hc : c ∈ grid x D
  · have hgrid_eq : grid c D = grid x D := grid_eq_of_mem hDN hc
    have hcongr : (∑ S ∈ N.primeFactors.powerset, (-1 : ℤ) ^ S.card *
          inducedWeight N (fun y ↦ if y ∈ grid x D then u y else 0) (c + ∑ p ∈ S, s p)) =
        cuboidEval N (setWeight ({0} : Finset (ZMod N))) u (cuboidWeight N.primeFactors c s) := by
      rw [cuboidEval_singleton_zero_cuboidWeight]
      refine Finset.sum_congr rfl fun S hS ↦ congrArg _ ?_
      have hv : c + ∑ p ∈ S, s p ∈ grid x D :=
        hgrid_eq ▸ classicCuboid_vertex_mem_grid hstep c hgcd (Finset.mem_powerset.mp hS)
      rw [inducedWeight_self, inducedWeight_self, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    rw [hcongr]; exact (isCuboidNull_iff_forall_canonicalStep u).mp hu c
  · refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hv : c + ∑ p ∈ S, s p ∉ grid x D := fun hmem ↦ hc (grid_eq_of_mem hDN hmem ▸
      (grid_eq_of_mem hDN (classicCuboid_vertex_mem_grid hstep c hgcd
        (Finset.mem_powerset.mp hS))).symm ▸ self_mem_grid c D)
    rw [inducedWeight_self, ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_zero]

private lemma sum_restrict_grid {M D : ℕ} [NeZero M] (hDM : D ∣ M) (w : ZMod M → ℤ) :
    (∑ r ∈ Finset.range D, fun y : ZMod M ↦ if y ∈ grid (r : ZMod M) D then w y else 0) = w := by
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hDM (NeZero.pos M)
  have hD_le : D ≤ M := Nat.le_of_dvd (NeZero.pos M) hDM
  ext y; rw [Finset.sum_apply, Finset.sum_eq_single (y.val % D)]
  · have hmem : y ∈ grid ((y.val % D : ℕ) : ZMod M) D := by
      rw [mem_grid_iff_mod_eq hDM, val_natCast_of_lt ((Nat.mod_lt _ hD_pos).trans_le hD_le),
        Nat.mod_eq_of_lt (Nat.mod_lt _ hD_pos)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
  · intro r hr hne
    have hnmem : y ∉ grid (r : ZMod M) D := by
      rw [mem_grid_iff_mod_eq hDM, val_natCast_of_lt ((Finset.mem_range.mp hr).trans_le hD_le),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      exact fun h ↦ hne h.symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnmem
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt _ hD_pos)) hmem

private lemma primeFactors_primeCofactor {N : ℕ} [NeZero N] (p : ℕ) :
    (primeCofactor N p).primeFactors = N.primeFactors.erase p := by
  ext q; simp only [Nat.mem_primeFactors, Finset.mem_erase, Ne]
  refine ⟨fun ⟨hq, hqdvd, _⟩ ↦ ⟨fun hqp ↦ not_dvd_primeCofactor (hqp ▸ hq) (hqp ▸ hqdvd),
      hq, hqdvd.trans (primeCofactor_dvd N p), NeZero.ne N⟩,
    fun ⟨hqp, hq, hqN, _⟩ ↦ ⟨hq, (dvd_pow_self q
      (Nat.Prime.factorization_pos_of_dvd hq (NeZero.ne N) hqN).ne').trans
      (pow_factorization_dvd_primeCofactor_of_ne N hqp hq), (primeCofactor_pos N p).ne'⟩⟩

private lemma X_pow_sub_one_dvd_X_pow_sub_of_zmod_eq {N a b : ℕ}
    (hab : (a : ZMod N) = (b : ZMod N)) :
    (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ a - X ^ b := by
  have hmod : a % N = b % N := by simpa [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
  have hdiv : ∀ m : ℕ, (X ^ N - 1 : Polynomial ℤ) ∣ (X : Polynomial ℤ) ^ m - X ^ (m % N) :=
    fun m ↦ by
      conv_rhs => arg 1; rw [← Nat.div_add_mod m N, pow_add, pow_mul]
      rw [show ((X : Polynomial ℤ) ^ N) ^ (m / N) * X ^ (m % N) - X ^ (m % N) =
        (((X : Polynomial ℤ) ^ N) ^ (m / N) - 1 ^ (m / N)) * X ^ (m % N) by rw [one_pow]; ring]
      exact dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 (m / N)) _
  have h1 := hdiv a; rw [hmod] at h1; simpa using dvd_sub h1 (hdiv b)

private noncomputable def topFiberLiftK₀ (N p : ℕ) : ℕ :=
  (((ZMod.unitOfCoprime (p ^ N.factorization p)
      (coprime_primeCofactor_pow_factorization N p).symm)⁻¹ :
      (ZMod (primeCofactor N p))ˣ) : ZMod (primeCofactor N p)).val

private noncomputable def topFiberLiftExp (N p : ℕ) : ℕ :=
  p ^ N.factorization p * topFiberLiftK₀ N p

private lemma topFiberLiftExp_cast (N p : ℕ) [NeZero (primeCofactor N p)] :
    (topFiberLiftExp N p : ZMod (primeCofactor N p)) = 1 := by
  dsimp [topFiberLiftExp, topFiberLiftK₀]
  rw [Nat.cast_mul, natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime (p ^ N.factorization p)
      (coprime_primeCofactor_pow_factorization N p).symm]
  exact Units.mul_inv _

private lemma coprime_topFiberLiftK₀ {N p q : ℕ} [NeZero (primeCofactor N p)]
    (hqN' : q ∈ (primeCofactor N p).primeFactors) :
    q.Coprime (topFiberLiftK₀ N p) :=
  (Nat.prime_of_mem_primeFactors hqN').coprime_iff_not_dvd.mpr fun hqk ↦ by
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hqN'⟩
    have hc := congrArg (ZMod.castHom (Nat.dvd_of_mem_primeFactors hqN') (ZMod q))
      (topFiberLiftExp_cast N p)
    have hk0_zero : (topFiberLiftK₀ N p : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (topFiberLiftK₀ N p) q).mpr hqk
    simp only [topFiberLiftExp, Nat.cast_mul, map_mul, map_natCast, hk0_zero, mul_zero,
      map_one] at hc
    exact one_ne_zero hc.symm

private lemma comp_X_pow_topFiberLiftExp_mem_topFiberIdeal {N p : ℕ} [NeZero N]
    [NeZero (primeCofactor N p)] {P : Polynomial ℤ}
    (hP : P ∈ topFiberIdeal (primeCofactor N p)) :
    P.comp (X ^ topFiberLiftExp N p) ∈ topFiberIdeal N := by
  set N' := primeCofactor N p
  set k₀ := topFiberLiftK₀ N p
  set e := topFiberLiftExp N p
  have hN_eq : p ^ N.factorization p * N' = N := pow_factorization_mul_primeCofactor N p
  have hN'_pf : N'.primeFactors = N.primeFactors.erase p := primeFactors_primeCofactor p
  refine Submodule.span_induction ?_ (by rw [zero_comp]; exact (topFiberIdeal N).zero_mem)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_comp]; exact (topFiberIdeal N).add_mem h₁ h₂)
    (fun _ _ _ hQ ↦ by rw [smul_eq_mul, mul_comp]; exact (topFiberIdeal N).mul_mem_left _ hQ) hP
  rintro Q (rfl | ⟨q, hq_set, rfl⟩)
  · rw [sub_comp, pow_comp, X_comp, one_comp, ← pow_mul,
      show e * N' = N * k₀ by
        calc p ^ N.factorization p * k₀ * N' = (p ^ N.factorization p * N') * k₀ := by ring
          _ = N * k₀ := by rw [hN_eq],
      pow_mul]
    obtain ⟨R, hR⟩ : (X ^ N - 1 : Polynomial ℤ) ∣ (X ^ N) ^ k₀ - 1 := by
      simpa using sub_dvd_pow_sub_pow ((X : Polynomial ℤ) ^ N) 1 k₀
    exact hR ▸ (topFiberIdeal N).mul_mem_right R (X_pow_sub_one_mem_topFiberIdeal N)
  · have hqN' : q ∈ N'.primeFactors := hq_set
    have hqN : q ∈ N.primeFactors := Finset.erase_subset p N.primeFactors (hN'_pf ▸ hqN')
    have hexp_eq : e * (N' / q) = N / q * k₀ := by
      calc p ^ N.factorization p * k₀ * (N' / q) =
          p ^ N.factorization p * (N' / q) * k₀ := by ring
        _ = N / q * k₀ := by
          rw [← Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hqN'), hN_eq]
    rw [show ((Polynomial.cyclotomic q ℤ).comp (X ^ (N' / q))).comp (X ^ e) =
        ((Polynomial.cyclotomic q ℤ).comp (X ^ k₀)).comp (X ^ (N / q)) by
      rw [Polynomial.comp_assoc, Polynomial.comp_assoc, pow_comp, X_comp, pow_comp, X_comp,
        ← pow_mul, ← pow_mul, hexp_eq]]
    obtain ⟨R, hR⟩ :=
      PaperLib.Polynomial.cyclotomic_dvd_comp_X_pow_of_coprime (coprime_topFiberLiftK₀ hqN') ℤ
    rw [hR, mul_comp]
    exact (topFiberIdeal N).mul_mem_right _ (fiberPoly_mem_topFiberIdeal hqN)

private noncomputable def topFiberEmbed (N p : ℕ) [NeZero (primeCofactor N p)] :
    ZMod (primeCofactor N p) →+ ZMod N where
  toFun y := ((topFiberLiftExp N p * y.val : ℕ) : ZMod N)
  map_zero' := by simp
  map_add' y₁ y₂ := by
    have hN_eq := pow_factorization_mul_primeCofactor N p
    have hdiv := (Nat.div_add_mod (y₁.val + y₂.val) (primeCofactor N p)).symm
    rw [← val_add y₁ y₂] at hdiv
    rw [← Nat.cast_add, ← mul_add, hdiv,
      show topFiberLiftExp N p * (primeCofactor N p * ((y₁.val + y₂.val) / primeCofactor N p) +
          (y₁ + y₂).val) =
        (p ^ N.factorization p * primeCofactor N p) *
          (topFiberLiftK₀ N p * ((y₁.val + y₂.val) / primeCofactor N p)) +
          topFiberLiftExp N p * (y₁ + y₂).val by dsimp [topFiberLiftExp]; ring,
      hN_eq]
    simp

private lemma topFiberEmbed_castHom {N p : ℕ} [NeZero (primeCofactor N p)]
    (y : ZMod (primeCofactor N p)) :
    ZMod.castHom (primeCofactor_dvd N p) (ZMod (primeCofactor N p)) (topFiberEmbed N p y) = y := by
  change ZMod.castHom (primeCofactor_dvd N p) (ZMod (primeCofactor N p))
    ((topFiberLiftExp N p * y.val : ℕ) : ZMod N) = y
  rw [map_natCast, Nat.cast_mul, topFiberLiftExp_cast, one_mul, natCast_zmod_val]

private noncomputable def topFiberGridMap (N p : ℕ) [NeZero (primeCofactor N p)]
    (jy : ℕ × ZMod (primeCofactor N p)) : ZMod N :=
  ((jy.1 * (N / p) : ℕ) : ZMod N) + topFiberEmbed N p jy.2

private lemma div_prime_eq_pow_pred_mul_primeCofactor {N p : ℕ} [NeZero N]
    (hp : p ∈ N.primeFactors) :
    N / p = p ^ (N.factorization p - 1) * primeCofactor N p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hα_pos : 1 ≤ N.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (NeZero.ne N) hpN
  refine Nat.eq_of_mul_eq_mul_right hp_prime.pos ?_
  calc (N / p) * p = N := Nat.div_mul_cancel hpN
    _ = p ^ N.factorization p * primeCofactor N p := (pow_factorization_mul_primeCofactor N p).symm
    _ = (p ^ (N.factorization p - 1) * p) * primeCofactor N p := by
        rw [← pow_succ, Nat.sub_add_cancel hα_pos]
    _ = (p ^ (N.factorization p - 1) * primeCofactor N p) * p := by ring

private lemma topFiberGridMap_injOn {N p : ℕ} [NeZero N] [NeZero (primeCofactor N p)]
    (hp : p ∈ N.primeFactors) :
    Set.InjOn (topFiberGridMap N p)
      ((Finset.range p ×ˢ (Finset.univ : Finset (ZMod (primeCofactor N p))) :
        Finset (ℕ × ZMod (primeCofactor N p))) : Set (ℕ × ZMod (primeCofactor N p))) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hNp_eq := div_prime_eq_pow_pred_mul_primeCofactor hp
  rintro ⟨j₁, y₁⟩ hj₁ ⟨j₂, y₂⟩ hj₂ heq
  have hj₁_lt : j₁ < p := Finset.mem_range.mp (Finset.mem_product.mp hj₁).1
  have hj₂_lt : j₂ < p := Finset.mem_range.mp (Finset.mem_product.mp hj₂).1
  have hcast_eq := congrArg (ZMod.castHom (primeCofactor_dvd N p) (ZMod (primeCofactor N p))) heq
  have hNp_mod : ∀ j : ℕ, ZMod.castHom (primeCofactor_dvd N p) (ZMod (primeCofactor N p))
      ((j * (N / p) : ℕ) : ZMod N) = 0 := fun j ↦ by
    rw [hNp_eq, map_natCast,
      show j * (p ^ (N.factorization p - 1) * primeCofactor N p) =
        primeCofactor N p * (j * p ^ (N.factorization p - 1)) by ring,
      Nat.cast_mul, natCast_self, zero_mul]
  simp only [topFiberGridMap, map_add, hNp_mod, zero_add, topFiberEmbed_castHom] at hcast_eq
  subst hcast_eq
  have hj_eq := add_right_cancel heq
  have hq_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp_prime.pos
  have hval := congrArg ZMod.val hj_eq
  rw [val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right hj₁_lt hq_pos).trans_eq
      (Nat.mul_div_cancel' hpN)),
    val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right hj₂_lt hq_pos).trans_eq
      (Nat.mul_div_cancel' hpN))] at hval
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq_pos hval) rfl

private lemma topFiberGridMap_image {N p : ℕ} [NeZero N] [NeZero (primeCofactor N p)]
    (hp : p ∈ N.primeFactors) :
    (Finset.range p ×ˢ (Finset.univ : Finset (ZMod (primeCofactor N p)))).image
        (topFiberGridMap N p) =
      grid (0 : ZMod N) (p ^ (N.factorization p - 1)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hα_pos : 1 ≤ N.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (NeZero.ne N) (Nat.dvd_of_mem_primeFactors hp)
  set D := p ^ (N.factorization p - 1)
  have hDN : D ∣ N := (pow_dvd_pow p (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd N p)
  have hNp_eq : N / p = D * primeCofactor N p := div_prime_eq_pow_pred_mul_primeCofactor hp
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr ?_) ?_
  · rintro ⟨j, y⟩ _
    refine mem_grid_iff.mpr
      ⟨((j * primeCofactor N p + p * topFiberLiftK₀ N p * y.val : ℕ) : ZMod N), ?_⟩
    dsimp [topFiberGridMap, topFiberEmbed]
    rw [zero_add, hNp_eq, show topFiberLiftExp N p = D * (p * topFiberLiftK₀ N p) by
        dsimp [topFiberLiftExp, D]; rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hα_pos],
      ← Nat.cast_add, ← Nat.cast_mul]
    exact congrArg Nat.cast (by ring)
  · have hND : N / D = p * primeCofactor N p := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp_prime.pos (N.factorization p - 1)) ?_
      calc D * (N / D) = N := Nat.mul_div_cancel' hDN
        _ = p ^ N.factorization p * primeCofactor N p :=
            (pow_factorization_mul_primeCofactor N p).symm
        _ = (D * p) * primeCofactor N p := by
            dsimp [D]; rw [← pow_succ, Nat.sub_add_cancel hα_pos]
        _ = D * (p * primeCofactor N p) := by ring
    rw [Finset.card_image_of_injOn (topFiberGridMap_injOn hp), Finset.card_product,
      Finset.card_range, Finset.card_univ, ZMod.card, card_grid 0 hDN, hND]

private lemma gcd_mul_div_mod {N q c : ℕ} (hqN : q ∣ N) (hcop : c.Coprime q) :
    Nat.gcd ((c * (N / q)) % N) N = N / q := by
  set Q := N / q
  have hN_Q : N = q * Q := (Nat.mul_div_cancel' hqN).symm
  change Nat.gcd ((c * Q) % N) N = Q
  rw [hN_Q, ← Nat.gcd_rec, Nat.gcd_comm, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

private lemma isCuboidNull_slice_diff {N p : ℕ} [NeZero N] [NeZero (primeCofactor N p)]
    (hp : p ∈ N.primeFactors) {v : ZMod N → ℤ} (hv : IsCuboidNull N v) :
    ∀ j ∈ Finset.range p,
      IsCuboidNull (primeCofactor N p)
        (fun y ↦ v (topFiberGridMap N p (0, y)) - v (topFiberGridMap N p (j, y))) := by
  set N' := primeCofactor N p
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hN_eq : p ^ N.factorization p * N' = N := pow_factorization_mul_primeCofactor N p
  have hN'_pf : N'.primeFactors = N.primeFactors.erase p := primeFactors_primeCofactor p
  have hp_not_N' : p ∉ N'.primeFactors := hN'_pf ▸ Finset.notMem_erase p _
  intro j hj
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [show (fun y ↦ v (topFiberGridMap N p (0, y)) - v (topFiberGridMap N p (0, y))) = 0 by
        ext y; simp, isCuboidNull_iff]
    exact isCuboidTypeNull_zero N' _ _
  rw [isCuboidNull_iff_forall_canonicalStep]; intro c'
  let s' : ℕ → ZMod N' := fun q ↦ ((N' / q : ℕ) : ZMod N')
  let d : ℕ → ZMod N := fun q ↦
    if q = p then ((j * (N / p) : ℕ) : ZMod N) else topFiberEmbed N p (s' q)
  have hd_cuboid : IsCuboidOfType (classicCuboidExponents N)
      (cuboidWeight N.primeFactors (topFiberEmbed N p c') d) := by
    rw [isCuboidOfType_iff, activePrimes_classicCuboidExponents]
    refine ⟨topFiberEmbed N p c', d, fun q hq ↦ ?_, rfl⟩
    simp only [classicCuboidExponents_apply, hq, ↓reduceIte, pow_one]
    by_cases hqp : q = p
    · subst q; simp only [d, ↓reduceIte, val_natCast]
      have hj_ndvd : ¬ p ∣ j := fun hpj ↦ not_le.mpr (Finset.mem_range.mp hj)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpj)
      exact gcd_mul_div_mod hpN (hp_prime.coprime_iff_not_dvd.mpr hj_ndvd).symm
    · have hqN' : q ∈ N'.primeFactors := hN'_pf ▸ Finset.mem_erase.mpr ⟨hqp, hq⟩
      have hlt' : N' / q < N' :=
        Nat.div_lt_self (primeCofactor_pos N p) (Nat.prime_of_mem_primeFactors hqN').one_lt
      have hd_val : (d q).val = (topFiberLiftK₀ N p * (N / q)) % N := by
        simp only [d, hqp, ↓reduceIte]
        change ((topFiberLiftExp N p * (s' q).val : ℕ) : ZMod N).val = _
        rw [val_natCast_of_lt hlt', val_natCast]; congr 1
        calc topFiberLiftExp N p * (N' / q)
            = topFiberLiftK₀ N p * (p ^ N.factorization p * (N' / q)) := by
              dsimp [topFiberLiftExp]; ring
          _ = topFiberLiftK₀ N p * (N / q) := by
              rw [← Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hqN'), hN_eq]
      rw [hd_val]
      exact gcd_mul_div_mod (Nat.dvd_of_mem_primeFactors hq) (coprime_topFiberLiftK₀ hqN').symm
  have hface : ∀ b : ZMod N, cuboidEval N (setWeight ({0} : Finset (ZMod N))) v
      (cuboidWeight N'.primeFactors (b + topFiberEmbed N p c') d) =
    cuboidEval N' (setWeight ({0} : Finset (ZMod N')))
      (fun y ↦ v (b + topFiberEmbed N p y)) (cuboidWeight N'.primeFactors c' s') := fun b ↦ by
    rw [cuboidEval_singleton_zero_cuboidWeight, cuboidEval_singleton_zero_cuboidWeight]
    refine Finset.sum_congr rfl fun S hS ↦ congrArg _ ?_
    have hsum_d : ∑ q ∈ S, d q = topFiberEmbed N p (∑ q ∈ S, s' q) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      simp [d, show q ≠ p from fun h ↦ hp_not_N' (h ▸ Finset.mem_powerset.mp hS hq)]
    rw [inducedWeight_self, inducedWeight_self, hsum_d, add_assoc, ← map_add]
  have hzero := hv _ hd_cuboid
  rw [show N.primeFactors = insert p N'.primeFactors by rw [hN'_pf, Finset.insert_erase hp],
    cuboidWeight_insert_eq_sub_add hp_not_N', cuboidEval_sub_right,
    show topFiberEmbed N p c' + d p = ((j * (N / p) : ℕ) : ZMod N) + topFiberEmbed N p c' by
      simp [d, add_comm],
    hface, show topFiberEmbed N p c' = ((0 * (N / p) : ℕ) : ZMod N) + topFiberEmbed N p c' by
      simp,
    hface, ← cuboidEval_sub_weight] at hzero
  simpa [topFiberGridMap] using hzero

private lemma X_pow_sub_one_dvd_maskPoly_sub_topFiberSum {N p : ℕ} [NeZero N]
    [NeZero (primeCofactor N p)] (hp : p ∈ N.primeFactors) {v : ZMod N → ℤ}
    (hv_supp : ∀ x ∉ grid (0 : ZMod N) (p ^ (N.factorization p - 1)), v x = 0) :
    (X ^ N - 1 : Polynomial ℤ) ∣
      maskPoly v - ∑ j ∈ Finset.range p,
        X ^ (j * (N / p)) * (maskPoly (fun y ↦ v (topFiberGridMap N p (j, y)))).comp
          (X ^ topFiberLiftExp N p) := by
  let P := Finset.range p ×ˢ (Finset.univ : Finset (ZMod (primeCofactor N p)))
  have hv_poly : maskPoly v =
      ∑ jy ∈ P, C (v (topFiberGridMap N p jy)) * X ^ (topFiberGridMap N p jy).val := by
    rw [maskPoly_def]; simp_rw [← C_mul_X_pow_eq_monomial]
    rw [(Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
        rw [hv_supp x hx]; simp).symm,
      ← topFiberGridMap_image hp, Finset.sum_image (topFiberGridMap_injOn hp)]
  rw [hv_poly, Finset.sum_product]
  have hrhs : ∀ j ∈ Finset.range p,
      (X : Polynomial ℤ) ^ (j * (N / p)) *
          (maskPoly (fun y ↦ v (topFiberGridMap N p (j, y)))).comp (X ^ topFiberLiftExp N p) =
        ∑ y : ZMod (primeCofactor N p),
          C (v (topFiberGridMap N p (j, y))) *
            X ^ (j * (N / p) + topFiberLiftExp N p * y.val) := fun j _ ↦ by
    rw [maskPoly_def, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, pow_add]
    ring
  rw [Finset.sum_congr rfl hrhs, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun y _ ↦ ?_
  rw [show C (v (topFiberGridMap N p (j, y))) * X ^ (topFiberGridMap N p (j, y)).val -
      C (v (topFiberGridMap N p (j, y))) * X ^ (j * (N / p) + topFiberLiftExp N p * y.val) =
    C (v (topFiberGridMap N p (j, y))) *
      (X ^ (topFiberGridMap N p (j, y)).val -
        X ^ (j * (N / p) + topFiberLiftExp N p * y.val)) by ring]
  exact dvd_mul_of_dvd_right
    (X_pow_sub_one_dvd_X_pow_sub_of_zmod_eq (by simp [topFiberGridMap, topFiberEmbed])) _

private lemma maskPoly_mem_topFiberIdeal_of_isCuboidNull_aux :
    ∀ (k N : ℕ) [NeZero N], N.primeFactors.card = k →
      ∀ u : ZMod N → ℤ, IsCuboidNull N u → maskPoly u ∈ topFiberIdeal N
  | 0, N, _, hk, u, hu => by
    have hN1 : N = 1 := by_contra fun hne ↦ by
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.card_eq_zero.mp hk ▸ Finset.notMem_empty p <|
        Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne N⟩
    subst hN1
    have hu0 : u = 0 := by
      ext z; rw [Subsingleton.elim z 0]
      have hnull := (isCuboidNull_iff_forall_canonicalStep u).mp hu 0
      rw [Nat.primeFactors_one, cuboidEval_singleton_zero_cuboidWeight, Finset.powerset_empty,
        Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero,
        inducedWeight_self] at hnull
      exact hnull
    rw [hu0, maskPoly_zero]; exact (topFiberIdeal 1).zero_mem
  | k + 1, N, _, hk, u, hu => by
    obtain ⟨p, hp⟩ : N.primeFactors.Nonempty := Finset.card_pos.mp (by lia)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set N' := primeCofactor N p
    have : NeZero N' := ⟨(primeCofactor_pos N p).ne'⟩
    have hN_eq : p ^ N.factorization p * N' = N := pow_factorization_mul_primeCofactor N p
    have hk' : N'.primeFactors.card = k := by
      rw [primeFactors_primeCofactor p, Finset.card_erase_of_mem hp, hk, Nat.add_sub_cancel]
    set D := p ^ (N.factorization p - 1)
    have hDN : D ∣ N := (pow_dvd_pow p (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd N p)
    have hstep_D : ∀ q ∈ N.primeFactors, D ∣ N / q := fun q hq ↦ by
      rcases eq_or_ne q p with hqp | hqp
      · rw [hqp]; exact ⟨N', div_prime_eq_pow_pred_mul_primeCofactor hp⟩
      · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_N' : q ∣ N' := (dvd_pow_self q
          (Nat.Prime.factorization_pos_of_dvd hq_prime (NeZero.ne N)
            (Nat.dvd_of_mem_primeFactors hq)).ne').trans
          (pow_factorization_dvd_primeCofactor_of_ne N hqp hq_prime)
        exact (pow_dvd_pow p (Nat.sub_le _ 1)).trans
          ⟨N' / q, by rw [← Nat.mul_div_assoc _ hq_N', hN_eq]⟩
    have hsupp_case : ∀ v : ZMod N → ℤ, (∀ x ∉ grid (0 : ZMod N) D, v x = 0) →
        IsCuboidNull N v → maskPoly v ∈ topFiberIdeal N := fun v hv_supp hv_null ↦ by
      let vj : ℕ → ZMod N' → ℤ := fun j y ↦ v (topFiberGridMap N p (j, y))
      refine mem_topFiberIdeal_of_dvd_sub (X_pow_sub_one_dvd_maskPoly_sub_topFiberSum hp hv_supp) ?_
      have hdecomp : (∑ j ∈ Finset.range p, (X : Polynomial ℤ) ^ (j * (N / p)) *
            (maskPoly (vj j)).comp (X ^ topFiberLiftExp N p)) =
          (maskPoly (vj 0)).comp (X ^ topFiberLiftExp N p) *
              (Polynomial.cyclotomic p ℤ).comp (X ^ (N / p)) -
            ∑ j ∈ Finset.range p, X ^ (j * (N / p)) *
              (maskPoly (vj 0 - vj j)).comp (X ^ topFiberLiftExp N p) := by
        have : Fact p.Prime := ⟨hp_prime⟩
        rw [Polynomial.cyclotomic_prime ℤ p, Polynomial.sum_comp, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_comp, X_comp, ← pow_mul, mul_comm (N / p) j, maskPoly_sub, sub_comp]; ring
      rw [hdecomp]
      exact (topFiberIdeal N).sub_mem
        ((topFiberIdeal N).mul_mem_left _ (fiberPoly_mem_topFiberIdeal hp))
        (Submodule.sum_mem (topFiberIdeal N) fun j hj ↦ (topFiberIdeal N).mul_mem_left _
          (comp_X_pow_topFiberLiftExp_mem_topFiberIdeal
            (maskPoly_mem_topFiberIdeal_of_isCuboidNull_aux k N' hk' _
              (isCuboidNull_slice_diff hp hv_null j hj))))
    rw [← sum_restrict_grid hDN u, maskPoly_finset_sum]
    refine Submodule.sum_mem (topFiberIdeal N) fun r _ ↦ ?_
    set ur : ZMod N → ℤ := fun y ↦ if y ∈ grid (r : ZMod N) D then u y else 0
    set vr : ZMod N → ℤ := translateWeight (-(r : ZMod N)) ur
    rw [show ur = translateWeight (r : ZMod N) vr by
      dsimp [vr]; rw [← translateWeight_add, add_neg_cancel, translateWeight_zero]]
    refine maskPoly_translateWeight_mem_topFiberIdeal (r : ZMod N) (hsupp_case vr ?_ ?_)
    · intro x hx; dsimp only [vr, ur]; simp only [translateWeight_apply]
      refine ite_eq_right_iff.mpr fun hmem ↦ (hx ?_).elim
      rcases mem_grid_iff.mp hmem with ⟨y, hy⟩
      exact mem_grid_iff.mpr ⟨y, by
        rw [show x = x - -(r : ZMod N) - (r : ZMod N) by ring, hy]; ring⟩
    · exact (isCuboidNull_restrict_grid hDN hstep_D hu (r : ZMod N)).translateWeight dvd_rfl _

private lemma maskPoly_mem_topFiberIdeal_iff_mem_span_stdFiber {N : ℕ} [NeZero N]
    (u : ZMod N → ℤ) :
    maskPoly u ∈ topFiberIdeal N ↔
      u ∈ Submodule.span ℤ
        {f : ZMod N → ℤ |
          ∃ p ∈ N.primeFactors, ∃ x : ZMod N, f = setWeight (x +ᵥ stdFiber p)} := by
  set S : Set (ZMod N → ℤ) :=
    {f : ZMod N → ℤ | ∃ p ∈ N.primeFactors, ∃ x : ZMod N, f = setWeight (x +ᵥ stdFiber p)}
  refine ⟨fun hmem ↦ ?_, fun hspan ↦ ?_⟩
  · let modW : Polynomial ℤ → ZMod N → ℤ :=
      fun P ↦ P.sum fun k a ↦ a • setWeight {(k : ZMod N)}
    have hmod_zero : modW 0 = 0 := by simp [modW]
    have hmod_add : ∀ P Q : Polynomial ℤ, modW (P + Q) = modW P + modW Q := fun P Q ↦
      Polynomial.sum_add_index P Q _ (fun _ ↦ zero_smul _ _) fun _ _ _ ↦ add_smul _ _ _
    have hmod_sum : ∀ (s : Finset (ZMod N)) (g : ZMod N → Polynomial ℤ),
        modW (∑ x ∈ s, g x) = ∑ x ∈ s, modW (g x) := fun s g ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp [hmod_zero]
      | insert x s hx ih => rw [Finset.sum_insert hx, hmod_add, ih, Finset.sum_insert hx]
    have hmod_monomial : ∀ (k : ℕ) (a : ℤ),
        modW (monomial k a) = a • setWeight {(k : ZMod N)} :=
      fun k a ↦ by simp [modW, Polynomial.sum_monomial_index]
    have hmod_mask : modW (maskPoly u) = u := by
      rw [maskPoly_def, hmod_sum]; ext z; simp [hmod_monomial, Finset.sum_apply, setWeight_apply]
    have hmod_XN : ∀ R : Polynomial ℤ, modW (R * (X ^ N - 1)) = 0 := fun R ↦ by
      refine Polynomial.induction_on' R (fun P Q hP hQ ↦ ?_) fun k a ↦ ?_
      · rw [add_mul, hmod_add, hP, hQ, add_zero]
      · rw [show monomial k a * (X ^ N - 1) = monomial (k + N) a + monomial k (-a) by
          rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
            map_neg, pow_add]; ring,
          hmod_add, hmod_monomial, hmod_monomial, Nat.cast_add, natCast_self, add_zero,
          neg_smul, add_neg_cancel]
    have hmod_set : ∀ (A : Finset (ZMod N)) (k : ℕ) (a : ℤ),
        modW (monomial k a * setMaskPoly A) = a • setWeight ((k : ZMod N) +ᵥ A) := fun A k a ↦ by
      have hmulA : monomial k a * setMaskPoly A = ∑ x ∈ A, monomial (k + x.val) a := by
        rw [setMaskPoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_add]; ring
      rw [hmulA, hmod_sum]; ext z
      simp only [Finset.sum_apply, hmod_monomial, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
        natCast_zmod_val, ← Finset.mul_sum, setWeight_apply, Finset.mem_singleton]
      congr 1
      have heq : ∀ x : ZMod N, (z = (k : ZMod N) + x) ↔ (z - (k : ZMod N) = x) := fun x ↦
        ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h, add_sub_cancel]⟩
      simp_rw [heq, Finset.sum_ite_eq, Finset.mem_vadd_finset]
      have hmem : (z - (k : ZMod N) ∈ A) ↔ ∃ x ∈ A, (k : ZMod N) + x = z :=
        ⟨fun h ↦ ⟨z - (k : ZMod N), h, add_sub_cancel _ _⟩,
          fun ⟨x, hx, hkx⟩ ↦ by rw [← hkx, add_sub_cancel_left]; exact hx⟩
      simp [hmem]
    have hspan_mem : ∀ P ∈ topFiberIdeal N, ∀ R : Polynomial ℤ,
        modW (R * P) ∈ Submodule.span ℤ S := fun P hP ↦ by
      refine Submodule.span_induction ?_
        (fun R ↦ by rw [mul_zero, hmod_zero]; exact (Submodule.span ℤ S).zero_mem)
        (fun _ _ _ _ h₁ h₂ R ↦ by
          rw [mul_add, hmod_add]; exact (Submodule.span ℤ S).add_mem (h₁ R) (h₂ R))
        (fun R' _ _ hQ R ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hQ (R * R')) hP
      rintro Q (rfl | ⟨p, hp_set, rfl⟩) R
      · rw [hmod_XN]; exact (Submodule.span ℤ S).zero_mem
      · have hp : p ∈ N.primeFactors := hp_set
        dsimp only; rw [← setMaskPoly_stdFiber hp]
        refine Polynomial.induction_on' R
          (fun _ _ h₁ h₂ ↦ by rw [add_mul, hmod_add]; exact (Submodule.span ℤ S).add_mem h₁ h₂)
          fun k a ↦ ?_
        rw [hmod_set]
        exact (Submodule.span ℤ S).smul_mem a (Submodule.subset_span ⟨p, hp, (k : ZMod N), rfl⟩)
    simpa [one_mul, hmod_mask] using hspan_mem (maskPoly u) hmem 1
  · refine Submodule.span_induction ?_
      (by rw [maskPoly_zero]; exact (topFiberIdeal N).zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [maskPoly_add]; exact (topFiberIdeal N).add_mem h₁ h₂)
      (fun _ _ _ hf ↦ by
        rw [maskPoly_smul, Algebra.smul_def]; exact (topFiberIdeal N).mul_mem_left _ hf)
      hspan
    rintro f ⟨p, hp, x, rfl⟩
    rw [setWeight_vadd]; refine maskPoly_translateWeight_mem_topFiberIdeal x ?_
    rw [← setMaskPoly_eq_maskPoly, setMaskPoly_stdFiber hp]
    exact fiberPoly_mem_topFiberIdeal hp

/-- **Cyclotomic Cuboid Test and $N$-Fiber Decomposition**: for $N \mid M$ ($M, N \ne 0$) and
$w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$, $\Phi_N(X) \mid W(X)$, $N$-nullity, and membership of
`maskPoly (inducedWeight N w)` in the $N$-fiber polynomial ideal are equivalent. -/
theorem cyclotomic_dvd_maskPoly_tfae {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w : ZMod M → ℤ) :
    [Polynomial.cyclotomic N ℤ ∣ maskPoly w,
      IsCuboidNull N w,
      maskPoly (inducedWeight N w) ∈ Ideal.span ({X ^ N - 1} ∪
        ((fun p ↦ (Polynomial.cyclotomic p ℤ).comp (X ^ (N / p))) ''
          (N.primeFactors : Set ℕ)))].TFAE := by
  tfae_have 1 → 2 := fun hw ↦ by
    rw [isCuboidNull_iff]
    refine isCuboidTypeNull_of_forall_divisor_cyclotomic_dvd hN _ w fun m hm ↦ ?_
    rcases eq_or_ne m N with rfl | hmN
    · exact Or.inl hw
    · right; right
      have hm_dvd : m ∣ N := Nat.dvd_of_mem_divisors hm
      set p := (N / m).minFac
      have hp_prime : p.Prime :=
        Nat.minFac_prime fun h1 ↦ hmN (by simpa [h1] using Nat.mul_div_cancel' hm_dvd)
      have hpm_N : p * m ∣ N := by
        rw [mul_comm, ← Nat.mul_div_cancel' hm_dvd]; exact mul_dvd_mul_left m (Nat.minFac_dvd _)
      have hpN : p ∣ N := (dvd_mul_right p m).trans hpm_N
      have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpN, NeZero.ne N⟩
      refine ⟨p, by rwa [activePrimes_classicCuboidExponents], ?_⟩
      simp only [classicCuboidExponents_apply, hp_mem, ↓reduceIte, pow_one]
      exact cyclotomic_dvd_one_sub_X_pow_of_dvd
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp_prime.pos)
        (Nat.dvd_div_of_mul_dvd hpm_N)
  tfae_have 2 → 3 := fun hnull ↦ by
    have hnull_ind : IsCuboidNull N (inducedWeight N w) := by
      rwa [isCuboidNull_iff, isCuboidTypeNull_inducedWeight_iff, ← isCuboidNull_iff]
    exact maskPoly_mem_topFiberIdeal_of_isCuboidNull_aux N.primeFactors.card N rfl _ hnull_ind
  tfae_have 3 → 1 := fun hideal ↦ by
    refine (cyclotomic_dvd_maskPoly_inducedWeight_iff hN dvd_rfl w).mp ?_
    refine Submodule.span_induction ?_ (dvd_zero _) (fun _ _ _ _ ↦ dvd_add)
      (fun R _ _ hQ ↦ by rw [smul_eq_mul]; exact dvd_mul_of_dvd_right hQ R) hideal
    rintro Q (rfl | ⟨p, hp_set, rfl⟩)
    · rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos N) ℤ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne N⟩)
    · have hp : p ∈ N.primeFactors := hp_set
      have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
      have hNp_ne : (N / p) ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) (Nat.prime_of_mem_primeFactors hp).pos).ne'
      simpa [Nat.div_mul_cancel hpN] using
        PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (d := p) hNp_ne ℤ
  tfae_finish

/-- Equivalence between $\Phi_N(X) \mid W(X)$ and $N$-nullity for weighted multisets. -/
theorem cyclotomic_dvd_maskPoly_iff_isCuboidNull {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w : ZMod M → ℤ) : Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔ IsCuboidNull N w :=
  (cyclotomic_dvd_maskPoly_tfae hN w).out 1 2

/-- Equivalence between $\Phi_N(X) \mid A(X)$ and $N$-nullity for finite subsets. -/
theorem cyclotomic_dvd_setMaskPoly_iff_isCuboidNull {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (A : Finset (ZMod M)) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly A ↔ IsCuboidNull N (setWeight A) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_dvd_maskPoly_iff_isCuboidNull hN]

/-- Equivalence between $\Phi_N(X) \mid W(X)$ and membership of `inducedWeight N w` in the
$\mathbb{Z}$-linear span of $N$-fiber indicator weights `setWeight (x +ᵥ stdFiber p)`. -/
theorem cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔
      inducedWeight N w ∈ Submodule.span ℤ
        {f : ZMod N → ℤ |
          ∃ p ∈ N.primeFactors, ∃ x : ZMod N, f = setWeight (x +ᵥ stdFiber p)} :=
  ((cyclotomic_dvd_maskPoly_tfae hN w).out 1 3).trans
    (maskPoly_mem_topFiberIdeal_iff_mem_span_stdFiber (inducedWeight N w))

private lemma topGridStep_dvd_div_of_mem_primeFactors {N q : ℕ} (hq : q ∈ N.primeFactors) :
    topGridStep N ∣ N / q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  set P := ∏ r ∈ N.primeFactors, r
  have hP_dvd : P ∣ N := prod_dvd_of_pairwise_coprime
    (fun p hp r hr hpr ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hr)).mpr hpr)
    fun p hp ↦ Nat.dvd_of_mem_primeFactors hp
  have hN_eq : topGridStep N * P = N := Nat.div_mul_cancel hP_dvd
  have hP_eq : q * ∏ r ∈ N.primeFactors.erase q, r = P :=
    Finset.mul_prod_erase N.primeFactors id hq
  refine ⟨∏ r ∈ N.primeFactors.erase q, r, Nat.eq_of_mul_eq_mul_left hq_prime.pos ?_⟩
  calc q * (N / q) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
    _ = topGridStep N * P := hN_eq.symm
    _ = topGridStep N * (q * ∏ r ∈ N.primeFactors.erase q, r) := by rw [← hP_eq]
    _ = q * (topGridStep N * ∏ r ∈ N.primeFactors.erase q, r) := by ring

private lemma inducedWeight_restrict_grid {M N D : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (hDN : D ∣ N) (w : ZMod M → ℤ) (x : ZMod M) :
    inducedWeight N (fun y ↦ if y ∈ grid x D then w y else 0) =
      fun z ↦ if z ∈ grid (ZMod.castHom hN (ZMod N) x) D then inducedWeight N w z else 0 := by
  have hDM : D ∣ M := hDN.trans hN
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hDN (NeZero.pos N)).ne'⟩
  have hcast_D : ∀ y : ZMod M,
      ZMod.castHom hDN (ZMod D) (ZMod.castHom hN (ZMod N) y) = ZMod.castHom hDM (ZMod D) y :=
    fun y ↦ by
      conv_lhs => rw [← natCast_zmod_val y, map_natCast, map_natCast]
      conv_rhs => rw [← natCast_zmod_val y, map_natCast]
  ext z; simp_rw [inducedWeight_eq_sum_castHom hN]
  have hmem_iff : ∀ y : ZMod M, ZMod.castHom hN (ZMod N) y = z →
      (y ∈ grid x D ↔ z ∈ grid (ZMod.castHom hN (ZMod N) x) D) := fun y hy ↦ by
    rw [grid_eq_filter_castHom x hDM, grid_eq_filter_castHom _ hDN]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hcast_D, hy]
  by_cases hz : z ∈ grid (ZMod.castHom hN (ZMod N) x) D
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
    exact Finset.sum_congr rfl fun y hy ↦
      ite_eq_left_iff.mpr fun h ↦ absurd ((hmem_iff y (Finset.mem_filter.mp hy).2).mpr hz) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
    exact Finset.sum_eq_zero fun y hy ↦
      ite_eq_right_iff.mpr fun hmem ↦ (hz ((hmem_iff y (Finset.mem_filter.mp hy).2).mp hmem)).elim

/-- **$D(N)$-Grid Localization of $\Phi_N$**: for $N \mid M$ ($M, N \ne 0$), $\Phi_N(X) \mid W(X)$
iff $\Phi_N(X)$ divides the mask polynomial of $w$ restricted to every `grid x (topGridStep N)`. -/
theorem cyclotomic_dvd_maskPoly_iff_forall_grid_topGridStep {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔
      ∀ x : ZMod M, Polynomial.cyclotomic N ℤ ∣
        maskPoly (fun y ↦ if y ∈ grid x (topGridStep N) then w y else 0) := by
  set D := topGridStep N
  have hDN : D ∣ N := topGridStep_dvd N
  refine ⟨fun hw x ↦ ?_, fun hall ↦ ?_⟩
  · rw [cyclotomic_dvd_maskPoly_iff_isCuboidNull hN, isCuboidNull_iff,
      ← isCuboidTypeNull_inducedWeight_iff, ← isCuboidNull_iff,
      inducedWeight_restrict_grid hN hDN]
    have hw_null : IsCuboidNull N (inducedWeight N w) := by
      rwa [isCuboidNull_iff, isCuboidTypeNull_inducedWeight_iff, ← isCuboidNull_iff,
        ← cyclotomic_dvd_maskPoly_iff_isCuboidNull hN]
    exact isCuboidNull_restrict_grid hDN
      (fun q hq ↦ topGridStep_dvd_div_of_mem_primeFactors hq) hw_null _
  · conv_rhs => rw [← sum_restrict_grid (hDN.trans hN) w]
    rw [maskPoly_finset_sum]; exact Finset.dvd_sum fun r _ ↦ hall (r : ZMod M)

/-- Subset $D(N)$-grid localization: $\Phi_N(X) \mid A(X)$ iff $\Phi_N(X)$ divides the mask
polynomial of $A \cap \mathrm{grid}(x, D(N))$ for every $x \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem cyclotomic_dvd_setMaskPoly_iff_forall_grid_topGridStep {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly A ↔
      ∀ x : ZMod M, Polynomial.cyclotomic N ℤ ∣ setMaskPoly (A ∩ grid x (topGridStep N)) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_dvd_maskPoly_iff_forall_grid_topGridStep hN]
  refine forall_congr' fun x ↦ ?_
  rw [setMaskPoly_eq_maskPoly, show (fun y : ZMod M ↦ if y ∈ grid x (topGridStep N) then
      setWeight A y else 0) = setWeight (A ∩ grid x (topGridStep N)) by
    ext y; by_cases hyA : y ∈ A <;> by_cases hyg : y ∈ grid x (topGridStep N) <;>
      simp only [setWeight_apply, Finset.mem_inter, hyA, hyg, and_self, and_false, false_and,
        ↓reduceIte]]

end ClassicCuboidsAndCyclotomicTest

/-! ### Concrete Nontrivial Witnesses -/

section CuboidWitnesses

/-- Positive and negative witnesses for `IsClassicCuboid` on the nontrivial carrier `ZMod 6`. -/
theorem isClassicCuboid_and_not_isClassicCuboid_zmod_six :
    IsClassicCuboid
        (cuboidWeight (Nat.primeFactors 6) (0 : ZMod 6) (fun p ↦ ((6 / p : ℕ) : ZMod 6))) ∧
      ¬ IsClassicCuboid (setWeight ({0} : Finset (ZMod 6))) := by
  have h2 : 2 ∈ Nat.primeFactors 6 :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  refine ⟨?_, fun h ↦ ?_⟩
  · have hcan := isCuboidOfType_canonicalStep (isCuboidExponents_classicCuboidExponents 6) 0
    rw [activePrimes_classicCuboidExponents] at hcan
    rw [isClassicCuboid_iff]
    rwa [cuboidWeight_congr (J := Nat.primeFactors 6) (0 : ZMod 6)
      (d₁ := fun p ↦ ((6 / p ^ classicCuboidExponents 6 p : ℕ) : ZMod 6))
      (d₂ := fun p ↦ ((6 / p : ℕ) : ZMod 6)) fun p hp ↦ by
        simp [classicCuboidExponents_apply, hp]] at hcan
  · rw [isClassicCuboid_iff, isCuboidOfType_iff_X_pow_sub_one_dvd,
      activePrimes_classicCuboidExponents] at h
    rcases h with ⟨c, d, _, Q, hQ⟩
    have heval := congrArg (Polynomial.eval 1) hQ
    rw [← setMaskPoly_eq_maskPoly, setMaskPoly_singleton, val_zero, pow_zero, eval_sub, eval_one,
      eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_prod,
      Finset.prod_eq_zero h2 (by simp), sub_zero, eval_mul, eval_sub, eval_pow, eval_X,
      eval_one, one_pow, sub_self, zero_mul] at heval
    exact one_ne_zero heval

/-- Nontrivial positive witness on $\mathbb{Z}/6\mathbb{Z}$: the $2$-fiber indicator
`setWeight (stdFiber 2)` is nonzero and $6$-null (hence `IsCuboidTypeNull`). -/
theorem exists_isCuboidNull_and_ne_zero_zmod_six :
    ∃ w : ZMod 6 → ℤ, w ≠ 0 ∧ IsCuboidNull 6 w := by
  refine ⟨setWeight (stdFiber (M := 6) 2), fun h0 ↦ ?_, ?_⟩
  · have hmem : (0 : ZMod 6) ∈ stdFiber (M := 6) 2 := by
      rw [stdFiber_def]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp⟩
    have hval := congrFun h0 0
    simp [setWeight_apply, hmem] at hval
  · rw [← cyclotomic_dvd_setMaskPoly_iff_isCuboidNull dvd_rfl]
    have h2 : 2 ∈ Nat.primeFactors 6 :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
    rw [setMaskPoly_stdFiber h2]
    simpa using PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (d := 2) (m := 3) (by decide) ℤ

/-- Nontrivial negative witness on $\mathbb{Z}/6\mathbb{Z}$: the point indicator
`setWeight {0}` is not $6$-null (hence not `IsCuboidTypeNull`). -/
theorem exists_not_isCuboidNull_zmod_six :
    ∃ w : ZMod 6 → ℤ, ¬ IsCuboidNull 6 w := by
  refine ⟨setWeight ({0} : Finset (ZMod 6)), fun hnull ↦ ?_⟩
  have hcyc : Polynomial.cyclotomic 6 ℤ ∣ (1 : Polynomial ℤ) := by
    simpa [setMaskPoly_singleton] using (cyclotomic_dvd_setMaskPoly_iff_isCuboidNull dvd_rfl
      ({0} : Finset (ZMod 6))).mpr hnull
  have hdeg := Polynomial.natDegree_le_of_dvd hcyc one_ne_zero
  rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hdeg
  exact absurd hdeg (by decide)

end CuboidWitnesses

end ZMod
