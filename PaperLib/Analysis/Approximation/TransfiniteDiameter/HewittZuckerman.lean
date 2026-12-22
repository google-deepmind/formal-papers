module

public import PaperLib.Analysis.Approximation.TransfiniteDiameter.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Topology.ContinuousMap.Polynomial

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Small Integer Polynomials, Hewitt–Zuckerman Density, and Fekete's Inclusion

This module defines the open unit ball of small integer polynomials `Polynomial.smallIntPolys`,
the small-polynomial zero kernel `Polynomial.algebraicKernel`, and the conjugate-closed integer
kernel `Polynomial.conjugateClosedIntegers`. It proves the integer Bernstein approximation lemma
on `[0, 1]`, the Hewitt–Zuckerman Stone–Weierstrass approximation lemma for continuous functions
vanishing on `Polynomial.algebraicKernel K`, integrality of conjugate norms, and Fekete's inclusion
`Polynomial.conjugateClosedIntegers K ⊆ Polynomial.algebraicKernel K`.

## Main declarations

* `Polynomial.smallIntPolys`, `Polynomial.mem_smallIntPolys_iff_forall_abs_eval_lt`,
  `Polynomial.mul_mem_smallIntPolys`: the open unit ball `B(K, ℤ)` of integer polynomials of
  uniform supremum norm strictly less than `1` on `K`.
* `Polynomial.algebraicKernel`, `Polynomial.isClosed_algebraicKernel`: the common zero locus
  `J_0(K, ℤ)` in `K` of all small integer polynomials.
* `Polynomial.conjugateClosedIntegers`, `Polynomial.mem_conjugateClosedIntegers_iff_exists_monic`:
  the algebraic kernel `J(K, ℤ)` of algebraic integers in `K` whose complex conjugates all lie in
  `K`.
* `Polynomial.intPolyFunctions`, `Polynomial.exists_intPoly_near_of_vanish_unitInterval`,
  `Polynomial.exists_intPoly_near_of_vanish_algebraicKernel`,
  `Polynomial.mem_closure_intPolys_of_vanish_algebraicKernel`: Bernstein integer approximation on
  `[0, 1]` and Hewitt–Zuckerman uniform density on `J_0(K, ℤ)`.
* `Polynomial.prod_aroots_aeval_mem_range_int`,
  `Polynomial.dvd_of_irreducible_of_aeval_eq_zero`,
  `Polynomial.conjugateClosedIntegers_subset_algebraicKernel`: integrality of conjugate norms and
  Fekete's inclusion `J(K, ℤ) ⊆ J_0(K, ℤ)`.

## References

* John M. Campbell, *Pinch's conjecture on $a$-convexity*, arXiv:2609.30771 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

open PaperLib.Polynomial

/-! ### 1. Small Integer Polynomials and Algebraic Kernels -/

section Definitions

/-- The open unit ball `B(K, ℤ)` of integer polynomials whose uniform supremum norm on `K` is
strictly less than `1`. -/
noncomputable def smallIntPolys (K : Set ℝ) : Set ℤ[X] :=
  { p : ℤ[X] | weightedSupNorm (fun _ ↦ 1) K (p.map (Int.castRingHom ℝ)) < 1 }

/-- Definitional unfolding of `Polynomial.smallIntPolys`. -/
theorem smallIntPolys_def (K : Set ℝ) :
    smallIntPolys K =
      { p : ℤ[X] | weightedSupNorm (fun _ ↦ 1) K (p.map (Int.castRingHom ℝ)) < 1 } := rfl

@[simp, grind =]
theorem mem_smallIntPolys_iff {K : Set ℝ} {p : ℤ[X]} :
    p ∈ smallIntPolys K ↔ weightedSupNorm (fun _ ↦ 1) K (p.map (Int.castRingHom ℝ)) < 1 :=
  Iff.rfl

@[simp, grind =]
theorem smallIntPolys_empty : smallIntPolys ∅ = Set.univ := by
  ext p
  simp

theorem zero_mem_smallIntPolys (K : Set ℝ) : (0 : ℤ[X]) ∈ smallIntPolys K := by
  simp

theorem one_notMem_smallIntPolys {K : Set ℝ} (hK : K.Nonempty) :
    (1 : ℤ[X]) ∉ smallIntPolys K := by
  rw [mem_smallIntPolys_iff, Polynomial.map_one, not_lt]
  have hle := le_weightedSupNorm (w := fun _ ↦ 1) (K := K) (p := (1 : ℝ[X]))
    ⟨1, by rintro _ ⟨x, _, rfl⟩; simp⟩ hK.some_mem
  simpa using hle

@[grind =]
theorem neg_mem_smallIntPolys_iff {K : Set ℝ} {p : ℤ[X]} :
    -p ∈ smallIntPolys K ↔ p ∈ smallIntPolys K := by
  simp

/-- On any compact set `K : Set ℝ`, an integer polynomial lies in `smallIntPolys K` if and only
if `|aeval x p| < 1` at every point `x ∈ K`. -/
theorem mem_smallIntPolys_iff_forall_abs_eval_lt {K : Set ℝ} (hK : IsCompact K) {p : ℤ[X]} :
    p ∈ smallIntPolys K ↔ ∀ x ∈ K, |Polynomial.aeval x p| < 1 := by
  rw [mem_smallIntPolys_iff]
  constructor
  · intro hp x hx
    have hle := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const
      (p.map (Int.castRingHom ℝ)) hx
    have hev : |(1 : ℝ) * (p.map (Int.castRingHom ℝ)).eval x| = |Polynomial.aeval x p| := by
      simp [aeval_def, eval₂_eq_eval_map]
    exact hev ▸ lt_of_le_of_lt hle hp
  · intro h
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨x, hx, heq⟩ := exists_mem_weightedSupNorm_eq hK hne continuousOn_const
        (p.map (Int.castRingHom ℝ))
      rw [heq]
      simpa [aeval_def, eval₂_eq_eval_map] using h x hx

/-- On any compact set `K : Set ℝ`, `smallIntPolys K` is closed under multiplication. -/
theorem mul_mem_smallIntPolys {K : Set ℝ} (hK : IsCompact K) {p q : ℤ[X]}
    (hp : p ∈ smallIntPolys K) (hq : q ∈ smallIntPolys K) : p * q ∈ smallIntPolys K := by
  rw [mem_smallIntPolys_iff_forall_abs_eval_lt hK] at hp hq ⊢
  intro x hx
  rw [map_mul, abs_mul]
  have hpx := hp x hx
  have hqx := hq x hx
  nlinarith [abs_nonneg (Polynomial.aeval x p), abs_nonneg (Polynomial.aeval x q)]

/-- On any compact set `K : Set ℝ`, positive powers of small integer polynomials remain small. -/
theorem pow_mem_smallIntPolys {K : Set ℝ} (hK : IsCompact K) {p : ℤ[X]}
    (hp : p ∈ smallIntPolys K) {n : ℕ} (hn : 1 ≤ n) : p ^ n ∈ smallIntPolys K := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simpa using hp
  | succ m ih =>
      rw [pow_succ]
      exact mul_mem_smallIntPolys hK (ih (by omega)) hp

/-- Every monic small integer polynomial on a nonempty set has degree at least `1`. -/
theorem one_le_natDegree_of_monic_mem_smallIntPolys {K : Set ℝ} (hK : K.Nonempty)
    {p : ℤ[X]} (hp_mon : p.Monic) (hp : p ∈ smallIntPolys K) : 1 ≤ p.natDegree := by
  by_contra hlt
  have hdeg : p.natDegree = 0 := by omega
  have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp_mon hdeg
  exact one_notMem_smallIntPolys hK (hp1 ▸ hp)

theorem smallIntPolys_antitone {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) :
    smallIntPolys K₂ ⊆ smallIntPolys K₁ := fun p hp ↦ by
  rw [mem_smallIntPolys_iff] at hp ⊢
  exact lt_of_le_of_lt
    (weightedSupNorm_mono_set hK _ (Polynomial.bddAbove_weightedSupNorm hK₂ continuousOn_const _))
    hp

/-- The small-polynomial zero kernel `J_0(K, ℤ)`: the common zero locus in `K` of all integer
polynomials in `smallIntPolys K`. -/
noncomputable def algebraicKernel (K : Set ℝ) : Set ℝ :=
  { x ∈ K | ∀ p ∈ smallIntPolys K, Polynomial.aeval x p = 0 }

/-- Definitional unfolding of `Polynomial.algebraicKernel`. -/
theorem algebraicKernel_def (K : Set ℝ) :
    algebraicKernel K = { x ∈ K | ∀ p ∈ smallIntPolys K, Polynomial.aeval x p = 0 } := rfl

@[simp, grind =]
theorem mem_algebraicKernel_iff {K : Set ℝ} {x : ℝ} :
    x ∈ algebraicKernel K ↔ x ∈ K ∧ ∀ p ∈ smallIntPolys K, Polynomial.aeval x p = 0 := Iff.rfl

theorem algebraicKernel_subset (K : Set ℝ) : algebraicKernel K ⊆ K := fun _ hx ↦ hx.1

@[simp, grind =]
theorem algebraicKernel_empty : algebraicKernel ∅ = ∅ := by
  ext x
  simp

/-- For any compact set `K : Set ℝ`, the small-polynomial zero kernel `algebraicKernel K` is
closed in `ℝ`. -/
theorem isClosed_algebraicKernel {K : Set ℝ} (hK : IsCompact K) :
    IsClosed (algebraicKernel K) := by
  have heq : algebraicKernel K =
      K ∩ ⋂ p ∈ smallIntPolys K, (fun x : ℝ ↦ Polynomial.aeval x p) ⁻¹' {0} := by
    ext x
    simp
  rw [heq]
  refine hK.isClosed.inter (isClosed_biInter fun p _ ↦ ?_)
  have hcont : Continuous (fun x : ℝ ↦ Polynomial.aeval x p) := by
    simpa [aeval_def, eval₂_eq_eval_map] using (p.map (Int.castRingHom ℝ)).continuous
  exact isClosed_singleton.preimage hcont

/-- For any compact set `K : Set ℝ`, `algebraicKernel K` is compact. -/
theorem isCompact_algebraicKernel {K : Set ℝ} (hK : IsCompact K) :
    IsCompact (algebraicKernel K) :=
  hK.of_isClosed_subset (isClosed_algebraicKernel hK) (algebraicKernel_subset K)

theorem algebraicKernel_mono {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) :
    algebraicKernel K₁ ⊆ algebraicKernel K₂ := fun _ ⟨hx1, hx2⟩ ↦
  ⟨hK hx1, fun p hp ↦ hx2 p (smallIntPolys_antitone hK hK₂ hp)⟩

/-- Fekete's algebraic kernel `J(K, ℤ)`: the set of algebraic integers in `K` all of whose
complex conjugates also lie in `K`. -/
noncomputable def conjugateClosedIntegers (K : Set ℝ) : Set ℝ :=
  { x ∈ K | IsIntegral ℤ x ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ y ∈ K, (y : ℂ) = z }

/-- Definitional unfolding of `Polynomial.conjugateClosedIntegers`. -/
theorem conjugateClosedIntegers_def (K : Set ℝ) :
    conjugateClosedIntegers K =
      { x ∈ K | IsIntegral ℤ x ∧
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ y ∈ K, (y : ℂ) = z } := rfl

@[simp, grind =]
theorem mem_conjugateClosedIntegers_iff {K : Set ℝ} {x : ℝ} :
    x ∈ conjugateClosedIntegers K ↔
      x ∈ K ∧ IsIntegral ℤ x ∧
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ y ∈ K, (y : ℂ) = z := Iff.rfl

theorem conjugateClosedIntegers_iff {K : Set ℝ} {x : ℝ} :
    x ∈ conjugateClosedIntegers K ↔
      x ∈ K ∧ IsIntegral ℤ x ∧
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → ∃ y ∈ K, (y : ℂ) = z := Iff.rfl

/-- Characterization of `conjugateClosedIntegers K` via the existence of a monic integer
polynomial vanishing at `x` with all complex roots in `K`. -/
theorem mem_conjugateClosedIntegers_iff_exists_monic {K : Set ℝ} {x : ℝ} :
    x ∈ conjugateClosedIntegers K ↔
      x ∈ K ∧ ∃ Q : ℤ[X], Q.Monic ∧ Polynomial.aeval x Q = 0 ∧
        ∀ z : ℂ, Polynomial.aeval z Q = 0 → ∃ y ∈ K, (y : ℂ) = z := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  constructor
  · rintro ⟨hxK, hx_int, hconj⟩
    refine ⟨hxK, minpoly ℤ x, minpoly.monic hx_int, minpoly.aeval ℤ x, fun z hz ↦ ?_⟩
    have hmin : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx_int
    refine hconj z ?_
    rw [hmin, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    simpa [aeval_def] using hz
  · rintro ⟨hxK, Q, hQ_mon, hQ_eval, hroots⟩
    have hx_int : IsIntegral ℤ x := ⟨Q, hQ_mon, hQ_eval⟩
    refine ⟨hxK, hx_int, fun z hz ↦ ?_⟩
    have hQ_rat : Polynomial.aeval x (Q.map (algebraMap ℤ ℚ)) = 0 := by
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
      simpa [aeval_def] using hQ_eval
    have hdvd : minpoly ℚ x ∣ Q.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ x hQ_rat
    have hQz : Polynomial.aeval z (Q.map (algebraMap ℤ ℚ)) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
    refine hroots z ?_
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ] at hQz
    simpa [aeval_def] using hQz

theorem conjugateClosedIntegers_subset (K : Set ℝ) : conjugateClosedIntegers K ⊆ K :=
  fun _ hx ↦ hx.1

@[simp, grind =]
theorem conjugateClosedIntegers_empty : conjugateClosedIntegers ∅ = ∅ := by
  ext x
  simp

theorem conjugateClosedIntegers_mono {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) :
    conjugateClosedIntegers K₁ ⊆ conjugateClosedIntegers K₂ := by
  rintro x ⟨hxK, hx_int, hconj⟩
  refine ⟨hK hxK, hx_int, fun z hz ↦ ?_⟩
  obtain ⟨y, hyK, hyz⟩ := hconj z hz
  exact ⟨y, hK hyK, hyz⟩

theorem intCast_mem_conjugateClosedIntegers_of_mem {K : Set ℝ} {n : ℤ} (hn : (n : ℝ) ∈ K) :
    (n : ℝ) ∈ conjugateClosedIntegers K := by
  rw [mem_conjugateClosedIntegers_iff_exists_monic]
  refine ⟨hn, X - C n, monic_X_sub_C n, by simp, fun z hz ↦ ?_⟩
  refine ⟨(n : ℝ), hn, ?_⟩
  have hsub : z - (n : ℂ) = 0 := by simpa using hz
  exact (sub_eq_zero.mp hsub).symm

theorem zero_mem_conjugateClosedIntegers_of_mem {K : Set ℝ} (h0 : (0 : ℝ) ∈ K) :
    (0 : ℝ) ∈ conjugateClosedIntegers K := by
  simpa using intCast_mem_conjugateClosedIntegers_of_mem (K := K) (n := 0) (by simpa using h0)

theorem one_mem_conjugateClosedIntegers_of_mem {K : Set ℝ} (h1 : (1 : ℝ) ∈ K) :
    (1 : ℝ) ∈ conjugateClosedIntegers K := by
  simpa using intCast_mem_conjugateClosedIntegers_of_mem (K := K) (n := 1) (by simpa using h1)

end Definitions

/-! ### 2. Integer Bernstein Approximation and Hewitt–Zuckerman Density -/

section HewittZuckerman

private lemma continuous_aeval_int (P : ℤ[X]) :
    Continuous (fun x : ℝ ↦ Polynomial.aeval x P) := by
  have heq : (fun x : ℝ ↦ Polynomial.aeval x P) = (P.map (Int.castRingHom ℝ)).eval := by
    ext x
    simp [aeval_def, eval₂_eq_eval_map]
  rw [heq]
  exact (P.map (Int.castRingHom ℝ)).continuous

private lemma nat_le_choose_of_one_le_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · simp
      · rcases eq_or_lt_of_le (by omega : k ≤ m) with rfl | hkm
        · simp [Nat.choose_succ_self_right]
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have h1 : m ≤ m.choose k' := ih (by omega) (by omega)
          have h2 : m ≤ m.choose (k' + 1) := ih (by omega) hkm
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
          omega

private lemma sum_Ico_pow_mul_one_sub_pow_le {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ k ∈ Finset.Ico 1 n, y ^ k * (1 - y) ^ (n - k) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (n : ℝ) * (y ^ k * (1 - y) ^ (n - k)) ≤ (bernsteinPolynomial ℝ n k).eval y := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    have hch : (n : ℝ) ≤ (n.choose k : ℝ) :=
      Nat.cast_le.mpr (nat_le_choose_of_one_le_lt hk1 hkn)
    have hy_nn : 0 ≤ y ^ k * (1 - y) ^ (n - k) :=
      mul_nonneg (pow_nonneg hy0 _) (pow_nonneg (sub_nonneg.mpr hy1) _)
    calc (n : ℝ) * (y ^ k * (1 - y) ^ (n - k))
        ≤ (n.choose k : ℝ) * (y ^ k * (1 - y) ^ (n - k)) :=
          mul_le_mul_of_nonneg_right hch hy_nn
      _ = (bernsteinPolynomial ℝ n k).eval y := by
          simp [bernsteinPolynomial, mul_assoc]
  have hsum_le : ∑ k ∈ Finset.Ico 1 n, (n : ℝ) * (y ^ k * (1 - y) ^ (n - k)) ≤
      ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval y := by
    refine (Finset.sum_le_sum hterm).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ ?_)
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨_, hkn⟩
      exact Finset.mem_range.mpr (by omega)
    · exact bernsteinPolynomial_eval_nonneg hy0 hy1
  have hbern_sum : ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval y = 1 := by
    rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]
  rw [← Finset.mul_sum, hbern_sum] at hsum_le
  exact (le_div_iff₀' hn_pos).mpr hsum_le

/-- Subring of continuous functions on `K : Set ℝ` represented by integer polynomials. -/
noncomputable def intPolyFunctions (K : Set ℝ) : Subring C(K, ℝ) :=
  ((toContinuousMapOnAlgHom K).toRingHom.comp (mapRingHom (Int.castRingHom ℝ))).range

theorem intPolyFunctions_def (K : Set ℝ) :
    intPolyFunctions K =
      ((toContinuousMapOnAlgHom K).toRingHom.comp (mapRingHom (Int.castRingHom ℝ))).range :=
  rfl

theorem mem_intPolyFunctions_iff {K : Set ℝ} {f : C(K, ℝ)} :
    f ∈ intPolyFunctions K ↔
      ∃ P : ℤ[X], ∀ x : K, f x = Polynomial.aeval (x : ℝ) P := by
  simp only [intPolyFunctions_def, RingHom.mem_range, RingHom.coe_comp, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toContinuousMapOnAlgHom_apply, coe_mapRingHom]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P, fun x ↦ by simp [aeval_def, eval₂_eq_eval_map]⟩
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    ext x
    simp [hP x, aeval_def, eval₂_eq_eval_map]

/-- On a compact set `K : Set ℝ`, a continuous function `f : C(K, ℝ)` belongs to the uniform
closure of `intPolyFunctions K` if and only if it can be uniformly approximated on `K` by
integer polynomials within any `ε > 0`. -/
theorem mem_closure_intPolyFunctions_iff_forall_near {K : Set ℝ} (hK : IsCompact K)
    (f : C(K, ℝ)) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X],
        ∀ (x : ℝ) (hx : x ∈ K), |Polynomial.aeval x P - f ⟨x, hx⟩| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hbasis : (𝓝 f).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ (SetRel.inv { fg : C(K, ℝ) × C(K, ℝ) |
        ∀ x : K, (fg.1 x, fg.2 x) ∈ { p : ℝ × ℝ | dist p.1 p.2 < ε } }).ball f :=
    nhds_basis_uniformity' (Metric.uniformity_basis_dist.compactConvergenceUniformity_of_compact
      (α := K) (β := ℝ))
  rw [mem_closure_iff_nhds_basis hbasis]
  constructor
  · intro h ε hε
    obtain ⟨g, hg_mem, hg_ball⟩ := h ε hε
    obtain ⟨P, hP⟩ := mem_intPolyFunctions_iff.mp hg_mem
    refine ⟨P, fun x hx ↦ ?_⟩
    have h1 : dist (f ⟨x, hx⟩) (g ⟨x, hx⟩) < ε := by
      simpa [SetRel.ball] using hg_ball ⟨x, hx⟩
    rw [Real.dist_eq, hP ⟨x, hx⟩, abs_sub_comm] at h1
    exact h1
  · intro h ε hε
    obtain ⟨P, hP⟩ := h ε hε
    refine ⟨(P.map (Int.castRingHom ℝ)).toContinuousMapOn K,
      mem_intPolyFunctions_iff.mpr ⟨P, fun x ↦ by simp [aeval_def, eval₂_eq_eval_map]⟩,
      fun x ↦ ?_⟩
    have h1 : |f x - (P.map (Int.castRingHom ℝ)).eval (x : ℝ)| < ε := by
      simpa [aeval_def, eval₂_eq_eval_map, abs_sub_comm] using hP x.val x.property
    simpa [SetRel.ball, Real.dist_eq] using h1

private lemma mem_closure_intPolyFunctions_of_tendstoUniformlyOn {K : Set ℝ} (hK : IsCompact K)
    (f : C(K, ℝ)) {g : ℝ → ℝ} (hg : ∀ (x : ℝ) (hx : x ∈ K), g x = f ⟨x, hx⟩) {P : ℕ → ℤ[X]}
    (hP : TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) g atTop K) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → C(K, ℝ) := fun n ↦ (P n |>.map (Int.castRingHom ℝ)).toContinuousMapOn K
  have hF_mem : ∀ n : ℕ, F n ∈ (intPolyFunctions K : Set C(K, ℝ)) := fun n ↦
    mem_intPolyFunctions_iff.mpr ⟨P n, fun x ↦ by simp [F, aeval_def, eval₂_eq_eval_map]⟩
  have hF_unif : TendstoUniformly (fun n x ↦ F n x) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hP ε hε)
    refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
    have hx := hN n hn x.val x.property
    have hF_eq : F n x = Polynomial.aeval (x : ℝ) (P n) := by
      simp [F, aeval_def, eval₂_eq_eval_map]
    rw [hg x.val x.property, ← hF_eq] at hx
    exact hx
  exact mem_closure_of_tendsto (ContinuousMap.tendsto_iff_tendstoUniformly.mpr hF_unif)
    (Eventually.of_forall hF_mem)

/-- Integer Bernstein approximation on `[0, 1]`: every continuous function `g` on `[0, 1]`
vanishing at `0` and `1` can be uniformly approximated on `[0, 1]` by integer polynomials. -/
theorem exists_intPoly_near_of_vanish_unitInterval {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℤ[X], ∀ y ∈ Set.Icc (0 : ℝ) 1, |Polynomial.aeval y P - g y| < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_intervalBernsteinApprox (a := 0) (b := 1) zero_lt_one hg)
    (ε / 2) (half_pos hε))
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  let n : ℕ := max (max N M) 2
  have hn_ge2 : 2 ≤ n := le_max_right _ _
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnM : M ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1n : (1 : ℝ) / n < ε / 2 := by
    have hlt : 2 / ε < (n : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr hnM)
    have h2 : 2 < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    rw [div_lt_iff₀ hn_pos]
    linarith
  let c : ℕ → ℤ := fun k ↦ ⌊g ((k : ℝ) / n) * (n.choose k : ℝ)⌋
  let P : ℤ[X] := ∑ k ∈ Finset.Ico 1 n, C (c k) * X ^ k * (1 - X) ^ (n - k)
  refine ⟨P, fun y hy ↦ ?_⟩
  have hbern_eq : (bernsteinOperator n g).eval y =
      ∑ k ∈ Finset.Ico 1 n,
        g ((k : ℝ) / n) * (n.choose k : ℝ) * (y ^ k * (1 - y) ^ (n - k)) := by
    rw [eval_bernsteinOperator, Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval y)]
    rw [Finset.sum_range_succ]
    have hk_top : g ((n : ℝ) / n) * (bernsteinPolynomial ℝ n n).eval y = 0 := by
      rw [div_self hn_pos.ne', hg1, zero_mul]
    rw [hk_top, add_zero]
    have hpos_n : 0 < n := by omega
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hpos_n]
    have hk0 : g (((0 : ℕ) : ℝ) / n) * (bernsteinPolynomial ℝ n 0).eval y = 0 := by
      simp [hg0]
    rw [hk0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    ring
  have hP_eq : Polynomial.aeval y P =
      ∑ k ∈ Finset.Ico 1 n, (c k : ℝ) * (y ^ k * (1 - y) ^ (n - k)) := by
    simp only [P, map_sum, map_mul, map_sub, map_pow, map_one, aeval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc_ev : Polynomial.aeval y (C (c k)) = (c k : ℝ) := by simp
    rw [hc_ev]
    ring
  have hdiff_le : |Polynomial.aeval y P - (bernsteinOperator n g).eval y| ≤ 1 / (n : ℝ) := by
    rw [hP_eq, hbern_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ k ∈ Finset.Ico 1 n,
        |(c k : ℝ) * (y ^ k * (1 - y) ^ (n - k)) -
            g ((k : ℝ) / n) * (n.choose k : ℝ) * (y ^ k * (1 - y) ^ (n - k))| ≤
          y ^ k * (1 - y) ^ (n - k) := fun k _ ↦ by
      rw [← sub_mul, abs_mul, abs_sub_comm]
      have hy_nn : 0 ≤ y ^ k * (1 - y) ^ (n - k) :=
        mul_nonneg (pow_nonneg hy.1 _) (pow_nonneg (sub_nonneg.mpr hy.2) _)
      rw [abs_of_nonneg hy_nn]
      have hfl : |g ((k : ℝ) / n) * (n.choose k : ℝ) - (c k : ℝ)| ≤ 1 := by
        have h1 : (c k : ℝ) ≤ g ((k : ℝ) / n) * (n.choose k : ℝ) := Int.floor_le _
        have h2 : g ((k : ℝ) / n) * (n.choose k : ℝ) < (c k : ℝ) + 1 := Int.lt_floor_add_one _
        rw [abs_le]
        constructor <;> linarith
      calc |g ((k : ℝ) / n) * (n.choose k : ℝ) - (c k : ℝ)| * (y ^ k * (1 - y) ^ (n - k))
          ≤ 1 * (y ^ k * (1 - y) ^ (n - k)) := mul_le_mul_of_nonneg_right hfl hy_nn
        _ = y ^ k * (1 - y) ^ (n - k) := one_mul _
    exact (Finset.sum_le_sum hterm_le).trans (sum_Ico_pow_mul_one_sub_pow_le hn_ge2 hy.1 hy.2)
  have hbern_near : |(bernsteinOperator n g).eval y - g y| < ε / 2 := by
    have h := hN n hnN y hy
    have heq : intervalBernsteinApprox 0 1 n g y = (bernsteinOperator n g).eval y := by
      simp [intervalBernsteinApprox_def]
    rwa [heq, Real.dist_eq, abs_sub_comm] at h
  calc |Polynomial.aeval y P - g y|
      ≤ |Polynomial.aeval y P - (bernsteinOperator n g).eval y| +
          |(bernsteinOperator n g).eval y - g y| := abs_sub_le _ _ _
    _ ≤ 1 / (n : ℝ) + |(bernsteinOperator n g).eval y - g y| := add_le_add_left hdiff_le _
    _ < ε / 2 + ε / 2 := add_lt_add h1n hbern_near
    _ = ε := add_halves ε

private lemma tendstoUniformlyOn_of_forall_near {K : Set ℝ} {f : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X], ∀ x ∈ K, |Polynomial.aeval x P - f x| < ε) :
    ∃ P : ℕ → ℤ[X],
      TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) f atTop K := by
  have hstep : ∀ n : ℕ, ∃ P : ℤ[X],
      ∀ x ∈ K, |Polynomial.aeval x P - f x| < 1 / ((n : ℝ) + 1) := fun n ↦ h _ (by positivity)
  choose P hP using hstep
  refine ⟨P, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (hP n x hx).trans ?_
  have h1 : 1 / ε < (n : ℝ) + 1 :=
    lt_of_lt_of_le hN (le_trans (Nat.cast_le.mpr hn) (by linarith))
  exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    (by rwa [div_lt_iff₀ hε, mul_comm] at h1)

/-- Sequence form of integer Bernstein approximation on `[0, 1]`. -/
theorem exists_intPoly_tendsto_of_vanish_unitInterval {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∃ P : ℕ → ℤ[X],
      TendstoUniformlyOn (fun n y ↦ Polynomial.aeval y (P n)) g atTop (Set.Icc (0 : ℝ) 1) :=
  tendstoUniformlyOn_of_forall_near fun _ hε ↦
    exists_intPoly_near_of_vanish_unitInterval hg hg0 hg1 hε

/-- Bundled continuous-map closure form of integer Bernstein approximation on `[0, 1]`. -/
theorem mem_closure_intPolyFunctions_of_vanish_unitInterval
    (g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg0 : g ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hg1 : g ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0) :
    g ∈ closure (intPolyFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  classical
  let extg : ℝ → ℝ := fun y ↦ if h : y ∈ Set.Icc (0 : ℝ) 1 then g ⟨y, h⟩ else 0
  have hextg : ContinuousOn extg (Set.Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (g.continuous.congr fun y ↦ by
        dsimp [Set.domRestrict_apply, extg]
        split_ifs with h
        · rfl
        · exact absurd y.property h)
  have hext0 : extg 0 = 0 := by simpa [extg, left_mem_Icc.mpr zero_le_one] using hg0
  have hext1 : extg 1 = 0 := by simpa [extg, right_mem_Icc.mpr zero_le_one] using hg1
  obtain ⟨_, hP⟩ := exists_intPoly_tendsto_of_vanish_unitInterval hextg hext0 hext1
  exact mem_closure_intPolyFunctions_of_tendstoUniformlyOn isCompact_Icc g
    (fun y hy ↦ by
      dsimp [extg]
      split_ifs with h
      · rfl
      · exact absurd hy h) hP

private def approxByInt {K : Set ℝ} (g : C(K, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℤ[X], ∀ x : K, |Polynomial.aeval (x : ℝ) P - g x| < ε

private lemma approxByInt_zero (K : Set ℝ) : approxByInt (0 : C(K, ℝ)) := fun ε hε ↦
  ⟨0, fun x ↦ by simpa using hε⟩

private lemma approxByInt_add {K : Set ℝ} {g h : C(K, ℝ)}
    (hg : approxByInt g) (hh : approxByInt h) : approxByInt (g + h) := fun ε hε ↦ by
  obtain ⟨P, hP⟩ := hg (ε / 2) (half_pos hε)
  obtain ⟨Q, hQ⟩ := hh (ε / 2) (half_pos hε)
  refine ⟨P + Q, fun x ↦ ?_⟩
  rw [map_add, add_apply]
  calc |Polynomial.aeval (x : ℝ) P + Polynomial.aeval (x : ℝ) Q - (g x + h x)|
      = |(Polynomial.aeval (x : ℝ) P - g x) + (Polynomial.aeval (x : ℝ) Q - h x)| := by ring_nf
    _ ≤ |Polynomial.aeval (x : ℝ) P - g x| + |Polynomial.aeval (x : ℝ) Q - h x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hP x) (hQ x)
    _ = ε := add_halves ε

private lemma approxByInt_mul {K : Set ℝ} (hK : IsCompact K) {g h : C(K, ℝ)}
    (hg : approxByInt g) (hh : approxByInt h) : approxByInt (g * h) := fun ε hε ↦ by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x ↦ False.elim x.property⟩
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let M : ℝ := max (‖g‖ + 1) (‖h‖ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hg_bd : ∀ x : K, |g x| ≤ M := fun x ↦
      (g.norm_coe_le_norm x).trans (by linarith [le_max_left (‖g‖ + 1) (‖h‖ + 1)])
    have hh_bd : ∀ x : K, |h x| ≤ M := fun x ↦
      (h.norm_coe_le_norm x).trans (by linarith [le_max_right (‖g‖ + 1) (‖h‖ + 1)])
    let δ : ℝ := min 1 (ε / (3 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨P, hP⟩ := hg δ hδ_pos
    obtain ⟨Q, hQ⟩ := hh δ hδ_pos
    refine ⟨P * Q, fun x ↦ ?_⟩
    have hQ_bd : |Polynomial.aeval (x : ℝ) Q| ≤ M + 1 := by
      have h1 := hQ x
      have h2 := hh_bd x
      have h3 : δ ≤ 1 := min_le_left _ _
      linarith [abs_sub_abs_le_abs_sub (Polynomial.aeval (x : ℝ) Q) (h x)]
    have h1 : |Polynomial.aeval (x : ℝ) P - g x| * |Polynomial.aeval (x : ℝ) Q| ≤ δ * (M + 1) :=
      mul_le_mul (hP x).le hQ_bd (abs_nonneg _) hδ_pos.le
    have hM1 : M + 1 ≤ 2 * M := by
      have : 1 ≤ M := le_trans (by linarith [norm_nonneg g]) (le_max_left _ _)
      linarith
    have hδM : δ * (3 * M) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity))
    have hsplit : Polynomial.aeval (x : ℝ) (P * Q) - (g * h) x =
        (Polynomial.aeval (x : ℝ) P - g x) * Polynomial.aeval (x : ℝ) Q +
          g x * (Polynomial.aeval (x : ℝ) Q - h x) := by
      simp only [map_mul, mul_apply]
      ring
    have h2' : |g x| * |Polynomial.aeval (x : ℝ) Q - h x| < M * δ := by
      by_cases hg0 : g x = 0
      · simp [hg0, mul_pos hM_pos hδ_pos]
      · exact mul_lt_mul' (hg_bd x) (hQ x) (abs_nonneg _) hM_pos
    have htri : |Polynomial.aeval (x : ℝ) (P * Q) - (g * h) x| ≤
        |Polynomial.aeval (x : ℝ) P - g x| * |Polynomial.aeval (x : ℝ) Q| +
          |g x| * |Polynomial.aeval (x : ℝ) Q - h x| := by
      rw [hsplit]
      have ha := abs_add_le ((Polynomial.aeval (x : ℝ) P - g x) * Polynomial.aeval (x : ℝ) Q)
        (g x * (Polynomial.aeval (x : ℝ) Q - h x))
      simpa [abs_mul] using ha
    nlinarith [htri, h1, h2', hM1, hδ_pos, hδM]

private lemma approxByInt_X_pow {K : Set ℝ} (m : ℕ) :
    approxByInt (⟨fun x : K ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(K, ℝ)) := fun ε hε ↦
  ⟨X ^ m, fun x ↦ by simp [hε]⟩

private lemma approxByInt_const_mul_sq_smallInt {K : Set ℝ} (hK : IsCompact K)
    {P : ℤ[X]} (hP : P ∈ smallIntPolys K) (c : ℝ) :
    approxByInt
      (⟨fun x : K ↦ c * (Polynomial.aeval (x : ℝ) P) ^ 2,
        continuous_const.mul (((continuous_aeval_int P).comp continuous_subtypeVal).pow 2)⟩ :
        C(K, ℝ)) := by
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x ↦ False.elim x.property⟩
  · let nP : ℝ := weightedSupNorm (fun _ ↦ 1) K (P.map (Int.castRingHom ℝ))
    have hnP_lt : nP < 1 := mem_smallIntPolys_iff.mp hP
    let r : ℝ := nP ^ 2
    have hr_nn : 0 ≤ r := sq_nonneg nP
    have hr_lt : r < 1 := by
      have hnP_nn : 0 ≤ nP := weightedSupNorm_nonneg _ _ _
      have : nP * nP < 1 * 1 := mul_lt_mul'' hnP_lt hnP_lt hnP_nn hnP_nn
      simpa [r, sq] using this
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
    let g : ℝ → ℝ := fun y ↦ if y ≤ r then c * y else c * r * (1 - y) / (1 - r)
    have hg_cont : Continuous g := by
      refine Continuous.if_le (continuous_const.mul continuous_id) ?_ continuous_id
        continuous_const fun y hy ↦ ?_
      · exact ((continuous_const.mul continuous_const).mul
          (continuous_const.sub continuous_id)).div_const _
      · rw [hy, mul_div_cancel_right₀ _ h1r]
    have hg0 : g 0 = 0 := by simp [g, hr_nn]
    have hg1 : g 1 = 0 := by simp [g, hr_lt.not_ge]
    obtain ⟨S, hS⟩ := exists_intPoly_near_of_vanish_unitInterval hg_cont.continuousOn hg0 hg1 hε
    refine ⟨S.comp (P ^ 2), fun x ↦ ?_⟩
    have hpx_le : |Polynomial.aeval (x : ℝ) P| ≤ nP := by
      have h1 := le_weightedSupNorm_of_continuousOn (w := fun _ ↦ 1) hK continuousOn_const
        (P.map (Int.castRingHom ℝ)) x.property
      simpa [nP, aeval_def, eval₂_eq_eval_map] using h1
    have hy_nn : 0 ≤ (Polynomial.aeval (x : ℝ) P) ^ 2 := sq_nonneg _
    have hy_le : (Polynomial.aeval (x : ℝ) P) ^ 2 ≤ r := by
      simpa [r, sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Polynomial.aeval (x : ℝ) P)])
        hpx_le
    have hy_mem : (Polynomial.aeval (x : ℝ) P) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hy_nn, hy_le.trans hr_lt.le⟩
    have hg_eq : g ((Polynomial.aeval (x : ℝ) P) ^ 2) = c * (Polynomial.aeval (x : ℝ) P) ^ 2 := by
      dsimp [g]
      split_ifs
      rfl
    have haev : Polynomial.aeval (x : ℝ) (S.comp (P ^ 2)) =
        Polynomial.aeval ((Polynomial.aeval (x : ℝ) P) ^ 2) S := by
      simp [aeval_comp]
    rw [haev]
    simpa [hg_eq] using hS ((Polynomial.aeval (x : ℝ) P) ^ 2) hy_mem

private noncomputable def hzGen (K : Set ℝ) (P : ℤ[X]) (m : ℕ) : C(K, ℝ) :=
  ⟨fun x : K ↦ (Polynomial.aeval (x : ℝ) P) ^ 2 * (x : ℝ) ^ m,
    (((continuous_aeval_int P).comp continuous_subtypeVal).pow 2).mul
      (continuous_subtypeVal.pow m)⟩

private lemma hzGen_mul (K : Set ℝ) (P Q : ℤ[X]) (m n : ℕ) :
    hzGen K P m * hzGen K Q n = hzGen K (P * Q) (m + n) := by
  ext x
  simp only [mul_apply, hzGen, ContinuousMap.coe_mk, map_mul, pow_add]
  ring

private lemma hzGen_vanish {K : Set ℝ} (P : ℤ[X]) (hP : P ∈ smallIntPolys K) (m : ℕ)
    {x : K} (hx : (x : ℝ) ∈ algebraicKernel K) : hzGen K P m x = 0 := by
  simp [hzGen, hx.2 P hP]

private lemma approxByInt_smul_hzGen {K : Set ℝ} (hK : IsCompact K)
    {P : ℤ[X]} (hP : P ∈ smallIntPolys K) (m : ℕ) (c : ℝ) :
    approxByInt (c • hzGen K P m) := by
  have h1 := approxByInt_const_mul_sq_smallInt hK hP c
  have h2 := approxByInt_X_pow (K := K) m
  have heq : c • hzGen K P m =
      (⟨fun x : K ↦ c * (Polynomial.aeval (x : ℝ) P) ^ 2,
        continuous_const.mul (((continuous_aeval_int P).comp continuous_subtypeVal).pow 2)⟩ :
        C(K, ℝ)) *
      (⟨fun x : K ↦ (x : ℝ) ^ m, by fun_prop⟩ : C(K, ℝ)) := by
    ext x
    simp [hzGen, mul_assoc]
  rw [heq]
  exact approxByInt_mul hK h1 h2

/-- **Hewitt–Zuckerman approximation lemma**: on a compact set `K : Set ℝ`, every continuous
function vanishing on `algebraicKernel K` can be uniformly approximated on `K` by integer
polynomials. -/
theorem exists_intPoly_near_of_vanish_algebraicKernel {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K)
    (hf0 : ∀ x ∈ algebraicKernel K, f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℤ[X], ∀ x ∈ K, |Polynomial.aeval x P - f x| < ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ False.elim hx⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let fK : C(K, ℝ) := ⟨fun x : K ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let genSet : Set C(K, ℝ) :=
    { h : C(K, ℝ) | ∃ P ∈ smallIntPolys K, ∃ m : ℕ, h = hzGen K P m }
  let B₀ : Submodule ℝ C(K, ℝ) := Submodule.span ℝ genSet
  have hB₀_vanish : ∀ b ∈ B₀, ∀ x : K, (x : ℝ) ∈ algebraicKernel K → b x = 0 := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ hs =>
        rcases hs with ⟨P, hP, m, rfl⟩
        intro x hx
        exact hzGen_vanish P hP m hx
    | zero => intro _ _; simp
    | add _ _ _ _ ih1 ih2 => intro x hx; simp [ih1 x hx, ih2 x hx]
    | smul c _ _ ih => intro x hx; simp [ih x hx]
  have hB₀_approx : ∀ b ∈ B₀, ∀ c : ℝ, approxByInt (c • b) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem _ hs =>
        rcases hs with ⟨P, hP, m, rfl⟩
        intro c
        exact approxByInt_smul_hzGen hK hP m c
    | zero => intro c; simpa using approxByInt_zero K
    | add a b _ _ iha ihb =>
        intro c
        rw [smul_add]
        exact approxByInt_add (iha c) (ihb c)
    | smul r a _ iha =>
        intro c
        rw [smul_smul]
        exact iha (c * r)
  have hB₀_mul : ∀ a ∈ B₀, ∀ b ∈ B₀, a * b ∈ B₀ := by
    intro a ha b hb
    induction ha using Submodule.span_induction generalizing b with
    | mem _ hsa =>
        rcases hsa with ⟨P, hP, m, rfl⟩
        induction hb using Submodule.span_induction with
        | mem _ hsb =>
            rcases hsb with ⟨Q, hQ, n, rfl⟩
            rw [hzGen_mul]
            exact Submodule.subset_span ⟨P * Q, mul_mem_smallIntPolys hK hP hQ, m + n, rfl⟩
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact B₀.add_mem ih1 ih2
        | smul c _ _ ih => rw [mul_smul_comm]; exact B₀.smul_mem c ih
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact B₀.add_mem (ih1 b hb) (ih2 b hb)
    | smul c _ _ ih => rw [smul_mul_assoc]; exact B₀.smul_mem c (ih b hb)
  let B₁ : Subalgebra ℝ C(K, ℝ) :=
    { carrier := { h : C(K, ℝ) | ∃ b ∈ B₀, ∃ c : ℝ, h = b + ContinuousMap.const K c }
      zero_mem' := ⟨0, B₀.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨b₁, hb₁, c₁, rfl⟩ ⟨b₂, hb₂, c₂, rfl⟩
        refine ⟨b₁ + b₂, B₀.add_mem hb₁ hb₂, c₁ + c₂, ?_⟩
        ext x
        simp only [add_apply, ContinuousMap.const_apply]
        ring
      one_mem' := ⟨0, B₀.zero_mem, 1, by ext x; simp⟩
      mul_mem' := by
        rintro _ _ ⟨b₁, hb₁, c₁, rfl⟩ ⟨b₂, hb₂, c₂, rfl⟩
        refine ⟨b₁ * b₂ + c₂ • b₁ + c₁ • b₂,
          B₀.add_mem (B₀.add_mem (hB₀_mul b₁ hb₁ b₂ hb₂) (B₀.smul_mem c₂ hb₁))
            (B₀.smul_mem c₁ hb₂),
          c₁ * c₂, ?_⟩
        ext x
        simp only [add_apply, mul_apply, smul_apply,
          ContinuousMap.const_apply, smul_eq_mul]
        ring
      algebraMap_mem' := fun r ↦
        ⟨0, B₀.zero_mem, r, by ext x; simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hB₀_mem_B₁ : ∀ b ∈ B₀, b ∈ B₁ := fun b hb ↦ ⟨b, hb, 0, by simp⟩
  have hsep_pair : ∀ x y : K, x ≠ y → (x : ℝ) ∉ algebraicKernel K →
      ∃ b ∈ B₀, b x ≠ b y := by
    intro x y hxy hx_not
    have hx_ex : ∃ P ∈ smallIntPolys K, Polynomial.aeval (x : ℝ) P ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_not ⟨x.property, h⟩
    obtain ⟨P, hP, hPx⟩ := hx_ex
    by_cases hsq : (Polynomial.aeval (x : ℝ) P) ^ 2 = (Polynomial.aeval (y : ℝ) P) ^ 2
    · refine ⟨hzGen K P 1, Submodule.subset_span ⟨P, hP, 1, rfl⟩, ?_⟩
      simp only [hzGen, ContinuousMap.coe_mk, pow_one, ne_eq]
      rw [← hsq]
      intro heq
      have hsq_pos : (Polynomial.aeval (x : ℝ) P) ^ 2 ≠ 0 := pow_ne_zero 2 hPx
      exact hxy (Subtype.ext (mul_left_cancel₀ hsq_pos heq))
    · refine ⟨hzGen K P 0, Submodule.subset_span ⟨P, hP, 0, rfl⟩, ?_⟩
      simpa [hzGen] using hsq
  by_cases hJ0 : (algebraicKernel K).Nonempty
  · let s : Setoid K :=
      { r := fun x y ↦ x = y ∨ ((x : ℝ) ∈ algebraicKernel K ∧ (y : ℝ) ∈ algebraicKernel K)
        iseqv :=
          ⟨fun _ ↦ Or.inl rfl,
            by rintro _ _ (rfl | ⟨h1, h2⟩); exacts [Or.inl rfl, Or.inr ⟨h2, h1⟩],
            by
              rintro _ _ _ (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨h3, h4⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h4⟩⟩ }
    let K₀ := Quotient s
    let π : C(K, K₀) := ⟨Quotient.mk s, continuous_quotient_mk'⟩
    let Bq : Subalgebra ℝ C(K₀, ℝ) := B₁.comap (ContinuousMap.compRightAlgHom ℝ ℝ π)
    have hf_resp : ∀ x y : K, s x y → fK x = fK y := by
      rintro x y (rfl | ⟨hx, hy⟩)
      · rfl
      · change f x = f y
        rw [hf0 _ hx, hf0 _ hy]
    let f₀ : C(K₀, ℝ) :=
      ⟨Quotient.lift fK hf_resp, fK.continuous.quotient_lift hf_resp⟩
    have hBq_sep : Bq.SeparatesPoints := by
      intro u v huv
      obtain ⟨x, rfl⟩ := Quotient.exists_rep u
      obtain ⟨y, rfl⟩ := Quotient.exists_rep v
      have hne_s : ¬ s x y := fun hs ↦ huv (Quotient.sound hs)
      have hne_xy : x ≠ y := fun h ↦ hne_s (Or.inl h)
      have hnot_both : ¬ ((x : ℝ) ∈ algebraicKernel K ∧ (y : ℝ) ∈ algebraicKernel K) :=
        fun h ↦ hne_s (Or.inr h)
      have hb_ex : ∃ b ∈ B₀, b x ≠ b y := by
        by_cases hxJ : (x : ℝ) ∈ algebraicKernel K
        · have hyJ : (y : ℝ) ∉ algebraicKernel K := fun hy ↦ hnot_both ⟨hxJ, hy⟩
          obtain ⟨b, hb, hne⟩ := hsep_pair y x hne_xy.symm hyJ
          exact ⟨b, hb, hne.symm⟩
        · exact hsep_pair x y hne_xy hxJ
      obtain ⟨b, hb, hne⟩ := hb_ex
      have hb_resp : ∀ a c : K, s a c → b a = b c := by
        rintro a c (rfl | ⟨ha, hc⟩)
        · rfl
        · rw [hB₀_vanish b hb a ha, hB₀_vanish b hb c hc]
      let b₀ : C(K₀, ℝ) := ⟨Quotient.lift b hb_resp, b.continuous.quotient_lift hb_resp⟩
      have hb₀_mem : b₀ ∈ Bq := by
        change ContinuousMap.compRightAlgHom ℝ ℝ π b₀ ∈ B₁
        have heq_b : ContinuousMap.compRightAlgHom ℝ ℝ π b₀ = b := by
          ext z
          rfl
        rw [heq_b]
        exact hB₀_mem_B₁ b hb
      exact ⟨b₀, ⟨b₀, hb₀_mem, rfl⟩, by simpa [b₀] using hne⟩
    obtain ⟨⟨g₀, hg₀⟩, happrox⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints Bq hBq_sep
        (f₀ : K₀ → ℝ) f₀.continuous (ε / 4) (by positivity)
    have hg₀_mem : ContinuousMap.compRightAlgHom ℝ ℝ π g₀ ∈ B₁ := hg₀
    rcases hg₀_mem with ⟨b, hb, c, hbc⟩
    obtain ⟨z₀, hz₀⟩ := hJ0
    have hz₀_K : z₀ ∈ K := algebraicKernel_subset K hz₀
    have hc_lt : |c| < ε / 4 := by
      have h1 := happrox (Quotient.mk s ⟨z₀, hz₀_K⟩)
      have hbc_z : g₀ (π ⟨z₀, hz₀_K⟩) = b ⟨z₀, hz₀_K⟩ + c := by
        have := congrArg (fun φ : C(K, ℝ) ↦ φ ⟨z₀, hz₀_K⟩) hbc
        simpa [ContinuousMap.compRightAlgHom] using this
      have hb0 : b ⟨z₀, hz₀_K⟩ = 0 := hB₀_vanish b hb ⟨z₀, hz₀_K⟩ hz₀
      have hf0z : f₀ (Quotient.mk s ⟨z₀, hz₀_K⟩) = 0 := by
        change f z₀ = 0
        exact hf0 z₀ hz₀
      change |g₀ (π ⟨z₀, hz₀_K⟩) - f₀ (Quotient.mk s ⟨z₀, hz₀_K⟩)| < ε / 4 at h1
      rw [hbc_z, hb0, hf0z, zero_add, sub_zero] at h1
      exact h1
    obtain ⟨P, hP⟩ := (hB₀_approx b hb 1) (ε / 2) (half_pos hε)
    refine ⟨P, fun x hx ↦ ?_⟩
    have hbc_x : g₀ (π ⟨x, hx⟩) = b ⟨x, hx⟩ + c := by
      have := congrArg (fun φ : C(K, ℝ) ↦ φ ⟨x, hx⟩) hbc
      simpa [ContinuousMap.compRightAlgHom] using this
    have hx_near : |b ⟨x, hx⟩ + c - f x| < ε / 4 := by
      have h1 := happrox (Quotient.mk s ⟨x, hx⟩)
      change |g₀ (π ⟨x, hx⟩) - f₀ (Quotient.mk s ⟨x, hx⟩)| < ε / 4 at h1
      have hfx : f₀ (Quotient.mk s ⟨x, hx⟩) = f x := rfl
      rw [hbc_x, hfx] at h1
      exact h1
    have hPx := hP ⟨x, hx⟩
    simp only [one_smul] at hPx
    calc |Polynomial.aeval x P - f x|
        ≤ |Polynomial.aeval x P - b ⟨x, hx⟩| + |b ⟨x, hx⟩ - f x| := abs_sub_le _ _ _
      _ ≤ |Polynomial.aeval x P - b ⟨x, hx⟩| +
            (|b ⟨x, hx⟩ + c - f x| + |c|) := by
          gcongr
          calc |b ⟨x, hx⟩ - f x| = |(b ⟨x, hx⟩ + c - f x) - c| := by ring_nf
            _ ≤ |b ⟨x, hx⟩ + c - f x| + |c| := abs_sub _ _
      _ < ε / 2 + (ε / 4 + ε / 4) := by linarith
      _ = ε := by ring
  · rw [not_nonempty_iff_eq_empty] at hJ0
    have hcover : ∀ x : K, ∃ P ∈ smallIntPolys K, (Polynomial.aeval (x : ℝ) P) ^ 2 > 0 := by
      intro x
      have hx_not : (x : ℝ) ∉ algebraicKernel K := by simp [hJ0]
      by_contra h
      push Not at h
      refine hx_not ⟨x.property, fun P hP ↦ ?_⟩
      have hle := h P hP
      have hsq0 : (Polynomial.aeval (x : ℝ) P) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    choose Px hPx_mem hPx_pos using hcover
    let U : K → Set K := fun x ↦ { y : K | 0 < (Polynomial.aeval (y : ℝ) (Px x)) ^ 2 }
    have hU_open : ∀ x : K, IsOpen (U x) := fun x ↦
      isOpen_lt continuous_const (((continuous_aeval_int (Px x)).comp continuous_subtypeVal).pow 2)
    have hU_cover : (⋃ x : K, U x) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨y, hPx_pos y⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun y _ ↦ by
      have : y ∈ ⋃ x : K, U x := hU_cover ▸ Set.mem_univ y
      simpa using this)
    let h₀ : C(K, ℝ) := ∑ x ∈ t, hzGen K (Px x) 0
    have hh₀_mem : h₀ ∈ B₀ := B₀.sum_mem fun x _ ↦
      Submodule.subset_span ⟨Px x, hPx_mem x, 0, rfl⟩
    have hh₀_pos : ∀ y : K, 0 < h₀ y := fun y ↦ by
      have hy_cov : y ∈ ⋃ x ∈ t, U x := ht (Set.mem_univ y)
      simp only [Set.mem_iUnion, exists_prop] at hy_cov
      obtain ⟨x₀, hx₀t, hx₀y⟩ := hy_cov
      have hsum_pos : 0 < ∑ x ∈ t, (Polynomial.aeval (y : ℝ) (Px x)) ^ 2 :=
        Finset.sum_pos' (fun x _ ↦ sq_nonneg _) ⟨x₀, hx₀t, hx₀y⟩
      simpa [h₀, hzGen] using hsum_pos
    obtain ⟨y_min, _, hy_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      h₀.continuous.continuousOn
    obtain ⟨y_max, _, hy_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      h₀.continuous.continuousOn
    let c₀ : ℝ := h₀ y_min
    let M₀ : ℝ := h₀ y_max
    have hc₀_pos : 0 < c₀ := hh₀_pos y_min
    have hc₀_le_M₀ : c₀ ≤ M₀ := hy_min (Set.mem_univ y_max)
    have hh₀_range : ∀ y : K, h₀ y ∈ Set.Icc c₀ M₀ := fun y ↦
      ⟨hy_min (Set.mem_univ y), hy_max (Set.mem_univ y)⟩
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hc₀_pos hc₀_le_M₀
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc c₀ M₀) :=
      continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hc₀_pos ht.1)
    have hB₁_sep : B₁.SeparatesPoints := by
      intro x y hxy
      obtain ⟨b, hb, hne⟩ := hsep_pair x y hxy (by simp [hJ0])
      exact ⟨b, ⟨b, hB₀_mem_B₁ b hb, rfl⟩, hne⟩
    obtain ⟨⟨g, hg⟩, happrox⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints B₁ hB₁_sep
        (fK : K → ℝ) fK.continuous (ε / 4) (by positivity)
    rcases hg with ⟨b, hb, c, rfl⟩
    have hconst_approx : approxByInt (ContinuousMap.const K c) := by
      intro δ hδ
      by_cases hc0 : c = 0
      · subst hc0
        simpa using approxByInt_zero K δ hδ
      · let η : ℝ := δ / (2 * |c| * M₀)
        have hη_pos : 0 < η := by positivity
        obtain ⟨W, hW⟩ := exists_polynomial_near_of_continuousOn c₀ M₀ (fun t : ℝ ↦ t⁻¹)
          hinv_cont η hη_pos
        have hW_mem : ∀ (q : ℝ[X]), h₀ * (⟨fun y : K ↦ q.eval (h₀ y), by fun_prop⟩ : C(K, ℝ)) ∈
            B₀ := by
          intro q
          induction q using Polynomial.induction_on' with
          | add p q ihp ihq =>
              have heq : (⟨fun y : K ↦ (p + q).eval (h₀ y), by fun_prop⟩ : C(K, ℝ)) =
                  ⟨fun y : K ↦ p.eval (h₀ y), by fun_prop⟩ +
                  ⟨fun y : K ↦ q.eval (h₀ y), by fun_prop⟩ := by ext y; simp
              rw [heq, mul_add]
              exact B₀.add_mem ihp ihq
          | monomial m a =>
              have hpow : ∀ k : ℕ, h₀ * (h₀ ^ k) ∈ B₀ := fun k ↦ by
                induction k with
                | zero => simpa using hh₀_mem
                | succ k ih =>
                    have : h₀ * h₀ ^ (k + 1) = (h₀ * h₀ ^ k) * h₀ := by ring
                    rw [this]
                    exact hB₀_mul _ ih _ hh₀_mem
              have heq : h₀ * (⟨fun y : K ↦ (monomial m a).eval (h₀ y), by fun_prop⟩ : C(K, ℝ)) =
                  a • (h₀ * h₀ ^ m) := by
                ext y
                simp only [mul_apply, ContinuousMap.coe_mk, eval_monomial,
                  smul_apply, pow_apply, smul_eq_mul]
                ring
              rw [heq]
              exact B₀.smul_mem a (hpow m)
        let gW : C(K, ℝ) := c • (h₀ * ⟨fun y : K ↦ W.eval (h₀ y), by fun_prop⟩)
        have hgW_mem : gW ∈ B₀ := B₀.smul_mem c (hW_mem W)
        have hgW_near : ∀ y : K, |gW y - ContinuousMap.const K c y| < δ / 2 := fun y ↦ by
          have hy_mem := hh₀_range y
          have hy_pos : 0 < h₀ y := hh₀_pos y
          have hy_le : h₀ y ≤ M₀ := hy_mem.2
          have hWy := hW (h₀ y) hy_mem
          have hdiff : gW y - ContinuousMap.const K c y =
              c * h₀ y * (W.eval (h₀ y) - (h₀ y)⁻¹) := by
            simp only [gW, smul_apply, mul_apply, ContinuousMap.coe_mk,
              ContinuousMap.const_apply, smul_eq_mul]
            field_simp [hy_pos.ne']
          rw [hdiff, abs_mul, abs_mul, abs_of_pos hy_pos]
          calc |c| * h₀ y * |W.eval (h₀ y) - (h₀ y)⁻¹|
              ≤ |c| * M₀ * |W.eval (h₀ y) - (h₀ y)⁻¹| := by gcongr
            _ < |c| * M₀ * η := mul_lt_mul_of_pos_left hWy (by positivity)
            _ = δ / 2 := by
                simp only [η]
                field_simp [abs_ne_zero.mpr hc0, hM₀_pos.ne']
        obtain ⟨P, hP⟩ := (hB₀_approx gW hgW_mem 1) (δ / 2) (half_pos hδ)
        refine ⟨P, fun y ↦ ?_⟩
        have hPy := hP y
        simp only [one_smul] at hPy
        calc |Polynomial.aeval (y : ℝ) P - ContinuousMap.const K c y|
            ≤ |Polynomial.aeval (y : ℝ) P - gW y| + |gW y - ContinuousMap.const K c y| :=
              abs_sub_le _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hPy (hgW_near y)
          _ = δ := add_halves δ
    obtain ⟨P, hP⟩ := approxByInt_add (by simpa using hB₀_approx b hb 1) hconst_approx (ε / 2)
      (half_pos hε)
    refine ⟨P, fun x hx ↦ ?_⟩
    have h1 := hP ⟨x, hx⟩
    have h2 := happrox ⟨x, hx⟩
    simp only [Real.norm_eq_abs] at h2
    calc |Polynomial.aeval x P - f x|
        ≤ |Polynomial.aeval x P - (b + ContinuousMap.const K c) ⟨x, hx⟩| +
            |(b + ContinuousMap.const K c) ⟨x, hx⟩ - f x| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 4 := add_lt_add h1 h2
      _ < ε := by linarith

/-- Sequence form of the Hewitt–Zuckerman approximation lemma on `algebraicKernel K`. -/
theorem exists_intPoly_tendsto_of_vanish_algebraicKernel {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) (hf0 : ∀ x ∈ algebraicKernel K, f x = 0) :
    ∃ P : ℕ → ℤ[X],
      TendstoUniformlyOn (fun n x ↦ Polynomial.aeval x (P n)) f atTop K :=
  tendstoUniformlyOn_of_forall_near fun _ hε ↦
    exists_intPoly_near_of_vanish_algebraicKernel hK hf hf0 hε

/-- Bundled continuous-map closure form of Hewitt–Zuckerman approximation on `algebraicKernel K`.
-/
theorem mem_closure_intPolys_of_vanish_algebraicKernel {K : Set ℝ} (hK : IsCompact K)
    (f : C(K, ℝ)) (hf0 : ∀ x : K, (x : ℝ) ∈ algebraicKernel K → f x = 0) :
    f ∈ closure (intPolyFunctions K : Set C(K, ℝ)) := by
  classical
  let extf : ℝ → ℝ := fun x ↦ if h : x ∈ K then f ⟨x, h⟩ else 0
  have hextf : ContinuousOn extf K :=
    continuousOn_iff_continuous_domRestrict.mpr
      (f.continuous.congr fun x ↦ by simp [Set.domRestrict_apply, extf, x.property])
  have hextf0 : ∀ x ∈ algebraicKernel K, extf x = 0 := fun x hx ↦ by
    have hxK : x ∈ K := algebraicKernel_subset K hx
    simpa [extf, hxK] using hf0 ⟨x, hxK⟩ hx
  obtain ⟨_, hP⟩ := exists_intPoly_tendsto_of_vanish_algebraicKernel hK hextf hextf0
  exact mem_closure_intPolyFunctions_of_tendstoUniformlyOn hK f
    (fun x hx ↦ by simp [extf, hx]) hP

end HewittZuckerman

/-! ### 3. Conjugate Norm Integrality and Fekete's Inclusion -/

section ConjugateNorm

private noncomputable def prodPolynomial (σ : Type*) [Fintype σ] {R : Type*} [CommRing R]
    (p : R[X]) : MvPolynomial.symmetricSubalgebra σ R :=
  ⟨∏ i : σ, Polynomial.aeval (MvPolynomial.X i) p, fun e ↦ by
    simp_rw [map_prod, MvPolynomial.rename_eq_aeval, ← Polynomial.aeval_algHom_apply,
      MvPolynomial.aeval_X, (· ∘ ·)]
    rw [← Equiv.prod_comp e (fun i ↦ Polynomial.aeval (MvPolynomial.X i) p)]⟩

private lemma coe_prodPolynomial (σ : Type*) [Fintype σ] {R : Type*} [CommRing R] (p : R[X]) :
    (prodPolynomial σ p : MvPolynomial σ R) = ∏ i : σ, Polynomial.aeval (MvPolynomial.X i) p :=
  rfl

private lemma aevalMultiset_prodPolynomial {σ R S : Type*} [Fintype σ] [CommRing R]
    [CommSemiring S] [Algebra R S] {m : Multiset S} {p : R[X]}
    (hm : Multiset.card m = Fintype.card σ) :
    MvPolynomial.symmetricSubalgebra.aevalMultiset σ R m (prodPolynomial σ p) =
      (m.map (fun x ↦ Polynomial.aeval x p)).prod := by
  classical
  conv_lhs => rw [← Multiset.map_univ_coe m]
  rw [MvPolynomial.symmetricSubalgebra.aevalMultiset_map_of_card_eq _ _ (by simpa using hm.symm),
    coe_prodPolynomial, map_prod]
  simp_rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Function.comp_apply]
  rw [Equiv.prod_comp _ (fun x : m.ToType ↦ p.aeval x.1), Finset.prod_eq_multiset_prod,
    ← Function.comp_def (fun x ↦ p.aeval x) (fun x : m.ToType ↦ x.1), ← Multiset.map_map,
    Multiset.map_univ_coe]

/-- **Integrality of conjugate norms**: for any monic integer polynomial `Q` and any `P : ℤ[X]`,
the product of `P(α)` over the complex roots `α` of `Q` (counted with multiplicity) is an integer.
-/
theorem prod_aroots_aeval_mem_range_int {Q : ℤ[X]} (hQ : Q.Monic) (P : ℤ[X]) :
    ((Q.aroots ℂ).map (fun z ↦ Polynomial.aeval z P)).prod ∈ Set.range (Int.cast : ℤ → ℂ) := by
  have hsplit : (Q.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hmem := MvPolynomial.symmetricSubalgebra.aevalMultiset_map_aroots_mem_range_algebraMap
    (σ := Fin (Q.aroots ℂ).card) (R := ℤ) (S := ℤ) (A := ℂ)
    (p := prodPolynomial (Fin (Q.aroots ℂ).card) P) hsplit
  have hlc : ((Q.aroots ℂ).map (Q.leadingCoeff • ·)) = Q.aroots ℂ := by
    simp [hQ.leadingCoeff]
  rw [hlc, aevalMultiset_prodPolynomial (by simp)] at hmem
  simpa using hmem

/-- If `Q : ℤ[X]` is monic and irreducible over `ℚ`, and `P : ℤ[X]` shares a root `x₀ : ℂ` with
`Q`, then `Q` divides `P` in `ℤ[X]` and `P` vanishes at every complex root of `Q`. -/
theorem dvd_of_irreducible_of_aeval_eq_zero {Q P : ℤ[X]} (hQ_mon : Q.Monic)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ))) {x₀ : ℂ}
    (hx₀_Q : Polynomial.aeval x₀ Q = 0) (hx₀_P : Polynomial.aeval x₀ P = 0) :
    Q ∣ P ∧ ∀ z : ℂ, Polynomial.aeval z Q = 0 → Polynomial.aeval z P = 0 := by
  have hcast_q : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
  have hQ_rat_mon : (Q.map (Int.castRingHom ℚ)).Monic := hQ_mon.map _
  have hQ_rat_root : Polynomial.aeval x₀ (Q.map (Int.castRingHom ℚ)) = 0 := by
    rw [hcast_q, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    simpa [aeval_def] using hx₀_Q
  have hmin : Q.map (Int.castRingHom ℚ) = minpoly ℚ x₀ :=
    minpoly.eq_of_irreducible_of_monic hQ_irr hQ_rat_root hQ_rat_mon
  have hP_rat_root : Polynomial.aeval x₀ (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [hcast_q, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    simpa [aeval_def] using hx₀_P
  have hdvd_rat : Q.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    rw [hmin]
    exact minpoly.dvd ℚ x₀ hP_rat_root
  have hdvd : Q ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hQ_mon.isPrimitive).mpr hdvd_rat
  refine ⟨hdvd, fun z hz ↦ ?_⟩
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz

private lemma multiset_prod_lt_one {m : Multiset ℝ} (hm : m ≠ 0)
    (hmem : ∀ x ∈ m, 0 ≤ x ∧ x < 1) : m.prod < 1 := by
  induction m using Multiset.induction_on with
  | empty => exact False.elim (hm rfl)
  | cons a s ih =>
      have ha : 0 ≤ a ∧ a < 1 := hmem a (Multiset.mem_cons_self a s)
      by_cases hs : s = 0
      · subst hs
        simpa using ha.2
      · have hs_lt : s.prod < 1 := ih hs fun x hx ↦ hmem x (Multiset.mem_cons_of_mem hx)
        have hs_nn : 0 ≤ s.prod :=
          Multiset.prod_nonneg fun x hx ↦ (hmem x (Multiset.mem_cons_of_mem hx)).1
        rw [Multiset.prod_cons]
        nlinarith [ha.1, ha.2, hs_nn, hs_lt]

/-- **Fekete's inclusion** `J(K, ℤ) ⊆ J_0(K, ℤ)`: on any compact set `K : Set ℝ`, every
conjugate-closed algebraic integer in `K` is annihilated by every small integer polynomial. -/
theorem conjugateClosedIntegers_subset_algebraicKernel {K : Set ℝ} (hK : IsCompact K) :
    conjugateClosedIntegers K ⊆ algebraicKernel K := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  rintro x₀ ⟨hx₀K, hx₀_int, hconj⟩
  refine ⟨hx₀K, fun P hP ↦ ?_⟩
  let Q : ℤ[X] := minpoly ℤ x₀
  have hQ_mon : Q.Monic := minpoly.monic hx₀_int
  have hQ_rat : Q.map (algebraMap ℤ ℚ) = minpoly ℚ x₀ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx₀_int).symm
  have hx₀_rat : IsIntegral ℚ x₀ := hx₀_int.tower_top
  have hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
    have hcast_q : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
    rw [hcast_q, hQ_rat]
    exact minpoly.irreducible hx₀_rat
  have hsplit : (Q.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hdeg_pos : 0 < Q.natDegree := by
    have h1 : 0 < (minpoly ℚ x₀).natDegree := minpoly.natDegree_pos hx₀_rat
    rw [← hQ_rat, natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ)) Q] at h1
    exact h1
  have hcard : (Q.aroots ℂ).card = Q.natDegree := by
    rw [Polynomial.aroots_def, hsplit.natDegree_eq_card_roots.symm,
      natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) Q]
  have hne_roots : Q.aroots ℂ ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨n, hn⟩ := prod_aroots_aeval_mem_range_int hQ_mon P
  have hQ_c_ne : Q.map (algebraMap ℤ ℂ) ≠ 0 := (hQ_mon.map (algebraMap ℤ ℂ)).ne_zero
  have hlt_one : ∀ z ∈ Q.aroots ℂ, ‖Polynomial.aeval z P‖ < 1 := by
    intro z hz
    have hQz : Polynomial.aeval z Q = 0 := by
      rw [Polynomial.aroots_def, mem_roots hQ_c_ne, IsRoot.def, eval_map] at hz
      simpa [aeval_def] using hz
    have hmin_z : Polynomial.aeval z (minpoly ℚ x₀) = 0 := by
      rw [← hQ_rat, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
      simpa [aeval_def] using hQz
    obtain ⟨y, hyK, hyz⟩ := hconj z hmin_z
    have hy_lt : |Polynomial.aeval y P| < 1 :=
      (mem_smallIntPolys_iff_forall_abs_eval_lt hK).mp hP y hyK
    have heq : ‖Polynomial.aeval z P‖ = |Polynomial.aeval y P| := by
      rw [← hyz]
      have hcast : Polynomial.aeval (y : ℂ) P = ((Polynomial.aeval y P : ℝ) : ℂ) := by
        rw [aeval_def, aeval_def]
        change P.eval₂ (Int.castRingHom ℂ) (Complex.ofRealHom y) =
          Complex.ofRealHom (P.eval₂ (Int.castRingHom ℝ) y)
        rw [Polynomial.hom_eval₂ P (Int.castRingHom ℝ) Complex.ofRealHom y,
          RingHom.ext_int (Complex.ofRealHom.comp (Int.castRingHom ℝ)) (Int.castRingHom ℂ)]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact heq ▸ hy_lt
  have hnorm_prod : |(n : ℝ)| < 1 := by
    have h1 : |(n : ℝ)| = ‖(n : ℂ)‖ := by simp
    rw [h1, hn, Multiset.norm_prod, Multiset.map_map]
    refine multiset_prod_lt_one (by simpa using hne_roots) fun r hr ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact ⟨norm_nonneg _, hlt_one z hz⟩
  have hn0 : n = 0 := by
    have h1 : |n| < (1 : ℤ) := by exact_mod_cast hnorm_prod
    exact Int.abs_lt_one_iff.mp h1
  have hprod0 : ((Q.aroots ℂ).map (fun z ↦ Polynomial.aeval z P)).prod = 0 := by
    rw [← hn, hn0, Int.cast_zero]
  obtain ⟨z, hz_mem, hzP⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  have hzQ : Polynomial.aeval z Q = 0 := by
    rw [Polynomial.aroots_def, mem_roots hQ_c_ne, IsRoot.def, eval_map] at hz_mem
    simpa [aeval_def] using hz_mem
  have hdvd : Q ∣ P := (dvd_of_irreducible_of_aeval_eq_zero hQ_mon hQ_irr hzQ hzP).1
  exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval ℤ x₀)

end ConjugateNorm

end Polynomial
