module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Cardinality-Bounded Convex Hulls and Maurey's Approximate Carathéodory Theorem

This module develops the theory of $k$-term (cardinality-bounded) convex hulls
`Convex.boundedConvexHull` over ordered semirings and proves Maurey's dimension-free empirical
Approximate Carathéodory Theorem in arbitrary (not necessarily finite-dimensional) real inner
product spaces:

1. **Cardinality-bounded convex hulls (`Convex.boundedConvexHull`)**: for any module $E$ over a
   partially ordered semiring $R$, integer $k \ge 0$, and subset $P \subseteq E$,
   `Convex.boundedConvexHull R k P` consists of all combinations $\sum_{i=1}^m w_i z_i$ with
   $m \le k$, $w_i \ge 0$, $\sum_i w_i = 1$, and $z_i \in P$. We establish degenerate, singleton,
   and nonemptiness laws, joint monotonicity in $(k, P)$, commutation with $R$-linear maps,
   containment of unweighted empirical $k$-averages, exhaustion of `convexHull R P` as $k$ varies,
   and exact Carathéodory stabilization at $k = \dim_R E + 1$ in finite dimension.
2. **Maurey's empirical Approximate Carathéodory Theorem**: in any real inner product space $E$
   and bounded subset $P \subseteq E$, averaging
   $\bigl\|a - \frac{1}{k}\sum_{r=1}^k z_{\omega_r}\bigr\|^2$ under the product measure
   $\prod_{r=1}^k p_{\omega_r}$ yields the exact empirical variance identity
   $\frac{1}{k}\sum_i p_i \|z_i - a\|^2 = \frac{1}{2k}\sum_{i,j} p_i p_j \|z_i - z_j\|^2
   \le \frac{\mathrm{diam}(P)^2}{2k}\bigl(1 - \sum_i p_i^2\bigr)$, which is strictly less than
   $\frac{\mathrm{diam}(P)^2}{2k}$ whenever $a \in \mathrm{conv}(P) \setminus P$. This yields
   unweighted $k_0$-averages within distance $< \varepsilon$ of $a$ for
   $k_0 = \max\bigl(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil\bigr)$, and in
   $\mathrm{conv}_k(P)$ for $k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil$ whenever
   $\mathrm{diam}(P) > 0$.
3. **Diameter-zero sharpness and simplex witness**: singletons $P = \{x_0\}$ refute the unguarded
   ceiling $k = \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil = 0$ so that
   $\mathrm{diam}(P) > 0$ is both necessary and sufficient on bounded nonempty sets, while the
   standard simplex vertex set in `EuclideanSpace ℝ (Fin 4)` exhibits a point
   $a \in \mathrm{conv}(P) \setminus \mathrm{conv}_3(P)$ approximated within $3/5$ by a $3$-term
   convex combination at ceiling $k = 3 < 4$.

## Main declarations

- `Convex.boundedConvexHull`, `Convex.boundedConvexHull_def`, `Convex.mem_boundedConvexHull_iff`:
  definition and membership characterization of the $k$-term convex hull.
- `Convex.boundedConvexHull_zero`, `Convex.boundedConvexHull_empty`,
  `Convex.subset_boundedConvexHull_of_one_le`, `Convex.boundedConvexHull_one`,
  `Convex.boundedConvexHull_singleton`, `Convex.boundedConvexHull_nonempty_iff`: degenerate,
  singleton, and nonemptiness laws.
- `Convex.boundedConvexHull_mono_left`, `Convex.boundedConvexHull_mono_right`,
  `Convex.boundedConvexHull_mono`, `Convex.image_boundedConvexHull`,
  `Convex.inv_natCast_smul_sum_mem_boundedConvexHull`: monotonicity, linear-map images, and
  unweighted empirical $k$-averages.
- `Convex.boundedConvexHull_subset_convexHull`, `Convex.iUnion_boundedConvexHull_eq_convexHull`,
  `Convex.biUnion_one_le_boundedConvexHull_eq_convexHull`,
  `Convex.boundedConvexHull_finrank_add_one_eq_convexHull`: comparison with `convexHull` and
  exact Carathéodory stabilization in finite dimension.
- `Convex.sum_prod_mul_norm_sub_empirical_sq`, `Convex.sum_prod_mul_norm_sub_empirical_sq_le`,
  `Convex.exists_fin_empirical_norm_sub_sq_le`, `Convex.exists_fin_empirical_norm_sub_sq_lt`,
  `Convex.exists_fin_empirical_max_one_norm_sub_lt`,
  `Convex.exists_mem_boundedConvexHull_max_one_norm_sub_lt`,
  `Convex.exists_mem_boundedConvexHull_norm_sub_lt_of_diam_pos`: Maurey's empirical variance
  identities and dimension-free Approximate Carathéodory theorems.
- `Convex.not_exists_mem_boundedConvexHull_ceil_singleton`,
  `Convex.forall_exists_mem_boundedConvexHull_ceil_iff`,
  `Convex.exists_approxCaratheodory_simplex_witness`: singleton diameter-zero sharpness,
  positive-diameter equivalence, and explicit sub-Carathéodory simplex witness in $\mathbb{R}^4$.

## References

* Paria Abbasi, Andreas Klingler, Tim Netzer, *Approximate Completely Positive Semidefinite
  Factorizations and Their Ranks*, arXiv:2012.06471 (2020) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Cardinality-Bounded Convex Hulls over Ordered Semirings and Fields -/

section OrderedSemiring

variable {R E F : Type*} [Semiring R] [PartialOrder R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]

variable (R) in
/-- The $k$-term (cardinality-bounded) convex hull $\mathrm{conv}_{R, k}(P)$ of a subset
$P \subseteq E$ over a partially ordered semiring $R$: the set of all points representable as
$\sum_{i=1}^m w_i z_i$ for some $m \le k$, nonnegative weights $w_i \ge 0$ summing to $1$, and
points $z_i \in P$. -/
def boundedConvexHull (k : ℕ) (P : Set E) : Set E :=
  {a : E | ∃ (m : ℕ) (_ : m ≤ k) (w : Fin m → R) (z : Fin m → E),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ P) ∧ ∑ i, w i • z i = a}

variable (R) in
/-- Definitional unfolding of `Convex.boundedConvexHull`. -/
theorem boundedConvexHull_def (k : ℕ) (P : Set E) :
    boundedConvexHull R k P =
      {a : E | ∃ (m : ℕ) (_ : m ≤ k) (w : Fin m → R) (z : Fin m → E),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ P) ∧ ∑ i, w i • z i = a} := by
  rfl

/-- Membership characterization for `Convex.boundedConvexHull`. -/
@[simp, grind =]
theorem mem_boundedConvexHull_iff {k : ℕ} {P : Set E} {a : E} :
    a ∈ boundedConvexHull R k P ↔
      ∃ (m : ℕ) (_ : m ≤ k) (w : Fin m → R) (z : Fin m → E),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ P) ∧ ∑ i, w i • z i = a := by
  rfl

/-- Monotonicity of `Convex.boundedConvexHull` in the cardinality bound $k$. -/
theorem boundedConvexHull_mono_left {k₁ k₂ : ℕ} {P : Set E} (hk : k₁ ≤ k₂) :
    boundedConvexHull R k₁ P ⊆ boundedConvexHull R k₂ P := by
  rintro a ⟨m, hmk, w, z, hw₀, hw₁, hz, rfl⟩
  exact ⟨m, hmk.trans hk, w, z, hw₀, hw₁, hz, rfl⟩

/-- Monotonicity of `Convex.boundedConvexHull` in the underlying set $P$. -/
theorem boundedConvexHull_mono_right {k : ℕ} {P₁ P₂ : Set E} (hP : P₁ ⊆ P₂) :
    boundedConvexHull R k P₁ ⊆ boundedConvexHull R k P₂ := by
  rintro a ⟨m, hmk, w, z, hw₀, hw₁, hz, rfl⟩
  exact ⟨m, hmk, w, z, hw₀, hw₁, fun i ↦ hP (hz i), rfl⟩

/-- Joint monotonicity of `Convex.boundedConvexHull` in $(k, P)$. -/
@[gcongr]
theorem boundedConvexHull_mono {k₁ k₂ : ℕ} {P₁ P₂ : Set E} (hk : k₁ ≤ k₂) (hP : P₁ ⊆ P₂) :
    boundedConvexHull R k₁ P₁ ⊆ boundedConvexHull R k₂ P₂ :=
  (boundedConvexHull_mono_left hk).trans (boundedConvexHull_mono_right hP)

/-- Every $R$-linear map commutes with `Convex.boundedConvexHull`. -/
theorem image_boundedConvexHull (f : E →ₗ[R] F) (k : ℕ) (P : Set E) :
    f '' boundedConvexHull R k P = boundedConvexHull R k (f '' P) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨a, ⟨m, hmk, w, z, hw₀, hw₁, hz, rfl⟩, rfl⟩
    refine ⟨m, hmk, w, fun i ↦ f (z i), hw₀, hw₁, fun i ↦ mem_image_of_mem f (hz i), ?_⟩
    simp [map_sum, map_smul]
  · rintro b ⟨m, hmk, w, y, hw₀, hw₁, hy, rfl⟩
    choose z hz hfz using hy
    refine ⟨∑ i, w i • z i, ⟨m, hmk, w, z, hw₀, hw₁, hz, rfl⟩, ?_⟩
    simp [map_sum, map_smul, hfz]

end OrderedSemiring

section NontrivialOrderedSemiring

variable {R E : Type*} [Semiring R] [PartialOrder R] [Nontrivial R] [AddCommMonoid E] [Module R E]

/-- Over a nontrivial ordered semiring, the $0$-term convex hull of any set is empty. -/
@[simp, grind =]
theorem boundedConvexHull_zero (P : Set E) : boundedConvexHull R 0 P = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  obtain ⟨m, hm, w, _, _, hw₁, _, _⟩ := mem_boundedConvexHull_iff.mp ha
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
  simp at hw₁

/-- Over a nontrivial ordered semiring, the $k$-term convex hull of the empty set is empty. -/
@[simp, grind =]
theorem boundedConvexHull_empty (k : ℕ) : boundedConvexHull R k (∅ : Set E) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  obtain ⟨m, _, w, z, _, hw₁, hz, _⟩ := mem_boundedConvexHull_iff.mp ha
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hw₁
  · exact hz ⟨0, hm⟩

end NontrivialOrderedSemiring

section ZeroLEOneOrderedSemiring

variable {R E : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] [AddCommMonoid E]
  [Module R E]

variable (R) in
/-- Every subset $P$ is contained in its $k$-term convex hull for $k \ge 1$ when $0 \le 1$ in
$R$. -/
theorem subset_boundedConvexHull_of_one_le {k : ℕ} (hk : 1 ≤ k) (P : Set E) :
    P ⊆ boundedConvexHull R k P := fun x hx ↦
  ⟨1, hk, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ zero_le_one, by simp, fun _ ↦ hx, by simp⟩

/-- For $k \ge 1$ and $0 \le 1$ in $R$, the $k$-term convex hull of $\{x\}$ equals $\{x\}$. -/
@[simp, grind =]
theorem boundedConvexHull_singleton {k : ℕ} (hk : 1 ≤ k) (x : E) :
    boundedConvexHull R k ({x} : Set E) = {x} := by
  refine Subset.antisymm ?_ (subset_boundedConvexHull_of_one_le R hk {x})
  rintro a ⟨m, _, w, z, _, hw₁, hz, rfl⟩
  have hz_eq : ∀ i, z i = x := fun i ↦ mem_singleton_iff.mp (hz i)
  simp_rw [hz_eq, ← Finset.sum_smul, hw₁, one_smul, mem_singleton_iff]

end ZeroLEOneOrderedSemiring

section ZeroLEOneNontrivialSemiring

variable {R E : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R] [Nontrivial R]
  [AddCommMonoid E] [Module R E]

/-- Over a nontrivial ordered semiring with $0 \le 1$, the $1$-term convex hull of $P$ is $P$. -/
@[simp, grind =]
theorem boundedConvexHull_one (P : Set E) : boundedConvexHull R 1 P = P := by
  refine Subset.antisymm ?_ (subset_boundedConvexHull_of_one_le R le_rfl P)
  rintro a ⟨m, hm, w, z, _, hw₁, hz, rfl⟩
  have hm_ne : m ≠ 0 := by
    rintro rfl
    simp at hw₁
  obtain rfl : m = 1 := Nat.le_antisymm hm (Nat.one_le_iff_ne_zero.mpr hm_ne)
  have hw0 : w 0 = 1 := by simpa using hw₁
  simpa [hw0] using hz 0

/-- Over a nontrivial ordered semiring with $0 \le 1$, $\mathrm{conv}_{R, k}(P)$ is nonempty if and
only if $k \ge 1$ and $P$ is nonempty. -/
theorem boundedConvexHull_nonempty_iff {k : ℕ} {P : Set E} :
    (boundedConvexHull R k P).Nonempty ↔ 1 ≤ k ∧ P.Nonempty := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hk, x, hx⟩ ↦ ⟨x, subset_boundedConvexHull_of_one_le R hk P hx⟩⟩
  obtain ⟨m, hmk, w, z, _, hw₁, hz, _⟩ := mem_boundedConvexHull_iff.mp ha
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    simp at hw₁
  exact ⟨hm_pos.trans_le hmk, z ⟨0, hm_pos⟩, hz ⟨0, hm_pos⟩⟩

end ZeroLEOneNontrivialSemiring

section RealModule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- For $k \ge 1$, the unweighted $k$-average $\frac{1}{k}\sum_{j=1}^k x_j$ of points $x_j \in P$
lies in `Convex.boundedConvexHull ℝ k P`. -/
theorem inv_natCast_smul_sum_mem_boundedConvexHull {k : ℕ} (hk : 1 ≤ k) {P : Set E}
    {x : Fin k → E} (hx : ∀ j, x j ∈ P) :
    (k : ℝ)⁻¹ • ∑ j, x j ∈ boundedConvexHull ℝ k P := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  refine ⟨k, le_rfl, fun _ ↦ (k : ℝ)⁻¹, x, fun _ ↦ by positivity, ?_, hx, ?_⟩
  · simp [hk_ne]
  · rw [Finset.smul_sum]

end RealModule

section OrderedField

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup E]
  [Module R E]

/-- Over a linearly ordered field, every $k$-term convex hull of $P$ is contained in
`convexHull R P`. -/
theorem boundedConvexHull_subset_convexHull {k : ℕ} {P : Set E} :
    boundedConvexHull R k P ⊆ convexHull R P := by
  rintro a ⟨m, _, w, z, hw₀, hw₁, hz, ha⟩
  exact mem_convexHull_of_exists_fintype w z hw₀ hw₁ hz ha

/-- Exhaustion of the convex hull by cardinality-bounded convex hulls over $k \in \mathbb{N}$. -/
theorem iUnion_boundedConvexHull_eq_convexHull (P : Set E) :
    ⋃ k : ℕ, boundedConvexHull R k P = convexHull R P := by
  refine Subset.antisymm (iUnion_subset fun _ ↦ boundedConvexHull_subset_convexHull) fun a ha ↦ ?_
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp ha
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine mem_iUnion.mpr ⟨Fintype.card ι, Fintype.card ι, le_rfl, w ∘ e.symm, z ∘ e.symm,
    fun i ↦ hw₀ (e.symm i), ?_, fun i ↦ hz (e.symm i), ?_⟩
  · exact (Equiv.sum_comp e.symm w).trans hw₁
  · exact Equiv.sum_comp e.symm fun i ↦ w i • z i

/-- Exhaustion of the convex hull by cardinality-bounded convex hulls over $k \ge 1$. -/
theorem biUnion_one_le_boundedConvexHull_eq_convexHull (P : Set E) :
    ⋃ k ≥ 1, boundedConvexHull R k P = convexHull R P := by
  rw [← iUnion_boundedConvexHull_eq_convexHull P]
  refine Subset.antisymm
    (iUnion₂_subset fun k _ ↦ subset_iUnion (fun n ↦ boundedConvexHull R n P) k)
    (iUnion_subset fun k ↦ ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact fun a ha ↦ mem_iUnion₂.mpr ⟨k, hk, ha⟩

/-- **Exact Carathéodory Stabilization**: in a finite-dimensional vector space $E$ over a linearly
ordered field $R$ of dimension $d = \dim_R E$, the $(d + 1)$-term convex hull of any subset
$P \subseteq E$ coincides with the full convex hull `convexHull R P`. -/
theorem boundedConvexHull_finrank_add_one_eq_convexHull [FiniteDimensional R E] (P : Set E) :
    boundedConvexHull R (Module.finrank R E + 1) P = convexHull R P := by
  refine Subset.antisymm boundedConvexHull_subset_convexHull fun a ha ↦ ?_
  obtain ⟨ι, _, z, w, hzP, h_aff, hw_pos, hw_sum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull ha
  have hcard : Fintype.card ι ≤ Module.finrank R E + 1 :=
    h_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, hcard, w ∘ e.symm, z ∘ e.symm, fun i ↦ (hw_pos (e.symm i)).le, ?_,
    fun i ↦ hzP (mem_range_self (e.symm i)), ?_⟩
  · exact (Equiv.sum_comp e.symm w).trans hw_sum
  · exact Equiv.sum_comp e.symm fun i ↦ w i • z i

end OrderedField

/-! ### 2. Maurey's Empirical Approximate Carathéodory Theorem in Inner Product Spaces -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_prod_weights_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp₁ : ∑ i, p i = 1)
    (m : ℕ) : ∑ ω : Fin m → ι, ∏ r, p (ω r) = 1 := by
  have hprod := (Fintype.prod_sum (fun (_ : Fin m) (i : ι) ↦ p i)).symm
  simpa [hp₁] using hprod

private lemma sum_smul_sub_center_eq_zero {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp₁ : ∑ i, p i = 1) {z : ι → E} {a : E} (ha : ∑ i, p i • z i = a) :
    ∑ i, p i • (z i - a) = 0 := by
  simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp₁, ha]

private lemma sum_prod_mul_norm_sum_sub_sq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp₁ : ∑ i, p i = 1) {z : ι → E} {a : E} (ha : ∑ i, p i • z i = a) :
    ∀ m : ℕ, ∑ ω : Fin m → ι, (∏ r, p (ω r)) * ‖∑ r, (z (ω r) - a)‖ ^ 2 =
      (m : ℝ) * ∑ i, p i * ‖z i - a‖ ^ 2
  | 0 => by simp
  | m + 1 => by
    have hmean : ∑ i, p i • (z i - a) = 0 := sum_smul_sub_center_eq_zero hp₁ ha
    have hw_m : ∑ η : Fin m → ι, ∏ r, p (η r) = 1 := sum_prod_weights_eq_one hp₁ m
    have ih := sum_prod_mul_norm_sum_sub_sq hp₁ ha m
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) ↦ ι), Fintype.sum_prod_type]
    have hstep (i : ι) (η : Fin m → ι) :
        (∏ r : Fin (m + 1), p (Fin.cons (α := fun _ ↦ ι) i η r)) *
            ‖∑ r : Fin (m + 1), (z (Fin.cons (α := fun _ ↦ ι) i η r) - a)‖ ^ 2 =
          p i * (∏ r, p (η r)) * ‖z i - a‖ ^ 2 +
            2 * ((∏ r, p (η r)) * (p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫)) +
            p i * ((∏ r, p (η r)) * ‖∑ r, (z (η r) - a)‖ ^ 2) := by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, norm_add_sq_real]
      ring
    simp_rw [Fin.consEquiv_apply, hstep, Finset.sum_add_distrib]
    have hterm1 :
        ∑ i : ι, ∑ η : Fin m → ι, p i * (∏ r, p (η r)) * ‖z i - a‖ ^ 2 =
          ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by
      calc
        ∑ i : ι, ∑ η : Fin m → ι, p i * (∏ r, p (η r)) * ‖z i - a‖ ^ 2
          = ∑ i : ι, (p i * ‖z i - a‖ ^ 2) * ∑ η : Fin m → ι, ∏ r, p (η r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun η _ ↦ by ring
        _ = ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by simp [hw_m]
    have hcross :
        ∑ i : ι, ∑ η : Fin m → ι,
            2 * ((∏ r, p (η r)) * (p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      have hinner : ∑ i : ι, p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫ = 0 := by
        calc
          ∑ i : ι, p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫
            = ∑ i : ι, ⟪p i • (z i - a), ∑ r, (z (η r) - a)⟫ :=
              Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
          _ = ⟪∑ i : ι, p i • (z i - a), ∑ r, (z (η r) - a)⟫ := (sum_inner _ _ _).symm
          _ = 0 := by simp [hmean]
      calc
        ∑ i : ι, 2 * ((∏ r, p (η r)) * (p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫))
          = 2 * (∏ r, p (η r)) * ∑ i : ι, p i * ⟪z i - a, ∑ r, (z (η r) - a)⟫ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [hinner, mul_zero]
    have hterm3 :
        ∑ i : ι, ∑ η : Fin m → ι, p i * ((∏ r, p (η r)) * ‖∑ r, (z (η r) - a)‖ ^ 2) =
          (m : ℝ) * ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by
      calc
        ∑ i : ι, ∑ η : Fin m → ι, p i * ((∏ r, p (η r)) * ‖∑ r, (z (η r) - a)‖ ^ 2)
          = (∑ i : ι, p i) * ∑ η : Fin m → ι, (∏ r, p (η r)) * ‖∑ r, (z (η r) - a)‖ ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (m : ℝ) * ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by rw [hp₁, one_mul, ih]
    rw [hterm1, hcross, hterm3, Nat.cast_add, Nat.cast_one]
    ring

/-- **Maurey's Empirical Variance Identity**: for any convex combination $a = \sum_{i \in \iota}
p_i z_i$ with $\sum_i p_i = 1$ in a real inner product space $E$ and any $k \ge 1$, averaging
$\bigl\|a - \frac{1}{k}\sum_{r=1}^k z_{\omega_r}\bigr\|^2$ against $\prod_{r=1}^k p_{\omega_r}$
equals $\frac{1}{k}\sum_i p_i \|z_i - a\|^2 = \frac{1}{2k}\sum_{i,j} p_i p_j \|z_i - z_j\|^2$. -/
theorem sum_prod_mul_norm_sub_empirical_sq {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {p : ι → ℝ} (hp₁ : ∑ i, p i = 1) {z : ι → E} {a : E} (ha : ∑ i, p i • z i = a) :
    (∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖a - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 =
      (k : ℝ)⁻¹ * ∑ i, p i * ‖z i - a‖ ^ 2) ∧
      (k : ℝ)⁻¹ * ∑ i, p i * ‖z i - a‖ ^ 2 =
        (2 * (k : ℝ))⁻¹ * ∑ i, ∑ j, p i * p j * ‖z i - z j‖ ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  refine ⟨?_, ?_⟩
  · have hrew (ω : Fin k → ι) :
        ‖a - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 = ((k : ℝ)⁻¹) ^ 2 * ‖∑ r, (z (ω r) - a)‖ ^ 2 := by
      have ha_avg : (k : ℝ)⁻¹ • ∑ _ : Fin k, a = a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
      have hvec : a - (k : ℝ)⁻¹ • ∑ r, z (ω r) = -((k : ℝ)⁻¹ • ∑ r, (z (ω r) - a)) := by
        rw [Finset.sum_sub_distrib, smul_sub, ha_avg, neg_sub]
      rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖a - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2
        = ((k : ℝ)⁻¹) ^ 2 * ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖∑ r, (z (ω r) - a)‖ ^ 2 := by
          simp_rw [hrew, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * ∑ i, p i * ‖z i - a‖ ^ 2) := by
          rw [sum_prod_mul_norm_sum_sub_sq hp₁ ha k]
      _ = (k : ℝ)⁻¹ * ∑ i, p i * ‖z i - a‖ ^ 2 := by
          field_simp [hk_ne]
  · have hmean : ∑ i, p i • (z i - a) = 0 := sum_smul_sub_center_eq_zero hp₁ ha
    have hpair : ∑ i, ∑ j, p i * p j * ‖z i - z j‖ ^ 2 = 2 * ∑ i, p i * ‖z i - a‖ ^ 2 := by
      have hexp (i j : ι) :
          p i * p j * ‖z i - z j‖ ^ 2 =
            p i * p j * ‖z i - a‖ ^ 2 - 2 * (p i * p j * ⟪z i - a, z j - a⟫) +
              p i * p j * ‖z j - a‖ ^ 2 := by
        have hsub : z i - z j = (z i - a) - (z j - a) := by abel
        rw [hsub, norm_sub_sq_real]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hleft :
          ∑ i : ι, ∑ j : ι, p i * p j * ‖z i - a‖ ^ 2 = ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by
        calc
          ∑ i : ι, ∑ j : ι, p i * p j * ‖z i - a‖ ^ 2
            = ∑ i : ι, (p i * ‖z i - a‖ ^ 2) * ∑ j : ι, p j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i : ι, p i * ‖z i - a‖ ^ 2 := by simp [hp₁]
      have hright :
          ∑ i : ι, ∑ j : ι, p i * p j * ‖z j - a‖ ^ 2 = ∑ j : ι, p j * ‖z j - a‖ ^ 2 := by
        rw [Finset.sum_comm]
        calc
          ∑ j : ι, ∑ i : ι, p i * p j * ‖z j - a‖ ^ 2
            = ∑ j : ι, (p j * ‖z j - a‖ ^ 2) * ∑ i : ι, p i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ j : ι, p j * ‖z j - a‖ ^ 2 := by simp [hp₁]
      have hmid : ∑ i : ι, ∑ j : ι, 2 * (p i * p j * ⟪z i - a, z j - a⟫) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hinner_j : ∑ j : ι, p j * ⟪z i - a, z j - a⟫ = 0 := by
          calc
            ∑ j : ι, p j * ⟪z i - a, z j - a⟫
              = ∑ j : ι, ⟪z i - a, p j • (z j - a)⟫ :=
                Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_right _ _ _).symm
            _ = ⟪z i - a, ∑ j : ι, p j • (z j - a)⟫ := (inner_sum _ _ _).symm
            _ = 0 := by simp [hmean]
        calc
          ∑ j : ι, 2 * (p i * p j * ⟪z i - a, z j - a⟫)
            = 2 * p i * ∑ j : ι, p j * ⟪z i - a, z j - a⟫ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by simp [hinner_j]
      rw [hleft, hright, hmid]
      ring
    rw [hpair]
    field_simp [hk_ne]

/-- **Maurey's Pairwise-Diameter Empirical Bound**: for any convex combination
$a = \sum_{i \in \iota} p_i z_i$ ($p_i \ge 0$, $\sum_i p_i = 1$) of points $z_i$ in a bounded set
$P \subseteq E$ and any $k \ge 1$, the product-weighted average squared error of the empirical
$k$-average is at most $\frac{\mathrm{diam}(P)^2}{2k}\bigl(1 - \sum_{i \in \iota} p_i^2\bigr)$. -/
theorem sum_prod_mul_norm_sub_empirical_sq_le {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {P : Set E} (hbdd : Bornology.IsBounded P) {p : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) {z : ι → E} (hz : ∀ i, z i ∈ P) {a : E}
    (ha : ∑ i, p i • z i = a) :
    ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖a - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 ≤
      Metric.diam P ^ 2 / (2 * k) * (1 - ∑ i, p i ^ 2) := by
  classical
  obtain ⟨h1, h2⟩ := sum_prod_mul_norm_sub_empirical_sq hk hp₁ ha
  rw [h1, h2]
  have hterm_le (i j : ι) :
      p i * p j * ‖z i - z j‖ ^ 2 ≤
        p i * p j * (Metric.diam P ^ 2 * (1 - if i = j then 1 else 0)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp₀ i) (hp₀ j))
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, sub_zero, mul_one]
      have hdist : ‖z i - z j‖ ≤ Metric.diam P := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hbdd (hz i) (hz j)
      exact sq_le_sq' (by linarith [norm_nonneg (z i - z j), Metric.diam_nonneg (s := P)]) hdist
  have hsum_le :
      ∑ i, ∑ j, p i * p j * ‖z i - z j‖ ^ 2 ≤ Metric.diam P ^ 2 * (1 - ∑ i, p i ^ 2) := by
    calc
      ∑ i, ∑ j, p i * p j * ‖z i - z j‖ ^ 2
        ≤ ∑ i, ∑ j, p i * p j * (Metric.diam P ^ 2 * (1 - if i = j then 1 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
      _ = Metric.diam P ^ 2 *
            ((∑ i, p i) * (∑ j, p j) - ∑ i, ∑ j, if i = j then p i * p j else 0) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          simp_rw [← Finset.sum_sub_distrib]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
      _ = Metric.diam P ^ 2 * (1 - ∑ i, p i ^ 2) := by
          have hdiag : (∑ i, ∑ j, if i = j then p i * p j else 0) = ∑ i, p i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [sq]
          rw [hp₁, mul_one, hdiag]
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  calc
    (2 * (k : ℝ))⁻¹ * ∑ i, ∑ j, p i * p j * ‖z i - z j‖ ^ 2
      ≤ (2 * (k : ℝ))⁻¹ * (Metric.diam P ^ 2 * (1 - ∑ i, p i ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)
    _ = Metric.diam P ^ 2 / (2 * k) * (1 - ∑ i, p i ^ 2) := by ring

/-- **Maurey's Empirical Approximate Carathéodory Inequality**: for every bounded subset
$P \subseteq E$ of an arbitrary real inner product space $E$, every integer $k \ge 1$, and every
point $a \in \mathrm{conv}(P)$, there exist $k$ points $x_1, \dots, x_k \in P$ whose unweighted
average satisfies
$\bigl\|a - \frac{1}{k}\sum_{j=1}^k x_j\bigr\|^2 \le \frac{\mathrm{diam}(P)^2}{2k}$. -/
theorem exists_fin_empirical_norm_sub_sq_le {k : ℕ} (hk : 1 ≤ k) {P : Set E}
    (hbdd : Bornology.IsBounded P) {a : E} (ha : a ∈ convexHull ℝ P) :
    ∃ x : Fin k → E,
      (∀ j, x j ∈ P) ∧ ‖a - (k : ℝ)⁻¹ • ∑ j, x j‖ ^ 2 ≤ Metric.diam P ^ 2 / (2 * k) := by
  obtain ⟨ι, _, p, z, hp₀, hp₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp ha
  have hw_nonneg (ω : Fin k → ι) : 0 ≤ ∏ r, p (ω r) := Finset.prod_nonneg fun r _ ↦ hp₀ (ω r)
  have hw_sum : ∑ ω : Fin k → ι, ∏ r, p (ω r) = 1 := sum_prod_weights_eq_one hp₁ k
  have hp_sq_nonneg : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (p i)
  have havg_le :
      ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 ≤
        Metric.diam P ^ 2 / (2 * k) := by
    refine (sum_prod_mul_norm_sub_empirical_sq_le hk hbdd hp₀ hp₁ hz rfl).trans ?_
    have hcoeff_nonneg : 0 ≤ Metric.diam P ^ 2 / (2 * k) := by positivity
    nlinarith
  have hex : ∃ ω : Fin k → ι,
      ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 ≤ Metric.diam P ^ 2 / (2 * k) := by
    by_contra! hgt
    have hex_pos : ∃ ω₀ : Fin k → ι, 0 < ∏ r, p (ω₀ r) := by
      by_contra! hle
      have hzero : ∑ ω : Fin k → ι, ∏ r, p (ω r) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ le_antisymm (hle ω) (hw_nonneg ω)
      linarith
    obtain ⟨ω₀, hω₀⟩ := hex_pos
    have hstrict :
        ∑ ω : Fin k → ι, (∏ r, p (ω r)) * (Metric.diam P ^ 2 / (2 * k)) <
          ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 :=
      Finset.sum_lt_sum (fun ω _ ↦ mul_le_mul_of_nonneg_left (hgt ω).le (hw_nonneg ω))
        ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hgt ω₀) hω₀⟩
    rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
    linarith
  obtain ⟨ω, hω⟩ := hex
  exact ⟨fun r ↦ z (ω r), fun r ↦ hz (ω r), hω⟩

/-- **Strict Maurey Empirical Approximate Carathéodory Inequality**: whenever $a \in
\mathrm{conv}(P) \setminus P$ for a bounded subset $P \subseteq E$ of a real inner product space $E$
and $k \ge 1$, there exist $k$ points $x_1, \dots, x_k \in P$ whose unweighted average satisfies the
strict bound $\bigl\|a - \frac{1}{k}\sum_{j=1}^k x_j\bigr\|^2 < \frac{\mathrm{diam}(P)^2}{2k}$. -/
theorem exists_fin_empirical_norm_sub_sq_lt {k : ℕ} (hk : 1 ≤ k) {P : Set E}
    (hbdd : Bornology.IsBounded P) {a : E} (ha : a ∈ convexHull ℝ P) (haP : a ∉ P) :
    ∃ x : Fin k → E,
      (∀ j, x j ∈ P) ∧ ‖a - (k : ℝ)⁻¹ • ∑ j, x j‖ ^ 2 < Metric.diam P ^ 2 / (2 * k) := by
  have hP_nontriv : P.Nontrivial := by
    obtain ⟨x₀, hx₀⟩ : P.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨a, ha⟩
    by_contra hsub
    rw [not_nontrivial_iff] at hsub
    have hP_sub : P ⊆ {x₀} := fun y hy ↦ mem_singleton_iff.mpr (hsub hy hx₀)
    have ha_mem : a ∈ ({x₀} : Set E) := by
      simpa using convexHull_mono hP_sub ha
    exact haP (mem_singleton_iff.mp ha_mem ▸ hx₀)
  have hdiam_pos : 0 < Metric.diam P := Metric.diam_pos hP_nontriv hbdd
  obtain ⟨ι, _, p, z, hp₀, hp₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp ha
  have hw_nonneg (ω : Fin k → ι) : 0 ≤ ∏ r, p (ω r) := Finset.prod_nonneg fun r _ ↦ hp₀ (ω r)
  have hw_sum : ∑ ω : Fin k → ι, ∏ r, p (ω r) = 1 := sum_prod_weights_eq_one hp₁ k
  have hp_sq_pos : 0 < ∑ i, p i ^ 2 := by
    have hex_i : ∃ i₀ : ι, 0 < p i₀ := by
      by_contra! hle
      have hzero : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hp₀ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i
    exact lt_of_lt_of_le (sq_pos_of_pos hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (p i)) (Finset.mem_univ i₀))
  have havg_lt :
      ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 <
        Metric.diam P ^ 2 / (2 * k) := by
    refine (sum_prod_mul_norm_sub_empirical_sq_le hk hbdd hp₀ hp₁ hz rfl).trans_lt ?_
    have hcoeff_pos : 0 < Metric.diam P ^ 2 / (2 * k) := by positivity
    nlinarith
  have hex : ∃ ω : Fin k → ι,
      ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 < Metric.diam P ^ 2 / (2 * k) := by
    by_contra! hge
    have hle : Metric.diam P ^ 2 / (2 * k) ≤
        ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 := by
      calc
        Metric.diam P ^ 2 / (2 * k)
          = ∑ ω : Fin k → ι, (∏ r, p (ω r)) * (Metric.diam P ^ 2 / (2 * k)) := by
            rw [← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ ∑ ω : Fin k → ι, (∏ r, p (ω r)) * ‖(∑ i, p i • z i) - (k : ℝ)⁻¹ • ∑ r, z (ω r)‖ ^ 2 :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hge ω) (hw_nonneg ω)
    linarith
  obtain ⟨ω, hω⟩ := hex
  exact ⟨fun r ↦ z (ω r), fun r ↦ hz (ω r), hω⟩

/-- **Maurey's Empirical Approximate Carathéodory Theorem (Unweighted Average Form)**: for every
bounded subset $P \subseteq E$ of a real inner product space $E$, every $\varepsilon > 0$, and every
$a \in \mathrm{conv}(P)$, setting $k_0 = \max\bigl(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2)
\rceil\bigr)$ produces $k_0$ points in $P$ whose unweighted average approximates $a$ within strict
error $< \varepsilon$. -/
theorem exists_fin_empirical_max_one_norm_sub_lt {P : Set E} (hbdd : Bornology.IsBounded P)
    {ε : ℝ} (hε : 0 < ε) {a : E} (ha : a ∈ convexHull ℝ P) :
    ∃ x : Fin (max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊) → E,
      (∀ j, x j ∈ P) ∧
        ‖a - ((max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ : ℕ) : ℝ)⁻¹ • ∑ j, x j‖ < ε := by
  set k : ℕ := max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊
  have hk : 1 ≤ k := le_max_left _ _
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  by_cases haP : a ∈ P
  · refine ⟨fun _ ↦ a, fun _ ↦ haP, ?_⟩
    have ha_avg : (k : ℝ)⁻¹ • ∑ _ : Fin k, a = a := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    rw [ha_avg, sub_self, norm_zero]
    exact hε
  · obtain ⟨x, hxP, hsq_lt⟩ := exists_fin_empirical_norm_sub_sq_lt hk hbdd ha haP
    have hceil_le : Metric.diam P ^ 2 / (2 * ε ^ 2) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hbound : Metric.diam P ^ 2 / (2 * (k : ℝ)) ≤ ε ^ 2 := by
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      have hε_pos : (0 : ℝ) < 2 * ε ^ 2 := by positivity
      rw [div_le_iff₀ hk_pos]
      have hmul := (div_le_iff₀ hε_pos).mp hceil_le
      linarith
    have hnorm_sq_lt : ‖a - (k : ℝ)⁻¹ • ∑ j, x j‖ ^ 2 < ε ^ 2 := hsq_lt.trans_le hbound
    exact ⟨x, hxP, lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq_lt⟩

/-- **Maurey's Approximate Carathéodory Theorem (`max 1` Ceiling Form)**: for every bounded subset
$P \subseteq E$ of an arbitrary real inner product space $E$, every $\varepsilon > 0$, and every
$a \in \mathrm{conv}(P)$, there exists $b \in \mathrm{conv}_{k_0}(P)$ with $\|a - b\| < \varepsilon$
where $k_0 = \max\bigl(1, \lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil\bigr)$. -/
theorem exists_mem_boundedConvexHull_max_one_norm_sub_lt {P : Set E}
    (hbdd : Bornology.IsBounded P) {ε : ℝ} (hε : 0 < ε) {a : E} (ha : a ∈ convexHull ℝ P) :
    ∃ b ∈ boundedConvexHull ℝ (max 1 ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊) P, ‖a - b‖ < ε := by
  obtain ⟨x, hxP, hlt⟩ := exists_fin_empirical_max_one_norm_sub_lt hbdd hε ha
  exact ⟨_, inv_natCast_smul_sum_mem_boundedConvexHull (le_max_left _ _) hxP, hlt⟩

/-- **Maurey's Approximate Carathéodory Theorem (Positive-Diameter Form)**: for every bounded subset
$P \subseteq E$ of an arbitrary real inner product space $E$ with $\mathrm{diam}(P) > 0$, every
$\varepsilon > 0$, and every $a \in \mathrm{conv}(P)$, there exists
$b \in \mathrm{conv}_{\lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil}(P)$ satisfying
$\|a - b\| < \varepsilon$. -/
theorem exists_mem_boundedConvexHull_norm_sub_lt_of_diam_pos {P : Set E}
    (hbdd : Bornology.IsBounded P) (hdiam : 0 < Metric.diam P) {ε : ℝ} (hε : 0 < ε) {a : E}
    (ha : a ∈ convexHull ℝ P) :
    ∃ b ∈ boundedConvexHull ℝ ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ P, ‖a - b‖ < ε := by
  have hpos : 0 < Metric.diam P ^ 2 / (2 * ε ^ 2) := by positivity
  have hceil_ge : 1 ≤ ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr hpos).ne'
  simpa [max_eq_right hceil_ge] using exists_mem_boundedConvexHull_max_one_norm_sub_lt hbdd hε ha

/-! ### 3. Diameter-Zero Sharpness and Four-Dimensional Simplex Witness -/

/-- **Singleton Edge-Case Counterexample**: for any singleton $P = \{x_0\}$ in a real inner product
space $E$ and any $\varepsilon \in \mathbb{R}$, $\mathrm{diam}(P) = 0$ forces the unguarded ceiling
$\lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil = 0$, so `boundedConvexHull ℝ 0 {x₀}` is empty
and admits no $\varepsilon$-approximation to $x_0 \in \mathrm{conv}(\{x_0\})$. -/
theorem not_exists_mem_boundedConvexHull_ceil_singleton (x₀ : E) (ε : ℝ) :
    ¬∃ b ∈ boundedConvexHull ℝ ⌈Metric.diam ({x₀} : Set E) ^ 2 / (2 * ε ^ 2)⌉₊ ({x₀} : Set E),
      ‖x₀ - b‖ < ε := by
  simp

/-- **Positive-Diameter Equivalence for Unguarded Ceiling Approximation**: for a bounded nonempty
subset $P \subseteq E$ of a real inner product space $E$, every $\varepsilon > 0$ and every
$a \in \mathrm{conv}(P)$ admit a point
$b \in \mathrm{conv}_{\lceil \mathrm{diam}(P)^2 / (2\varepsilon^2) \rceil}(P)$ with
$\|a - b\| < \varepsilon$ if and only if $\mathrm{diam}(P) > 0$. -/
theorem forall_exists_mem_boundedConvexHull_ceil_iff {P : Set E}
    (hbdd : Bornology.IsBounded P) (hP : P.Nonempty) :
    (∀ ε > 0, ∀ a ∈ convexHull ℝ P,
      ∃ b ∈ boundedConvexHull ℝ ⌈Metric.diam P ^ 2 / (2 * ε ^ 2)⌉₊ P, ‖a - b‖ < ε) ↔
      0 < Metric.diam P := by
  refine ⟨fun hall ↦ ?_, fun hdiam ε hε a ha ↦
    exists_mem_boundedConvexHull_norm_sub_lt_of_diam_pos hbdd hdiam hε ha⟩
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨b, hb, -⟩ := hall 1 zero_lt_one x₀ (subset_convexHull ℝ P hx₀)
  by_contra hnot
  have hdiam_zero : Metric.diam P = 0 := le_antisymm (not_lt.mp hnot) Metric.diam_nonneg
  simp [hdiam_zero] at hb

/-- **Four-Dimensional Standard Simplex Sub-Carathéodory Witness**: on the vertex set
$P = \{e_0, e_1, e_2, e_3\}$ of the standard simplex in `EuclideanSpace ℝ (Fin 4)`, $P$ is bounded
with $\mathrm{diam}(P) = \sqrt{2}$, the barycenter $a = \frac{1}{4}\sum_{i=0}^3 e_i$ satisfies
$a \in \mathrm{conv}(P) \setminus \mathrm{conv}_3(P)$, and at $\varepsilon = 3/5$ the Maurey ceiling
equals $k = 3 < 4$, yielding a $3$-term convex combination $b \in \mathrm{conv}_3(P)$ with
$\|a - b\| < 3/5$. -/
theorem exists_approxCaratheodory_simplex_witness :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 4))) (a : EuclideanSpace ℝ (Fin 4)),
      Bornology.IsBounded P ∧
        Metric.diam P = Real.sqrt 2 ∧
        a ∈ convexHull ℝ P ∧
        a ∉ boundedConvexHull ℝ 3 P ∧
        ⌈Metric.diam P ^ 2 / (2 * (3 / 5 : ℝ) ^ 2)⌉₊ = 3 ∧
        ∃ b ∈ boundedConvexHull ℝ 3 P, ‖a - b‖ < 3 / 5 := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  let P : Set (EuclideanSpace ℝ (Fin 4)) := range e
  let a : EuclideanSpace ℝ (Fin 4) := (4 : ℝ)⁻¹ • ∑ i : Fin 4, e i
  have hbdd : Bornology.IsBounded P := (finite_range e).isCompact.isBounded
  have hdist_ne {i j : Fin 4} (hij : i ≠ j) : dist (e i) (e j) = Real.sqrt 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (r : Fin 4) : ‖(e i - e j) r‖ ^ 2 = (if r = i then 1 else 0) +
        if r = j then 1 else 0 := by
      simp only [e, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact absurd (hri.symm.trans hrj) hij
      · subst hri
        simp [hij]
      · subst hrj
        simp [hij.symm]
      · simp [hri, hrj]
    simp_rw [hcoord, Finset.sum_add_distrib]
    norm_num
  have hdiam : Metric.diam P = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      by_cases hij : i = j
      · subst hij
        simp [Real.sqrt_nonneg]
      · exact (hdist_ne hij).le
    · have h01 : (0 : Fin 4) ≠ 1 := by decide
      rw [← hdist_ne h01]
      exact Metric.dist_le_diam_of_mem hbdd ⟨0, rfl⟩ ⟨1, rfl⟩
  have ha_conv : a ∈ convexHull ℝ P := by
    refine boundedConvexHull_subset_convexHull (k := 4) ?_
    exact inv_natCast_smul_sum_mem_boundedConvexHull (by decide) fun i ↦ ⟨i, rfl⟩
  have ha_not_3 : a ∉ boundedConvexHull ℝ 3 P := by
    rintro ⟨m, hm3, w, z, -, -, hz, hsum⟩
    choose idx hidx using hz
    have hcard_lt : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin 4)).card := by
      calc
        (Finset.univ.image idx).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
        _ ≤ 3 := hm3
        _ < 4 := by decide
        _ = (Finset.univ : Finset (Fin 4)).card := (Fintype.card_fin 4).symm
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hj₀_ne (r : Fin m) : j₀ ≠ idx r := fun heq ↦
      hj₀ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩)
    let proj : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
      (LinearMap.proj j₀).comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap
    have hlhs : proj (∑ r : Fin m, w r • z r) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [map_smul, ← hidx r]
      simp [proj, e, hj₀_ne r]
    have hrhs : proj a = (4 : ℝ)⁻¹ := by
      simp [proj, a, e, map_sum]
    have heq : (0 : ℝ) = (4 : ℝ)⁻¹ := hlhs ▸ hrhs ▸ congrArg proj hsum
    norm_num at heq
  have hceil : ⌈Metric.diam P ^ 2 / (2 * (3 / 5 : ℝ) ^ 2)⌉₊ = 3 := by
    rw [hdiam, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hval : (2 : ℝ) / (2 * (3 / 5 : ℝ) ^ 2) = 25 / 9 := by norm_num
    rw [hval]
    refine Nat.ceil_eq_iff (by decide : 3 ≠ 0) |>.mpr ⟨by norm_num, by norm_num⟩
  have hex_b : ∃ b ∈ boundedConvexHull ℝ 3 P, ‖a - b‖ < 3 / 5 := by
    have hdiam_pos : 0 < Metric.diam P := by
      rw [hdiam]
      positivity
    simpa [hceil] using
      exists_mem_boundedConvexHull_norm_sub_lt_of_diam_pos hbdd hdiam_pos
        (by norm_num : (0 : ℝ) < 3 / 5) ha_conv
  exact ⟨P, a, hbdd, hdiam, ha_conv, ha_not_3, hceil, hex_b⟩

end InnerProductSpace

end Convex
