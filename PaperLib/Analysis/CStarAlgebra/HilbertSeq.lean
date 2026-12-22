module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Normed.Group.InfiniteSum

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Positive Series in $C^*$-Algebras and the Standard Hilbert $C^*$-Module $\ell^2(\iota, A)$

This module establishes order-convergence criteria for positive-term series in a (possibly
non-unital) complex $C^*$-algebra $A$ and constructs the standard Hilbert sequence $C^*$-module
`CStarModule.HilbertSeq ι A` ($\ell^2(\iota, A)$) over an arbitrary index type $\iota$, following
W. L. Paschke (*Inner product modules over $B^*$-algebras*, Trans. Amer. Math. Soc. **182**
(1973), 443–468) and E. C. Lance (*Hilbert $C^*$-Modules: A Toolkit for Operator Algebraists*,
Cambridge University Press, 1995, Chapter 1).

## Main declarations

- Positive-term series in a $C^*$-algebra (`namespace CStarModule`):
  `CStarModule.summable_of_tendsto_sum_nat_of_nonneg`,
  `CStarModule.hasSum_of_tendsto_sum_nat_of_nonneg`,
  `CStarModule.summable_iff_tendsto_sum_nat_of_nonneg`,
  `CStarModule.sum_le_tsum_of_nonneg`, `CStarModule.le_tsum_of_nonneg`,
  `CStarModule.tsum_eq_zero_iff_of_nonneg`, `CStarModule.norm_sum_mul_star_le`.
- Standard Hilbert sequence $C^*$-module $\ell^2(\iota, A)$ (`CStarModule.HilbertSeq`):
  `CStarModule.HilbertSeq`, `CStarModule.HilbertSeq.summable_mul_star`,
  `CStarModule.HilbertSeq.summable_inner`, `CStarModule.HilbertSeq.instAddCommGroup`,
  `CStarModule.HilbertSeq.instModuleComplex`, `CStarModule.HilbertSeq.instSMul`,
  `CStarModule.HilbertSeq.instModule`, `CStarModule.HilbertSeq.instNorm`,
  `CStarModule.HilbertSeq.instInner`, `CStarModule.HilbertSeq.instCStarModule`,
  `CStarModule.HilbertSeq.normedSpaceCore`, `CStarModule.HilbertSeq.instNormedAddCommGroup`,
  `CStarModule.HilbertSeq.instNormedSpaceComplex`,
  `CStarModule.HilbertSeq.norm_apply_le`, `CStarModule.HilbertSeq.instCompleteSpace`.
- Coordinate embeddings, finite truncations, and concrete benchmarks:
  `CStarModule.HilbertSeq.single`, `CStarModule.HilbertSeq.inner_single_left`,
  `CStarModule.HilbertSeq.inner_single_right`, `CStarModule.HilbertSeq.norm_single`,
  `CStarModule.HilbertSeq.inner_eq_sum_of_support_subset`,
  `CStarModule.HilbertSeq.trunc`, `CStarModule.HilbertSeq.tendsto_trunc`,
  `CStarModule.HilbertSeq.geometricSeq`, `CStarModule.HilbertSeq.inner_geometricSeq`,
  `CStarModule.HilbertSeq.norm_geometricSeq`,
  `CStarModule.HilbertSeq.exists_inner_noncomm_cstarMatrix`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

universe u v

open Filter Topology
open scoped ComplexOrder InnerProductSpace WithCStarModule

namespace CStarModule

/-! ### Positive-Term Series in a $C^*$-Algebra -/

section PositiveSeries

variable {ι : Type u} {A : Type v} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If a sequence $f : \mathbb{N} \to A$ of nonnegative elements in a $C^*$-algebra has norm
convergent partial sums $\sum_{n < N} f(n) \to a$, then $f$ is unconditionally summable. -/
theorem summable_of_tendsto_sum_nat_of_nonneg {f : ℕ → A} (hf : ∀ n, 0 ≤ f n) {a : A}
    (ht : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 a)) : Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
  refine ⟨Finset.range N, fun t hdisj ↦ ?_⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · simpa using hε
  · let M := t.max' ht_ne + 1
    have hNM : N ≤ M := by
      have hmem : t.max' ht_ne ∈ t := Finset.max'_mem t ht_ne
      have hnot : t.max' ht_ne ∉ Finset.range N := Finset.disjoint_left.mp hdisj hmem
      rw [Finset.mem_range] at hnot
      omega
    have hsub : t ⊆ Finset.Ico N M := fun n hn ↦ by
      rw [Finset.mem_Ico]
      have hnot : n ∉ Finset.range N := Finset.disjoint_left.mp hdisj hn
      rw [Finset.mem_range] at hnot
      have hle : n ≤ t.max' ht_ne := Finset.le_max' t n hn
      omega
    have h0 : 0 ≤ ∑ n ∈ t, f n := Finset.sum_nonneg fun n _ ↦ hf n
    have hle : ∑ n ∈ t, f n ≤ (∑ n ∈ Finset.range M, f n) - ∑ n ∈ Finset.range N, f n := by
      calc ∑ n ∈ t, f n ≤ ∑ n ∈ Finset.Ico N M, f n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf n
        _ = (∑ n ∈ Finset.range M, f n) - ∑ n ∈ Finset.range N, f n := by
            rw [eq_sub_iff_add_eq', Finset.sum_range_add_sum_Ico f hNM]
    calc ‖∑ n ∈ t, f n‖
        ≤ ‖(∑ n ∈ Finset.range M, f n) - ∑ n ∈ Finset.range N, f n‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
      _ = dist (∑ n ∈ Finset.range M, f n) (∑ n ∈ Finset.range N, f n) :=
          (dist_eq_norm _ _).symm
      _ < ε := hN M hNM N le_rfl

/-- If a sequence $f : \mathbb{N} \to A$ of nonnegative elements in a $C^*$-algebra has partial
sums converging to $a$, then $f$ has unconditional sum $a$. -/
theorem hasSum_of_tendsto_sum_nat_of_nonneg {f : ℕ → A} (hf : ∀ n, 0 ≤ f n) {a : A}
    (ht : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 a)) : HasSum f a :=
  (summable_of_tendsto_sum_nat_of_nonneg hf ht).hasSum_iff_tendsto_nat.mpr ht

/-- A sequence $f : \mathbb{N} \to A$ of nonnegative elements in a $C^*$-algebra is
unconditionally summable if and only if its sequential partial sums converge in norm. -/
theorem summable_iff_tendsto_sum_nat_of_nonneg {f : ℕ → A} (hf : ∀ n, 0 ≤ f n) :
    Summable f ↔ ∃ a : A, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 a) :=
  ⟨fun hs ↦ ⟨∑' n, f n, hs.hasSum.tendsto_sum_nat⟩,
    fun ⟨_, ht⟩ ↦ summable_of_tendsto_sum_nat_of_nonneg hf ht⟩

/-- Every finite partial sum of a summable nonnegative family in a $C^*$-algebra is bounded above
by the total sum in the spectral order. -/
theorem sum_le_tsum_of_nonneg {f : ι → A} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) (s : Finset ι) :
    ∑ i ∈ s, f i ≤ ∑' i, f i :=
  hs.sum_le_tsum s fun i _ ↦ hf i

/-- Every term of a summable nonnegative family in a $C^*$-algebra is bounded above by the total
sum in the spectral order. -/
theorem le_tsum_of_nonneg {f : ι → A} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) (i : ι) :
    f i ≤ ∑' j, f j :=
  hs.le_tsum i fun j _ ↦ hf j

/-- The total sum of a summable nonnegative family in a $C^*$-algebra vanishes if and only if
every term vanishes. -/
theorem tsum_eq_zero_iff_of_nonneg {f : ι → A} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    ∑' i, f i = 0 ↔ ∀ i, f i = 0 := by
  refine ⟨fun h0 i ↦ le_antisymm ?_ (hf i), fun h ↦ by simp [h]⟩
  exact (le_tsum_of_nonneg hf hs i).trans_eq h0

end PositiveSeries

/-! ### Finite-Subset $C^*$-Valued Cauchy–Schwarz Inequality -/

section FiniteCauchySchwarz

variable {ι : Type u} {A : Type v} [NonUnitalCStarAlgebra A]

/-- Finite-subset $C^*$-algebra Cauchy–Schwarz inequality: for arbitrary families
$x, y : \iota \to A$ and any finite subset $s \subseteq \iota$,
$\|\sum_{i \in s} y_i x_i^*\| \le \|\sum_{i \in s} x_i x_i^*\|^{1/2}
\|\sum_{i \in s} y_i y_i^*\|^{1/2}$. -/
theorem norm_sum_mul_star_le (x y : ι → A) (s : Finset ι) :
    ‖∑ i ∈ s, y i * star (x i)‖ ≤
      √‖∑ i ∈ s, x i * star (x i)‖ * √‖∑ i ∈ s, y i * star (y i)‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let xs : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm fun i ↦ x i.val
  let ys : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm fun i ↦ y i.val
  have h := CStarModule.norm_inner_le (A := A) (C⋆ᵐᵒᵈ(A, s → A)) (x := xs) (y := ys)
  simp only [xs, ys, WithCStarModule.pi_inner, WithCStarModule.pi_norm, WithCStarModule.inner_def,
    WithCStarModule.equiv_symm_pi_apply, Finset.univ_eq_attach] at h
  rwa [Finset.sum_attach s (fun i ↦ y i * star (x i)),
    Finset.sum_attach s (fun i ↦ x i * star (x i)),
    Finset.sum_attach s (fun i ↦ y i * star (y i))] at h

private lemma sqrt_norm_sum_add_mul_star_le (x y : ι → A) (s : Finset ι) :
    √‖∑ i ∈ s, (x i + y i) * star (x i + y i)‖ ≤
      √‖∑ i ∈ s, x i * star (x i)‖ + √‖∑ i ∈ s, y i * star (y i)‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let xs : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm fun i ↦ x i.val
  let ys : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm fun i ↦ y i.val
  have hxy : xs + ys = (WithCStarModule.equiv A (s → A)).symm fun i ↦ x i.val + y i.val := rfl
  have h := CStarModule.norm_triangle A xs ys
  simp only [hxy, xs, ys, WithCStarModule.pi_norm, WithCStarModule.inner_def,
    WithCStarModule.equiv_symm_pi_apply, Finset.univ_eq_attach] at h
  rwa [Finset.sum_attach s (fun i ↦ (x i + y i) * star (x i + y i)),
    Finset.sum_attach s (fun i ↦ x i * star (x i)),
    Finset.sum_attach s (fun i ↦ y i * star (y i))] at h

private lemma hasSum_const_mul {f : ι → A} {s : A} (hf : HasSum f s) (a : A) :
    HasSum (fun i ↦ a * f i) (a * s) :=
  hf.map (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id)

private lemma hasSum_mul_const {f : ι → A} {s : A} (hf : HasSum f s) (b : A) :
    HasSum (fun i ↦ f i * b) (s * b) :=
  hf.map (AddMonoidHom.mulRight b) (continuous_id.mul continuous_const)

private lemma hasSum_star {f : ι → A} {s : A} (hf : HasSum f s) :
    HasSum (fun i ↦ star (f i)) (star s) :=
  hf.map (starAddEquiv : A ≃+ A) continuous_star

end FiniteCauchySchwarz

/-! ### Standard Hilbert Sequence $C^*$-Module $\ell^2(\iota, A)$ -/

/-- The standard Hilbert sequence $C^*$-module $\ell^2(\iota, A)$ over a (possibly non-unital)
complex $C^*$-algebra $A$, consisting of families $x : \iota \to A$ such that the series
$\sum_{i \in \iota} x_i x_i^*$ converges unconditionally in norm in $A$ (matching the
left-action convention $\langle x, y \rangle_A = \sum_{i \in \iota} y_i x_i^*$ of
`WithCStarModule`). -/
structure HilbertSeq (ι : Type u) (A : Type v) [NonUnitalCStarAlgebra A] : Type (max u v) where
  /-- Underlying coordinate family $\iota \to A$. -/
  toFun : ι → A
  /-- Unconditional norm summability of $i \mapsto x_i x_i^*$ in $A$. -/
  summable_mul_star' : Summable fun i ↦ toFun i * star (toFun i)

namespace HilbertSeq

section Basic

variable {ι : Type u} {A : Type v} [NonUnitalCStarAlgebra A]

/-- Function-like coercion from `HilbertSeq ι A` to `ι → A`. -/
instance instFunLike : FunLike (HilbertSeq ι A) ι A where
  coe := toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coordinatewise extensionality for `HilbertSeq ι A`. -/
@[ext]
theorem ext {x y : HilbertSeq ι A} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp, grind =]
theorem toFun_eq_coe (x : HilbertSeq ι A) : x.toFun = ⇑x := by rfl

@[simp, grind =]
theorem coe_mk (f : ι → A) (hf : Summable fun i ↦ f i * star (f i)) :
    ⇑(⟨f, hf⟩ : HilbertSeq ι A) = f := by rfl

/-- For every $x \in \ell^2(\iota, A)$, the series $\sum_{i \in \iota} x_i x_i^*$ is summable in
$A$. -/
theorem summable_mul_star (x : HilbertSeq ι A) : Summable fun i ↦ x i * star (x i) :=
  x.summable_mul_star'

/-- Cauchy–Schwarz summability: for all $x, y \in \ell^2(\iota, A)$, the inner-product series
$\sum_{i \in \iota} y_i x_i^*$ is unconditionally summable in $A$. -/
theorem summable_inner (x y : HilbertSeq ι A) : Summable fun i ↦ y i * star (x i) := by
  classical
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨sx, hsx⟩ := summable_iff_vanishing_norm.mp x.summable_mul_star (ε / 2) hε2
  obtain ⟨sy, hsy⟩ := summable_iff_vanishing_norm.mp y.summable_mul_star (ε / 2) hε2
  refine ⟨sx ∪ sy, fun t ht ↦ ?_⟩
  have htx : Disjoint t sx := Disjoint.mono_right Finset.subset_union_left ht
  have hty : Disjoint t sy := Disjoint.mono_right Finset.subset_union_right ht
  calc ‖∑ i ∈ t, y i * star (x i)‖
      ≤ √‖∑ i ∈ t, x i * star (x i)‖ * √‖∑ i ∈ t, y i * star (y i)‖ :=
        norm_sum_mul_star_le x y t
    _ ≤ √(ε / 2) * √(ε / 2) := by
        gcongr
        · exact (hsx t htx).le
        · exact (hsy t hty).le
    _ = ε / 2 := Real.mul_self_sqrt hε2.le
    _ < ε := half_lt_self hε

/-- The zero sequence in `HilbertSeq ι A`. -/
instance instZero : Zero (HilbertSeq ι A) where
  zero := ⟨0, by simp⟩

theorem zero_def : ⇑(0 : HilbertSeq ι A) = 0 := by rfl

@[simp, grind =]
theorem zero_apply (i : ι) : (0 : HilbertSeq ι A) i = 0 := by rfl

/-- Pointwise negation on `HilbertSeq ι A`. -/
instance instNeg : Neg (HilbertSeq ι A) where
  neg x := ⟨-⇑x, by simpa using x.summable_mul_star⟩

theorem neg_def (x : HilbertSeq ι A) : ⇑(-x) = -⇑x := by rfl

@[simp, grind =]
theorem neg_apply (x : HilbertSeq ι A) (i : ι) : (-x) i = -x i := by rfl

/-- Pointwise addition on `HilbertSeq ι A`. -/
instance instAdd : Add (HilbertSeq ι A) where
  add x y := ⟨⇑x + ⇑y, by
    have h : (fun i ↦ (⇑x + ⇑y) i * star ((⇑x + ⇑y) i)) =
        fun i ↦ x i * star (x i) + x i * star (y i) + (y i * star (x i) + y i * star (y i)) := by
      ext i
      simp only [Pi.add_apply, star_add, add_mul, mul_add]
      abel
    rw [h]
    exact (x.summable_mul_star.add (summable_inner y x)).add
      ((summable_inner x y).add y.summable_mul_star)⟩

theorem add_def (x y : HilbertSeq ι A) : ⇑(x + y) = ⇑x + ⇑y := by rfl

@[simp, grind =]
theorem add_apply (x y : HilbertSeq ι A) (i : ι) : (x + y) i = x i + y i := by rfl

/-- Pointwise subtraction on `HilbertSeq ι A`. -/
instance instSub : Sub (HilbertSeq ι A) where
  sub x y := ⟨⇑x - ⇑y, by
    have h : (fun i ↦ (⇑x - ⇑y) i * star ((⇑x - ⇑y) i)) =
        fun i ↦ (x + -y) i * star ((x + -y) i) := by
      ext i
      simp [sub_eq_add_neg]
    rw [h]
    exact (x + -y).summable_mul_star⟩

theorem sub_def (x y : HilbertSeq ι A) : ⇑(x - y) = ⇑x - ⇑y := by rfl

@[simp, grind =]
theorem sub_apply (x y : HilbertSeq ι A) (i : ι) : (x - y) i = x i - y i := by rfl

/-- Pointwise complex scalar multiplication on `HilbertSeq ι A`. -/
instance instSMulComplex : SMul ℂ (HilbertSeq ι A) where
  smul c x := ⟨c • ⇑x, by
    have h : (fun i ↦ (c • ⇑x) i * star ((c • ⇑x) i)) =
        fun i ↦ (star c * c) • (x i * star (x i)) := by
      ext i
      simp only [Pi.smul_apply, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [h]
    exact x.summable_mul_star.const_smul (star c * c)⟩

theorem smul_complex_def (c : ℂ) (x : HilbertSeq ι A) : ⇑(c • x) = c • ⇑x := by rfl

/-- Pointwise natural-number scalar multiplication on `HilbertSeq ι A`. -/
instance instSMulNat : SMul ℕ (HilbertSeq ι A) where
  smul n x := ⟨n • ⇑x, by
    have h : (fun i ↦ (n • ⇑x) i * star ((n • ⇑x) i)) =
        fun i ↦ ((n : ℂ) • x) i * star (((n : ℂ) • x) i) := by
      ext i
      change (n • x i) * star (n • x i) = ((n : ℂ) • x i) * star ((n : ℂ) • x i)
      rw [Nat.cast_smul_eq_nsmul]
    rw [h]
    exact ((n : ℂ) • x).summable_mul_star⟩

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (x : HilbertSeq ι A) (i : ι) : (n • x) i = n • x i := by rfl

/-- Pointwise integer scalar multiplication on `HilbertSeq ι A`. -/
instance instSMulInt : SMul ℤ (HilbertSeq ι A) where
  smul z x := ⟨z • ⇑x, by
    have h : (fun i ↦ (z • ⇑x) i * star ((z • ⇑x) i)) =
        fun i ↦ ((z : ℂ) • x) i * star (((z : ℂ) • x) i) := by
      ext i
      change (z • x i) * star (z • x i) = ((z : ℂ) • x i) * star ((z : ℂ) • x i)
      rw [Int.cast_smul_eq_zsmul]
    rw [h]
    exact ((z : ℂ) • x).summable_mul_star⟩

@[simp, grind =]
theorem zsmul_apply (z : ℤ) (x : HilbertSeq ι A) (i : ι) : (z • x) i = z • x i := by rfl

/-- Additive commutative group structure on `HilbertSeq ι A`. -/
instance instAddCommGroup : AddCommGroup (HilbertSeq ι A) :=
  DFunLike.coe_injective.addCommGroup _ zero_def add_def neg_def sub_def
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector space structure on `HilbertSeq ι A`. -/
instance instModuleComplex : Module ℂ (HilbertSeq ι A) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, zero_def⟩, add_def⟩ smul_complex_def

/-- Coordinatewise $C^*$-algebra action $(a \bullet x)_i = a x_i$ on `HilbertSeq ι A`. -/
instance instSMul : SMul A (HilbertSeq ι A) where
  smul a x := ⟨fun i ↦ a * x i, by
    have h : (fun i ↦ (a * x i) * star (a * x i)) =
        fun i ↦ a * (x i * star (x i)) * star a := by
      ext i; simp [mul_assoc]
    rw [h]
    exact (hasSum_mul_const (hasSum_const_mul x.summable_mul_star.hasSum a) (star a)).summable⟩

theorem op_smul_def (a : A) (x : HilbertSeq ι A) : ⇑(a • x) = fun i ↦ a * x i := by rfl

@[simp, grind =]
theorem op_smul_apply (a : A) (x : HilbertSeq ι A) (i : ι) : (a • x) i = a * x i := by rfl

theorem smul_complex_apply (c : ℂ) (x : HilbertSeq ι A) (i : ι) : (c • x) i = c • x i := by rfl

/-- Scalar tower compatibility between $\mathbb{C}$ and $A$ on `HilbertSeq ι A`. -/
instance instIsScalarTowerComplex : IsScalarTower ℂ A (HilbertSeq ι A) where
  smul_assoc c a x := by
    ext i
    simp [op_smul_apply, smul_complex_apply, smul_mul_assoc]

/-- Commutativity of the $\mathbb{C}$-action and the $A$-action on `HilbertSeq ι A`. -/
instance instSMulCommClassComplex : SMulCommClass ℂ A (HilbertSeq ι A) where
  smul_comm c a x := by
    ext i
    simp [op_smul_apply, smul_complex_apply, mul_smul_comm]

/-- Left $A$-module structure on `HilbertSeq ι A` when $A$ is a unital $C^*$-algebra. -/
noncomputable instance instModule {B : Type v} [CStarAlgebra B] : Module B (HilbertSeq ι B) where
  one_smul x := by ext i; simp
  mul_smul a b x := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a x y := by ext i; simp [mul_add]
  add_smul a b x := by ext i; simp [add_mul]
  zero_smul x := by ext i; simp

/-- The Hilbert $C^*$-module norm $\|x\| = \|\sum_i x_i x_i^*\|^{1/2}$ on `HilbertSeq ι A`. -/
noncomputable instance instNorm : Norm (HilbertSeq ι A) where
  norm x := √‖∑' i, x i * star (x i)‖

theorem norm_def (x : HilbertSeq ι A) : ‖x‖ = √‖∑' i, x i * star (x i)‖ := by rfl

/-- Squared-norm identity $\|x\|^2 = \|\sum_i x_i x_i^*\|$ on `HilbertSeq ι A`. -/
theorem norm_sq_eq_norm_tsum (x : HilbertSeq ι A) :
    ‖x‖ ^ 2 = ‖∑' i, x i * star (x i)‖ := by
  rw [norm_def, Real.sq_sqrt (norm_nonneg _)]

/-- The $A$-valued inner product $\langle x, y \rangle_A = \sum_i y_i x_i^*$ on
`HilbertSeq ι A`. -/
noncomputable instance instInner : Inner A (HilbertSeq ι A) where
  inner x y := ∑' i, y i * star (x i)

theorem inner_def (x y : HilbertSeq ι A) : ⟪x, y⟫_A = ∑' i, y i * star (x i) := by rfl

/-- Standard Hilbert $C^*$-module structure on `HilbertSeq ι A`. -/
noncomputable instance instCStarModule [PartialOrder A] [StarOrderedRing A] :
    CStarModule A (HilbertSeq ι A) where
  inner_add_right {x y z} := by
    simp only [inner_def, add_apply, add_mul]
    exact (summable_inner x y).tsum_add (summable_inner x z)
  inner_self_nonneg {x} := tsum_nonneg fun i ↦ mul_star_self_nonneg (x i)
  inner_self {x} := by
    rw [inner_def, tsum_eq_zero_iff_of_nonneg (fun i ↦ mul_star_self_nonneg (x i))
      x.summable_mul_star, DFunLike.ext_iff]
    simp [mul_star_self_eq_zero]
  inner_smul_right {a x y} := by
    simp only [inner_def, op_smul_apply, mul_assoc]
    exact (hasSum_const_mul (summable_inner x y).hasSum a).tsum_eq
  inner_smul_right_complex {z x y} := by
    simp only [inner_def, smul_complex_apply, smul_mul_assoc]
    exact ((summable_inner x y).hasSum.const_smul z).tsum_eq
  star_inner x y := by
    simp only [inner_def]
    have h := (hasSum_star (summable_inner x y).hasSum).tsum_eq
    simpa using h.symm
  norm_eq_sqrt_norm_inner_self x := by rw [norm_def, inner_def]

/-- Normed space core on `HilbertSeq ι A` induced by its Hilbert $C^*$-module norm. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (HilbertSeq ι A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact CStarModule.normedSpaceCore A

/-- Normed additive commutative group structure on `HilbertSeq ι A`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertSeq ι A) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Complex normed space structure on `HilbertSeq ι A`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (HilbertSeq ι A) :=
  NormedSpace.ofCore normedSpaceCore

/-- Coordinate evaluation is norm-contractive: $\|x_i\| \le \|x\|$ for all
$x \in \ell^2(\iota, A)$ and $i \in \iota$. -/
theorem norm_apply_le (x : HilbertSeq ι A) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  rw [← sq_le_sq₀ (norm_nonneg (x i)) (norm_nonneg x), norm_sq_eq_norm_tsum, sq,
    ← CStarRing.norm_self_mul_star]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (le_tsum_of_nonneg (fun j ↦ mul_star_self_nonneg (x j)) x.summable_mul_star i)
    (mul_star_self_nonneg (x i))

private lemma norm_sum_mul_star_le_norm_sq (x : HilbertSeq ι A) (s : Finset ι) :
    ‖∑ i ∈ s, x i * star (x i)‖ ≤ ‖x‖ ^ 2 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  rw [norm_sq_eq_norm_tsum]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (sum_le_tsum_of_nonneg (fun i ↦ mul_star_self_nonneg (x i)) x.summable_mul_star s)
    (Finset.sum_nonneg fun i _ ↦ mul_star_self_nonneg (x i))

private lemma sqrt_norm_sum_mul_star_le_norm (x : HilbertSeq ι A) (s : Finset ι) :
    √‖∑ i ∈ s, x i * star (x i)‖ ≤ ‖x‖ := by
  calc √‖∑ i ∈ s, x i * star (x i)‖
      ≤ √(‖x‖ ^ 2) := Real.sqrt_le_sqrt (norm_sum_mul_star_le_norm_sq x s)
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)

private lemma tendsto_finset_sum_aux {β : Type*} (t : Finset ι) {F : ι → β → A} {g : ι → A}
    {l : Filter β} (h : ∀ i ∈ t, Tendsto (F i) l (𝓝 (g i))) :
    Tendsto (fun b ↦ ∑ i ∈ t, F i b) l (𝓝 (∑ i ∈ t, g i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Completeness of the standard Hilbert sequence $C^*$-module $\ell^2(\iota, A)$ (Paschke 1973,
Lance 1995): every Cauchy sequence in `HilbertSeq ι A` converges in norm. -/
instance instCompleteSpace : CompleteSpace (HilbertSeq ι A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ i : ι, CauchySeq fun n ↦ u n i := fun i ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖u m i - u n i‖ = ‖(u m - u n) i‖ := by rfl
      _ ≤ ‖u m - u n‖ := norm_apply_le (u m - u n) i
      _ = dist (u m) (u n) := (dist_eq_norm (u m) (u n)).symm
      _ < ε := hN m hm n hn
  choose f hf using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  have hfin_bound : ∀ {C : ℝ} {N : ℕ}, 0 ≤ C → (∀ m ≥ N, ‖u m - u N‖ ≤ C) →
      ∀ t : Finset ι, √‖∑ i ∈ t, (f i - u N i) * star (f i - u N i)‖ ≤ C := by
    intro C N _ hC t
    have hlim : Tendsto (fun m ↦ √‖∑ i ∈ t, (u m i - u N i) * star (u m i - u N i)‖)
        atTop (𝓝 (√‖∑ i ∈ t, (f i - u N i) * star (f i - u N i)‖)) := by
      refine (Real.continuous_sqrt.comp continuous_norm).continuousAt.tendsto.comp ?_
      refine tendsto_finset_sum_aux t fun i _ ↦ ?_
      exact ((hf i).sub_const (u N i)).mul (((hf i).sub_const (u N i)).star)
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (sqrt_norm_sum_mul_star_le_norm (u m - u N) t).trans (hC m hm)
  have hf_sum : Summable fun i ↦ f i * star (f i) := by
    classical
    rw [summable_iff_vanishing_norm]
    intro ε hε
    let η : ℝ := √(ε / 2) / 2
    have hη : 0 < η := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu η hη
    have hUN : ∀ m ≥ N, ‖u m - u N‖ ≤ η := fun m hm ↦ by
      rw [← dist_eq_norm]
      exact (hN m hm N le_rfl).le
    obtain ⟨s, hs⟩ :=
      summable_iff_vanishing_norm.mp (u N).summable_mul_star (η ^ 2) (sq_pos_of_pos hη)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hsqrt : √‖∑ i ∈ t, f i * star (f i)‖ ≤ 2 * η := by
      have hdecomp : (fun i ↦ f i * star (f i)) =
          fun i ↦ ((f i - u N i) + u N i) * star ((f i - u N i) + u N i) := by
        ext i; simp
      rw [hdecomp]
      calc √‖∑ i ∈ t, ((f i - u N i) + u N i) * star ((f i - u N i) + u N i)‖
          ≤ √‖∑ i ∈ t, (f i - u N i) * star (f i - u N i)‖ +
              √‖∑ i ∈ t, u N i * star (u N i)‖ :=
            sqrt_norm_sum_add_mul_star_le (fun i ↦ f i - u N i) (u N) t
        _ ≤ η + η := by
            gcongr
            · exact hfin_bound hη.le hUN t
            · rw [← Real.sqrt_sq hη.le]
              exact Real.sqrt_le_sqrt (hs t ht).le
        _ = 2 * η := by ring
    have hsq : ‖∑ i ∈ t, f i * star (f i)‖ ≤ (2 * η) ^ 2 := by
      calc ‖∑ i ∈ t, f i * star (f i)‖
          = (√‖∑ i ∈ t, f i * star (f i)‖) ^ 2 := (Real.sq_sqrt (norm_nonneg _)).symm
        _ ≤ (2 * η) ^ 2 := sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity) |>.mpr hsqrt
    have h2η : (2 * η) ^ 2 = ε / 2 := by
      have h1 : 2 * η = √(ε / 2) := by ring
      rw [h1, Real.sq_sqrt (half_pos hε).le]
    linarith
  let x : HilbertSeq ι A := ⟨f, hf_sum⟩
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hUN : ∀ m ≥ N, ‖u m - u N‖ ≤ ε / 2 := fun m hm ↦ by
    rw [← dist_eq_norm]
    exact (hN₀ m (hN.trans hm) N hN).le
  have htsum : ‖∑' i, (x i - u N i) * star (x i - u N i)‖ ≤ (ε / 2) ^ 2 := by
    have hfin : ∀ t : Finset ι,
        ‖∑ i ∈ t, (x - u N) i * star ((x - u N) i)‖ ≤ (ε / 2) ^ 2 := fun t ↦ by
      calc ‖∑ i ∈ t, (x - u N) i * star ((x - u N) i)‖
          = (√‖∑ i ∈ t, (f i - u N i) * star (f i - u N i)‖) ^ 2 :=
            (Real.sq_sqrt (norm_nonneg _)).symm
        _ ≤ (ε / 2) ^ 2 :=
            sq_le_sq₀ (Real.sqrt_nonneg _) (half_pos hε).le |>.mpr
              (hfin_bound (half_pos hε).le hUN t)
    exact le_of_tendsto'
      (continuous_norm.tendsto _ |>.comp (x - u N).summable_mul_star.hasSum) hfin
  rw [dist_comm, dist_eq_norm]
  calc ‖x - u N‖ = √‖∑' i, (x - u N) i * star ((x - u N) i)‖ := norm_def (x - u N)
    _ ≤ √((ε / 2) ^ 2) := Real.sqrt_le_sqrt htsum
    _ = ε / 2 := Real.sqrt_sq (half_pos hε).le
    _ < ε := half_lt_self hε

end Basic

/-! ### Coordinate Embeddings, Finite Support, and Truncation Density -/

section SingleAndTrunc

variable {ι : Type u} {A : Type v} [NonUnitalCStarAlgebra A]

/-- Coordinate embedding `single i a` placing $a \in A$ in coordinate $i$ and $0$ elsewhere. -/
def single [DecidableEq ι] (i : ι) (a : A) : HilbertSeq ι A where
  toFun := Pi.single i a
  summable_mul_star' := summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
    rw [Finset.mem_singleton] at hj
    simp [Pi.single_eq_of_ne hj]

theorem single_def [DecidableEq ι] (i : ι) (a : A) : ⇑(single i a) = Pi.single i a := by rfl

theorem single_apply [DecidableEq ι] (i j : ι) (a : A) :
    single i a j = if j = i then a else 0 := by
  simp [single_def, Pi.single_apply]

@[simp, grind =]
theorem single_eq_same [DecidableEq ι] (i : ι) (a : A) : single i a i = a := by
  simp [single_def]

theorem single_eq_of_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (a : A) : single i a j = 0 := by
  simp [single_def, Pi.single_eq_of_ne h]

@[simp, grind =]
theorem single_zero [DecidableEq ι] (i : ι) : single i (0 : A) = 0 := by
  ext j; simp [single_def]

theorem single_add [DecidableEq ι] (i : ι) (a b : A) :
    single i (a + b) = single i a + single i b := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [single_eq_of_ne hj]

theorem smul_single [DecidableEq ι] (c : ℂ) (i : ι) (a : A) :
    c • single i a = single i (c • a) := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp [smul_complex_apply]
  · simp [smul_complex_apply, single_eq_of_ne hj]

theorem op_smul_single [DecidableEq ι] (b : A) (i : ι) (a : A) :
    b • single i a = single i (b * a) := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [single_eq_of_ne hj]

@[simp, grind =]
theorem inner_single_left [DecidableEq ι] (i : ι) (a : A) (x : HilbertSeq ι A) :
    ⟪single i a, x⟫_A = x i * star a := by
  rw [inner_def, tsum_eq_single i]
  · simp
  · intro j hj
    simp [single_eq_of_ne hj]

@[simp, grind =]
theorem inner_single_right [DecidableEq ι] (x : HilbertSeq ι A) (i : ι) (a : A) :
    ⟪x, single i a⟫_A = a * star (x i) := by
  rw [inner_def, tsum_eq_single i]
  · simp
  · intro j hj
    simp [single_eq_of_ne hj]

@[simp, grind =]
theorem norm_single [DecidableEq ι] (i : ι) (a : A) : ‖single i a‖ = ‖a‖ := by
  rw [norm_def, tsum_eq_single i]
  · rw [single_eq_same, CStarRing.norm_self_mul_star, ← sq, Real.sqrt_sq (norm_nonneg a)]
  · intro j hj
    simp [single_eq_of_ne hj]

/-- If either $x$ or $y$ is supported inside a finite set $s \subseteq \iota$, then
$\langle x, y \rangle_A = \sum_{i \in s} y_i x_i^*$. -/
theorem inner_eq_sum_of_support_subset {x y : HilbertSeq ι A} {s : Finset ι}
    (h : Function.support x ⊆ ↑s ∨ Function.support y ⊆ ↑s) :
    ⟪x, y⟫_A = ∑ i ∈ s, y i * star (x i) := by
  rw [inner_def, tsum_eq_sum]
  intro i hi
  rcases h with hx | hy
  · have hxi : x i = 0 := Function.notMem_support.mp fun hm ↦ hi (hx hm)
    simp [hxi]
  · have hyi : y i = 0 := Function.notMem_support.mp fun hm ↦ hi (hy hm)
    simp [hyi]

/-- Norm evaluation for an element $x \in \ell^2(\iota, A)$ supported inside a finite subset
$s \subseteq \iota$. -/
theorem norm_eq_sqrt_norm_sum_of_support_subset {x : HilbertSeq ι A} {s : Finset ι}
    (hx : Function.support x ⊆ ↑s) : ‖x‖ = √‖∑ i ∈ s, x i * star (x i)‖ := by
  rw [norm_def, ← inner_def, inner_eq_sum_of_support_subset (Or.inl hx)]

/-- Finite-subset coordinate truncation `trunc s x`, retaining coordinates in $s$ and zeroing out
coordinates outside $s$. -/
def trunc [DecidableEq ι] (s : Finset ι) (x : HilbertSeq ι A) : HilbertSeq ι A where
  toFun i := if i ∈ s then x i else 0
  summable_mul_star' := summable_of_ne_finset_zero (s := s) fun i hi ↦ by simp [hi]

theorem trunc_def [DecidableEq ι] (s : Finset ι) (x : HilbertSeq ι A) :
    ⇑(trunc s x) = fun i ↦ if i ∈ s then x i else 0 := by rfl

@[simp, grind =]
theorem trunc_apply [DecidableEq ι] (s : Finset ι) (x : HilbertSeq ι A) (i : ι) :
    trunc s x i = if i ∈ s then x i else 0 := by rfl

/-- Finitely supported truncations `trunc s x` converge in norm to `x` along the directed system
of finite subsets of $\iota$ (Lance 1995, p. 6). -/
theorem tendsto_trunc [DecidableEq ι] (x : HilbertSeq ι A) :
    Tendsto (fun s : Finset ι ↦ trunc s x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrem : ∀ s : Finset ι,
      ‖trunc s x - x‖ = √‖(∑' i, x i * star (x i)) - ∑ i ∈ s, x i * star (x i)‖ := fun s ↦ by
    rw [norm_def]
    congr 2
    have hfun : (fun i ↦ (trunc s x - x) i * star ((trunc s x - x) i)) =
        fun i ↦ x i * star (x i) - if i ∈ s then x i * star (x i) else 0 := by
      ext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [hfun]
    have hfin : HasSum (fun i ↦ if i ∈ s then x i * star (x i) else 0)
        (∑ i ∈ s, x i * star (x i)) := by
      have h0 := hasSum_sum_of_ne_finset_zero (L := .unconditional ι)
        (f := fun i ↦ if i ∈ s then x i * star (x i) else 0) (s := s)
        (fun i hi ↦ by simp [hi])
      rwa [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h hi).elim] at h0
    exact (x.summable_mul_star.hasSum.sub hfin).tsum_eq
  simp_rw [hrem]
  have hsub : Tendsto (fun s : Finset ι ↦ (∑' i, x i * star (x i)) - ∑ i ∈ s, x i * star (x i))
      atTop (𝓝 ((∑' i, x i * star (x i)) - ∑' i, x i * star (x i))) :=
    tendsto_const_nhds.sub x.summable_mul_star.hasSum
  rw [sub_self] at hsub
  have h0 : √‖(0 : A)‖ = 0 := by simp
  rw [← h0]
  exact (Real.continuous_sqrt.comp continuous_norm).continuousAt.tendsto.comp hsub

end SingleAndTrunc

/-! ### Infinite-Support Geometric Sequences and Noncommutativity Benchmarks -/

section Benchmarks

variable {A : Type v} [NonUnitalCStarAlgebra A]

private lemma inv_two_pow_mul_star_inv_two_pow (n : ℕ) :
    star (((2 : ℂ)⁻¹) ^ n) * ((2 : ℂ)⁻¹) ^ n = (((4 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
  have hstar : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num [Complex.ext_iff]
  rw [star_pow, hstar, ← mul_pow]
  push_cast
  congr 1
  norm_num

/-- Infinite-support geometric sequence $n \mapsto 2^{-n} a$ in `HilbertSeq ℕ A`. -/
noncomputable def geometricSeq (a : A) : HilbertSeq ℕ A where
  toFun n := ((2 : ℂ)⁻¹) ^ n • a
  summable_mul_star' := by
    have h : (fun n : ℕ ↦ (((2 : ℂ)⁻¹) ^ n • a) * star (((2 : ℂ)⁻¹) ^ n • a)) =
        fun n : ℕ ↦ ((4 : ℝ)⁻¹ ^ n) • (a * star a) := by
      ext n
      rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm,
        inv_two_pow_mul_star_inv_two_pow, Complex.coe_smul]
    rw [h]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).smul_const (a * star a)

theorem geometricSeq_def (a : A) :
    ⇑(geometricSeq a) = fun n : ℕ ↦ ((2 : ℂ)⁻¹) ^ n • a := by rfl

@[simp, grind =]
theorem geometricSeq_apply (a : A) (n : ℕ) :
    geometricSeq a n = ((2 : ℂ)⁻¹) ^ n • a := by rfl

/-- For every nonzero $a \in A$, the geometric sequence `geometricSeq a` has infinite support in
$\mathbb{N}$. -/
theorem infinite_support_geometricSeq {a : A} (ha : a ≠ 0) :
    (Function.support (geometricSeq a)).Infinite := by
  refine Set.infinite_univ.mono fun n _ ↦ ?_
  rw [Function.mem_support, geometricSeq_apply]
  exact smul_ne_zero (pow_ne_zero n (inv_ne_zero (by norm_num))) ha

/-- Exact inner-product evaluation on geometric sequences:
$\langle \mathrm{geometricSeq}(a), \mathrm{geometricSeq}(b) \rangle_A = \frac{4}{3} b a^*$. -/
theorem inner_geometricSeq (a b : A) :
    ⟪geometricSeq a, geometricSeq b⟫_A = ((4 / 3 : ℝ) : ℝ) • (b * star a) := by
  rw [inner_def]
  have h : (fun n : ℕ ↦ geometricSeq b n * star (geometricSeq a n)) =
      fun n : ℕ ↦ ((4 : ℝ)⁻¹ ^ n) • (b * star a) := by
    ext n
    rw [geometricSeq_apply, geometricSeq_apply, star_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm, inv_two_pow_mul_star_inv_two_pow, Complex.coe_smul]
  rw [h]
  have hgeom : HasSum (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n) (4 / 3 : ℝ) := by
    convert hasSum_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by positivity) (by norm_num) using 1
    norm_num
  exact (hgeom.smul_const (b * star a)).tsum_eq

/-- Exact norm evaluation on geometric sequences:
$\|\mathrm{geometricSeq}(a)\| = \frac{2}{\sqrt{3}} \|a\|$. -/
theorem norm_geometricSeq (a : A) : ‖geometricSeq a‖ = (2 / √3) * ‖a‖ := by
  rw [norm_def, ← inner_def, inner_geometricSeq, norm_smul, Real.norm_of_nonneg (by positivity),
    CStarRing.norm_self_mul_star, ← sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg a)]
  have hsqrt : √(4 / 3 : ℝ) = 2 / √3 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt]

/-- Concrete noncommutative intended-domain witness on
`HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)`: there exist infinite-support elements $x, y$
whose $M_2(\mathbb{C})$-valued inner products satisfy $\langle x, y \rangle \ne \langle y, x
\rangle$ and $\langle x, y \rangle \langle y, x \rangle \ne \langle y, x \rangle \langle x, y
\rangle$. -/
theorem exists_inner_noncomm_cstarMatrix :
    ∃ x y : HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (Function.support x).Infinite ∧
      (Function.support y).Infinite ∧
      ⟪x, y⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ≠ ⟪y, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      ⟪x, y⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * ⟪y, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) ≠
        ⟪y, x⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) * ⟪x, y⟫_(CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  let e00 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
  let e10 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)
  have he00 : e00 ≠ 0 := by
    intro h
    have h00 : e00 0 0 = 0 := by simp [h]
    simp [e00] at h00
  have he10 : e10 ≠ 0 := by
    intro h
    have h10 : e10 1 0 = 0 := by simp [h]
    simp [e10] at h10
  refine ⟨geometricSeq e00, geometricSeq e10, infinite_support_geometricSeq he00,
    infinite_support_geometricSeq he10, ?_, ?_⟩
  · rw [inner_geometricSeq, inner_geometricSeq]
    intro h
    simp only [← Complex.coe_smul] at h
    have hval := congr_fun (congr_fun h 1) 0
    simp [e00, e10, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_eq_conjTranspose, Fin.sum_univ_two] at hval
  · rw [inner_geometricSeq, inner_geometricSeq]
    intro h
    simp only [← Complex.coe_smul] at h
    have hval := congr_fun (congr_fun h 1) 1
    simp [e00, e10, CStarMatrix.smul_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_eq_conjTranspose, Fin.sum_univ_two] at hval

end Benchmarks

end HilbertSeq

end CStarModule
